import FullPairChambers

namespace TriLower.TwoUnmatched
open Fig8 TriLower.LatticeTable

structure FullPairing {n : ℕ} (T : Fin n → Tile) (a b : Fin n) (ι : Type*) where
  up : ι → Fin n
  down : ι → Fin n
  axes : ι → Axes
  positive : ∀ j, 0<(T (up j)).d
  paired : ∀ j, T (down j) = partner (axes j) (T (up j))
  injective : Function.Injective up
  unmatched : ∀ j, up j≠a ∧ up j≠b
  exhaustive : ∀ i, i=a ∨ i=b ∨ ∃ j, i=up j ∨ i=down j

def gridInside (q : Tile) (X Y : ℤ) : Prop :=
  if 0≤q.d then 4*q.a≤X ∧ 4*q.b≤Y ∧ X+Y≤4*(q.a+q.b+q.d)
  else X≤4*q.a ∧ Y≤4*q.b ∧ 4*(q.a+q.b+q.d)≤X+Y

theorem gridInside_iff (q : Tile) (X Y : ℤ) :
    gridInside q X Y ↔ inside q ((X:ℝ)/4) ((Y:ℝ)/4) := by
  have left (a x : ℤ) : (a:ℝ)≤(x:ℝ)/4 ↔ 4*a≤x := by
    rw [le_div_iff₀ (by norm_num),mul_comm]; norm_cast
  have right (x a : ℤ) : (x:ℝ)/4≤(a:ℝ) ↔ x≤4*a := by
    rw [div_le_iff₀ (by norm_num),mul_comm]; norm_cast
  simp only [inside,gridInside,←add_div,←Int.cast_add,left,right]

theorem grid_hull {q : Tile} {X Y : ℤ} (h : gridInside q X Y) :
    (4*(q.a+min 0 q.d)≤X ∧ X≤4*(q.a+max 0 q.d)) ∧
    (4*(q.b+min 0 q.d)≤Y ∧ Y≤4*(q.b+max 0 q.d)) ∧
    (4*(q.a+q.b+min 0 q.d)≤X+Y ∧ X+Y≤4*(q.a+q.b+max 0 q.d)) := by
  by_cases s : 0≤q.d
  · simp only [gridInside,if_pos s,min_eq_left s,max_eq_right s,add_zero] at h ⊢
    omega
  · have neg := le_of_not_ge s
    simp only [gridInside,if_neg s,min_eq_right neg,max_eq_left neg,add_zero] at h ⊢
    omega

theorem grid_unique {n D : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T)
    {X Y : ℤ} (nx : X%4≠0) (ny : Y%4≠0) (nw : (X+Y)%4≠0)
    {i j : Fin n} (h : gridInside (T i) X Y) (g : gridInside (T j) X Y) : i=j := by
  by_contra ne
  have sep := C.separated i j ne
  have lo := grid_hull h
  have hi := grid_hull g
  unfold Separated at sep
  omega

theorem grid_cover {n D : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T)
    {X Y : ℤ} (x : 0≤X) (y : 0≤Y) (w : X+Y≤4*D) :
    ∃ i, gridInside (T i) X Y := by
  have x' : (0:ℝ)≤X := by exact_mod_cast x
  have y' : (0:ℝ)≤Y := by exact_mod_cast y
  have w' : (X:ℝ)+Y≤4*D := by exact_mod_cast w
  obtain ⟨i,h⟩ := C.cover ((X:ℝ)/4) ((Y:ℝ)/4) (by linarith) (by linarith) (by linarith)
  exact ⟨i,(gridInside_iff ..).mpr h⟩

theorem pair_grid (g : Axes) {q : Tile} (pos : 0<q.d) (X Y : ℤ) :
    (shape g q).covers X Y ↔ gridInside q X Y ∨ gridInside (partner g q) X Y := by
  rw [covers_iff_contains,shape_occupancy g pos,gridInside_iff,gridInside_iff]

variable {D n : ℕ} {T : Fin n → Tile} {a b : Fin n} {ι : Type*}
variable (P : FullPairing T a b ι)

abbrev FullPairing.rock (j : ι) := shape (P.axes j) (T (P.up j))

theorem FullPairing.row_iff (j : ι) (X Y : ℤ) :
    (P.rock j).covers X Y ↔ gridInside (T (P.up j)) X Y ∨ gridInside (T (P.down j)) X Y := by
  rw [P.paired j]; exact pair_grid _ (P.positive j) _ _

theorem FullPairing.down_width (j : ι) : (T (P.down j)).d = -(T (P.up j)).d := by
  rw [P.paired]; cases P.axes j <;> rfl

theorem FullPairing.row_unique (C : CertifiedTable D T) {j k : ι} {X Y : ℤ}
    (nx : X%4≠0) (ny : Y%4≠0) (nw : (X+Y)%4≠0)
    (hj : (P.rock j).covers X Y) (hk : (P.rock k).covers X Y) : j=k := by
  have szj := P.down_width j; have szk := P.down_width k
  have pj := P.positive j; have pk := P.positive k
  have exactWidth (u v : Fin n) (e : (T u).d=(T v).d) : u=v := by
    by_contra ne; exact C.unique u v ne e
  rcases (P.row_iff ..).mp hj with h|h <;> rcases (P.row_iff ..).mp hk with g|g
  all_goals have eq := congrArg (fun i=>(T i).d) (grid_unique C nx ny nw h g)
  all_goals exact P.injective (exactWidth _ _ (by omega))

/-- Select the lozenges in the x,(x+y) chamber. -/
abbrev FullPairing.left (j : ι) : Prop := (T (P.up j)).a+(T (P.up j)).d≤(T b).a

theorem FullPairing.row_hull (C : CertifiedTable D T) (nf : Normalized D (T a) (T b))
    (pa : 0<(T a).d) (pb : 0<(T b).d) {j : ι} {X Y : ℤ} (hit : (P.rock j).covers X Y) :
    0≤X ∧ 0≤Y ∧ 4*(T a).d≤X+Y ∧ X+Y≤4*D ∧
      (if P.left j then X≤4*(T b).a else Y≤4*(T b).b) := by
  classical
  let q := T (P.up j)
  let v := T (P.down j)
  have sp := P.positive j
  have dv := P.down_width j
  have nd : P.down j≠a ∧ P.down j≠b := by
    constructor <;> intro e <;> rw [e] at dv <;> omega
  have up := P.unmatched j
  have U := tile_chamber nf pa pb sp.ne' (C.bounded _) (C.separated _ _ up.1.symm) (C.separated _ _ up.2.symm)
  have V := tile_chamber nf pa pb (show (T (P.down j)).d≠0 by omega) (C.bounded _)
    (C.separated _ _ nd.1.symm) (C.separated _ _ nd.2.symm)
  have pair := full_pair_chamber (P.axes j) nf pa pb sp (C.bounded _)
    (P.paired j ▸ C.bounded (P.down j)) (C.separated _ _ up.1.symm) (C.separated _ _ up.2.symm)
    (P.paired j ▸ C.separated _ _ nd.1.symm) (P.paired j ▸ C.separated _ _ nd.2.symm)
  rw [←P.paired] at pair
  have split := nf.2.2.2.2.1
  have zn : (T (P.down j)).d ≤ 0 := by omega
  have ub := C.bounded (P.up j); have vb := C.bounded (P.down j)
  simp only [Bounded,min_eq_left sp.le,max_eq_right sp.le,min_eq_right zn,max_eq_left zn,add_zero]
    at ub vb U V
  unfold FullPairing.left
  rcases (P.row_iff ..).mp hit with z|z
  all_goals have h := grid_hull z
  all_goals simp only [min_eq_left sp.le,max_eq_right sp.le,min_eq_right zn,max_eq_left zn,add_zero] at h
  all_goals split_ifs <;> omega

theorem FullPairing.left_cover (C : CertifiedTable D T) (nf : Normalized D (T a) (T b))
    (pa : 0<(T a).d) (pb : 0<(T b).d) {X Y : ℤ} (nx : X%4≠0) (nw : (X+Y)%4≠0)
    (x : 0≤X ∧ X≤4*(T b).a) (w : 4*(T a).d≤X+Y ∧ X+Y≤4*D) :
    ∃ j, P.left j ∧ (P.rock j).covers X Y := by
  classical
  have e := nf.2.2.2.2.1
  have bp := nf.2.2.2.1
  have big : 4*(T b).b<Y := by omega
  obtain ⟨i,hi⟩ := grid_cover C x.1 (by omega) w.2
  rcases P.exhaustive i with rfl|rfl|⟨j,h|h⟩
  · simp only [gridInside,if_pos pa.le,nf.1,nf.2.1,zero_add] at hi
    omega
  · simp only [gridInside,if_pos pb.le] at hi
    omega
  all_goals subst i
  all_goals have hit : (P.rock j).covers X Y := (P.row_iff ..).mpr (by first | exact Or.inl hi | exact Or.inr hi)
  all_goals refine ⟨j,?_,hit⟩
  all_goals by_contra wrong
  all_goals have hull := (P.row_hull C nf pa pb hit).2.2.2.2
  all_goals simp [wrong] at hull
  all_goals omega

theorem FullPairing.left_align [Fintype ι] (C : CertifiedTable D T)
    (nf : Normalized D (T a) (T b)) (pa : 0<(T a).d) (pb : 0<(T b).d)
    {j : ι} (left : P.left j) : P.axes j=.xw := by
  classical
  let R := fun j : {j // P.left j} => P.rock j.1
  have size (j : ι) : (P.rock j).side=(T (P.up j)).d.toNat := by
    unfold FullPairing.rock; cases P.axes j <;> rfl
  have hh : (((T b).a.toNat:ℕ):ℤ)=(T b).a := Int.toNat_of_nonneg nf.2.2.1
  have hu : (((T b).d.toNat:ℕ):ℤ)=(T b).d := Int.toNat_of_nonneg pb.le
  have tot := nf.2.2.2.2.2
  have res := lozenges_align R 0 (T a).d (T b).a.toNat (T b).d.toNat
    (fun j => by change 0<(P.rock j.1).side; rw [size]; have := P.positive j.1; omega)
    (by
      intro j k L hit
      have hull := P.row_hull C nf pa pb hit
      have leftmost := hull.2.2.2.2
      rw [if_pos j.2] at leftmost
      unfold band
      omega)
    (by
      intro k L x w
      unfold band at x w
      obtain ⟨j,l,h⟩ := P.left_cover C nf pa pb (X:=4*k+2) (Y:=4*L+1)
        (by omega) (by omega) (by omega) (by omega)
      exact ⟨⟨j,l⟩,h⟩)
    (by
      intro i j k L hi hj
      exact Subtype.ext (P.row_unique C (X:=4*k+2) (Y:=4*L-1) (by omega) (by omega) (by omega) hi hj))
    ⟨j,left⟩
  change (shape (P.axes j) (T (P.up j))).axes=.xw at res
  cases e : P.axes j <;> simp [e,shape] at res ⊢

end TriLower.TwoUnmatched
