import OMAStatements.S_mo_437632

open scoped NNReal

open OMA.S_mo_437632

namespace OMA.S_mo_437632

private def Grid {d : ℕ} (r : ℕ) (x y : Orthant d) : Prop :=
  ∀ i, cell x i ≤ cell y i + r ∧ cell y i ≤ cell x i + r

private theorem metric_grid {d : ℕ} {r : ℕ} {x y : Orthant d}
    (h : dist x y ≤ (r : ℝ)) : Grid r x y := by
  intro i
  have hi := (dist_pi_le_iff (by positivity : 0 ≤ (r : ℝ))).1 h i
  rw [NNReal.dist_eq, abs_sub_le_iff] at hi
  dsimp [cell]
  constructor
  · rw [← Nat.floor_add_natCast (y i).coe_nonneg]
    exact Nat.floor_mono (by linarith [hi.1])
  · rw [← Nat.floor_add_natCast (x i).coe_nonneg]
    exact Nat.floor_mono (by linarith [hi.2])

private theorem grid_metric {d r : ℕ} {x y : Orthant d} (h : Grid r x y) :
    dist x y ≤ (r : ℝ) + 1 := by
  apply (dist_pi_le_iff (by positivity : 0 ≤ (r : ℝ) + 1)).2
  intro i
  rw [NNReal.dist_eq, abs_sub_le_iff]
  have hi := h i
  dsimp [cell] at hi
  have h₁ : (↑⌊(x i : ℝ)⌋₊ : ℝ) ≤ ↑⌊(y i : ℝ)⌋₊ + r := by exact_mod_cast hi.1
  have h₂ : (↑⌊(y i : ℝ)⌋₊ : ℝ) ≤ ↑⌊(x i : ℝ)⌋₊ + r := by exact_mod_cast hi.2
  exact ⟨by linarith [Nat.lt_floor_add_one (x i : ℝ), Nat.floor_le (y i).coe_nonneg],
    by linarith [Nat.lt_floor_add_one (y i : ℝ), Nat.floor_le (x i).coe_nonneg]⟩

private theorem entourage_grid {d : ℕ} {F : Orthant d → Orthant d → Prop} :
    Entourage F ↔ ∃ r, ∀ x y, F x y → Grid r x y := by
  constructor
  · rintro ⟨R, hR⟩
    obtain ⟨r, hr⟩ := exists_nat_ge (R : ℝ)
    exact ⟨r, fun x y h => metric_grid ((hR x y h).trans hr)⟩
  · rintro ⟨r, hr⟩
    exact ⟨(r : ℝ≥0) + 1, fun x y h => by simpa using grid_metric (hr x y h)⟩

private theorem grid_symm {d r : ℕ} {x y : Orthant d} (h : Grid r x y) :
    Grid r y x :=
  fun i => (h i).symm

private theorem grid_add {d r s : ℕ} {x y z : Orthant d}
    (hxy : Grid r x y) (hyz : Grid s y z) : Grid (r + s) x z := by
  intro i
  have hx := hxy i
  have hz := hyz i
  omega

private theorem gauge_grid {d : ℕ} {x y : Orthant d} (h : gauge x y) :
    Grid 0 x y := by
  intro i
  have hxy := congrFun h i
  simp [hxy]

private theorem walk_grid {d r : ℕ} {F : Orthant d → Orthant d → Prop}
    (hF : ∀ x y, F x y → Grid r x y) (n : ℕ) {x y : Orthant d}
    (h : Walk F n x y) : Grid (n*r) x y := by
  induction n generalizing y with
  | zero =>
    have hy : y = x := h
    subst y
    simpa only [Nat.zero_mul] using (gauge_grid (x := x) (y := x) rfl)
  | succ n ih =>
    obtain ⟨z, hz, hzy⟩ := h
    simpa [Nat.succ_mul] using grid_add (ih hz) (hF z y hzy)

private def lattice {d : ℕ} (a : Fin d → ℕ) : Orthant d := fun i => a i

private theorem cell_lattice {d : ℕ} (a : Fin d → ℕ) : cell (lattice a) = a := by
  funext i
  simp [cell, lattice]

private theorem cell_zero {d : ℕ} : cell (0 : Orthant d) = 0 := by
  funext i
  simp [cell]

private theorem walk_lattice {d : ℕ} (n : ℕ) (a b : Fin d → ℕ)
    (h : ∀ i, a i ≤ b i + n ∧ b i ≤ a i + n) :
    Walk (Grid 1) n (lattice a) (lattice b) := by
  induction n generalizing b with
  | zero =>
    apply congrArg lattice
    funext i
    have hi := h i
    omega
  | succ n ih =>
    let c : Fin d → ℕ := fun i => min (a i + n) (max (a i - n) (b i))
    refine ⟨lattice c, ih c ?_, ?_⟩
    · intro i
      have hi := h i
      dsimp [c]
      omega
    · intro i
      simp only [cell_lattice]
      have hi := h i
      dsimp [c]
      omega

private theorem packing_box {d width k : ℕ} {S : Orthant d → Prop}
    (lo : Fin d → ℕ)
    (hS : ∀ y, S y → ∀ i, lo i ≤ cell y i ∧ cell y i < lo i + width)
    (h : Packing S k) : k ≤ width^d := by
  classical
  obtain ⟨a, ha, hsep⟩ := h
  let code (j : Fin k) (i : Fin d) : Fin width :=
    ⟨cell (a j) i - lo i, by have hji := hS (a j) (ha j) i; omega⟩
  have hi : Function.Injective code := by
    intro j l hjl
    by_contra hne
    apply hsep j l hne
    funext i
    have hval := congrArg Fin.val (congrFun hjl i)
    have hj := hS (a j) (ha j) i
    have hl := hS (a l) (ha l) i
    change cell (a j) i - lo i = cell (a l) i - lo i at hval
    omega
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective code hi

private theorem packing_grid {d r k : ℕ} {S : Orthant d → Prop} (x : Orthant d)
    (hS : ∀ y, S y → Grid r x y) (h : Packing S k) : k ≤ (2*r+1)^d := by
  apply packing_box (fun i => cell x i - r) _ h
  intro y hy i
  have hi := hS y hy i
  omega

private theorem uniform_gauge (d : ℕ) : UniformGauge d := by
  refine ⟨entourage_grid.2 ⟨0, fun _ _ h => gauge_grid h⟩, ?_⟩
  intro F hF
  obtain ⟨r, hr⟩ := entourage_grid.1 hF
  refine ⟨(2*r+1)^d, fun x k => ⟨packing_grid x ?_, packing_grid x ?_⟩⟩
  · rintro y ⟨z, hz, hzy⟩
    simpa using grid_add (gauge_grid hz) (hr z y hzy)
  · rintro y ⟨z, hz, hyz⟩
    simpa using grid_add (gauge_grid hz) (grid_symm (hr y z hyz))

private theorem exact_capacity (d n k : ℕ) :
    Packing (Walk (Grid 1) n (0 : Orthant d)) k ↔ k ≤ (n+1)^d := by
  classical
  constructor
  · apply packing_box (fun _ => 0)
    intro y hy i
    have hi := walk_grid (fun _ _ h => h) n hy i
    simp only [cell_zero, Pi.zero_apply, mul_one, zero_add] at hi
    omega
  · intro hk
    have hc : Fintype.card (Fin d → Fin (n+1)) = (n+1)^d := by simp
    let e : (Fin d → Fin (n+1)) ≃ Fin ((n+1)^d) :=
      (Fintype.equivFin _).trans (finCongr hc)
    let b (j : Fin k) (i : Fin d) : ℕ := (e.symm (Fin.castLE hk j) i).val
    refine ⟨fun j => lattice (b j), ?_, ?_⟩
    · intro j
      have hw := walk_lattice n (0 : Fin d → ℕ) (b j) (by
        intro i
        have hi := (e.symm (Fin.castLE hk j) i).isLt
        change _ ≤ _ ∧ b j i ≤ _
        dsimp [b]
        simp only [zero_le, zero_add, true_and]
        omega)
      have hz : lattice (0 : Fin d → ℕ) = 0 := by
        funext i
        simp [lattice]
      simpa only [hz] using hw
    · intro i j hij h
      apply hij
      apply Fin.ext
      have h' : b i = b j := by simpa only [gauge, cell_lattice] using h
      have he : e.symm (Fin.castLE hk i) = e.symm (Fin.castLE hk j) := by
        funext l
        exact Fin.ext (congrFun h' l)
      have he' := e.symm.injective he
      exact congrArg (fun q : Fin ((n+1)^d) => q.val) he'

private theorem capacity_exists {d M : ℕ} {S : Orthant d → Prop}
    (hbound : ∀ k, Packing S k → k ≤ M) : ∃ m, Capacity S m := by
  classical
  let sizes := (Finset.range (M+1)).filter (Packing S)
  have hmem (k : ℕ) : k ∈ sizes ↔ Packing S k := by
    simp only [sizes, Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨Nat.lt_succ_of_le (hbound k h), h⟩⟩
  have hs : sizes.Nonempty := by
    exact ⟨0, (hmem 0).2 ⟨Fin.elim0, fun j => Fin.elim0 j, fun i => Fin.elim0 i⟩⟩
  refine ⟨sizes.max' hs, (hmem _).1 (Finset.max'_mem _ _), ?_⟩
  exact fun k hk => Finset.le_max' _ _ ((hmem k).2 hk)

private theorem orthant_growth (d : ℕ) : GrowthType d (fun n => (n+1)^d) := by
  refine ⟨⟨Grid 1, entourage_grid.2 ⟨1, fun _ _ h => h⟩, 0, ?_⟩, ?_⟩
  · intro n
    exact ⟨(exact_capacity d n _).2 le_rfl, fun k hk => (exact_capacity d n k).1 hk⟩
  intro F hF x
  obtain ⟨r, hr⟩ := entourage_grid.1 hF
  have hbound (n k : ℕ) (hk : Packing (Walk F n x) k) : k ≤ (2*(n*r)+1)^d :=
    packing_grid x (fun _ hy => walk_grid hr n hy) hk
  choose f hf using fun n => capacity_exists (hbound n)
  let C := 2*r+1
  have hC : 1 ≤ C := by dsimp [C]; omega
  refine ⟨f, hf, C, hC, fun n => ?_⟩
  have harg : 2*(n*r)+1 ≤ C*n+C+1 := by dsimp [C]; nlinarith
  have hpow := Nat.pow_le_pow_left harg d
  have hmul : (C*n+C+1)^d ≤ C * (C*n+C+1)^d := by
    simpa only [one_mul] using Nat.mul_le_mul_right ((C*n+C+1)^d) hC
  exact ((hbound n _ (hf n).1).trans (hpow.trans hmul)).trans (Nat.le_add_right _ _)

private theorem quadratic_separation :
    ¬ Dominated (fun n => (n+1)^2) (fun n => n+1) := by
  rintro ⟨C, _, hC⟩
  let n := (C+1)^2
  have h := hC n
  dsimp only at h
  have hsmall : C * (C*n+C+1) + C ≤ n*(n+1) := by
    dsimp [n]
    nlinarith
  have hstrict : n*(n+1) < (n+1)^2 := by nlinarith
  omega

private theorem nnNear {a b r : ℝ≥0} :
    dist a b ≤ r ↔ (a : ℝ) ≤ b + r ∧ (b : ℝ) ≤ a + r := by
  rw [NNReal.dist_eq, abs_sub_le_iff]
  constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem coord_near {d : ℕ} {x y : Orthant d} {r : ℝ≥0} :
    dist x y ≤ r ↔ ∀ i, (x i : ℝ) ≤ y i + r ∧ (y i : ℝ) ≤ x i + r := by
  rw [dist_pi_le_iff r.coe_nonneg]
  exact forall_congr' (fun _ => nnNear)

private theorem coord_origin {d : ℕ} {x : Orthant d} {r : ℝ≥0} :
    dist x 0 ≤ r ↔ ∀ i, (x i : ℝ) ≤ r := by
  rw [coord_near]
  simp only [Pi.zero_apply, NNReal.coe_zero, zero_add]
  exact forall_congr' fun i => ⟨And.left, fun h => ⟨h, by positivity⟩⟩

private theorem projection_map : Coarse (0 : Orthant 2) 0 projection := by
  constructor
  · intro R
    refine ⟨R+R, fun x y h => nnNear.2 ?_⟩
    have h₀ := coord_near.1 h 0
    have h₁ := coord_near.1 h 1
    simp only [projection, NNReal.coe_add]
    exact ⟨by linarith [h₀.1, h₁.1], by linarith [h₀.2, h₁.2]⟩
  · intro R
    refine ⟨R, fun x h => coord_origin.2 ?_⟩
    have hsum := (nnNear.1 h).1
    simp only [projection, NNReal.coe_add, NNReal.coe_zero, zero_add] at hsum
    intro i
    fin_cases i
    · change (x 0 : ℝ) ≤ R
      linarith [(x 1).coe_nonneg]
    · change (x 1 : ℝ) ≤ R
      linarith [(x 0).coe_nonneg]

private theorem include_map : Coarse (0 : ℝ≥0) 0 includeRay := by
  constructor
  · intro R
    refine ⟨R, fun x y h => coord_near.2 ?_⟩
    intro i
    fin_cases i
    · simpa [includeRay] using nnNear.1 h
    · simp [includeRay]
  · intro R
    refine ⟨R, fun x h => nnNear.2 ?_⟩
    have hx := coord_origin.1 h 0
    simp [includeRay] at hx
    exact ⟨by simpa using hx, by simp; positivity⟩

private theorem cyl_dist {X : Type*} [PseudoMetricSpace X] {p : X → ℝ≥0}
    {x y : Cylinder p} {r : ℝ≥0} :
    dist x y ≤ r ↔ dist x.1.1 y.1.1 ≤ r ∧ dist x.1.2 y.1.2 ≤ r := by
  change dist x.val y.val ≤ (r : ℝ) ↔ _
  rw [Prod.dist_eq, max_le_iff]

private theorem radius_value (u v r : ℝ≥0) :
    ((u : ℝ)^2 + (v : ℝ)^2 = (r : ℝ)^2) ↔
      Real.sqrt ((u : ℝ)^2 + (v : ℝ)^2) = (r : ℝ) := by
  constructor
  · intro h
    rw [h, Real.sqrt_sq r.coe_nonneg]
  · intro h
    rw [← h, Real.sq_sqrt (by positivity)]

private theorem radius_bound {X : Type*} {p : X → ℝ≥0} (z : Cylinder p) (i : Fin 2) :
    (z.1.2 i : ℝ) ≤ p z.1.1 := by
  have eq := z.property
  fin_cases i
  · change (z.1.2 0 : ℝ) ≤ p z.1.1
    by_contra! h
    have hp := (p z.1.1).coe_nonneg
    have hs := mul_pos (sub_pos.mpr h)
      (by linarith : 0 < (z.1.2 0 : ℝ) + p z.1.1)
    nlinarith [sq_nonneg (z.1.2 1 : ℝ)]
  · change (z.1.2 1 : ℝ) ≤ p z.1.1
    by_contra! h
    have hp := (p z.1.1).coe_nonneg
    have hs := mul_pos (sub_pos.mpr h)
      (by linarith : 0 < (z.1.2 1 : ℝ) + p z.1.1)
    nlinarith [sq_nonneg (z.1.2 0 : ℝ)]

private theorem same_radius {X : Type*} [PseudoMetricSpace X]
    (o : X) (p : X → ℝ≥0) (hp : p o = 0) (z : Cylinder p) (r : ℝ≥0)
    (hx : dist z.1.1 o ≤ r) (hr : p z.1.1 ≤ r) :
    dist z (firstEnd p o) ≤ r := by
  apply cyl_dist.2
  refine ⟨hx, ?_⟩
  have h0 : (firstEnd p o).1.2 = 0 := by
    funext i
    fin_cases i <;> simp [firstEnd, hp]
  rw [h0]
  exact coord_origin.2 fun i => (radius_bound z i).trans (by exact_mod_cast hr)

private theorem ray_homotopy :
    Homotopy (0 : ℝ≥0) 0 id (projection ∘ includeRay) id := by
  refine ⟨fun z => z.1.1, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro R
    exact ⟨R, fun _ _ h => (cyl_dist.1 h).1⟩
  · intro R
    refine ⟨R, fun z h => same_radius 0 id rfl z R h ?_⟩
    have hh := (nnNear.1 h).1
    exact_mod_cast (by simpa using hh : (z.1.1 : ℝ) ≤ (R : ℝ))
  · intro x
    simp [firstEnd, projection, includeRay]
  · intro x
    rfl

/-- Transfer the height of the second coordinate to the first. -/
private noncomputable def transfer (z : Cylinder projection) : Orthant 2 :=
  let m := min (z.1.1 1) (z.1.2 1)
  ![z.1.1 0 + m, z.1.1 1 - m]

private theorem transfer_projection (z : Cylinder projection) :
    projection (transfer z) = projection z.1.1 := by
  have hm := min_le_left (z.1.1 1) (z.1.2 1)
  apply NNReal.eq
  simp only [projection, transfer, Matrix.cons_val_zero, Matrix.cons_val_one, NNReal.coe_add,
    NNReal.coe_sub hm]
  ring

private theorem transfer_coarse : Coarse (firstEnd projection 0) 0 transfer := by
  constructor
  · intro R
    refine ⟨R+R, fun x y h => coord_near.2 ?_⟩
    have hc := cyl_dist.1 h
    have h0 := coord_near.1 hc.1 0
    have h1 := coord_near.1 hc.1 1
    have hv := coord_near.1 hc.2 1
    let a := min (x.1.1 1) (x.1.2 1)
    let b := min (y.1.1 1) (y.1.2 1)
    have hm₁ : (a : ℝ) ≤ b + R := by
      dsimp [a, b]
      rw [NNReal.coe_min, NNReal.coe_min, ← min_add_add_right, le_min_iff]
      exact ⟨(min_le_left _ _).trans h1.1, (min_le_right _ _).trans hv.1⟩
    have hm₂ : (b : ℝ) ≤ a + R := by
      dsimp [a, b]
      rw [NNReal.coe_min, NNReal.coe_min, ← min_add_add_right, le_min_iff]
      exact ⟨(min_le_left _ _).trans h1.2, (min_le_right _ _).trans hv.2⟩
    intro i
    fin_cases i
    · change (↑(x.1.1 0 + a) : ℝ) ≤ ↑(y.1.1 0 + b) + ↑(R+R) ∧
        (↑(y.1.1 0 + b) : ℝ) ≤ ↑(x.1.1 0 + a) + ↑(R+R)
      push_cast
      exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
    · change (↑(x.1.1 1 - a) : ℝ) ≤ ↑(y.1.1 1 - b) + ↑(R+R) ∧
        (↑(y.1.1 1 - b) : ℝ) ≤ ↑(x.1.1 1 - a) + ↑(R+R)
      rw [NNReal.coe_sub (min_le_left _ _), NNReal.coe_sub (min_le_left _ _), NNReal.coe_add]
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · intro R
    refine ⟨R+R, fun z h => same_radius 0 projection (by simp [projection]) z _ ?_ ?_⟩
    · apply coord_origin.2
      have ha := coord_origin.1 h 0
      have hb := coord_origin.1 h 1
      have hproj := congrArg (fun t : ℝ≥0 => (t : ℝ)) (transfer_projection z)
      simp only [projection, NNReal.coe_add] at hproj
      intro i
      fin_cases i
      · push_cast
        linarith [(z.1.1 1).coe_nonneg]
      · push_cast
        linarith [(z.1.1 0).coe_nonneg]
    · have ha := coord_origin.1 h 0
      have hb := coord_origin.1 h 1
      rw [← transfer_projection z]
      exact_mod_cast (by simpa [projection, NNReal.coe_add] using add_le_add ha hb :
        (projection (transfer z) : ℝ) ≤ ((R+R : ℝ≥0) : ℝ))

private theorem transfer_first (x : Orthant 2) : transfer (firstEnd projection x) = x := by
  funext i
  fin_cases i <;> simp [transfer, firstEnd]

private theorem transfer_last (x : Orthant 2) :
    transfer (lastEnd projection x) = includeRay (projection x) := by
  funext i
  fin_cases i <;> simp [transfer, lastEnd, includeRay, projection]

private theorem transfer_fixed (r u v : ℝ≥0)
    (h : (u : ℝ)^2 + (v : ℝ)^2 = (projection (includeRay r) : ℝ)^2) :
    transfer ⟨(includeRay r, ![u, v]), by simpa using h⟩ = includeRay r := by
  funext i
  fin_cases i <;> simp [transfer, includeRay]

private theorem orthant_flasque {d : ℕ} (i : Fin d) : Flasque (0 : Orthant d) := by
  let s (x : Orthant d) (j : Fin d) := x j + 1
  have hs (n : ℕ) (x : Orthant d) (j : Fin d) : (s^[n] x) j = x j + n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      change (s^[n] x) j + 1 = x j + _
      rw [ih, Nat.cast_succ, add_assoc]
  have hnear (n : ℕ) {x y : Orthant d} {R : ℝ≥0} (h : dist x y ≤ R) :
      dist (s^[n] x) (s^[n] y) ≤ R := by
    apply coord_near.2
    intro j
    rw [hs, hs]
    push_cast
    have hj := coord_near.1 h j
    exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  refine ⟨s, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro R
    exact ⟨R, fun _ _ h => by simpa using hnear 1 h⟩
  · intro R
    refine ⟨R, fun x h => coord_origin.2 fun j => ?_⟩
    have hj := coord_origin.1 h j
    dsimp [s] at hj
    linarith
  · refine ⟨1, fun x => coord_near.2 fun j => ?_⟩
    dsimp [s]
    exact ⟨by linarith, by linarith⟩
  · rintro F ⟨R, hR⟩
    refine ⟨R, ?_⟩
    rintro _ _ ⟨n, a, b, hab, rfl, rfl⟩
    exact hnear n (hR a b hab)
  · rintro B ⟨R, hR⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (R : ℝ)
    refine ⟨n, fun x hx => ?_⟩
    have hi := coord_origin.1 (hR _ hx) i
    rw [hs] at hi
    push_cast at hi
    linarith [(x i).coe_nonneg]

private theorem identify_ray : ∃ e : Orthant 1 ≃ᵢ ℝ≥0, e 0 = 0 := by
  refine ⟨{ toFun := fun x => x 0
            invFun := fun r _ => r
            left_inv := by intro x; funext i; fin_cases i; rfl
            right_inv := fun _ => rfl
            isometry_toFun := ?_ }, rfl⟩
  apply Isometry.of_dist_eq
  intro x y
  apply le_antisymm
  · exact (dist_pi_le_iff dist_nonneg).1 le_rfl 0
  · apply (dist_pi_le_iff dist_nonneg).2
    intro i
    fin_cases i
    exact le_rfl

open CategoryTheory CategoryTheory.Limits

/-- Precomposition with the generating arrow detects equality into every
local object. Transport this through both adjunctions and use the zero map. -/
private theorem flasque_zero {C D T : Type 2} [Category.{1} C] [Category.{1} D]
    [Category.{1} T] [HasZeroMorphisms T] (P : MotivicPresentation C D T)
    {X : Type} [MetricSpace X] (o : X) (h : Flasque o) : IsZero (motive P X) := by
  have hid : 𝟙 (motive P X) = 0 := by
    apply (P.stableAdj.homEquiv (P.L.obj (P.y X)) (motive P X)).injective
    apply (P.reflectAdj.homEquiv (P.y X) (P.loops.obj (motive P X))).injective
    apply (P.localAt X o h _).injective
    exact P.emptyInitial.hom_ext _ _
  exact (IsZero.iff_id_eq_zero _).2 hid

end OMA.S_mo_437632

theorem OMA.solution : type_of% @OMA.S_mo_437632.main := by
  refine ⟨uniform_gauge 1, uniform_gauge 2,
    by simpa using orthant_growth 1, orthant_growth 2, quadratic_separation,
    projection_map, include_map, radius_value, ray_homotopy,
    ⟨transfer, transfer_coarse, transfer_first, transfer_last, transfer_fixed, transfer_projection⟩,
    orthant_flasque (0 : Fin 1), orthant_flasque (0 : Fin 2), identify_ray, ?_⟩
  intro C D T _ _ _ _ P
  have h₁ := flasque_zero P _ (orthant_flasque (0 : Fin 1))
  have h₂ := flasque_zero P _ (orthant_flasque (0 : Fin 2))
  have e := h₁.iso h₂
  refine ⟨h₁, h₂, ⟨e⟩, ?_⟩
  rintro ⟨test, hinv, htest⟩
  have linear : GrowthType 1 (fun n => n + 1) := by simpa using orthant_growth 1
  have ht := (htest 1 (by decide) _ linear).2
    ⟨1, le_rfl, fun n => by simp⟩
  exact quadratic_separation ((htest 2 (by decide) _ (orthant_growth 2)).1
    ((hinv _ _ e).1 ht))
