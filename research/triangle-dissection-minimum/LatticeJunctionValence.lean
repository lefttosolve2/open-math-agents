import PhysicalLatticeTable
import LatticeDissectionEdges

/-! Valence of an interior junction and of a corner on an open outer side. -/

namespace TriLower.JunctionValence
open Fig8 LatticeTable DissectionEdges Finset

def insideLattice (q : Tile) (x y : ℤ) : Prop :=
  if 0 ≤ q.d then q.a ≤ x ∧ q.b ≤ y ∧ x+y ≤ q.a+q.b+q.d
  else x ≤ q.a ∧ y ≤ q.b ∧ q.a+q.b+q.d ≤ x+y

def OnOpenSide (q : Tile) (x y : ℤ) : Prop :=
  insideLattice q x y ∧ ¬atVertex q x y ∧
    (x = q.a ∨ y = q.b ∨ x+y = q.a+q.b+q.d)

instance (q : Tile) (x y : ℤ) : Decidable (insideLattice q x y) := by
  unfold insideLattice; split <;> infer_instance

instance (q : Tile) (x y : ℤ) : Decidable (OnOpenSide q x y) := by
  unfold OnOpenSide; infer_instance

private def dx : Fin 6 → ℤ := ![1,-1,-2,-1,1,2]
private def dy : Fin 6 → ℤ := ![1,2,1,-1,-2,-1]

private def hit (q : Tile) (u v : ℤ) : Prop :=
  if 0 ≤ q.d then 3*q.a < u ∧ 3*q.b < v ∧ u+v < 3*(q.a+q.b+q.d)
  else u < 3*q.a ∧ v < 3*q.b ∧ 3*(q.a+q.b+q.d) < u+v

private instance (q : Tile) (u v : ℤ) : Decidable (hit q u v) := by
  unfold hit; split <;> infer_instance

private def probe (q : Tile) (x y : ℤ) (s : Fin 6) : Prop :=
  hit q (3*x+dx s) (3*y+dy s)

private instance (q : Tile) (x y : ℤ) (s : Fin 6) : Decidable (probe q x y s) :=
  inferInstanceAs (Decidable (hit _ _ _))

private theorem box {q : Tile} {u v : ℤ} (h : hit q u v) :
    3*(q.a+min 0 q.d)<u ∧ u<3*(q.a+max 0 q.d) ∧
    3*(q.b+min 0 q.d)<v ∧ v<3*(q.b+max 0 q.d) ∧
    3*(q.a+q.b+min 0 q.d)<u+v ∧ u+v<3*(q.a+q.b+max 0 q.d) := by
  by_cases d : 0 ≤ q.d
  · simp [hit, d] at *
    omega
  · have e : q.d ≤ 0 := by omega
    simp [hit, d, min_eq_right e, max_eq_left e] at *
    omega

private theorem probe_unique {q r : Tile} {x y : ℤ} {s : Fin 6}
    (d : Separated q r) (h : probe q x y s) (g : probe r x y s) : False := by
  have a := box h
  have b := box g
  unfold Separated at d
  omega

private theorem outer_probe {D : ℕ} {q : Tile} (b : Bounded D q) {x y : ℤ} {s : Fin 6}
    (h : probe q x y s) : probe ⟨0,0,D⟩ x y s := by
  have a := box h
  unfold Bounded at b
  simp [probe, hit] at *
  omega

private theorem cover_probe {D n : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T)
    {x y : ℤ} {s : Fin 6} (h : probe ⟨0,0,D⟩ x y s) : ∃ i, probe (T i) x y s := by
  let u := 3*x+dx s
  let v := 3*y+dy s
  change hit _ u v at h
  have outer : 0 < u ∧ 0 < v ∧ u+v < 3*(D:ℤ) := by simpa [hit] using h
  have realOuter : 0 < (u:ℝ) ∧ 0 < (v:ℝ) ∧ (u:ℝ)+v < 3*(D:ℝ) := by exact_mod_cast outer
  obtain ⟨i,hi⟩ := C.cover ((u:ℝ)/3) ((v:ℝ)/3) (by linarith) (by linarith) (by linarith)
  refine ⟨i,?_⟩
  have grid : ∀ w : ℤ, u ≠ 3*w ∧ v ≠ 3*w ∧ u+v ≠ 3*w := by
    intro w
    fin_cases s <;> norm_num [u,v,dx,dy] <;> omega
  change hit _ u v
  by_cases hs : 0 ≤ (T i).d
  · simp only [inside, if_pos hs] at hi
    have hr : 3*((T i).a:ℝ) ≤ u ∧ 3*((T i).b:ℝ) ≤ v ∧
        (u:ℝ)+v ≤ 3*((T i).a+(T i).b+((T i).d:ℝ)) := by
      obtain ⟨_,_,_⟩ := hi
      exact ⟨by linarith,by linarith,by linarith⟩
    have hz : 3*(T i).a ≤ u ∧ 3*(T i).b ≤ v ∧ u+v ≤ 3*((T i).a+(T i).b+(T i).d) := by exact_mod_cast hr
    simp only [hit, if_pos hs]
    exact ⟨lt_of_le_of_ne hz.1 (grid _).1.symm,lt_of_le_of_ne hz.2.1 (grid _).2.1.symm,
      lt_of_le_of_ne hz.2.2 (grid _).2.2⟩
  · simp only [inside, if_neg hs] at hi
    have hr : (u:ℝ) ≤ 3*((T i).a:ℝ) ∧ (v:ℝ) ≤ 3*((T i).b:ℝ) ∧
        3*((T i).a+(T i).b+((T i).d:ℝ)) ≤ (u:ℝ)+v := by
      obtain ⟨_,_,_⟩ := hi
      exact ⟨by linarith,by linarith,by linarith⟩
    have hz : u ≤ 3*(T i).a ∧ v ≤ 3*(T i).b ∧ 3*((T i).a+(T i).b+(T i).d) ≤ u+v := by exact_mod_cast hr
    simp only [hit, if_neg hs]
    exact ⟨lt_of_le_of_ne hz.1 (grid _).1,lt_of_le_of_ne hz.2.1 (grid _).2.1,
      lt_of_le_of_ne hz.2.2 (grid _).2.2.symm⟩

private def trit (u : ℤ) : Fin 3 := if u < 0 then 0 else if u = 0 then 1 else 2
private def val (t : Fin 3) : ℤ := (t:ℕ)-1

private theorem near (u e : ℤ) (lo : -3 < e) (hi : e < 3) :
    0 < 3*u+e ↔ 0 < 3*val (trit u)+e := by
  unfold trit
  split_ifs <;> norm_num [val] <;> omega

private def oriented (flip : Bool) (a : ℤ) := if flip then -a else a

private def mask (flip : Bool) (a b c : Fin 3) (s : Fin 6) : Prop :=
  0 < 3*val a + oriented flip (dx s) ∧ 0 < 3*val b + oriented flip (dy s) ∧
  0 < 3*val c + oriented flip (-dx s-dy s)

private instance (flip : Bool) (a b c : Fin 3) (s : Fin 6) : Decidable (mask flip a b c s) := by
  unfold mask; infer_instance

private def classWeight (a b c : ℤ) : ℕ :=
  if a<0 ∨ b<0 ∨ c<0 ∨ (a=0 ∧ b=0 ∧ c=0) then 0
  else if (a=0 ∧ b=0) ∨ (a=0 ∧ c=0) ∨ (b=0 ∧ c=0) then 1
  else if a=0 ∨ b=0 ∨ c=0 then 3 else 6

private theorem finite_mask : ∀ (flip : Bool) (a b c : Fin 3),
    (∑ s : Fin 6, if mask flip a b c s then 1 else 0) = classWeight (val a) (val b) (val c) := by
  decide +kernel

private theorem near_all (f : Bool) (s : Fin 6) (u : ℤ) :
    (0 < 3*u+oriented f (dx s) ↔ 0 < 3*val (trit u)+oriented f (dx s)) ∧
    (0 < 3*u+oriented f (dy s) ↔ 0 < 3*val (trit u)+oriented f (dy s)) ∧
    (0 < 3*u+oriented f (-dx s-dy s) ↔ 0 < 3*val (trit u)+oriented f (-dx s-dy s)) := by
  refine ⟨near _ _ ?_ ?_, near _ _ ?_ ?_, near _ _ ?_ ?_⟩ <;>
    cases f <;> fin_cases s <;> decide +kernel

private theorem val_neg (a : ℤ) : val (trit a)<0 ↔ a<0 := by
  unfold trit; split_ifs <;> norm_num [val] <;> omega

private theorem val_zero (a : ℤ) : val (trit a)=0 ↔ a=0 := by
  unfold trit; split_ifs <;> norm_num [val] <;> omega

private theorem classWeight_trit (a b c : ℤ) :
    classWeight (val (trit a)) (val (trit b)) (val (trit c)) = classWeight a b c := by
  simp only [classWeight,val_neg,val_zero]

private def weight (q : Tile) (x y : ℤ) : ℕ := ∑ s : Fin 6, if probe q x y s then 1 else 0

private theorem canonical_weight (f : Bool) (a b c : ℤ) :
    (∑ s : Fin 6, if (0 < 3*a+oriented f (dx s) ∧ 0 < 3*b+oriented f (dy s) ∧
        0 < 3*c+oriented f (-dx s-dy s)) then 1 else 0) = classWeight a b c := by
  rw [← classWeight_trit, ← finite_mask f]
  apply sum_congr rfl
  intro s _
  simp only [mask, ← (near_all f s a).1, ← (near_all f s b).2.1, ← (near_all f s c).2.2]

def StrictlyInside (q : Tile) (x y : ℤ) : Prop :=
  if 0 ≤ q.d then q.a < x ∧ q.b < y ∧ x+y < q.a+q.b+q.d
  else x < q.a ∧ y < q.b ∧ q.a+q.b+q.d < x+y

instance (q : Tile) (x y : ℤ) : Decidable (StrictlyInside q x y) := by
  unfold StrictlyInside; split <;> infer_instance

private theorem weight_spec (q : Tile) (nz : q.d ≠ 0) (x y : ℤ) :
    weight q x y = (if atVertex q x y then 1 else 0) +
      (if OnOpenSide q x y then 3 else 0) + (if StrictlyInside q x y then 6 else 0) := by
  by_cases h : 0 ≤ q.d
  · have hw : weight q x y = classWeight (x-q.a) (y-q.b) (q.a+q.b+q.d-x-y) := by
      rw [← canonical_weight false]
      apply sum_congr rfl
      intro s _
      simp only [probe,hit,if_pos h,oriented,Bool.false_eq_true,if_false]
      split_ifs <;> omega
    rw [hw]
    clear hw
    by_cases v : atVertex q x y <;> by_cases e : OnOpenSide q x y <;>
      by_cases i : StrictlyInside q x y
    all_goals simp only [v,e,i,if_true,if_false]
    all_goals simp only [OnOpenSide,StrictlyInside,insideLattice,if_pos h,atVertex] at v e i
    all_goals unfold classWeight
    all_goals split_ifs <;> omega
  · have hw : weight q x y = classWeight (q.a-x) (q.b-y) (x+y-(q.a+q.b+q.d)) := by
      rw [← canonical_weight true]
      apply sum_congr rfl
      intro s _
      simp only [probe,hit,if_neg h,oriented,if_true]
      split_ifs <;> omega
    rw [hw]
    clear hw
    by_cases v : atVertex q x y <;> by_cases e : OnOpenSide q x y <;>
      by_cases i : StrictlyInside q x y
    all_goals simp only [v,e,i,if_true,if_false]
    all_goals simp only [OnOpenSide,StrictlyInside,insideLattice,if_neg h,atVertex] at v e i
    all_goals unfold classWeight
    all_goals split_ifs <;> omega

private theorem table_weight {D n : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T) (x y : ℤ) :
    (∑ i, weight (T i) x y) = weight ⟨0,0,D⟩ x y := by
  unfold weight
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  by_cases outer : probe ⟨0,0,D⟩ x y s
  · obtain ⟨j,hj⟩ := cover_probe C outer
    have eq (i : Fin n) : probe (T i) x y s ↔ i = j := by
      refine ⟨fun hi => ?_, fun h => h ▸ hj⟩
      by_contra ne
      exact probe_unique (C.separated i j ne) hi hj
    simp [eq,outer]
  · have nn (i : Fin n) : ¬probe (T i) x y s := fun hi => outer (outer_probe (C.bounded i) hi)
    simp [nn,outer]

private theorem count_ind {n : ℕ} (f : Fin n → Prop) [DecidablePred f] (v : ℕ) :
    (∑ i, if f i then v else 0) = (univ.filter f).card * v := by
  rw [← sum_filter]
  simp

/-- Six probes partition the angular contribution from each row. A corner contributes one,
an open side three, and an interior six. -/
private theorem valence_identity {D n : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T) (x y : ℤ) :
    (univ.filter (fun i => atVertex (T i) x y)).card +
      3*(univ.filter (fun i => OnOpenSide (T i) x y)).card +
      6*(univ.filter (fun i => StrictlyInside (T i) x y)).card =
      weight ⟨0,0,D⟩ x y := by
  have h := table_weight C x y
  simp_rw [weight_spec _ (C.nonzero _) x y] at h
  simp only [sum_add_distrib,count_ind,mul_one] at h
  simpa only [Nat.mul_comm] using h

private theorem outer_interior {D : ℕ} {x y : ℤ} (hx : 0<x) (hy : 0<y) (hs : x+y<D) :
    weight ⟨0,0,D⟩ x y = 6 := by
  have nz : (D:ℤ) ≠ 0 := by omega
  rw [weight_spec _ nz]
  simp [atVertex, OnOpenSide, insideLattice, StrictlyInside, hx,hy,hs]
  all_goals omega

private theorem outer_edge {D : ℕ} {x y : ℤ} (bd : OnOpenSide ⟨0,0,D⟩ x y) :
    weight ⟨0,0,D⟩ x y = 3 := by
  obtain ⟨hi,hn,line⟩ := bd
  have side : OnOpenSide (⟨0,0,D⟩ : Tile) x y := ⟨hi,hn,line⟩
  simp only [insideLattice, Int.natCast_nonneg, if_true, zero_add] at hi
  have nz : (D:ℤ) ≠ 0 := by
    simp only [atVertex,zero_add] at hn
    omega
  have no : ¬StrictlyInside ⟨0,0,D⟩ x y := by
    simp only [StrictlyInside,Int.natCast_nonneg,if_true,zero_add]
    simp only [zero_add] at line
    omega
  rw [weight_spec _ nz]
  simp only [if_neg hn,if_pos side,if_neg no]

/-- The six angular sectors at an interior lattice point are partitioned among its incident tiles. -/
theorem interior_angle_budget {D n : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T)
    (x y : ℤ) (hx : 0 < x) (hy : 0 < y) (hs : x+y < D) :
    (univ.filter (fun i => atVertex (T i) x y)).card +
      3*(univ.filter (fun i => OnOpenSide (T i) x y)).card +
      6*(univ.filter (fun i => StrictlyInside (T i) x y)).card = 6 :=
  (valence_identity C x y).trans (outer_interior hx hy hs)

/-- At an open point of an outer side, the incident tiles partition three angular sectors. -/
theorem outer_side_angle_budget {D n : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T)
    (x y : ℤ) (boundary : OnOpenSide (⟨0,0,D⟩ : Tile) x y) :
    (univ.filter (fun i => atVertex (T i) x y)).card +
      3*(univ.filter (fun i => OnOpenSide (T i) x y)).card +
      6*(univ.filter (fun i => StrictlyInside (T i) x y)).card = 3 :=
  (valence_identity C x y).trans (outer_edge boundary)

/-- At an interior T-junction precisely three tile corners meet one open tile side. -/
theorem interior_junction_valence {D n : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T)
    (x y : ℤ) (hx : 0 < x) (hy : 0 < y) (hs : x+y < D)
    (corner : ∃ i, atVertex (T i) x y) (side : ∃ i, OnOpenSide (T i) x y) :
    (univ.filter (fun i => atVertex (T i) x y)).card = 3 ∧
    (univ.filter (fun i => OnOpenSide (T i) x y)).card = 1 := by
  have h := interior_angle_budget C x y hx hy hs
  have cp : 0 < (univ.filter (fun i => atVertex (T i) x y)).card := by
    obtain ⟨i,hi⟩ := corner
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have sp : 0 < (univ.filter (fun i => OnOpenSide (T i) x y)).card := by
    obtain ⟨i,hi⟩ := side
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  omega

/-- A point on an open outer side that is a corner of any tile is a corner of three tiles. -/
theorem outer_side_corner_valence_of_pos {D n : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T)
    (x y : ℤ) (boundary : OnOpenSide (⟨0,0,D⟩ : Tile) x y)
    (positive : 0 < (univ.filter (fun i => atVertex (T i) x y)).card) :
    (univ.filter (fun i => atVertex (T i) x y)).card = 3 := by
  have h := outer_side_angle_budget C x y boundary
  omega

end TriLower.JunctionValence

#print axioms TriLower.JunctionValence.interior_junction_valence
#print axioms TriLower.JunctionValence.outer_side_corner_valence_of_pos
