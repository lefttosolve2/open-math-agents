import OMAStatements.S_mo_442142

-- Problem: Are semilinear sets piecewise periodic?
-- Upstream: formal-conjectures statements/mo-442142.lean:0
-- Credit: @apullin

/-!
A proper linear set is described by sign and integrality tests in a rational basis.
Homogenize the sign tests and partition the orthant into simplicial relative interiors
on which every sign is constant. At height one, fix the finitely many values of the
bounded coordinates. The resulting lattice boxes split into closed cones with
lattice apices by induction on the number of free coordinates. Scaling the rays
makes the integrality tests periodic, and taking coefficient floors gives a finite
pattern in the required half-open cell.
-/

open scoped BigOperators Pointwise
open Set Module

namespace Mo442142

abbrev Vec (n : ℕ) := Fin n → ℕ

def qvec {ι : Type} : (ι → ℕ) →+ (ι → ℚ) := (Nat.castAddMonoidHom ℚ).compLeft ι

@[simp] theorem qvec_apply {ι : Type} (x : ι → ℕ) (i : ι) : qvec x i = x i := rfl

def steps {ι : Type} [Fintype ι] {n : ℕ}
    (v : ι → Vec n) (k : ι → ℕ) : Vec n := fun i => ∑ j, k j * v j i

@[simp] theorem steps_apply {ι : Type} [Fintype ι] {n : ℕ}
    (v : ι → Vec n) (k : ι → ℕ) (i : Fin n) : steps v k i = ∑ j, k j * v j i := rfl

open OMA.S_mo_442142

theorem region_add_steps {n : ℕ} (P : ConePiece n) {a : Vec n}
    (ha : a ∈ P.region (Ici 0)) (k : Fin P.numRays → ℕ) :
    a + steps P.ray k ∈ P.region (Ici 0) := by
  obtain ⟨r, hr, he⟩ := ha
  refine ⟨fun j => r j + k j, fun j => Set.mem_Ici.mpr (add_nonneg (Set.mem_Ici.mp (hr j)) (Nat.cast_nonneg _)), fun i => ?_⟩
  simp only [Pi.add_apply, steps_apply, Nat.cast_add, Nat.cast_sum, Nat.cast_mul,
    add_mul, Finset.sum_add_distrib, he i, add_assoc]

theorem region_floor {n : ℕ} (P : ConePiece n) {x : Vec n}
    (hx : x ∈ P.region (Ici 0)) :
    ∃ a ∈ P.region (Ico 0 1), ∃ k, x = a + steps P.ray k := by
  obtain ⟨r, hr, he⟩ := hx
  let k : Fin P.numRays → ℕ := fun j => ⌊r j⌋₊
  have hlow (j) : (k j : ℝ) ≤ r j := Nat.floor_le (hr j)
  have hhigh (j) : r j < (k j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hb (i : Fin n) : steps P.ray k i ≤ x i := by
    exact_mod_cast (show (steps P.ray k i : ℝ) ≤ x i by
      simp only [steps_apply, Nat.cast_sum, Nat.cast_mul, he i]
      exact (Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hlow j) (Nat.cast_nonneg _)).trans
        (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  refine ⟨fun i => x i - steps P.ray k i, ⟨fun j => r j - k j, fun j => ?_, fun i => ?_⟩,
    k, funext fun i => (Nat.sub_add_cancel (hb i)).symm⟩
  · exact ⟨sub_nonneg.mpr (hlow j), sub_lt_iff_lt_add'.mpr (hhigh j)⟩
  · change ((x i - steps P.ray k i : ℕ) : ℝ) = _
    rw [Nat.cast_sub (hb i)]
    simp only [steps_apply, Nat.cast_sum, Nat.cast_mul, he i,
      sub_mul, Finset.sum_sub_distrib, add_sub_assoc]

theorem cell_finite {n : ℕ} (P : ConePiece n) : (P.region (Ico 0 1)).Finite := by
  let b : Vec n := P.apex + steps P.ray (fun _ => 1)
  refine (Set.finite_Iic b).subset ?_
  rintro a ⟨r, hr, he⟩ i
  exact_mod_cast (show (a i : ℝ) ≤ (b i : ℝ) by
    simp only [b, Pi.add_apply, steps_apply, Nat.cast_add, Nat.cast_sum, he i,
      one_mul, add_le_add_iff_left]
    exact Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (Nat.cast_nonneg _) (hr j).2.le)

theorem periodicSet_semilinear {n : ℕ} (P : ConePiece n) :
    IsSemilinearSet P.periodicSet := by
  classical
  have he : P.periodicSet =
      ⋃ a ∈ P.pattern, {x : Vec n | ∃ k, x = a + steps P.ray k} := by
    ext x
    simp only [ConePiece.periodicSet, mem_iUnion, mem_ofPred_eq]
    constructor
    · exact fun ⟨a, ha, k, hk⟩ => ⟨a, ha, k, funext hk⟩
    · exact fun ⟨a, ha, k, hk⟩ => ⟨a, ha, k, congr_fun hk⟩
  rw [he]
  refine IsSemilinearSet.biUnion_finset fun a _ => IsLinearSet.isSemilinearSet ?_
  rw [Nat.isLinearSet_iff_exists_matrix]
  refine ⟨a, P.numRays, fun i j => P.ray j i, ?_⟩
  ext x
  simp only [mem_ofPred_eq]
  apply exists_congr
  intro k
  rw [eq_comm]
  have e : steps P.ray k = Matrix.mulVec (fun i j => P.ray j i) k := by
    funext i
    simp [steps, Matrix.mulVec, dotProduct, mul_comm]
  rw [e]

def Partition {α I : Type} (R : I → Set α) (S : Set α) : Prop :=
  (∀ i, R i ⊆ S) ∧ ∀ x ∈ S, ∃! i, x ∈ R i

theorem Partition.comp {α I : Type} {J : I → Type}
    {R : I → Set α} {S : Set α} {T : ∀ i, J i → Set α}
    (hR : Partition R S) (hT : ∀ i, Partition (T i) (R i)) :
    Partition (fun j : Σ i, J i => T j.1 j.2) S := by
  refine ⟨fun ⟨i,j⟩ => ((hT i).1 j).trans (hR.1 i), fun x hx => ?_⟩
  obtain ⟨i, hi, hui⟩ := hR.2 x hx
  obtain ⟨j, hj, huj⟩ := (hT i).2 x hi
  refine ⟨⟨i,j⟩, hj, ?_⟩
  rintro ⟨i',j'⟩ hj'
  obtain rfl : i' = i := hui _ ((hT i').1 j' hj')
  obtain rfl : j' = j := huj _ hj'
  rfl

theorem Partition.fiber {α β : Type} (S : Set α) (code : α → β) :
    Partition (fun b : code '' S => {x | x ∈ S ∧ code x = b.1}) S := by
  refine ⟨fun _ _ h => h.1, fun x hx => ?_⟩
  exact ⟨⟨code x, mem_image_of_mem _ hx⟩, ⟨hx, rfl⟩, fun b hb => Subtype.ext hb.2.symm⟩

theorem impose_pattern {n : ℕ} (P : ConePiece n) (X : Set (Vec n))
    (h : ∀ a ∈ P.region (Ici 0), ∀ k, (a ∈ X ↔ a + steps P.ray k ∈ X)) :
    ∃ A : Finset (Vec n), (∀ a ∈ A, a ∈ P.region (Ico 0 1)) ∧
        X ∩ P.region (Ici 0) = { P with pattern := A }.periodicSet := by
  classical
  have hf : (X ∩ P.region (Ico 0 1)).Finite := (cell_finite P).subset inter_subset_right
  have hw : P.region (Ico 0 1) ⊆ P.region (Ici 0) := by
    rintro a ⟨r, hr, he⟩
    exact ⟨r, fun j => (hr j).1, he⟩
  refine ⟨hf.toFinset, fun a ha => (hf.mem_toFinset.mp ha).2, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha, k, rfl⟩ := region_floor P hx.2
    exact ⟨a, hf.mem_toFinset.mpr ⟨(h a (hw ha) k).mpr hx.1, ha⟩, k, fun _ => rfl⟩
  · rintro ⟨a, ha, k, he⟩
    have ha' : a ∈ X ∩ P.region (Ico 0 1) := hf.mem_toFinset.mp ha
    have e : x = a + steps P.ray k := funext he
    rw [e]
    exact ⟨(h a (hw ha'.2) k).mp ha'.1, region_add_steps P (hw ha'.2) k⟩


abbrev QVec (d : ℕ) := Fin d → ℚ
abbrev Form (d : ℕ) := QVec d →ₗ[ℚ] ℚ

theorem sum_smul_single {d : ℕ} (x : QVec d) :
    (∑ j, x j • Pi.single j (1 : ℚ)) = x := by
  funext i
  simp [Finset.sum_apply, Pi.single_apply, mul_ite]

theorem linear_eval_sum {d : ℕ} {M : Type} [AddCommMonoid M] [Module ℚ M]
    (f : QVec d →ₗ[ℚ] M) (x : QVec d) :
    f x = ∑ j, x j • f (Pi.single j 1) := by
  simp_rw [← map_smul, ← map_sum, sum_smul_single]

theorem clear_denoms {I : Type} [Fintype I] (a : I → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ i, ∃ k : ℤ, (D : ℚ) * a i = k := by
  let D : ℕ := ∏ i, (a i).den
  refine ⟨D, Finset.prod_pos fun i _ => (a i).den_pos, fun i => ?_⟩
  have hd : (a i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  obtain ⟨k, hk⟩ := hd
  refine ⟨(k : ℤ) * (a i).num, ?_⟩
  have hn : ((a i).den : ℚ) ≠ 0 := by exact_mod_cast (a i).den_nz
  have hm : a i * ((a i).den : ℚ) = (a i).num :=
    (eq_div_iff hn).mp (Rat.num_div_den (a i)).symm
  rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  rw [mul_comm ((a i).den : ℚ), mul_assoc, mul_comm _ (a i), hm]

theorem form_bounded_values {d : ℕ} (f : Form d) (a b : ℚ) :
    {q | ∃ x : Vec d, f (qvec x) = q ∧ a ≤ q ∧ q ≤ b}.Finite := by
  obtain ⟨D, hD, h⟩ := clear_denoms (fun i => f (Pi.single i 1))
  choose z hz using h
  have hDp : 0 < (D : ℚ) := by exact_mod_cast hD
  refine ((finite_Icc ⌈(D : ℚ) * a⌉ ⌊(D : ℚ) * b⌋).image
    (fun k : ℤ => (k : ℚ) / D)).subset ?_
  rintro q ⟨x, rfl, ha, hb⟩
  let k : ℤ := ∑ i, (x i : ℤ) * z i
  have hk : (k : ℚ) = (D : ℚ) * f (qvec x) := by
    rw [linear_eval_sum f, Finset.mul_sum]
    simp only [k, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ← hz, qvec_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨k, ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩, ?_⟩
  · rw [hk]
    exact mul_le_mul_of_nonneg_left ha hDp.le
  · rw [hk]
    exact mul_le_mul_of_nonneg_left hb hDp.le
  · change (k : ℚ) / D = f (qvec x)
    rw [hk]
    exact mul_div_cancel_left₀ _ hDp.ne'

structure Cell (d : ℕ) where
  map : QVec d ≃ₗ[ℚ] QVec d
  active : Finset (Fin d)
  nonneg : ∀ i j, 0 ≤ map (Pi.single i 1) j

noncomputable def Cell.ray {d : ℕ} (C : Cell d) (i : Fin d) : QVec d :=
  C.map (Pi.single i 1)

def Cell.coord {d : ℕ} (C : Cell d) (i : Fin d) : Form d :=
  (LinearMap.proj i).comp C.map.symm.toLinearMap

@[simp] theorem Cell.coord_apply {d : ℕ} (C : Cell d) (i : Fin d) (x : QVec d) :
    C.coord i x = C.map.symm x i := rfl

@[simp] theorem Cell.coord_ray {d : ℕ} (C : Cell d) (i j : Fin d) :
    C.coord i (C.ray j) = if i = j then 1 else 0 := by
  simp [Cell.ray, Pi.single_apply]

theorem Cell.repr {d : ℕ} (C : Cell d) (x : QVec d) :
    x = ∑ j, C.coord j x • C.ray j := by
  simpa only [Cell.ray, Cell.coord_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using
    linear_eval_sum C.map.toLinearMap (C.map.symm x)

def Cell.region {d : ℕ} (C : Cell d) : Set (QVec d) :=
  {x | ∀ i, if i ∈ C.active then 0 < C.coord i x else C.coord i x = 0}

theorem Cell.coord_nonneg {d : ℕ} {C : Cell d} {x : QVec d}
    (hx : x ∈ C.region) (i : Fin d) : 0 ≤ C.coord i x := by
  by_cases hi : i ∈ C.active
  · exact (show 0 < C.coord i x by simpa [hi] using hx i).le
  · rw [show C.coord i x = 0 by simpa [hi] using hx i]

def shearMap {d : ℕ} (p q : Fin d) (a : ℚ) : QVec d →ₗ[ℚ] QVec d :=
  LinearMap.id + (LinearMap.proj p).smulRight (a • Pi.single q (1 : ℚ))

theorem shearMap_apply {d : ℕ} (p q i : Fin d) (a : ℚ) (x : QVec d) :
    shearMap p q a x i = x i + (if i = q then a * x p else 0) := by
  simp [shearMap, Pi.single_apply, mul_ite, mul_comm]

noncomputable def shearEquiv {d : ℕ} {p q : Fin d} (hpq : p ≠ q) (a : ℚ) :
    QVec d ≃ₗ[ℚ] QVec d := by
  refine LinearEquiv.ofLinearMap (shearMap p q a) (shearMap p q (-a)) ?_ ?_
  all_goals
    ext x i
    by_cases hi : i = q
    · subst i
      simp [shearMap_apply, hpq]
    · simp [shearMap_apply, hi]

theorem shearEquiv_apply {d : ℕ} {p q : Fin d} (hpq : p ≠ q) (a : ℚ) (x : QVec d) :
    shearEquiv hpq a x = shearMap p q a x := rfl

theorem shearEquiv_symm_apply {d : ℕ} {p q : Fin d} (hpq : p ≠ q) (a : ℚ) (x : QVec d) :
    (shearEquiv hpq a).symm x = shearMap p q (-a) x := rfl

theorem shear_single {d : ℕ} {p q : Fin d} (hpq : p ≠ q) (a : ℚ) (i : Fin d) :
    shearEquiv hpq a (Pi.single i 1) =
      Pi.single i 1 + if i = p then a • Pi.single q (1 : ℚ) else 0 := by
  by_cases hi : i = p
  · subst i
    ext j
    simp [shearEquiv_apply, shearMap_apply, Pi.single_apply, mul_ite]
  · ext j
    simp [shearEquiv_apply, shearMap_apply, Pi.single_apply, hi, Ne.symm hi]

noncomputable def Cell.shear {d : ℕ} (C : Cell d) {p q : Fin d} (hpq : p ≠ q)
    {a : ℚ} (ha : 0 ≤ a) (face : Bool) : Cell d where
  map := (shearEquiv hpq a).trans C.map
  active := if face then C.active.erase q else C.active
  nonneg := fun i j => by
    change 0 ≤ C.map (shearEquiv hpq a (Pi.single i 1)) j
    by_cases hi : i = p
    · subst i
      simp only [shear_single, ↓reduceIte, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      exact add_nonneg (C.nonneg _ _) (mul_nonneg ha (C.nonneg _ _))
    · simpa [shear_single, hi] using C.nonneg i j

theorem Cell.shear_ray {d : ℕ} (C : Cell d) {p q : Fin d} (hpq : p ≠ q)
    {a : ℚ} (ha : 0 ≤ a) (face : Bool) (i : Fin d) :
    (C.shear hpq ha face).ray i = C.ray i + if i = p then a • C.ray q else 0 := by
  change C.map (shearEquiv hpq a (Pi.single i 1)) = _
  by_cases hi : i = p <;> simp [shear_single, hi, Cell.ray]

theorem Cell.shear_coord {d : ℕ} (C : Cell d) {p q : Fin d} (hpq : p ≠ q)
    {a : ℚ} (ha : 0 ≤ a) (face : Bool) (i : Fin d) (x : QVec d) :
    (C.shear hpq ha face).coord i x =
      C.coord i x - if i = q then a * C.coord p x else 0 := by
  change (shearEquiv hpq a).symm (C.map.symm x) i = _
  by_cases hi : i = q <;> simp [shearEquiv_symm_apply, shearMap_apply, hi, sub_eq_add_neg]

theorem Cell.shear_mem {d : ℕ} (C : Cell d) {p q : Fin d} (hpq : p ≠ q)
    (hp : p ∈ C.active) (hq : q ∈ C.active) {a : ℚ} (ha : 0 < a)
    (face : Bool) (x : QVec d) :
    x ∈ (C.shear hpq ha.le face).region ↔
      x ∈ C.region ∧ (if face then C.coord q x - a * C.coord p x = 0
        else 0 < C.coord q x - a * C.coord p x) := by
  have hother (i : Fin d) (hi : i ≠ q) :
      (if i ∈ (C.shear hpq ha.le face).active then 0 < (C.shear hpq ha.le face).coord i x
        else (C.shear hpq ha.le face).coord i x = 0) ↔
      (if i ∈ C.active then 0 < C.coord i x else C.coord i x = 0) := by
    simp only [Cell.shear_coord, if_neg hi, sub_zero]
    cases face <;> simp [Cell.shear, hi]
  have hhere :
      (if q ∈ (C.shear hpq ha.le face).active then 0 < (C.shear hpq ha.le face).coord q x
        else (C.shear hpq ha.le face).coord q x = 0) ↔
      (if face then C.coord q x - a * C.coord p x = 0
        else 0 < C.coord q x - a * C.coord p x) := by
    simp only [Cell.shear_coord]
    cases face <;> simp [Cell.shear, hq]
  constructor
  · intro hx
    have hh := hhere.mp (hx q)
    have hpp : 0 < C.coord p x := by simpa [hp] using (hother p hpq).mp (hx p)
    refine ⟨fun i => ?_, hh⟩
    by_cases hi : i = q
    · subst i
      have hprod := mul_pos ha hpp
      simp only [hq, ↓reduceIte]
      cases face <;> simp only [Bool.false_eq_true, if_false, if_true] at hh <;> linarith
    · exact (hother i hi).mp (hx i)
  · rintro ⟨hx, hv⟩ i
    by_cases hi : i = q
    · subst i
      exact hhere.mpr hv
    · exact (hother i hi).mpr (hx i)

def SignMatch {d : ℕ} (f : Form d) (x y : QVec d) : Prop :=
  (0 ≤ f x ↔ 0 ≤ f y) ∧ (f x = 0 ↔ f y = 0)

def Cell.stable {d : ℕ} (C : Cell d) (f : Form d) : Prop :=
  ∀ x ∈ C.region, ∀ y ∈ C.region, SignMatch f x y

theorem Cell.form_eq {d : ℕ} (C : Cell d) (f : Form d) {x : QVec d}
    (hx : x ∈ C.region) : f x = ∑ j ∈ C.active, C.coord j x * f (C.ray j) := by
  calc
    f x = ∑ j, C.coord j x * f (C.ray j) := by
      conv_lhs => rw [C.repr x, map_sum]
      simp only [map_smul, smul_eq_mul]
    _ = _ := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      rw [show C.coord j x = 0 by simpa [hj] using hx j, zero_mul]

theorem Cell.stable_of_no_mix {d : ℕ} (C : Cell d) (f : Form d)
    (h : ¬ ∃ p ∈ C.active, ∃ q ∈ C.active, 0 < f (C.ray p) ∧ f (C.ray q) < 0) :
    C.stable f := by
  by_cases hp : ∃ p ∈ C.active, 0 < f (C.ray p)
  · obtain ⟨p, hp, hpos⟩ := hp
    have hnonneg (j) (hj : j ∈ C.active) : 0 ≤ f (C.ray j) :=
      le_of_not_gt fun hneg => h ⟨p, hp, j, hj, hpos, hneg⟩
    have hh (x) (hx : x ∈ C.region) : 0 < f x := by
      rw [C.form_eq f hx]
      apply Finset.sum_pos' (fun j hj => mul_nonneg (C.coord_nonneg hx j) (hnonneg j hj))
      exact ⟨p, hp, mul_pos (by simpa [hp] using hx p) hpos⟩
    intro x hx y hy
    exact ⟨iff_of_true (hh x hx).le (hh y hy).le,
      iff_of_false (hh x hx).ne' (hh y hy).ne'⟩
  · have hnonpos (j) (hj : j ∈ C.active) : f (C.ray j) ≤ 0 :=
      le_of_not_gt fun hpos => hp ⟨j, hj, hpos⟩
    by_cases hq : ∃ q ∈ C.active, f (C.ray q) < 0
    · obtain ⟨q, hq, hneg⟩ := hq
      have hh (x) (hx : x ∈ C.region) : f x < 0 := by
        rw [C.form_eq f hx]
        apply Finset.sum_neg' (fun j hj => mul_nonpos_of_nonneg_of_nonpos
          (C.coord_nonneg hx j) (hnonpos j hj))
        exact ⟨q, hq, mul_neg_of_pos_of_neg (by simpa [hq] using hx q) hneg⟩
      intro x hx y hy
      exact ⟨iff_of_false (hh x hx).not_ge (hh y hy).not_ge,
        iff_of_false (hh x hx).ne (hh y hy).ne⟩
    · have hh (x) (hx : x ∈ C.region) : f x = 0 := by
        rw [C.form_eq f hx]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [le_antisymm (hnonpos j hj) (le_of_not_gt fun hn => hq ⟨j, hj, hn⟩), mul_zero]
      intro x hx y hy
      simp [SignMatch, hh x hx, hh y hy]

noncomputable def Cell.size {d : ℕ} (C : Cell d) (f : Form d) : ℕ := by
  classical
  exact (C.active.filter fun i => f (C.ray i) ≠ 0).card

theorem Cell.size_shear_lt {d : ℕ} (C : Cell d) (f : Form d) {p q : Fin d}
    (hpq : p ≠ q) (hp : p ∈ C.active) (hfp : f (C.ray p) ≠ 0)
    {a : ℚ} (ha : 0 ≤ a) (hzero : f (C.ray p + a • C.ray q) = 0) (face : Bool) :
    (C.shear hpq ha face).size f < C.size f := by
  classical
  let S := C.active.filter fun i => f (C.ray i) ≠ 0
  have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hp, hfp⟩
  have hs : ((C.shear hpq ha face).active.filter
      fun i => f ((C.shear hpq ha face).ray i) ≠ 0) ⊆ S.erase p := by
    intro i hi
    obtain ⟨hi, hz⟩ := Finset.mem_filter.mp hi
    have hn : i ≠ p := by
      rintro rfl
      apply hz
      simpa [C.shear_ray] using hzero
    rw [C.shear_ray, if_neg hn, add_zero] at hz
    refine Finset.mem_erase.mpr ⟨hn, Finset.mem_filter.mpr ⟨?_, hz⟩⟩
    cases face
    · exact hi
    · exact Finset.mem_of_mem_erase hi
  exact (Finset.card_le_card hs).trans_lt (Finset.card_lt_card (Finset.erase_ssubset hpS))

/-- Split a simplicial relative interior along a shear in two chosen ray coordinates. -/
theorem Cell.split {d : ℕ} (C : Cell d) (f : Form d) {p q : Fin d}
    (hp : p ∈ C.active) (hq : q ∈ C.active)
    (hfp : 0 < f (C.ray p)) (hfq : f (C.ray q) < 0) :
    ∃ A : Option Bool → Cell d, Partition (fun i => (A i).region) C.region ∧
      ∀ i, (A i).size f < C.size f := by
  have hpq : p ≠ q := by
    rintro rfl
    exact hfp.not_gt hfq
  let a := f (C.ray p) / (- f (C.ray q))
  have ha : 0 < a := div_pos hfp (neg_pos.mpr hfq)
  have ha' : 0 < a⁻¹ := inv_pos.mpr ha
  have hzero : f (C.ray p + a • C.ray q) = 0 := by
    simp only [map_add, map_smul, smul_eq_mul, a]
    rw [div_mul_eq_mul_div, div_neg, mul_comm (f (C.ray p)), mul_div_cancel_left₀ _ hfq.ne]
    exact add_neg_cancel _
  have hzero' : f (C.ray q + a⁻¹ • C.ray p) = 0 := by
    simp only [map_add, map_smul, smul_eq_mul] at hzero ⊢
    have hm : a⁻¹ * a = 1 := inv_mul_cancel₀ ha.ne'
    calc
      f (C.ray q) + a⁻¹ * f (C.ray p) =
          a⁻¹ * (f (C.ray p) + a * f (C.ray q)) := by
        rw [mul_add, ← mul_assoc, hm, one_mul, add_comm]
      _ = 0 := by rw [hzero, mul_zero]
  let A : Option Bool → Cell d
    | none => C.shear hpq ha.le true
    | some false => C.shear hpq ha.le false
    | some true => C.shear hpq.symm ha'.le false
  let delta (x : QVec d) := C.coord q x - a * C.coord p x
  let code (x : QVec d) : Option Bool :=
    if 0 < delta x then some false else if delta x = 0 then none else some true
  have hneg (x : QVec d) :
      0 < C.coord p x - a⁻¹ * C.coord q x ↔ delta x < 0 := by
    rw [← mul_pos_iff_of_pos_left ha, mul_sub, ← mul_assoc, mul_inv_cancel₀ ha.ne',
      one_mul]
    dsimp only [delta]
    constructor <;> intro h <;> linarith
  have hmem (x : QVec d) (i : Option Bool) :
      x ∈ (A i).region ↔ x ∈ C.region ∧ code x = i := by
    cases i with
    | none =>
      change x ∈ (C.shear hpq ha.le true).region ↔ _
      rw [C.shear_mem hpq hp hq ha]
      change (_ ∧ delta x = 0) ↔ _
      by_cases hp : 0 < delta x
      · simp [code, hp, hp.ne']
      · simp [code, hp]
    | some b =>
      cases b
      · change x ∈ (C.shear hpq ha.le false).region ↔ _
        rw [C.shear_mem hpq hp hq ha]
        change (_ ∧ 0 < delta x) ↔ _
        by_cases hp : 0 < delta x <;> simp [code, hp]
      · change x ∈ (C.shear hpq.symm ha'.le false).region ↔ _
        rw [C.shear_mem hpq.symm hq hp ha']
        change (_ ∧ 0 < C.coord p x - a⁻¹ * C.coord q x) ↔ _
        rw [hneg x]
        have hz : (¬ 0 < delta x) ∧ delta x ≠ 0 ↔ delta x < 0 := by
          constructor <;> intro h <;> grind
        by_cases hp : 0 < delta x
        · simp [code, hp, hp.not_gt]
        · by_cases he : delta x = 0
          · simp [code, he]
          · simp [code, hp, he, hz.mp ⟨hp, he⟩]
  refine ⟨A, ⟨fun i x hx => ((hmem x i).mp hx).1, fun x hx => ?_⟩, fun i => ?_⟩
  · exact ⟨code x, (hmem x _).mpr ⟨hx, rfl⟩, fun i hi => ((hmem x i).mp hi).2.symm⟩
  · cases i with
    | none => exact C.size_shear_lt f hpq hp hfp.ne' ha.le hzero true
    | some b =>
      cases b
      · exact C.size_shear_lt f hpq hp hfp.ne' ha.le hzero false
      · exact C.size_shear_lt f hpq.symm hq hfq.ne ha'.le hzero' false

/-- Continue cutting until all active rays have a common weak sign. -/
theorem Cell.refine_form {d : ℕ} (C : Cell d) (f : Form d) :
    ∃ (I : Type) (_ : Finite I) (A : I → Cell d),
      Partition (fun i => (A i).region) C.region ∧ ∀ i, (A i).stable f := by
  classical
  induction k : C.size f using Nat.strong_induction_on generalizing C with
  | h k ih =>
    by_cases hm : ∃ p ∈ C.active, ∃ q ∈ C.active, 0 < f (C.ray p) ∧ f (C.ray q) < 0
    · obtain ⟨p, hp, q, hq, hfp, hfq⟩ := hm
      obtain ⟨A, hA, hs⟩ := C.split f hp hq hfp hfq
      have hi (i : Option Bool) := ih ((A i).size f) (k ▸ hs i) (A i) rfl
      choose J hJ B hB using hi
      let (i : Option Bool) : Finite (J i) := hJ i
      exact ⟨Σ i, J i, inferInstance, fun i => B i.1 i.2,
        hA.comp fun i => (hB i).1, fun i => (hB i.1).2 i.2⟩
    · refine ⟨Unit, inferInstance, fun _ => C, ⟨fun _ => subset_rfl, fun x hx => ?_⟩,
        fun _ => C.stable_of_no_mix f hm⟩
      exact ⟨(), hx, fun i _ => Subsingleton.elim i ()⟩

theorem orthant_partition {d : ℕ} (fs : Finset (Form d)) :
    ∃ (I : Type) (_ : Finite I) (A : I → Cell d),
      Partition (fun i => (A i).region) {x | ∀ j, 0 ≤ x j} ∧
        ∀ i f, f ∈ fs → (A i).stable f := by
  classical
  induction fs using Finset.induction_on with
  | empty =>
    let A (s : Finset (Fin d)) : Cell d := ⟨LinearEquiv.refl ℚ _, s,
      fun i j => by simp [Pi.single_apply, ite_nonneg]⟩
    have hmem (s : Finset (Fin d)) (x : QVec d) :
        x ∈ (A s).region ↔ ∀ i, if i ∈ s then 0 < x i else x i = 0 := Iff.rfl
    refine ⟨_, inferInstance, A, ⟨fun s x hx i => ?_, fun x hx => ?_⟩, by simp⟩
    · exact Cell.coord_nonneg hx i
    · let s := Finset.univ.filter fun i => 0 < x i
      have hs (i : Fin d) : i ∈ s ↔ 0 < x i := by simp [s]
      refine ⟨s, (hmem s x).mpr fun i => ?_, fun t ht => ?_⟩
      · by_cases hi : i ∈ s
        · simpa [hi] using (hs i).mp hi
        · simpa [hi] using le_antisymm (le_of_not_gt (mt (hs i).mpr hi)) (hx i)
      · ext i
        rw [hs]
        have hi := (hmem t x).mp ht i
        by_cases hm : i ∈ t <;> simp_all
  | @insert f fs hf ih =>
    obtain ⟨I, hI, A, hA, hstab⟩ := ih
    let _ : Finite I := hI
    choose J hJ B hB using fun i => (A i).refine_form f
    let (i : I) : Finite (J i) := hJ i
    refine ⟨Σ i, J i, inferInstance, fun i => B i.1 i.2,
      hA.comp fun i => (hB i).1, ?_⟩
    rintro ⟨i,j⟩ g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact (hB i).2 j
    · exact fun x hx y hy =>
        hstab i g hg x ((hB i).1.1 j hx) y ((hB i).1.1 j hy)


theorem qvec_injective {n : ℕ} : Function.Injective (qvec : Vec n → QVec n) := by
  intro x y h
  funext i
  have he := congr_fun h i
  simp only [qvec_apply] at he
  exact_mod_cast he

def liftNat {n : ℕ} (x : Vec n) : Vec (n + 1) := Fin.snoc x 1

def lift {n : ℕ} (x : Vec n) : QVec (n + 1) := qvec (liftNat x)

def horiz {n : ℕ} (x : Vec n) : QVec (n + 1) := qvec (Fin.snoc x 0)

@[simp] theorem lift_last {n : ℕ} (x : Vec n) : lift x (Fin.last n) = 1 := by
  simp [lift, liftNat]

@[simp] theorem lift_castSucc {n : ℕ} (x : Vec n) (i : Fin n) :
    lift x i.castSucc = (x i : ℚ) := by simp [lift, liftNat]

@[simp] theorem horiz_last {n : ℕ} (x : Vec n) : horiz x (Fin.last n) = 0 := by
  simp [horiz]

@[simp] theorem horiz_castSucc {n : ℕ} (x : Vec n) (i : Fin n) :
    horiz x i.castSucc = (x i : ℚ) := by simp [horiz]

def affineForm {n : ℕ} (f : Form n) (a : Vec n) : Form (n + 1) :=
  f.comp (LinearMap.funLeft ℚ ℚ Fin.castSucc) -
    (f (qvec a)) • LinearMap.proj (Fin.last n)

@[simp] theorem affineForm_lift {n : ℕ} (f : Form n) (a x : Vec n) :
    affineForm f a (lift x) = f (qvec x - qvec a) := by
  have he : lift x ∘ Fin.castSucc = qvec x := by ext i; simp
  simp [affineForm, LinearMap.funLeft, he]

def IsIntegral (q : ℚ) : Prop := ∃ k : ℤ, q = (k : ℚ)

theorem integral_congr {x y : ℚ} (h : IsIntegral (y - x)) :
    IsIntegral x ↔ IsIntegral y := by
  obtain ⟨a, ha⟩ := h
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b + a, by push_cast; linarith⟩
  · rintro ⟨b, hb⟩
    exact ⟨b - a, by push_cast; linarith⟩

theorem exists_nat_iff {x : ℚ} :
    (∃ k : ℕ, x = (k : ℚ)) ↔ 0 ≤ x ∧ IsIntegral x := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨Nat.cast_nonneg _, (k : ℤ), by simp⟩
  · rintro ⟨h, k, rfl⟩
    have hk : 0 ≤ k := by exact_mod_cast h
    exact ⟨k.toNat, by exact_mod_cast (Int.toNat_of_nonneg hk).symm⟩

/-- Clearing denominators and splitting integer coefficients into positive and negative
parts transports independence of the natural periods to the rational vector space.
Compare Mathlib/ModelTheory/Arithmetic/Presburger/Semilinear/Basic.lean. -/
theorem qvec_indep {n : ℕ} {s : Set (Vec n)} (hs : LinearIndepOn ℕ id s) :
    LinearIndepOn ℚ (qvec : Vec n →+ QVec n) s := by
  rw [LinearIndepOn, ← LinearIndependent.iff_fractionRing ℤ ℚ, ← LinearIndepOn,
    linearIndepOn_iff'']
  intro t f ht _ he i hi
  have ht' := linearIndepOn_finset_iffₛ.mp (hs.mono ht)
  have he' : (∑ j ∈ t, (f j).toNat • j) = ∑ j ∈ t, (-f j).toNat • j := by
    apply qvec_injective
    simp only [map_sum, map_nsmul]
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib, ← he]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hh := congrArg (fun z : ℤ => z • (qvec j : QVec n)) (f j).toNat_sub_toNat_neg
    simpa only [sub_smul, natCast_zsmul] using hh
  have h := ht' (fun j => (f j).toNat) (fun j => (-f j).toNat) he' i hi
  rw [← (f i).toNat_sub_toNat_neg, h, sub_self]

theorem closure_basis {n : ℕ} {I : Type} [Fintype I]
    (B : Basis I ℚ (QVec n)) (U : Set (QVec n)) (hU : U ⊆ range B) (v : QVec n) :
    v ∈ AddSubmonoid.closure U ↔ ∀ i,
      (B i ∈ U → ∃ k : ℕ, B.coord i v = (k : ℚ)) ∧
      (B i ∉ U → B.coord i v = 0) := by
  classical
  constructor
  · intro hv
    induction hv using AddSubmonoid.closure_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hU hz
      intro i
      by_cases hi : i = j
      · subst i
        exact ⟨fun _ => ⟨1, by simp [Basis.coord_apply]⟩, fun h => (h hz).elim⟩
      · have he : B.coord i (B j) = 0 := by simp [Basis.coord_apply, hi]
        exact ⟨fun _ => ⟨0, by simp [he]⟩, fun _ => he⟩
    | zero =>
      exact fun _ => ⟨fun _ => ⟨0, by simp⟩, fun _ => by simp⟩
    | add x y _ _ hx hy =>
      intro i
      constructor
      · intro hi
        obtain ⟨a, ha⟩ := (hx i).1 hi
        obtain ⟨b, hb⟩ := (hy i).1 hi
        exact ⟨a + b, by rw [map_add, ha, hb, Nat.cast_add]⟩
      · intro hi
        rw [map_add, (hx i).2 hi, (hy i).2 hi, add_zero]
  · intro hv
    have h (i) : ∃ k : ℕ, B.coord i v = k ∧ (k = 0 ∨ B i ∈ U) := by
      by_cases hi : B i ∈ U
      · obtain ⟨k, hk⟩ := (hv i).1 hi
        exact ⟨k, hk, Or.inr hi⟩
      · exact ⟨0, by simpa using (hv i).2 hi, Or.inl rfl⟩
    choose k hk ht using h
    have he : (∑ i, k i • B i) = v := by
      conv_rhs => rw [← B.sum_repr v]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Nat.cast_smul_eq_nsmul ℚ, ← hk i]
      rfl
    rw [← he]
    refine AddSubmonoid.sum_mem _ fun i _ => ?_
    rcases ht i with h | h
    · simp [h]
    · exact (AddSubmonoid.closure U).nsmul_mem (AddSubmonoid.subset_closure h) _


def Tests {n : ℕ} (X : Set (Vec n)) (F : Finset (Form (n + 1))) : Prop :=
  ∀ x y, (∀ f ∈ F, SignMatch f (lift x) (lift y) ∧ IsIntegral (f (lift y) - f (lift x))) →
    (x ∈ X ↔ y ∈ X)

theorem proper_tests {n : ℕ} {X : Set (Vec n)} (hX : IsProperLinearSet X) :
    ∃ F, Tests X F := by
  classical
  obtain ⟨a, t, _, hi, rfl⟩ := hX
  let U : Set (QVec n) := qvec '' t
  have hi' : LinearIndepOn ℚ id U := (qvec_indep hi).id_image
  let B := Basis.extend hi'
  let I := hi'.extend (subset_univ U)
  have hU : U ⊆ range B := by
    rw [Basis.range_extend]
    exact Basis.subset_extend hi'
  let _ : Finite I := Module.Finite.finite_basis B
  let _ : Fintype I := Fintype.ofFinite I
  let f (i : I) := affineForm (B.coord i) a
  have hmem (x : Vec n) :
      x ∈ a +ᵥ (AddSubmonoid.closure t : Set (Vec n)) ↔
        ∀ i : I, (B i ∈ U → ∃ k : ℕ, f i (lift x) = k) ∧
          (B i ∉ U → f i (lift x) = 0) := by
    have he : qvec '' (AddSubmonoid.closure t : Set (Vec n)) =
        (AddSubmonoid.closure U : Set (QVec n)) := by
      rw [← AddMonoidHom.map_mclosure]
      rfl
    have hx : x ∈ a +ᵥ (AddSubmonoid.closure t : Set (Vec n)) ↔
        qvec x - qvec a ∈ AddSubmonoid.closure U := by
      change _ ↔ qvec x - qvec a ∈ (AddSubmonoid.closure U : Set (QVec n))
      rw [← he, mem_vadd_set]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, by simp [vadd_eq_add]⟩
      · rintro ⟨y, hy, hy'⟩
        exact ⟨y, hy, qvec_injective (by rw [vadd_eq_add, map_add, hy']; abel)⟩
    rw [hx, closure_basis B U hU]
    simp only [f, affineForm_lift]
    rfl
  refine ⟨Finset.univ.image f, fun x y h => ?_⟩
  rw [hmem x, hmem y]
  refine forall_congr' fun i => ?_
  obtain ⟨hs, hi''⟩ := h (f i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  simp only [exists_nat_iff]
  exact and_congr (imp_congr_right fun _ => and_congr hs.1 (integral_congr hi''))
    (imp_congr_right fun _ => hs.2)

theorem semilinear_tests {n : ℕ} {X : Set (Vec n)} (hX : IsSemilinearSet X) :
    ∃ F, Tests X F := by
  classical
  obtain ⟨S, hS, rfl⟩ := isProperSemilinearSet_iff.mp hX.isProperSemilinearSet
  clear hX
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, by simp [Tests]⟩
  | @insert s S hs ih =>
    obtain ⟨F, hF⟩ := proper_tests (hS s (Finset.mem_insert_self _ _))
    obtain ⟨G, hG⟩ := ih fun t ht => hS t (Finset.mem_insert_of_mem ht)
    refine ⟨F ∪ G, fun x y h => ?_⟩
    have h₁ := hF x y fun f hf => h f (Finset.mem_union_left _ hf)
    have h₂ := hG x y fun f hf => h f (Finset.mem_union_right _ hf)
    simp only [Finset.coe_insert, sUnion_insert, mem_union]
    exact or_congr h₁ h₂


def box {α : Type} {d : ℕ} (v : α → QVec d) (B : Fin d → Set ℚ) : Set α :=
  {x | ∀ i, v x i ∈ B i}

def upperBox {α : Type} {d : ℕ} (v : α → QVec d) (a : α) (s : Finset (Fin d)) : Set α :=
  box v fun i => if i ∈ s then Ici (v a i) else {v a i}

theorem upperBox_iff {α : Type} {d : ℕ} {v : α → QVec d} {a x : α} {s : Finset (Fin d)} :
    x ∈ upperBox v a s ↔
      (∀ i ∈ s, v a i ≤ v x i) ∧ (∀ i ∉ s, v x i = v a i) := by
  constructor
  · intro hx
    exact ⟨fun i hi => by simpa [hi] using hx i, fun i hi => by simpa [hi] using hx i⟩
  · rintro ⟨hx, he⟩ i
    by_cases hi : i ∈ s
    · simpa [hi] using hx i hi
    · simpa [hi] using he i hi

/-- In a coordinate system with only finitely many lattice values below any bound,
a box with upper sets for the free coordinates partitions into anchored closed orthants. -/
theorem box_partition {α : Type} {d : ℕ} (v : α → QVec d) (Z : Set α)
    (hfin : ∀ i b, ((fun x => v x i) '' {x ∈ Z | v x i ≤ b}).Finite)
    (s : Finset (Fin d)) (B : Fin d → Set ℚ) (hsub : box v B ⊆ Z)
    (hup : ∀ i ∈ s, IsUpperSet (B i)) (hfix : ∀ i ∉ s, ∃ b, B i = {b}) :
    ∃ (I : Type) (_ : Finite I) (A : I → α × Finset (Fin d)),
      Partition (fun i => upperBox v (A i).1 (A i).2) (box v B) ∧
      ∀ i, (A i).2 ⊆ s := by
  classical
  induction k : s.card using Nat.strong_induction_on generalizing s B with
  | h k ih =>
    by_cases hne : (box v B).Nonempty
    · obtain ⟨a, ha⟩ := hne
      let code (x : α) (i : Fin d) :=
        if i ∈ s ∧ v x i < v a i then some (v x i) else none
      let E : Set (Fin d → Option ℚ) := code '' box v B
      have hE : E.Finite := by
        let D (i : Fin d) : Set (Option ℚ) :=
          {none} ∪ some '' ((fun x => v x i) '' {x ∈ Z | v x i ≤ v a i})
        have hD (i) : (D i).Finite := (finite_singleton _).union ((hfin _ _).image _)
        refine (Finite.pi hD).subset ?_
        rintro _ ⟨x, hx, rfl⟩
        rw [mem_pi]
        intro i _
        dsimp only [code]
        split_ifs with h
        · exact Or.inr ⟨_, ⟨x, ⟨hsub hx, h.2.le⟩, rfl⟩, rfl⟩
        · exact Or.inl rfl
      let _ : Finite E := hE.to_subtype
      let free (b : E) := s.filter fun i => b.1 i = none
      let newB (b : E) (i : Fin d) : Set ℚ :=
        if i ∈ s then (b.1 i).elim (Ici (v a i)) (fun q => {q}) else B i
      have he (b : E) : box v (newB b) = {x | x ∈ box v B ∧ code x = b.1} := by
        obtain ⟨y, hy, hb⟩ := b.2
        have hl (i : Fin d) (x : α) :
            v x i ∈ newB b i ↔ v x i ∈ B i ∧ code x i = b.1 i := by
          have hc := congr_fun hb i
          by_cases hi : i ∈ s
          · cases hv : b.1 i with
            | none =>
              have hc' (z : α) : code z i = none ↔ v a i ≤ v z i := by
                by_cases hh : v z i < v a i
                · simp [code, hi, hh, not_le.mpr hh]
                · simp [code, hi, hh, le_of_not_gt hh]
              rw [hc' x]
              change v x i ∈ newB b i ↔ _
              simp only [newB, hi, if_true, hv, Option.elim, mem_Ici]
              exact ⟨fun hh => ⟨hup i hi hh (ha i), hh⟩, And.right⟩
            | some q =>
              have hc' (z : α) : code z i = some q ↔ v z i < v a i ∧ v z i = q := by
                by_cases hh : v z i < v a i <;> simp [code, hi, hh]
              have hyq := (hc' y).mp (hc.trans hv)
              have hq : q ∈ B i := hyq.2 ▸ hy i
              rw [hc' x]
              simp only [newB, hi, if_true, hv, Option.elim, mem_singleton_iff]
              exact ⟨fun e => ⟨by rw [e]; exact hq, by rw [e]; exact hyq.2 ▸ hyq.1, e⟩,
                fun h => h.2.2⟩
          · have hb' : b.1 i = none := by simpa [code, hi] using hc.symm
            simp [newB, code, hi, hb']
        ext x
        change (∀ i, v x i ∈ newB b i) ↔ x ∈ box v B ∧ code x = b.1
        simp only [hl, forall_and, funext_iff]
        rfl
      have hpart : Partition (fun b : E => box v (newB b)) (box v B) := by
        simpa only [he] using Partition.fiber (box v B) code
      have hh (b : E) : ∃ (J : Type) (_ : Finite J) (T : J → α × Finset (Fin d)),
          Partition (fun j => upperBox v (T j).1 (T j).2) (box v (newB b)) ∧
          ∀ j, (T j).2 ⊆ s := by
        have hs : free b ⊆ s := Finset.filter_subset _ _
        have hn (i : Fin d) (hi : i ∈ free b) : newB b i = Ici (v a i) := by
          obtain ⟨hi, hb⟩ := Finset.mem_filter.mp hi
          simp [newB, hi, hb]
        by_cases hab : free b = s
        · have hbox : box v (newB b) = upperBox v a s := by
            unfold upperBox
            congr 1
            funext i
            by_cases hi : i ∈ s
            · simp [hi, hn i (hab ▸ hi)]
            · obtain ⟨q, hq⟩ := hfix i hi
              have ha' : v a i = q := by simpa [hq] using ha i
              simp [newB, hi, hq, ha']
          refine ⟨Unit, inferInstance, fun _ => (a, s), ?_, fun _ => Finset.Subset.rfl⟩
          rw [hbox]
          exact ⟨fun _ => subset_rfl, fun x hx => ⟨(), hx, fun i _ => Subsingleton.elim i ()⟩⟩
        · have hlt : (free b).card < s.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs, hab⟩)
          have hhup (i) (hi : i ∈ free b) : IsUpperSet (newB b i) :=
            hn i hi ▸ isUpperSet_Ici _
          have hhfix (i) (hi : i ∉ free b) : ∃ q, newB b i = {q} := by
            by_cases hh : i ∈ s
            · cases hb : b.1 i with
              | none => exact (hi (Finset.mem_filter.mpr ⟨hh, hb⟩)).elim
              | some q => exact ⟨q, by simp [newB, hh, hb]⟩
            · simpa [newB, hh] using hfix i hh
          obtain ⟨J, hJ, T, hT, ht⟩ := ih (free b).card (hlt.trans_le k.le) (free b) (newB b)
            ((hpart.1 b).trans hsub) hhup hhfix rfl
          exact ⟨J, hJ, T, hT, fun j => (ht j).trans hs⟩
      choose J hJ T hT using hh
      let (b : E) : Finite (J b) := hJ b
      exact ⟨Σ b, J b, inferInstance, fun b => T b.1 b.2,
        hpart.comp fun b => (hT b).1, fun b => (hT b.1).2 b.2⟩
    · refine ⟨Empty, inferInstance, Empty.elim, ⟨fun i => i.elim, fun x hx => ?_⟩, fun i => i.elim⟩
      exact (hne ⟨x, hx⟩).elim

def Cell.slice {n : ℕ} (C : Cell (n + 1)) : Set (Vec n) :=
  {x | lift x ∈ C.region}

def Cell.values {n : ℕ} (C : Cell (n + 1)) (x : Vec n) : QVec (n + 1) :=
  fun j => C.coord j (lift x)

noncomputable def Cell.horizontal {n : ℕ} (C : Cell (n + 1)) : Finset (Fin (n + 1)) :=
  C.active.filter fun i => C.ray i (Fin.last n) = 0

theorem Cell.slice_finite_below {n : ℕ} (C : Cell (n + 1)) (i : Fin (n + 1)) (b : ℚ) :
    ((fun x => C.values x i) '' {x ∈ C.slice | C.values x i ≤ b}).Finite := by
  refine (form_bounded_values (C.coord i) 0 b).subset ?_
  rintro q ⟨x, hx, rfl⟩
  exact ⟨liftNat x, rfl, C.coord_nonneg hx.1 i, hx.2⟩

theorem Cell.slice_partition {n : ℕ} (C : Cell (n + 1)) :
    ∃ (I : Type) (_ : Finite I) (A : I → Vec n × Finset (Fin (n + 1))),
      Partition (fun i => upperBox C.values (A i).1 (A i).2) C.slice ∧
      ∀ i, (A i).2 ⊆ C.horizontal := by
  classical
  let s := C.horizontal
  let code (x : Vec n) (i : Fin (n + 1)) := if i ∈ s then 0 else C.values x i
  let E := code '' C.slice
  have bound (i : Fin (n + 1)) {x : Vec n} (hx : x ∈ C.slice) (hi : i ∉ s) :
      C.values x i ≤ (C.ray i (Fin.last n))⁻¹ := by
    by_cases ha : i ∈ C.active
    · have hh : 0 < C.ray i (Fin.last n) := by
        refine lt_of_le_of_ne (C.nonneg i _) ?_
        intro hzero
        exact hi (Finset.mem_filter.mpr ⟨ha, hzero.symm⟩)
      have hr := congr_fun (C.repr (lift x)) (Fin.last n)
      simp only [lift_last, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hr
      rw [← one_div]
      exact (le_div_iff₀ hh).mpr <| calc
        C.values x i * C.ray i (Fin.last n) ≤
          ∑ j, C.coord j (lift x) * C.ray j (Fin.last n) :=
          Finset.single_le_sum (fun j _ => mul_nonneg (C.coord_nonneg hx j) (C.nonneg j _))
            (Finset.mem_univ i)
        _ = 1 := hr.symm
    · have hz : C.values x i = 0 := by
        simpa [Cell.values, ha] using (show lift x ∈ C.region from hx) i
      rw [hz]
      exact inv_nonneg.mpr (C.nonneg i _)
  have hE : E.Finite := by
    let D (i : Fin (n + 1)) : Set ℚ :=
      {0} ∪ ((fun x => C.values x i) '' {x ∈ C.slice | C.values x i ≤ (C.ray i (Fin.last n))⁻¹})
    have hD (i) : (D i).Finite := (finite_singleton _).union (C.slice_finite_below i _)
    refine (Finite.pi hD).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_pi]
    intro i _
    by_cases hi : i ∈ s
    · exact Or.inl (if_pos hi)
    · exact Or.inr ⟨x, ⟨hx, bound i hx hi⟩, (if_neg hi).symm⟩
  let _ : Finite E := hE.to_subtype
  let B (b : E) (i : Fin (n + 1)) : Set ℚ := if i ∈ s then Ioi 0 else {b.1 i}
  have he (b : E) : box C.values (B b) = {x | x ∈ C.slice ∧ code x = b.1} := by
    obtain ⟨y, hy, hby⟩ := b.2
    ext x
    constructor
    · intro hx
      refine ⟨fun i => ?_, funext fun i => ?_⟩
      · by_cases hi : i ∈ s
        · have ha := (Finset.mem_filter.mp hi).1
          simpa [ha, Cell.values] using
            (show 0 < C.values x i by simpa [B, hi] using hx i)
        · have hey : b.1 i = C.values y i := by
            simpa [code, hi] using (congr_fun hby i).symm
          have hex : C.values x i = C.values y i := by simpa [B, hi, hey] using hx i
          change if i ∈ C.active then 0 < C.values x i else C.values x i = 0
          rw [hex]
          exact (show lift y ∈ C.region from hy) i
      · by_cases hi : i ∈ s
        · simpa [code, hi] using congr_fun hby i
        · simpa [code, B, hi] using hx i
    · rintro ⟨hx, hb⟩ i
      by_cases hi : i ∈ s
      · have ha := (Finset.mem_filter.mp hi).1
        simpa [B, hi, Cell.values, ha] using (show lift x ∈ C.region from hx) i
      · simpa [B, code, hi] using congr_fun hb i
  have hpart : Partition (fun b : E => box C.values (B b)) C.slice := by
    simpa only [he] using Partition.fiber C.slice code
  have hbox (b : E) := box_partition C.values C.slice C.slice_finite_below s (B b)
    (hpart.1 b) (fun i hi => by simpa [B, hi] using isUpperSet_Ioi (a := (0 : ℚ)))
    (fun i hi => ⟨b.1 i, by simp [B, hi]⟩)
  choose J hJ T hT using hbox
  let (b : E) : Finite (J b) := hJ b
  exact ⟨Σ b, J b, inferInstance, fun b => T b.1 b.2,
    hpart.comp fun b => (hT b).1, fun b => (hT b.1).2 b.2⟩


/-- Scale the horizontal directions so that they are lattice vectors and every test
has an integral increment along them. The unused directions are filled with zero. -/
theorem Cell.scale_rays {n : ℕ} (C : Cell (n + 1)) (s : Finset (Fin (n + 1)))
    (hs : s ⊆ C.horizontal) (F : Finset (Form (n + 1))) :
    ∃ (D : ℕ) (v : Fin (n + 1) → Vec n), 0 < D ∧
      (∀ j, horiz (v j) = if j ∈ s then (D : ℚ) • C.ray j else 0) ∧
      ∀ f ∈ F, ∀ j, IsIntegral (f (horiz (v j))) := by
  let w (p : Fin (n + 1) × (Fin (n + 1) ⊕ (↥F))) : ℚ :=
    p.2.elim (fun i => C.ray p.1 i) (fun f => f.1 (C.ray p.1))
  obtain ⟨D, hD, h⟩ := clear_denoms w
  have hDp : 0 < (D : ℚ) := by exact_mod_cast hD
  have hb (j i : Fin (n + 1)) : ∃ b : ℕ, (D : ℚ) * C.ray j i = b :=
    exists_nat_iff.mpr ⟨mul_nonneg hDp.le (C.nonneg j i), h (j, Sum.inl i)⟩
  choose b hb using hb
  let v (j : Fin (n + 1)) : Vec n := fun i => if j ∈ s then b j i.castSucc else 0
  have hv (j) : horiz (v j) = if j ∈ s then (D : ℚ) • C.ray j else 0 := by
    by_cases hj : j ∈ s
    · rw [if_pos hj]
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · have hz := (Finset.mem_filter.mp (hs hj)).2
        simp [hz]
      · simpa [v, hj] using (hb j i.castSucc).symm
    · rw [if_neg hj]
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [v, hj]
  refine ⟨D, v, hD, hv, fun f hf j => ?_⟩
  rw [hv]
  by_cases hj : j ∈ s
  · rw [if_pos hj, map_smul, smul_eq_mul]
    exact h (j, Sum.inr ⟨f, hf⟩)
  · rw [if_neg hj, map_zero]
    exact ⟨0, by simp⟩

noncomputable def Form.realify {d : ℕ} (f : Form d) : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
  ∑ j, (f (Pi.single j 1) : ℝ) • LinearMap.proj j

theorem Form.realify_cast {d : ℕ} (f : Form d) (x : QVec d) :
    f.realify (fun i => (x i : ℝ)) = (f x : ℝ) := by
  rw [linear_eval_sum f x]
  simp [Form.realify, LinearMap.sum_apply, smul_eq_mul, mul_comm]

theorem Cell.scaled_coord {n : ℕ} (C : Cell (n + 1)) (s : Finset (Fin (n + 1)))
    (v : Fin (n + 1) → Vec n) (D : ℕ)
    (hv : ∀ j, horiz (v j) = if j ∈ s then (D : ℚ) • C.ray j else 0)
    (i j : Fin (n + 1)) :
    C.coord i (horiz (v j)) = if i = j ∧ j ∈ s then (D : ℚ) else 0 := by
  rw [hv]
  by_cases hj : j ∈ s
  · rw [if_pos hj, map_smul, smul_eq_mul, Cell.coord_ray]
    by_cases hij : i = j <;> simp [hj, hij]
  · simp [hj]

theorem sum_diag {K : Type} [Semiring K] {d : ℕ} (r : Fin d → K) (D : K)
    (s : Finset (Fin d)) (i : Fin d) :
    (∑ j, r j * (if i = j ∧ j ∈ s then D else 0)) = if i ∈ s then r i * D else 0 := by
  rw [Finset.sum_eq_single i]
  · by_cases hi : i ∈ s <;> simp [hi]
  · intro j _ hji
    simp [Ne.symm hji]
  · simp

def coneFrom {n : ℕ} (a : Vec n) (v : Fin (n + 1) → Vec n) : ConePiece n :=
  ⟨a, n + 1, le_rfl, v, ∅⟩

theorem region_scaled_eq {n : ℕ} (C : Cell (n + 1)) (a : Vec n)
    (s : Finset (Fin (n + 1))) (v : Fin (n + 1) → Vec n) (D : ℕ) (hD : 0 < D)
    (hv : ∀ j, horiz (v j) = if j ∈ s then (D : ℚ) • C.ray j else 0) :
    (coneFrom a v).region (Ici 0) = upperBox C.values a s := by
  have hDp : 0 < (D : ℚ) := by exact_mod_cast hD
  have hd := C.scaled_coord s v D hv
  ext x
  rw [upperBox_iff]
  change (∃ r : Fin (n + 1) → ℝ, (∀ j, 0 ≤ r j) ∧
    ∀ i, (x i : ℝ) = (a i : ℝ) + ∑ j, r j * (v j i : ℝ)) ↔ _
  constructor
  · rintro ⟨r, hr, he⟩
    have hl : (fun i => (lift x i : ℝ)) =
        (fun i => (lift a i : ℝ)) + ∑ j, r j • (fun i => (horiz (v j) i : ℝ)) := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp [Finset.sum_apply]
      · simpa [Finset.sum_apply] using he i
    have hr' (i : Fin (n + 1)) : ((C.values x i : ℚ) : ℝ) =
        (C.values a i : ℝ) + if i ∈ s then r i * (D : ℝ) else 0 := by
      have h := congrArg (C.coord i).realify hl
      have hcast (j) : ((C.coord i (horiz (v j)) : ℚ) : ℝ) =
          if i = j ∧ j ∈ s then (D : ℝ) else 0 := by
        rw [hd]
        split <;> simp
      simpa only [map_add, map_sum, map_smul, Form.realify_cast, smul_eq_mul,
        hcast, sum_diag, Cell.values] using h
    constructor
    · intro i hi
      have hh := hr' i
      rw [if_pos hi] at hh
      have h : (C.values a i : ℝ) ≤ (C.values x i : ℝ) := by
        rw [hh]
        exact le_add_of_nonneg_right (mul_nonneg (hr i) (Nat.cast_nonneg _))
      exact_mod_cast h
    · intro i hi
      have h := hr' i
      rw [if_neg hi, add_zero] at h
      exact_mod_cast h
  · rintro ⟨hx, he⟩
    let r : Fin (n + 1) → ℚ := fun i => if i ∈ s then (C.values x i - C.values a i) / D else 0
    have hr (i) : 0 ≤ r i := by
      by_cases hi : i ∈ s
      · simp only [r, if_pos hi]
        exact div_nonneg (sub_nonneg.mpr (hx i hi)) hDp.le
      · simp [r, hi]
    have hl : lift x = lift a + ∑ j, r j • horiz (v j) := by
      apply C.map.symm.injective
      funext i
      change C.coord i (lift x) = C.coord i (lift a + ∑ j, r j • horiz (v j))
      simp only [map_add, map_sum, map_smul, smul_eq_mul, hd, sum_diag]
      change C.values x i = C.values a i + if i ∈ s then r i * (D : ℚ) else 0
      by_cases hi : i ∈ s
      · simp only [r, if_pos hi, div_mul_cancel₀ _ hDp.ne']
        abel
      · rw [if_neg hi, add_zero]
        exact he i hi
    refine ⟨fun j => (r j : ℝ), fun j => ?_, fun i => ?_⟩
    · change (0 : ℝ) ≤ (r j : ℝ)
      exact_mod_cast (hr j)
    · change (x i : ℝ) = (a i : ℝ) + ∑ j, (r j : ℝ) * (v j i : ℝ)
      have hh := congr_fun hl i.castSucc
      simp only [lift_castSucc, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        horiz_castSucc] at hh
      exact_mod_cast hh

theorem lift_add_steps {n : ℕ} (v : Fin (n + 1) → Vec n) (x : Vec n)
    (k : Fin (n + 1) → ℕ) :
    lift (x + steps v k) = lift x + ∑ j, (k j : ℚ) • horiz (v j) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [Finset.sum_apply]
  · simp [Finset.sum_apply, Nat.cast_sum]

theorem step_integral {n : ℕ} (v : Fin (n + 1) → Vec n)
    (f : Form (n + 1)) (h : ∀ j, IsIntegral (f (horiz (v j))))
    (x : Vec n) (k : Fin (n + 1) → ℕ) :
    IsIntegral (f (lift (x + steps v k)) - f (lift x)) := by
  choose z hz using h
  refine ⟨∑ j, (k j : ℤ) * z j, ?_⟩
  rw [lift_add_steps, map_add, add_sub_cancel_left, map_sum]
  simp only [map_smul, smul_eq_mul, hz, Int.cast_sum, Int.cast_mul, Int.cast_natCast]

theorem lattice_partition {n : ℕ} {X : Set (Vec n)} {F : Finset (Form (n + 1))}
    (hX : Tests X F) :
    ∃ (I : Type) (_ : Finite I) (P : I → ConePiece n),
      Partition (fun i => (P i).region (Ici 0)) univ ∧
      ∀ i x, x ∈ (P i).region (Ici 0) → ∀ k,
        (x ∈ X ↔ x + steps (P i).ray k ∈ X) := by
  obtain ⟨I, hI, A, hA, hstab⟩ := orthant_partition F
  let _ : Finite I := hI
  have hslice : Partition (fun i => (A i).slice) (univ : Set (Vec n)) := by
    refine ⟨fun _ => subset_univ _, fun x _ => ?_⟩
    apply hA.2 (lift x)
    intro j
    exact Nat.cast_nonneg _
  choose J hJ T hT using fun i => (A i).slice_partition
  let (i : I) : Finite (J i) := hJ i
  let K := Σ i, J i
  let R (i : K) := upperBox (A i.1).values (T i.1 i.2).1 (T i.1 i.2).2
  have hR : Partition R univ := hslice.comp fun i => (hT i).1
  have hP (i : K) : ∃ P : ConePiece n, P.region (Ici 0) = R i ∧
      ∀ x, x ∈ P.region (Ici 0) → ∀ k, (x ∈ X ↔ x + steps P.ray k ∈ X) := by
    let C := A i.1
    let a := (T i.1 i.2).1
    let s := (T i.1 i.2).2
    obtain ⟨D, v, hD, hv, hf⟩ := C.scale_rays s ((hT i.1).2 i.2) F
    have he : (coneFrom a v).region (Ici 0) = R i := region_scaled_eq C a s v D hD hv
    refine ⟨coneFrom a v, he, fun x hx k => ?_⟩
    have hsub : R i ⊆ C.slice := (hT i.1).1.1 i.2
    have hx' : lift x ∈ C.region := hsub (by rwa [← he])
    have hy' : lift (x + steps v k) ∈ C.region := hsub (by
      rw [← he]
      exact region_add_steps (coneFrom a v) hx k)
    exact hX x (x + steps v k) fun f hF =>
      ⟨hstab i.1 f hF (lift x) hx' _ hy', step_integral v f (hf f hF) x k⟩
  choose P hP using hP
  refine ⟨K, inferInstance, P, ?_, fun i => (hP i).2⟩
  simpa only [fun i => (hP i).1] using hR

theorem forward {n : ℕ} {X : Set (Vec n)} (hX : IsSemilinearSet X) :
    ∃ (m : ℕ) (P : Fin m → ConePiece n),
      (∀ x : Vec n, ∃! i : Fin m, x ∈ (P i).region (Ici 0)) ∧
      ∀ i : Fin m,
        (∀ a ∈ (P i).pattern, a ∈ (P i).region (Ico 0 1)) ∧
        X ∩ (P i).region (Ici 0) = (P i).periodicSet := by
  classical
  obtain ⟨F, hF⟩ := semilinear_tests hX
  obtain ⟨I, hI, P, hP, hstab⟩ := lattice_partition hF
  let _ : Finite I := hI
  let _ : Fintype I := Fintype.ofFinite I
  choose A hA hEq using fun i => impose_pattern (P i) X (hstab i)
  let e := Fintype.equivFin I
  let Q (j : Fin (Fintype.card I)) : ConePiece n := { P (e.symm j) with pattern := A (e.symm j) }
  refine ⟨_, Q, fun x => ?_, fun j => ⟨hA (e.symm j), hEq (e.symm j)⟩⟩
  obtain ⟨i, hi, hu⟩ := hP.2 x (mem_univ x)
  refine ⟨e i, ?_, fun j hj => ?_⟩
  · change x ∈ (P (e.symm (e i))).region (Ici 0)
    rwa [e.symm_apply_apply]
  · have eq : e.symm j = i := hu (e.symm j) hj
    rw [← eq, e.apply_symm_apply]

theorem backward {n m : ℕ} {X : Set (Vec n)} {P : Fin m → ConePiece n}
    (h : ∀ x : Vec n, ∃! i : Fin m, x ∈ (P i).region (Ici 0))
    (hp : ∀ i, X ∩ (P i).region (Ici 0) = (P i).periodicSet) :
    IsSemilinearSet X := by
  have he : X = ⋃ i, (P i).periodicSet := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, _⟩ := h x
      exact mem_iUnion.mpr ⟨i, hp i ▸ ⟨hx, hi⟩⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      rw [← hp i] at hi
      exact hi.1
  rw [he]
  exact IsSemilinearSet.iUnion fun i => periodicSet_semilinear (P i)


end Mo442142

theorem OMA.solution : type_of% @OMA.S_mo_442142.main := by
  intro n X
  constructor
  · exact Mo442142.forward
  · rintro ⟨m, P, hP, h⟩
    exact Mo442142.backward hP (fun i => (h i).2)
