import OMAStatements.S_mo_393013

-- Problem: Central division algebras over $ \mathbb{Q} $
-- Upstream: formal-conjectures statements/mo-393013.lean:0 (declaration OMA.S_mo_393013.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Write `V` for the span of the basis vectors other than `1 = b i₀`. Skew-symmetry of the regular
matrices of these basis vectors extends linearly to every element of `V`. If `w ∈ V` has a
symmetric regular matrix then that matrix is zero, hence `w = 0`. From this:
* `e² = -1` and `e f = - f e` for distinct basis vectors `e, f ∈ V`;
* for distinct `e_p, e_q, e_j` in `V`, `w = e_p e_q ∈ V` commutes with `e_j`, which forces
  `w = c • e_j` with `c` the `j`-coordinate of `w`; two choices of `j` give `w = 0`,
  impossible in a division ring. So `n ≤ 4`.
* For `n = 2` the second basis vector is central but not a scalar.
Hence an even `n` equals `4`.
-/

namespace OMA.MO393013

open OMA.S_mo_393013

variable {A : Type} [DivisionRing A] [Algebra ℚ A] {n : ℕ} (b : Module.Basis (Fin n) ℚ A)

theorem regMat_apply (a : A) (i j : Fin n) : regMat b a i j = b.repr (a * b j) i := by
  simp [regMat, LinearMap.toMatrix_apply]

theorem regMat_add (x y : A) : regMat b (x + y) = regMat b x + regMat b y := by
  ext i j; simp [regMat_apply, add_mul]

theorem regMat_smul (c : ℚ) (x : A) : regMat b (c • x) = c • regMat b x := by
  ext i j; simp [regMat_apply, smul_mul_assoc]

theorem regMat_mul (x y : A) : regMat b (x * y) = regMat b x * regMat b y := by
  unfold regMat
  rw [← LinearMap.toMatrix_mul]
  congr 1
  ext z
  simp [mul_assoc]

theorem regMat_one : regMat b (1 : A) = 1 := by
  unfold regMat
  have : LinearMap.mulLeft ℚ (1 : A) = LinearMap.id := by ext z; simp
  rw [this, LinearMap.toMatrix_id]

theorem regMat_sum (s : Finset (Fin n)) (f : Fin n → A) :
    regMat b (∑ i ∈ s, f i) = ∑ i ∈ s, regMat b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext i j; simp [regMat_apply]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, regMat_add, ih]

variable {b}
variable {i₀ : Fin n} (h1 : b i₀ = 1)
  (hskew : ∀ i : Fin n, i ≠ i₀ → (regMat b (b i)).transpose = -regMat b (b i))
include h1

theorem repr_one (k : Fin n) : b.repr (1 : A) k = if i₀ = k then 1 else 0 := by
  rw [← h1, b.repr_self, Finsupp.single_apply]

theorem eq_zero_of_regMat (w : A) (h : regMat b w = 0) : w = 0 := by
  have hk : ∀ k, b.repr w k = 0 := by
    intro k
    have := congrFun (congrFun h k) i₀
    rw [regMat_apply, h1, mul_one] at this
    simpa using this
  exact b.ext_elem (fun k => by simp [hk k])

include hskew

theorem skewV (w : A) (hw : b.repr w i₀ = 0) : (regMat b w).transpose = -regMat b w := by
  have e : regMat b w = ∑ i, b.repr w i • regMat b (b i) := by
    conv_lhs => rw [← b.sum_repr w]
    rw [regMat_sum]
    simp [regMat_smul]
  rw [e, Matrix.transpose_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hi : i = i₀
  · subst hi; simp [hw]
  · rw [Matrix.transpose_smul, hskew i hi, smul_neg]

theorem zero_of_sym (w : A) (hw : b.repr w i₀ = 0)
    (hsym : (regMat b w).transpose = regMat b w) : w = 0 := by
  apply eq_zero_of_regMat h1
  have hs := skewV h1 hskew w hw
  rw [hsym] at hs
  ext i j
  have := congrFun (congrFun hs i) j
  simp only [Matrix.neg_apply] at this
  simp only [Matrix.zero_apply]
  linarith

theorem coord_i0 (x : A) (hx : b.repr x i₀ = 0) (j : Fin n) :
    b.repr (x * b j) i₀ = - b.repr x j := by
  have hs := congrFun (congrFun (skewV h1 hskew x hx) j) i₀
  simp only [Matrix.transpose_apply, Matrix.neg_apply, regMat_apply, h1, mul_one] at hs
  linarith

theorem basis_V (p : Fin n) (hp : p ≠ i₀) : b.repr (b p) i₀ = 0 := by
  rw [b.repr_self, Finsupp.single_apply, if_neg hp]

theorem sq_eq (p : Fin n) (hp : p ≠ i₀) : b p * b p = -1 := by
  have hV : b.repr (b p * b p + 1) i₀ = 0 := by
    rw [map_add, Finsupp.add_apply, coord_i0 h1 hskew _ (basis_V h1 hskew p hp),
      repr_one h1, if_pos rfl, b.repr_self, Finsupp.single_apply, if_pos rfl]
    ring
  have hz := zero_of_sym h1 hskew _ hV (by
    rw [regMat_add, regMat_mul, regMat_one, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_one, hskew p hp, neg_mul_neg])
  exact eq_neg_of_add_eq_zero_left hz

theorem anticomm (p q : Fin n) (hp : p ≠ i₀) (hq : q ≠ i₀) (hpq : p ≠ q) :
    b p * b q = -(b q * b p) := by
  have hV : b.repr (b p * b q + b q * b p) i₀ = 0 := by
    rw [map_add, Finsupp.add_apply, coord_i0 h1 hskew _ (basis_V h1 hskew p hp),
      coord_i0 h1 hskew _ (basis_V h1 hskew q hq), b.repr_self, b.repr_self,
      Finsupp.single_apply, Finsupp.single_apply, if_neg hpq, if_neg (Ne.symm hpq)]
    ring
  have hz := zero_of_sym h1 hskew _ hV (by
    rw [regMat_add, regMat_mul, regMat_mul, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_mul, hskew p hp, hskew q hq, neg_mul_neg, neg_mul_neg, add_comm])
  exact eq_neg_of_add_eq_zero_left hz

/-- For distinct `p, q, j` off `i₀`, `b p * b q = c • b j` with `c` its `j`-coordinate. -/
theorem prod_eq (p q j : Fin n) (hp : p ≠ i₀) (hq : q ≠ i₀) (hj : j ≠ i₀) (hpq : p ≠ q)
    (hpj : p ≠ j) (hqj : q ≠ j) :
    b p * b q = b.repr (b p * b q) j • b j := by
  set w := b p * b q with hw
  set a := b.repr w j with ha
  have wV : b.repr w i₀ = 0 := by
    rw [hw, coord_i0 h1 hskew _ (basis_V h1 hskew p hp), b.repr_self, Finsupp.single_apply,
      if_neg hpq, neg_zero]
  have comm : w * b j = b j * w := by
    rw [hw, mul_assoc, anticomm h1 hskew q j hq hj hqj, mul_neg, ← mul_assoc,
      anticomm h1 hskew p j hp hj hpj, neg_mul, neg_neg, mul_assoc]
  have hV : b.repr (w * b j + a • 1) i₀ = 0 := by
    rw [map_add, Finsupp.add_apply, coord_i0 h1 hskew w wV, map_smul, Finsupp.smul_apply,
      repr_one h1, if_pos rfl, smul_eq_mul, mul_one, ha]
    ring
  have hz := zero_of_sym h1 hskew _ hV (by
    rw [regMat_add, regMat_mul, regMat_smul, regMat_one, Matrix.transpose_add,
      Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_one, skewV h1 hskew w wV,
      hskew j hj, neg_mul_neg, ← regMat_mul, ← regMat_mul, comm])
  have h2 : w * b j = -(a • 1) := eq_neg_of_add_eq_zero_left hz
  have h3 : w * b j * b j = -(a • 1) * b j := by rw [h2]
  rw [mul_assoc, sq_eq h1 hskew j hj, mul_neg, mul_one, neg_mul, smul_mul_assoc, one_mul] at h3
  exact neg_injective h3

end OMA.MO393013

open OMA.S_mo_393013 OMA.MO393013 in
theorem OMA.solution : type_of% @OMA.S_mo_393013.main := by
  intro A _ _ hc n b i₀ h1 hskew hev
  obtain ⟨r, hr⟩ := hev
  have hn1 : 1 ≤ n := by have := i₀.isLt; omega
  -- n ≠ 2
  have hn2 : n ≠ 2 := by
    intro h2
    subst h2
    set p : Fin 2 := ⟨1 - i₀.val, by omega⟩ with hpdef
    have hp : p ≠ i₀ := by
      intro h; have := congrArg Fin.val h; simp [hpdef] at this; omega
    have hall : ∀ i : Fin 2, i ≠ i₀ → i = p := by
      intro i hi; apply Fin.ext; simp only [hpdef]
      have := Fin.val_ne_of_ne hi; omega
    have hcen : b p ∈ Subalgebra.center ℚ A := by
      rw [Subalgebra.mem_center_iff]
      intro z
      conv_lhs => rw [← b.sum_repr z]
      conv_rhs => rw [← b.sum_repr z]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [smul_mul_assoc, mul_smul_comm]
      congr 1
      by_cases hi : i = i₀
      · rw [hi, h1, one_mul, mul_one]
      · rw [hall i hi]
    obtain ⟨c, hcd⟩ := Algebra.mem_bot.mp (hc.out hcen)
    rw [Algebra.algebraMap_eq_smul_one, ← h1] at hcd
    have := congrArg (fun x => b.repr x p) hcd
    simp only [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_apply, if_pos rfl,
      if_neg (Ne.symm hp), smul_zero] at this
    exact one_ne_zero this.symm
  -- n ≤ 4
  have hn4 : n ≤ 4 := by
    by_contra hbig
    push Not at hbig
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : 4 ≤ m := by omega
    let t : Fin 4 → Fin (m + 1) := fun s => i₀.succAbove ⟨s.val, by omega⟩
    have tne : ∀ s, t s ≠ i₀ := fun s => Fin.succAbove_ne i₀ _
    have tinj : ∀ s s', s ≠ s' → t s ≠ t s' := by
      intro s s' hs h
      apply hs
      have := Fin.succAbove_right_injective h
      exact Fin.ext (by simpa using congrArg Fin.val this)
    have e1 := prod_eq h1 hskew (t 0) (t 1) (t 2) (tne 0) (tne 1) (tne 2)
      (tinj 0 1 (by decide)) (tinj 0 2 (by decide)) (tinj 1 2 (by decide))
    have e2 := prod_eq h1 hskew (t 0) (t 1) (t 3) (tne 0) (tne 1) (tne 3)
      (tinj 0 1 (by decide)) (tinj 0 3 (by decide)) (tinj 1 3 (by decide))
    have hz : b.repr (b (t 0) * b (t 1)) (t 2) = 0 := by
      rw [e2, map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
        if_neg (tinj 3 2 (by decide)), smul_zero]
    rw [hz, zero_smul] at e1
    exact mul_ne_zero (b.ne_zero _) (b.ne_zero _) e1
  omega
