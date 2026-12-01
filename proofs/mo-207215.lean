import OMAStatements.S_mo_207215

open OMA.S_mo_207215

theorem OMA.solution : type_of% @OMA.S_mo_207215.main := by
  intro d Λ p c C hp hsum _ _ _ f S
  classical
  let T := Finset.univ \ S
  let U := block S f
  let V := block T f
  have bounds (A : Finset Λ) (x : Λ → Bool) : low A f ≤ block A f x ∧ block A f x ≤ high A f := by
    constructor
    · apply Real.exp_le_exp.mpr
      apply Finset.sum_le_sum
      intro i _
      cases h : x i <;> simp [bit, h]
    · apply Real.exp_le_exp.mpr
      apply Finset.sum_le_sum
      intro i _
      cases h : x i <;> simp [bit, h]
  have hUV (x : Λ → Bool) : block Finset.univ f x = U x * V x := by
    dsimp [U, V, block]
    rw [← Real.exp_add]
    congr 1
    exact (Finset.sum_add_sum_compl S _).symm
  have monotone (A B : (Λ → Bool) → ℝ) (h : ∀ x, A x ≤ B x) : mean p A ≤ mean p B :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hp x)
  have affine (a b : ℝ) :
      mean p (fun x => a * V x + b * U x - a * b) = a * mean p V + b * mean p U - a * b := by
    unfold mean
    simp_rw [mul_sub, mul_add]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp_rw [show ∀ x, p x * (a * V x) = a * (p x * V x) by intro x; ring,
      show ∀ x, p x * (b * U x) = b * (p x * U x) by intro x; ring]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul]
  have lower (a b : ℝ) (h : ∀ x, 0 ≤ (U x - a) * (V x - b)) :
      mean p U * mean p V - (mean p U - a) * (mean p V - b) ≤ mean p (block Finset.univ f) := by
    have hh := monotone (fun x => a * V x + b * U x - a*b) (block Finset.univ f)
      (fun x => by rw [hUV]; nlinarith [h x])
    rw [affine] at hh
    linarith only [hh]
  have lo := lower (low S f) (low T f) (fun x =>
    mul_nonneg (sub_nonneg.mpr (bounds S x).1) (sub_nonneg.mpr (bounds T x).1))
  have hi := lower (high S f) (high T f) (fun x =>
    mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (bounds S x).2) (sub_nonpos.mpr (bounds T x).2))
  change mean p U * mean p V - min _ _ ≤ _
  rcases le_total ((mean p U - low S f) * (mean p V - low T f))
    ((high S f - mean p U) * (high T f - mean p V)) with h | h
  · rw [min_eq_left h]
    exact lo
  · rw [min_eq_right h]
    linarith only [hi]
