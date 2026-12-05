import OMAStatements.S_mse_1019557
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1019557.main := by
  intro G _ H _
  constructor
  · intro h y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    apply inv_eq_of_mul_eq_one_right
    rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff, ← sq]
    exact h x
  · intro h x
    have h1 : (x : G ⧸ H) * (x : G ⧸ H) = 1 := by
      have h2 := mul_inv_cancel (x : G ⧸ H)
      rwa [h (x : G ⧸ H)] at h2
    rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff] at h1
    rwa [sq]
