import OMAStatements.S_mse_3445300
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3445300.main := by
  intro G _ H hsq
  have hN : H.Normal := ⟨fun n hn g => by
    have e : g * n * g⁻¹ = (g * n) ^ 2 * n⁻¹ * g⁻¹ ^ 2 := by simp only [sq]; group
    rw [e]
    exact H.mul_mem (H.mul_mem (hsq _) (H.inv_mem hn)) (hsq _)⟩
  refine ⟨hN, ?_⟩
  intro _ a b
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
  have e : (x * y)⁻¹ * (y * x) = (y⁻¹ * x⁻¹) ^ 2 * (x * y ^ 2 * x⁻¹) * x ^ 2 := by simp only [sq]; group
  rw [e]
  exact H.mul_mem (H.mul_mem (hsq _) (hN.conj_mem _ (hsq y) x)) (hsq x)
