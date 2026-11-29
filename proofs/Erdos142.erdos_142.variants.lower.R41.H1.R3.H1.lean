import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H1_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R3.H1 := by
  intro N A hA
  have h := Finset.card_sq_le_card_mul_addEnergy A A (Finset.Icc 2 (2 * N))
  have hfilt : (A ×ˢ A).filter (fun xy => xy.1 + xy.2 ∈ Finset.Icc 2 (2 * N)) = A ×ˢ A := by
    apply Finset.filter_eq_self.mpr
    intro xy hxy
    have h1 := Finset.mem_Icc.mp (hA (Finset.mem_product.mp hxy).1)
    have h2 := Finset.mem_Icc.mp (hA (Finset.mem_product.mp hxy).2)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [hfilt, Finset.card_product] at h
  have hpow : (A.card * A.card) ^ 2 = A.card ^ 4 := by ring
  rw [hpow] at h
  have hcard : (Finset.Icc 2 (2 * N)).card ≤ 2 * N := by rw [Nat.card_Icc]; omega
  exact h.trans (Nat.mul_le_mul_right _ hcard)
