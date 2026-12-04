import OMAStatements.S_mse_1040788
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1040788.main := by
  intro m a hm
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have h0 : 0 ≤ (-a) % (m : ℤ) := Int.emod_nonneg _ hm'.ne'
  have h1 : (-a) % (m : ℤ) < m := Int.emod_lt_of_pos _ hm'
  have hd : (m : ℤ) ∣ a + (-a) % (m : ℤ) := ⟨-((-a) / m), by rw [Int.emod_def]; ring⟩
  have ht : (((-a) % (m : ℤ)).toNat : ℤ) = (-a) % (m : ℤ) := Int.toNat_of_nonneg h0
  refine ⟨((-a) % (m : ℤ)).toNat, ⟨by omega, by rw [ht]; exact hd⟩, ?_⟩
  rintro j ⟨hj, hjd⟩
  have hdiff : (m : ℤ) ∣ (j : ℤ) - (-a) % (m : ℤ) := by
    have := dvd_sub hjd hd
    rwa [show a + (j : ℤ) - (a + (-a) % (m : ℤ)) = (j : ℤ) - (-a) % (m : ℤ) by ring] at this
  have habs : |(j : ℤ) - (-a) % (m : ℤ)| < m := by
    rw [abs_lt]
    constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hdiff habs
  omega
