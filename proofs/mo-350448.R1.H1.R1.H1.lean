import OMAReductions.R_mo_350448_R1_H1_R1
import Mathlib

/-!
# mo-350448.R1.H1.R1.H1: from `|G| ≤ k Sid(G)^2` to `c √|G| ≤ Sid(G)`

Take `c = 1 / √k`: `√|G| ≤ √(k Sid^2) = √k Sid`.
-/

theorem OMA.solution : OMA.R_mo_350448_R1_H1_R1.H1 := by
  rintro ⟨k, hk, hG⟩
  have hk0 : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  refine ⟨1 / Real.sqrt k, by positivity, fun G _ _ hc => ?_⟩
  have h := hG G hc
  generalize Fintype.card G = N at h ⊢
  have h' : (N : ℝ) ≤ (k : ℝ) * ((OMA.S_mo_350448.Sid G : ℕ) : ℝ) ^ 2 := by exact_mod_cast h
  have hs : Real.sqrt N ≤ Real.sqrt k * (OMA.S_mo_350448.Sid G : ℝ) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg (OMA.S_mo_350448.Sid G)), ← Real.sqrt_mul (Nat.cast_nonneg k)]
    exact Real.sqrt_le_sqrt h'
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hk0]
  linarith [mul_comm (Real.sqrt k) (OMA.S_mo_350448.Sid G : ℝ)]
