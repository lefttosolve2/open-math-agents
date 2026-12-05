import OMAStatements.S_mo_316075
import Mathlib

/-! The integral decreases when the set shrinks. The uniform volume ratio
bounds the increase from renormalizing it. -/

open MeasureTheory Filter Topology OMA.S_mo_316075

theorem OMA.solution : type_of% @OMA.S_mo_316075.main := by
  intro X _ μ f R B C _ hf hfi hsub hr hb hvol hlim
  have nonneg (s : Set X) : 0 ≤ ∫ x in s, f x ∂μ := integral_nonneg hf
  have upper (n : ℕ) : mean μ f (R n) ≤ C * mean μ f (B n) := by
    have hi : (∫ x in R n, f x ∂μ) ≤ ∫ x in B n, f x ∂μ :=
      setIntegral_mono_set (hfi n) (ae_of_all _ hf) (ae_of_all _ (hsub n))
    unfold mean
    calc
      _ ≤ (∫ x in B n, f x ∂μ)/(μ (R n)).toReal := by gcongr
      _ ≤ _ := by
        rw [← mul_div_assoc, div_le_div_iff₀ (hr n) (hb n)]
        nlinarith only [mul_le_mul_of_nonneg_left (hvol n) (nonneg (B n))]
  exact squeeze_zero (fun n => div_nonneg (nonneg (R n)) (hr n).le) upper
    (by simpa using hlim.const_mul C)
