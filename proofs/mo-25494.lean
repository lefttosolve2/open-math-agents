import OMAStatements.S_mo_25494
open OMA.S_mo_25494
open MeasureTheory Set
namespace OMAAux_S_mo_25494
open MeasureTheory Set
theorem main_aux : ∀ (a b : ℝ) (u du f : ℝ → ℝ) (hu : ∀ x, HasDerivAt u (du x) x) (hdu : ∀ x, HasDerivAt du (-f x) x) (hf : IntervalIntegrable f volume a b) (ha : du a = 0) (hb : du b = 0),
    (∫ x in a..b, f x) = 0 ∧
    ∀ (c x : ℝ), HasDerivAt (fun y => u y+c) (du x) x  := by
  intro a b u du f hu hdu hf ha hb
  refine ⟨?_, fun c x => (hu x).add_const c⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) (fun x _ => hdu x) hf.neg
  rw [intervalIntegral.integral_neg, ha, hb, sub_zero, neg_eq_zero] at h
  exact h
end OMAAux_S_mo_25494

theorem OMA.solution : type_of% @OMA.S_mo_25494.main := by exact @OMAAux_S_mo_25494.main_aux
