import OMAStatements.S_mo_333523

/-!
Proof of OMA.S_mo_333523.main.

Both sides are finite computations: for each `1 ≤ n ≤ 6` the number of classes and the
coefficient are evaluated by `decide +kernel` (values 1, 2, 4, 10, 26, 77).
-/

namespace OMA.P_mo_333523

open OMA.S_mo_333523

lemma c1 : classes 1 = 1 := by decide +kernel

lemma e1 : expCoeff 1 = 1 := by decide +kernel

lemma c2 : classes 2 = 2 := by decide +kernel

lemma e2 : expCoeff 2 = 2 := by decide +kernel

lemma c3 : classes 3 = 4 := by decide +kernel

lemma e3 : expCoeff 3 = 4 := by decide +kernel

lemma c4 : classes 4 = 10 := by decide +kernel

lemma e4 : expCoeff 4 = 10 := by decide +kernel

lemma c5 : classes 5 = 26 := by decide +kernel

lemma e5 : expCoeff 5 = 26 := by decide +kernel

lemma c6 : classes 6 = 77 := by decide +kernel

lemma e6 : expCoeff 6 = 77 := by decide +kernel

end OMA.P_mo_333523

open OMA.P_mo_333523 OMA.S_mo_333523 in
theorem OMA.solution : type_of% @OMA.S_mo_333523.main := by
  intro n hn
  rw [Finset.mem_Icc] at hn
  obtain ⟨h1, h2⟩ := hn
  interval_cases n
  · rw [c1, e1]; norm_num
  · rw [c2, e2]; norm_num
  · rw [c3, e3]; norm_num
  · rw [c4, e4]; norm_num
  · rw [c5, e5]; norm_num
  · rw [c6, e6]; norm_num
