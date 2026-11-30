import OMAStatements.S_mo_206427
import Mathlib

/-!
If some r in [2, k+1] divides no speed, take t = 1/r: for each v, v/r differs from every integer
m by (v - m r)/r with v - m r a nonzero integer, so ||v/r|| >= 1/r >= 1/(k+1). Hence every V
failing the divisibility condition satisfies the conclusion outright, and the conjecture for
the remaining V implies it for all V; the converse direction is immediate.
-/

namespace OMA.Q206427

theorem dist_ge (r v : ℕ) (hr : 1 ≤ r) (hv : ¬ r ∣ v) :
    1 / (r : ℝ) ≤ OMA.S_mo_206427.nd ((v : ℝ) / r) := by
  unfold OMA.S_mo_206427.nd
  set m : ℤ := round ((v : ℝ) / r)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hne : ((v : ℤ) - m * r) ≠ 0 := by
    intro h
    apply hv
    have : (r : ℤ) ∣ (v : ℤ) := ⟨m, by linarith⟩
    exact_mod_cast this
  have h1 : (1 : ℝ) ≤ |(((v : ℤ) - m * r : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hne
  have e : (v : ℝ) / r - m = (((v : ℤ) - m * r : ℤ) : ℝ) / r := by
    push_cast
    field_simp
  rw [e, abs_div, abs_of_pos hr0]
  exact div_le_div_of_nonneg_right h1 hr0.le

end OMA.Q206427

theorem OMA.solution : type_of% @OMA.S_mo_206427.main := by
  intro k hk
  constructor
  · intro h V hV
    by_cases hP : ∀ r ∈ Finset.Icc 2 (k + 1), ∃ v ∈ V, r ∣ v
    · exact h V hV hP
    · push Not at hP
      obtain ⟨r, hr, hrv⟩ := hP
      rw [Finset.mem_Icc] at hr
      have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
      refine ⟨1 / (r : ℝ), ⟨by positivity, ?_⟩, ?_⟩
      · rw [div_le_one hr0]
        exact_mod_cast (by omega : 1 ≤ r)
      · intro v hv
        rw [one_div_mul_eq_div]
        have h1 := OMA.Q206427.dist_ge r v (by omega) (hrv v hv)
        have h2 : 1 / ((k : ℝ) + 1) ≤ 1 / (r : ℝ) := by
          apply one_div_le_one_div_of_le hr0
          exact_mod_cast (by omega : r ≤ k + 1)
        exact le_trans h2 h1
  · intro h V hV _
    exact h V hV
