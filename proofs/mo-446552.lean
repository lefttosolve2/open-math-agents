import OMAStatements.S_mo_446552
import Mathlib.Tactic

namespace D7Envelope446552

-- The registered linear-function example holds on any set containing x,
-- for every real penalty parameter at least one.
lemma envelope (a : ℝ) (ha : 1 ≤ a) (S : Set ℝ) (x : ℝ) (hx : x ∈ S) :
    sSup (Set.range (fun y : S => (y : ℝ) - a * |x - y|)) = x := by
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨⟨x, hx⟩, ?_⟩
    simp
  · rintro z ⟨y, rfl⟩
    have hd : (y : ℝ) - x ≤ |x - y| := by
      simpa only [abs_sub_comm] using le_abs_self ((y : ℝ) - x)
    have hm : 0 ≤ (a - 1) * |x - y| :=
      mul_nonneg (by linarith) (abs_nonneg _)
    nlinarith

end D7Envelope446552

theorem OMA.solution : type_of% @OMA.S_mo_446552.main := by
  intro n x hn hx
  exact D7Envelope446552.envelope (n : ℝ) (by exact_mod_cast hn) (Set.Icc 0 1) x hx
