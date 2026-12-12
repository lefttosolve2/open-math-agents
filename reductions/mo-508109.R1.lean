import OMAStatements.S_mo_508109

namespace OMA.R_mo_508109_R1

open OMA.S_mo_508109 Function Set

/-- When the smaller slope is one, the absence of neutral fixed points already suffices. -/
def H1 : Prop := ∀ a : ℝ,
  (∀ x ∈ Ico (0 : ℝ) 1, IsPeriodicPt (circleMap a (1 / 2)) 1 x →
    1 < slopeProduct a (1 / 2) 1 x) →
  ∃ C lam : ℝ, 0 < C ∧ 1 < lam ∧ ∀ x ∈ Ico (0 : ℝ) 1,
    ∀ n : ℕ, C * lam ^ n ≤ slopeProduct a (1 / 2) n x

/-- The remaining range has a genuinely contracting branch. -/
def H2 : Prop := ∀ a b : ℝ, 1 / 2 < b → b < 1 →
  (∀ x ∈ Ico (0 : ℝ) 1, ∀ n : ℕ, 0 < n → IsPeriodicPt (circleMap a b) n x →
    AvoidsBreakpoints a b x ∧ 1 < slopeProduct a b n x) →
  (∀ R : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Ico (0 : ℝ) 1,
    0 < n → minimalPeriod (circleMap a b) x = n → R ≤ slopeProduct a b n x) →
  ∃ C lam : ℝ, 0 < C ∧ 1 < lam ∧
    ∀ x ∈ Ico (0 : ℝ) 1, AvoidsBreakpoints a b x →
      ∀ n : ℕ, C * lam ^ n ≤ slopeProduct a b n x

theorem main : H1 → H2 → type_of% @OMA.S_mo_508109.main := by
  intro hOne hRest a b hb hb' hp hg
  rcases eq_or_lt_of_le hb with he | hlt
  · subst b
    obtain ⟨C, lam, hC, hlam, h⟩ := hOne a (fun x hx hfixed => (hp x hx 1 (by decide) hfixed).2)
    exact ⟨C, lam, hC, hlam, fun x hx _ => h x hx⟩
  · exact hRest a b hlt hb' hp hg

end OMA.R_mo_508109_R1
