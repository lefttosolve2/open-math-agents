import OMAStatements.S_arxiv_2512_19421
import Mathlib

-- Lemma alg_lem of arXiv:2512.19421 via the mean value theorem: α^q - β^q = q ξ^(q-1) (α - β) with
-- ξ ∈ (β, α) ⊆ [c₁, c₂]. Bound ξ^(q-1) between c₁^(q-1) and c₂^(q-1) (order depends on the sign of
-- q - 1), and write c^(q-1) = c^q / c = c / c^(2-q).

namespace OMA.Proof_arxiv_2512_19421

theorem main_proof : ∀ c₁ c₂ α β q : ℝ, 0 < c₁ → c₁ ≤ β → β ≤ α → α ≤ c₂ →
    (1 ≤ q → q * (c₁ ^ q / c₂) * (α - β) ≤ α ^ q - β ^ q ∧
      α ^ q - β ^ q ≤ q * (c₂ ^ q / c₁) * (α - β)) ∧
    (0 < q → q < 1 → q * (c₁ / c₂ ^ (2 - q)) * (α - β) ≤ α ^ q - β ^ q ∧
      α ^ q - β ^ q ≤ q * (c₂ / c₁ ^ (2 - q)) * (α - β)) := by
  intro c₁ c₂ α β q h1 hb hba ha
  have h2 : 0 < c₂ := by linarith
  rcases eq_or_lt_of_le hba with heq | hlt
  · subst heq; simp
  obtain ⟨ξ, ⟨hξ1, hξ2⟩, hξ⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ q)
    (fun x => q * x ^ (q - 1)) hlt
    (fun x hx => (Real.continuousAt_rpow_const x q (Or.inl (by linarith [hx.1]))).continuousWithinAt)
    (fun x hx => Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1])))
  have hD : 0 < α - β := by linarith
  rw [eq_div_iff hD.ne'] at hξ
  rw [← hξ]
  have hξ0 : 0 < ξ := by linarith
  have hqD : ∀ L U : ℝ, 0 ≤ q → L ≤ ξ ^ (q - 1) → ξ ^ (q - 1) ≤ U →
      q * L * (α - β) ≤ q * ξ ^ (q - 1) * (α - β) ∧ q * ξ ^ (q - 1) * (α - β) ≤ q * U * (α - β) := by
    intro L U hq hL hU
    constructor
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL hq) hD.le
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU hq) hD.le
  refine ⟨fun hq => ?_, fun hq0 hq1 => ?_⟩
  · apply hqD _ _ (by linarith)
    · calc c₁ ^ q / c₂ ≤ c₁ ^ q / c₁ :=
            div_le_div_of_nonneg_left (by positivity) h1 (by linarith)
        _ = c₁ ^ (q - 1) := (Real.rpow_sub_one h1.ne' q).symm
        _ ≤ ξ ^ (q - 1) := Real.rpow_le_rpow h1.le (by linarith) (by linarith)
    · calc ξ ^ (q - 1) ≤ c₂ ^ (q - 1) := Real.rpow_le_rpow hξ0.le (by linarith) (by linarith)
        _ = c₂ ^ q / c₂ := Real.rpow_sub_one h2.ne' q
        _ ≤ c₂ ^ q / c₁ := div_le_div_of_nonneg_left (by positivity) h1 (by linarith)
  · have e : ∀ c : ℝ, 0 < c → c ^ (q - 1) = c / c ^ (2 - q) := by
      intro c hc
      rw [show q - 1 = 1 - (2 - q) by ring, Real.rpow_sub hc, Real.rpow_one]
    apply hqD _ _ hq0.le
    · calc c₁ / c₂ ^ (2 - q) ≤ c₂ / c₂ ^ (2 - q) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = c₂ ^ (q - 1) := (e c₂ h2).symm
        _ ≤ ξ ^ (q - 1) := Real.rpow_le_rpow_of_nonpos hξ0 (by linarith) (by linarith)
    · calc ξ ^ (q - 1) ≤ c₁ ^ (q - 1) := Real.rpow_le_rpow_of_nonpos h1 (by linarith) (by linarith)
        _ = c₁ / c₁ ^ (2 - q) := e c₁ h1
        _ ≤ c₂ / c₁ ^ (2 - q) := div_le_div_of_nonneg_right (by linarith) (by positivity)

end OMA.Proof_arxiv_2512_19421

open OMA.Proof_arxiv_2512_19421 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2512_19421.main := main_proof
