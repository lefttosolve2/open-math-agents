import OMAStatements.S_arxiv_2503_02225
import Mathlib

-- Lemma A.8 of arXiv:2503.02225. If every r_t with t < T exceeded c + N, where c = g^T δ_0 / T,
-- then δ_{t+1} < g δ_t - c, and by induction δ_t < g^t δ_0 - t c for 1 ≤ t ≤ T. At t = T the
-- right side is zero, contradicting δ_T ≥ 0.

namespace OMA.Proof_arxiv_2503_02225

theorem main_proof : ∀ (r δ : ℕ → ℝ) (g N : ℝ) (T : ℕ) (hT : 0 < T),
    (∀ t, 0 ≤ r t) → (∀ t, 0 ≤ δ t) → 1 < g → 0 ≤ N →
    (∀ t < T, r t ≤ g * δ t - δ (t + 1) + N) →
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne') r ≤ g ^ T / T * δ 0 + N := by
  intro r δ g N T hT _ hδ hg _ hrec
  rw [Finset.inf'_le_iff]
  by_contra hcon
  push_neg at hcon
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hc : 0 ≤ g ^ T / T * δ 0 := by have := hδ 0; positivity
  have key : ∀ t, t + 1 ≤ T →
      δ (t + 1) < g ^ (t + 1) * δ 0 - ((t : ℝ) + 1) * (g ^ T / T * δ 0) := by
    intro t
    induction t with
    | zero =>
      intro h
      have h1 := hcon 0 (Finset.mem_range.mpr (by omega))
      have h2 := hrec 0 (by omega)
      simp only [zero_add, pow_one, Nat.cast_zero] at *
      linarith
    | succ k ih =>
      intro h
      have h0 := ih (by omega)
      have h1 := hcon (k + 1) (Finset.mem_range.mpr (by omega))
      have h2 := hrec (k + 1) (by omega)
      have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
      have h3 : g * δ (k + 1) ≤
          g * (g ^ (k + 1) * δ 0 - ((k : ℝ) + 1) * (g ^ T / T * δ 0)) :=
        mul_le_mul_of_nonneg_left h0.le (by linarith)
      have h4 : 0 ≤ (g - 1) * (((k : ℝ) + 1) * (g ^ T / T * δ 0)) :=
        mul_nonneg (by linarith) (mul_nonneg hk hc)
      push_cast
      rw [pow_succ g (k + 1)]
      nlinarith
  obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
  have h := key k le_rfl
  have h5 : ((k : ℝ) + 1) * (g ^ (k + 1) / ((k + 1 : ℕ) : ℝ) * δ 0) = g ^ (k + 1) * δ 0 := by
    push_cast
    field_simp
  have := hδ (k + 1)
  linarith

end OMA.Proof_arxiv_2503_02225

open OMA.Proof_arxiv_2503_02225 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2503_02225.main := main_proof
