import OMAStatements.S_arxiv_2504_04489
import Mathlib

namespace OMA.S_arxiv_2504_04489

open scoped BigOperators

lemma dp_split (a : ℕ → ℤ) (k N : ℕ) (hk : k ≤ N) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range N, f i = ∑ i ∈ Finset.range k, f i + ∑ i ∈ Finset.Ico k N, f i := by
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico, Finset.sum_Ico_consecutive _ (Nat.zero_le k) hk]

lemma dp_lower (a : ℕ → ℤ) (N k : ℕ) (hk : k ≤ N) (q : ℤ) :
    (k : ℤ) * q + partialSum a k ≤ shiftedPositive a N q := by
  unfold shiftedPositive partialSum
  rw [dp_split a k N hk]
  have h1 : (k : ℤ) * q + ∑ i ∈ Finset.range k, a i ≤ ∑ i ∈ Finset.range k, max 0 (q + a i) := by
    have : (k : ℤ) * q + ∑ i ∈ Finset.range k, a i = ∑ i ∈ Finset.range k, (q + a i) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [this]
    exact Finset.sum_le_sum (fun i _ => le_max_right _ _)
  have h2 : 0 ≤ ∑ i ∈ Finset.Ico k N, max 0 (q + a i) :=
    Finset.sum_nonneg (fun i _ => le_max_left _ _)
  linarith

lemma dp_attain (a : ℕ → ℤ) (q : ℤ) : ∀ N, decreasingOn a N →
    ∃ k ≤ N, shiftedPositive a N q = (k : ℤ) * q + partialSum a k := by
  intro N
  induction N with
  | zero => intro _; exact ⟨0, le_rfl, by simp [shiftedPositive, partialSum]⟩
  | succ N ih =>
    intro hd
    have hd' : decreasingOn a N := fun i j hij hj => hd i j hij (by omega)
    by_cases hpos : 0 < q + a N
    · refine ⟨N + 1, le_rfl, ?_⟩
      unfold shiftedPositive partialSum
      have : ∀ i ∈ Finset.range (N + 1), max 0 (q + a i) = q + a i := by
        intro i hi
        rw [Finset.mem_range] at hi
        have := hd i N (by omega) (by omega)
        exact max_eq_right (by linarith)
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    · obtain ⟨k, hk, hks⟩ := ih hd'
      refine ⟨k, by omega, ?_⟩
      unfold shiftedPositive at hks ⊢
      rw [Finset.sum_range_succ, hks, max_eq_left (by linarith)]
      ring

theorem dp_main : ∀ (n : ℕ) (μ nu : ℕ → ℤ),
    decreasingOn μ (n + 1) → decreasingOn nu (n + 1) →
    partialSum μ (n + 1) = partialSum nu (n + 1) →
    ((∀ k ≤ n + 1, partialSum μ k ≤ partialSum nu k) ↔
      ∀ q : ℤ, shiftedPositive μ (n + 1) q ≤ shiftedPositive nu (n + 1) q) := by
  intro n μ nu hμ hν _
  constructor
  · intro h q
    obtain ⟨k, hk, hks⟩ := dp_attain μ q (n + 1) hμ
    rw [hks]
    have := dp_lower nu (n + 1) k hk q
    have := h k hk
    linarith
  · intro h k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [partialSum]
    · set q := -nu (k - 1) with hq
      have hup : shiftedPositive nu (n + 1) q ≤ (k : ℤ) * q + partialSum nu k := by
        unfold shiftedPositive partialSum
        rw [dp_split nu k (n + 1) hk]
        have h1 : ∑ i ∈ Finset.range k, max 0 (q + nu i) = (k : ℤ) * q + ∑ i ∈ Finset.range k, nu i := by
          have : ∀ i ∈ Finset.range k, max 0 (q + nu i) = q + nu i := by
            intro i hi
            rw [Finset.mem_range] at hi
            have := hν i (k - 1) (by omega) (by omega)
            exact max_eq_right (by linarith)
          rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
        have h2 : ∑ i ∈ Finset.Ico k (n + 1), max 0 (q + nu i) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          rw [Finset.mem_Ico] at hi
          have := hν (k - 1) i (by omega) hi.2
          exact max_eq_left (by linarith)
        rw [h1, h2, add_zero]
      have hlow := dp_lower μ (n + 1) k hk q
      have := h q
      linarith

end OMA.S_arxiv_2504_04489

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_04489.main := by
  exact OMA.S_arxiv_2504_04489.dp_main
