import OMAStatements.S_arxiv_2504_04489
import Mathlib

theorem OMA.aux_lower (a : ℕ → ℤ) (q : ℤ) (N k : ℕ) (hk : k ≤ N) :
    (k : ℤ) * q + ∑ i ∈ Finset.range k, a i ≤ ∑ i ∈ Finset.range N, max 0 (q + a i) := by
  have h1 : (k : ℤ) * q + ∑ i ∈ Finset.range k, a i = ∑ i ∈ Finset.range k, (q + a i) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [h1]
  calc ∑ i ∈ Finset.range k, (q + a i) ≤ ∑ i ∈ Finset.range k, max 0 (q + a i) :=
        Finset.sum_le_sum (fun i _ => le_max_right _ _)
    _ ≤ ∑ i ∈ Finset.range N, max 0 (q + a i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
          (fun i _ _ => le_max_left _ _)

theorem OMA.aux_split (a : ℕ → ℤ) (q : ℤ) (N k : ℕ) (hk : k ≤ N)
    (h1 : ∀ i, i < k → 0 ≤ q + a i) (h2 : ∀ i, k ≤ i → i < N → q + a i ≤ 0) :
    ∑ i ∈ Finset.range N, max 0 (q + a i) = (k : ℤ) * q + ∑ i ∈ Finset.range k, a i := by
  rw [← Finset.sum_range_add_sum_Ico _ hk]
  have e1 : ∑ i ∈ Finset.range k, max 0 (q + a i) = ∑ i ∈ Finset.range k, (q + a i) :=
    Finset.sum_congr rfl (fun i hi => max_eq_right (h1 i (Finset.mem_range.mp hi)))
  have e2 : ∑ i ∈ Finset.Ico k N, max 0 (q + a i) = 0 :=
    Finset.sum_eq_zero
      (fun i hi => max_eq_left (h2 i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2))
  rw [e1, e2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    add_zero]

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_04489.main := by
  intro n μ nu hμ hnu htot
  unfold OMA.S_arxiv_2504_04489.decreasingOn at hμ hnu
  unfold OMA.S_arxiv_2504_04489.partialSum at htot ⊢
  unfold OMA.S_arxiv_2504_04489.shiftedPositive
  constructor
  · intro h q
    have hex : ∃ k, k = n + 1 ∨ q + μ k ≤ 0 := ⟨n + 1, Or.inl rfl⟩
    obtain ⟨k, hkspec, hkmin⟩ :
        ∃ k, (k = n + 1 ∨ q + μ k ≤ 0) ∧ ∀ m, m < k → ¬ (m = n + 1 ∨ q + μ m ≤ 0) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
    have hk : k ≤ n + 1 := by
      by_contra hcon
      exact hkmin (n + 1) (by omega) (Or.inl rfl)
    have h1 : ∀ i, i < k → 0 ≤ q + μ i := by
      intro i hi
      have hne := hkmin i hi
      by_contra hcon
      exact hne (Or.inr (by linarith))
    have h2 : ∀ i, k ≤ i → i < n + 1 → q + μ i ≤ 0 := by
      intro i hki hi
      have hk0 : q + μ k ≤ 0 := by
        rcases hkspec with hk1 | hk1
        · omega
        · exact hk1
      have hdec := hμ k i hki hi
      linarith
    rw [OMA.aux_split μ q (n + 1) k hk h1 h2]
    have hA := OMA.aux_lower nu q (n + 1) k hk
    have hB := h k hk
    linarith
  · intro h k hk
    rcases Nat.lt_or_ge k (n + 1) with hlt | hge
    · have hA := OMA.aux_lower μ (-nu k) (n + 1) k hk
      have hB := OMA.aux_split nu (-nu k) (n + 1) k hk
        (fun i hi => by have hdec := hnu i k hi.le hlt; linarith)
        (fun i hki hi => by have hdec := hnu k i hki hi; linarith)
      have hC := h (-nu k)
      linarith
    · have hkeq : k = n + 1 := le_antisymm hk hge
      subst hkeq
      exact htot.le
