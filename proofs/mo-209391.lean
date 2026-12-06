import OMAStatements.S_mo_209391
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_209391.main := by
  refine ⟨?_, ?_⟩
  · intro X _ _ ⟨f, hf, hd, hs⟩ h2
    apply hs
    have hc : IsClosed (Set.range f) := (isCompact_range hf.continuous).isClosed
    have := hd.closure_range
    rw [hc.closure_eq] at this
    exact Set.range_eq_univ.mp this
  · let f : CofiniteTopology ℕ → CofiniteTopology ℕ :=
      fun n => CofiniteTopology.of (CofiniteTopology.of.symm n + 1)
    have hinj : Function.Injective f := by
      intro a b h; simpa [f] using h
    have hcont : Continuous f := by
      rw [continuous_def]
      intro s hs
      rw [CofiniteTopology.isOpen_iff] at hs ⊢
      intro hne
      obtain ⟨x, hx⟩ := hne
      have hsc := hs ⟨f x, hx⟩
      rw [← Set.preimage_compl]
      exact hsc.preimage hinj.injOn
    have hopen : IsOpenMap f := by
      intro U hU
      rw [CofiniteTopology.isOpen_iff] at hU ⊢
      intro hne
      have hUne : U.Nonempty := by
        obtain ⟨y, x, hx, _⟩ := hne
        exact ⟨x, hx⟩
      have hUc := hU hUne
      apply ((hUc.image f).insert (CofiniteTopology.of 0)).subset
      intro x hx
      rcases hk : CofiniteTopology.of.symm x with _ | k
      · left
        have : x = CofiniteTopology.of (CofiniteTopology.of.symm x) := rfl
        rw [this, hk]
      · right
        refine ⟨CofiniteTopology.of k, ?_, ?_⟩
        · intro hkU
          apply hx
          refine ⟨CofiniteTopology.of k, hkU, ?_⟩
          show CofiniteTopology.of (k + 1) = x
          rw [← hk]; rfl
        · show CofiniteTopology.of (k + 1) = x
          rw [← hk]; rfl
    refine ⟨f, (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hopen).isEmbedding,
      ?_, ?_⟩
    · rw [DenseRange, dense_iff_inter_open]
      intro U hU hne
      rw [CofiniteTopology.isOpen_iff] at hU
      have hUc := hU hne
      have hT : (CofiniteTopology.of ⁻¹' Uᶜ : Set ℕ).Finite :=
        hUc.preimage CofiniteTopology.of.injective.injOn
      obtain ⟨N, hN⟩ := hT.bddAbove
      refine ⟨CofiniteTopology.of (N + 1), ?_, CofiniteTopology.of N, rfl⟩
      by_contra hc
      have : N + 1 ∈ (CofiniteTopology.of ⁻¹' Uᶜ : Set ℕ) := hc
      have := hN this
      omega
    · intro h
      obtain ⟨a, ha⟩ := h (CofiniteTopology.of 0)
      simp [f] at ha
