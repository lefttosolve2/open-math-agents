import OMAStatements.S_arxiv_2607_06808
open Set Filter TopologicalSpace

private theorem infiniteStages {α : Type*} (K : ℕ → Set α)
    (step : ∀ n, ∃ A : Set α, A ⊂ K n ∧ Nonempty (K (n + 1) ≃ A)) :
    ∀ n, ¬(K n).Finite := by
  classical
  have growth : ∀ d n : ℕ, (K n).Finite → d ≤ (K n).ncard := by
    intro d
    induction d with
    | zero =>
        intro n _
        exact Nat.zero_le _
    | succ d ih =>
        intro n hn
        obtain ⟨A, hsub, ⟨f⟩⟩ := step n
        letI : Fintype A := (hn.subset hsub.le).fintype
        letI : Finite (K (n + 1)) := Finite.of_injective f f.injective
        have hcount : (K (n + 1)).ncard = A.ncard := Nat.card_congr f
        exact Nat.succ_le_of_lt ((ih (n + 1) ((K (n + 1)).toFinite)).trans_lt
          (hcount.trans_lt (Set.ncard_lt_ncard hsub hn)))
  intro n hn
  exact Nat.not_succ_le_self _ (growth ((K n).ncard + 1) n hn)

private theorem infiniteCompactNonmetric {X : Type*} [TopologicalSpace X]
    (hseq : ∀ (u : ℕ → X) (x : X), Function.Injective u →
      ¬ Tendsto u atTop (nhds x)) (K : Set X) (hc : IsCompact K) (hi : ¬K.Finite) :
    ¬ MetrizableSpace K := by
  intro hm
  letI := hm
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hc
  rcases finite_or_infinite K with hf | hI
  · letI := hf
    exact hi K.toFinite
  · letI := hI
    let u := Infinite.natEmbedding K
    obtain ⟨a, φ, hφ, hu⟩ := CompactSpace.tendsto_subseq u
    exact hseq (fun j => (u (φ j) : X)) a
      (Subtype.val_injective.comp (u.injective.comp hφ.injective))
      (continuous_subtype_val.continuousAt.tendsto.comp hu)

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06808.main := by
  classical
  intro X _ _ _ hseq hincomp hcopies
  obtain ⟨K, hK, split⟩ := hcopies
  have hinf := infiniteStages K (fun n => by
    obtain ⟨A, B, hA, hB, hdis, ⟨a⟩, ⟨b⟩⟩ := split n
    obtain ⟨x, hx⟩ := (hK (n + 1)).1
    let p := b ⟨x, hx⟩
    exact ⟨A, Set.ssubset_iff_exists.mpr
      ⟨hA, p.val, hB p.property, fun hp => Set.disjoint_left.mp hdis hp p.property⟩,
      ⟨a.toEquiv⟩⟩)
  obtain ⟨A, B, _, _, hdis, ⟨a⟩, ⟨b⟩⟩ := split 0
  letI : CompactSpace (K (0 + 1)) := isCompact_iff_compactSpace.mp (hK 1).2
  have ha : IsClosed A := (isCompact_iff_compactSpace.mpr a.compactSpace).isClosed
  have hb : IsClosed B := (isCompact_iff_compactSpace.mpr b.compactSpace).isClosed
  have hn := infiniteCompactNonmetric hseq (K 1) (hK 1).2 (hinf 1)
  have hma : ¬MetrizableSpace A := fun h => by
    letI := h
    exact hn a.isEmbedding.metrizableSpace
  have hmb : ¬MetrizableSpace B := fun h => by
    letI := h
    exact hn b.isEmbedding.metrizableSpace
  exact (hincomp A B ha hb hdis hma hmb).false (a.symm.trans b)
