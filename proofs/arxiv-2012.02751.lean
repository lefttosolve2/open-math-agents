import OMAStatements.S_arxiv_2012_02751

open OMA.S_arxiv_2012_02751 Filter
open scoped Topology

private theorem radiallyClosed_of_countable {X : Type*} [TopologicalSpace X] [T1Space X]
    {A : Set X} (hc : A.Countable) (hs : IsSeqClosed A) : RadiallyClosed A := by
  classical
  intro κ _ hκ f x hf hx
  by_contra hxa
  have hn : A.Nonempty := ⟨f (Classical.choice hκ), hf _⟩
  let _ : Nonempty A := Set.nonempty_coe_sort.mpr hn
  let _ : Countable A := hc.to_subtype
  obtain ⟨a, ha⟩ := exists_surjective_nat A
  have avoid (n : ℕ) : ∃ i : κ.ord.ToType, ∀ j ≥ i, f j ≠ (a n : X) := by
    have hne : x ≠ (a n : X) := fun he => hxa (he.symm ▸ (a n).2)
    exact eventually_atTop.1 (hx.eventually (isOpen_compl_singleton.mem_nhds hne))
  choose cutoff hcutoff using avoid
  have hcofinal (i : κ.ord.ToType) : ∃ n, i ≤ cutoff n := by
    obtain ⟨n, hn⟩ := ha ⟨f i, hf i⟩
    refine ⟨n, le_of_not_ge fun hle => hcutoff n i hle ?_⟩
    exact (congrArg Subtype.val hn).symm
  let b : ℕ → κ.ord.ToType :=
    Nat.rec (cutoff 0) (fun n prev => max prev (cutoff (n + 1)))
  have hbc (n : ℕ) : cutoff n ≤ b n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  have hm : Monotone b := monotone_nat_of_le_succ fun _ => le_max_left _ _
  have hb : Tendsto b atTop atTop := hm.tendsto_atTop_atTop fun i => by
    obtain ⟨n, hn⟩ := hcofinal i
    exact ⟨n, hn.trans (hbc n)⟩
  exact hxa (hs (fun n => hf (b n)) (hx.comp hb))

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_02751.main := by
  intro X _ _ hp A hc z hz
  by_contra hz'
  have hcompl : (closure (seqClosure A \ A))ᶜ ∈ 𝓝 z :=
    isClosed_closure.isOpen_compl.mem_nhds hz'
  obtain ⟨N, ⟨hN, hclosed⟩, hNsub⟩ := (closed_nhds_basis z).mem_iff.mp hcompl
  let B := N ∩ A
  have hs : IsSeqClosed B := by
    intro f x hf hx
    have hxN := hclosed.mem_of_tendsto hx (Eventually.of_forall fun n => (hf n).1)
    have hxseq : x ∈ seqClosure A := ⟨f, fun n => (hf n).2, hx⟩
    have hxA : x ∈ A := by
      by_contra hxA
      have hnot : x ∉ closure (seqClosure A \ A) := hNsub hxN
      exact hnot (subset_closure ⟨hxseq, hxA⟩)
    exact ⟨hxN, hxA⟩
  have hBclosed := hp B (radiallyClosed_of_countable (hc.mono Set.inter_subset_right) hs)
  have hzB : z ∈ closure B := by
    refine mem_closure_iff_nhds.mpr fun U hU => ?_
    obtain ⟨x, hx⟩ := mem_closure_iff_nhds.mp hz.1 (U ∩ N) (inter_mem hU hN)
    exact ⟨x, hx.1.1, hx.1.2, hx.2⟩
  rw [hBclosed.closure_eq] at hzB
  exact hz.2 hzB.2
