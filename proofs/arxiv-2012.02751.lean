import OMAStatements.S_arxiv_2012_02751

open Set Filter OMA.S_arxiv_2012_02751
open scoped Topology

namespace OMA.X_arxiv_2012_02751

lemma countable_net_seq {X I : Type*} [TopologicalSpace X] [T1Space X]
    [LinearOrder I] [Nonempty I] {A : Set X} (hA : A.Countable) {f : I → X}
    {x : X} (hf : ∀ i, f i ∈ A) (ht : Tendsto f atTop (𝓝 x)) (hx : x ∉ A) :
    x ∈ seqClosure A := by
  obtain ⟨a, ha⟩ := hA.exists_eq_range ⟨f (Classical.choice ‹Nonempty I›),
    hf (Classical.choice ‹Nonempty I›)⟩
  have ha' (n : ℕ) : a n ∈ A := ha.symm ▸ Set.mem_range_self n
  have hevent (n : ℕ) : ∀ᶠ i in atTop, f i ≠ a n :=
    ht.eventually (isOpen_compl_singleton.mem_nhds (show x ∈ ({a n}ᶜ : Set X) from
      fun h => hx ((Set.mem_singleton_iff.mp h).symm ▸ ha' n)))
  choose b hb using fun n => eventually_atTop.mp (hevent n)
  have hcofinal (i : I) : ∃ n, i ≤ b n := by
    have hm := hf i
    rw [ha] at hm
    obtain ⟨n, hn⟩ := hm
    exact ⟨n, le_of_not_ge fun he => hb n i he hn.symm⟩
  have hne (n : ℕ) : (Finset.range (n + 1)).Nonempty := ⟨0, by simp⟩
  let g (n : ℕ) := (Finset.range (n + 1)).sup' (hne n) b
  have hg : Monotone g := by
    intro n m hnm
    exact Finset.sup'_mono b (Finset.range_mono (Nat.succ_le_succ hnm)) (hne n)
  have hgt : Tendsto g atTop atTop := by
    apply hg.tendsto_atTop_atTop
    intro i
    obtain ⟨n, hn⟩ := hcofinal i
    exact ⟨n, hn.trans (Finset.le_sup' b (Finset.mem_range.mpr (Nat.lt_succ_self n)))⟩
  exact ⟨f ∘ g, fun n => hf (g n), ht.comp hgt⟩

end OMA.X_arxiv_2012_02751

open OMA.X_arxiv_2012_02751

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_02751.main := by
  intro X _ _ hp A hA z hz
  by_contra h
  have hN : (closure (seqClosure A \ A))ᶜ ∈ 𝓝 z :=
    isClosed_closure.isOpen_compl.mem_nhds h
  obtain ⟨V, hV, hVc, hVsub⟩ := exists_mem_nhds_isClosed_subset hN
  have hr : RadiallyClosed (V ∩ A) := by
    intro κ _ _ f x hf ht
    have hxV : x ∈ V := hVc.mem_of_tendsto ht (Eventually.of_forall fun i => (hf i).1)
    refine ⟨hxV, ?_⟩
    by_contra hxA
    have hxseq := countable_net_seq hA (fun i => (hf i).2) ht hxA
    exact (hVsub hxV) (subset_closure ⟨hxseq, hxA⟩)
  have hclosed := hp (V ∩ A) hr
  have hzcl : z ∈ closure (V ∩ A) := by
    apply mem_closure_iff_nhds.mpr
    intro U hU
    obtain ⟨y, ⟨hyU, hyV⟩, hyA⟩ := mem_closure_iff_nhds.mp hz.1 (U ∩ V) (inter_mem hU hV)
    exact ⟨y, hyU, hyV, hyA⟩
  exact hz.2 (hclosed.closure_subset hzcl).2
