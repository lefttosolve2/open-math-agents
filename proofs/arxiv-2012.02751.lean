import OMAStatements.S_arxiv_2012_02751

open OMA.S_arxiv_2012_02751
open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_02751.main := by
  intro X _ _ hPR A hA z hz
  have hz_cl : z ∈ closure A := hz.1
  have hz_not : z ∉ A := hz.2
  by_contra hz_seq
  have hU_nhds : (closure (seqClosure A \ A))ᶜ ∈ 𝓝 z :=
    isClosed_closure.isOpen_compl.mem_nhds hz_seq
  obtain ⟨C, ⟨hC_nhds, hC_closed⟩, hC_sub⟩ := (closed_nhds_basis z).mem_iff.1 hU_nhds
  let B : Set X := C ∩ seqClosure A
  have hB_sub_A : B ⊆ A := by
    intro p hp
    by_contra hpA
    exact hC_sub hp.1 (subset_closure ⟨hp.2, hpA⟩)
  have hz_cl_B : z ∈ closure B := by
    rw [mem_closure_iff_nhds]
    intro V hV
    have hVC : V ∩ C ∈ 𝓝 z := inter_mem hV hC_nhds
    obtain ⟨a, haVC, haA⟩ := mem_closure_iff_nhds.1 hz_cl (V ∩ C) hVC
    exact ⟨a, haVC.1, haVC.2, subset_seqClosure haA⟩
  have hz_not_B : z ∉ B := fun hB => hz_not (hB_sub_A hB)
  have hB_rad : RadiallyClosed B := by
    intro κ _ _ f x hfB hfx
    have hxC : x ∈ C := hC_closed.mem_of_tendsto hfx (Eventually.of_forall fun i => (hfB i).1)
    have hfA : ∀ i, f i ∈ A := fun i => hB_sub_A (hfB i)
    have hx_seq : x ∈ seqClosure A := by
      by_cases hfreq : ∃ a : X, ∃ᶠ i in atTop, f i = a
      · obtain ⟨a, ha⟩ := hfreq
        have hxa : x = a := by
          by_contra hne
          obtain ⟨U, V, hUo, hVo, hxU, haV, hUV⟩ := t2_separation hne
          have h1 : ∀ᶠ i in atTop, f i ∈ U := hfx (hUo.mem_nhds hxU)
          have h2 : ∃ i, f i ∈ U ∧ f i = a := (ha.and_eventually h1).exists.imp fun _ h => ⟨h.2, h.1⟩
          obtain ⟨i, hiU, rfl⟩ := h2
          exact Set.disjoint_left.1 hUV hiU haV
        obtain ⟨i, hi⟩ := ha.exists
        have haA : a ∈ A := hi ▸ hfA i
        exact hxa ▸ subset_seqClosure haA
      · push Not at hfreq
        have hA_ne : A.Nonempty := ⟨f (Classical.arbitrary _), hfA _⟩
        have : Countable A := hA.to_subtype
        have : Nonempty A := hA_ne.to_subtype
        obtain ⟨s, hs⟩ := exists_surjective_nat A
        have hg : ∀ a : A, ∃ i0 : κ.ord.ToType, ∀ j, i0 ≤ j → f j ≠ (a : X) :=
          fun a => eventually_atTop.1 (hfreq (a : X))
        choose g hg_spec using hg
        have hunb : ∀ i : κ.ord.ToType, ∃ n : ℕ, i ≤ g (s n) := by
          intro i
          by_contra hle
          push Not at hle
          have hi_A : ∃ a : A, (a : X) = f i := ⟨⟨f i, hfA i⟩, rfl⟩
          obtain ⟨a, ha_eq⟩ := hi_A
          obtain ⟨n, rfl⟩ := hs a
          have hlt : g (s n) < i := hle n
          exact hg_spec (s n) i hlt.le ha_eq.symm
        let φ : ℕ → κ.ord.ToType := Nat.rec (g (s 0)) fun n acc => max acc (g (s (n + 1)))
        have hφ_mono : Monotone φ := monotone_nat_of_le_succ fun n => le_max_left _ _
        have hφ_cof : ∀ i : κ.ord.ToType, ∃ n : ℕ, i ≤ φ n := by
          intro i
          obtain ⟨n, hn⟩ := hunb i
          refine ⟨n, hn.trans ?_⟩
          cases n with
          | zero => exact le_rfl
          | succ m => exact le_max_right _ _
        have htend_sub : Tendsto (f ∘ φ) atTop (𝓝 x) := by
          rw [tendsto_nhds]
          intro U hUo hxU
          obtain ⟨i0, hi0⟩ := eventually_atTop.1 (hfx (hUo.mem_nhds hxU))
          obtain ⟨n0, hn0⟩ := hφ_cof i0
          exact Filter.eventually_atTop.2 ⟨n0, fun n hn => hi0 (φ n) (hn0.trans (hφ_mono hn))⟩
        exact ⟨f ∘ φ, fun n => hfA (φ n), htend_sub⟩
    exact ⟨hxC, hx_seq⟩
  have hB_closed : IsClosed B := hPR B hB_rad
  exact hz_not_B (hB_closed.closure_eq ▸ hz_cl_B)
