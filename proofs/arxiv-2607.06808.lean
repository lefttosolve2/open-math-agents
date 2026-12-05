import OMAStatements.S_arxiv_2607_06808
import Mathlib.Data.Set.Card

open Set Filter TopologicalSpace
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06808.main := by
  classical
  intro X _ _ _ noSeq noCopies tower
  obtain ⟨K,hK,split⟩ := tower
  have descent : ∀ c : ℕ, ∀ n, (K n).Finite → (K n).ncard = c → False := by
    intro c
    induction c using Nat.strong_induction_on with
    | h c ih =>
      intro n hfin hc
      obtain ⟨A,B,hA,hB,hd,⟨e⟩,⟨f⟩⟩ := split n
      obtain ⟨z,hz⟩ := (hK (n+1)).1
      let b := f ⟨z,hz⟩
      have hstrict : A ⊂ K n := by
        refine ⟨hA, fun rev => ?_⟩
        exact Set.disjoint_left.mp hd (rev (hB b.property)) b.property
      have : Finite A := (hfin.subset hA).to_subtype
      have : Finite (K (n+1)) := Finite.of_injective e e.injective
      have he : (K (n+1)).ncard = A.ncard := Nat.card_congr e.toEquiv
      exact ih _ (by rw [he,←hc]; exact Set.ncard_lt_ncard hstrict hfin)
        (n+1) (Set.toFinite _) rfl
  have hnm (n : ℕ) : ¬ MetrizableSpace (K n) := by
    intro hm
    have : Infinite (K n) := by
      apply not_finite_iff_infinite.mp
      exact fun h => descent _ n (Set.toFinite _) rfl
    have : CompactSpace (K n) := isCompact_iff_compactSpace.mp (hK n).2
    let u := Infinite.natEmbedding (K n)
    obtain ⟨x,φ,hφ,ht⟩ := CompactSpace.tendsto_subseq u
    exact noSeq _ x.val (Subtype.val_injective.comp (u.injective.comp hφ.injective))
      (continuous_subtype_val.continuousAt.tendsto.comp ht)
  obtain ⟨A,B,_,_,hd,⟨e⟩,⟨f⟩⟩ := split 0
  have : CompactSpace (K (0+1)) := isCompact_iff_compactSpace.mp (hK _).2
  have hca : IsClosed A := (isCompact_iff_compactSpace.mpr e.compactSpace).isClosed
  have hcb : IsClosed B := (isCompact_iff_compactSpace.mpr f.compactSpace).isClosed
  have hma : ¬ MetrizableSpace A := fun _ => hnm _ e.isEmbedding.metrizableSpace
  have hmb : ¬ MetrizableSpace B := fun _ => hnm _ f.isEmbedding.metrizableSpace
  exact (noCopies A B hca hcb hd hma hmb).false (e.symm.trans f)
