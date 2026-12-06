import OMAStatements.S_mo_209391
import Mathlib

/-!
# Compact spaces with a proper dense copy are non-Hausdorff (MathOverflow 209391)

1. In a compact `T2Space`, the continuous image of `univ` under an embedding is compact,
   hence closed; if it is also dense, it must be `univ`, contradicting non-surjectivity.
2. On `CofiniteTopology ℕ`, `of ∘ Nat.succ ∘ of.symm` is an injective non-surjective
   embedding whose range `{of 0}ᶜ` meets every nonempty cofinite open set (hence dense).
-/

open Topology

theorem OMA.solution : type_of% @OMA.S_mo_209391.main := by
  refine ⟨?_, ?_⟩
  · rintro X _ _ ⟨f, hf_emb, hf_dense, hf_nsurj⟩ hT2
    have hcomp : IsCompact (Set.range f) := by
      rw [← Set.image_univ]
      exact isCompact_univ.image hf_emb.continuous
    have hclosed : IsClosed (Set.range f) := hcomp.isClosed
    have huniv : Set.range f = Set.univ := by
      rw [← hclosed.closure_eq, hf_dense.closure_range]
    exact hf_nsurj (Set.range_eq_univ.mp huniv)
  · let f : CofiniteTopology ℕ → CofiniteTopology ℕ :=
      fun x => CofiniteTopology.of (Nat.succ (CofiniteTopology.of.symm x))
    have hinj : Function.Injective f :=
      CofiniteTopology.of.injective.comp (Nat.succ_injective.comp CofiniteTopology.of.symm.injective)
    refine ⟨f, ?_, ?_, ?_⟩
    · refine ⟨⟨?_⟩, hinj⟩
      ext U
      rw [isOpen_induced_iff]
      constructor
      · intro hU
        rcases Set.eq_empty_or_nonempty U with rfl | hne
        · exact ⟨∅, isOpen_empty, rfl⟩
        · have hfin : (Uᶜ : Set (CofiniteTopology ℕ)).Finite :=
            CofiniteTopology.isOpen_iff.mp hU hne
          refine ⟨(f '' Uᶜ)ᶜ, ?_, ?_⟩
          · rw [CofiniteTopology.isOpen_iff]
            intro _
            simpa [compl_compl] using hfin.image f
          · ext x
            simp [hinj.eq_iff]
      · rintro ⟨V, hV, rfl⟩
        rw [CofiniteTopology.isOpen_iff] at hV ⊢
        intro hne
        have hVne : V.Nonempty := hne.elim fun x hx => ⟨f x, hx⟩
        have hVfin : (Vᶜ : Set (CofiniteTopology ℕ)).Finite := hV hVne
        have hsub : (f ⁻¹' V)ᶜ = f ⁻¹' Vᶜ := rfl
        rw [hsub]
        exact hVfin.preimage hinj.injOn
    · rw [denseRange_iff_closure_range]
      ext x
      simp only [Set.mem_univ, iff_true]
      rw [mem_closure_iff]
      intro U hU hxU
      have hfin : (Uᶜ : Set (CofiniteTopology ℕ)).Finite :=
        CofiniteTopology.isOpen_iff.mp hU ⟨x, hxU⟩
      have hU_inf : U.Infinite := by
        intro hUf
        have huniv_fin : (Set.univ : Set (CofiniteTopology ℕ)).Finite := by
          have := hUf.union hfin
          simpa [Set.union_compl_self] using this
        have hnat_fin : (Set.univ : Set ℕ).Finite := by
          have := huniv_fin.image CofiniteTopology.of.symm
          convert this using 1
          ext n
          simp
        exact Set.infinite_univ hnat_fin
      have hne_sub : (U \ {CofiniteTopology.of 0}).Nonempty :=
        (hU_inf.sdiff (Set.finite_singleton _)).nonempty
      obtain ⟨y, hyU, hy0⟩ := hne_sub
      have hy0' : CofiniteTopology.of.symm y ≠ 0 := by
        intro h
        exact hy0 (by simp [← h])
      have hypos : 0 < CofiniteTopology.of.symm y := Nat.pos_of_ne_zero hy0'
      refine ⟨y, hyU, CofiniteTopology.of (CofiniteTopology.of.symm y - 1), ?_⟩
      dsimp [f]
      simp only [Equiv.symm_apply_apply]
      rw [Nat.sub_add_cancel hypos]
      exact Equiv.apply_symm_apply _ y
    · intro hsurj
      obtain ⟨n, hn⟩ := hsurj (CofiniteTopology.of 0)
      dsimp [f] at hn
      exact Nat.succ_ne_zero _ (CofiniteTopology.of.injective hn)
