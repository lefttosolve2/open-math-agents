import OMAStatements.S_arxiv_2101_06276
import Mathlib

-- The Lemma of arXiv:2101.06276 (detail.tex), by a dimension count. The relation space is the range
-- of Φ(a, b, c) = (a + b, a + g b, a + c, a + h c), whose kernel is {(a, -a, -a) : a ∈ V^g ∩ V^h}.
-- So both sides have dimension n + dim (V^g ∩ V^h) (rank-nullity for g - 1, h - 1 and
-- dim (A ⊔ B) + dim (A ⊓ B) = dim A + dim B), and equal dimensions give an isomorphism.

namespace OMA.Proof_arxiv_2101_06276

open OMA.S_arxiv_2101_06276 Module

theorem main_proof : ∀ (K G V : Type) [Field K] [CharZero K] [Group G] [Finite G] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (ρ : Representation K G V) (g h : G),
    Nonempty (((V × V × V × V) ⧸ Submodule.span K (rel ρ g h)) ≃ₗ[K]
      (V ⧸ LinearMap.range (ρ g - 1)) × (V ⧸ LinearMap.range (ρ h - 1)) ×
        (V ⧸ (LinearMap.ker (ρ g - 1) ⊔ LinearMap.ker (ρ h - 1)))) := by
  intro K G V _ _ _ _ _ _ _ ρ g h
  set A := LinearMap.ker (ρ g - 1)
  set B := LinearMap.ker (ρ h - 1)
  let Φ : V × V × V →ₗ[K] V × V × V × V :=
    { toFun := fun p => (p.1 + p.2.1, p.1 + ρ g p.2.1, p.1 + p.2.2, p.1 + ρ h p.2.2)
      map_add' := by
        intro p q
        simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp <;> abel
      map_smul' := by
        intro c p
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, Prod.smul_mk,
          smul_add] }
  have hΦ : ∀ p, Φ p = (p.1 + p.2.1, p.1 + ρ g p.2.1, p.1 + p.2.2, p.1 + ρ h p.2.2) :=
    fun _ => rfl
  -- the relation space is the range of Φ
  have hW : Submodule.span K (rel ρ g h) = LinearMap.range Φ := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x ⟨v, rfl | rfl | rfl⟩
      · exact ⟨(v, 0, 0), by simp [hΦ]⟩
      · exact ⟨(0, v, 0), by simp [hΦ]⟩
      · exact ⟨(0, 0, v), by simp [hΦ]⟩
    · rintro _ ⟨⟨a, b, c⟩, rfl⟩
      have e : Φ (a, b, c) = (a, a, a, a) + (b, ρ g b, 0, 0) + (0, 0, c, ρ h c) := by
        simp [hΦ]
      rw [e]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
        exact Submodule.subset_span ⟨_, by tauto⟩
  -- the kernel of Φ
  let ψ : V →ₗ[K] V × V × V := LinearMap.prod LinearMap.id (LinearMap.prod (-LinearMap.id) (-LinearMap.id))
  have hψ : Function.Injective ψ := by
    intro x y hxy
    exact congrArg Prod.fst hxy
  have hker : LinearMap.ker Φ = (A ⊓ B).map ψ := by
    ext ⟨a, b, c⟩
    simp only [LinearMap.mem_ker, hΦ, Prod.mk_eq_zero, Submodule.mem_map, Submodule.mem_inf, A, B,
      LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have hb : b = -a := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h1
      have hc : c = -a := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h3
      subst hb hc
      refine ⟨a, ⟨?_, ?_⟩, ?_⟩
      · rw [map_neg] at h2; exact (sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact h2)).symm
      · rw [map_neg] at h4; exact (sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact h4)).symm
      · rfl
    · rintro ⟨y, ⟨hy1, hy2⟩, hy⟩
      simp only [ψ, LinearMap.prod_apply, LinearMap.neg_apply,
        Prod.mk.injEq] at hy
      obtain ⟨rfl, rfl, rfl⟩ := hy
      refine ⟨by simp, by simp [hy1], by simp, by simp [hy2]⟩
  have hkerdim : finrank K (LinearMap.ker Φ) = finrank K ↥(A ⊓ B) := by
    rw [hker]; exact (Submodule.equivMapOfInjective ψ hψ _).finrank_eq.symm
  -- dimension bookkeeping
  have f1 := Submodule.finrank_quotient_add_finrank (Submodule.span K (rel ρ g h))
  have f2 := LinearMap.finrank_range_add_finrank_ker Φ
  have f3 := LinearMap.finrank_range_add_finrank_ker (ρ g - 1)
  have f4 := LinearMap.finrank_range_add_finrank_ker (ρ h - 1)
  have f5 := Submodule.finrank_quotient_add_finrank (LinearMap.range (ρ g - 1))
  have f6 := Submodule.finrank_quotient_add_finrank (LinearMap.range (ρ h - 1))
  have f7 := Submodule.finrank_quotient_add_finrank (A ⊔ B)
  have f8 := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [hW] at f1
  simp only [Module.finrank_prod] at f1 f2 ⊢
  refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
  rw [hW] at *
  simp only [Module.finrank_prod]
  have eA : finrank K ↥A = finrank K ↥(LinearMap.ker (ρ g - 1)) := rfl
  have eB : finrank K ↥B = finrank K ↥(LinearMap.ker (ρ h - 1)) := rfl
  omega

end OMA.Proof_arxiv_2101_06276

open OMA.Proof_arxiv_2101_06276 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2101_06276.main := main_proof
