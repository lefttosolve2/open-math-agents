import OMAStatements.S_arxiv_2101_06276

namespace OMA.X_arxiv_2101_06276
open OMA.S_arxiv_2101_06276 Module

section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (P Q : V →ₗ[K] V)

def Phi : (V × V × V) →ₗ[K] (V × V × V × V) where
  toFun x := (x.1 + x.2.1, x.1 + P x.2.1, x.1 + x.2.2, x.1 + Q x.2.2)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]
    refine Prod.ext (by abel_nf) (Prod.ext (by abel_nf) (Prod.ext (by abel_nf) (by abel_nf)))
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, Prod.smul_mk, smul_add]

def Psi : V →ₗ[K] (V × V × V) where
  toFun a := (a, -a, -a)
  map_add' x y := by simp only [neg_add, Prod.mk_add_mk]
  map_smul' c x := by simp only [smul_neg, RingHom.id_apply, Prod.smul_mk]

theorem Psi_inj : Function.Injective (Psi (K := K) (V := V)) := by
  intro a b h
  exact congrArg Prod.fst h

theorem ker_Phi : LinearMap.ker (Phi P Q) =
    (LinearMap.ker (P - 1) ⊓ LinearMap.ker (Q - 1)).map (Psi (K := K) (V := V)) := by
  ext ⟨a, b, c⟩
  simp only [LinearMap.mem_ker, Submodule.mem_map, Submodule.mem_inf]
  constructor
  · intro h
    simp only [Phi, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hb : b = -a := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h1
    have hc : c = -a := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h3
    subst hb hc
    refine ⟨a, ⟨?_, ?_⟩, rfl⟩
    · simp only [LinearMap.sub_apply, Module.End.one_apply, map_neg] at h2 ⊢
      rw [sub_eq_zero]; rw [add_neg_eq_zero] at h2; exact h2.symm
    · simp only [LinearMap.sub_apply, Module.End.one_apply, map_neg] at h4 ⊢
      rw [sub_eq_zero]; rw [add_neg_eq_zero] at h4; exact h4.symm
  · rintro ⟨x, ⟨hx1, hx2⟩, hx⟩
    simp only [Psi, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    simp only [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hx1 hx2
    simp only [Phi, LinearMap.coe_mk, AddHom.coe_mk, map_neg, hx1, hx2, add_neg_cancel,
      Prod.mk_eq_zero, and_self]

end

end OMA.X_arxiv_2101_06276

open OMA.S_arxiv_2101_06276 OMA.X_arxiv_2101_06276 Module in
theorem OMA.solution : type_of% @OMA.S_arxiv_2101_06276.main := by
  intro K G V _ _ _ _ _ _ _ ρ g h
  set P := ρ g
  set Q := ρ h
  have hspan : Submodule.span K (rel ρ g h) = LinearMap.range (Phi P Q) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x ⟨v, hv | hv | hv⟩ <;> subst hv
      · exact ⟨(v, 0, 0), by simp [Phi]⟩
      · exact ⟨(0, v, 0), by simp [Phi, P]⟩
      · exact ⟨(0, 0, v), by simp [Phi, Q]⟩
    · rintro _ ⟨⟨a, b, c⟩, rfl⟩
      have e : Phi P Q (a, b, c) = (a, a, a, a) + (b, P b, 0, 0) + (0, 0, c, Q c) := by
        simp only [Phi, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_add_mk, add_zero]
      rw [e]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
        apply Submodule.subset_span
      · exact ⟨a, Or.inl rfl⟩
      · exact ⟨b, Or.inr (Or.inl rfl)⟩
      · exact ⟨c, Or.inr (Or.inr rfl)⟩
  apply Nonempty.intro
  apply LinearEquiv.ofFinrankEq
  have e1 := Submodule.finrank_quotient_add_finrank (Submodule.span K (rel ρ g h))
  rw [hspan] at e1
  have e2 := LinearMap.finrank_range_add_finrank_ker (Phi P Q)
  rw [ker_Phi] at e2
  have e3 := LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (Psi_inj (K := K) (V := V))
    (LinearMap.ker (P - 1) ⊓ LinearMap.ker (Q - 1)))
  have e4 := Submodule.finrank_quotient_add_finrank (LinearMap.range (P - 1))
  have e5 := LinearMap.finrank_range_add_finrank_ker (P - 1)
  have e6 := Submodule.finrank_quotient_add_finrank (LinearMap.range (Q - 1))
  have e7 := LinearMap.finrank_range_add_finrank_ker (Q - 1)
  have e8 := Submodule.finrank_quotient_add_finrank
    (LinearMap.ker (P - 1) ⊔ LinearMap.ker (Q - 1))
  have e9 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (P - 1))
    (LinearMap.ker (Q - 1))
  rw [hspan]
  simp only [Module.finrank_prod] at e1 e2 ⊢
  omega
