import OMAStatements.S_arxiv_2101_06276
import Mathlib

open Module in
theorem OMA.solution : type_of% @OMA.S_arxiv_2101_06276.main := by
  intro K G V _ _ _ _ _ _ _ ρ g h
  set A := ρ g with hA
  set B := ρ h with hB
  let Φ : V × V × V →ₗ[K] V × V × V × V :=
    { toFun := fun x => (x.1 + x.2.1, x.1 + A x.2.1, x.1 + x.2.2, x.1 + B x.2.2)
      map_add' := by
        intro x y
        simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp <;> abel
      map_smul' := by
        intro c x
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, Prod.smul_mk,
          smul_add] }
  have hS : Submodule.span K (OMA.S_arxiv_2101_06276.rel ρ g h) = LinearMap.range Φ := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x ⟨v, rfl | rfl | rfl⟩
      · exact ⟨(v, 0, 0), by simp [Φ]⟩
      · exact ⟨(0, v, 0), by simp [Φ, hA]⟩
      · exact ⟨(0, 0, v), by simp [Φ, hB]⟩
    · rintro _ ⟨⟨a, b, c⟩, rfl⟩
      have e : Φ (a, b, c) = (a, a, a, a) + (b, A b, 0, 0) + (0, 0, c, B c) := by
        simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_add_mk]
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp
      rw [e]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
        apply Submodule.subset_span
      · exact ⟨a, Or.inl rfl⟩
      · exact ⟨b, Or.inr (Or.inl rfl)⟩
      · exact ⟨c, Or.inr (Or.inr rfl)⟩
  let ψ : V →ₗ[K] V × V × V := LinearMap.prod LinearMap.id
    (LinearMap.prod (-LinearMap.id) (-LinearMap.id))
  have hψ : Function.Injective ψ := by
    intro x y hxy
    have := congrArg Prod.fst hxy
    simpa [ψ] using this
  have hker : LinearMap.ker Φ = (LinearMap.ker (A - 1) ⊓ LinearMap.ker (B - 1)).map ψ := by
    ext ⟨a, b, c⟩
    simp only [LinearMap.mem_ker, Submodule.mem_map, Submodule.mem_inf, LinearMap.sub_apply,
      Module.End.one_apply, sub_eq_zero]
    constructor
    · intro hx
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero] at hx
      obtain ⟨h1, h2, h3, h4⟩ := hx
      have hb : b = -a := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact h1
      have hc : c = -a := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact h3
      refine ⟨a, ⟨?_, ?_⟩, ?_⟩
      · rw [hb, map_neg] at h2
        rw [← sub_eq_zero]; rw [← sub_eq_add_neg] at h2
        rw [← neg_eq_zero, neg_sub]; exact h2
      · rw [hc, map_neg] at h4
        rw [← sub_eq_zero]; rw [← sub_eq_add_neg] at h4
        rw [← neg_eq_zero, neg_sub]; exact h4
      · simp [ψ, hb, hc]
    · rintro ⟨x, ⟨hx1, hx2⟩, hx⟩
      simp only [ψ, LinearMap.prod_apply, LinearMap.id_apply, LinearMap.neg_apply,
        Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      simp [Φ, map_neg, hx1, hx2]
  have r1 := LinearMap.finrank_range_add_finrank_ker Φ
  have r2 := LinearMap.finrank_range_add_finrank_ker (A - 1)
  have r3 := LinearMap.finrank_range_add_finrank_ker (B - 1)
  have r4 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (A - 1)) (LinearMap.ker (B - 1))
  have r5 := (Submodule.equivMapOfInjective ψ hψ
    (LinearMap.ker (A - 1) ⊓ LinearMap.ker (B - 1))).finrank_eq
  rw [← hker] at r5
  have q1 := Submodule.finrank_quotient_add_finrank (Submodule.span K (OMA.S_arxiv_2101_06276.rel ρ g h))
  have q2 := Submodule.finrank_quotient_add_finrank (LinearMap.range (A - 1))
  have q3 := Submodule.finrank_quotient_add_finrank (LinearMap.range (B - 1))
  have q4 := Submodule.finrank_quotient_add_finrank (LinearMap.ker (A - 1) ⊔ LinearMap.ker (B - 1))
  rw [hS] at q1
  simp only [Module.finrank_prod] at q1 r1 ⊢
  refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
  rw [hS]
  have t1 : finrank K ((V × V × V × V) ⧸ LinearMap.range Φ) = finrank K V +
      finrank K ↥(LinearMap.ker (A - 1) ⊓ LinearMap.ker (B - 1)) := by omega
  have t2 : finrank K (V ⧸ LinearMap.range (A - 1)) = finrank K ↥(LinearMap.ker (A - 1)) := by omega
  have t3 : finrank K (V ⧸ LinearMap.range (B - 1)) = finrank K ↥(LinearMap.ker (B - 1)) := by omega
  rw [t1, Module.finrank_prod, Module.finrank_prod, t2, t3]
  omega
