import OMAStatements.S_arxiv_2101_06276
import Mathlib



theorem OMA.solution : type_of% @OMA.S_arxiv_2101_06276.main := by
  intro K G V _ _ _ _ _ _ _ ρ g h
  obtain ⟨T, hT⟩ : ∃ T : V × V × V →ₗ[K] V × V × V × V,
      ∀ u v w, T (u, v, w) = (u + v, u + ρ g v, u + w, u + ρ h w) :=
    ⟨(LinearMap.fst K V (V × V) + (LinearMap.fst K V V).comp (LinearMap.snd K V (V × V))).prod
      ((LinearMap.fst K V (V × V)
          + (ρ g).comp ((LinearMap.fst K V V).comp (LinearMap.snd K V (V × V)))).prod
        ((LinearMap.fst K V (V × V)
            + (LinearMap.snd K V V).comp (LinearMap.snd K V (V × V))).prod
          (LinearMap.fst K V (V × V)
            + (ρ h).comp ((LinearMap.snd K V V).comp (LinearMap.snd K V (V × V)))))),
      fun u v w => rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : V →ₗ[K] V × V × V, ∀ u, j u = (u, -u, -u) :=
    ⟨(LinearMap.id).prod ((-LinearMap.id).prod (-LinearMap.id)), fun u => rfl⟩
  have hjinj : Function.Injective j := by
    intro x y hxy
    rw [hj, hj] at hxy
    exact (Prod.ext_iff.mp hxy).1
  have hspan : Submodule.span K (OMA.S_arxiv_2101_06276.rel ρ g h) = LinearMap.range T := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x ⟨v, hx | hx | hx⟩
      · exact ⟨(v, 0, 0), by rw [hT, hx]; simp⟩
      · exact ⟨(0, v, 0), by rw [hT, hx]; simp⟩
      · exact ⟨(0, 0, v), by rw [hT, hx]; simp⟩
    · rintro _ ⟨⟨u, v, w⟩, rfl⟩
      rw [hT]
      have e : (u + v, u + ρ g v, u + w, u + ρ h w)
          = (u, u, u, u) + (v, ρ g v, (0:V), (0:V)) + ((0:V), (0:V), w, ρ h w) := by
        simp
      rw [e]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.subset_span
          (show (u, u, u, u) ∈ OMA.S_arxiv_2101_06276.rel ρ g h from ⟨u, Or.inl rfl⟩))
        (Submodule.subset_span
          (show (v, ρ g v, (0:V), (0:V)) ∈ OMA.S_arxiv_2101_06276.rel ρ g h from
            ⟨v, Or.inr (Or.inl rfl)⟩)))
        (Submodule.subset_span
          (show ((0:V), (0:V), w, ρ h w) ∈ OMA.S_arxiv_2101_06276.rel ρ g h from
            ⟨w, Or.inr (Or.inr rfl)⟩))
  have hker : LinearMap.ker T
      = Submodule.map j (LinearMap.ker (ρ g - 1) ⊓ LinearMap.ker (ρ h - 1)) := by
    ext ⟨u, v, w⟩
    rw [LinearMap.mem_ker, hT, Submodule.mem_map]
    constructor
    · intro h0
      simp only [Prod.mk_eq_zero] at h0
      obtain ⟨h1, h2, h3, h4⟩ := h0
      have hv : v = -u := by
        rw [eq_neg_iff_add_eq_zero, add_comm]
        exact h1
      have hw : w = -u := by
        rw [eq_neg_iff_add_eq_zero, add_comm]
        exact h3
      have eg : ρ g u = u := by
        rw [hv, map_neg, ← sub_eq_add_neg, sub_eq_zero] at h2
        exact h2.symm
      have eh : ρ h u = u := by
        rw [hw, map_neg, ← sub_eq_add_neg, sub_eq_zero] at h4
        exact h4.symm
      refine ⟨u, ⟨?_, ?_⟩, ?_⟩
      · show (ρ g - 1) u = 0
        rw [LinearMap.sub_apply]
        show ρ g u - u = 0
        rw [eg, sub_self]
      · show (ρ h - 1) u = 0
        rw [LinearMap.sub_apply]
        show ρ h u - u = 0
        rw [eh, sub_self]
      · rw [hj, hv, hw]
    · rintro ⟨x, ⟨hx1, hx2⟩, hx⟩
      rw [hj] at hx
      simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      have eg : ρ g x = x := by
        have hx1' : (ρ g - 1) x = 0 := hx1
        rw [LinearMap.sub_apply] at hx1'
        exact sub_eq_zero.mp hx1'
      have eh : ρ h x = x := by
        have hx2' : (ρ h - 1) x = 0 := hx2
        rw [LinearMap.sub_apply] at hx2'
        exact sub_eq_zero.mp hx2'
      simp [eg, eh]
  have hf1 := Submodule.finrank_quotient_add_finrank (LinearMap.range T)
  have hf2 := LinearMap.finrank_range_add_finrank_ker T
  have hf3 : Module.finrank K (LinearMap.ker T)
      = Module.finrank K ↥(LinearMap.ker (ρ g - 1) ⊓ LinearMap.ker (ρ h - 1)) := by
    rw [hker]
    exact (Submodule.equivMapOfInjective j hjinj _).finrank_eq.symm
  have hg1 := Submodule.finrank_quotient_add_finrank (LinearMap.range (ρ g - 1))
  have hg2 := LinearMap.finrank_range_add_finrank_ker (ρ g - 1)
  have hh1 := Submodule.finrank_quotient_add_finrank (LinearMap.range (ρ h - 1))
  have hh2 := LinearMap.finrank_range_add_finrank_ker (ρ h - 1)
  have hs1 := Submodule.finrank_quotient_add_finrank
    (LinearMap.ker (ρ g - 1) ⊔ LinearMap.ker (ρ h - 1))
  have hs2 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (ρ g - 1))
    (LinearMap.ker (ρ h - 1))
  have hd4 : Module.finrank K (V × V × V × V) = 4 * Module.finrank K V := by
    simp only [Module.finrank_prod]
    ring
  have hd3 : Module.finrank K (V × V × V) = 3 * Module.finrank K V := by
    simp only [Module.finrank_prod]
    ring
  apply FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
  rw [hspan, Module.finrank_prod, Module.finrank_prod]
  rw [hd4] at hf1
  rw [hd3] at hf2
  omega
