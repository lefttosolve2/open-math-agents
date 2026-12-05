import OMAStatements.S_arxiv_2112_01268

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_01268.main := by
  classical
  intro H V _ _ _ _ _ ρ ω halt hnon hpres U W
  let S (x : V) := ∑ g : H, ρ g x
  have hfixed (x : V) : S x ∈ U := by
    intro g
    change ρ g (∑ k : H, ρ k x) = ∑ k : H, ρ k x
    rw [map_sum]
    simp only [← Module.End.mul_apply, ← map_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  have hpair {u : V} (hu : u ∈ U) (x : V) :
      ω u (S x) = (Fintype.card H : ℂ) * ω u x := by
    change ω u (∑ g : H, ρ g x) = _
    rw [map_sum]
    have hterm (g : H) : ω u (ρ g x) = ω u x := by
      have hh := hpres g u x
      rw [hu g] at hh
      exact hh
    simp [hterm, nsmul_eq_mul]
  have hc : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hdis : Disjoint U W := by
    rw [Submodule.disjoint_def]
    intro u hu hw
    apply hnon.1
    intro x
    have hp := hpair hu x
    rw [halt.isRefl _ _ (hw _ (hfixed x))] at hp
    exact (mul_eq_zero.mp hp.symm).resolve_left hc
  have hcompl : IsCompl U W := (ω.isCompl_orthogonal_iff_disjoint halt.isRefl).mpr hdis
  refine ⟨ω.nondegenerate_restrict_of_disjoint_orthogonal halt.isRefl hdis, ?_,
    hcompl, ?_, ?_⟩
  · apply ω.nondegenerate_restrict_of_disjoint_orthogonal halt.isRefl
    rw [show ω.orthogonal W = U from ω.orthogonal_orthogonal hnon halt.isRefl U]
    exact hdis.symm
  · intro g x hx u hu
    have hh := hpres g u x
    rw [hu g, hx u hu] at hh
    exact hh
  · intro W' hcompl' hinv
    have hle : W' ≤ W := by
      intro x hx u hu
      have hs : S x ∈ W' := W'.sum_mem (fun g _ => hinv g x hx)
      have hz := (Submodule.disjoint_def.mp hcompl'.disjoint) (S x) (hfixed x) hs
      have hp := hpair hu x
      rw [hz, map_zero] at hp
      exact (mul_eq_zero.mp hp.symm).resolve_left hc
    apply le_antisymm hle
    intro x hx
    have hsup : x ∈ U ⊔ W' := by rw [hcompl'.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hsup
    have haW : a ∈ W := by
      have hsub := W.sub_mem hx (hle hb)
      simpa [← hab] using hsub
    have ha0 := Submodule.disjoint_def.mp hdis a ha haW
    simpa [ha0, ← hab] using hb
