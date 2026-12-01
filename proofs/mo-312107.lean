import OMAStatements.S_mo_312107
import Mathlib

/-!
Proof for mo-312107. A faithful placement p kills every within-block difference, hence the whole
span W, while a cross-block difference is nonzero at p, so it is not in W. Conversely, let K be
the common kernel of W (its dual coannihilator). Since W is the annihilator of K
(`Subspace.dualCoannihilator_dualAnnihilator_eq`), each cross-block difference f ∉ W is nonzero on
K, so its kernel in K is a proper subspace. A real vector space is not a finite union of proper
subspaces (`Subspace.exists_eq_top_of_iUnion_eq_univ`), so some p ∈ K avoids all these kernels;
it is faithful.
-/

open OMA.S_mo_312107

namespace OMA.P312107

theorem diff_apply {n : ℕ} (c : Fin 3) (i j : Fin n) (p : Placement n) :
    lineDifference c i j p = lineValue c (p i) - lineValue c (p j) := by
  simp [lineDifference]

end OMA.P312107

open OMA.P312107 in
theorem OMA.solution : type_of% @OMA.S_mo_312107.main := by
  intro n _ parts _
  constructor
  · rintro ⟨p, hp⟩ c i j hr hmem
    have hW : withinBlockSpan parts ≤ LinearMap.ker (Module.Dual.eval ℝ (Placement n) p) := by
      rw [withinBlockSpan, Submodule.span_le]
      rintro f ⟨c', i', j', hr', rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, Module.Dual.eval_apply, diff_apply]
      rw [(hp c' i' j').1 hr', sub_self]
    have h0 := hW hmem
    simp only [LinearMap.mem_ker, Module.Dual.eval_apply, diff_apply, sub_eq_zero] at h0
    exact hr ((hp c i j).2 h0)
  · intro h
    set W := withinBlockSpan parts
    set K := W.dualCoannihilator
    have hWK : K.dualAnnihilator = W := Subspace.dualCoannihilator_dualAnnihilator_eq
    let ι := {t : Fin 3 × Fin n × Fin n // ¬ (parts t.1).r t.2.1 t.2.2}
    let H : ι → Submodule ℝ K := fun t =>
      LinearMap.ker ((lineDifference t.1.1 t.1.2.1 t.1.2.2).comp K.subtype)
    have hH : ∀ t, H t ≠ ⊤ := by
      intro t htop
      apply h t.1.1 t.1.2.1 t.1.2.2 t.2
      rw [← hWK, Submodule.mem_dualAnnihilator]
      intro w hw
      have : (⟨w, hw⟩ : K) ∈ H t := htop ▸ Submodule.mem_top
      simpa [H] using this
    have hU : ⋃ t, (H t : Set K) ≠ Set.univ := by
      intro hcov
      obtain ⟨t, ht⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcov
      exact hH t ht
    obtain ⟨x, hx⟩ : ∃ x : K, x ∉ ⋃ t, (H t : Set K) := by
      by_contra hcon
      push Not at hcon
      exact hU (Set.eq_univ_of_forall hcon)
    simp only [Set.mem_iUnion, not_exists] at hx
    refine ⟨x.1, fun c i j => ⟨fun hr => ?_, fun he => ?_⟩⟩
    · have hf : lineDifference c i j ∈ W := Submodule.subset_span ⟨c, i, j, hr, rfl⟩
      have := (Submodule.mem_dualCoannihilator (x : Placement n)).1 x.2 _ hf
      rw [diff_apply, sub_eq_zero] at this
      exact this
    · by_contra hr
      apply hx ⟨(c, i, j), hr⟩
      simp only [H, SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply,
        Submodule.subtype_apply, diff_apply, sub_eq_zero]
      exact he
