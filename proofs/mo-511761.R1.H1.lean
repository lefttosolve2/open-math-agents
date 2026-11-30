import OMAReductions.R_mo_511761_R1
import Mathlib

-- READY step mo-511761.R1.H1 | PR 113369 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3mo

abbrev R := MvPolynomial (Fin 3) ℂ

lemma LB3mo_fin (M J : Ideal R) [hM : M.IsMaximal] (k : ℕ) (hk : k ≠ 0) (hJ : M ^ k ≤ J) :
    Module.Finite ℂ (R ⧸ J) := by
  have hN : IsNoetherianRing (R ⧸ J) := inferInstance
  have hK : Ring.KrullDimLE 0 (R ⧸ J) := by
    refine Ring.KrullDimLE.mk₀ fun P hP => ?_
    have h1 : (P.comap (Ideal.Quotient.mk J)).IsPrime := hP.comap _
    have h2 : M ≤ P.comap (Ideal.Quotient.mk J) := by
      rw [← h1.pow_le_iff hk]  
      intro x hx
      have : x ∈ J := hJ hx
      simp [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr this]
    have h3 : P.comap (Ideal.Quotient.mk J) = M := (hM.eq_of_le h1.ne_top h2).symm
    have : (P.comap (Ideal.Quotient.mk J)).IsMaximal := h3 ▸ hM
    have h4 := Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective P
    have h5 := Ideal.IsMaximal.map_of_surjective_of_ker_le (f := Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective (m := P.comap (Ideal.Quotient.mk J)) (by rw [Ideal.mk_ker]; intro x hx; simp [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx])
    rwa [h4] at h5
  have : IsArtinianRing (R ⧸ J) := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  exact Module.finite_of_isArtinianRing ℂ (R ⧸ J)

theorem LB3mo_H1 : ∀ (I : Ideal R) (f : R), f ∉ I →
    ∃ J : Ideal R, I ≤ J ∧ f ∉ J ∧ Module.Finite ℂ (R ⧸ J) := by
  intro I f hf
  set x : R ⧸ I := Ideal.Quotient.mk I f with hx
  let C : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R (R ⧸ I) x)
  have hC : ∀ r : R, r ∈ C ↔ r • x = 0 := fun r => by simp [C]
  have hC1 : C ≠ ⊤ := by
    intro h
    have : (1 : R) ∈ C := h ▸ Submodule.mem_top
    rw [hC] at this
    apply hf
    simpa [hx, Ideal.Quotient.eq_zero_iff_mem] using this
  obtain ⟨M, hM, hCM⟩ := Ideal.exists_le_maximal C hC1
  have key : x ∉ (⨅ i : ℕ, M ^ i • (⊤ : Submodule R (R ⧸ I))) := by
    intro h
    obtain ⟨r, hr⟩ := (M.mem_iInf_smul_pow_eq_bot_iff x).mp h
    have h1 : (r : R) - 1 ∈ C := by
      rw [hC, sub_smul, hr, one_smul, sub_self]
    have h2 : (r : R) - 1 ∈ M := hCM h1
    have h3 : (1 : R) ∈ M := by
      have := M.sub_mem r.2 h2
      simpa using this
    exact hM.ne_top ((Ideal.eq_top_iff_one _).mpr h3)
  rw [Submodule.mem_iInf] at key
  push Not at key
  obtain ⟨k, hk⟩ := key
  have hk0 : k ≠ 0 := by
    rintro rfl
    apply hk
    rw [pow_zero, one_smul]; trivial
  refine ⟨I ⊔ M ^ k, le_sup_left, ?_, ?_⟩
  · intro hmem
    apply hk
    obtain ⟨i, hi, m, hm, hfm⟩ := Submodule.mem_sup.mp hmem
    have : x = m • (1 : R ⧸ I) := by
      rw [hx, ← hfm]
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hi, zero_add]; rw [← Algebra.algebraMap_eq_smul_one]; rfl
    rw [this]
    exact Submodule.smul_mem_smul hm Submodule.mem_top
  · exact LB3mo_fin M _ k hk0 le_sup_right

end LB3mo

theorem OMA.solution : OMA.R_mo_511761_R1.H1 := LB3mo.LB3mo_H1
