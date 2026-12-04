import OMAStatements.S_mo_215026

open MeasureTheory Set
open scoped ContDiff Manifold

namespace OMA.X_mo_215026

theorem hyp1 : ∀ y : ℝ, ∃ (U : Set ℝ) (p : ℝ → ℝ), IsOpen U ∧ y ∈ U ∧
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ p U ∧
    ∀ z ∈ U, Function.Surjective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) p z) ∧
      LinearMap.ker (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) p z).toLinearMap = (⊥ : Submodule ℝ ℝ) := by
  intro y
  refine ⟨univ, id, isOpen_univ, mem_univ y, contMDiff_id.contMDiffOn, fun z _ => ?_⟩
  rw [mfderiv_id]
  refine ⟨fun w => ⟨w, rfl⟩, ?_⟩
  exact LinearMap.ker_id

theorem hyp2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ × ℝ => x.2) :=
  contMDiff_snd

theorem hyp3 : ∀ x : ℝ × ℝ, LinearMap.range
    (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun x : ℝ × ℝ => x.2) x).toLinearMap ⊔
      (⊥ : Submodule ℝ ℝ) = ⊤ := by
  intro x
  apply eq_top_iff.mpr
  intro w _
  apply Submodule.mem_sup_left
  refine ⟨(0, w), ?_⟩
  have e : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun x : ℝ × ℝ => x.2) x =
      ContinuousLinearMap.snd ℝ ℝ ℝ := mfderiv_snd
  rw [ContinuousLinearMap.coe_coe, e]
  rfl

theorem bad (s : ℝ) : ¬ ∀ m : ℝ, LinearMap.range
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => (fun x : ℝ × ℝ => x.2) (x, s)) m).toLinearMap ⊔
      (⊥ : Submodule ℝ ℝ) = ⊤ := by
  intro h
  have h0 := h 0
  have e : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => (fun x : ℝ × ℝ => x.2) (x, s)) 0 = 0 :=
    mfderiv_const
  have h1 := (Submodule.eq_top_iff'.mp h0) 1
  obtain ⟨y, ⟨z, hz⟩, w, hw, hyw⟩ := Submodule.mem_sup.mp h1
  have hw' : w = 0 := hw
  have hy : y = 0 := by
    rw [← hz]
    change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => (fun x : ℝ × ℝ => x.2) (x, s)) 0) z = 0
    rw [e]
    rfl
  rw [hy, hw'] at hyw
  have h2 : (0 : ℝ) + 0 = 1 := hyw
  norm_num at h2

end OMA.X_mo_215026

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215026.main) := by
  intro h
  have key := h ℝ ℝ ℝ ℝ ℝ ℝ ℝ (fun _ => ⊥) (fun x => x.2)
    OMA.X_mo_215026.hyp1 OMA.X_mo_215026.hyp2 OMA.X_mo_215026.hyp3 0
  have hset : {s : ℝ | ¬ ∀ m : ℝ, LinearMap.range
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => (fun x : ℝ × ℝ => x.2) (x, s)) m).toLinearMap ⊔
        (⊥ : Submodule ℝ ℝ) = ⊤} = univ := by
    ext s
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact OMA.X_mo_215026.bad s
  rw [hset, chartAt_self_eq] at key
  simp at key
