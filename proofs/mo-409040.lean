import OMAStatements.S_mo_409040
open OMA.S_mo_409040
namespace OMAAux_S_mo_409040

theorem main_aux :
    ∀ {m r s : ℕ} (A : (Fin m → ℝ) →ₗ[ℝ] ((Fin r → ℝ) × (Fin s → ℝ)))
      (E : ((Fin r → ℝ) × (Fin s → ℝ)) ≃ₗ[ℝ] ((Fin r → ℝ) × (Fin s → ℝ))),
      Function.Surjective (fun x => (E (A x)).1) →
      (∀ x, (E (A x)).2 = 0) →
      let E₂ := (LinearMap.snd ℝ (Fin r → ℝ) (Fin s → ℝ)).comp E.toLinearMap
      A.range = E₂.ker ∧
      let v : Fin r → (Fin r → ℝ) × (Fin s → ℝ) :=
        fun i => E.symm (Pi.single i 1, 0)
      LinearIndependent ℝ v ∧ Submodule.span ℝ (Set.range v) = A.range  := by
  intro m r s A E hsur hz E₂
  let w : (Fin r → ℝ) →ₗ[ℝ] ((Fin r → ℝ) × (Fin s → ℝ)) := E.symm.toLinearMap ∘ₗ LinearMap.inl ℝ (Fin r → ℝ) (Fin s → ℝ)
  have h1 : A.range = E₂.ker := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      exact hz x
    · intro y hy
      have hy' : (E y).2 = 0 := hy
      obtain ⟨x, hx⟩ := hsur (E y).1
      exact ⟨x, E.injective (Prod.ext hx ((hz x).trans hy'.symm))⟩
  have h2 : LinearMap.range w = E₂.ker := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      show (E (E.symm (x, 0))).2 = 0
      rw [E.apply_symm_apply]
    · intro y hy
      have hy' : (E y).2 = 0 := hy
      refine ⟨(E y).1, ?_⟩
      show E.symm ((E y).1, 0) = y
      rw [← hy']
      exact E.symm_apply_apply y
  refine ⟨h1, ?_⟩
  intro v
  have hv : v = fun i => w (Pi.basisFun ℝ (Fin r) i) := by
    funext i
    rw [Pi.basisFun_apply]
    rfl
  have inj : LinearMap.ker w = ⊥ := by
    refine LinearMap.ker_eq_bot.mpr fun a b h => ?_
    exact (Prod.ext_iff.mp (E.symm.injective h)).1
  constructor
  · rw [hv]
    exact (Pi.basisFun ℝ (Fin r)).linearIndependent.map' w inj
  · rw [hv, h1, ← h2, show (Set.range fun i => w (Pi.basisFun ℝ (Fin r) i)) = w '' Set.range (Pi.basisFun ℝ (Fin r)) from
      Set.range_comp w _, Submodule.span_image, (Pi.basisFun ℝ (Fin r)).span_eq, Submodule.map_top]
end OMAAux_S_mo_409040

theorem OMA.solution : type_of% @OMA.S_mo_409040.main := by exact @OMAAux_S_mo_409040.main_aux
