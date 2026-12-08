import OMAStatements.S_mo_463585

open MeasureTheory OMA.S_mo_463585

lemma oma_mo463585_translate {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [AddCommGroup V] [Module ℂ V] (μ : Measure G) [μ.IsMulRightInvariant]
    (ρ : Representation ℂ G V) (s : Module.Dual ℂ V)
    (S : testFunctions G →ₗ[ℂ] ↥(smoothDual ρ))
    (hS : ∀ (η : testFunctions G) (v : V),
      (S η).1 v = ∫ y, η.1 y * s (ρ y v) ∂μ)
    (g : G) (η : testFunctions G) :
    S (rightTranslate g η) = smoothDualRepresentation ρ g (S η) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  change (S (rightTranslate g η)).1 v = (S η).1 (ρ g⁻¹ v)
  rw [hS, hS]
  change (∫ y, η.1 (y * g) * s (ρ y v) ∂μ) = _
  calc
    _ = ∫ y, η.1 (y * g) * s (ρ (y * g) (ρ g⁻¹ v)) ∂μ := by
      apply integral_congr_ae
      filter_upwards with y
      have he := congrArg (fun f : Module.End ℂ V => f v) (map_mul ρ (y * g) g⁻¹)
      rw [show (y * g) * g⁻¹ = y by simp [mul_assoc]] at he
      change ρ y v = ρ (y * g) (ρ g⁻¹ v) at he
      rw [he]
    _ = _ := integral_mul_right_eq_self (μ := μ)
      (fun z => η.1 z * s (ρ z (ρ g⁻¹ v))) g

theorem OMA.solution : type_of% @OMA.S_mo_463585.main := by
  intro G _ _ _ _ _ _ _ _ _ μ _ _ H hH hHU σ hσC hσI hσM hσH ψ hψ
    V _ _ ρ hSmooth hIrred hAdm s t hs ht hsEq htEq S T hS hT α β
  dsimp only
  rw [tensorPairing, TensorProduct.lift.tmul]
  change (T α).1 (S β) = _
  rw [hT]
  apply integral_congr_ae
  filter_upwards with x
  rw [oma_mo463585_translate μ ρ s S hS x β]
