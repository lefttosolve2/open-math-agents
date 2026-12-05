import OMAStatements.S_mo_392521
import Mathlib

/-!
# Equivariant homeomorphism and measure transport for double coset spaces

Proves `OMA.S_mo_392521.main` by constructing the canonical homeomorphism
`((G ⧸ N) ⧸ Q) ≃ₜ (G ⧸ (H ⊔ N))` via `Continuous.quotient_liftOn'` in both
directions, establishing `G`-equivariance on `QuotientGroup.mk (QuotientGroup.mk g)`,
and pushing forward any `(G ⧸ N)`-invariant Borel measure `μ` along `e` to
`ν := Measure.map e μ`.
-/

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_392521.main := by
  intro G _ _ _ N H _
  dsimp only
  let Q : Subgroup (G ⧸ N) := H.map (QuotientGroup.mk' N)
  let f₁ : G ⧸ N → G ⧸ (H ⊔ N : Subgroup G) := fun x =>
    Quotient.liftOn' x (QuotientGroup.mk : G → G ⧸ (H ⊔ N : Subgroup G)) (fun a b hab =>
      QuotientGroup.eq.2 (Subgroup.mem_sup_right (QuotientGroup.leftRel_apply.1 hab)))
  have hf₁_cont : Continuous f₁ :=
    QuotientGroup.continuous_mk.quotient_liftOn' _
  let toFun : ((G ⧸ N) ⧸ Q) → G ⧸ (H ⊔ N : Subgroup G) := fun y =>
    Quotient.liftOn' y f₁ (fun x₁ x₂ hq => by
      refine Quotient.inductionOn₂' x₁ x₂ (fun a b hab => ?_) hq
      rw [QuotientGroup.leftRel_apply] at hab
      change (QuotientGroup.mk' N a)⁻¹ * QuotientGroup.mk' N b ∈ Q at hab
      rw [← map_inv, ← map_mul, Subgroup.mem_map] at hab
      obtain ⟨h, hhH, hheq⟩ := hab
      have hn : h⁻¹ * (a⁻¹ * b) ∈ N := QuotientGroup.eq.1 hheq
      have hab_sup : a⁻¹ * b ∈ (H ⊔ N : Subgroup G) := by
        simpa [mul_assoc] using
          Subgroup.mul_mem _ (Subgroup.mem_sup_left hhH) (Subgroup.mem_sup_right hn)
      exact QuotientGroup.eq.2 hab_sup)
  have hsup : (H ⊔ N : Subgroup G) ≤ Q.comap (QuotientGroup.mk' N) := by
    refine sup_le ?_ ?_
    · intro h hh
      exact Subgroup.mem_comap.2 (Subgroup.mem_map_of_mem _ hh)
    · intro n hn
      rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff n).2 hn]
      exact Q.one_mem
  let invFun : G ⧸ (H ⊔ N : Subgroup G) → (G ⧸ N) ⧸ Q := fun z =>
    Quotient.liftOn' z (fun g : G => (QuotientGroup.mk (QuotientGroup.mk g : G ⧸ N) : (G ⧸ N) ⧸ Q))
      (fun a b hab => by
        have hmem : a⁻¹ * b ∈ Q.comap (QuotientGroup.mk' N) :=
          hsup (QuotientGroup.leftRel_apply.1 hab)
        rw [Subgroup.mem_comap, map_mul, map_inv] at hmem
        exact QuotientGroup.eq.2 hmem)
  let e : ((G ⧸ N) ⧸ Q) ≃ₜ (G ⧸ (H ⊔ N : Subgroup G)) :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun y => Quotient.inductionOn' y (fun x => Quotient.inductionOn' x (fun _ => rfl))
      right_inv := fun z => Quotient.inductionOn' z (fun _ => rfl)
      continuous_toFun := hf₁_cont.quotient_liftOn' _
      continuous_invFun :=
        (QuotientGroup.continuous_mk.comp QuotientGroup.continuous_mk).quotient_liftOn' _ }
  have he_mk : ∀ g : G, e (QuotientGroup.mk (QuotientGroup.mk g : G ⧸ N)) = QuotientGroup.mk g :=
    fun _ => rfl
  have he_smul : ∀ (g : G) (x : (G ⧸ N) ⧸ Q), e (QuotientGroup.mk' N g • x) = g • e x := by
    intro g x
    refine Quotient.inductionOn' x (fun y => Quotient.inductionOn' y (fun a => rfl))
  refine ⟨e, he_mk, he_smul, ?_⟩
  let _ms1 : MeasurableSpace ((G ⧸ N) ⧸ Q) := borel ((G ⧸ N) ⧸ Q)
  let _ms2 : MeasurableSpace (G ⧸ (H ⊔ N : Subgroup G)) := borel (G ⧸ (H ⊔ N : Subgroup G))
  have _hb1 : BorelSpace ((G ⧸ N) ⧸ Q) := ⟨rfl⟩
  have _hb2 : BorelSpace (G ⧸ (H ⊔ N : Subgroup G)) := ⟨rfl⟩
  intro μ hμ
  refine ⟨Measure.map e μ, ?_, ?_, ?_⟩
  · refine ⟨fun c s hs => ?_⟩
    rw [Measure.map_apply e.continuous.measurable (hs.preimage (continuous_const_smul c).measurable),
      Measure.map_apply e.continuous.measurable hs]
    have hpre : e ⁻¹' ((fun x => c • x) ⁻¹' s) =
        (fun y => QuotientGroup.mk' N c • y) ⁻¹' (e ⁻¹' s) := by
      ext y
      change c • e y ∈ s ↔ e (QuotientGroup.mk' N c • y) ∈ s
      rw [he_smul c y]
    rw [hpre]
    exact hμ.measure_preimage_smul (QuotientGroup.mk' N c) (e.continuous.measurable hs)
  · exact ⟨e.continuous.measurable, rfl⟩
  · rw [Measure.map_apply e.continuous.measurable MeasurableSet.univ, Set.preimage_univ]
