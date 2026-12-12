import OMAStatements.S_mo_429553

/-!
A counterexample can be built by finding arbitrarily small projected loops
with lifts that join distinct points of the same fiber. A covering map
cannot have such loops: over an evenly covered neighborhood the discrete
fiber coordinate is constant along each continuous lift.
-/

namespace OMA.R_mo_429553_R1

open OMA.S_mo_429553 Set Filter
open scoped Topology

/-- Construct the metric spaces and a locally distance-nondecreasing map,
with nonclosed lifts of loops in arbitrarily small balls about a fixed point. -/
def H1 : Prop :=
  ∃ (X Y : Type) (_ : MetricSpace X) (_ : MetricSpace Y) (p : Y → X),
    IsLengthSpace X ∧ IsLengthSpace Y ∧ ConnectedSpace X ∧ LocallyContractibleSpace X ∧
    LocallyUniquelyGeodesic X ∧ CompleteSpace Y ∧ IsLocalHomeomorph p ∧
    (∀ y : Y, ∃ r : ℝ, 0 < r ∧ ∀ a ∈ Metric.ball y r, ∀ b ∈ Metric.ball y r,
      edist a b ≤ edist (p a) (p b)) ∧
    ∃ x : X, ∀ r : ℝ, 0 < r → ∃ (a b : Y) (γ : Path a b),
      p a = x ∧ p b = x ∧ a ≠ b ∧ ∀ t : unitInterval, p (γ t) ∈ Metric.ball x r

/-- Local comparison of the distances along two paths implies comparison of
    their total variations on the unit interval. -/
def H2 : Prop :=
  ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y]
    (f : unitInterval → Y) (g : unitInterval → X), Continuous f → Continuous g →
    (∀ t : unitInterval, ∃ U ∈ 𝓝 t, ∀ a ∈ U, ∀ b ∈ U, edist (f a) (f b) ≤ edist (g a) (g b)) →
    eVariationOn f univ ≤ eVariationOn g univ

private theorem not_covering_of_nonclosed_lifts {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {p : Y → X} {x : X}
    (hlifts : ∀ r : ℝ, 0 < r → ∃ (a b : Y) (γ : Path a b),
      p a = x ∧ p b = x ∧ a ≠ b ∧ ∀ t : unitInterval, p (γ t) ∈ Metric.ball x r) :
    ¬ IsCoveringMap p := by
  intro hcover
  obtain ⟨hdiscrete, U, hxU, hU, _, e, he⟩ := hcover x
  let _ : DiscreteTopology (p ⁻¹' {x}) := hdiscrete
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
  obtain ⟨a, b, γ, ha, hb, hne, hγ⟩ := hlifts r hr
  let lift (t : unitInterval) : p ⁻¹' U := ⟨γ t, hrU (hγ t)⟩
  have hlift : Continuous lift := γ.continuous.subtype_mk _
  have hsecond : (e (lift 0)).2 = (e (lift 1)).2 :=
    PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
      (continuous_snd.comp (e.continuous.comp hlift))
  have hfirst : (e (lift 0)).1 = (e (lift 1)).1 := Subtype.ext <| calc
    (e (lift 0)).1.1 = p (γ 0) := he (lift 0)
    _ = x := by rw [γ.source, ha]
    _ = p (γ 1) := by rw [γ.target, hb]
    _ = (e (lift 1)).1.1 := (he (lift 1)).symm
  have hend : γ 0 = γ 1 := congrArg Subtype.val (e.injective (Prod.ext hfirst hsecond))
  exact hne (by simpa only [γ.source, γ.target] using hend)

theorem main : H1 → H2 → type_of% @OMA.S_mo_429553.main := by
  rintro ⟨X, Y, mx, my, p, hx, hy, hconn, hcontract, hgeo, hcomplete, hhome, hlocal, x, hlifts⟩
    hvariation
  refine ⟨X, Y, mx, my, p, hx, hy, hconn, hcontract, hgeo, hcomplete, hhome, ?_,
    not_covering_of_nonclosed_lifts hlifts⟩
  intro a b γ
  refine hvariation X Y γ (p ∘ γ) γ.continuous (hhome.continuous.comp γ.continuous) ?_
  intro t
  obtain ⟨r, hr, hcompar⟩ := hlocal (γ t)
  refine ⟨γ ⁻¹' Metric.ball (γ t) r,
    γ.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr), ?_⟩
  intro u hu v hv
  exact hcompar _ hu _ hv

end OMA.R_mo_429553_R1
