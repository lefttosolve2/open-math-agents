import OMAStatements.S_mo_500979
import Mathlib

/-!
The range of a continuous path is the union of the closures of countable
samples on compact time intervals. Brownian finite-dimensional distributions
and independence identify the joint law of these samples. It suffices to
prove the homeomorphism assertion on a measurable conull set for that law.
-/

namespace OMA.R_mo_500979_R1

open OMA.S_mo_500979 MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

private theorem sampled_range (d : ∀ n : ℕ, ℕ → Icc (0 : ℝ≥0) (n : ℝ≥0))
    (hd : ∀ n, DenseRange (d n)) {f : ℝ≥0 → Space} (hf : Continuous f) :
    range f = ⋃ n, closure (range (fun k => f (d n k))) := by
  have hlocal (n : ℕ) : closure (range (fun k => f (d n k))) =
      f '' Icc (0 : ℝ≥0) (n : ℝ≥0) := by
    apply Subset.antisymm
    · exact closure_minimal (by
        rintro _ ⟨k, rfl⟩
        exact ⟨d n k, (d n k).property, rfl⟩) (isCompact_Icc.image hf).isClosed
    · rintro _ ⟨t, ht, rfl⟩
      let g : Icc (0 : ℝ≥0) (n : ℝ≥0) → Space := f ∘ Subtype.val
      have hg : Continuous g := hf.comp continuous_subtype_val
      have hmem : (⟨t, ht⟩ : Icc (0 : ℝ≥0) (n : ℝ≥0)) ∈ closure (range (d n)) := by
        rw [(hd n).closure_range]
        exact mem_univ _
      have h := image_closure_subset_closure_image hg (mem_image_of_mem g hmem)
      rw [← range_comp] at h
      exact h
  apply Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact mem_iUnion.mpr ⟨n, (hlocal n).symm ▸ mem_image_of_mem f ⟨bot_le, hn⟩⟩
  · intro x hx
    obtain ⟨n, hx⟩ := mem_iUnion.mp hx
    obtain ⟨t, _, rfl⟩ := (hlocal n) ▸ hx
    exact mem_range_self _

private theorem coordinate_sample_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (τ : ℕ × ℕ → ℝ≥0)
    (μ : Measure (ℕ × ℕ → ℝ))
    (hμ : ∀ I : Finset (ℕ × ℕ), μ.map I.restrict =
      (BrownianReal.projectiveFamily (I.image τ)).map
        (fun w (j : I) => w ⟨τ j, Finset.mem_image_of_mem τ j.property⟩)) :
    P.map (fun ω a => B (τ a) ω) = μ := by
  classical
  let Q (I : Finset (ℕ × ℕ)) := (BrownianReal.projectiveFamily (I.image τ)).map
    (fun w (j : I) => w ⟨τ j, Finset.mem_image_of_mem τ j.property⟩)
  let _ (I : Finset (ℕ × ℕ)) : IsProbabilityMeasure (Q I) := by
    apply Measure.isProbabilityMeasure_map
    exact (measurable_pi_lambda _ fun j => measurable_pi_apply _).aemeasurable
  have hsample : AEMeasurable (fun ω a => B (τ a) ω) P :=
    aemeasurable_pi_lambda _ fun a => hB.toIsPreBrownianReal.aemeasurable (τ a)
  have htarget : IsProjectiveLimit μ Q := hμ
  refine IsProjectiveLimit.unique (fun I => ?_) htarget
  let r (w : (I.image τ) → ℝ) (j : I) := w ⟨τ j, Finset.mem_image_of_mem τ j.property⟩
  have hr : Measurable r := measurable_pi_lambda _ fun j => measurable_pi_apply _
  have hI := hB.toIsPreBrownianReal.hasLaw (I.image τ)
  have hrestrict : Measurable (I.restrict : (ℕ × ℕ → ℝ) → I → ℝ) :=
    measurable_pi_lambda _ fun j => measurable_pi_apply _
  change (P.map (fun ω a => B (τ a) ω)).map I.restrict = Q I
  rw [AEMeasurable.map_map_of_aemeasurable hrestrict.aemeasurable hsample]
  change P.map (r ∘ fun ω => (I.image τ).restrict (B · ω)) = Q I
  rw [← AEMeasurable.map_map_of_aemeasurable hr.aemeasurable hI.aemeasurable, hI.map_eq]

/-- Existence of the scalar Brownian law restricted to countably many times. -/
def H1 : Prop :=
  ∀ τ : ℕ × ℕ → ℝ≥0, ∃ μ : Measure (ℕ × ℕ → ℝ),
    ∀ I : Finset (ℕ × ℕ), μ.map I.restrict =
      (BrownianReal.projectiveFamily (I.image τ)).map
        (fun w (j : I) => w ⟨τ j, Finset.mem_image_of_mem τ j.property⟩)

/-- A measurable conull set of independent scalar samples on which the
complement of the reconstructed path range has a fixed homeomorphism type. -/
def H2 : Prop :=
  ∀ (d : ∀ n : ℕ, ℕ → Icc (0 : ℝ≥0) (n : ℝ≥0)), (∀ n, DenseRange (d n)) →
    ∀ μ : Measure (ℕ × ℕ → ℝ),
    (∀ I : Finset (ℕ × ℕ),
      let τ : ℕ × ℕ → ℝ≥0 := fun p => d p.1 p.2
      μ.map I.restrict = (BrownianReal.projectiveFamily (I.image τ)).map
        (fun w (j : I) => w ⟨τ j, Finset.mem_image_of_mem τ j.property⟩)) →
    ∃ U : Set Space, IsOpen U ∧
      ∃ G : Set (Fin 3 → ℕ × ℕ → ℝ), MeasurableSet G ∧
        (∀ᵐ w ∂Measure.pi (fun _ : Fin 3 => μ), w ∈ G) ∧
        ∀ w ∈ G, Nonempty (↥U ≃ₜ {x : Space // x ∉ ⋃ n,
          closure (range (fun k => (WithLp.toLp 2 (fun i : Fin 3 => w i (n, k)) : Space)))})

theorem main : H1 → H2 → type_of% @OMA.S_mo_500979.main := by
  classical
  intro hlaw hgeom
  let d (n : ℕ) : ℕ → Icc (0 : ℝ≥0) (n : ℝ≥0) :=
    let _ : Nonempty (Icc (0 : ℝ≥0) (n : ℝ≥0)) := ⟨⟨0, le_rfl, bot_le⟩⟩
    TopologicalSpace.denseSeq _
  have hd (n : ℕ) : DenseRange (d n) := by
    let _ : Nonempty (Icc (0 : ℝ≥0) (n : ℝ≥0)) := ⟨⟨0, le_rfl, bot_le⟩⟩
    exact TopologicalSpace.denseRange_denseSeq _
  let τ : ℕ × ℕ → ℝ≥0 := fun a => d a.1 a.2
  obtain ⟨μ, hμ⟩ := hlaw τ
  obtain ⟨U, hU, G, hG, haeG, hhome⟩ := hgeom d hd μ hμ
  refine ⟨U, hU, ?_⟩
  intro Ω _ P _ B hB hind
  let w (ω : Ω) (i : Fin 3) (a : ℕ × ℕ) := B (τ a) ω i
  have hw (i : Fin 3) : AEMeasurable (fun ω => w ω i) P :=
    aemeasurable_pi_lambda _ fun a => (hB i).toIsPreBrownianReal.aemeasurable (τ a)
  have hwInd : iIndepFun (fun i ω => w ω i) P :=
    hind.comp (fun _ z a => z (τ a)) (fun _ => measurable_pi_lambda _ fun a => measurable_pi_apply (τ a))
  have hwLaw : P.map w = Measure.pi (fun _ : Fin 3 => μ) := by
    rw [hwInd.map_fun_eq_pi_map hw]
    congr 1
    funext i
    exact coordinate_sample_law (hB i) τ μ hμ
  have hwG : ∀ᵐ ω ∂P, w ω ∈ G := by
    apply (ae_map_iff (aemeasurable_pi_lambda w hw) hG).mp
    rwa [hwLaw]
  have hcoord : ∀ᵐ ω ∂P, ∀ i : Fin 3, Continuous fun t => B t ω i :=
    ae_all_iff.mpr fun i => (hB i).cont
  filter_upwards [hwG, hcoord] with ω hω hc
  have hb : Continuous fun t => B t ω :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi hc)
  have hr := sampled_range d hd hb
  change range (fun t => B t ω) = ⋃ n,
    closure (range (fun k => (WithLp.toLp 2 (fun i : Fin 3 => w ω i (n, k)) : Space))) at hr
  rw [hr]
  exact hhome (w ω) hω

end OMA.R_mo_500979_R1
