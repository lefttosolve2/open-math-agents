import OMAStatements.S_mo_257710

/-!
# Proof of MathOverflow 257710

Let `f : X → Y` be surjective, with `Y` equipped with `m : MeasurableSpace Y`, `X` equipped
with the pullback σ-algebra `m.comap f`, and `Quotient (fiberRelation f)` equipped with the
pushforward σ-algebra `(m.comap f).map q`.

1. Because `f` is surjective and `fiberRelation f` identifies points with the same `f`-image,
   `fiberMap f` is a bijection whose inverse preimage maps any measurable quotient set `u` to
   the measurable `s : Set Y` satisfying `q ⁻¹' u = f ⁻¹' s`, giving a `MeasurableEquiv`.
2. Pushforward `Measure.map f μ = ν` reduces via `Measure.ext_iff` and `Measure.map_apply` to
   matching values on preimages `f ⁻¹' s` of measurable sets `s : Set Y`.
3. Choosing a right inverse `sec : Y → X` of `f` (`f (sec y) = y`), every pullback-measurable
   set `f ⁻¹' s` has `sec ⁻¹' (f ⁻¹' s) = s`, so `sec` is measurable and `μ = Measure.map sec ν`
   is the unique measure on `X` pushing forward along `f` to `ν`.
-/

open MeasureTheory
open OMA.S_mo_257710

theorem OMA.solution : type_of% @OMA.S_mo_257710.main := by
  intro X Y m f hf
  letI : MeasurableSpace Y := m
  letI : MeasurableSpace X := m.comap f
  let q : X → Quotient (fiberRelation f) := Quotient.mk _
  letI : MeasurableSpace (Quotient (fiberRelation f)) := (m.comap f).map q
  have hbij : Function.Bijective (fiberMap f) := by
    constructor
    · intro a b hab
      induction a using Quotient.ind
      induction b using Quotient.ind
      exact Quotient.sound hab
    · intro y
      obtain ⟨x, rfl⟩ := hf y
      exact ⟨q x, rfl⟩
  let eqv := Equiv.ofBijective (fiberMap f) hbij
  have hmeas_inv : Measurable eqv.symm := by
    intro u hu
    change MeasurableSet[m.comap f] (q ⁻¹' u) at hu
    obtain ⟨s, hs, hpre⟩ := hu
    convert hs using 1
    ext y
    obtain ⟨x, rfl⟩ := hf y
    change eqv.symm (eqv (q x)) ∈ u ↔ f x ∈ s
    rw [Equiv.symm_apply_apply]
    change x ∈ q ⁻¹' u ↔ x ∈ f ⁻¹' s
    rw [← hpre]
  have hf_meas : Measurable f := fun s hs => ⟨s, hs, rfl⟩
  have hconj2 (μ : Measure X) (ν : Measure Y) :
      Measure.map f μ = ν ↔ ∀ s : Set Y, MeasurableSet s → μ (f ⁻¹' s) = ν s := by
    rw [Measure.ext_iff]
    exact forall₂_congr fun s hs => by rw [Measure.map_apply hf_meas hs]
  refine ⟨⟨⟨eqv, fun s hs => ⟨s, hs, rfl⟩, hmeas_inv⟩, rfl⟩, hconj2, ?_⟩
  intro ν
  let sec : Y → X := fun y => (hf y).choose
  have hsec (y : Y) : f (sec y) = y := (hf y).choose_spec
  have hsec_meas : Measurable sec := by
    rintro A ⟨s, hs, rfl⟩
    have hpre : sec ⁻¹' (f ⁻¹' s) = s := by ext y; simp [hsec]
    rwa [hpre]
  have hmap : Measure.map f (Measure.map sec ν) = ν := by
    rw [Measure.map_map hf_meas hsec_meas, show f ∘ sec = id from funext hsec, Measure.map_id]
  refine ⟨Measure.map sec ν, hmap, fun μ hμ => Measure.ext fun A hA => ?_⟩
  rcases hA with ⟨s, hs, rfl⟩
  rw [(hconj2 μ ν).mp hμ s hs, (hconj2 _ ν).mp hmap s hs]
