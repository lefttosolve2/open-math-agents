import OMAReductions.R_mo_128912_R1_H4_R1_H2_R2_H1_R1


/-!
The TJK planar arc and Jordan crosscut lemmas are copyright the TJK
formalization project led by Micah Warren. This file uses excerpts from
https://github.com/micah541/kaczynski-mathematical-works at revision
f1836ae5f3cafb467a3553fe0848f2494ba1978a, under the Apache 2.0 license.
Imports and section boundaries have been adapted for the standalone file.
-/

/- Module PoissonPaths -/
section
namespace OMA.S_mo_128912.PoissonPaths

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal BigOperators

private instance (lam : ℝ≥0) : IsProbabilityMeasure (cellLaw lam) := by
  unfold cellLaw
  infer_instance

noncomputable def steps (z : Cell) : Finset Cell :=
  (Finset.Icc (z.1-1) (z.1+1)) ×ˢ (Finset.Icc (z.2-1) (z.2+1))

private def prependCell {n : ℕ} (a : Cell) (c : Fin n → Cell) : Fin (n+1) → Cell := Fin.cons a c

noncomputable def traceFamily : (n : ℕ) → Cell → Finset (Fin n → Cell)
  | 0, _ => {fun i => Fin.elim0 i}
  | n+1, z => (steps z).biUnion (fun a => (traceFamily n a).image (prependCell a))

noncomputable abbrev traces (z : Cell) (n : ℕ) := traceFamily n z

theorem mem_traces_of_steps {n : ℕ} (c : Fin (n+1) → Cell)
    (hc : ∀ i : Fin n, c i.succ ∈ steps (c i.castSucc)) :
    Fin.tail c ∈ traces (c 0) n := by
  induction n with
  | zero =>
    simp only [traces, traceFamily, Finset.mem_singleton]
    exact Subsingleton.elim _ _
  | succ n ih =>
    simp only [traces, traceFamily, Finset.mem_biUnion, Finset.mem_image]
    refine ⟨c 1, hc 0, Fin.tail (Fin.tail c), ih (Fin.tail c) (fun i => hc i.succ), ?_⟩
    exact Fin.cons_self_tail (Fin.tail c)

def InCell (x : Plane) (z : Cell) : Prop :=
  (z.1 : ℝ) ≤ x 0 ∧ x 0 ≤ (z.1 : ℝ) + 1 ∧
  (z.2 : ℝ) ≤ x 1 ∧ x 1 ≤ (z.2 : ℝ) + 1

theorem position_inCell (z : Cell) (u : Mark) : InCell (position z u) z := by
  change ((z.1 : ℝ) ≤ z.1 + (u.1 : ℝ)) ∧
    (z.1 + (u.1 : ℝ) ≤ z.1 + 1) ∧ ((z.2 : ℝ) ≤ z.2 + (u.2 : ℝ)) ∧
    (z.2 + (u.2 : ℝ) ≤ z.2 + 1)
  exact ⟨le_add_of_nonneg_right u.1.2.1, add_le_add_right u.1.2.2 _,
    le_add_of_nonneg_right u.2.2.1, add_le_add_right u.2.2.2 _⟩

end OMA.S_mo_128912.PoissonPaths
end

/- Module CellMecke -/
section
namespace OMA.S_mo_128912.Mecke

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal BigOperators

noncomputable abbrev markLaw : Measure Mark := (volume : Measure unitInterval).prod volume

noncomputable abbrev sequenceLaw : Measure (ℕ → Mark) := Measure.infinitePi (fun _ : ℕ => markLaw)

private instance (lam : ℝ≥0) : IsProbabilityMeasure (cellLaw lam) := by
  unfold cellLaw
  infer_instance

end OMA.S_mo_128912.Mecke
end

/- Module HopMeasurability -/
section
namespace OMA.S_mo_128912

open MeasureTheory

open scoped ENNReal NNReal unitInterval

lemma measurable_position (z : Cell) : Measurable (position z) := by
  apply (WithLp.measurable_toLp 2 _).comp
  apply measurable_pi_lambda
  intro i
  fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop

end OMA.S_mo_128912
end

/- Module WindowWitness -/
section
namespace OMA.S_mo_128912.Mecke

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal BigOperators

noncomputable def cellBox (N : ℕ) : Finset Cell :=
  (Finset.Icc (-(N : ℤ)-1) (N : ℤ)) ×ˢ (Finset.Icc (-(N : ℤ)-1) (N : ℤ))

theorem cellBox_of_near (N : ℕ) (z : Cell) (u : Mark) (h : dist 0 (position z u) ≤ (N : ℝ)) :
    z ∈ cellBox N := by
  let y := position z u
  have hwithin := PoissonPaths.position_inCell z u
  have hc (i : Fin 2) : |y i| ≤ (N : ℝ) := by
    have h0 := (PiLp.dist_apply_le (0 : Plane) y i).trans h
    simpa [Real.dist_eq] using h0
  have bound {k : ℤ} {x : ℝ} (h1 : (k : ℝ) ≤ x) (h2 : x ≤ k+1) (h3 : |x| ≤ (N : ℝ)) :
      k ∈ Finset.Icc (-(N : ℤ)-1) (N : ℤ) := by
    obtain ⟨hl, hu⟩ := abs_le.mp h3
    have hlo : -(N : ℝ)-1 ≤ k := by linarith
    have hhi : (k : ℝ) ≤ N := by linarith
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  exact Finset.mem_product.mpr ⟨bound hwithin.1 hwithin.2.1 (hc 0),
    bound hwithin.2.2.1 hwithin.2.2.2 (hc 1)⟩

end OMA.S_mo_128912.Mecke
end

/- Module PalmArea -/
section
namespace OMA.S_mo_128912.Mecke

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal

def cellSquare (z : Cell) : Set Plane := {x | PoissonPaths.InCell x z}

theorem measurableSet_cellSquare (z : Cell) : MeasurableSet (cellSquare z) := by
  have h (i : Fin 2) : Measurable (fun x : Plane => x i) :=
    (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)
  exact (measurableSet_le measurable_const (h 0)).inter
    ((measurableSet_le (h 0) measurable_const).inter
      ((measurableSet_le measurable_const (h 1)).inter (measurableSet_le (h 1) measurable_const)))

theorem position_preserving_area (z : Cell) :
    MeasurePreserving (position z) markLaw (volume.restrict (cellSquare z)) := by
  let g := fun p : ℝ × ℝ => (!₂[(z.1 : ℝ) + p.1, (z.2 : ℝ) + p.2] : Plane)
  let U : Set (ℝ × ℝ) := (Icc 0 1) ×ˢ (Icc 0 1)
  have hg : MeasurePreserving g volume volume := by
    have hadd := (measurePreserving_add_left (volume : Measure ℝ) (z.1 : ℝ)).prod
      (measurePreserving_add_left (volume : Measure ℝ) (z.2 : ℝ))
    have hh := (PiLp.volume_preserving_toLp (Fin 2)).comp
      ((volume_preserving_finTwoArrow ℝ).symm.comp hadd)
    convert! hh using 1
  have hpre : g ⁻¹' cellSquare z = U := by
    ext p
    change (((z.1 : ℝ) ≤ z.1+p.1 ∧ z.1+p.1 ≤ z.1+1 ∧
      (z.2 : ℝ) ≤ z.2+p.2 ∧ z.2+p.2 ≤ z.2+1) ↔
      (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ 0 ≤ p.2 ∧ p.2 ≤ 1)
    simp [and_assoc]
  have hR := hg.restrict_preimage (measurableSet_cellSquare z)
  rw [hpre] at hR
  have hu : MeasurePreserving (fun u : Mark => ((u.1 : ℝ),(u.2 : ℝ))) markLaw
      ((volume : Measure (ℝ × ℝ)).restrict U) := by
    have hi := unitInterval.measurePreserving_coe.prod unitInterval.measurePreserving_coe
    rw [Measure.prod_restrict] at hi
    exact hi
  exact hR.comp hu

end OMA.S_mo_128912.Mecke
end

/- Module CellArea -/
section
open MeasureTheory Set

open scoped ENNReal NNReal unitInterval

namespace OMA.S_mo_128912.Mecke

def tile (z : Cell) : Set Plane := {x | (⌊x 0⌋, ⌊x 1⌋) = z}

lemma measurableSet_tile (z : Cell) : MeasurableSet (tile z) := by
  have h (i : Fin 2) : Measurable (fun x : Plane => x i) :=
    (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)
  exact (measurableSet_eq_fun ((Int.measurable_floor.comp (h 0)).prodMk (Int.measurable_floor.comp (h 1))) measurable_const)

lemma tile_subset_cellSquare (z : Cell) : tile z ⊆ cellSquare z := by
  intro x hx
  change (⌊x 0⌋, ⌊x 1⌋) = z at hx
  subst z
  exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le, Int.floor_le _, (Int.lt_floor_add_one _).le⟩

lemma ae_mem_tile (z : Cell) : ∀ᵐ u ∂markLaw, position z u ∈ tile z := by
  have h1 : ∀ᵐ a : unitInterval ∂volume, a ≠ 1 := volume.ae_ne 1
  have hx : ∀ᵐ u ∂markLaw, u.1 ≠ 1 := (measurePreserving_fst ..).quasiMeasurePreserving.ae h1
  have hy : ∀ᵐ u ∂markLaw, u.2 ≠ 1 := (measurePreserving_snd ..).quasiMeasurePreserving.ae h1
  filter_upwards [hx,hy] with u hu hv
  have hf (k : ℤ) (w : unitInterval) (hw : w ≠ 1) : ⌊(k:ℝ)+(w:ℝ)⌋ = k := by
    apply Int.floor_eq_iff.mpr
    have hw' : (w:ℝ) < 1 := lt_of_le_of_ne w.2.2 fun he => hw (Subtype.ext he)
    exact ⟨le_add_of_nonneg_right w.2.1, by linarith⟩
  change (⌊(z.1:ℝ)+(u.1:ℝ)⌋, ⌊(z.2:ℝ)+(u.2:ℝ)⌋) = z
  rw [hf _ _ hu, hf _ _ hv]

lemma mark_probability_eq_tile (z : Cell) {U : Set Plane} (hU : MeasurableSet U) :
    markLaw (position z ⁻¹' U) = volume (U ∩ tile z) := by
  have hd : (position z ⁻¹' U) =ᵐ[markLaw] (position z ⁻¹' (U ∩ tile z)) := by
    filter_upwards [ae_mem_tile z] with u hu
    exact propext ⟨fun h => ⟨h,hu⟩, fun h => h.1⟩
  rw [measure_congr hd, (position_preserving_area z).measure_preimage
    (hU.inter (measurableSet_tile z)).nullMeasurableSet,
    Measure.restrict_apply (hU.inter (measurableSet_tile z))]
  exact congrArg volume (Set.inter_eq_self_of_subset_left (fun _ hx => tile_subset_cellSquare z hx.2))

end OMA.S_mo_128912.Mecke
end

/- Module LocalThinning -/
section
namespace OMA.S_mo_128912.Geometry

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal BigOperators

abbrev Label := Cell × ℕ

abbrev Coins := Label → Bool

noncomputable def fairBits : Measure Coins :=
  Measure.infinitePi (fun _ : Label => uniformOn (Set.univ : Set Bool))

private instance : IsProbabilityMeasure fairBits := by unfold fairBits; infer_instance

theorem prescribed_retention_probability (F : Finset Label) (keep : Label → Bool) :
    fairBits {b | ∀ i ∈ F, b i = keep i} = (2 : ℝ≥0∞)⁻¹ ^ F.card := by
  change fairBits ((F : Set Label).pi (fun i => {keep i})) = _
  rw [fairBits, Measure.infinitePi_pi (fun _ : Label => uniformOn (Set.univ : Set Bool))
    (s := F) (t := fun i => {keep i}) (fun _ _ => measurableSet_singleton _)]
  have hm (i : Label) : uniformOn (Set.univ : Set Bool) {keep i} = (2 : ℝ≥0∞)⁻¹ := by
    rw [uniformOn_univ]
    simp
  simp only [hm, Finset.prod_const]

private instance (lam : ℝ≥0) : IsProbabilityMeasure (cellLaw lam) := by
  unfold cellLaw
  infer_instance

theorem poisson_tilt_singleton (lam t : ℝ≥0) (n : ℕ) :
    (t : ℝ≥0∞)^n * poissonMeasure lam {n} =
      ENNReal.ofReal (Real.exp (((t : ℝ) - 1) * (lam : ℝ))) * poissonMeasure (t * lam) {n} := by
  rw [poissonMeasure_singleton, poissonMeasure_singleton, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  rw [mul_pow]
  have hpow := Real.exp_add (((t : ℝ) - 1) * (lam : ℝ)) (-((t : ℝ) * (lam : ℝ)))
  have he : Real.exp (((t : ℝ) - 1) * (lam : ℝ)) * Real.exp (-((t : ℝ) * (lam : ℝ))) =
      Real.exp (-(lam : ℝ)) := by rw [← hpow]; congr 1; ring
  rw [← he]
  ring

theorem poisson_probability_generating_function (lam t : ℝ≥0) :
    ∫⁻ n : ℕ, (t : ℝ≥0∞)^n ∂poissonMeasure lam =
      ENNReal.ofReal (Real.exp (((t : ℝ) - 1) * (lam : ℝ))) := by
  rw [lintegral_countable']
  simp_rw [poisson_tilt_singleton]
  rw [ENNReal.tsum_mul_left]
  have hm : ∑' n : ℕ, poissonMeasure (t * lam) {n} = 1 := by
    simpa using (lintegral_countable' (μ := poissonMeasure (t * lam))
      (fun _ : ℕ => (1 : ℝ≥0∞))).symm
  rw [hm, mul_one]

end OMA.S_mo_128912.Geometry
end

/- Module PoissonAvoidance -/
section
namespace OMA.S_mo_128912.Mecke

open Set MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal

def avoids (U : Set Plane) (ω : Sample) : Prop := Disjoint (sites ω) U

private def cellAvoid (z : Cell) (U : Set Plane) : Set CellSample :=
  {c | ∀ j < c.1, position z (c.2 j) ∉ U}

private lemma measurable_cellAvoid (z : Cell) {U : Set Plane} (hU : MeasurableSet U) :
    MeasurableSet (cellAvoid z U) := by
  change MeasurableSet {c : CellSample | ∀ j : ℕ, j < c.1 → position z (c.2 j) ∉ U}
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  simp only [imp_iff_not_or]
  exact (measurableSet_lt measurable_const measurable_fst).compl.union
    (((measurable_position z).comp ((measurable_pi_apply j).comp measurable_snd)) hU).compl

private theorem cellAvoid_probability (lam : ℝ≥0) (z : Cell) {U : Set Plane} (hU : MeasurableSet U) :
    cellLaw lam (cellAvoid z U) =
      ENNReal.ofReal (Real.exp (-(lam:ℝ) * (markLaw.real (position z ⁻¹' U)))) := by
  let A := position z ⁻¹' U
  have hm : MeasurableSet A := (measurable_position z) hU
  let t := (markLaw Aᶜ).toNNReal
  have ht : (t : ℝ≥0∞) = markLaw Aᶜ := ENNReal.coe_toNNReal (measure_ne_top _ _)
  rw [cellLaw, Measure.prod_apply (measurable_cellAvoid _ hU)]
  calc
    _ = ∫⁻ n : ℕ, (t:ℝ≥0∞)^n ∂poissonMeasure lam := by
      apply lintegral_congr
      intro n
      change sequenceLaw (Prod.mk n ⁻¹' cellAvoid z U) = _
      have he : Prod.mk n ⁻¹' cellAvoid z U =
          ((Finset.range n : Finset ℕ) : Set ℕ).pi (fun _ => Aᶜ) := by
        ext m
        simp [cellAvoid, A, Set.mem_pi]
      rw [he, ht]
      unfold sequenceLaw
      rw [Measure.infinitePi_pi (fun _ : ℕ => markLaw) (s := Finset.range n) (t := fun _ => Aᶜ)
        (fun _ _ => hm.compl)]
      simp
    _ = _ := by
      rw [Geometry.poisson_probability_generating_function]
      have hh := measureReal_add_measureReal_compl₀ (μ := markLaw) hm.nullMeasurableSet
      have ht' : (t:ℝ) = markLaw.real Aᶜ := rfl
      rw [ht']
      simp only [probReal_univ] at hh
      congr 2
      dsimp [A] at *
      nlinarith

private instance (lam : ℝ≥0) : IsProbabilityMeasure (cellLaw lam) := by
  unfold cellLaw
  infer_instance

theorem finite_window_avoid (lam : ℝ≥0) (S : Finset Cell) {U : Set Plane} (hU : MeasurableSet U) :
    processLaw lam {ω | ∀ z ∈ S, ω z ∈ cellAvoid z U} =
      ENNReal.ofReal (Real.exp (-(lam:ℝ) * ∑ z ∈ S, markLaw.real (position z ⁻¹' U))) := by
  change (Measure.infinitePi (fun _ : Cell => cellLaw lam)) ((S : Set Cell).pi (fun z => cellAvoid z U)) = _
  rw [Measure.infinitePi_pi (fun _ : Cell => cellLaw lam) (s := S) (t := fun z => cellAvoid z U)
    (fun z _ => measurable_cellAvoid z hU)]
  simp_rw [cellAvoid_probability lam _ hU]
  rw [Finset.mul_sum, Real.exp_sum]
  symm
  exact ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)

theorem avoids_probability (lam : ℝ≥0) {U : Set Plane} (hU : MeasurableSet U)
    {N : ℕ} (hN : ∀ x ∈ U, dist 0 x ≤ N) :
    processLaw lam {ω | avoids U ω} = ENNReal.ofReal (Real.exp (-(lam:ℝ)*volume.real U)) := by
  let S := cellBox N
  have hEq : {ω | avoids U ω} = {ω | ∀ z ∈ S, ω z ∈ cellAvoid z U} := by
    ext ω
    constructor
    · intro hd z _ j hj hx
      exact Set.disjoint_left.mp hd ⟨z,j,hj,rfl⟩ hx
    · rintro hall
      apply Set.disjoint_left.mpr
      rintro x ⟨z,j,hj,rfl⟩ hx
      exact hall z (cellBox_of_near N z _ (hN _ hx)) j hj hx
  rw [hEq, finite_window_avoid lam S hU]
  congr 3
  have hcover : U = ⋃ z ∈ S, U ∩ tile z := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hx
      let z : Cell := (⌊x 0⌋,⌊x 1⌋)
      have htile : x ∈ tile z := rfl
      have hc (i : Fin 2) : |x i| ≤ (N:ℝ) := by
        simpa [Real.dist_eq] using (PiLp.dist_apply_le (0:Plane) x i).trans (hN _ hx)
      have hbound (i : Fin 2) : ⌊x i⌋ ∈ Finset.Icc (-(N:ℤ)-1) (N:ℤ) := by
        have hlo := (abs_le.mp (hc i)).1
        have hhi := (abs_le.mp (hc i)).2
        have hl := Int.lt_floor_add_one (x i)
        have hu := Int.floor_le (x i)
        apply Finset.mem_Icc.mpr
        constructor
        · exact_mod_cast (show -(N:ℝ)-1 ≤ (⌊x i⌋:ℝ) by linarith)
        · exact Int.floor_le_floor hhi |>.trans_eq (Int.floor_natCast N)
      exact ⟨z,Finset.mem_product.mpr ⟨hbound 0,hbound 1⟩,hx,htile⟩
    · rintro ⟨z,_,hx,_⟩
      exact hx
  have hp : (S : Set Cell).PairwiseDisjoint (fun z => U ∩ tile z) := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hij (hx.2.symm.trans hy.2)
  have he : volume U = ∑ z ∈ S, markLaw (position z ⁻¹' U) := by
    calc
      volume U = volume (⋃ z ∈ S, U ∩ tile z) := congrArg volume hcover
      _ = _ := by rw [measure_biUnion_finset hp (fun z _ => hU.inter (measurableSet_tile z))]; simp_rw [mark_probability_eq_tile _ hU]
  simpa only [measureReal_def, ENNReal.toReal_sum (fun z _ => measure_ne_top markLaw _)] using congrArg ENNReal.toReal he.symm

end OMA.S_mo_128912.Mecke
end

/- Module DelaunayMeasurability -/
section
namespace OMA.S_mo_128912

open MeasureTheory Filter TopologicalSpace

open scoped Topology InnerProductSpace unitInterval

private lemma cell_coord_bounds {N k : ℤ} (a : unitInterval)
    (h : |(k : ℝ) + a| ≤ (N : ℝ)) : -N - 1 ≤ k ∧ k ≤ N := by
  obtain ⟨h1,h2⟩ := abs_le.mp h
  constructor
  · exact_mod_cast (show -(N : ℝ) - 1 ≤ (k : ℝ) by linarith [a.2.2])
  · exact_mod_cast (show (k : ℝ) ≤ (N : ℝ) by linarith [a.2.1])

theorem finite_sites_inter_closedBall_zero (ω : Sample) (R : ℝ) :
    (sites ω ∩ Metric.closedBall 0 R).Finite := by
  classical
  obtain ⟨N, hN⟩ := exists_int_ge R
  let coordRange := Finset.Icc (-N-1) N
  let cells := coordRange.product coordRange
  let F : Finset Plane := cells.biUnion fun z =>
    (Finset.range (ω z).1).image (fun j => position z ((ω z).2 j))
  refine F.finite_toSet.subset ?_
  rintro x ⟨⟨z,j,hj,rfl⟩, hR⟩
  have hx : ‖position z ((ω z).2 j)‖ ≤ (N : ℝ) := by
    exact (show ‖position z ((ω z).2 j)‖ ≤ R by simpa [Metric.mem_closedBall] using hR).trans hN
  have h0 := (PiLp.norm_apply_le (position z ((ω z).2 j)) (0 : Fin 2)).trans hx
  have h1 := (PiLp.norm_apply_le (position z ((ω z).2 j)) (1 : Fin 2)).trans hx
  have hI0 : z.1 ∈ coordRange := Finset.mem_Icc.mpr (cell_coord_bounds ((ω z).2 j).1
    (by simpa [position, Real.norm_eq_abs] using h0))
  have hI1 : z.2 ∈ coordRange := Finset.mem_Icc.mpr (cell_coord_bounds ((ω z).2 j).2
    (by simpa [position, Real.norm_eq_abs] using h1))
  exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_product.mpr ⟨hI0,hI1⟩,
    Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩⟩

theorem finite_sites_inter_closedBall (ω : Sample) (c : Plane) (R : ℝ) :
    (sites ω ∩ Metric.closedBall c R).Finite := by
  refine (finite_sites_inter_closedBall_zero ω (R + dist c 0)).subset ?_
  rintro x ⟨hx, hc⟩
  exact ⟨hx, (dist_triangle x c 0).trans (add_le_add (Metric.mem_closedBall.mp hc) le_rfl)⟩

end OMA.S_mo_128912
end

/- Module Configurations -/
section
namespace OMA.S_mo_128912.ConfigLaw

open Set MeasureTheory MeasureTheory.Measure MeasurableSpace Filter Metric

open scoped ENNReal Topology unitInterval

structure Config where
  points : Set Plane
  finite_window : ∀ c R, (points ∩ closedBall c R).Finite

theorem ext_points {a b : Config} (h : a.points = b.points) : a = b := by cases a; cases b; congr

def miss (U : Set Plane) : Set Config := {s | Disjoint s.points U}

def gen : Set (Set Config) :=
  {A | ∃ U : Set Plane, MeasurableSet U ∧ Bornology.IsBounded U ∧ A = miss U}

instance : MeasurableSpace Config := generateFrom gen

theorem measurableSet_miss {U : Set Plane} (hu : MeasurableSet U) (hb : Bornology.IsBounded U) :
    MeasurableSet (miss U) := measurableSet_generateFrom ⟨U,hu,hb,rfl⟩

theorem isPiSystem_gen : IsPiSystem gen := by
  rintro _ ⟨U,hu,bu,rfl⟩ _ ⟨V,hv,bv,rfl⟩ _
  exact ⟨U ∪ V,hu.union hv,bu.union bv,by ext s; simp [miss,disjoint_union_right]⟩

def ofSample (ω : Sample) : Config := ⟨sites ω, finite_sites_inter_closedBall ω⟩

private theorem measurable_sites_disjoint {U : Set Plane} (hu : MeasurableSet U) :
    MeasurableSet {ω : Sample | Disjoint (sites ω) U} := by
  have he : {ω : Sample | Disjoint (sites ω) U} =
      (⋃ i : Cell × ℕ, {ω | i.2 < (ω i.1).1 ∧ position i.1 ((ω i.1).2 i.2) ∈ U})ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, Set.disjoint_left]
    constructor
    · rintro h ⟨i,hi,hy⟩
      exact h ⟨i.1,i.2,hi,rfl⟩ hy
    · rintro h x ⟨z,j,hj,rfl⟩ hy
      exact h ⟨(z,j),hj,hy⟩
  rw [he]
  apply MeasurableSet.compl
  refine .iUnion fun i => ?_
  have hm : Measurable (fun ω : Sample => (ω i.1).1) := (measurable_pi_apply i.1).fst
  apply (measurableSet_lt (measurable_const (a:=i.2)) hm).inter
  exact ((measurable_position i.1).comp ((measurable_pi_apply i.2).comp (measurable_pi_apply i.1).snd)) hu

theorem measurable_ofSample : Measurable ofSample := by
  apply measurable_generateFrom
  rintro _ ⟨U,hu,_,rfl⟩
  exact measurable_sites_disjoint hu

theorem points_closed (s : Config) : IsClosed s.points := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have h : x ∉ s.points ∩ closedBall x 1 := fun h => hx h.1
  filter_upwards [(s.finite_window x 1).isClosed.isOpen_compl.mem_nhds h,
    Metric.closedBall_mem_nhds x (by norm_num : (0:ℝ)<1)] with y hy hyb
  exact fun hs => hy ⟨hs,hyb⟩

private noncomputable def ballAt (i : ℕ × ℕ) : Set Plane :=
  ball (TopologicalSpace.denseSeq Plane i.1) (1/((i.2:ℝ)+1))

private theorem subset_of_same_avoidance (a b : Config)
    (hs : ∀ i, a ∈ miss (ballAt i) ↔ b ∈ miss (ballAt i)) : a.points ⊆ b.points := by
  intro x hx
  by_contra hn
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp (points_closed b).isOpen_compl x hn
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (half_pos hε)
  have hr : 0 < 1/((m:ℝ)+1) := by positivity
  obtain ⟨n,hn'⟩ := Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq Plane) x _ hr
  have hmiss : b ∈ miss (ballAt (n,m)) := by
    apply Set.disjoint_left.mpr
    intro y hy hym
    have hd : dist y (TopologicalSpace.denseSeq Plane n) < 1/((m:ℝ)+1) := hym
    have hxy := dist_triangle y (TopologicalSpace.denseSeq Plane n) x
    rw [dist_comm (TopologicalSpace.denseSeq Plane n) x] at hxy
    exact hsub (show y ∈ ball x ε from by change dist y x < ε; linarith) hy
  exact Set.disjoint_left.mp ((hs _).2 hmiss) hx hn'

instance : CountablySeparated Config := by
  refine ⟨⟨Set.range (fun i => miss (ballAt i)), Set.countable_range _, ?_, ?_⟩⟩
  · rintro _ ⟨i,rfl⟩
    exact measurableSet_miss Metric.isOpen_ball.measurableSet Metric.isBounded_ball
  · intro x _ y _ h
    have hi (i : ℕ × ℕ) : x ∈ miss (ballAt i) ↔ y ∈ miss (ballAt i) :=
      h _ ⟨i,rfl⟩
    exact ext_points (Set.Subset.antisymm (subset_of_same_avoidance _ _ hi)
      (subset_of_same_avoidance _ _ (fun i => (hi i).symm)))

private theorem mark_of_tile {z : Cell} {x : Plane} (hx : x ∈ Mecke.tile z) :
    ∃ u : Mark, position z u = x := by
  obtain ⟨h0,h1,h2,h3⟩ := Mecke.tile_subset_cellSquare z hx
  let u : Mark := (⟨x 0 - z.1,by constructor <;> linarith⟩,⟨x 1 - z.2,by constructor <;> linarith⟩)
  use u
  ext i
  fin_cases i <;> simp [u,position]

private theorem continuous_position (z : Cell) : Continuous (position z) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop

theorem ofSample_surjective : Function.Surjective ofSample := by
  classical
  intro s
  have hf (z : Cell) : (s.points ∩ Mecke.tile z).Finite := by
    have hh := (isCompact_range (continuous_position z)).isBounded
    obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall (0:Plane)).mp hh
    exact (s.finite_window 0 r).subset (fun x hx => ⟨hx.1,hr (mark_of_tile hx.2)⟩)
  let V (z : Cell) := (hf z).toFinset
  let e (z : Cell) := Fintype.equivFinOfCardEq (n := (V z).card) (α := ↥(V z)) (by simp)
  have hmem (z : Cell) (x : V z) : x.1 ∈ s.points ∩ Mecke.tile z :=
    (hf z).mem_toFinset.mp x.2
  choose mark hmark using fun z (x : V z) => mark_of_tile (hmem z x).2
  let ω : Sample := fun z => ((V z).card,fun j => if h : j < (V z).card then mark z ((e z).symm ⟨j,h⟩) else 0)
  use ω
  apply ext_points
  ext x
  constructor
  · rintro ⟨z,j,hj,rfl⟩
    change j < (V z).card at hj
    simp only [ω, dif_pos hj, hmark]
    exact (hmem z _).1
  · intro hx
    let z : Cell := (⌊x 0⌋,⌊x 1⌋)
    let v : V z := ⟨x,(hf z).mem_toFinset.mpr ⟨hx,rfl⟩⟩
    let j := e z v
    refine ⟨z,j.val,j.isLt,?_⟩
    simp [ω, j, hmark, v]

end OMA.S_mo_128912.ConfigLaw
end

/- Module Stationarity -/
section
namespace OMA.S_mo_128912.ConfigLaw

open Set MeasureTheory MeasurableSpace Metric

open scoped ENNReal NNReal Topology unitInterval

theorem avoid_bounded (lam : ℝ≥0) {U : Set Plane} (hu : MeasurableSet U)
    (hb : Bornology.IsBounded U) :
    processLaw lam (ofSample ⁻¹' miss U) = ENNReal.ofReal (Real.exp (-(lam:ℝ) * volume.real U)) := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Plane)).mp hb
  obtain ⟨N,hN⟩ := exists_nat_ge R
  apply Mecke.avoids_probability lam hu (N := N)
  intro x hx
  rw [dist_comm]
  exact (hR hx).trans hN

theorem measurable_event {E : Set Plane → Prop} (h : MeasurableSet {ω : Sample | E (sites ω)}) :
    MeasurableSet {s : Config | E s.points} := by
  let _ : StandardBorelSpace (Set.Icc (0:ℝ) 1) := measurableSet_Icc.standardBorel
  let _ : StandardBorelSpace Mark := StandardBorelSpace.prod
  let _ : StandardBorelSpace (ℕ → Mark) := inferInstance
  let _ : StandardBorelSpace CellSample := StandardBorelSpace.prod
  let _ : StandardBorelSpace Sample := inferInstanceAs (StandardBorelSpace (Cell → CellSample))
  exact (measurable_ofSample.measurableSet_preimage_iff_of_surjective ofSample_surjective).mp h

end OMA.S_mo_128912.ConfigLaw
end

/- Module OccupiedChains -/
section
namespace OMA.S_mo_128912.Geometry

open Set Metric

def openOccupied (S : Set Plane) : Set Plane := ⋃ w : S, ball (w : Plane) (1/2)

def closedOccupied (S : Set Plane) : Set Plane := ⋃ w : S, closedBall (w : Plane) (1/2)

end OMA.S_mo_128912.Geometry
end

/- Module WindowRoutes -/
section
namespace OMA.S_mo_128912.Geometry

open MeasureTheory Set Metric SimpleGraph

abbrev SiteIndex := Cell × ℕ

def siteAt (i : SiteIndex) (ω : Sample) := position i.1 ((ω i.1).2 i.2)

def present (i : SiteIndex) (ω : Sample) : Prop := i.2 < (ω i.1).1

theorem measurable_siteAt (i : SiteIndex) : Measurable (siteAt i) :=
  (measurable_position i.1).comp ((measurable_pi_apply i.2).comp (measurable_pi_apply i.1).snd)

theorem measurable_present (i : SiteIndex) : MeasurableSet {ω | present i ω} :=
  measurableSet_lt measurable_const (measurable_pi_apply i.1).fst

theorem mem_site_iff (ω : Sample) (x : Plane) : x ∈ sites ω ↔ ∃ i : SiteIndex, present i ω ∧ siteAt i ω = x := by
  constructor
  · rintro ⟨z,j,hj,rfl⟩
    exact ⟨(z,j),hj,rfl⟩
  · rintro ⟨⟨z,j⟩,hj,rfl⟩
    exact ⟨z,j,hj,rfl⟩

end OMA.S_mo_128912.Geometry
end

/- Module TJK.Defs -/
section
open Set Filter Topology

namespace TJK

universe u v

section Sets

variable {X : Type u} [TopologicalSpace X]

end Sets

section Functions

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

end Functions

section Arcs

variable {E : Type u} [TopologicalSpace E] {Y : Type v} [TopologicalSpace Y]

def IsArc (γ : Set E) (a b : E) : Prop :=
  ∃ p : Path a b, Function.Injective p ∧ range p = γ

def IsArcAt (Ω : Set E) (x : E) (γ : Set E) : Prop :=
  ∃ b, IsArc γ x b ∧ γ \ {x} ⊆ Ω

end Arcs

abbrev disc : Set ℂ := Metric.ball 0 1

abbrev circle : Set ℂ := Metric.sphere 0 1

end TJK
end

/- Module TJK.Plane.Arc -/
section
namespace TJK

open _root_.Set Filter Topology Function unitInterval

namespace ArcAux

variable {X : Type*} [TopologicalSpace X] [T2Space X]

omit [T2Space X] in
theorem exists_injective_path_of_monotone (f : I → X) (hf : Continuous f) (h : I → ℝ)
    (hh : Continuous h) (hmono : Monotone h) (hfh : ∀ x y, h x = h y ↔ f x = f y)
    (h01 : f 0 ≠ f 1) :
    ∃ q : Path (f 0) (f 1), Injective q ∧ range q ⊆ range f := by
  have hlt : h 0 < h 1 :=
    lt_of_le_of_ne (hmono (zero_le_one)) fun e => h01 ((hfh 0 1).1 e)
  set c := h 1 - h 0 with hc
  have hcpos : 0 < c := sub_pos.2 hlt
  have hmem : ∀ t, (h t - h 0) / c ∈ Icc (0 : ℝ) 1 := by
    intro t
    have h0t := hmono (show (0 : I) ≤ t from unitInterval.nonneg')
    have ht1 := hmono (show t ≤ (1 : I) from unitInterval.le_one')
    constructor
    · exact div_nonneg (sub_nonneg.2 h0t) hcpos.le
    · rw [div_le_one hcpos]; linarith
  let k : I → I := fun t => ⟨(h t - h 0) / c, hmem t⟩
  have hk : Continuous k :=
    Continuous.subtype_mk ((hh.sub continuous_const).div_const c) _
  have hks : Surjective k := by
    intro τ
    have hτ : (τ : ℝ) * c + h 0 ∈ Icc (h 0) (h 1) := by
      have h1 := τ.2.1
      have h2 := τ.2.2
      constructor <;> nlinarith
    obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hh hτ
    refine ⟨t, Subtype.ext ?_⟩
    simp only [k, ht]
    field_simp
    ring
  have hkq : IsQuotientMap k := hk.isClosedMap.isQuotientMap hk hks
  have hkeq : ∀ s t, k s = k t ↔ f s = f t := by
    intro s t
    rw [← hfh, Subtype.ext_iff]
    simp only [k]
    rw [div_left_inj' hcpos.ne', sub_left_inj]
  let sec := surjInv hks
  let q : I → X := fun τ => f (sec τ)
  have hqk : q ∘ k = f := funext fun t => (hkeq _ _).1 (surjInv_eq hks (k t))
  have hq : Continuous q := hkq.continuous_iff.2 (hqk ▸ hf)
  have hk0 : k 0 = 0 := Subtype.ext (by simp [k])
  have hk1 : k 1 = 1 := Subtype.ext (by simp only [k]; exact div_self hcpos.ne')
  have hq0 : q 0 = f 0 := by
    calc q 0 = q (k 0) := by rw [hk0]
      _ = f 0 := congrFun hqk 0
  have hq1 : q 1 = f 1 := by
    calc q 1 = q (k 1) := by rw [hk1]
      _ = f 1 := congrFun hqk 1
  refine ⟨⟨⟨q, hq⟩, hq0, hq1⟩, ?_, ?_⟩
  · intro τ τ' e
    have := (hkeq _ _).2 e
    rwa [surjInv_eq hks, surjInv_eq hks] at this
  · rintro _ ⟨τ, rfl⟩
    exact ⟨sec τ, rfl⟩

theorem exists_sep (f : I → X) (hf : Continuous f)
    (hconv : ∀ x w y : I, x ≤ w → w ≤ y → f x = f y → f w = f x) (p p' : ℝ) :
    ∃ φ : I → ℝ, Continuous φ ∧ Monotone φ ∧ (∀ t, φ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ x y, f x = f y → φ x = φ y) ∧
      (Disjoint (f '' {s | (s : ℝ) ≤ p}) (f '' {s | p' ≤ (s : ℝ)}) →
        (∀ t : I, (t : ℝ) ≤ p → φ t = 0) ∧ (∀ t : I, p' ≤ (t : ℝ) → φ t = 1)) := by
  by_cases hd : Disjoint (f '' {s | (s : ℝ) ≤ p}) (f '' {s | p' ≤ (s : ℝ)})
  swap
  · exact ⟨fun _ => 0, continuous_const, monotone_const, fun _ => ⟨le_rfl, zero_le_one⟩,
      fun _ _ _ => rfl, fun h => absurd h hd⟩
  have : CompactSpace (range f) := isCompact_iff_compactSpace.mp (isCompact_range hf)
  let F : I → range f := rangeFactorization f
  have hF : Continuous F := hf.subtype_mk _
  have hK : IsClosed (F '' {s | (s : ℝ) ≤ p}) :=
    ((isClosed_le continuous_subtype_val continuous_const).isCompact.image hF).isClosed
  have hL : IsClosed (F '' {s | p' ≤ (s : ℝ)}) :=
    ((isClosed_le continuous_const continuous_subtype_val).isCompact.image hF).isClosed
  have hKL : Disjoint (F '' {s | (s : ℝ) ≤ p}) (F '' {s | p' ≤ (s : ℝ)}) := by
    rw [_root_.Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', he⟩
    exact _root_.Set.disjoint_left.1 hd ⟨s, hs, rfl⟩ ⟨s', hs', congrArg Subtype.val he⟩
  obtain ⟨u, hu0, hu1, hu⟩ := exists_continuous_zero_one_of_isClosed hK hL hKL
  let w : I → ℝ := fun s => u (F s)
  have hw : Continuous w := u.continuous.comp hF
  have hwf : ∀ s s', f s = f s' → w s = w s' := fun s s' e => by
    simp only [w]; congr 1; exact Subtype.ext e
  have hw01 : ∀ s, w s ∈ Icc (0 : ℝ) 1 := fun s => hu _
  let φ : I → ℝ := fun t => sSup ((fun s => w (min s t)) '' univ)
  have hbdd : ∀ t, BddAbove ((fun s => w (min s t)) '' univ) := fun t =>
    ⟨1, by rintro _ ⟨s, -, rfl⟩; exact (hw01 _).2⟩
  have hle : ∀ t s, w (min s t) ≤ φ t := fun t s => le_csSup (hbdd t) ⟨s, trivial, rfl⟩
  have hge : ∀ t c, (∀ s, w (min s t) ≤ c) → φ t ≤ c := fun t c hc =>
    csSup_le (image_nonempty.2 univ_nonempty) (by rintro _ ⟨s, -, rfl⟩; exact hc s)
  have hwt : ∀ t, w t ≤ φ t := fun t => by simpa using hle t t
  have hmono : Monotone φ := fun t t' htt' => hge t _ fun s => by
    have := hle t' (min s t)
    rwa [min_assoc, min_eq_left htt'] at this
  refine ⟨φ, ?_, hmono, ?_, ?_, ?_⟩
  · have := isCompact_univ.continuous_sSup (f := fun t s => w (min s t))
      (hw.comp (continuous_min.comp continuous_swap))
    exact this
  · intro t
    exact ⟨(hw01 t).1.trans (hwt t), hge t 1 fun s => (hw01 _).2⟩
  · have key : ∀ x y, x ≤ y → f x = f y → φ y ≤ φ x := by
      intro x y hxy e
      refine hge y _ fun s => ?_
      rcases le_total s x with hsx | hxs
      · rw [min_eq_left (hsx.trans hxy)]
        have := hle x s
        rwa [min_eq_left hsx] at this
      · have : f (min s y) = f x := hconv x (min s y) y (le_min hxs hxy) (min_le_right _ _) e
        rw [hwf _ _ this]
        exact hwt x
    intro x y e
    rcases le_total x y with h | h
    · exact le_antisymm (hmono h) (key x y h e)
    · exact le_antisymm (key y x h e.symm) (hmono h)
  · intro _
    refine ⟨fun t ht => le_antisymm (hge t 0 fun s => ?_) ((hw01 t).1.trans (hwt t)),
      fun t ht => le_antisymm (hge t 1 fun s => (hw01 _).2) ?_⟩
    · have hst : ((min s t : I) : ℝ) ≤ p := le_trans (min_le_right s t) ht
      have : w (min s t) = 0 := by simpa using hu0 ⟨min s t, hst, rfl⟩
      exact this.le
    · have : w t = 1 := by simpa using hu1 ⟨t, ht, rfl⟩
      rw [← this]
      exact hwt t

theorem exists_separating_monotone (f : I → X) (hf : Continuous f)
    (hconv : ∀ x w y : I, x ≤ w → w ≤ y → f x = f y → f w = f x) :
    ∃ h : I → ℝ, Continuous h ∧ Monotone h ∧ ∀ x y, h x = h y ↔ f x = f y := by
  choose Φ hΦc hΦm hΦ01 hΦf hΦs using
    fun pq : ℚ × ℚ => exists_sep f hf hconv (pq.1 : ℝ) (pq.2 : ℝ)
  obtain ⟨e, he⟩ := exists_surjective_nat (ℚ × ℚ)
  let h : I → ℝ := fun t => ∑' n : ℕ, (1 / 2 : ℝ) ^ n * Φ (e n) t
  have hterm : ∀ n t, 0 ≤ (1 / 2 : ℝ) ^ n * Φ (e n) t ∧ (1 / 2 : ℝ) ^ n * Φ (e n) t ≤ (1 / 2) ^ n :=
    fun n t => ⟨mul_nonneg (by positivity) (hΦ01 _ t).1,
      mul_le_of_le_one_right (by positivity) (hΦ01 _ t).2⟩
  have hsum : ∀ t, Summable fun n => (1 / 2 : ℝ) ^ n * Φ (e n) t := fun t =>
    summable_geometric_two.of_nonneg_of_le (fun n => (hterm n t).1) (fun n => (hterm n t).2)
  have main : ∀ x y : I, x < y → f x ≠ f y → h x < h y := by
    intro x y hxy hne
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hne
    obtain ⟨ε₁, hε₁, hU'⟩ := Metric.isOpen_iff.1 (hU.preimage hf) x hxU
    obtain ⟨ε₂, hε₂, hV'⟩ := Metric.isOpen_iff.1 (hV.preimage hf) y hyV
    have hxy' : (x : ℝ) < y := hxy
    set η := min (min ε₁ ε₂) (((y : ℝ) - x) / 2) with hη
    have hηpos : 0 < η := lt_min (lt_min hε₁ hε₂) (by linarith)
    have hη1 : η ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hη2 : η ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hη3 : η ≤ ((y : ℝ) - x) / 2 := min_le_right _ _
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show (x : ℝ) < x + η by linarith)
    obtain ⟨p', hp'1, hp'2⟩ := exists_rat_btwn (show (y : ℝ) - η < y by linarith)
    have hx0 := x.2.1
    have hy1 := y.2.2
    let P : I := ⟨p, by linarith, by linarith⟩
    let P' : I := ⟨p', by linarith, by linarith⟩
    have hPU : f P ∈ U := hU' (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      constructor <;> simp only [P] <;> linarith)
    have hP'V : f P' ∈ V := hV' (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      constructor <;> simp only [P'] <;> linarith)
    have hdisj : Disjoint (f '' {s | (s : ℝ) ≤ (p : ℝ)}) (f '' {s | ((p' : ℚ) : ℝ) ≤ (s : ℝ)}) := by
      rw [_root_.Set.disjoint_left]
      rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', he⟩
      have h1 : f P = f s := hconv s P s' hs (show (P : ℝ) ≤ s' by
        simp only [P] at *; simp only [mem_ofPred_eq] at hs'; linarith) he.symm
      have h2 : f P' = f s := hconv s P' s' (show (s : ℝ) ≤ P' by
        simp only [P'] at *; simp only [mem_ofPred_eq] at hs; linarith) hs' he.symm
      exact _root_.Set.disjoint_left.1 hUV hPU (by rw [h1, ← h2]; exact hP'V)
    obtain ⟨n, hen⟩ := he (p, p')
    have hx : Φ (e n) x = 0 := by
      rw [hen]; exact (hΦs (p, p') hdisj).1 x (by simp only; linarith)
    have hy : Φ (e n) y = 1 := by
      rw [hen]; exact (hΦs (p, p') hdisj).2 y (by simp only; linarith)
    refine Summable.tsum_lt_tsum (i := n) (fun m => ?_) ?_ (hsum x) (hsum y)
    · exact mul_le_mul_of_nonneg_left (hΦm _ hxy.le) (by positivity)
    · rw [hx, hy, mul_zero, mul_one]
      positivity
  refine ⟨h, ?_, ?_, ?_⟩
  · refine continuous_tsum (fun n => continuous_const.mul (hΦc _)) summable_geometric_two
      fun n t => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hterm n t).1]
    exact (hterm n t).2
  · intro x y hxy
    exact Summable.tsum_le_tsum
      (fun n => mul_le_mul_of_nonneg_left (hΦm _ hxy) (by positivity)) (hsum x) (hsum y)
  · intro x y
    constructor
    · intro hxy
      by_contra hne
      rcases lt_trichotomy x y with hl | rfl | hl
      · exact (main x y hl hne).ne hxy
      · exact hne rfl
      · exact (main y x hl (Ne.symm hne)).ne hxy.symm
    · intro hxy
      exact tsum_congr fun n => by rw [hΦf _ x y hxy]

def Admissible (g : ℝ → X) (S : Set ℝ) : Prop :=
  IsClosed S ∧ S ⊆ Icc 0 1 ∧ (0 : ℝ) ∈ S ∧ (1 : ℝ) ∈ S ∧
    ∀ x ∈ S, ∀ y ∈ S, x < y → (∀ z ∈ S, z ≤ x ∨ y ≤ z) → g x = g y

omit [TopologicalSpace X] [T2Space X] in
theorem admissible_Icc (g : ℝ → X) : Admissible g (Icc 0 1) := by
  refine ⟨isClosed_Icc, subset_rfl, ⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, ?_⟩
  intro x hx y hy hxy hgap
  rcases hgap ((x + y) / 2) ⟨by linarith [hx.1], by linarith [hy.2]⟩ with h | h <;>
    linarith

theorem admissible_sInter (g : ℝ → X) (hg : Continuous g) (c : Set (Set ℝ))
    (hc : c ⊆ {S | Admissible g S}) (hch : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
    Admissible g (⋂₀ c) := by
  obtain ⟨S₀, hS₀⟩ := hne
  refine ⟨isClosed_sInter fun S hS => (hc hS).1, (sInter_subset_of_mem hS₀).trans (hc hS₀).2.1,
    mem_sInter.2 fun S hS => (hc hS).2.2.1, mem_sInter.2 fun S hS => (hc hS).2.2.2.1, ?_⟩
  intro x hx y hy hxy hgap
  by_contra hne
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hne
  obtain ⟨ε₁, hε₁, hU'⟩ := Metric.isOpen_iff.1 (hU.preimage hg) x hxU
  obtain ⟨ε₂, hε₂, hV'⟩ := Metric.isOpen_iff.1 (hV.preimage hg) y hyV
  set ε := min (min ε₁ ε₂) ((y - x) / 2) with hε
  have hεpos : 0 < ε := lt_min (lt_min hε₁ hε₂) (by linarith)
  have hε1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ (y - x) / 2 := min_le_right _ _

  have : Nonempty c := ⟨⟨S₀, hS₀⟩⟩
  obtain ⟨⟨S, hSc⟩, hSK⟩ :=
    (isCompact_Icc (a := x + ε / 2) (b := y - ε / 2)).elim_directed_family_closed
    (fun i : c => (i : Set ℝ)) (fun i => (hc i.2).1)
    (by
      ext z
      simp only [mem_inter_iff, mem_iInter, mem_empty_iff_false, iff_false, not_and]
      intro hz hzc
      have : z ∈ ⋂₀ c := mem_sInter.2 fun S hS => hzc ⟨S, hS⟩
      rcases hgap z this with h | h <;> linarith [hz.1, hz.2])
    (by
      intro i j
      rcases hch.total i.2 j.2 with h | h
      · exact ⟨i, le_rfl, h⟩
      · exact ⟨j, h, le_rfl⟩)
  have hS := hc hSc
  have hxS : x ∈ S := mem_sInter.1 hx S hSc
  have hyS : y ∈ S := mem_sInter.1 hy S hSc
  set m := (x + y) / 2 with hmdef
  set α := sSup (S ∩ Icc x m)
  set β := sInf (S ∩ Icc m y)
  have hbα : BddAbove (S ∩ Icc x m) := bddAbove_Icc.mono inter_subset_right
  have hbβ : BddBelow (S ∩ Icc m y) := bddBelow_Icc.mono inter_subset_right
  have hα : α ∈ S ∩ Icc x m := (hS.1.inter isClosed_Icc).csSup_mem
    ⟨x, hxS, le_rfl, by linarith⟩ hbα
  have hβ : β ∈ S ∩ Icc m y := (hS.1.inter isClosed_Icc).csInf_mem
    ⟨y, hyS, by linarith, le_rfl⟩ hbβ
  have hgα : g α = g β := by
    rcases eq_or_lt_of_le (hα.2.2.trans hβ.2.1) with h | h
    · rw [h]
    · refine hS.2.2.2.2 α hα.1 β hβ.1 h fun z hz => ?_
      rcases le_total z m with hzm | hzm
      · left
        rcases lt_or_ge z x with hzx | hzx
        · exact hzx.le.trans hα.2.1
        · exact le_csSup hbα ⟨hz, hzx, hzm⟩
      · right
        rcases le_or_gt z y with hzy | hzy
        · exact csInf_le hbβ ⟨hz, hzm, hzy⟩
        · exact hβ.2.2.trans hzy.le
  have hαlt : α < x + ε / 2 := by
    by_contra h
    push Not at h
    have : α ∈ Icc (x + ε / 2) (y - ε / 2) ∩ S := ⟨⟨h, by linarith [hα.2.2]⟩, hα.1⟩
    rw [hSK] at this
    exact this
  have hβgt : y - ε / 2 < β := by
    by_contra h
    push Not at h
    have : β ∈ Icc (x + ε / 2) (y - ε / 2) ∩ S := ⟨⟨by linarith [hβ.2.1], h⟩, hβ.1⟩
    rw [hSK] at this
    exact this
  have hαU : g α ∈ U := hU' (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hα.2.1])
  have hβV : g β ∈ V := hV' (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hβ.2.2])
  exact _root_.Set.disjoint_left.1 hUV hαU (hgα ▸ hβV)

theorem exists_minimal_admissible (g : ℝ → X) (hg : Continuous g) :
    ∃ m, Admissible g m ∧ ∀ S, Admissible g S → S ⊆ m → m ⊆ S := by
  obtain ⟨m, hm⟩ := zorn_superset {S | Admissible g S} fun c hc hch => by
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨Icc 0 1, admissible_Icc g, fun s hs => absurd hs (notMem_empty s)⟩
    · exact ⟨⋂₀ c, admissible_sInter g hg c hc hch hne, fun s hs => sInter_subset_of_mem hs⟩
  exact ⟨m, hm.1, fun S hS hSm => hm.2 hS hSm⟩

omit [TopologicalSpace X] [T2Space X] in

theorem gap_of_minimal {g : ℝ → X} {m : Set ℝ} (hm : Admissible g m)
    (hmin : ∀ S, Admissible g S → S ⊆ m → m ⊆ S) {x y : ℝ} (hx : x ∈ m) (hy : y ∈ m)
    (hxy : x < y) (he : g x = g y) : ∀ z ∈ m, z ≤ x ∨ y ≤ z := by
  have hx01 := hm.2.1 hx
  have hy01 := hm.2.1 hy
  have hS' : Admissible g (m \ Ioo x y) := by
    refine ⟨hm.1.sdiff isOpen_Ioo, sdiff_subset.trans hm.2.1,
      ⟨hm.2.2.1, fun h => by linarith [h.1, hx01.1]⟩,
      ⟨hm.2.2.2.1, fun h => by linarith [h.2, hy01.2]⟩, ?_⟩
    intro u hu v hv huv hgap
    by_cases hall : ∀ z ∈ m, z ≤ u ∨ v ≤ z
    · exact hm.2.2.2.2 u hu.1 v hv.1 huv hall
    push Not at hall
    obtain ⟨z, hz, hzu, hzv⟩ := hall
    have hzI : z ∈ Ioo x y := by
      by_contra h
      rcases hgap z ⟨hz, h⟩ with h' | h' <;> linarith
    have hxS : x ∈ m \ Ioo x y := ⟨hx, fun h => lt_irrefl _ h.1⟩
    have hyS : y ∈ m \ Ioo x y := ⟨hy, fun h => lt_irrefl _ h.2⟩
    have hu' : u ∉ Ioo x y := hu.2
    have hv' : v ∉ Ioo x y := hv.2
    simp only [mem_Ioo, not_and, not_lt] at hu' hv'
    have h1 := hgap x hxS
    have h2 := hgap y hyS
    have hux : u = x := by
      rcases h1 with h1 | h1
      · rcases le_or_gt u x with h | h
        · exact le_antisymm h h1
        · linarith [hu' h, hzI.2]
      · linarith [hzI.1]
    have hvy : v = y := by
      rcases h2 with h2 | h2
      · linarith [hzI.2]
      · rcases le_or_gt y v with h | h
        · exact le_antisymm h2 h
        · linarith [hv' (by linarith [hzI.1]), hzI.1]
    rw [hux, hvy]
    exact he
  have hsub := hmin _ hS' sdiff_subset
  intro z hz
  by_contra h
  push Not at h
  exact (hsub hz).2 ⟨h.1, h.2⟩

noncomputable def lastBefore (m : Set ℝ) (t : ℝ) : ℝ := sSup (m ∩ Iic t)

noncomputable def firstAfter (m : Set ℝ) (t : ℝ) : ℝ := sInf (m ∩ Ici t)

section Collapse

variable {m : Set ℝ} (hmc : IsClosed m) (h0 : (0 : ℝ) ∈ m) (h1 : (1 : ℝ) ∈ m)

include hmc

include h0 in
theorem lastBefore_mem {t : ℝ} (ht : 0 ≤ t) : lastBefore m t ∈ m ∩ Iic t :=
  (hmc.inter isClosed_Iic).csSup_mem ⟨0, h0, ht⟩ ⟨t, fun _ hz => hz.2⟩

omit hmc in
theorem le_lastBefore {t z : ℝ} (hz : z ∈ m) (hzt : z ≤ t) : z ≤ lastBefore m t :=
  le_csSup ⟨t, fun _ hz => hz.2⟩ ⟨hz, hzt⟩

include h1 in
theorem firstAfter_mem {t : ℝ} (ht : t ≤ 1) : firstAfter m t ∈ m ∩ Ici t :=
  (hmc.inter isClosed_Ici).csInf_mem ⟨1, h1, ht⟩ ⟨t, fun _ hz => hz.2⟩

omit hmc in
theorem firstAfter_le {t z : ℝ} (hz : z ∈ m) (htz : t ≤ z) : firstAfter m t ≤ z :=
  csInf_le ⟨t, fun _ hz => hz.2⟩ ⟨hz, htz⟩

include h0 in
theorem continuousWithinAt_lastBefore {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt (lastBefore m) (Ici t) t := by
  by_cases htm : t ∈ m
  · have hrt : lastBefore m t = t :=
      le_antisymm (lastBefore_mem hmc h0 ht).2 (le_lastBefore htm le_rfl)
    rw [ContinuousWithinAt, hrt]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) ?_ ?_
    · exact eventually_nhdsWithin_of_forall fun s (hs : t ≤ s) =>
        le_lastBefore htm hs
    · exact eventually_nhdsWithin_of_forall fun s (hs : t ≤ s) =>
        (lastBefore_mem hmc h0 (ht.trans hs)).2
  · obtain ⟨l, u, ⟨hlt, htu⟩, hsub⟩ :=
      mem_nhds_iff_exists_Ioo_subset.1 (hmc.isOpen_compl.mem_nhds htm)
    refine tendsto_const_nhds.congr' (Filter.mem_of_superset (Ico_mem_nhdsGE htu) ?_)
    intro s hs
    show lastBefore m t = lastBefore m s
    unfold lastBefore
    congr 1
    ext z
    simp only [mem_inter_iff, mem_Iic]
    constructor
    · rintro ⟨hz, hzt⟩
      exact ⟨hz, hzt.trans hs.1⟩
    · rintro ⟨hz, hzs⟩
      refine ⟨hz, ?_⟩
      by_contra hzt
      push Not at hzt
      exact hsub ⟨by linarith, by linarith [hs.2]⟩ hz

include h1 in
theorem continuousWithinAt_firstAfter {t : ℝ} (ht : t ≤ 1) :
    ContinuousWithinAt (firstAfter m) (Iic t) t := by
  by_cases htm : t ∈ m
  · have hrt : firstAfter m t = t :=
      le_antisymm (firstAfter_le htm le_rfl) (firstAfter_mem hmc h1 ht).2
    rw [ContinuousWithinAt, hrt]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) tendsto_const_nhds ?_ ?_
    · exact eventually_nhdsWithin_of_forall fun s (hs : s ≤ t) =>
        (firstAfter_mem hmc h1 (hs.trans ht)).2
    · exact eventually_nhdsWithin_of_forall fun s (hs : s ≤ t) =>
        firstAfter_le htm hs
  · obtain ⟨l, u, ⟨hlt, htu⟩, hsub⟩ :=
      mem_nhds_iff_exists_Ioo_subset.1 (hmc.isOpen_compl.mem_nhds htm)
    refine tendsto_const_nhds.congr' (Filter.mem_of_superset (Ioc_mem_nhdsLE hlt) ?_)
    intro s hs
    show firstAfter m t = firstAfter m s
    unfold firstAfter
    congr 1
    ext z
    simp only [mem_inter_iff, mem_Ici]
    constructor
    · rintro ⟨hz, hzt⟩
      exact ⟨hz, hs.2.trans hzt⟩
    · rintro ⟨hz, hzs⟩
      refine ⟨hz, ?_⟩
      by_contra hzt
      push Not at hzt
      exact hsub ⟨by linarith [hs.1], by linarith⟩ hz

end Collapse

omit [T2Space X] in

theorem collapse_properties {g : ℝ → X} (hg : Continuous g) {m : Set ℝ} (hm : Admissible g m)
    (hmin : ∀ S, Admissible g S → S ⊆ m → m ⊆ S) :
    Continuous (fun t : I => g (lastBefore m t)) ∧
      (∀ x w y : I, x ≤ w → w ≤ y → g (lastBefore m x) = g (lastBefore m y) →
        g (lastBefore m w) = g (lastBefore m x)) ∧
      g (lastBefore m 0) = g 0 ∧ g (lastBefore m 1) = g 1 := by
  obtain ⟨hmc, hm01, h0, h1, hgap⟩ := hm
  have hmem : ∀ t : I, lastBefore m t ∈ m ∩ Iic (t : ℝ) := fun t =>
    lastBefore_mem hmc h0 t.2.1
  have key : ∀ t ∈ Icc (0 : ℝ) 1, g (lastBefore m t) = g (firstAfter m t) := by
    intro t ht
    have hr := lastBefore_mem hmc h0 ht.1
    have hr' := firstAfter_mem hmc h1 ht.2
    rcases eq_or_lt_of_le ((mem_Iic.1 hr.2).trans (mem_Ici.1 hr'.2)) with h | h
    · rw [h]
    · refine hgap _ hr.1 _ hr'.1 h fun z hz => ?_
      rcases le_total z t with hzt | hzt
      · exact Or.inl (le_lastBefore hz hzt)
      · exact Or.inr (firstAfter_le hz hzt)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcont : ContinuousOn (fun t => g (lastBefore m t)) (Icc 0 1) := by
      intro t ht
      rw [continuousWithinAt_iff_continuous_left_right]
      constructor
      · have := (hg.continuousAt (x := firstAfter m t)).comp_continuousWithinAt
          (continuousWithinAt_firstAfter hmc h1 ht.2)
        exact (this.mono inter_subset_right).congr (fun s hs => key s hs.1) (key t ht)
      · exact ((hg.continuousAt).comp_continuousWithinAt
          (continuousWithinAt_lastBefore hmc h0 ht.1)).mono inter_subset_right
    exact hcont.domRestrict
  · intro x w y hxw hwy he
    have hrx := hmem x
    have hry := hmem y
    have hrw := hmem w
    have hxw' : lastBefore m x ≤ lastBefore m w := le_lastBefore hrx.1 (hrx.2.trans hxw)
    have hwy' : lastBefore m w ≤ lastBefore m y := le_lastBefore hrw.1 (hrw.2.trans hwy)
    rcases eq_or_lt_of_le (hxw'.trans hwy') with h | h
    · rw [le_antisymm hxw' (h ▸ hwy')]
    · rcases gap_of_minimal ⟨hmc, hm01, h0, h1, hgap⟩ hmin hrx.1 hry.1 h he _ hrw.1 with
        h' | h'
      · rw [le_antisymm h' hxw']
      · rw [le_antisymm hwy' h', he]
  · congr 1
    exact le_antisymm (lastBefore_mem hmc h0 le_rfl).2 (le_lastBefore h0 le_rfl)
  · congr 1
    exact le_antisymm (lastBefore_mem hmc h0 zero_le_one).2 (le_lastBefore h1 le_rfl)

end ArcAux

open ArcAux in


theorem exists_arc_in_path' {E : Type*} [TopologicalSpace E] [T2Space E] {a b : E}
    (g : Path a b) (hab : a ≠ b) : ∃ γ ⊆ range g, IsArc γ a b := by
  obtain ⟨m, hm, hmin⟩ := exists_minimal_admissible g.extend g.continuous_extend
  obtain ⟨hf, hconv, hf0, hf1⟩ := collapse_properties g.continuous_extend hm hmin
  set f : I → E := fun t => g.extend (lastBefore m t) with hfdef
  rw [Path.extend_zero] at hf0
  rw [Path.extend_one] at hf1
  replace hf0 : f 0 = a := by
    show g.extend (lastBefore m ((0 : I) : ℝ)) = a
    rw [Set.Icc.coe_zero]; exact hf0
  replace hf1 : f 1 = b := by
    show g.extend (lastBefore m ((1 : I) : ℝ)) = b
    rw [Set.Icc.coe_one]; exact hf1
  have hfg : range f ⊆ range g := by
    rw [← Path.extend_range]
    rintro _ ⟨t, rfl⟩
    exact ⟨_, rfl⟩
  obtain ⟨h, hh, hmono, hfh⟩ := exists_separating_monotone f hf hconv
  obtain ⟨q, hq, hqr⟩ := exists_injective_path_of_monotone f hf h hh hmono hfh
    (by rw [hf0, hf1]; exact hab)
  exact ⟨range q, hqr.trans hfg, q.cast hf0.symm hf1.symm, hq, rfl⟩

end TJK
end

/- Module TJK.Plane.JordanCrosscut -/
section
namespace TJK

namespace JordanCrosscut

open _root_.Set Filter Topology Metric Function Complex

open scoped Real

noncomputable def expI' (t : ℝ) : ℂ := Complex.exp (t * I)

def circleArc' (θ ℓ : ℝ) : Set ℂ := expI' '' Icc θ (θ + ℓ)

def circleArcOpen' (θ ℓ : ℝ) : Set ℂ := expI' '' Ioo θ (θ + ℓ)

section Basics

theorem arc_left_mem {γ : Set ℂ} {a b : ℂ} (h : IsArc γ a b) : a ∈ γ := by
  obtain ⟨p, -, rfl⟩ := h; exact ⟨0, p.source⟩

theorem arc_right_mem {γ : Set ℂ} {a b : ℂ} (h : IsArc γ a b) : b ∈ γ := by
  obtain ⟨p, -, rfl⟩ := h; exact ⟨1, p.target⟩

theorem arc_isCompact {γ : Set ℂ} {a b : ℂ} (h : IsArc γ a b) : IsCompact γ := by
  obtain ⟨p, -, rfl⟩ := h; exact isCompact_range p.continuous

theorem expI'_mem_circle (t : ℝ) : expI' t ∈ circle := by
  rw [mem_sphere_zero_iff_norm, expI', Complex.norm_exp_ofReal_mul_I]

theorem circleArc'_subset_circle (θ ℓ : ℝ) : circleArc' θ ℓ ⊆ circle := by
  rintro _ ⟨t, -, rfl⟩; exact expI'_mem_circle t

theorem circleArcOpen'_subset (θ ℓ : ℝ) : circleArcOpen' θ ℓ ⊆ circleArc' θ ℓ :=
  image_mono Ioo_subset_Icc_self

theorem expI'_add_two_pi (t : ℝ) : expI' (t + 2 * π) = expI' t := by
  rw [expI', expI', show ((t + 2 * π : ℝ) : ℂ) * I = t * I + 2 * π * I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem expI'_eq_expI' {s t : ℝ} (h : expI' s = expI' t) : ∃ n : ℤ, s = t + n * (2 * π) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simpa using this

theorem expI'_add_int_mul (t : ℝ) (k : ℤ) : expI' (t + k * (2 * π)) = expI' t := by
  rw [expI', expI', show ((t + k * (2 * π) : ℝ) : ℂ) * I = t * I + k * (2 * π * I) by
    push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem exists_expI'_Ico (θ : ℝ) {w : ℂ} (hw : w ∈ circle) :
    ∃ t ∈ Ico θ (θ + 2 * π), expI' t = w := by
  have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
  have harg : expI' (arg w) = w := by
    have := Complex.norm_mul_exp_arg_mul_I w
    rwa [hw1, ofReal_one, one_mul] at this
  have hk := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos θ (arg w)
  rw [zsmul_eq_mul] at hk
  refine ⟨toIcoMod Real.two_pi_pos θ (arg w), toIcoMod_mem_Ico _ _ _, ?_⟩
  calc expI' (toIcoMod Real.two_pi_pos θ (arg w))
      = expI' (toIcoMod Real.two_pi_pos θ (arg w) +
          (toIcoDiv Real.two_pi_pos θ (arg w) : ℝ) * (2 * π)) := (expI'_add_int_mul _ _).symm
    _ = expI' (arg w) := by rw [hk]
    _ = w := harg

theorem endpoints_not_mem_circleArcOpen' {θ ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ ≤ 2 * π) :
    expI' θ ∉ circleArcOpen' θ ℓ ∧ expI' (θ + ℓ) ∉ circleArcOpen' θ ℓ := by
  have key : ∀ u, (u = θ ∨ u = θ + ℓ) → expI' u ∉ circleArcOpen' θ ℓ := by
    rintro u hu ⟨t, ht, htu⟩
    obtain ⟨n, hn⟩ := expI'_eq_expI' htu
    have hπ := Real.pi_pos
    rcases hu with rfl | rfl
    · have h1 : (0 : ℝ) < n * (2 * π) := by linarith [ht.1]
      have h2 : (n : ℝ) * (2 * π) < 2 * π := by linarith [ht.2]
      have h1' : (0 : ℝ) < n := by nlinarith
      have h2' : (n : ℝ) < 1 := by nlinarith
      have : (0 : ℤ) < n := by exact_mod_cast h1'
      have : n < (1 : ℤ) := by exact_mod_cast h2'
      omega
    · have h1 : (-2 * π : ℝ) < n * (2 * π) := by linarith [ht.1]
      have h2 : (n : ℝ) * (2 * π) < 0 := by linarith [ht.2]
      have h1' : (-1 : ℝ) < n := by nlinarith
      have h2' : (n : ℝ) < 0 := by nlinarith
      have : (-1 : ℤ) < n := by exact_mod_cast h1'
      have : n < (0 : ℤ) := by exact_mod_cast h2'
      omega
  exact ⟨key θ (Or.inl rfl), key (θ + ℓ) (Or.inr rfl)⟩

theorem circle_diff_subset {θ ℓ : ℝ} (_hℓ : 0 < ℓ) (_hℓ' : ℓ < 2 * π) :
    circle \ {expI' θ, expI' (θ + ℓ)} ⊆
      circleArcOpen' θ ℓ ∪ circleArcOpen' (θ + ℓ) (2 * π - ℓ) := by
  rintro w ⟨hw, hwab⟩
  obtain ⟨t, ht, rfl⟩ := exists_expI'_Ico θ hw
  rcases ht.1.eq_or_lt with h | h
  · exact absurd (by rw [← h]; exact Or.inl rfl) hwab
  rcases lt_trichotomy t (θ + ℓ) with h' | h' | h'
  · exact Or.inl ⟨t, ⟨h, h'⟩, rfl⟩
  · exact absurd (by rw [h']; exact Or.inr rfl) hwab
  · exact Or.inr ⟨t, ⟨h', by linarith [ht.2]⟩, rfl⟩

theorem circleArc'_subset_closure {θ ℓ : ℝ} (hℓ : 0 < ℓ) :
    circleArc' θ ℓ ⊆ closure (circleArcOpen' θ ℓ) := by
  have hc : Continuous expI' := by unfold expI'; fun_prop
  rw [circleArc', circleArcOpen', ← closure_Ioo (by linarith : θ ≠ θ + ℓ)]
  exact image_closure_subset_closure_image hc

theorem mem_closure_ball_inter_disc {p : ℂ} (hp : p ∈ circle) {r : ℝ} (hr : 0 < r) :
    p ∈ closure (ball p r ∩ disc) := by
  have hp1 : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 hp
  rw [Metric.mem_closure_iff]
  intro ε hε
  set δ : ℝ := min ε (min r 1) / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδε : δ < ε := by
    have := min_le_left ε (min r 1); linarith
  have hδr : δ < r := by
    have := min_le_left r 1; have := min_le_right ε (min r 1); linarith
  have hδ1 : δ < 1 := by
    have := min_le_right r 1; have := min_le_right ε (min r 1); linarith
  have hdist : dist p ((1 - δ : ℝ) • p) = δ := by
    rw [dist_eq_norm, show p - (1 - δ : ℝ) • p = (δ : ℝ) • p by
      rw [sub_smul, one_smul]; abel, norm_smul, hp1, mul_one, Real.norm_of_nonneg hδ0.le]
  refine ⟨(1 - δ : ℝ) • p, ⟨?_, ?_⟩, by rw [hdist]; exact hδε⟩
  · rw [mem_ball, dist_comm, hdist]; exact hδr
  · rw [mem_ball_zero_iff, norm_smul, hp1, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith

end Basics

section Log

def HasLogOn (g : ℂ → ℂ) (K : Set ℂ) : Prop :=
  ∃ f : ℂ → ℂ, ContinuousOn f K ∧ ∀ w ∈ K, exp (f w) = g w

def AdmitsLogs (K : Set ℂ) : Prop :=
  ∀ g : ℂ → ℂ, ContinuousOn g K → (∀ w ∈ K, g w ≠ 0) → HasLogOn g K

theorem HasLogOn.mono {g : ℂ → ℂ} {K L : Set ℂ} (h : HasLogOn g K) (hLK : L ⊆ K) :
    HasLogOn g L := by
  obtain ⟨f, hf, hfg⟩ := h
  exact ⟨f, hf.mono hLK, fun w hw => hfg w (hLK hw)⟩

theorem HasLogOn.congr {g g' : ℂ → ℂ} {K : Set ℂ} (h : HasLogOn g K) (hgg' : EqOn g g' K) :
    HasLogOn g' K := by
  obtain ⟨f, hf, hfg⟩ := h
  exact ⟨f, hf, fun w hw => (hfg w hw).trans (hgg' hw)⟩

theorem HasLogOn.mul {g h : ℂ → ℂ} {K : Set ℂ} (hg : HasLogOn g K) (hh : HasLogOn h K) :
    HasLogOn (fun w => g w * h w) K := by
  obtain ⟨f, hf, hfg⟩ := hg
  obtain ⟨k, hk, hkh⟩ := hh
  exact ⟨fun w => f w + k w, hf.add hk, fun w hw => by rw [exp_add, hfg w hw, hkh w hw]⟩

theorem HasLogOn.inv {g : ℂ → ℂ} {K : Set ℂ} (hg : HasLogOn g K) :
    HasLogOn (fun w => (g w)⁻¹) K := by
  obtain ⟨f, hf, hfg⟩ := hg
  exact ⟨fun w => -f w, hf.neg, fun w hw => by rw [exp_neg, hfg w hw]⟩

theorem hasLogOn_const {c : ℂ} (hc : c ≠ 0) (K : Set ℂ) : HasLogOn (fun _ => c) K :=
  ⟨fun _ => log c, continuousOn_const, fun _ _ => exp_log hc⟩

theorem hasLogOn_of_mem_slitPlane {g : ℂ → ℂ} {K : Set ℂ} (hg : ContinuousOn g K)
    (hK : ∀ w ∈ K, g w ∈ slitPlane) : HasLogOn g K :=
  ⟨fun w => log (g w), hg.clog hK, fun w hw => exp_log (slitPlane_ne_zero (hK w hw))⟩

theorem HasLogOn.of_homotopy {K : Set ℂ} {H : ℝ → ℂ → ℂ}
    (hH : ContinuousOn (fun x : ℝ × ℂ => H x.1 x.2) (Icc 0 1 ×ˢ K))
    (hH0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ K, H s w ≠ 0) (h0 : HasLogOn (H 0) K) :
    HasLogOn (H 1) K := by
  classical
  obtain ⟨f, hf, hfg⟩ := h0
  have hc : Continuous fun x : unitInterval × K => ((x.1 : ℝ), (x.2 : ℂ)) := by fun_prop
  let Hc : C(unitInterval × K, {z : ℂ // z ≠ 0}) :=
    ⟨fun x => ⟨H x.1 x.2, hH0 x.1 x.1.2 x.2 x.2.2⟩,
      (hH.comp_continuous hc fun x => ⟨x.1.2, x.2.2⟩).subtype_mk _⟩
  let f0 : C(K, ℂ) := ⟨K.domRestrict f, (continuousOn_iff_continuous_domRestrict).1 hf⟩
  have H_0 : ∀ a, Hc (0, a) = (fun z : ℂ ↦ (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) (f0 a) := by
    intro a; ext; exact (hfg a a.2).symm
  set L := isCoveringMap_exp.liftHomotopy Hc f0 H_0
  have hL := isCoveringMap_exp.liftHomotopy_lifts Hc f0 H_0
  refine ⟨fun w => if h : w ∈ K then L (1, ⟨w, h⟩) else 0, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : K.domRestrict (fun w => if h : w ∈ K then L (1, ⟨w, h⟩) else 0) =
        fun a => L (1, a) := by
      ext a; simp only [Set.domRestrict_apply, dif_pos a.2]
    rw [this]; fun_prop
  · intro w hw
    have := congrArg Subtype.val (congrFun hL (1, ⟨w, hw⟩))
    simp only [dif_pos hw]
    exact this

theorem eq_of_exp_eq_one {α : Type*} [TopologicalSpace α] {S : Set α} (hS : IsPreconnected S)
    {h : α → ℂ} (hc : ContinuousOn h S) (h1 : ∀ x ∈ S, exp (h x) = 1) {x y : α} (hx : x ∈ S)
    (hy : y ∈ S) : h x = h y := by
  refine hS.constant_of_mapsTo (T := (AddSubgroup.zmultiples (2 * π * I) : Set ℂ))
    (isDiscrete_iff_discreteTopology.2 (NormedSpace.discreteTopology_zmultiples _)) hc
    (fun x hx => ?_) hx hy
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 (h1 x hx)
  exact ⟨n, by simp only [hn, zsmul_eq_mul]⟩

theorem not_hasLogOn_sub_sphere (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ¬ HasLogOn (fun w => w - c) (sphere c r) := by
  rintro ⟨f, hf, hfg⟩
  set γ : ℝ → ℂ := fun t => c + r * exp (t * I)
  have hγ : Continuous γ := by fun_prop
  have hγS : ∀ t, γ t ∈ sphere c r := fun t => by
    rw [mem_sphere_iff_norm, show γ t - c = r * exp (t * I) by simp [γ], norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have key := eq_of_exp_eq_one isPreconnected_univ
    (h := fun t : ℝ => f (γ t) - (t * I + log r))
    ((hf.comp_continuous hγ hγS).sub (by fun_prop)).continuousOn
    (fun t _ => by
      rw [exp_sub, hfg _ (hγS t), exp_add, exp_log hr0]
      simp only [γ, add_sub_cancel_left]
      field_simp)
    (mem_univ 0) (mem_univ (2 * π))
  have hγ2 : γ (2 * π) = γ 0 := by
    simp only [γ]; congr 2
    rw [show ((2 * π : ℝ) : ℂ) * I = 2 * π * I by push_cast; ring, exp_two_pi_mul_I]; simp
  simp only [hγ2] at key
  have : ((2 * π : ℝ) : ℂ) * I = 0 := by
    push_cast at key ⊢
    linear_combination key
  simp [Real.pi_ne_zero, I_ne_zero] at this

theorem admitsLogs_image_Icc {γ : ℝ → ℂ} {s t : ℝ} (hγ : ContinuousOn γ (Icc s t))
    (hinj : InjOn γ (Icc s t)) : AdmitsLogs (γ '' Icc s t) := by
  classical
  intro g hg hg0
  set K := γ '' Icc s t
  rcases (Icc s t).eq_empty_or_nonempty with he | ⟨s₀, hs₀⟩
  · rw [show K = ∅ by simp [K, he]]
    exact ⟨fun _ => 0, continuousOn_empty _, fun w hw => hw.elim⟩
  have hst : s ≤ t := hs₀.1.trans hs₀.2

  have : CompactSpace (Icc s t) := isCompact_iff_compactSpace.1 isCompact_Icc
  let e : Icc s t → K := fun x => ⟨γ x, mem_image_of_mem _ x.2⟩
  have he_cont : Continuous e :=
    ((continuousOn_iff_continuous_domRestrict.1 hγ)).subtype_mk _
  have he_bij : Bijective e := by
    refine ⟨fun x y hxy => Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val hxy)), ?_⟩
    rintro ⟨w, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  set E := Equiv.ofBijective e he_bij
  have hE : Continuous E.symm := he_cont.continuous_symm_of_equiv_compact_to_t2 (f := E)
  set ψ : ℂ → ℝ := fun w => if h : w ∈ K then (E.symm ⟨w, h⟩ : ℝ) else s
  have hψK : ∀ w ∈ K, ψ w ∈ Icc s t := fun w hw => by
    simp only [ψ, dif_pos hw]; exact (E.symm ⟨w, hw⟩).2
  have hγψ : ∀ w ∈ K, γ (ψ w) = w := fun w hw => by
    simp only [ψ, dif_pos hw]
    exact congrArg Subtype.val (E.apply_symm_apply ⟨w, hw⟩)
  have hψ : ContinuousOn ψ K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : K.domRestrict ψ = fun w => (E.symm w : ℝ) := by
      ext w; simp only [Set.domRestrict_apply, ψ, dif_pos w.2]
    rw [this]; fun_prop

  set H : ℝ → ℂ → ℂ := fun u w => g (γ (s + u * (ψ w - s)))
  have hmem : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ K, s + x.1 * (ψ x.2 - s) ∈ Icc s t := by
    rintro ⟨u, w⟩ ⟨hu, hw⟩
    have h1 := hψK w hw
    have h2 : 0 ≤ u * (ψ w - s) := mul_nonneg hu.1 (by linarith [h1.1])
    have h3 : u * (ψ w - s) ≤ 1 * (ψ w - s) :=
      mul_le_mul_of_nonneg_right hu.2 (by linarith [h1.1])
    constructor <;> simp only at h2 h3 ⊢ <;> linarith [h1.2]
  have hH : ContinuousOn (fun x : ℝ × ℂ => H x.1 x.2) (Icc 0 1 ×ˢ K) := by
    have hlin : ContinuousOn (fun x : ℝ × ℂ => s + x.1 * (ψ x.2 - s)) (Icc 0 1 ×ˢ K) :=
      continuousOn_const.add (continuousOn_fst.mul
        ((hψ.comp continuousOn_snd fun x hx => hx.2).sub continuousOn_const))
    exact hg.comp (hγ.comp hlin hmem) fun x hx => mem_image_of_mem _ (hmem x hx)
  have hH0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ K, H u w ≠ 0 := fun u hu w hw =>
    hg0 _ (mem_image_of_mem _ (hmem (u, w) ⟨hu, hw⟩))
  have hstart : HasLogOn (H 0) K := by
    refine (hasLogOn_const (c := g (γ s)) (hg0 _ (mem_image_of_mem _ ⟨le_rfl, hst⟩)) K).congr ?_
    intro w _; simp [H]
  refine (HasLogOn.of_homotopy hH hH0 hstart).congr fun w hw => ?_
  simp only [H, one_mul, add_sub_cancel, hγψ w hw]

theorem admitsLogs_of_isArc {σ : Set ℂ} {a b : ℂ} (hσ : IsArc σ a b) : AdmitsLogs σ := by
  obtain ⟨p, hinj, rfl⟩ := hσ
  rw [← p.image_extend_of_subset subset_rfl]
  refine admitsLogs_image_Icc p.continuous_extend.continuousOn fun x hx y hy hxy => ?_
  rw [Path.extend_apply _ hx, Path.extend_apply _ hy] at hxy
  exact congrArg Subtype.val (hinj hxy)

theorem HasLogOn.union_of_inter_eq_singleton {g : ℂ → ℂ} {K L : Set ℂ} {p : ℂ}
    (hK : IsClosed K) (hL : IsClosed L) (hKL : K ∩ L = {p}) (h₁ : HasLogOn g K)
    (h₂ : HasLogOn g L) : HasLogOn g (K ∪ L) := by
  classical
  obtain ⟨f₁, hf₁, hfg₁⟩ := h₁
  obtain ⟨f₂, hf₂, hfg₂⟩ := h₂
  have hpK : p ∈ K := (hKL.symm ▸ mem_singleton p : p ∈ K ∩ L).1
  have hpL : p ∈ L := (hKL.symm ▸ mem_singleton p : p ∈ K ∩ L).2
  set c := f₁ p - f₂ p
  have hc : exp c = 1 := by
    have h0 : g p ≠ 0 := by rw [← hfg₁ p hpK]; exact exp_ne_zero _
    rw [exp_sub, hfg₁ p hpK, hfg₂ p hpL, div_self h0]
  set F : ℂ → ℂ := fun w => if w ∈ K then f₁ w else f₂ w + c
  have hFK : EqOn F f₁ K := fun w hw => by simp [F, hw]
  have hFL : EqOn F (fun w => f₂ w + c) L := by
    intro w hw
    by_cases hwK : w ∈ K
    · have : w = p := by
        have : w ∈ K ∩ L := ⟨hwK, hw⟩
        rwa [hKL, mem_singleton_iff] at this
      subst this; simp [F, hwK, c]
    · simp [F, hwK]
  refine ⟨F, ?_, ?_⟩
  · exact ContinuousOn.union_of_isClosed (hf₁.congr hFK)
      ((hf₂.add continuousOn_const).congr hFL) hK hL
  · rintro w (hw | hw)
    · rw [hFK hw, hfg₁ w hw]
    · rw [hFL hw, exp_add, hc, mul_one, hfg₂ w hw]

theorem HasLogOn.sub_eq_const {g f₁ f₂ : ℂ → ℂ} {S : Set ℂ} (hS : IsPreconnected S)
    (hf₁ : ContinuousOn f₁ S) (hf₂ : ContinuousOn f₂ S)
    (h₁ : ∀ w ∈ S, exp (f₁ w) = g w) (h₂ : ∀ w ∈ S, exp (f₂ w) = g w) {x y : ℂ}
    (hx : x ∈ S) (hy : y ∈ S) : f₁ x - f₂ x = f₁ y - f₂ y := by
  refine eq_of_exp_eq_one hS (h := fun w => f₁ w - f₂ w) (hf₁.sub hf₂) (fun w hw => ?_) hx hy
  have h0 : g w ≠ 0 := by rw [← h₁ w hw]; exact exp_ne_zero _
  rw [exp_sub, h₁ w hw, h₂ w hw, div_self h0]

theorem hasLogOn_div_of_joinedIn {K : Set ℂ} {z z' : ℂ} (h : JoinedIn Kᶜ z' z) :
    HasLogOn (fun w => (w - z) / (w - z')) K := by
  set γ := h.somePath
  have hγK : ∀ u ∈ Icc (0 : ℝ) 1, γ.extend u ∉ K := fun u hu => by
    rw [Path.extend_apply _ hu]; exact h.somePath_mem _
  have hz'K : z' ∉ K := by simpa using hγK 0 ⟨le_rfl, zero_le_one⟩
  have hne : ∀ w ∈ K, w - z' ≠ 0 := fun w hw => sub_ne_zero.2 fun h => hz'K (h ▸ hw)
  set H : ℝ → ℂ → ℂ := fun u w => (w - γ.extend u) / (w - z')
  have hH : ContinuousOn (fun x : ℝ × ℂ => H x.1 x.2) (Icc 0 1 ×ˢ K) := by
    refine ContinuousOn.div (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) fun x hx => hne x.2 hx.2
  have hH0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ K, H u w ≠ 0 := fun u hu w hw =>
    div_ne_zero (sub_ne_zero.2 fun h => hγK u hu (h ▸ hw)) (hne w hw)
  have hstart : HasLogOn (H 0) K :=
    (hasLogOn_const one_ne_zero K).congr fun w hw => by
      simp only [H, Path.extend_zero, div_self (hne w hw)]
  exact (HasLogOn.of_homotopy hH hH0 hstart).congr fun w _ => by simp [H]

theorem mem_connectedComponentIn_of_hasLogOn_aux {K : Set ℂ} (hK : IsCompact K) {z z' : ℂ}
    (hz : z ∉ K) (hz' : z' ∉ K) (h : HasLogOn (fun w => (w - z) / (w - z')) K) {R : ℝ}
    (hR : connectedComponentIn Kᶜ z ⊆ closedBall 0 R) :
    z' ∈ connectedComponentIn Kᶜ z := by
  classical
  by_contra hz'U
  set U := connectedComponentIn Kᶜ z with hUdef
  have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have hUo : IsOpen U := hKo.connectedComponentIn
  obtain ⟨f, hf, hfg⟩ := h
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq hK.isClosed
    (⟨K.domRestrict f, hf.domRestrict⟩ : C(K, ℂ))
  have hFK : ∀ w ∈ K, F w = f w := fun w hw => by
    have := congrArg (fun g : C(K, ℂ) => g ⟨w, hw⟩) hF
    exact this
  have hfr : frontier U ⊆ K := by
    intro a ha
    by_contra haK
    rw [hUo.frontier_eq] at ha
    obtain ⟨x, hx1, hx2⟩ := mem_closure_iff.1 ha.1 _ hKo.connectedComponentIn
      (mem_connectedComponentIn (F := Kᶜ) haK)
    apply ha.2
    rw [hUdef, connectedComponentIn_eq hx2, ← connectedComponentIn_eq hx1]
    exact mem_connectedComponentIn haK
  set φ : ℂ → ℂ := fun w => if w ∈ U then exp (F w) * (w - z') else w - z
  have hφ : Continuous φ := by
    refine Continuous.if (fun a ha => ?_) (by fun_prop) (by fun_prop)
    have haK : a ∈ K := hfr ha
    rw [hFK a haK, hfg a haK, div_mul_cancel₀ _ (sub_ne_zero.2 fun e : a = z' => hz' (e ▸ haK))]
  have hφ0 : ∀ w, φ w ≠ 0 := by
    intro w
    by_cases hw : w ∈ U
    · simp only [φ, if_pos hw]
      exact mul_ne_zero (exp_ne_zero _) (sub_ne_zero.2 fun e => hz'U (e ▸ hw))
    · simp only [φ, if_neg hw]
      exact sub_ne_zero.2 fun e => hw (e ▸ mem_connectedComponentIn (F := Kᶜ) hz)
  set r : ℝ := |R| + ‖z‖ + 1
  have hr : 0 < r := by positivity
  have hsph : ∀ w ∈ sphere z r, w ∉ U := fun w hw hwU => by
    have h1 := mem_closedBall_zero_iff.1 (hR hwU)
    have h2 := mem_sphere_iff_norm.1 hw
    have h3 := norm_sub_le w z
    linarith [le_abs_self R]
  set H : ℝ → ℂ → ℂ := fun s w => φ (z + s * (w - z))
  have hlog := HasLogOn.of_homotopy (K := sphere z r) (H := H)
    (Continuous.continuousOn (by fun_prop)) (fun s _ w _ => hφ0 _)
    ((hasLogOn_const (hφ0 z) _).congr fun w _ => by simp [H])
  exact not_hasLogOn_sub_sphere z hr (hlog.congr fun w hw => by
    simp only [H, ofReal_one, one_mul, add_sub_cancel, φ, if_neg (hsph w hw)])

theorem mem_connectedComponentIn_of_hasLogOn {K : Set ℂ} (hK : IsCompact K) {z z' : ℂ}
    (hz : z ∉ K) (hz' : z' ∉ K) (h : HasLogOn (fun w => (w - z) / (w - z')) K) :
    z' ∈ connectedComponentIn Kᶜ z := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  set ρ : ℝ := |R| + 1
  have hρ : 0 < ρ := by positivity

  set S : Set ℂ := exp '' {x : ℂ | Real.log ρ < x.re}
  have hSc : IsPreconnected S :=
    (convex_halfSpace_re_gt _).isPreconnected.image _ continuous_exp.continuousOn
  have hSK : S ⊆ Kᶜ := by
    rintro _ ⟨x, hx, rfl⟩ hxK
    have h1 := mem_closedBall_zero_iff.1 (hR hxK)
    rw [norm_exp] at h1
    have h2 : Real.exp (Real.log ρ) < Real.exp x.re := Real.exp_lt_exp.2 hx
    rw [Real.exp_log hρ] at h2
    linarith [le_abs_self R]
  have hbig : ∀ w : ℂ, ρ < ‖w‖ → w ∈ S := fun w hw => by
    have hw0 : w ≠ 0 := by rintro rfl; rw [norm_zero] at hw; linarith
    exact ⟨log w, by
      show Real.log ρ < (log w).re
      rw [log_re]; exact Real.log_lt_log hρ hw,
      exp_log hw0⟩

  have hdich : ∀ y, y ∉ K → connectedComponentIn Kᶜ y ⊆ closedBall 0 ρ ∨
      ∀ w ∈ S, w ∈ connectedComponentIn Kᶜ y := by
    intro y _
    by_cases hsub : connectedComponentIn Kᶜ y ⊆ closedBall 0 ρ
    · exact Or.inl hsub
    · right
      obtain ⟨w, hw, hwρ⟩ := not_subset.1 hsub
      have hwS : w ∈ S := hbig w (by simpa using hwρ)
      intro v hv
      rw [connectedComponentIn_eq hw]
      exact hSc.subset_connectedComponentIn hwS hSK hv
  have hp : ((ρ + 1 : ℝ) : ℂ) ∈ S := hbig _ (by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith)
  rcases hdich z hz with h1 | h1
  · exact mem_connectedComponentIn_of_hasLogOn_aux hK hz hz' h h1
  rcases hdich z' hz' with h2 | h2
  · have := mem_connectedComponentIn_of_hasLogOn_aux hK hz' hz
      (h.inv.congr fun w _ => by simp only [inv_div]) h2
    rw [← connectedComponentIn_eq this]
    exact mem_connectedComponentIn hz'
  · rw [connectedComponentIn_eq (h1 _ hp), ← connectedComponentIn_eq (h2 _ hp)]
    exact mem_connectedComponentIn hz'

theorem not_hasLogOn_circle_div {z z' : ℂ} (hz : z ∈ disc) (hz' : 1 < ‖z'‖) :
    ¬ HasLogOn (fun w => (w - z) / (w - z')) circle := by
  intro hlog
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hz'0 : z' ≠ 0 := by rintro rfl; norm_num at hz'
  have hz'n : 0 < ‖z'‖ := by linarith
  have hne : ∀ w ∈ circle, w - z' ≠ 0 := fun w hw h => by
    rw [sub_eq_zero] at h
    have := mem_sphere_zero_iff_norm.1 hw
    rw [h] at this; linarith

  have hw' : HasLogOn (fun w => w - z') circle := by
    refine ((hasLogOn_const (neg_ne_zero.2 hz'0) circle).mul
      (hasLogOn_of_mem_slitPlane (g := fun w => 1 + -(w / z')) (by fun_prop)
        fun w hw => mem_slitPlane_of_norm_lt_one ?_)).congr fun w _ => ?_
    · rw [norm_neg, norm_div, mem_sphere_zero_iff_norm.1 hw, div_lt_one hz'n]; exact hz'
    · simp only; field_simp; ring
  have hsub : HasLogOn (fun w => w - z) circle :=
    (hlog.mul hw').congr fun w hw => by simp only; exact div_mul_cancel₀ _ (hne w hw)

  set H : ℝ → ℂ → ℂ := fun u w => w - (1 - u) * z
  have hH : ContinuousOn (fun x : ℝ × ℂ => H x.1 x.2) (Icc 0 1 ×ˢ circle) :=
    Continuous.continuousOn (by fun_prop)
  have hH0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ circle, H u w ≠ 0 := fun u hu w hw h => by
    rw [sub_eq_zero] at h
    have h1 := mem_sphere_zero_iff_norm.1 hw
    have h2 : ‖((1 - u : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hu.2])]; linarith [hu.1]
    have h3 : ‖((1 - u : ℝ) : ℂ) * z‖ < 1 := by
      rw [norm_mul]
      calc ‖((1 - u : ℝ) : ℂ)‖ * ‖z‖ ≤ 1 * ‖z‖ :=
            mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hz1
    push_cast at h3
    rw [h] at h1; linarith
  have hend := HasLogOn.of_homotopy hH hH0 (hsub.congr fun w _ => by simp [H])
  exact not_hasLogOn_sub_sphere 0 one_pos (hend.congr fun w _ => by simp [H])

end Log

section NonSeparation

theorem isPreconnected_of_hasLogOn {K S : Set ℂ} (hK : IsCompact K) (hSK : S ⊆ Kᶜ)
    (hSo : IsOpen S) (hScl : closure S ∩ Kᶜ ⊆ S)
    (h : ∀ z ∈ S, ∀ z' ∈ S, HasLogOn (fun w => (w - z) / (w - z')) K) : IsPreconnected S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact isPreconnected_empty
  refine isPreconnected_of_forall x fun y hy => ⟨connectedComponentIn Kᶜ x, ?_,
    mem_connectedComponentIn (hSK hx),
    mem_connectedComponentIn_of_hasLogOn hK (hSK hx) (hSK hy) (h x hx y hy),
    isPreconnected_connectedComponentIn⟩
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hSo
    ⟨x, mem_connectedComponentIn (hSK hx), hx⟩ ?_
  exact fun w ⟨hw, hwc⟩ => hScl ⟨hw, connectedComponentIn_subset _ _ hwc⟩

theorem isPreconnected_compl_arc {σ : Set ℂ} {a b : ℂ} (hσ : IsArc σ a b) :
    IsPreconnected σᶜ := by
  have hK := arc_isCompact hσ
  refine isPreconnected_of_hasLogOn hK subset_rfl hK.isClosed.isOpen_compl
    (fun w hw => hw.2) fun z hz z' hz' => ?_
  refine admitsLogs_of_isArc hσ _ ?_ fun w hw => ?_
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => ?_
    exact sub_ne_zero.2 fun h => hz' (h ▸ hw)
  · exact div_ne_zero (sub_ne_zero.2 fun h => hz (h ▸ hw))
      (sub_ne_zero.2 fun h => hz' (h ▸ hw))

theorem isPreconnected_disc_diff {β₁ β₂ : Set ℂ} {a b : ℂ} (hc₁ : IsCompact β₁)
    (hc₂ : IsCompact β₂) (hl₁ : AdmitsLogs β₁) (hl₂ : AdmitsLogs β₂) (ha : a ∈ β₁)
    (hb : b ∈ β₂) (haC : a ∈ circle) (hbC : b ∈ circle) (h₁D : β₁ \ {a} ⊆ disc)
    (h₂D : β₂ \ {b} ⊆ disc) (h₁₂ : Disjoint β₁ β₂) : IsPreconnected (disc \ (β₁ ∪ β₂)) := by
  have hdC : ∀ w, w ∈ disc → w ∉ circle := fun w h1 h2 => by
    have h1' : ‖w‖ < 1 := mem_ball_zero_iff.1 h1
    have h2' : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 h2
    linarith
  have hiC₁ : circle ∩ β₁ = {a} := by
    ext w; constructor
    · rintro ⟨hwC, hw⟩
      by_contra hwa
      exact hdC w (h₁D ⟨hw, hwa⟩) hwC
    · rintro rfl; exact ⟨haC, ha⟩
  have hiC₂ : (circle ∪ β₁) ∩ β₂ = {b} := by
    ext w; constructor
    · rintro ⟨hw | hw, hw₂⟩
      · by_contra hwb
        exact hdC w (h₂D ⟨hw₂, hwb⟩) hw
      · exact absurd hw₂ (disjoint_left.1 h₁₂ hw)
    · rintro rfl; exact ⟨Or.inl hbC, hb⟩
  set K := (circle ∪ β₁) ∪ β₂ with hKdef
  have hK : IsCompact K := ((isCompact_sphere 0 1).union hc₁).union hc₂
  have hS : disc \ (β₁ ∪ β₂) = disc ∩ Kᶜ := by
    ext w
    simp only [K, Set.mem_sdiff, mem_inter_iff, mem_compl_iff, mem_union]
    constructor
    · rintro ⟨hw, hw'⟩
      refine ⟨hw, ?_⟩
      rintro ((h | h) | h)
      · exact hdC w hw h
      · exact hw' (Or.inl h)
      · exact hw' (Or.inr h)
    · rintro ⟨hw, hw'⟩
      exact ⟨hw, fun h => hw' (h.elim (fun h => Or.inl (Or.inr h)) Or.inr)⟩
  rw [hS]
  refine isPreconnected_of_hasLogOn hK inter_subset_right
    (isOpen_ball.inter hK.isClosed.isOpen_compl) ?_ fun z hz z' hz' => ?_
  · rintro w ⟨hw, hwK⟩
    refine ⟨?_, hwK⟩
    have : w ∈ closedBall (0 : ℂ) 1 := by
      rw [← closure_ball (0 : ℂ) one_ne_zero]; exact closure_mono inter_subset_left hw
    rcases (mem_closedBall_zero_iff.1 this).lt_or_eq with h | h
    · exact mem_ball_zero_iff.2 h
    · exact absurd (Or.inl (Or.inl (mem_sphere_zero_iff_norm.2 h))) hwK
  · have hg : ∀ L : Set ℂ, L ⊆ K → ContinuousOn (fun w => (w - z) / (w - z')) L ∧
        ∀ w ∈ L, (w - z) / (w - z') ≠ 0 := fun L hL => by
      refine ⟨ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => ?_, fun w hw => ?_⟩
      · exact sub_ne_zero.2 fun h => hz'.2 (h ▸ hL hw)
      · exact div_ne_zero (sub_ne_zero.2 fun h => hz.2 (h ▸ hL hw))
          (sub_ne_zero.2 fun h => hz'.2 (h ▸ hL hw))
    have hC : HasLogOn (fun w => (w - z) / (w - z')) circle := by
      refine hasLogOn_div_of_joinedIn ?_
      refine ((convex_ball (0 : ℂ) 1).isPathConnected ⟨z, hz.1⟩).joinedIn z' hz'.1 z hz.1
        |>.mono fun w hw => hdC w hw
    have h1 := hl₁ _ (hg β₁ (by intro w hw; exact Or.inl (Or.inr hw))).1
      (hg β₁ (by intro w hw; exact Or.inl (Or.inr hw))).2
    have h2 := hl₂ _ (hg β₂ (by intro w hw; exact Or.inr hw)).1
      (hg β₂ (by intro w hw; exact Or.inr hw)).2
    exact (hC.union_of_inter_eq_singleton isClosed_sphere hc₁.isClosed hiC₁ h1)
      |>.union_of_inter_eq_singleton (isClosed_sphere.union hc₁.isClosed) hc₂.isClosed hiC₂ h2

end NonSeparation

section Crosscut

theorem disc_diff_isOpen {σ : Set ℂ} (hσ : IsClosed σ) : IsOpen (disc \ σ) :=
  isOpen_ball.sdiff hσ

theorem mem_component_of_mem_closure {σ : Set ℂ} (hσ : IsClosed σ) {z y : ℂ}
    (hy : y ∈ closure (connectedComponentIn (disc \ σ) z)) (hyD : y ∈ disc \ σ) :
    y ∈ connectedComponentIn (disc \ σ) z := by
  obtain ⟨x, hx1, hx2⟩ := mem_closure_iff.1 hy _ ((disc_diff_isOpen hσ).connectedComponentIn)
    (mem_connectedComponentIn hyD)
  rw [connectedComponentIn_eq hx2, ← connectedComponentIn_eq hx1]
  exact mem_connectedComponentIn hyD

theorem component_eq_of_mem_closure {σ : Set ℂ} {z z₀ p : ℂ} {r : ℝ}
    (hp : p ∈ closure (connectedComponentIn (disc \ σ) z)) (hr : 0 < r)
    (hsub : ball p r ∩ disc ⊆ connectedComponentIn (disc \ σ) z₀) :
    connectedComponentIn (disc \ σ) z = connectedComponentIn (disc \ σ) z₀ := by
  obtain ⟨y, hy, hyz⟩ := mem_closure_iff.1 hp _ isOpen_ball (mem_ball_self hr)
  have hyD : y ∈ disc := (connectedComponentIn_subset _ _ hyz).1
  rw [connectedComponentIn_eq hyz, ← connectedComponentIn_eq (hsub ⟨hy, hyD⟩)]

theorem component_disjoint {F : Set ℂ} {z₁ z₂ : ℂ} (hz₂ : z₂ ∈ F)
    (hne : z₂ ∉ connectedComponentIn F z₁) :
    Disjoint (connectedComponentIn F z₁) (connectedComponentIn F z₂) := by
  refine disjoint_left.2 fun y hy1 hy2 => hne ?_
  rw [connectedComponentIn_eq hy1, ← connectedComponentIn_eq hy2]
  exact mem_connectedComponentIn hz₂

theorem exists_component_near_arc {σ : Set ℂ} (hσc : IsClosed σ) {θ ℓ : ℝ} (hℓ : 0 < ℓ)
    (hdisj : Disjoint σ (circleArcOpen' θ ℓ)) :
    ∃ z₀ ∈ disc \ σ, ∀ p ∈ circleArcOpen' θ ℓ, ∃ r > 0,
      ball p r ∩ disc ⊆ connectedComponentIn (disc \ σ) z₀ := by
  have hc : Continuous expI' := by unfold expI'; fun_prop

  have hscale : ∀ {q : ℂ}, ‖q‖ = 1 → ∀ {ε : ℝ}, 0 < ε → ε < 2 →
      ((1 - ε / 2 : ℝ) : ℂ) * q ∈ ball q ε ∩ disc := by
    intro q hq ε hε hε2
    constructor
    · rw [mem_ball, dist_eq_norm, show ((1 - ε / 2 : ℝ) : ℂ) * q - q = ((-(ε / 2) : ℝ) : ℂ) * q by
        push_cast; ring, norm_mul, Complex.norm_real, hq, mul_one, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by linarith)]
      linarith
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, hq, mul_one,
        Real.norm_of_nonneg (by linarith)]
      linarith
  have hnorm : ∀ s, ‖expI' s‖ = 1 := fun s => mem_sphere_zero_iff_norm.1 (expI'_mem_circle s)
  have hconv : ∀ q ε, IsPreconnected (ball q ε ∩ disc) := fun q ε =>
    ((convex_ball q ε).inter (convex_ball 0 1)).isPreconnected
  have ht₀ : θ + ℓ / 2 ∈ Ioo θ (θ + ℓ) := ⟨by linarith, by linarith⟩
  set t₀ := θ + ℓ / 2
  have hp₀σ : expI' t₀ ∉ σ := fun h => disjoint_left.1 hdisj h ⟨t₀, ht₀, rfl⟩
  obtain ⟨δ, hδ, hδσ⟩ := Metric.isOpen_iff.1 hσc.isOpen_compl _ hp₀σ
  set δ' := min δ 1
  have hδ' : 0 < δ' := lt_min hδ one_pos
  have hδ'1 : δ' ≤ 1 := min_le_right _ _
  set z₀ := ((1 - δ' / 2 : ℝ) : ℂ) * expI' t₀
  have hz₀ := hscale (hnorm t₀) hδ' (by linarith)
  have hB0 : ball (expI' t₀) δ' ∩ disc ⊆ connectedComponentIn (disc \ σ) z₀ :=
    (hconv _ _).subset_connectedComponentIn hz₀
      fun w hw => ⟨hw.2, hδσ (ball_subset_ball (min_le_left _ _) hw.1)⟩
  refine ⟨z₀, ⟨hz₀.2, hδσ (ball_subset_ball (min_le_left _ _) hz₀.1)⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have hIsub : uIcc t₀ t ⊆ Ioo θ (θ + ℓ) := ordConnected_Ioo.uIcc_subset ht₀ ht
  obtain ⟨ρ, hρ, hρσ⟩ := (isCompact_uIcc.image hc).exists_thickening_subset_open
    hσc.isOpen_compl (by
      rintro _ ⟨s, hs, rfl⟩ h
      exact disjoint_left.1 hdisj h ⟨s, hIsub hs, rfl⟩)
  set ε := min ρ δ'
  have hε : 0 < ε := lt_min hρ hδ'
  have hε2 : ε < 2 := by have := min_le_right ρ δ'; linarith
  have hball : ∀ s ∈ uIcc t₀ t, ball (expI' s) ε ⊆ σᶜ := fun s hs =>
    (ball_subset_ball (min_le_left _ _)).trans
      ((ball_subset_thickening (mem_image_of_mem _ hs) _).trans hρσ)
  have hq₀ : ((1 - ε / 2 : ℝ) : ℂ) * expI' t₀ ∈ connectedComponentIn (disc \ σ) z₀ := by
    have := hscale (hnorm t₀) hε hε2
    exact hB0 ⟨ball_subset_ball (min_le_right _ _) this.1, this.2⟩
  have hT : (fun s => ((1 - ε / 2 : ℝ) : ℂ) * expI' s) '' uIcc t₀ t ⊆
      connectedComponentIn (disc \ σ) z₀ := by
    rw [connectedComponentIn_eq hq₀]
    refine (isPreconnected_uIcc.image _ (continuous_const.mul hc).continuousOn)
      |>.subset_connectedComponentIn ⟨t₀, left_mem_uIcc, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    have := hscale (hnorm s) hε hε2
    exact ⟨this.2, hball s hs this.1⟩
  have hq := hT ⟨t, right_mem_uIcc, rfl⟩
  refine ⟨ε, hε, ?_⟩
  rw [connectedComponentIn_eq hq]
  exact (hconv _ _).subset_connectedComponentIn (hscale (hnorm t) hε hε2)
    fun w hw => ⟨hw.2, hball t right_mem_uIcc hw.1⟩

theorem disjoint_arcOpen {σ : Set ℂ} {θ ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2 * π)
    (hσD : σ \ {expI' θ, expI' (θ + ℓ)} ⊆ disc) :
    Disjoint σ (circleArcOpen' θ ℓ) ∧ Disjoint σ (circleArcOpen' (θ + ℓ) (2 * π - ℓ)) := by
  have h₁ := endpoints_not_mem_circleArcOpen' (θ := θ) hℓ hℓ'.le
  have h₂ := endpoints_not_mem_circleArcOpen' (θ := θ + ℓ) (by linarith : 0 < 2 * π - ℓ)
    (by linarith)
  rw [show θ + ℓ + (2 * π - ℓ) = θ + 2 * π by ring, expI'_add_two_pi] at h₂
  have key : ∀ A : Set ℂ, A ⊆ circle → expI' θ ∉ A → expI' (θ + ℓ) ∉ A → Disjoint σ A := by
    intro A hAC ha hb
    refine disjoint_left.2 fun w hw hwA => ?_
    by_cases hab : w = expI' θ ∨ w = expI' (θ + ℓ)
    · rcases hab with rfl | rfl
      · exact ha hwA
      · exact hb hwA
    · push Not at hab
      have h1 : ‖w‖ < 1 := mem_ball_zero_iff.1 (hσD ⟨hw, by simp [hab.1, hab.2]⟩)
      have h2 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 (hAC hwA)
      linarith
  exact ⟨key _ ((circleArcOpen'_subset θ ℓ).trans (circleArc'_subset_circle θ ℓ)) h₁.1 h₁.2,
    key _ ((circleArcOpen'_subset _ _).trans (circleArc'_subset_circle _ _)) h₂.2 h₂.1⟩

theorem closure_component_meets_circle {σ : Set ℂ} {a b : ℂ} (hσ : IsArc σ a b)
    (haC : a ∈ circle) (hbC : b ∈ circle) (hσD : σ \ {a, b} ⊆ disc) {z : ℂ} (hz : z ∈ disc \ σ) :
    ∃ p ∈ closure (connectedComponentIn (disc \ σ) z), p ∈ circle ∧ p ∉ ({a, b} : Set ℂ) := by
  have hσc : IsClosed σ := (arc_isCompact hσ).isClosed
  set V := connectedComponentIn (disc \ σ) z
  have hVD : V ⊆ disc \ σ := connectedComponentIn_subset _ _
  by_contra hcon
  push Not at hcon
  have hsub : σᶜ ⊆ V := by
    refine (isPreconnected_compl_arc hσ).subset_of_closure_inter_subset
      (disc_diff_isOpen hσc).connectedComponentIn ⟨z, hz.2, mem_connectedComponentIn hz⟩ ?_
    rintro y ⟨hy, hyσ⟩
    have hyB : y ∈ closedBall (0 : ℂ) 1 := by
      rw [← closure_ball (0 : ℂ) one_ne_zero]
      exact closure_mono (fun w hw => (hVD hw).1) hy
    rcases (mem_closedBall_zero_iff.1 hyB).lt_or_eq with h | h
    · exact mem_component_of_mem_closure hσc hy ⟨mem_ball_zero_iff.2 h, hyσ⟩
    · have := hcon y hy (mem_sphere_zero_iff_norm.2 h)
      rcases this with rfl | rfl
      · exact absurd (arc_left_mem hσ) hyσ
      · exact absurd (arc_right_mem hσ) hyσ
  have h2 : (2 : ℂ) ∉ σ := by
    intro h2σ
    by_cases h : (2 : ℂ) = a ∨ (2 : ℂ) = b
    · rcases h with h | h
      · have := mem_sphere_zero_iff_norm.1 (h ▸ haC); norm_num at this
      · have := mem_sphere_zero_iff_norm.1 (h ▸ hbC); norm_num at this
    · push Not at h
      have := mem_ball_zero_iff.1 (hσD ⟨h2σ, by simp [h.1, h.2]⟩)
      norm_num at this
  have := (hVD (hsub h2)).1
  rw [mem_ball_zero_iff] at this
  norm_num at this

theorem circleArc'_inter_subset {θ ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2 * π) :
    circleArc' θ ℓ ∩ circleArc' (θ + ℓ) (2 * π - ℓ) ⊆ {expI' θ, expI' (θ + ℓ)} := by
  rintro _ ⟨⟨t, ht, rfl⟩, ⟨s, hs, hst⟩⟩
  obtain ⟨n, hn⟩ := expI'_eq_expI' hst
  have hπ := Real.pi_pos
  have h1 : (0 : ℝ) ≤ n * (2 * π) := by linarith [ht.2, hs.1]
  have h2 : (n : ℝ) * (2 * π) ≤ 2 * π := by linarith [ht.1, hs.2]
  have h1' : (0 : ℝ) ≤ n := by nlinarith
  have h2' : (n : ℝ) ≤ 1 := by nlinarith
  have h1'' : (0 : ℤ) ≤ n := by exact_mod_cast h1'
  have h2'' : n ≤ (1 : ℤ) := by exact_mod_cast h2'
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · have : t = θ + ℓ := by
      simp only [Int.cast_zero, zero_mul, add_zero] at hn; linarith [ht.2, hs.1]
    rw [this]; exact Or.inr rfl
  · have : t = θ := by
      simp only [Int.cast_one, one_mul] at hn; linarith [ht.1, hs.2]
    rw [this]; exact Or.inl rfl

theorem exists_joinedIn_two {K : Set ℂ} (hK : IsClosed K) (hKB : K ⊆ closedBall 0 1) {p : ℂ}
    (hpC : p ∈ circle) (hpK : p ∉ K) : ∃ ρ > 0, ∀ z ∈ ball p ρ, JoinedIn Kᶜ z 2 := by
  obtain ⟨ρ, hρ, hρK⟩ := Metric.isOpen_iff.1 hK.isOpen_compl p hpK
  have hp1 : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 hpC
  set ρ' := min ρ 1
  have hρ' : 0 < ρ' := lt_min hρ one_pos
  set u : ℂ := ((1 + ρ' / 2 : ℝ) : ℂ) * p
  have hu1 : 1 < ‖u‖ := by
    rw [norm_mul, Complex.norm_real, hp1, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith
  have huB : u ∈ ball p ρ := by
    rw [mem_ball, dist_eq_norm, show u - p = ((ρ' / 2 : ℝ) : ℂ) * p by
      simp only [u]; push_cast; ring, norm_mul, Complex.norm_real, hp1, mul_one,
      Real.norm_of_nonneg (by positivity)]
    have := min_le_left ρ 1; linarith
  set S : Set ℂ := exp '' {x : ℂ | 0 < x.re}
  have hSc : IsPathConnected S :=
    ((convex_halfSpace_re_gt 0).isPathConnected ⟨1, by simp⟩).image continuous_exp
  have hbig : ∀ w : ℂ, 1 < ‖w‖ → w ∈ S := fun w hw => by
    have hw0 : w ≠ 0 := by rintro rfl; rw [norm_zero] at hw; linarith
    exact ⟨log w, by show 0 < (log w).re; rw [log_re]; exact Real.log_pos hw, exp_log hw0⟩
  have hSK : S ⊆ Kᶜ := by
    rintro _ ⟨x, hx, rfl⟩ hxK
    have h1 := mem_closedBall_zero_iff.1 (hKB hxK)
    rw [norm_exp] at h1
    have h2 := Real.exp_lt_exp.2 (show (0 : ℝ) < x.re from hx)
    rw [Real.exp_zero] at h2
    linarith
  refine ⟨ρ, hρ, fun z hz => ?_⟩
  have h1 : JoinedIn Kᶜ z u :=
    (((convex_ball p ρ).isPathConnected ⟨p, mem_ball_self hρ⟩).joinedIn z hz u huB).mono hρK
  have h2 : JoinedIn Kᶜ u 2 :=
    (hSc.joinedIn u (hbig u hu1) 2 (hbig 2 (by norm_num))).mono hSK
  exact h1.trans h2

theorem joinedIn_of_mem_component {U : Set ℂ} (hU : IsOpen U) {x y : ℂ} (hx : x ∈ U)
    (hy : y ∈ connectedComponentIn U x) : JoinedIn (connectedComponentIn U x) x y :=
  (hU.connectedComponentIn.isConnected_iff_isPathConnected.1
    (isConnected_connectedComponentIn_iff.2 hx)).joinedIn x (mem_connectedComponentIn hx) y hy

theorem not_mem_component_of_sides {σ : Set ℂ} {θ ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2 * π)
    (hσ : IsArc σ (expI' θ) (expI' (θ + ℓ))) (hσD : σ \ {expI' θ, expI' (θ + ℓ)} ⊆ disc)
    {z₁ z₂ : ℂ} (_hz₁ : z₁ ∈ disc \ σ) (_hz₂ : z₂ ∈ disc \ σ)
    (h₁ : ∀ p ∈ circleArcOpen' θ ℓ, ∃ r > 0,
      ball p r ∩ disc ⊆ connectedComponentIn (disc \ σ) z₁)
    (h₂ : ∀ p ∈ circleArcOpen' (θ + ℓ) (2 * π - ℓ), ∃ r > 0,
      ball p r ∩ disc ⊆ connectedComponentIn (disc \ σ) z₂) :
    z₂ ∉ connectedComponentIn (disc \ σ) z₁ := by
  classical
  intro hz₂W
  have hσc : IsClosed σ := (arc_isCompact hσ).isClosed
  obtain ⟨hd₁, hd₂⟩ := disjoint_arcOpen hℓ hℓ' hσD
  have hc : Continuous expI' := by unfold expI'; fun_prop
  set A₁ := circleArc' θ ℓ with hA₁def
  set A₂ := circleArc' (θ + ℓ) (2 * π - ℓ) with hA₂def
  have hA₁c : IsClosed A₁ := (isCompact_Icc.image hc).isClosed
  have hA₂c : IsClosed A₂ := (isCompact_Icc.image hc).isClosed
  have hA₁C : A₁ ⊆ circle := circleArc'_subset_circle _ _
  have hA₂C : A₂ ⊆ circle := circleArc'_subset_circle _ _
  have hinter := circleArc'_inter_subset (θ := θ) hℓ hℓ'
  have hCB : circle ⊆ closedBall (0 : ℂ) 1 := sphere_subset_closedBall
  have hσB : σ ⊆ closedBall 0 1 := by
    intro w hw
    by_cases hwab : w ∈ ({expI' θ, expI' (θ + ℓ)} : Set ℂ)
    · simp only [mem_insert_iff, mem_singleton_iff] at hwab
      rcases hwab with h | h <;> rw [h] <;> exact hCB (expI'_mem_circle _)
    · exact ball_subset_closedBall (hσD ⟨hw, hwab⟩)
  have hdC : ∀ w, w ∈ disc → w ∉ circle := fun w h1 h2 => by
    have h1' : ‖w‖ < 1 := mem_ball_zero_iff.1 h1
    have h2' : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 h2
    linarith
  have he₁ := endpoints_not_mem_circleArcOpen' (θ := θ) hℓ hℓ'.le
  have he₂ := endpoints_not_mem_circleArcOpen' (θ := θ + ℓ) (by linarith : 0 < 2 * π - ℓ)
    (by linarith)
  rw [show θ + ℓ + (2 * π - ℓ) = θ + 2 * π by ring, expI'_add_two_pi] at he₂
  have hp : expI' (θ + ℓ / 2) ∈ circleArcOpen' θ ℓ :=
    ⟨θ + ℓ / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have hq : expI' (θ + ℓ + (2 * π - ℓ) / 2) ∈ circleArcOpen' (θ + ℓ) (2 * π - ℓ) :=
    ⟨θ + ℓ + (2 * π - ℓ) / 2, ⟨by linarith, by linarith⟩, rfl⟩
  set p := expI' (θ + ℓ / 2)
  set q := expI' (θ + ℓ + (2 * π - ℓ) / 2)
  have hpK₂ : p ∉ σ ∪ A₂ := by
    rintro (h | h)
    · exact disjoint_left.1 hd₁ h hp
    · have h' := hinter ⟨circleArcOpen'_subset _ _ hp, h⟩
      simp only [mem_insert_iff, mem_singleton_iff] at h'
      rcases h' with h' | h'
      · exact he₁.1 (h' ▸ hp)
      · exact he₁.2 (h' ▸ hp)
  have hqK₁ : q ∉ σ ∪ A₁ := by
    rintro (h | h)
    · exact disjoint_left.1 hd₂ h hq
    · have h' := hinter ⟨h, circleArcOpen'_subset _ _ hq⟩
      simp only [mem_insert_iff, mem_singleton_iff] at h'
      rcases h' with h' | h'
      · exact he₂.2 (h' ▸ hq)
      · exact he₂.1 (h' ▸ hq)
  obtain ⟨r₁, hr₁, hsub₁⟩ := h₁ p hp
  obtain ⟨r₂, hr₂, hsub₂⟩ := h₂ q hq
  obtain ⟨ρ₁, hρ₁, hJ₁⟩ := exists_joinedIn_two (hσc.union hA₂c)
    (union_subset hσB (hA₂C.trans hCB)) (expI'_mem_circle _) hpK₂
  obtain ⟨ρ₂, hρ₂, hJ₂⟩ := exists_joinedIn_two (hσc.union hA₁c)
    (union_subset hσB (hA₁C.trans hCB)) (expI'_mem_circle _) hqK₁
  obtain ⟨z, hzB, hzD⟩ : (ball p (min r₁ ρ₁) ∩ disc).Nonempty :=
    closure_nonempty_iff.1 ⟨p, mem_closure_ball_inter_disc (expI'_mem_circle _) (lt_min hr₁ hρ₁)⟩
  obtain ⟨z', hz'B, hz'D⟩ : (ball q (min r₂ ρ₂) ∩ disc).Nonempty :=
    closure_nonempty_iff.1 ⟨q, mem_closure_ball_inter_disc (expI'_mem_circle _) (lt_min hr₂ hρ₂)⟩
  have hzW : z ∈ connectedComponentIn (disc \ σ) z₁ :=
    hsub₁ ⟨ball_subset_ball (min_le_left _ _) hzB, hzD⟩
  have hz'W : z' ∈ connectedComponentIn (disc \ σ) z₁ := by
    rw [connectedComponentIn_eq hz₂W]
    exact hsub₂ ⟨ball_subset_ball (min_le_left _ _) hz'B, hz'D⟩

  have hL₂ : HasLogOn (fun w => (w - z) / (w - 2)) (σ ∪ A₂) :=
    hasLogOn_div_of_joinedIn (hJ₁ z (ball_subset_ball (min_le_right _ _) hzB)).symm

  have hWK : ∀ x, connectedComponentIn (disc \ σ) x ⊆ (σ ∪ A₁)ᶜ := fun x w hw => by
    have := connectedComponentIn_subset _ _ hw
    rintro (h | h)
    · exact this.2 h
    · exact hdC w this.1 (hA₁C h)
  have hzz' : JoinedIn (σ ∪ A₁)ᶜ z z' := by
    have := joinedIn_of_mem_component (disc_diff_isOpen hσc)
      (connectedComponentIn_subset _ _ hzW) (y := z')
      (by rw [← connectedComponentIn_eq hzW]; exact hz'W)
    exact this.mono (hWK z)
  have hL₁ : HasLogOn (fun w => (w - z) / (w - 2)) (σ ∪ A₁) :=
    hasLogOn_div_of_joinedIn
      (hzz'.trans (hJ₂ z' (ball_subset_ball (min_le_right _ _) hz'B))).symm

  obtain ⟨F₁, hF₁, hFg₁⟩ := hL₁
  obtain ⟨F₂, hF₂, hFg₂⟩ := hL₂
  have hσpc : IsPreconnected σ := by
    obtain ⟨γ, -, hγ⟩ := hσ
    rw [← hγ]; exact (isConnected_range γ.continuous).isPreconnected
  have ha : expI' θ ∈ σ := arc_left_mem hσ
  set c := F₂ (expI' θ) - F₁ (expI' θ) with hcdef
  have hcσ : ∀ w ∈ σ, F₂ w - F₁ w = c := fun w hw =>
    HasLogOn.sub_eq_const hσpc (hF₂.mono subset_union_left) (hF₁.mono subset_union_left)
      (fun w hw => hFg₂ w (Or.inl hw)) (fun w hw => hFg₁ w (Or.inl hw)) hw ha
  have hc1 : exp c = 1 := by
    have h0 : (expI' θ - z) / (expI' θ - 2) ≠ 0 := by
      exact fun h => exp_ne_zero (F₁ (expI' θ)) ((hFg₁ _ (Or.inl ha)).trans h)
    rw [hcdef, exp_sub, hFg₂ _ (Or.inl ha), hFg₁ _ (Or.inl ha)]
    exact div_self h0
  set H : ℂ → ℂ := fun w => if w ∈ A₂ then F₂ w else F₁ w + c
  have hH₂ : EqOn H F₂ A₂ := fun w hw => by simp only [H, if_pos hw]
  have hH₁ : EqOn H (fun w => F₁ w + c) A₁ := by
    intro w hw
    by_cases hw₂ : w ∈ A₂
    · have hwσ : w ∈ σ := by
        have h' := hinter ⟨hw, hw₂⟩
        simp only [mem_insert_iff, mem_singleton_iff] at h'
        rcases h' with h | h
        · rw [h]; exact arc_left_mem hσ
        · rw [h]; exact arc_right_mem hσ
      simp only [H, if_pos hw₂]
      have := hcσ w hwσ
      linear_combination this
    · simp only [H, if_neg hw₂]
  have hlog : HasLogOn (fun w => (w - z) / (w - 2)) (A₁ ∪ A₂) := by
    refine ⟨H, ContinuousOn.union_of_isClosed
      (((hF₁.mono subset_union_right).add continuousOn_const).congr hH₁)
      ((hF₂.mono subset_union_right).congr hH₂) hA₁c hA₂c, ?_⟩
    rintro w (hw | hw)
    · rw [hH₁ hw, exp_add, hc1, mul_one, hFg₁ w (Or.inr hw)]
    · rw [hH₂ hw, hFg₂ w (Or.inr hw)]
  have hcirc : circle ⊆ A₁ ∪ A₂ := by
    intro w hw
    by_cases hwab : w ∈ ({expI' θ, expI' (θ + ℓ)} : Set ℂ)
    · left
      simp only [mem_insert_iff, mem_singleton_iff] at hwab
      rcases hwab with h | h
      · rw [h]; exact ⟨θ, ⟨le_rfl, by linarith⟩, rfl⟩
      · rw [h]; exact ⟨θ + ℓ, ⟨by linarith, le_rfl⟩, rfl⟩
    · rcases circle_diff_subset hℓ hℓ' ⟨hw, hwab⟩ with h | h
      · exact Or.inl (circleArcOpen'_subset _ _ h)
      · exact Or.inr (circleArcOpen'_subset _ _ h)
  exact not_hasLogOn_circle_div hzD (by norm_num) (hlog.mono hcirc)

theorem diff_subset_closure_component {σ : Set ℂ} {a b : ℂ} (hσ : IsArc σ a b)
    (haC : a ∈ circle) (hbC : b ∈ circle) (hσD : σ \ {a, b} ⊆ disc) {z y : ℂ}
    (hz : z ∈ disc \ σ) (hy : y ∈ disc \ σ) (hyz : y ∉ connectedComponentIn (disc \ σ) z) :
    σ \ {a, b} ⊆ closure (connectedComponentIn (disc \ σ) z) := by
  classical
  have hσc : IsClosed σ := (arc_isCompact hσ).isClosed
  obtain ⟨p, hinj, rfl⟩ := hσ
  set W := connectedComponentIn (disc \ range p) z with hW
  have hWo : IsOpen W := (disc_diff_isOpen hσc).connectedComponentIn
  rintro w ⟨⟨u, rfl⟩, hwab⟩
  by_contra hwW
  have hu0 : (u : ℝ) ≠ 0 := fun h => hwab (Or.inl (by
    rw [show u = 0 from Subtype.ext h, p.source]))
  have hu1 : (u : ℝ) ≠ 1 := fun h => hwab (Or.inr (by
    rw [show u = 1 from Subtype.ext h, p.target]; rfl))
  set t₀ : ℝ := (u : ℝ) with ht₀def
  have ht₀ : 0 < t₀ ∧ t₀ < 1 := ⟨lt_of_le_of_ne u.2.1 (Ne.symm hu0), lt_of_le_of_ne u.2.2 hu1⟩
  have hO : IsOpen (p.extend ⁻¹' (closure W)ᶜ) :=
    isClosed_closure.isOpen_compl.preimage p.continuous_extend
  have ht₀O : t₀ ∈ p.extend ⁻¹' (closure W)ᶜ := by
    show p.extend u ∉ closure W
    rw [Path.extend_extends']; exact hwW
  obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 hO t₀ ht₀O
  set δ' := min δ (min t₀ (1 - t₀)) / 2 with hδ'def
  have hm : 0 < min δ (min t₀ (1 - t₀)) := lt_min hδ (lt_min ht₀.1 (by linarith))
  have hδ'0 : 0 < δ' := by positivity
  have hδ'δ : δ' < δ := by have := min_le_left δ (min t₀ (1 - t₀)); linarith
  have hδ't : δ' < t₀ := by
    have := min_le_right δ (min t₀ (1 - t₀)); have := min_le_left t₀ (1 - t₀); linarith
  have hδ't' : δ' < 1 - t₀ := by
    have := min_le_right δ (min t₀ (1 - t₀)); have := min_le_right t₀ (1 - t₀); linarith
  set β₁ := p.extend '' Icc 0 (t₀ - δ')
  set β₂ := p.extend '' Icc (t₀ + δ') 1
  have hinjE : InjOn p.extend (Icc 0 1) := fun x hx y hy hxy => by
    rw [Path.extend_apply _ hx, Path.extend_apply _ hy] at hxy
    exact congrArg Subtype.val (hinj hxy)
  have hsub₁ : Icc 0 (t₀ - δ') ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl (by linarith)
  have hsub₂ : Icc (t₀ + δ') 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc (by linarith) le_rfl
  have hl₁ := admitsLogs_image_Icc p.continuous_extend.continuousOn (hinjE.mono hsub₁)
  have hl₂ := admitsLogs_image_Icc p.continuous_extend.continuousOn (hinjE.mono hsub₂)
  have hc₁ : IsCompact β₁ := isCompact_Icc.image p.continuous_extend
  have hc₂ : IsCompact β₂ := isCompact_Icc.image p.continuous_extend
  have ha : a ∈ β₁ := ⟨0, ⟨le_rfl, by linarith⟩, p.extend_zero⟩
  have hb : b ∈ β₂ := ⟨1, ⟨by linarith, le_rfl⟩, p.extend_one⟩
  have hβσ : ∀ s ∈ Icc (0 : ℝ) 1, p.extend s ∈ range p := fun s hs =>
    ⟨⟨s, hs⟩, (Path.extend_apply _ hs).symm⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h₁D : β₁ \ {a} ⊆ disc := by
    rintro _ ⟨⟨s, hs, rfl⟩, hsa⟩
    refine hσD ⟨hβσ s (hsub₁ hs), ?_⟩
    rintro (h | h)
    · exact hsa h
    · have := hinjE (hsub₁ hs) h11 (h.trans p.extend_one.symm)
      linarith [hs.2]
  have h₂D : β₂ \ {b} ⊆ disc := by
    rintro _ ⟨⟨s, hs, rfl⟩, hsb⟩
    refine hσD ⟨hβσ s (hsub₂ hs), ?_⟩
    rintro (h | h)
    · have := hinjE (hsub₂ hs) h01 (h.trans p.extend_zero.symm)
      linarith [hs.1]
    · exact hsb h
  have h₁₂ : Disjoint β₁ β₂ := by
    rw [disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', hss'⟩
    have := hinjE (hsub₂ hs') (hsub₁ hs) hss'
    linarith [hs.2, hs'.1]
  have hβ : β₁ ∪ β₂ ⊆ range p := by
    rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact hβσ s (hsub₁ hs)
    · exact hβσ s (hsub₂ hs)
  have hpre := isPreconnected_disc_diff hc₁ hc₂ hl₁ hl₂ ha hb haC hbC h₁D h₂D h₁₂
  have hsubW := hpre.subset_of_closure_inter_subset hWo
    ⟨z, ⟨hz.1, fun h => hz.2 (hβ h)⟩, mem_connectedComponentIn hz⟩ ?_
  · exact hyz (hsubW ⟨hy.1, fun h => hy.2 (hβ h)⟩)
  rintro x ⟨hxcl, hxD, hxβ⟩
  by_cases hxσ : x ∈ range p
  · exfalso
    obtain ⟨v, rfl⟩ := hxσ
    have hxe : p.extend v = p v := Path.extend_extends' _ _
    rcases le_or_gt (v : ℝ) (t₀ - δ') with h | h
    · exact hxβ (Or.inl ⟨v, ⟨v.2.1, h⟩, hxe⟩)
    rcases le_or_gt (t₀ + δ') v with h' | h'
    · exact hxβ (Or.inr ⟨v, ⟨h', v.2.2⟩, hxe⟩)
    have hv : (v : ℝ) ∈ ball t₀ δ := by
      rw [Real.ball_eq_Ioo]; constructor <;> linarith
    exact hδO hv (hxe.symm ▸ hxcl)
  · exact mem_component_of_mem_closure hσc hxcl ⟨hxD, hxσ⟩

theorem frontier_component_eq {σ A Ao Bo : Set ℂ} (hσc : IsClosed σ) {z₀ z₂ : ℂ}
    (h₀ : ∀ p ∈ Ao, ∃ r > 0, ball p r ∩ disc ⊆ connectedComponentIn (disc \ σ) z₀)
    (h₂ : ∀ p ∈ Bo, ∃ r > 0, ball p r ∩ disc ⊆ connectedComponentIn (disc \ σ) z₂)
    (hdisj : Disjoint (connectedComponentIn (disc \ σ) z₀) (connectedComponentIn (disc \ σ) z₂))
    (hcirc : circle ⊆ A ∪ Bo) (hAC : A ⊆ circle) (hAoC : Ao ⊆ circle) (hAcl : A ⊆ closure Ao)
    (hσcl : σ ⊆ closure (connectedComponentIn (disc \ σ) z₀)) :
    frontier (connectedComponentIn (disc \ σ) z₀) = σ ∪ A := by
  set V := connectedComponentIn (disc \ σ) z₀
  have hVD : V ⊆ disc \ σ := connectedComponentIn_subset _ _
  have hdC : ∀ w, w ∈ disc → w ∉ circle := fun w h1 h2 => by
    have h1' : ‖w‖ < 1 := mem_ball_zero_iff.1 h1
    have h2' : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 h2
    linarith
  rw [(disc_diff_isOpen hσc).connectedComponentIn.frontier_eq]
  ext x
  constructor
  · rintro ⟨hxcl, hxV⟩
    by_cases hxσ : x ∈ σ
    · exact Or.inl hxσ
    have hxB : x ∈ closedBall (0 : ℂ) 1 := by
      rw [← closure_ball (0 : ℂ) one_ne_zero]
      exact closure_mono (fun w hw => (hVD hw).1) hxcl
    rcases (mem_closedBall_zero_iff.1 hxB).lt_or_eq with h | h
    · exact absurd (mem_component_of_mem_closure hσc hxcl ⟨mem_ball_zero_iff.2 h, hxσ⟩) hxV
    rcases hcirc (mem_sphere_zero_iff_norm.2 h) with hxA | hxB'
    · exact Or.inr hxA
    obtain ⟨r, hr, hsub⟩ := h₂ x hxB'
    obtain ⟨y, hy, hyV⟩ := mem_closure_iff.1 hxcl _ isOpen_ball (mem_ball_self hr)
    exact absurd (hsub ⟨hy, (hVD hyV).1⟩) (disjoint_left.1 hdisj hyV)
  · have hAocl : Ao ⊆ closure V := fun p hp => by
      obtain ⟨r, hr, hsub⟩ := h₀ p hp
      exact closure_mono hsub (mem_closure_ball_inter_disc (hAoC hp) hr)
    rintro (hx | hx)
    · exact ⟨hσcl hx, fun h => (hVD h).2 hx⟩
    · refine ⟨closure_minimal hAocl isClosed_closure (hAcl hx), fun h => ?_⟩
      exact hdC x (hVD h).1 (hAC hx)

theorem crosscut_theorem' {σ : Set ℂ} {θ ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2 * π)
    (hσ : IsArc σ (expI' θ) (expI' (θ + ℓ))) (hσD : σ \ {expI' θ, expI' (θ + ℓ)} ⊆ disc) :
    ∃ z₁ ∈ disc \ σ, ∃ z₂ ∈ disc \ σ,
      Disjoint (connectedComponentIn (disc \ σ) z₁) (connectedComponentIn (disc \ σ) z₂) ∧
      (∀ z ∈ disc \ σ, connectedComponentIn (disc \ σ) z = connectedComponentIn (disc \ σ) z₁ ∨
        connectedComponentIn (disc \ σ) z = connectedComponentIn (disc \ σ) z₂) ∧
      frontier (connectedComponentIn (disc \ σ) z₁) = σ ∪ circleArc' θ ℓ ∧
      frontier (connectedComponentIn (disc \ σ) z₂) = σ ∪ circleArc' (θ + ℓ) (2 * π - ℓ) := by
  have hσc : IsClosed σ := (arc_isCompact hσ).isClosed
  have hℓ₂ : 0 < 2 * π - ℓ := by linarith
  have haC := expI'_mem_circle θ
  have hbC := expI'_mem_circle (θ + ℓ)
  have hend : θ + ℓ + (2 * π - ℓ) = θ + 2 * π := by ring
  obtain ⟨hd₁, hd₂⟩ := disjoint_arcOpen hℓ hℓ' hσD
  obtain ⟨z₁, hz₁, h₁⟩ := exists_component_near_arc hσc hℓ hd₁
  obtain ⟨z₂, hz₂, h₂⟩ := exists_component_near_arc hσc hℓ₂ hd₂
  have hne := not_mem_component_of_sides hℓ hℓ' hσ hσD hz₁ hz₂ h₁ h₂
  have hdisj := component_disjoint hz₂ hne
  have hne' : z₁ ∉ connectedComponentIn (disc \ σ) z₂ := fun h =>
    disjoint_left.1 hdisj (mem_connectedComponentIn hz₁) h
  have hcirc := circle_diff_subset (θ := θ) hℓ hℓ'

  have hAcl : ∀ {θ' ℓ' : ℝ} {z₀ : ℂ}, 0 < ℓ' →
      (∀ p ∈ circleArcOpen' θ' ℓ', ∃ r > 0,
        ball p r ∩ disc ⊆ connectedComponentIn (disc \ σ) z₀) →
      circleArc' θ' ℓ' ⊆ closure (connectedComponentIn (disc \ σ) z₀) := by
    intro θ' ℓ' z₀ hl h p hp
    refine closure_minimal (fun q hq => ?_) isClosed_closure (circleArc'_subset_closure hl hp)
    obtain ⟨r, hr, hsub⟩ := h q hq
    exact closure_mono hsub (mem_closure_ball_inter_disc
      ((circleArcOpen'_subset _ _).trans (circleArc'_subset_circle _ _) hq) hr)
  have hab₁ : ({expI' θ, expI' (θ + ℓ)} : Set ℂ) ⊆ circleArc' θ ℓ := by
    rintro _ (rfl | rfl)
    · exact ⟨θ, ⟨le_rfl, by linarith⟩, rfl⟩
    · exact ⟨θ + ℓ, ⟨by linarith, le_rfl⟩, rfl⟩
  have hab₂ : ({expI' θ, expI' (θ + ℓ)} : Set ℂ) ⊆ circleArc' (θ + ℓ) (2 * π - ℓ) := by
    rintro _ (rfl | rfl)
    · exact ⟨θ + 2 * π, ⟨by linarith, by linarith⟩, expI'_add_two_pi θ⟩
    · exact ⟨θ + ℓ, ⟨le_rfl, by linarith⟩, rfl⟩
  have hσcl : ∀ {z₀ y : ℂ} (A : Set ℂ), z₀ ∈ disc \ σ → y ∈ disc \ σ →
      y ∉ connectedComponentIn (disc \ σ) z₀ → ({expI' θ, expI' (θ + ℓ)} : Set ℂ) ⊆ A →
      A ⊆ closure (connectedComponentIn (disc \ σ) z₀) →
      σ ⊆ closure (connectedComponentIn (disc \ σ) z₀) := by
    intro z₀ y A hz₀ hy hyz habA hA w hw
    by_cases hwab : w ∈ ({expI' θ, expI' (θ + ℓ)} : Set ℂ)
    · exact hA (habA hwab)
    · exact diff_subset_closure_component hσ haC hbC hσD hz₀ hy hyz ⟨hw, hwab⟩
  refine ⟨z₁, hz₁, z₂, hz₂, hdisj, fun z hz => ?_, ?_, ?_⟩
  · obtain ⟨p, hpcl, hpC, hpab⟩ := closure_component_meets_circle hσ haC hbC hσD hz
    rcases hcirc ⟨hpC, hpab⟩ with hp | hp
    · obtain ⟨r, hr, hsub⟩ := h₁ p hp
      exact Or.inl (component_eq_of_mem_closure hpcl hr hsub)
    · obtain ⟨r, hr, hsub⟩ := h₂ p hp
      exact Or.inr (component_eq_of_mem_closure hpcl hr hsub)
  · refine frontier_component_eq hσc h₁ h₂ hdisj ?_ (circleArc'_subset_circle _ _)
      ((circleArcOpen'_subset _ _).trans (circleArc'_subset_circle _ _))
      (circleArc'_subset_closure hℓ)
      (hσcl _ hz₁ hz₂ hne hab₁ (hAcl hℓ h₁))
    intro w hw
    by_cases hwab : w ∈ ({expI' θ, expI' (θ + ℓ)} : Set ℂ)
    · exact Or.inl (hab₁ hwab)
    · rcases hcirc ⟨hw, hwab⟩ with h | h
      · exact Or.inl (circleArcOpen'_subset _ _ h)
      · exact Or.inr h
  · refine frontier_component_eq hσc h₂ h₁ hdisj.symm ?_ (circleArc'_subset_circle _ _)
      ((circleArcOpen'_subset _ _).trans (circleArc'_subset_circle _ _))
      (circleArc'_subset_closure hℓ₂)
      (hσcl _ hz₂ hz₁ hne' hab₂ (hAcl hℓ₂ h₂))
    intro w hw
    by_cases hwab : w ∈ ({expI' θ, expI' (θ + ℓ)} : Set ℂ)
    · exact Or.inl (hab₂ hwab)
    · rcases hcirc ⟨hw, hwab⟩ with h | h
      · exact Or.inr h
      · exact Or.inl (circleArcOpen'_subset _ _ h)

end Crosscut

end JordanCrosscut

end TJK
end

/- Module TJK.Plane.Basic -/
section
namespace TJK

open _root_.Set Filter Topology Metric Function

section Arcs

variable {E : Type*} [TopologicalSpace E] {E' : Type*} [TopologicalSpace E']

theorem IsArc.isCompact {γ : Set E} {a b : E} (h : IsArc γ a b) : IsCompact γ := by
  obtain ⟨q, -, rfl⟩ := h
  exact isCompact_range q.continuous

theorem IsArcAt.subset {Ω : Set E} {x : E} {γ : Set E} (h : IsArcAt Ω x γ) : γ ⊆ insert x Ω :=
  fun z hz => by
    obtain ⟨b, -, hΩ⟩ := h
    by_cases hzx : z = x
    · exact Or.inl hzx
    · exact Or.inr (hΩ ⟨hz, hzx⟩)

end Arcs

section PathArc

variable {E : Type*} [TopologicalSpace E] [T2Space E]

end PathArc

section Cluster

variable {E : Type*} [TopologicalSpace E] [T2Space E] {Y : Type*} [TopologicalSpace Y]
  {Ω : Set E} {x : E} {γ : Set E}

end Cluster

section Transfer

variable {E : Type*} [TopologicalSpace E] [T2Space E] {E' : Type*} [TopologicalSpace E']
  [T2Space E']

omit [T2Space E] [T2Space E'] in

theorem Path.exists_map_of_injOn {a b : E} (q : Path a b) (hq : Injective q) {ψ : E → E'}
    (hc : ContinuousOn ψ (range q)) (hi : InjOn ψ (range q)) :
    ∃ q' : Path (ψ a) (ψ b), Injective q' ∧ range q' = ψ '' range q ∧
      q'.extend = ψ ∘ q.extend := by
  refine ⟨⟨⟨ψ ∘ q, hc.comp_continuous q.continuous fun t => mem_range_self t⟩, by simp, by simp⟩,
    fun s t hst => hq (hi (mem_range_self s) (mem_range_self t) hst), ?_, ?_⟩
  · ext z; simp [range_comp]
  · funext t
    simp only [Path.extend, comp_apply]
    rfl

omit [T2Space E] [T2Space E'] in
theorem IsArc.image {γ : Set E} {a b : E} (h : IsArc γ a b) {ψ : E → E'} (hc : ContinuousOn ψ γ)
    (hi : InjOn ψ γ) : IsArc (ψ '' γ) (ψ a) (ψ b) := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨q', hq', hr, -⟩ := Path.exists_map_of_injOn q hq hc hi
  exact ⟨q', hq', hr⟩

omit [T2Space E] [T2Space E'] in
theorem IsArcAt.image {Ω : Set E} {Ω' : Set E'} {x : E} {γ : Set E} (h : IsArcAt Ω x γ)
    {ψ : E → E'} (hc : ContinuousOn ψ γ) (hi : InjOn ψ γ) (hΩ : MapsTo ψ Ω Ω') :
    IsArcAt Ω' (ψ x) (ψ '' γ) := by
  obtain ⟨b, hb, hγΩ⟩ := h
  refine ⟨ψ b, hb.image hc hi, ?_⟩
  rintro _ ⟨⟨z, hz, rfl⟩, hzx⟩
  exact hΩ (hγΩ ⟨hz, fun h => hzx (by rw [mem_singleton_iff] at h ⊢; rw [h])⟩)

namespace IsChart

omit [T2Space E] [T2Space E']

variable {e : PartialHomeomorph E E'} {Ω B : Set E} {Ω' B' : Set E'}

end IsChart

variable {e : PartialHomeomorph E E'} {Ω B : Set E} {Ω' B' : Set E'}

end Transfer

section Charts

open Complex

open scoped Real

end Charts

section StripExp

open Complex

open scoped Real

end StripExp

section DiscGeometry

open Complex MeasureTheory

open scoped Real

noncomputable def expI (t : ℝ) : ℂ := Complex.exp (t * I)

theorem norm_expI (t : ℝ) : ‖expI t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

theorem expI_mem_circle (t : ℝ) : expI t ∈ circle := mem_sphere_zero_iff_norm.2 (norm_expI t)

theorem expI_add (s t : ℝ) : expI (s + t) = expI s * expI t := by
  rw [expI, expI, expI, ← Complex.exp_add]; push_cast; ring_nf

theorem expI_add_int_mul (t : ℝ) (k : ℤ) : expI (t + k * (2 * π)) = expI t := by
  have : expI (k * (2 * π)) = 1 := by
    rw [expI, show ((k * (2 * π) : ℝ) : ℂ) * I = k * (2 * π * I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  rw [expI_add, this, mul_one]

theorem expI_arg {x : ℂ} (hx : ‖x‖ = 1) : expI (arg x) = x := by
  have := Complex.norm_mul_exp_arg_mul_I x
  rwa [hx, ofReal_one, one_mul] at this

def circleArc (θ ℓ : ℝ) : Set ℂ := expI '' Icc θ (θ + ℓ)

theorem circleArc_subset_circle (θ ℓ : ℝ) : circleArc θ ℓ ⊆ circle := by
  rintro _ ⟨t, -, rfl⟩; exact expI_mem_circle t

theorem left_mem_circleArc {θ ℓ : ℝ} (hℓ : 0 ≤ ℓ) : expI θ ∈ circleArc θ ℓ :=
  ⟨θ, ⟨le_rfl, by linarith⟩, rfl⟩

theorem right_mem_circleArc {θ ℓ : ℝ} (hℓ : 0 ≤ ℓ) : expI (θ + ℓ) ∈ circleArc θ ℓ :=
  ⟨θ + ℓ, ⟨by linarith, le_rfl⟩, rfl⟩

end DiscGeometry

section Crosscut

open scoped Real

theorem crosscut_theorem {σ : Set ℂ} {θ ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2 * π)
    (hσ : IsArc σ (expI θ) (expI (θ + ℓ))) (hσD : σ \ {expI θ, expI (θ + ℓ)} ⊆ disc) :
    ∃ z₁ ∈ disc \ σ, ∃ z₂ ∈ disc \ σ,
      Disjoint (connectedComponentIn (disc \ σ) z₁) (connectedComponentIn (disc \ σ) z₂) ∧
      (∀ z ∈ disc \ σ, connectedComponentIn (disc \ σ) z = connectedComponentIn (disc \ σ) z₁ ∨
        connectedComponentIn (disc \ σ) z = connectedComponentIn (disc \ σ) z₂) ∧
      frontier (connectedComponentIn (disc \ σ) z₁) = σ ∪ circleArc θ ℓ ∧
      frontier (connectedComponentIn (disc \ σ) z₂) = σ ∪ circleArc (θ + ℓ) (2 * π - ℓ) :=
  JordanCrosscut.crosscut_theorem' hℓ hℓ' hσ hσD

theorem closure_inter_circle_of_frontier {σ U : Set ℂ} {θ ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hσD : σ \ {expI θ, expI (θ + ℓ)} ⊆ disc) (hU : U ⊆ disc)
    (hfr : frontier U = σ ∪ circleArc θ ℓ) :
    closure U ∩ circle = circleArc θ ℓ ∧ σ ⊆ closure U := by
  have hcl : closure U = interior U ∪ frontier U := by
    rw [frontier, union_sdiff_cancel interior_subset_closure]
  have hdc : Disjoint disc circle := disjoint_left.2 fun z h1 h2 => by
    have h1' : ‖z‖ < 1 := mem_ball_zero_iff.1 h1
    have h2' : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 h2
    linarith
  refine ⟨?_, fun z hz => hcl ▸ Or.inr (hfr ▸ Or.inl hz)⟩
  ext z
  constructor
  · rintro ⟨hz, hzC⟩
    rw [hcl] at hz
    rcases hz with hz | hz
    · exact absurd hzC (disjoint_left.1 hdc (hU (interior_subset hz)))
    · rw [hfr] at hz
      rcases hz with hz | hz
      · by_cases hab : z = expI θ ∨ z = expI (θ + ℓ)
        · rcases hab with rfl | rfl
          · exact left_mem_circleArc hℓ
          · exact right_mem_circleArc hℓ
        · push Not at hab
          exact absurd hzC (disjoint_left.1 hdc (hσD ⟨hz, by simp [hab.1, hab.2]⟩))
      · exact hz
  · intro hz
    exact ⟨hcl ▸ Or.inr (hfr ▸ Or.inr hz), circleArc_subset_circle θ ℓ hz⟩

end Crosscut

end TJK
end

/- Module TJK.Plane.Crosscut -/
section
namespace TJK

open _root_.Set Filter Topology Metric Function Complex

open scoped Real

section ArcInterior

variable {E : Type*} [TopologicalSpace E]

end ArcInterior

theorem expI_eq_expI_iff {s t : ℝ} : expI s = expI t ↔ ∃ k : ℤ, s = t + k * (2 * π) := by
  rw [expI, expI, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have := congrArg Complex.im hk
    simp at this
    linarith
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩

theorem int_eq_zero_of_mul_two_pi_mem {k : ℤ} (h1 : -(2 * π) < k * (2 * π))
    (h2 : k * (2 * π) < 2 * π) : k = 0 := by
  have hp := Real.two_pi_pos
  have a1 : (k : ℝ) < 1 := by nlinarith
  have a2 : (-1 : ℝ) < k := by nlinarith
  have b1 : k < 1 := by exact_mod_cast a1
  have b2 : -1 < k := by exact_mod_cast a2
  omega

theorem expI_injOn_Ico (c : ℝ) : InjOn expI (Ico c (c + 2 * π)) := by
  intro s hs t ht hst
  obtain ⟨k, hk⟩ := expI_eq_expI_iff.1 hst
  have : k = 0 := int_eq_zero_of_mul_two_pi_mem (by linarith [hs.1, ht.2]) (by linarith [hs.2, ht.1])
  rw [hk, this]; simp

theorem crosscut_components {σ : Set ℂ} {θ ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2 * π)
    (hσ : IsArc σ (expI θ) (expI (θ + ℓ))) (hσD : σ \ {expI θ, expI (θ + ℓ)} ⊆ disc) :
    ∃ U V : Set ℂ, IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧ Disjoint U V ∧
      disc \ σ = U ∪ V ∧ closure U ∩ circle = circleArc θ ℓ ∧
      closure V ∩ circle = circleArc (θ + ℓ) (2 * π - ℓ) ∧ σ ⊆ closure U ∧ σ ⊆ closure V := by
  obtain ⟨z₁, hz₁, z₂, hz₂, hdisj, hcov, hfr₁, hfr₂⟩ := crosscut_theorem hℓ hℓ' hσ hσD
  have ho : IsOpen (disc \ σ) := isOpen_ball.sdiff hσ.isCompact.isClosed
  have hsub : ∀ z, connectedComponentIn (disc \ σ) z ⊆ disc := fun z =>
    (connectedComponentIn_subset _ _).trans sdiff_subset
  obtain ⟨h1, h1'⟩ := closure_inter_circle_of_frontier hℓ.le hσD (hsub z₁) hfr₁
  have hσD' : σ \ {expI (θ + ℓ), expI (θ + ℓ + (2 * π - ℓ))} ⊆ disc := by
    have : expI (θ + ℓ + (2 * π - ℓ)) = expI θ := by
      rw [show θ + ℓ + (2 * π - ℓ) = θ + ((1 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
        expI_add_int_mul]
    rw [this, pair_comm]; exact hσD
  obtain ⟨h2, h2'⟩ := closure_inter_circle_of_frontier (by linarith) hσD' (hsub z₂) hfr₂
  refine ⟨_, _, ho.connectedComponentIn, ho.connectedComponentIn,
    isConnected_connectedComponentIn_iff.2 hz₁, isConnected_connectedComponentIn_iff.2 hz₂, hdisj,
    ?_, h1, h2, h1', h2'⟩
  ext z
  constructor
  · intro hz
    rcases hcov z hz with h | h
    · exact Or.inl (h ▸ mem_connectedComponentIn hz)
    · exact Or.inr (h ▸ mem_connectedComponentIn hz)
  · rintro (h | h) <;> exact connectedComponentIn_subset _ _ h

end TJK
end

/- Module AnnularSeparation -/
section
namespace OMA.S_mo_128912.Geometry

open Set Metric TJK

open scoped Convex

theorem crosscut_meets_opposite_boundary_traces {θ ℓ : ℝ} (hℓ : 0 < ℓ)
    (hℓ' : ℓ < 2 * Real.pi)
    (δ : Path (expI θ) (expI (θ + ℓ)))
    (hδ : range δ \ {expI θ, expI (θ+ℓ)} ⊆ disc)
    {K : Set ℂ} (hK : IsPreconnected K) (hKD : K ⊆ disc) {p q : ℂ}
    (hp : p ∈ closure K) (hq : q ∈ closure K) (hpC : p ∈ circle) (hqC : q ∈ circle)
    (hpopp : p ∉ circleArc (θ+ℓ) (2*Real.pi-ℓ)) (hqopp : q ∉ circleArc θ ℓ) :
    (K ∩ range δ).Nonempty := by
  classical
  have hne : expI θ ≠ expI (θ+ℓ) := by
    intro e
    have h := expI_injOn_Ico θ
      (show θ ∈ Ico θ (θ + 2*Real.pi) from ⟨le_rfl, by linarith [Real.pi_pos]⟩)
      (show θ+ℓ ∈ Ico θ (θ + 2*Real.pi) from ⟨by linarith, by linarith⟩) e
    linarith
  obtain ⟨σ, hs, harc⟩ := TJK.exists_arc_in_path' δ hne
  have hsD : σ \ {expI θ, expI (θ+ℓ)} ⊆ disc := fun _ h => hδ ⟨hs h.1, h.2⟩
  obtain ⟨U, V, hU, hV, _, _, hd, huv, hUc, hVc, _, _⟩ :=
    TJK.crosscut_components hℓ hℓ' harc hsD
  by_contra hmiss
  have hcov : K ⊆ U ∪ V := by
    rw [← huv]
    exact fun z hz => ⟨hKD hz, fun hσ => hmiss ⟨z, hz, hs hσ⟩⟩
  rcases hK.subset_or_subset hU hV hd hcov with hleft | hright
  · apply hqopp
    rw [← hUc]
    exact ⟨closure_mono hleft hq, hqC⟩
  · apply hpopp
    rw [← hVc]
    exact ⟨closure_mono hright hp, hpC⟩

end OMA.S_mo_128912.Geometry
end

/- Module ArmClipping -/
section
namespace OMA.S_mo_128912.Geometry

open Set Metric

open scoped unitInterval

theorem clip_continuous_levels (g : unitInterval → ℝ) (hg : Continuous g)
    {r R : ℝ} (hr : g 0 ≤ r) (hgap : r < R) (hR : R ≤ g 1) :
    ∃ a b : unitInterval, a < b ∧ g a = r ∧ g b = R ∧
      ∀ t ∈ Icc a b, r ≤ g t ∧ g t ≤ R := by
  let T := {t : unitInterval | g t = R}
  have hT : IsCompact T := (isClosed_eq hg continuous_const).isCompact
  have hnT : T.Nonempty := by
    obtain ⟨z, hz⟩ := intermediate_value_univ (0 : unitInterval) 1 hg
      (show R ∈ Icc (g 0) (g 1) from ⟨hr.trans hgap.le, hR⟩)
    exact ⟨z, hz⟩
  obtain ⟨b, hbT, hfirst⟩ := hT.exists_isLeast hnT
  change g b = R at hbT
  let U := Icc (0 : unitInterval) b ∩ {t | g t = r}
  have hU : IsCompact U := isCompact_Icc.inter_right (isClosed_eq hg continuous_const)
  have hnU : U.Nonempty := by
    have hm : r ∈ Icc (g 0) (g b) := ⟨hr, hbT ▸ hgap.le⟩
    obtain ⟨a, ha, he⟩ := intermediate_value_Icc (show (0 : unitInterval) ≤ b from bot_le)
      hg.continuousOn hm
    exact ⟨a, ha, he⟩
  obtain ⟨a, ha, hlast⟩ := hU.exists_isGreatest hnU
  obtain ⟨haI, har⟩ := ha
  have hab : a < b := haI.2.lt_of_ne (fun h => by subst a; change g b = r at har; linarith)
  refine ⟨a, b, hab, har, hbT, ?_⟩
  intro t ht
  constructor
  · by_contra! hlt
    have hm : r ∈ Icc (g t) (g b) := ⟨hlt.le, hbT ▸ hgap.le⟩
    obtain ⟨z, hz, hez⟩ := intermediate_value_Icc ht.2 hg.continuousOn hm
    have hza := hlast (show z ∈ U from ⟨⟨bot_le, hz.2⟩, hez⟩)
    have hta : t = a := le_antisymm (hz.1.trans hza) ht.1
    rw [hta] at hlt
    change g a = r at har
    linarith
  · by_contra! hgt
    have hm : R ∈ Icc (g 0) (g t) := ⟨hr.trans hgap.le, hgt.le⟩
    obtain ⟨z, hz, hez⟩ := intermediate_value_Icc (show (0 : unitInterval) ≤ t from bot_le)
      hg.continuousOn hm
    have hbz := hfirst (show z ∈ T from hez)
    have htb : t = b := le_antisymm ht.2 (hbz.trans hz.2)
    rw [htb, hbT] at hgt
    exact lt_irrefl _ hgt

end OMA.S_mo_128912.Geometry
end

/- Module CoinCounts -/
section
namespace OMA.S_mo_128912.Geometry

open MeasureTheory ProbabilityTheory Set Function

open scoped ENNReal NNReal BigOperators

def retained (F : Finset Label) (b : Coins) : Finset Label := F.filter (fun i => b i = true)

private theorem retained_eq_pattern (F J : Finset Label) (hJ : J ⊆ F) :
    {b | retained F b = J} = {b | ∀ i ∈ F, b i = decide (i ∈ J)} := by
  classical
  ext b
  constructor
  · intro h i hi
    have hset : retained F b = J := h
    have he : b i = true ↔ i ∈ J := by rw [← hset]; simp [retained, hi]
    cases hb : b i <;> by_cases hj : i ∈ J <;> simp_all
  · intro h
    apply Finset.ext
    intro i
    by_cases hi : i ∈ F
    · simp [retained, hi, h i hi]
    · have hj : i ∉ J := fun hm => hi (hJ hm)
      simp [retained, hi, hj]

theorem retained_set_probability (F J : Finset Label) (hJ : J ⊆ F) :
    fairBits {b | retained F b = J} = (2 : ℝ≥0∞)⁻¹ ^ F.card := by
  rw [retained_eq_pattern F J hJ]
  exact prescribed_retention_probability F _

theorem retained_card_probability (F : Finset Label) (k : ℕ) :
    fairBits {b | (retained F b).card = k} = (F.card.choose k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ F.card := by
  classical
  let T := F.powersetCard k
  have hsets : {b | (retained F b).card = k} = ⋃ J : T, {b | retained F b = J.val} := by
    ext b
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro h
      exact ⟨⟨retained F b, Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, h⟩⟩, rfl⟩
    · rintro ⟨J, h⟩
      rw [h]
      exact (Finset.mem_powersetCard.mp J.property).2
  have hm (J : T) : MeasurableSet {b | retained F b = J.val} := by
    rw [retained_eq_pattern F J.val (Finset.mem_powersetCard.mp J.property).1]
    exact .pi F.countable_toSet (fun i _ => measurableSet_singleton (decide (i ∈ J.val)))
  have hdis : Pairwise (Disjoint on fun J : T => {b | retained F b = J.val}) := by
    intro i j hij
    exact Set.disjoint_left.mpr (fun _ hi hj => hij (Subtype.ext (hi.symm.trans hj)))
  rw [hsets, measure_iUnion hdis hm, tsum_fintype]
  have each (J : T) := retained_set_probability F J.val (Finset.mem_powersetCard.mp J.property).1
  simp only [each, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_coe]
  rw [Finset.card_powersetCard]

theorem split_count_mass (lam : ℝ≥0) (r b : ℕ) :
    poissonMeasure lam {r+b} * ((r+b).choose r : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹^(r+b) =
      poissonMeasure (lam/2) {r} * poissonMeasure (lam/2) {b} := by
  have hrb : ((r+b).choose r : ℝ) * (r.factorial : ℝ) * (b.factorial : ℝ) =
      (r+b).factorial := by
        rw [Nat.choose_symm_add]
        exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial r b
  have hpow : Real.exp (-(lam : ℝ) / 2) * Real.exp (-(lam : ℝ) / 2) =
      Real.exp (-(lam : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  rw [poissonMeasure_singleton, poissonMeasure_singleton, poissonMeasure_singleton]
  have hzero : 0 ≤ (2 : ℝ)⁻¹ := by norm_num
  have hcoef : ENNReal.ofReal ((2 : ℝ)⁻¹^(r+b)) = (2 : ℝ≥0∞)⁻¹^(r+b) := by
    rw [ENNReal.ofReal_pow hzero, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [← hcoef, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  rw [← hrb, ← hpow, pow_add, pow_add, div_pow, div_pow]
  have hc : (0 : ℝ) < (r+b).choose r := by exact_mod_cast Nat.choose_pos (Nat.le_add_right r b)
  have hrf : (0 : ℝ) < r.factorial := by positivity
  have hbf : (0 : ℝ) < b.factorial := by positivity
  rw [neg_div] at *
  field_simp [div_pow]
  simp only [one_div, inv_pow]
  field_simp

end OMA.S_mo_128912.Geometry
end

/- Module RetainedMarks -/
section
namespace OMA.S_mo_128912.Geometry

open MeasureTheory ProbabilityTheory Set Function

theorem iid_injective_precomp {I J X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (e : I → J) (he : Injective e) :
    MeasurePreserving (fun f : J → X => fun i => f (e i))
      (Measure.infinitePi fun _ : J => μ) (Measure.infinitePi fun _ : I => μ) := by
  let M := Measure.infinitePi fun _ : J => μ
  have hind : iIndepFun (fun i (f : J → X) => f i) M := by
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i)).2
    change M.map id = _
    rw [Measure.map_id]
    unfold M
    congr 1
    funext i
    exact (Measure.infinitePi_map_eval (fun _ : J => μ) i).symm
  have hsub := iIndepFun.precomp he hind
  refine ⟨by fun_prop, ?_⟩
  have h := hsub.map_fun_eq_infinitePi_map (fun i => measurable_pi_apply (e i))
  change (M.map (fun f i => f (e i))) = _ at h
  rw [h]
  congr 1
  funext i
  exact Measure.infinitePi_map_eval (fun _ : J => μ) (e i)

end OMA.S_mo_128912.Geometry
end

/- Module CellThinning -/
section
namespace OMA.S_mo_128912.Geometry

open MeasureTheory ProbabilityTheory Set Function

open scoped ENNReal NNReal BigOperators

abbrev BitStream := ℕ → Bool

noncomputable abbrev bitLaw : Measure BitStream :=
  Measure.infinitePi fun _ : ℕ => uniformOn (Set.univ : Set Bool)

noncomputable abbrev markLaw : Measure (ℕ → Mark) :=
  Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval).prod volume

def localBits (z : Cell) (b : Coins) (j : ℕ) : Bool := b (z,j)

theorem localBits_law (z : Cell) : MeasurePreserving (localBits z) fairBits bitLaw :=
  iid_injective_precomp _ (fun j => (z,j)) (fun _ _ h => congrArg Prod.snd h)

def selectedIndices (n : ℕ) (b : BitStream) : Finset ℕ :=
  (Finset.range n).filter fun i => b i = true

theorem measurable_selectedIndices : Measurable fun p : ℕ × BitStream => selectedIndices p.1 p.2 := by
  apply measurable_from_prod_countable_right
  intro n
  apply measurable_finset_iff.mpr
  intro j
  by_cases hj : j < n
  · simpa [selectedIndices, hj] using
      ((measurable_pi_apply (X := fun _ : ℕ => Bool) j).eq (measurable_const (a := true)))
  · simp [selectedIndices, hj, measurable_const]

theorem selected_count_probability (n k : ℕ) :
    bitLaw {b | (selectedIndices n b).card = k} =
      (n.choose k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ n := by
  let z : Cell := (0,0)
  let e : ℕ ↪ Label := ⟨fun j => (z,j), fun _ _ h => congrArg Prod.snd h⟩
  let F := (Finset.range n).map e
  have meass : Measurable (fun b : BitStream => (selectedIndices n b).card) :=
    (measurable_of_countable (fun J : Finset ℕ => J.card)).comp
      (measurable_selectedIndices.comp (measurable_const.prodMk measurable_id))
  have hm : MeasurableSet {b : BitStream | (selectedIndices n b).card = k} :=
    meass (measurableSet_singleton k)
  have he (b : Coins) : retained F b = (selectedIndices n (localBits z b)).map e := by
    apply Finset.filter_map
  have h := retained_card_probability F k
  rw [← (localBits_law z).map_eq, Measure.map_apply (localBits_law z).measurable hm]
  change fairBits {b | (selectedIndices n (localBits z b)).card = k} = _
  simpa only [he, Finset.card_map, F, Finset.card_range] using h

end OMA.S_mo_128912.Geometry
end

/- Module WindowLaw -/
section
namespace OMA.S_mo_128912.Geometry

open MeasureTheory ProbabilityTheory Set Function

open scoped ENNReal NNReal BigOperators

private instance (lam : ℝ≥0) : IsProbabilityMeasure (cellLaw lam) := by
  unfold cellLaw
  infer_instance

end OMA.S_mo_128912.Geometry
end

/- Module ProcessThinning -/
section
namespace OMA.S_mo_128912.Geometry

open MeasureTheory ProbabilityTheory Set Function

open scoped ENNReal NNReal BigOperators

theorem zip_infinite_law {I X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : I → Measure X) (Q : I → Measure Y)
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] :
    MeasurePreserving (fun v : (I → X) × (I → Y) => fun i => (v.1 i, v.2 i))
      ((Measure.infinitePi P).prod (Measure.infinitePi Q))
      (Measure.infinitePi fun i => (P i).prod (Q i)) := by
  classical
  refine ⟨by fun_prop, Measure.eq_infinitePi _ (fun F T hT => ?_)⟩
  have hrestrictP : MeasurePreserving F.restrict (Measure.infinitePi P) (Measure.pi fun i : F => P i) :=
    ⟨measurable_restrict _, Measure.infinitePi_map_restrict P⟩
  have hrestrictQ : MeasurePreserving F.restrict (Measure.infinitePi Q) (Measure.pi fun i : F => Q i) :=
    ⟨measurable_restrict _, Measure.infinitePi_map_restrict Q⟩
  have hzip := (measurePreserving_arrowProdEquivProdArrow X Y F
    (fun i : F => P i) (fun i : F => Q i)).symm
  have hfin : MeasurePreserving (fun v : (I → X) × (I → Y) => fun i : F => (v.1 i, v.2 i))
      ((Measure.infinitePi P).prod (Measure.infinitePi Q)) (Measure.pi fun i : F => (P i).prod (Q i)) :=
    hzip.comp (hrestrictP.prod hrestrictQ)
  let B : Set (F → X × Y) := Set.univ.pi fun i : F => T i
  have hB : MeasurableSet B := .univ_pi fun i => hT i
  rw [Measure.map_apply (by fun_prop) (.pi F.countable_toSet (fun i _ => hT i))]
  have hset : (fun v : (I → X) × (I → Y) => fun i => (v.1 i, v.2 i)) ⁻¹' (F : Set I).pi T =
      (fun v : (I → X) × (I → Y) => fun i : F => (v.1 i, v.2 i)) ⁻¹' B := by
    ext v
    simp [B, mem_pi]
  rw [hset, hfin.measure_preimage hB.nullMeasurableSet]
  dsimp only [B]
  rw [Measure.pi_pi]
  rw [Finset.univ_eq_attach, Finset.prod_attach F (fun i => (P i).prod (Q i) (T i))]

theorem marked_cells_law (lam : ℝ≥0) :
    MeasurePreserving (fun w : Sample × Coins => fun z => (w.1 z, localBits z w.2))
      ((processLaw lam).prod fairBits)
      (Measure.infinitePi fun _ : Cell => (cellLaw lam).prod bitLaw) := by
  let _ : IsProbabilityMeasure (cellLaw lam) := by unfold cellLaw; infer_instance
  let _ : IsProbabilityMeasure fairBits := by unfold fairBits; infer_instance
  have hc : MeasurePreserving (fun b : Coins => fun z => localBits z b) fairBits
      (Measure.infinitePi fun _ : Cell => bitLaw) := by
    refine ⟨by unfold localBits; fun_prop, ?_⟩
    exact Measure.infinitePi_map_curry (fun (_ : Cell) (_ : ℕ) => uniformOn (Set.univ : Set Bool))
  exact (zip_infinite_law (fun _ : Cell => cellLaw lam) (fun _ : Cell => bitLaw)).comp
    ((MeasurePreserving.id (processLaw lam)).prod hc)

end OMA.S_mo_128912.Geometry
end

/- Module SpatialDeletion -/
section
namespace OMA.S_mo_128912.Geometry

open MeasureTheory ProbabilityTheory Set Function

open scoped ENNReal NNReal BigOperators

def activeLabels (F : Finset Cell) (ω : Sample) : Finset Label :=
  (F.sigma fun z => Finset.range (ω z).1).map (Equiv.sigmaEquivProd Cell ℕ).toEmbedding

theorem mem_activeLabels (F : Finset Cell) (ω : Sample) (z : Cell) (i : ℕ) :
    (z,i) ∈ activeLabels F ω ↔ z ∈ F ∧ i < (ω z).1 := by
  change (Equiv.sigmaEquivProd Cell ℕ).toEmbedding ⟨z,i⟩ ∈
      (F.sigma fun z => Finset.range (ω z).1).map (Equiv.sigmaEquivProd Cell ℕ).toEmbedding ↔ _
  simp

end OMA.S_mo_128912.Geometry
end

/- Module ClosedDiskCrossing -/
section
namespace OMA.S_mo_128912.Geometry

open Set Metric TJK

open scoped unitInterval

private noncomputable def moveInside {a b : ℂ} (γ : Path a b) (e : ℝ) : Path a b where
  toFun t := (1-e*(t:ℝ)*(1-(t:ℝ))) • γ t
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

private theorem pull_bounds {a b : ℂ} (γ : Path a b) {e : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hD : range γ ⊆ closedBall 0 1) (t : unitInterval) :
    dist (moveInside γ e t) (γ t) ≤ e ∧
      (t ∈ Ioo 0 1 → moveInside γ e t ∈ disc) := by
  let f := e*(t:ℝ)*(1-(t:ℝ))
  have ht : 0 ≤ (t:ℝ) := t.property.1
  have ht' : (t:ℝ) ≤ 1 := t.property.2
  have hf₀ : 0 ≤ f := mul_nonneg (mul_nonneg he.le ht) (sub_nonneg.mpr ht')
  have hfe : f ≤ e := by
    change e*(t:ℝ)*(1-(t:ℝ)) ≤ e
    calc
      _ ≤ e * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left ht' he.le) (by linarith) (by linarith) (by positivity)
      _ = e := by ring
  have hf1 : f ≤ 1 := hfe.trans he1
  have hs : ‖γ t‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hD (mem_range_self t)
  change dist ((1-f) • γ t) (γ t) ≤ e ∧ _
  constructor
  · have hh : (1-f) • γ t - γ t = (-f) • γ t := by rw [sub_smul,one_smul,neg_smul]; abel
    rw [dist_eq_norm,hh,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg hf₀]
    exact (mul_le_mul_of_nonneg_left hs hf₀).trans (by simpa using hfe)
  · intro h
    have ht0 : (0:ℝ) < (t:ℝ) := h.1
    have ht1 : (t:ℝ) < 1 := h.2
    have hf : 0 < f := mul_pos (mul_pos he ht0) (sub_pos.mpr ht1)
    change dist ((1-f) • γ t) 0 < 1
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hf1)]
    exact (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hf1)).trans_lt (by linarith)

theorem intersect_paths_closed_disk {θ ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2*Real.pi)
    {p q : ℂ} (hpC : p ∈ circle) (hqC : q ∈ circle)
    (hpopp : p ∉ circleArc (θ+ℓ) (2*Real.pi-ℓ)) (hqopp : q ∉ circleArc θ ℓ)
    (γ : Path p q) (δ : Path (expI θ) (expI (θ+ℓ)))
    (hγ : range γ ⊆ closedBall 0 1) (hδ : range δ ⊆ closedBall 0 1) :
    (range γ ∩ range δ).Nonempty := by
  by_contra hmiss
  let f (k : unitInterval × unitInterval) := dist (γ k.1) (δ k.2)
  have hfc : Continuous f := (γ.continuous.comp continuous_fst).dist (δ.continuous.comp continuous_snd)
  obtain ⟨k,_,hk⟩ := isCompact_univ.exists_isMinOn (f := f) Set.univ_nonempty hfc.continuousOn
  have hfpos : 0 < f k := dist_pos.mpr (fun e => hmiss ⟨γ k.1,mem_range_self k.1,⟨k.2,e.symm⟩⟩)
  let e := min 1 (f k / 4)
  have hepos : 0 < e := lt_min zero_lt_one (by positivity)
  have he1 : e ≤ 1 := min_le_left _ _
  have he4 : e ≤ f k / 4 := min_le_right _ _
  let P := moveInside γ e
  let D := moveInside δ e
  let A := P '' Ioo 0 1
  have hA : IsPreconnected A := isPreconnected_Ioo.image _ P.continuous.continuousOn
  have hAD : A ⊆ disc := by
    rintro _ ⟨t,ht,rfl⟩
    exact (pull_bounds γ hepos he1 hγ t).2 ht
  have hproper : range D \ {expI θ, expI (θ+ℓ)} ⊆ disc := by
    rintro _ ⟨⟨t,rfl⟩,hn⟩
    by_cases h0 : t = 0
    · exact (hn (Or.inl (h0 ▸ D.source))).elim
    by_cases h1 : t = 1
    · exact (hn (Or.inr (h1 ▸ D.target))).elim
    exact (pull_bounds δ hepos he1 hδ t).2 ⟨bot_lt_iff_ne_bot.mpr h0,lt_top_iff_ne_top.mpr h1⟩
  have hcl (t : unitInterval) : P t ∈ closure A := by
    apply image_closure_subset_closure_image P.continuous (mem_image_of_mem _ ?_)
    rw [closure_Ioo (show (0 : unitInterval) ≠ 1 from fun h => by exact zero_ne_one (congrArg Subtype.val h))]
    exact ⟨bot_le,le_top⟩
  obtain ⟨z,⟨s,_,hzs⟩,t,hzt⟩ := crosscut_meets_opposite_boundary_traces hℓ hℓ' D hproper hA hAD
    (show p ∈ closure A by simpa using hcl 0) (show q ∈ closure A by simpa using hcl 1)
    hpC hqC hpopp hqopp
  have hs := (pull_bounds γ hepos he1 hγ s).1
  have ht := (pull_bounds δ hepos he1 hδ t).1
  have hlow := hk (Set.mem_univ (s,t))
  change f k ≤ dist (γ s) (δ t) at hlow
  change dist (P s) (γ s) ≤ e at hs
  change dist (D t) (δ t) ≤ e at ht
  rw [hzs,dist_comm z] at hs
  rw [hzt] at ht
  linarith [dist_triangle (γ s) z (δ t)]

end OMA.S_mo_128912.Geometry
end

/- Module ObservableCandidate -/
section
namespace OMA.S_mo_128912.Geometry

open MeasureTheory Set Metric

open scoped ENNReal NNReal

theorem measurable_exists_site (P : Plane → Sample → Prop)
    (h : ∀ i : SiteIndex, MeasurableSet {ω | P (siteAt i ω) ω}) :
    MeasurableSet {ω | ∃ x ∈ sites ω, P x ω} := by
  have he : {ω | ∃ x ∈ sites ω, P x ω} = {ω | ∃ i, present i ω ∧ P (siteAt i ω) ω} := by
    ext ω
    constructor
    · rintro ⟨x,hx,hp⟩
      obtain ⟨i,hi,rfl⟩ := (mem_site_iff ω x).mp hx
      exact ⟨i,hi,hp⟩
    · rintro ⟨i,hi,hp⟩
      exact ⟨_,(mem_site_iff ω _).2 ⟨i,hi,rfl⟩,hp⟩
  rw [he,Set.ofPred_exists]
  exact .iUnion fun i => (measurable_present i).inter (h i)

end OMA.S_mo_128912.Geometry
end

/- Module SplitColors -/
section
namespace OMA.S_mo_128912.Colors

open OMA.S_mo_128912.Geometry MeasureTheory ProbabilityTheory Set Function

open scoped ENNReal NNReal

def part (n : ℕ) (b : BitStream) (c : Bool) : Finset ℕ :=
  (Finset.range n).filter (fun i => b i = c)

theorem part_size (n : ℕ) (b : BitStream) : (part n b true).card + (part n b false).card = n := by
  have h := (Finset.range n).card_filter_add_card_filter_not (fun i => b i = true)
  have he : (fun i => ¬ b i = true) = (fun i => b i = false) := by
    funext i
    cases b i <;> simp
  simpa only [he, Finset.card_range, part] using h

theorem measurable_part (c : Bool) : Measurable fun q : ℕ × BitStream => part q.1 q.2 c := by
  apply measurable_from_prod_countable_right
  intro n
  apply measurable_finset_iff.mpr
  intro j
  by_cases hj : j < n
  · simpa [part,hj] using (measurable_pi_apply (X := fun _ : ℕ => Bool) j).eq (measurable_const (a := c))
  · simp [part,hj]

noncomputable def splitIndex (n : ℕ) (J : Finset ℕ) (c : Bool) (j : ℕ) : ℕ :=
  if hj : j < J.card then J.orderEmbOfFin rfl ⟨j,hj⟩ else n + 2*(j-J.card) + c.toNat

private theorem splitIndex_inj (n : ℕ) (b : BitStream) :
    Injective (fun i : Bool × ℕ => splitIndex n (part n b i.1) i.1 i.2) := by
  rintro ⟨c,i⟩ ⟨d,j⟩ h
  have hpos (c : Bool) (i : ℕ) (hi : i < (part n b c).card) :
      splitIndex n (part n b c) c i < n ∧ b (splitIndex n (part n b c) c i) = c := by
    rw [splitIndex,dif_pos hi]
    have hp := (Finset.mem_filter.mp (((part n b c).orderIsoOfFin rfl) ⟨i,hi⟩).property)
    exact ⟨Finset.mem_range.mp hp.1,hp.2⟩
  change splitIndex n (part n b c) c i = splitIndex n (part n b d) d j at h
  by_cases hi : i < (part n b c).card <;> by_cases hj : j < (part n b d).card
  · have hc := hpos c i hi
    have hd := hpos d j hj
    have he : c = d := hc.2.symm.trans ((congrArg b h).trans hd.2)
    subst d
    simp only [splitIndex,dif_pos hi,dif_pos hj] at h
    have heq := congrArg Fin.val (((part n b c).orderEmbOfFin rfl).injective h)
    exact Prod.ext rfl heq
  · have hh := (hpos c i hi).1
    have htail : splitIndex n (part n b d) d j = n + 2*(j-(part n b d).card) + d.toNat :=
      dif_neg hj
    rw [htail] at h
    omega
  · have hh := (hpos d j hj).1
    have htail : splitIndex n (part n b c) c i = n + 2*(i-(part n b c).card) + c.toNat :=
      dif_neg hi
    rw [htail] at h
    omega
  · simp only [splitIndex,dif_neg hi,dif_neg hj] at h
    cases c <;> cases d <;> simp [Bool.toNat] at h ⊢ <;> omega

theorem split_marks (n : ℕ) (b : BitStream) :
    MeasurePreserving (fun f : ℕ → Mark =>
      ((fun j => f (splitIndex n (part n b true) true j)),
       (fun j => f (splitIndex n (part n b false) false j))))
      Geometry.markLaw (Geometry.markLaw.prod Geometry.markLaw) := by
  let m : Measure Mark := (volume : Measure unitInterval).prod volume
  have h1 := iid_injective_precomp m _ (splitIndex_inj n b)
  have h2 : MeasurePreserving (fun f : Bool × ℕ → Mark => fun c j => f (c,j))
      (Measure.infinitePi fun _ => m) (Measure.infinitePi fun _ : Bool => Geometry.markLaw) :=
    ⟨by fun_prop, Measure.infinitePi_map_curry (fun (_ : Bool) (_ : ℕ) => m)⟩
  have h3 : MeasurePreserving (fun f : Bool → ℕ → Mark => (f true,f false))
      (Measure.infinitePi fun _ : Bool => Geometry.markLaw) (Geometry.markLaw.prod Geometry.markLaw) :=
    ⟨by fun_prop, Measure.infinitePi_map_eval_prod (by decide)⟩
  exact h3.comp (h2.comp h1)

def counts (q : ℕ × BitStream) : ℕ × ℕ :=
  ((part q.1 q.2 true).card,(part q.1 q.2 false).card)

private theorem measurable_counts : Measurable counts := by
  exact ((measurable_of_countable (Finset.card (α:=ℕ))).comp (measurable_part true)).prodMk
    ((measurable_of_countable (Finset.card (α:=ℕ))).comp (measurable_part false))

theorem counts_law (lam : ℝ≥0) : MeasurePreserving counts ((poissonMeasure lam).prod bitLaw)
    ((poissonMeasure (lam/2)).prod (poissonMeasure (lam/2))) := by
  refine ⟨measurable_counts, Measure.ext_of_singleton (fun ⟨r,k⟩ => ?_)⟩
  have hm := measurable_counts (measurableSet_singleton (r,k))
  rw [Measure.map_apply measurable_counts (measurableSet_singleton _), Measure.prod_apply hm,
    lintegral_countable', tsum_eq_single (r+k)]
  · have he : Prod.mk (r+k) ⁻¹' (counts ⁻¹' {(r,k)}) =
        {b : BitStream | (selectedIndices (r+k) b).card = r} := by
      ext b
      change ((part (r+k) b true).card,(part (r+k) b false).card) = (r,k) ↔ (part (r+k) b true).card = r
      rw [Prod.mk.injEq]
      have h := part_size (r+k) b
      omega
    rw [he, selected_count_probability, ← Set.singleton_prod_singleton, Measure.prod_prod,
      ← split_count_mass lam r k]
    ring
  · intro j hj
    have he : Prod.mk j ⁻¹' (counts ⁻¹' {(r,k)}) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro b h
      change ((part j b true).card,(part j b false).card) = (r,k) at h
      rw [Prod.mk.injEq] at h
      have hh := part_size j b
      omega
    simp [he]

end OMA.S_mo_128912.Colors
end

/- Module ColoredProcess -/
section
namespace OMA.S_mo_128912.Colors

open OMA.S_mo_128912.Geometry MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal

noncomputable def coloredCell (c : Bool) (p : CellSample × BitStream) : CellSample :=
  let J := part p.1.1 p.2 c
  (J.card,fun j => p.1.2 (splitIndex p.1.1 J c j))

private theorem measurable_coloredCell (c : Bool) : Measurable (coloredCell c) := by
  have hm : Measurable fun p : CellSample × BitStream => part p.1.1 p.2 c :=
    (measurable_part c).comp (measurable_fst.fst.prodMk measurable_snd)
  apply Measurable.prodMk
  · exact (measurable_of_countable (Finset.card (α := ℕ))).comp hm
  · apply measurable_pi_lambda
    intro j
    have hi : Measurable (fun p : CellSample × BitStream => splitIndex p.1.1 (part p.1.1 p.2 c) c j) :=
      (measurable_of_countable (fun a : ℕ × Finset ℕ => splitIndex a.1 a.2 c j)).comp
        (measurable_fst.fst.prodMk hm)
    have he : Measurable (fun q : (ℕ → Mark) × ℕ => q.1 q.2) := measurable_from_prod_countable_left measurable_pi_apply
    exact he.comp (measurable_fst.snd.prodMk hi)

noncomputable def splitCell (p : CellSample × BitStream) := (coloredCell true p,coloredCell false p)

private theorem measurable_splitCell : Measurable splitCell :=
  (measurable_coloredCell true).prodMk (measurable_coloredCell false)

theorem split_cell_law (lam : ℝ≥0) : MeasurePreserving splitCell ((cellLaw lam).prod bitLaw)
    ((cellLaw (lam/2)).prod (cellLaw (lam/2))) := by
  let _ : IsProbabilityMeasure (cellLaw (lam/2)) := by unfold cellLaw; infer_instance
  refine ⟨measurable_splitCell, (Measure.prod_eq (fun A B hA hB => ?_)).symm⟩
  let a (n : ℕ) := Geometry.markLaw (Prod.mk n ⁻¹' A)
  let b (n : ℕ) := Geometry.markLaw (Prod.mk n ⁻¹' B)
  let G (k : ℕ × ℕ) := a k.1 * b k.2
  let D := splitCell ⁻¹' (A ×ˢ B)
  have hD : MeasurableSet D := measurable_splitCell (hA.prod hB)
  rw [Measure.map_apply measurable_splitCell (hA.prod hB), Measure.prod_apply_symm hD]
  calc
    _ = ∫⁻ u, ∫⁻ n, G (counts (n,u)) ∂poissonMeasure lam ∂bitLaw := by
      apply lintegral_congr
      intro u
      have hm : MeasurableSet ((fun s : CellSample => (s,u)) ⁻¹' D) :=
        (measurable_id.prodMk measurable_const) hD
      change ((poissonMeasure lam).prod Geometry.markLaw) _ = _
      rw [Measure.prod_apply hm]
      apply lintegral_congr
      intro n
      let X := Prod.mk (part n u true).card ⁻¹' A
      let Y := Prod.mk (part n u false).card ⁻¹' B
      have hX : MeasurableSet X := (measurable_const.prodMk measurable_id) hA
      have hY : MeasurableSet Y := (measurable_const.prodMk measurable_id) hB
      have he := (split_marks n u).measure_preimage (hX.prod hY).nullMeasurableSet
      exact he.trans (Measure.prod_prod X Y)
    _ = ∫⁻ q, G (counts q) ∂(poissonMeasure lam).prod bitLaw :=
      (lintegral_prod_symm' _ ((measurable_of_countable G).comp (counts_law lam).measurable)).symm
    _ = ∫⁻ k, G k ∂(poissonMeasure (lam/2)).prod (poissonMeasure (lam/2)) :=
      (counts_law lam).lintegral_comp (measurable_of_countable G)
    _ = _ := by
      rw [show (∫⁻ k, G k ∂(poissonMeasure (lam/2)).prod (poissonMeasure (lam/2))) = _ from
        lintegral_prod_mul (measurable_of_countable a).aemeasurable (measurable_of_countable b).aemeasurable]
      exact congrArg₂ (·*·) (Measure.prod_apply hA).symm (Measure.prod_apply hB).symm

noncomputable def color (c : Bool) (p : Sample × Coins) : Sample :=
  fun z => coloredCell c (p.1 z,localBits z p.2)

noncomputable def split (p : Sample × Coins) : Sample × Sample := (color true p,color false p)

theorem measurable_color (c : Bool) : Measurable (color c) := by
  apply measurable_pi_lambda
  intro z
  exact (measurable_coloredCell c).comp (((measurable_pi_apply z).comp measurable_fst).prodMk
    ((localBits_law z).measurable.comp measurable_snd))

theorem split_law (lam : ℝ≥0) : MeasurePreserving split ((processLaw lam).prod fairBits)
    ((processLaw (lam/2)).prod (processLaw (lam/2))) := by
  let _ (l : ℝ≥0) : IsProbabilityMeasure (cellLaw l) := by unfold cellLaw; infer_instance
  have hc := split_cell_law lam
  have hmap : MeasurePreserving (fun f : Cell → CellSample × BitStream => fun z => splitCell (f z))
      (Measure.infinitePi fun _ : Cell => (cellLaw lam).prod bitLaw)
      (Measure.infinitePi fun _ : Cell => (cellLaw (lam/2)).prod (cellLaw (lam/2))) := by
    refine ⟨measurable_pi_lambda _ (fun z => hc.measurable.comp (measurable_pi_apply z)),?_⟩
    rw [Measure.infinitePi_map_pi _ (fun _ => hc.measurable),hc.map_eq]
  let P := cellLaw (lam/2)
  have hz := zip_infinite_law (I := Cell) (fun _ => P) (fun _ => P)
  have hme : Measurable (fun a : Cell → CellSample × CellSample => ((fun z => (a z).1),fun z => (a z).2)) :=
    (measurable_pi_lambda _ (fun z => (measurable_pi_apply z).fst)).prodMk
      (measurable_pi_lambda _ (fun z => (measurable_pi_apply z).snd))
  have hunzip : MeasurePreserving (fun a : Cell → CellSample × CellSample => ((fun z => (a z).1),fun z => (a z).2))
      (Measure.infinitePi fun _ : Cell => P.prod P) ((processLaw (lam/2)).prod (processLaw (lam/2))) := by
    refine ⟨hme,?_⟩
    rw [← hz.map_eq, Measure.map_map hme hz.measurable]
    exact Measure.map_id
  exact hunzip.comp (hmap.comp (marked_cells_law lam))

theorem sites_color (c : Bool) (p : Sample × Coins) :
    sites (color c p) = {x | ∃ z j, j < (p.1 z).1 ∧ p.2 (z,j) = c ∧ x = position z ((p.1 z).2 j)} := by
  ext x
  constructor
  · rintro ⟨z,i,hi,rfl⟩
    let n := (p.1 z).1
    let J := part n (localBits z p.2) c
    change i < J.card at hi
    let j := J.orderEmbOfFin rfl ⟨i,hi⟩
    have hh := Finset.mem_filter.mp ((J.orderIsoOfFin rfl ⟨i,hi⟩).property)
    refine ⟨z,j,Finset.mem_range.mp hh.1,hh.2,?_⟩
    change position z ((p.1 z).2 (splitIndex n J c i)) = _
    rw [splitIndex,dif_pos hi]
  · rintro ⟨z,j,hj,hc,rfl⟩
    let n := (p.1 z).1
    let J := part n (localBits z p.2) c
    have hh : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,hc⟩
    let i := (J.orderIsoOfFin rfl).symm ⟨j,hh⟩
    refine ⟨z,i.val,i.isLt,?_⟩
    change position z ((p.1 z).2 j) = position z ((p.1 z).2 (splitIndex n J c i.val))
    rw [splitIndex,dif_pos i.isLt]
    exact congrArg (fun k => position z ((p.1 z).2 k)) (congrArg Subtype.val ((J.orderIsoOfFin rfl).apply_symm_apply ⟨j,hh⟩)).symm

end OMA.S_mo_128912.Colors
end

/- Module FairAssociation -/
section
namespace OMA.S_mo_128912.Colors

open OMA.S_mo_128912.Geometry MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal

def pick (F : Finset Label) (b : Coins) : Finset F := Finset.univ.filter (fun i => b i.val = true)

private theorem measurable_pick (F : Finset Label) : Measurable (pick F) := by
  apply measurable_finset_iff.mpr
  intro i
  simpa [pick] using (measurable_pi_apply (X := fun _ : Label => Bool) i.val).eq (measurable_const (a := true))

private theorem pick_probability (F : Finset Label) (J : Finset F) :
    fairBits {b | pick F b = J} = (2 : ℝ≥0∞)⁻¹ ^ F.card := by
  classical
  let d (i : Label) : Bool := if hi : i ∈ F then decide ((⟨i, hi⟩ : F) ∈ J) else false
  have hopen : {b | pick F b = J} = {b | ∀ i ∈ F, b i = d i} := by
    ext b
    constructor
    · intro h i hi
      have h1 : b i = true ↔ (⟨i,hi⟩ : F) ∈ J := by
        rw [← (show pick F b = J from h)]
        simp [pick]
      simp only [d,dif_pos hi]
      cases hbi : b i <;> by_cases hJ : (⟨i,hi⟩ : F) ∈ J <;> simp_all
    · intro h
      apply Finset.ext
      intro i
      have he := h i.val i.property
      simp [pick,d,i.property,he]
  rw [hopen, prescribed_retention_probability]

private theorem family_probability (F : Finset Label) (A : Finset (Finset F)) :
    fairBits {b | pick F b ∈ A} = A.card * (2 : ℝ≥0∞)⁻¹ ^ F.card := by
  classical
  have hset : {b | pick F b ∈ A} = ⋃ J ∈ A, {b | pick F b = J} := by ext b; simp
  have hd : (A : Set (Finset F)).PairwiseDisjoint (fun J => {b | pick F b = J}) := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr (fun _ hi hj => hij (hi.symm.trans hj))
  rw [hset,measure_biUnion_finset hd (fun J _ => (measurable_pick F) (measurableSet_singleton J))]
  simp [pick_probability]

theorem same_color_dominates_opposite (F : Finset Label) (A B : Finset F → Prop)
    (ha : ∀ J K, J ⊆ K → A J → A K) (hb : ∀ J K, J ⊆ K → B J → B K) :
    fairBits {b | A (pick F b) ∧ B (pick F b)ᶜ} ≤ fairBits {b | A (pick F b) ∧ B (pick F b)} := by
  classical
  let X := Finset.univ.filter A
  let Y := Finset.univ.filter B
  let Z := Finset.univ.filter (fun J : Finset F => B Jᶜ)
  have hX : IsUpperSet (X : Set (Finset F)) := by simpa [X,IsUpperSet] using (fun ⦃J K⦄ h => ha J K h)
  have hY : IsUpperSet (Y : Set (Finset F)) := by simpa [Y,IsUpperSet] using (fun ⦃J K⦄ h => hb J K h)
  have hZ : IsLowerSet (Z : Set (Finset F)) := by
    intro J K hKJ hJ
    have h := hb Jᶜ Kᶜ (compl_le_compl hKJ) (by simpa [Z] using hJ)
    simpa [Z] using h
  have hcard : Z.card = Y.card := by
    apply Finset.card_nbij' (fun J => Jᶜ) (fun J => Jᶜ)
    · intro x hx; simpa [Y,Z] using hx
    · intro x hx; simpa [Y,Z] using hx
    · intro x _; simp
    · intro x _; simp
  have h1 := hX.card_inter_le_finset hZ
  have h2 := hX.le_card_inter_finset hY
  rw [hcard] at h1
  have hc : (X ∩ Z).card ≤ (X ∩ Y).card :=
    Nat.le_of_mul_le_mul_left (h1.trans h2) (pow_pos (by decide) _)
  have hA : {b | A (pick F b) ∧ B (pick F b)ᶜ} = {b | pick F b ∈ X ∩ Z} := by ext b; simp [X,Z]
  have hB : {b | A (pick F b) ∧ B (pick F b)} = {b | pick F b ∈ X ∩ Y} := by ext b; simp [X,Y]
  rw [hA,hB,family_probability,family_probability]
  gcongr

end OMA.S_mo_128912.Colors
end

/- Module PoissonHarris -/
section
namespace OMA.S_mo_128912.Colors

open OMA.S_mo_128912.Geometry MeasureTheory ProbabilityTheory Set Metric

open scoped ENNReal NNReal

def shape (S : Finset Cell) (ω : Sample) (J : Finset (activeLabels S ω)) : Set Plane :=
  (fun i : activeLabels S ω => position i.1.1 ((ω i.1.1).2 i.1.2)) '' (J : Set (activeLabels S ω))

private theorem shape_mono (S : Finset Cell) (ω : Sample) :
    Monotone (shape S ω) := fun _ _ h => Set.image_mono h

private theorem curve (S : Finset Cell) (ω : Sample) (b : Coins) (c : Bool) {U : Set Plane}
    (hS : ∀ z u, position z u ∈ U → z ∈ S) :
    sites (color c (ω,b)) ∩ U =
      shape S ω (if c = true then pick (activeLabels S ω) b else (pick (activeLabels S ω) b)ᶜ) ∩ U := by
  classical
  rw [sites_color]
  ext x
  constructor
  · rintro ⟨⟨z,j,hj,hc,rfl⟩,hu⟩
    let i : activeLabels S ω := ⟨(z,j),(mem_activeLabels S ω z j).mpr ⟨hS _ _ hu,hj⟩⟩
    refine ⟨⟨i,?_,rfl⟩,hu⟩
    cases c <;> simp_all [pick,i]
  · rintro ⟨⟨i,hi,rfl⟩,hu⟩
    have ha := (mem_activeLabels S ω i.val.1 i.val.2).mp i.property
    refine ⟨⟨i.val.1,i.val.2,ha.2,?_,rfl⟩,hu⟩
    cases c <;> simpa [pick] using hi

theorem poisson_harris (lam : ℝ≥0) (U : Set Plane) (hU : Bornology.IsBounded U)
    (E H : Set Plane → Prop)
    (hE : MeasurableSet {ω : Sample | E (sites ω)}) (hH : MeasurableSet {ω : Sample | H (sites ω)})
    (einc : ∀ s t, s ⊆ t → E s → E t) (hinc : ∀ s t, s ⊆ t → H s → H t)
    (eU : ∀ s, E s ↔ E (s ∩ U)) (hU' : ∀ s, H s ↔ H (s ∩ U)) :
    processLaw lam {ω | E (sites ω)} * processLaw lam {ω | H (sites ω)} ≤
      processLaw lam {ω | E (sites ω) ∧ H (sites ω)} := by
  classical
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Plane)).mp hU
  obtain ⟨N,hN⟩ := exists_nat_ge R
  let S := Mecke.cellBox N
  have hS (z : Cell) (u : Mark) (hy : position z u ∈ U) : z ∈ S := by
    apply Mecke.cellBox_of_near
    rw [dist_comm]
    exact (hR hy).trans hN
  let M := (processLaw (2*lam)).prod fairBits
  let A := {ω : Sample | E (sites ω)}
  let B := {ω : Sample | H (sites ω)}
  let T := {p : Sample × Coins | E (sites (color true p)) ∧ H (sites (color true p))}
  let V := {p : Sample × Coins | E (sites (color true p)) ∧ H (sites (color false p))}
  have hmT : MeasurableSet T := ((measurable_color true) hE).inter ((measurable_color true) hH)
  have hmV : MeasurableSet V := ((measurable_color true) hE).inter ((measurable_color false) hH)
  have hc : MeasurePreserving split M ((processLaw lam).prod (processLaw lam)) := by
    have hr : 2*lam/2 = lam := by rw [mul_comm]; exact mul_div_cancel_right₀ _ (by norm_num)
    simpa only [hr] using split_law (2*lam)
  have hmarg : MeasurePreserving (color true) M (processLaw lam) := measurePreserving_fst.comp hc
  have hprod : M V = processLaw lam A * processLaw lam B :=
    (hc.measure_preimage (hE.prod hH).nullMeasurableSet).trans (Measure.prod_prod A B)
  have hsame : M T = processLaw lam (A ∩ B) := hmarg.measure_preimage (hE.inter hH).nullMeasurableSet
  change processLaw lam A * processLaw lam B ≤ processLaw lam (A ∩ B)
  rw [← hprod,← hsame,Measure.prod_apply hmV,Measure.prod_apply hmT]
  apply lintegral_mono
  intro ω
  let F := activeLabels S ω
  have equiv_for (D : Set Plane → Prop) (hD : ∀ s, D s ↔ D (s ∩ U)) (c : Bool) (b : Coins) :
      D (sites (color c (ω,b))) ↔ D (shape S ω (if c = true then pick F b else (pick F b)ᶜ)) :=
    (hD _).trans ((curve S ω b c hS) ▸ (hD _).symm)
  have HV : (Prod.mk ω ⁻¹' V) =
      {b | E (shape S ω (pick F b)) ∧ H (shape S ω (pick F b)ᶜ)} := by
    ext b
    change (E _ ∧ H _) ↔ _
    simp only [equiv_for E eU true b, equiv_for H hU' false b, if_true, Bool.false_eq_true, if_false, Set.mem_ofPred_eq]
  have HT : (Prod.mk ω ⁻¹' T) =
      {b | E (shape S ω (pick F b)) ∧ H (shape S ω (pick F b))} := by
    ext b
    change (E _ ∧ H _) ↔ _
    simp only [equiv_for E eU true b, equiv_for H hU' true b, if_true, Set.mem_ofPred_eq]
  change fairBits (Prod.mk ω ⁻¹' V) ≤ fairBits (Prod.mk ω ⁻¹' T)
  rw [HV,HT]
  exact same_color_dominates_opposite F (fun J => E (shape S ω J)) (fun J => H (shape S ω J))
    (fun J K h => einc _ _ (shape_mono S ω h)) (fun J K h => hinc _ _ (shape_mono S ω h))

end OMA.S_mo_128912.Colors
end

/- Module CircuitEvent -/
section
namespace OMA.S_mo_128912.Geometry

open MeasureTheory ProbabilityTheory Set Metric TopologicalSpace

open scoped ENNReal NNReal

abbrev BallCode := ℕ × ℕ

noncomputable def basisCenter (i : BallCode) := denseSeq Plane i.1

noncomputable def basisRadius (i : BallCode) : ℝ := 1/(i.2+1 : ℝ)

noncomputable def basisBall (i : BallCode) := ball (basisCenter i) (basisRadius i)

def certifiedBall (T : Set Plane) (i : BallCode) (ρ : ℝ) : Prop := ∃ w ∈ T, dist (basisCenter i) w + basisRadius i < ρ

theorem finite_occupied_ball_cover {T C : Set Plane} {ρ : ℝ} (hC : IsCompact C) (hc : C ⊆ ⋃ w : T, ball (w : Plane) ρ) :
    ∃ F : Finset BallCode, (∀ i ∈ F, certifiedBall T i ρ) ∧ C ⊆ ⋃ i ∈ F, basisBall i := by
  classical
  let V := {i : BallCode | certifiedBall T i ρ}
  have hcov : C ⊆ ⋃ i : V, basisBall i.val := by
    intro x hx
    obtain ⟨w,hw⟩ := mem_iUnion.mp (hc hx)
    change dist x (w : Plane) < ρ at hw
    obtain ⟨l,hl⟩ := exists_nat_one_div_lt (show (0:ℝ) < (ρ-dist x (w:Plane))/3 by linarith)
    let r : ℝ := 1/(l+1 : ℝ)
    have hr : 0 < r := by dsimp [r]; positivity
    obtain ⟨k,hk⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq Plane) x r hr
    have hco : certifiedBall T (k,l) ρ := by
      refine ⟨w,w.property,?_⟩
      change dist (denseSeq Plane k) (w:Plane) + r < ρ
      have ht := dist_triangle (denseSeq Plane k) x (w:Plane)
      rw [dist_comm (denseSeq Plane k) x] at ht
      change r < _ at hl
      linarith
    exact mem_iUnion.mpr ⟨⟨(k,l),hco⟩,hk⟩
  obtain ⟨J,hJ⟩ := hC.elim_finite_subcover (fun i : V => basisBall i.val) (fun _ => isOpen_ball) hcov
  refine ⟨J.image Subtype.val,?_,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact j.property
  · intro x hx
    obtain ⟨i,hi,hm⟩ := mem_iUnion₂.mp (hJ hx)
    exact mem_iUnion₂.mpr ⟨i.val,Finset.mem_image_of_mem _ hi,hm⟩

end OMA.S_mo_128912.Geometry
end

/- Module RectangleCrossing -/
section
namespace OMA.S_mo_128912.Geometry

open Set Metric MeasureTheory TopologicalSpace

open scoped ENNReal NNReal

def crossingRectangle (lo hi : Plane) : Set Plane := {z | ∀ j, lo j ≤ z j ∧ z j ≤ hi j}

def rectCross (O : Set Plane) (lo hi : Plane) (i : Fin 2) : Prop :=
  ∃ a b : Plane, a i = lo i ∧ b i = hi i ∧
    ∃ γ : Path a b, range γ ⊆ O ∩ crossingRectangle lo hi

theorem rectCross_mono {P Q : Set Plane} (h : P ⊆ Q) {lo hi : Plane} {i : Fin 2} :
    rectCross P lo hi i → rectCross Q lo hi i := by
  rintro ⟨a,b,ha,hb,γ,hγ⟩
  exact ⟨a,b,ha,hb,γ,fun z hz => ⟨h (hγ hz).1,(hγ hz).2⟩⟩

private theorem finite_rectCross {I : Type*} (D : I → Set Plane) (ho : ∀ i, IsOpen (D i))
    (P : I → Prop) (lo hi : Plane) (j : Fin 2) :
    rectCross (⋃ i : {i // P i}, D i.val) lo hi j ↔
      ∃ F : Finset I, (∀ i ∈ F, P i) ∧ rectCross (⋃ i ∈ F, D i) lo hi j := by
  classical
  constructor
  · rintro ⟨a,b,ha,hb,γ,hγ⟩
    obtain ⟨F,hF⟩ := (isCompact_range γ.continuous).elim_finite_subcover
      (fun i : {i // P i} => D i.val) (fun i => ho i.val) (fun z hz => (hγ hz).1)
    refine ⟨F.image Subtype.val,?_,a,b,ha,hb,γ,?_⟩
    · rintro i hi
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
      exact a.property
    · intro z hz
      obtain ⟨i,hi',hz'⟩ := mem_iUnion₂.mp (hF hz)
      exact ⟨mem_iUnion₂.mpr ⟨i.val,Finset.mem_image_of_mem _ hi',hz'⟩,(hγ hz).2⟩
  · rintro ⟨F,hF,hx⟩
    apply rectCross_mono _ hx
    rintro z hz
    obtain ⟨i,hi,hz'⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion.mpr ⟨⟨i,hF i hi⟩,hz'⟩

private theorem measurable_rectCross_basis (O : Sample → Set Plane) (good : BallCode → Sample → Prop)
    (hG : ∀ i, MeasurableSet {ω | good i ω})
    (hO : ∀ ω, O ω = ⋃ i : {i // good i ω}, basisBall i.val)
    (lo hi : Plane) (j : Fin 2) : MeasurableSet {ω | rectCross (O ω) lo hi j} := by
  simp only [hO,finite_rectCross basisBall (fun _ => isOpen_ball),Set.ofPred_exists]
  refine .iUnion fun F => MeasurableSet.inter ?_ (MeasurableSet.const _)
  change MeasurableSet {ω | ∀ i ∈ F, good i ω}
  simp only [Set.ofPred_forall]
  refine .iInter fun i => ?_
  by_cases hi : i ∈ F
  · simpa [hi] using hG i
  · simp [hi]

theorem measurable_rectCross_openOccupied (lo hi : Plane) (j : Fin 2) :
    MeasurableSet {ω | rectCross (openOccupied (sites ω)) lo hi j} := by
  apply measurable_rectCross_basis _ (fun i ω => certifiedBall (sites ω) i (1/2))
  · intro i
    apply measurable_exists_site
    intro k
    exact measurableSet_lt ((measurable_const.dist (measurable_siteAt k)).add measurable_const) measurable_const
  · intro ω
    ext x
    constructor
    · intro hx
      have hs : ({x} : Set Plane) ⊆ openOccupied (sites ω) := singleton_subset_iff.mpr hx
      obtain ⟨F,hF,hcov⟩ := finite_occupied_ball_cover isCompact_singleton hs
      obtain ⟨i,hi,hh⟩ := mem_iUnion₂.mp (hcov (mem_singleton x))
      exact mem_iUnion.mpr ⟨⟨i,hF i hi⟩,hh⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      obtain ⟨w,hw,hd⟩ := i.property
      apply mem_iUnion.mpr
      refine ⟨⟨w,hw⟩,?_⟩
      change dist x w < 1/2
      change dist x (basisCenter i.val) < basisRadius i.val at hi
      linarith [dist_triangle x (basisCenter i.val) w]

private def vacantBall (S : Set Plane) (i : BallCode) : Prop :=
  ∀ w ∈ S, basisRadius i + 1/2 ≤ dist (basisCenter i) w

private theorem vacant_clearance {ω : Sample} {x : Plane} (hx : x ∉ closedOccupied (sites ω)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ sites ω, 1/2+ε ≤ dist x w := by
  let T := sites ω ∩ closedBall x 2
  have hT : T.Finite := finite_sites_inter_closedBall ω x 2
  have hfar (w : Plane) (hw : w ∈ sites ω) : 1/2 < dist x w := by
    by_contra! h
    exact hx (mem_iUnion.mpr ⟨⟨w,hw⟩,h⟩)
  by_cases hn : T.Nonempty
  · obtain ⟨z,hz,hm⟩ := Set.exists_min_image T (dist x) hT hn
    let ε := min 1 (dist x z-1/2)
    refine ⟨ε,lt_min (by norm_num) (sub_pos.mpr (hfar _ hz.1)),?_⟩
    intro w hw
    by_cases hwT : w ∈ T
    · have he : ε ≤ dist x z-1/2 := min_le_right _ _
      linarith [hm w hwT]
    · have he : ε ≤ 1 := min_le_left _ _
      have hd : 2 < dist w x := lt_of_not_ge (fun h => hwT ⟨hw,h⟩)
      linarith [dist_comm w x]
  · refine ⟨1,by norm_num,?_⟩
    intro w hw
    have hd : 2 < dist w x := lt_of_not_ge (fun h => hn ⟨w,hw,h⟩)
    linarith [dist_comm w x]

private theorem vacant_eq_basis (ω : Sample) :
    (closedOccupied (sites ω))ᶜ = ⋃ i : {i // vacantBall (sites ω) i}, basisBall i.val := by
  ext x
  constructor
  · intro hx
    obtain ⟨ε,hε,hgap⟩ := vacant_clearance hx
    obtain ⟨l,hl⟩ := exists_nat_one_div_lt (show 0 < ε/3 by linarith)
    let r : ℝ := 1/(l+1:ℝ)
    have hr : 0 < r := by dsimp [r]; positivity
    obtain ⟨k,hk⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq Plane) x r hr
    have hv : vacantBall (sites ω) (k,l) := by
      intro w hw
      change r + 1/2 ≤ dist (denseSeq Plane k) w
      change r < ε/3 at hl
      linarith [hgap w hw,dist_triangle x (denseSeq Plane k) w]
    exact mem_iUnion.mpr ⟨⟨(k,l),hv⟩,hk⟩
  · intro hx hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨w,hw⟩ := mem_iUnion.mp hz
    change dist x (basisCenter i.val) < basisRadius i.val at hi
    change dist x (w:Plane) ≤ 1/2 at hw
    linarith [i.property w.val w.property,dist_triangle (basisCenter i.val) x w.val,dist_comm (basisCenter i.val) x]

theorem measurable_rectCross_vacant (lo hi : Plane) (j : Fin 2) :
    MeasurableSet {ω | rectCross ((closedOccupied (sites ω))ᶜ) lo hi j} := by
  apply measurable_rectCross_basis _ (fun i ω => vacantBall (sites ω) i) _ vacant_eq_basis
  intro i
  have hn : MeasurableSet {ω | ∃ w ∈ sites ω, dist (basisCenter i) w < basisRadius i + 1/2} :=
    measurable_exists_site _ fun k => measurableSet_lt (measurable_const.dist (measurable_siteAt k)) measurable_const
  convert hn.compl using 1
  ext ω
  simp [vacantBall,not_lt]

end OMA.S_mo_128912.Geometry
end

/- Module RectangleIntersection -/
section
namespace OMA.S_mo_128912.Geometry

open Set Metric TJK

open scoped unitInterval

private def squareCore : Set ℂ := {z | |z.re| ≤ 1/4 ∧ |z.im| ≤ 1/4}

private lemma core_in_disc : squareCore ⊆ closedBall (0:ℂ) 1 := by
  intro z hz
  change dist z 0 ≤ 1
  rw [dist_zero_right]
  linarith [Complex.norm_le_abs_re_add_abs_im z,hz.1,hz.2]

private lemma extend_end (F H : ℂ →ₗ[ℝ] ℝ) (T : Set ℂ) {e c : ℂ}
    (he : e ∈ T) (heD : e ∈ closedBall 0 1) (hcD : c ∈ closedBall 0 1)
    (hside : (F e = 1/4 ∧ F c = 1) ∨ (F e = -(1/4) ∧ F c = -1))
    (hH : |H e| ≤ 1/4) (hcz : H c = 0) :
    JoinedIn (closedBall 0 1 ∩ (T ∪ {z | 1/4 < |F z| ∧ |H z| ≤ 1/4})) e c := by
  apply JoinedIn.of_segment_subset
  intro z hz
  refine ⟨(convex_closedBall (0:ℂ) 1).segment_subset heD hcD hz,?_⟩
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  by_cases ht0 : t = 0
  · simpa [ht0] using (Or.inl he : e ∈ (T ∪ {z | 1/4 < |F z| ∧ |H z| ≤ 1/4}))
  right
  have htpos : 0 < t := ht.1.lt_of_ne' ht0
  have h0 : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have h1 : 1-t ≤ 1 := by linarith [ht.1]
  change 1/4 < |F (AffineMap.lineMap e c t)| ∧ |H (AffineMap.lineMap e c t)| ≤ 1/4
  rw [AffineMap.lineMap_apply_module]
  simp only [map_add,map_smul,smul_eq_mul,hcz,mul_zero,add_zero,abs_mul,abs_of_nonneg h0]
  constructor
  · rcases hside with ⟨he,hc⟩ | ⟨he,hc⟩
    · exact lt_of_lt_of_le (by rw [he,hc]; linarith) (le_abs_self _)
    · exact lt_of_lt_of_le (by rw [he,hc]; linarith) (neg_le_abs _)
  · exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans (by simpa using hH)

private lemma cardinal_cross (F H : ℂ →ₗ[ℝ] ℝ) {e w c d : ℂ} (γ : Path e w)
    (hdisc : range γ ⊆ closedBall 0 1)
    (he : F e = 1/4) (hw : F w = -(1/4)) (heH : |H e| ≤ 1/4) (hwH : |H w| ≤ 1/4)
    (hc : F c = 1) (hd : F d = -1) (hcH : H c = 0) (hdH : H d = 0)
    (hcD : c ∈ closedBall 0 1) (hdD : d ∈ closedBall 0 1) :
    JoinedIn (closedBall 0 1 ∩ (range γ ∪ {z | 1/4 < |F z| ∧ |H z| ≤ 1/4})) c d := by
  have e1 := extend_end F H (range γ) γ.source_mem_range (hdisc γ.source_mem_range) hcD
    (Or.inl ⟨he,hc⟩) heH hcH
  have e2 := extend_end F H (range γ) γ.target_mem_range (hdisc γ.target_mem_range) hdD
    (Or.inr ⟨hw,hd⟩) hwH hdH
  exact e1.symm.trans ((show JoinedIn (closedBall 0 1 ∩ (range γ ∪ {z | 1/4 < |F z| ∧ |H z| ≤ 1/4})) e w from ⟨γ,fun t =>
    ⟨hdisc (mem_range_self _),Or.inl (mem_range_self _)⟩⟩).trans e2)

private theorem semicircle_sign :
    Complex.I ∉ circleArc (0+Real.pi) (2*Real.pi-Real.pi) ∧
    -Complex.I ∉ circleArc 0 Real.pi := by
  constructor
  · rintro ⟨t,ht,he⟩
    have hi := congrArg Complex.im he
    simp [expI,Complex.exp_mul_I] at hi
    change Real.sin t = 1 at hi
    have h1 : Real.pi ≤ t := by linarith [ht.1]
    have h2 : t-Real.pi ≤ Real.pi := by linarith [ht.2]
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h1) h2
    rw [Real.sin_sub] at hsin
    simp at hsin
    linarith
  · rintro ⟨t,ht,he⟩
    have hi := congrArg Complex.im he
    simp [expI,Complex.exp_mul_I] at hi
    change Real.sin t = -1 at hi
    have hn := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by simpa using ht.2)
    linarith

private theorem intersect_square_complex {a b c d : ℂ} (γ : Path a b) (δ : Path c d)
    (ha : a.re = 1/4) (hb : b.re = -(1/4)) (hc : c.im = 1/4) (hd : d.im = -(1/4))
    (hg : range γ ⊆ squareCore) (hδ : range δ ⊆ squareCore) :
    (range γ ∩ range δ).Nonempty := by
  have hγ := cardinal_cross Complex.reCLM.toLinearMap Complex.imCLM.toLinearMap γ
    (hg.trans core_in_disc) ha hb (hg γ.source_mem_range).2 (hg γ.target_mem_range).2
    (c := (1:ℂ)) (d := (-1:ℂ)) (by simp) (by simp) (by simp) (by simp)
    (by simp [Metric.mem_closedBall]) (by simp [Metric.mem_closedBall])
  have hs := cardinal_cross Complex.imCLM.toLinearMap Complex.reCLM.toLinearMap δ
    (hδ.trans core_in_disc) hc hd (hδ δ.source_mem_range).1 (hδ δ.target_mem_range).1
    (c := Complex.I) (d := -Complex.I) (by simp) (by simp) (by simp) (by simp)
    (by simp [Metric.mem_closedBall]) (by simp [Metric.mem_closedBall])
  have hγ' : JoinedIn (closedBall 0 1 ∩ (range γ ∪ {z : ℂ | 1/4 < |z.re| ∧ |z.im| ≤ 1/4}))
      (expI 0) (expI (0+Real.pi)) := by simpa [expI,Complex.exp_mul_I] using hγ
  obtain ⟨Γ,hΓ⟩ := hγ'
  obtain ⟨Δ,hΔ⟩ := hs
  obtain ⟨z,hzD,hzG⟩ := intersect_paths_closed_disk Real.pi_pos (by linarith [Real.pi_pos] : Real.pi < 2*Real.pi)
    (p := Complex.I) (q := -Complex.I) (by simp [circle,Metric.mem_sphere]) (by simp [circle,Metric.mem_sphere])
    semicircle_sign.1 semicircle_sign.2 Δ Γ (by rintro _ ⟨t,rfl⟩; exact (hΔ t).1)
    (by rintro _ ⟨t,rfl⟩; exact (hΓ t).1)
  obtain ⟨t,ht⟩ := hzD
  obtain ⟨u,hu⟩ := hzG
  have hV : z ∈ range δ ∨ (1/4 < |z.im| ∧ |z.re| ≤ 1/4) := ht ▸ (hΔ t).2
  have hH : z ∈ range γ ∨ (1/4 < |z.re| ∧ |z.im| ≤ 1/4) := hu ▸ (hΓ u).2
  rcases hH with hz | hz <;> rcases hV with hz' | hz'
  · exact ⟨z,hz,hz'⟩
  · exact (not_lt_of_ge (hg hz).2 hz'.1).elim
  · exact (not_lt_of_ge (hδ hz').1 hz.1).elim
  · exact (not_lt_of_ge hz'.2 hz.1).elim

private noncomputable def rescaleCoord (a b x : ℝ) := (x-a)/(2*(b-a))-1/4

private lemma scale_faces {a b : ℝ} (h : a < b) :
    rescaleCoord a b a = -(1/4) ∧ rescaleCoord a b b = 1/4 := by
  constructor
  · simp [rescaleCoord]
  · unfold rescaleCoord
    field_simp [sub_ne_zero.mpr h.ne']; ring

private lemma scale_bounds {a b x : ℝ} (hw : a < b) (hx : a ≤ x ∧ x ≤ b) :
    |rescaleCoord a b x| ≤ 1/4 := by
  have hden : 0 < 2*(b-a) := by linarith
  have h0 := div_nonneg (sub_nonneg.mpr hx.1) hden.le
  have h1 : (x-a)/(2*(b-a)) ≤ 1/2 := (div_le_iff₀ hden).mpr (by linarith [hx.2])
  exact abs_le.mpr ⟨by dsimp [rescaleCoord]; linarith,by dsimp [rescaleCoord]; linarith⟩

private noncomputable def rectMap (lo hi z : Plane) : ℂ :=
  ⟨rescaleCoord (lo 0) (hi 0) (z 0),rescaleCoord (lo 1) (hi 1) (z 1)⟩

private theorem rectMap_continuous (lo hi : Plane) : Continuous (rectMap lo hi) := by
  unfold rectMap rescaleCoord
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

private theorem rectMap_injective {lo hi : Plane} (hw : ∀ i, lo i < hi i) :
    Function.Injective (rectMap lo hi) := by
  intro x y h
  have coord {a b x y : ℝ} (hh : a < b) (he : rescaleCoord a b x = rescaleCoord a b y) : x = y := by
    unfold rescaleCoord at he
    field_simp [sub_ne_zero.mpr hh.ne'] at he
    linarith
  ext i
  fin_cases i
  · exact coord (hw 0) (congrArg Complex.re h)
  · exact coord (hw 1) (congrArg Complex.im h)

private theorem rectMap_core {lo hi z : Plane} (hw : ∀ i, lo i < hi i)
    (hz : z ∈ crossingRectangle lo hi) : rectMap lo hi z ∈ squareCore :=
  ⟨scale_bounds (hw 0) (hz 0),scale_bounds (hw 1) (hz 1)⟩

theorem rectCross_intersect {P Q : Set Plane} {lo hi : Plane} (hwh : ∀ i, lo i < hi i)
    (hp : rectCross P lo hi 0) (hq : rectCross Q lo hi 1) :
    (P ∩ Q ∩ crossingRectangle lo hi).Nonempty := by
  obtain ⟨a,b,ha,hb,γ,hγ⟩ := hp
  obtain ⟨c,d,hc,hd,δ,hδ⟩ := hq
  let f := rectMap lo hi
  let Γ := γ.symm.map (rectMap_continuous lo hi)
  let Δ := δ.symm.map (rectMap_continuous lo hi)
  have hΓ : range Γ ⊆ squareCore := by
    rintro _ ⟨t,rfl⟩
    apply rectMap_core hwh
    exact (hγ (γ.symm_range ▸ mem_range_self (f := γ.symm) t)).2
  have hΔ : range Δ ⊆ squareCore := by
    rintro _ ⟨t,rfl⟩
    apply rectMap_core hwh
    exact (hδ (δ.symm_range ▸ mem_range_self (f := δ.symm) t)).2
  have ha' : (f b).re = 1/4 := by change rescaleCoord _ _ (b 0) = _; rw [hb]; exact (scale_faces (hwh 0)).2
  have hb' : (f a).re = -(1/4) := by change rescaleCoord _ _ (a 0) = _; rw [ha]; exact (scale_faces (hwh 0)).1
  have hc' : (f d).im = 1/4 := by change rescaleCoord _ _ (d 1) = _; rw [hd]; exact (scale_faces (hwh 1)).2
  have hd' : (f c).im = -(1/4) := by change rescaleCoord _ _ (c 1) = _; rw [hc]; exact (scale_faces (hwh 1)).1
  obtain ⟨z,⟨u,hu⟩,v,hv⟩ := intersect_square_complex Γ Δ ha' hb' hc' hd' hΓ hΔ
  have hz : γ.symm u = δ.symm v := rectMap_injective hwh (hu.trans hv.symm)
  have hu' := hγ (γ.symm_range ▸ mem_range_self (f := γ.symm) u)
  have hv' := hδ (δ.symm_range ▸ mem_range_self (f := δ.symm) v)
  exact ⟨γ.symm u,⟨hu'.1,hz ▸ hv'.1⟩,hu'.2⟩

theorem rectCross_clip_path {a b : Plane} (γ : Path a b) (lo hi : Plane) (i : Fin 2)
    (ha : a i ≤ lo i) (hw : lo i < hi i) (hb : hi i ≤ b i)
    (hs : ∀ z ∈ range γ, ∀ j, j ≠ i → lo j ≤ z j ∧ z j ≤ hi j) :
    rectCross (range γ) lo hi i := by
  let g (t : unitInterval) := (γ t) i
  have hg : Continuous g := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).comp γ.continuous
  obtain ⟨u,v,huv,hu,hv,hbnd⟩ := clip_continuous_levels g hg
    (by simpa [g] using ha) hw (by simpa [g] using hb)
  refine ⟨γ u,γ v,hu,hv,γ.subpath u v,?_⟩
  rw [Path.range_subpath_of_le _ _ _ huv.le]
  rintro _ ⟨t,ht,rfl⟩
  refine ⟨mem_range_self t,fun j => ?_⟩
  by_cases hji : j = i
  · subst j; exact hbnd _ ht
  · exact hs _ (mem_range_self _) j hji

end OMA.S_mo_128912.Geometry
end

/- Module RectangleClosedMeasure -/
section
namespace OMA.S_mo_128912.Geometry

open Set Metric MeasureTheory Filter TopologicalSpace

theorem isCompact_crossingRectangle (lo hi : Plane) : IsCompact (crossingRectangle lo hi) := by
  let box := pi univ fun i : Fin 2 => Icc (lo i) (hi i)
  have he : crossingRectangle lo hi = (WithLp.toLp 2 : (Fin 2 → ℝ) → Plane) '' box := by
    ext z
    constructor
    · intro hz
      exact ⟨z.ofLp,fun i _ => hz i,rfl⟩
    · rintro ⟨w,hw,rfl⟩ i
      exact hw i (mem_univ i)
  rw [he]
  exact (isCompact_univ_pi (fun i : Fin 2 => isCompact_Icc (α := ℝ) (a := lo i) (b := hi i))).image
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ))

end OMA.S_mo_128912.Geometry
end

/- Module FourStripProbability -/
section
namespace OMA.S_mo_128912.Geometry

open Set Metric MeasureTheory Filter Bornology

open scoped ENNReal NNReal

theorem closedOccupied_mono {S T : Set Plane} (hs : S ⊆ T) : closedOccupied S ⊆ closedOccupied T := by
  intro z hz
  obtain ⟨w,hw⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨⟨w,hs w.property⟩,hw⟩

end OMA.S_mo_128912.Geometry
end

/- Module RectangleDetour -/
section
namespace OMA.S_mo_128912.Sprinkling

open MeasureTheory ProbabilityTheory Set Filter Metric OMA.S_mo_128912.Geometry

open scoped NNReal ENNReal Topology

def twoColorRectangleBound (l : ℝ≥0) : Prop :=
  ∃ c : ℝ, 0<c ∧ ∃ L : ℕ, ∀ r : ℝ, (L:ℝ)≤r → ∀ (lo hi : Plane) (i : Fin 2),
    (∀ j, r≤hi j-lo j ∧ hi j-lo j≤5*r) →
    c≤(processLaw l).real {ω | rectCross (openOccupied (sites ω)) lo hi i} ∧
      c≤(processLaw l).real {ω | rectCross (closedOccupied (sites ω))ᶜ lo hi i}

end OMA.S_mo_128912.Sprinkling
end

/- Module RigidMotion -/
section
namespace OMA.S_mo_128912.ConfigLaw

open Set MeasureTheory MeasurableSpace Metric

open scoped ENNReal NNReal

def rigid (e : Plane ≃ᵢ Plane) (s : Config) : Config where
  points := e '' s.points
  finite_window c R := by
    apply ((s.finite_window (e.symm c) R).image e).subset
    rintro y ⟨⟨x,hx,rfl⟩,hy⟩
    refine ⟨x,⟨hx,?_⟩,rfl⟩
    rw [← e.preimage_closedBall c R]
    exact hy

private theorem rigid_bounded_preimage (e : Plane ≃ᵢ Plane) {U : Set Plane}
    (hb : Bornology.IsBounded U) : Bornology.IsBounded (e ⁻¹' U) := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0:Plane)).1 hb
  apply (Metric.isBounded_iff_subset_closedBall (e.symm 0)).2
  refine ⟨R,?_⟩
  rw [← e.preimage_closedBall]
  exact preimage_mono hR

theorem preimage_rigid_miss (e : Plane ≃ᵢ Plane) (U : Set Plane) :
    rigid e ⁻¹' miss U = miss (e ⁻¹' U) := by
  ext s
  change Disjoint (e '' s.points) U ↔ Disjoint s.points _
  exact Set.disjoint_image_left

theorem measurable_rigid (e : Plane ≃ᵢ Plane) : Measurable (rigid e) := by
  apply measurable_generateFrom
  rintro _ ⟨U,hu,hb,rfl⟩
  rw [preimage_rigid_miss]
  exact measurableSet_miss (e.continuous.measurable hu) (rigid_bounded_preimage e hb)

private theorem volume_preserving_rigid (e : Plane ≃ᵢ Plane) :
    MeasurePreserving (e : Plane → Plane) := by
  have h := (measurePreserving_add_right (volume : Measure Plane) (e 0)).comp
    e.toRealLinearIsometryEquiv.measurePreserving
  have eq : (fun x => e.toRealLinearIsometryEquiv x + e 0) = (e : Plane → Plane) := by
    funext x
    simp
  exact eq ▸ h

theorem rigid_law (lam : ℝ≥0) (e : Plane ≃ᵢ Plane) :
    (processLaw lam).map (rigid e ∘ ofSample) = (processLaw lam).map ofSample := by
  have hm := (measurable_rigid e).comp measurable_ofSample
  apply MeasureTheory.ext_of_generate_finite gen rfl isPiSystem_gen
  · rintro _ ⟨U,hu,hb,rfl⟩
    rw [Measure.map_apply hm (measurableSet_miss hu hb),
      Measure.map_apply measurable_ofSample (measurableSet_miss hu hb),
      Set.preimage_comp,preimage_rigid_miss,avoid_bounded lam (e.continuous.measurable hu)
        (rigid_bounded_preimage e hb),avoid_bounded lam hu hb]
    rw [measureReal_def,measureReal_def,(volume_preserving_rigid e).measure_preimage hu.nullMeasurableSet]
  · simp [Measure.map_apply,hm,measurable_ofSample]

theorem measure_rigid_sites (lam : ℝ≥0) (e : Plane ≃ᵢ Plane) {E : Set Plane → Prop}
    (hE : MeasurableSet {ω : Sample | E (sites ω)}) :
    processLaw lam {ω | E (e '' sites ω)} = processLaw lam {ω | E (sites ω)} := by
  let A := {s : Config | E s.points}
  have ha : MeasurableSet A := measurable_event hE
  have h := congrArg (fun μ : Measure Config => μ A) (rigid_law lam e)
  change (processLaw lam) ((rigid e ∘ ofSample) ⁻¹' A) = (processLaw lam) (ofSample ⁻¹' A)
  simpa only [Measure.map_apply ((measurable_rigid e).comp measurable_ofSample) ha,
    Measure.map_apply measurable_ofSample ha] using h

end OMA.S_mo_128912.ConfigLaw
end

/- Module CrossingGlue -/
section
namespace OMA.S_mo_128912.Geometry

open Set

open scoped unitInterval

noncomputable def axisCorner (i : Fin 2) (a b : ℝ) : Plane :=
  WithLp.toLp 2 (fun k => if k = i then a else b)

@[simp] theorem axisCorner_apply (i k : Fin 2) (a b : ℝ) :
    axisCorner i a b k = if k = i then a else b := rfl

def axisCross (O : Set Plane) (i : Fin 2) (l r b t : ℝ) : Prop :=
  rectCross O (axisCorner i l b) (axisCorner i r t) i

theorem axisCorner_swap {i j : Fin 2} (hij : i ≠ j) (a b : ℝ) :
    axisCorner j a b = axisCorner i b a := by
  ext k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

private lemma axisRect_sub (i : Fin 2) {l r l' r' b t b' t' : ℝ}
    (hl : l' ≤ l) (hr : r ≤ r') (hb : b' ≤ b) (ht : t ≤ t') :
    crossingRectangle (axisCorner i l b) (axisCorner i r t) ⊆
      crossingRectangle (axisCorner i l' b') (axisCorner i r' t') := by
  intro z hz k
  have hk := hz k
  by_cases he : k = i <;> simp only [axisCorner_apply,he,if_pos,if_neg] at hk ⊢
  · exact ⟨hl.trans hk.1,hk.2.trans hr⟩
  · exact ⟨hb.trans hk.1,hk.2.trans ht⟩

private theorem clip_axis_trace {i : Fin 2} {l r l' r' b t : ℝ} {a c : Plane}
    (γ : Path a c) (ha : a i = l) (hc : c i = r)
    (hs : range γ ⊆ crossingRectangle (axisCorner i l b) (axisCorner i r t))
    (hl : l ≤ l') (hw : l' < r') (hr : r' ≤ r) :
    axisCross (range γ) i l' r' b t := by
  apply rectCross_clip_path
  · simpa [ha] using hl
  · simpa using hw
  · simpa [hc] using hr
  · intro z hz j hji
    simpa [hji] using hs hz j

theorem axisCross_shorten {O : Set Plane} {i : Fin 2} {l r l' r' b t : ℝ}
    (h : axisCross O i l r b t) (hl : l ≤ l') (hw : l' < r') (hr : r' ≤ r) :
    axisCross O i l' r' b t := by
  obtain ⟨a,c,ha,hc,γ,hγ⟩ := h
  apply rectCross_mono (fun z hz => (hγ hz).1)
  exact clip_axis_trace γ (by simpa using ha) (by simpa using hc) (fun z hz => (hγ hz).2) hl hw hr

private theorem axes_intersect {P Q : Set Plane} {i j : Fin 2} (hij : i ≠ j) {l r b t : ℝ}
    (hl : l < r) (hb : b < t) (hP : axisCross P i l r b t) (hQ : axisCross Q j b t l r) :
    (P ∩ Q).Nonempty := by
  have hQ' : rectCross Q (axisCorner i l b) (axisCorner i r t) j := by
    unfold axisCross at hQ
    simpa only [axisCorner_swap hij] using hQ
  have hwh : ∀ k, axisCorner i l b k < axisCorner i r t k := by
    intro k; by_cases he : k=i <;> simp [he,hl,hb]
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · obtain ⟨z,h,-⟩ := rectCross_intersect hwh hP hQ'
    exact ⟨z,h⟩
  · obtain ⟨z,⟨hq,hp⟩,-⟩ := rectCross_intersect hwh hQ' hP
    exact ⟨z,hp,hq⟩
  · exact (hij rfl).elim

theorem axisCross_glue {O : Set Plane} {i j : Fin 2} (hij : i ≠ j) {a b c d u v : ℝ}
    (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) (huv : u < v)
    (hp : axisCross O i a c u v) (hq : axisCross O i b d u v)
    (hs : axisCross O j u v b c) : axisCross O i a d u v := by
  obtain ⟨p,p',hp1,hp2,P,hP⟩ := hp
  obtain ⟨q,q',hq1,hq2,Q,hQ⟩ := hq
  obtain ⟨s,s',hs1,hs2,S,hS⟩ := hs
  have hPc := clip_axis_trace P (by simpa using hp1) (by simpa using hp2)
    (fun z hz => (hP hz).2) hab hbc le_rfl
  have hQc := clip_axis_trace Q (by simpa using hq1) (by simpa using hq2)
    (fun z hz => (hQ hz).2) le_rfl hbc hcd
  have hSc : axisCross (range S) j u v b c :=
    ⟨s,s',hs1,hs2,S,fun z hz => ⟨hz,(hS hz).2⟩⟩
  obtain ⟨x,hxP,hxS⟩ := axes_intersect hij hbc huv hPc hSc
  obtain ⟨y,hyQ,hyS⟩ := axes_intersect hij hbc huv hQc hSc
  let D := O ∩ crossingRectangle (axisCorner i a u) (axisCorner i d v)
  have hP' : range P ⊆ D := fun z hz => ⟨(hP hz).1,axisRect_sub i le_rfl hcd le_rfl le_rfl (hP hz).2⟩
  have hQ' : range Q ⊆ D := fun z hz => ⟨(hQ hz).1,axisRect_sub i hab le_rfl le_rfl le_rfl (hQ hz).2⟩
  have hS' : range S ⊆ D := by
    intro z hz
    refine ⟨(hS hz).1,axisRect_sub i hab hcd le_rfl le_rfl ?_⟩
    simpa only [axisCorner_swap hij] using (hS hz).2
  have conn {a b : Plane} (γ : Path a b) {x y : Plane} (hx : x ∈ range γ) (hy : y ∈ range γ) : JoinedIn (range γ) x y := by
    obtain ⟨t,rfl⟩ := hx
    obtain ⟨u,rfl⟩ := hy
    exact ⟨γ.subpath t u,fun z => mem_range_self (f := γ) (Set.Icc.convexComb t u z)⟩
  have p1 := (conn P P.source_mem_range hxP).mono hP'
  have p2 := (conn S hxS hyS).mono hS'
  have p3 := (conn Q hyQ Q.target_mem_range).mono hQ'
  obtain ⟨γ,hγ⟩ := (p1.trans p2).trans p3
  exact ⟨p,q',hp1,hq2,γ,fun _ ⟨t,ht⟩ => ht ▸ hγ t⟩

end OMA.S_mo_128912.Geometry
end

/- Module RigidCrossings -/
section
namespace OMA.S_mo_128912.Geometry

open Set Metric MeasureTheory

open scoped ENNReal NNReal

noncomputable def permShift (p : Equiv.Perm (Fin 2)) (v : Plane) : Plane ≃ᵢ Plane :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p).toIsometryEquiv.trans (IsometryEquiv.addRight v)

theorem permShift_coord (p : Equiv.Perm (Fin 2)) (v x : Plane) (j : Fin 2) :
    permShift p v x (p j) = x j + v (p j) := by
  change x (p.symm (p j)) + v (p j) = _
  rw [p.symm_apply_apply]

theorem rectCross_permShift (p : Equiv.Perm (Fin 2)) (v : Plane) (O : Set Plane)
    (lo hi : Plane) (i : Fin 2) :
    rectCross ((permShift p v) '' O) (permShift p v lo) (permShift p v hi) (p i) ↔
      rectCross O lo hi i := by
  let e := permShift p v
  have co (x : Plane) (j : Fin 2) : e x (p j) = x j+v (p j) := permShift_coord p v x j
  have box (x : Plane) : e x ∈ crossingRectangle (e lo) (e hi) ↔ x ∈ crossingRectangle lo hi := by
    constructor
    · intro h j
      have h' := h (p j)
      simpa only [co,add_le_add_iff_right] using h'
    · intro h j
      obtain ⟨j,rfl⟩ := p.surjective j
      simpa only [co,add_le_add_iff_right] using h j
  constructor
  · rintro ⟨a,b,ha,hb,γ,hγ⟩
    refine ⟨e.symm a,e.symm b,?_,?_,γ.map e.symm.continuous,?_⟩
    · have h := co (e.symm a) i
      change a (p i) = e lo (p i) at ha
      rw [e.apply_symm_apply,ha,co] at h
      linarith
    · have h := co (e.symm b) i
      change b (p i) = e hi (p i) at hb
      rw [e.apply_symm_apply,hb,co] at h
      linarith
    · rintro y ⟨t,rfl⟩
      have hh := hγ (mem_range_self t)
      change e.symm (γ t) ∈ O ∩ crossingRectangle lo hi
      obtain ⟨x,hx,hxy⟩ := hh.1
      change e x = γ t at hxy
      refine ⟨by rwa [← hxy,e.symm_apply_apply],(box _).1 ?_⟩
      simpa only [e.apply_symm_apply] using hh.2
  · rintro ⟨a,b,ha,hb,γ,hγ⟩
    refine ⟨e a,e b,by change e a (p i) = e lo (p i); simp only [co,ha],
      by change e b (p i) = e hi (p i); simp only [co,hb],γ.map e.continuous,?_⟩
    rintro y ⟨t,rfl⟩
    have hh := hγ (mem_range_self t)
    exact ⟨⟨γ t,hh.1,rfl⟩,(box _).2 hh.2⟩

theorem rigid_openOccupied (e : Plane ≃ᵢ Plane) (s : Set Plane) :
    openOccupied (e '' s) = e '' openOccupied s := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [e.injective.mem_set_image]
  constructor
  · intro h
    obtain ⟨w,hw⟩ := mem_iUnion.mp h
    obtain ⟨z,hz,he⟩ := w.property
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,by simpa only [Metric.mem_ball,← he,e.dist_eq] using hw⟩
  · intro h
    obtain ⟨z,hz⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨⟨e z,⟨z,z.property,rfl⟩⟩,by simpa only [Metric.mem_ball,e.dist_eq] using hz⟩

theorem rigid_closedOccupied (e : Plane ≃ᵢ Plane) (s : Set Plane) :
    closedOccupied (e '' s) = e '' closedOccupied s := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [e.injective.mem_set_image]
  constructor
  · intro h
    obtain ⟨w,hw⟩ := mem_iUnion.mp h
    obtain ⟨z,hz,he⟩ := w.property
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,by simpa only [Metric.mem_closedBall,← he,e.dist_eq] using hw⟩
  · intro h
    obtain ⟨z,hz⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨⟨e z,⟨z,z.property,rfl⟩⟩,by simpa only [Metric.mem_closedBall,e.dist_eq] using hz⟩

theorem rigid_vacant (e : Plane ≃ᵢ Plane) (s : Set Plane) :
    (closedOccupied (e '' s))ᶜ = e '' (closedOccupied s)ᶜ := by
  rw [rigid_closedOccupied]
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  simp only [mem_compl_iff,e.injective.mem_set_image]

theorem measure_rectCross_permShift (lam : ℝ≥0) (O : Set Plane → Set Plane)
    (hm : ∀ lo hi j, MeasurableSet {ω : Sample | rectCross (O (sites ω)) lo hi j})
    (hO : ∀ (e : Plane ≃ᵢ Plane) s, O (e '' s) = e '' O s)
    (p : Equiv.Perm (Fin 2)) (v lo hi : Plane) (i : Fin 2) :
    processLaw lam {ω | rectCross (O (sites ω)) (permShift p v lo) (permShift p v hi) (p i)} =
      processLaw lam {ω | rectCross (O (sites ω)) lo hi i} := by
  let e := permShift p v
  have he := ConfigLaw.measure_rigid_sites lam e (E := fun s => rectCross (O s) (e lo) (e hi) (p i))
    (hm (e lo) (e hi) (p i))
  rw [← he]
  congr 1
  ext ω
  change rectCross (O (e '' sites ω)) (e lo) (e hi) (p i) ↔ _
  rw [hO]
  exact rectCross_permShift p v (O (sites ω)) lo hi i

private theorem permShift_axisCorner (i : Fin 2) (x y a b : ℝ) :
    permShift (Equiv.swap (0:Fin 2) i) (axisCorner i x y) (axisCorner 0 a b) =
      axisCorner i (x+a) (y+b) := by
  let p := Equiv.swap (0:Fin 2) i
  ext j
  obtain ⟨j,rfl⟩ := p.surjective j
  rw [show permShift (Equiv.swap (0:Fin 2) i) (axisCorner i x y) (axisCorner 0 a b) (p j) =
    (axisCorner 0 a b) j+(axisCorner i x y) (p j) from permShift_coord p _ _ j]
  have hp : p 0 = i := Equiv.swap_apply_left _ _
  by_cases hj : j = 0
  · subst j; simp [hp,add_comm]
  · have hn : p j ≠ i := by simpa only [← hp,p.injective.ne_iff] using hj
    simp [axisCorner_apply,hj,hn,add_comm]

theorem measure_axisCross_shift (lam : ℝ≥0) (O : Set Plane → Set Plane)
    (hm : ∀ lo hi j, MeasurableSet {ω : Sample | rectCross (O (sites ω)) lo hi j})
    (hO : ∀ (e : Plane ≃ᵢ Plane) s, O (e '' s) = e '' O s)
    (i : Fin 2) (x y a b : ℝ) :
    processLaw lam {ω | axisCross (O (sites ω)) i x (x+a) y (y+b)} =
      processLaw lam {ω | axisCross (O (sites ω)) 0 0 a 0 b} := by
  have h := measure_rectCross_permShift lam O hm hO (Equiv.swap (0:Fin 2) i)
    (axisCorner i x y) (axisCorner 0 0 0) (axisCorner 0 a b) 0
  simpa only [axisCross,permShift_axisCorner,add_zero,Equiv.swap_apply_left] using h

end OMA.S_mo_128912.Geometry
end

/- Module PhaseHarris -/
section
namespace OMA.S_mo_128912.Sprinkling

open MeasureTheory ProbabilityTheory Set Metric Bornology OMA.S_mo_128912.Geometry

open scoped ENNReal NNReal

def phase (b : Bool) (S : Set Plane) : Set Plane :=
  if b then openOccupied S else (closedOccupied S)ᶜ

theorem phase_rigid (b : Bool) (e : Plane ≃ᵢ Plane) (S : Set Plane) :
    phase b (e '' S)=e '' phase b S := by cases b <;> first | exact rigid_vacant _ _ | exact rigid_openOccupied _ _

theorem measurableSet_phase_rect (b : Bool) (lo hi : Plane) (i : Fin 2) :
    MeasurableSet {ω : Sample | rectCross (phase b (sites ω)) lo hi i} := by
  cases b
  · exact measurable_rectCross_vacant _ _ _
  · exact measurable_rectCross_openOccupied _ _ _

private theorem phase_monotone (b : Bool) (S T : Set Plane) (h : if b then S⊆T else T⊆S) :
    phase b S ⊆ phase b T := by
  cases b
  · exact compl_subset_compl.mpr (closedOccupied_mono h)
  · intro x hx
    obtain ⟨z,hz⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨z.val,h z.property⟩,hz⟩

private theorem phase_observed (b : Bool) (S U : Set Plane) {lo hi : Plane}
    (hU : cthickening (1/2) (crossingRectangle lo hi) ⊆ U) (i : Fin 2) :
    rectCross (phase b S) lo hi i ↔ rectCross (phase b (S∩U)) lo hi i := by
  have hpoint (x : Plane) (hx : x∈crossingRectangle lo hi) : x∈phase b S ↔ x∈phase b (S∩U) := by
    have keep (v : S) (hd : dist x v.val≤1/2) : v.val∈U :=
      hU (mem_cthickening_of_dist_le _ _ _ _ hx (by rwa [dist_comm]))
    cases b
    · apply not_congr
      constructor
      · intro h
        obtain ⟨v,hv⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨⟨v.val,v.property,keep v hv⟩,hv⟩
      · exact fun h => closedOccupied_mono inter_subset_left h
    · constructor
      · intro h
        obtain ⟨v,hv⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨⟨v.val,v.property,keep v (show dist x v.val<1/2 from hv).le⟩,hv⟩
      · exact fun h => phase_monotone true _ _ inter_subset_left h
  constructor <;> rintro ⟨a,b,ha,hb,g,hg⟩
  · exact ⟨a,b,ha,hb,g,fun x hx => ⟨(hpoint x (hg hx).2).mp (hg hx).1,(hg hx).2⟩⟩
  · exact ⟨a,b,ha,hb,g,fun x hx => ⟨(hpoint x (hg hx).2).mpr (hg hx).1,(hg hx).2⟩⟩

theorem decreasing_harris (l : ℝ≥0) (D : Set Plane) (hb : Bornology.IsBounded D) (E H : Set Plane → Prop)
    (em : MeasurableSet {ω : Sample | E (sites ω)}) (hm : MeasurableSet {ω : Sample | H (sites ω)})
    (ed : ∀ s t, s⊆t → E t → E s) (hd : ∀ s t, s⊆t → H t → H s)
    (eo : ∀ s, E s ↔ E (s∩D)) (ho : ∀ s, H s ↔ H (s∩D)) :
    processLaw l {ω | E (sites ω)} * processLaw l {ω | H (sites ω)} ≤
      processLaw l {ω | E (sites ω) ∧ H (sites ω)} := by
  let P := processLaw l
  let A := {ω : Sample | E (sites ω)}
  let B := {ω : Sample | H (sites ω)}
  have h := Colors.poisson_harris l D hb (fun s => ¬E s) (fun s => ¬H s) em.compl hm.compl
    (fun s t hst he => fun ht => he (ed s t hst ht)) (fun s t hst hh => fun ht => hh (hd s t hst ht))
    (fun s => not_congr (eo s)) (fun s => not_congr (ho s))
  change P Aᶜ *P Bᶜ ≤ P (Aᶜ∩Bᶜ) at h
  have hr := ENNReal.toReal_mono (measure_ne_top _ _) h
  rw [ENNReal.toReal_mul,←compl_union] at hr
  change P.real Aᶜ *P.real Bᶜ ≤ P.real (A∪B)ᶜ at hr
  rw [measureReal_compl em,measureReal_compl hm,measureReal_compl (em.union hm),probReal_univ] at hr
  have hi := measureReal_union_add_inter (μ:=P) (s:=A) (t:=B) hm (measure_ne_top _ _) (measure_ne_top _ _)
  apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) (measure_ne_top _ _)).mp
  rw [ENNReal.toReal_mul]
  change P.real A * P.real B ≤ P.real (A∩B)
  linarith

theorem phase_rectangles_product {ι : Type*} [Fintype ι] (l : ℝ≥0) (b : Bool)
    (lo hi : ι → Plane) (j : ι → Fin 2) :
    (∏ i, processLaw l {ω | rectCross (phase b (sites ω)) (lo i) (hi i) (j i)}) ≤
      processLaw l {ω | ∀ i, rectCross (phase b (sites ω)) (lo i) (hi i) (j i)} := by
  classical
  let E (i : ι) (s : Set Plane) := rectCross (phase b s) (lo i) (hi i) (j i)
  let D (i : ι) := cthickening (1/2) (crossingRectangle (lo i) (hi i))
  let U := ⋃ i, D i
  have bu : Bornology.IsBounded U := isBounded_iUnion.mpr fun i => (isCompact_crossingRectangle _ _).isBounded.cthickening
  have hloc (i : ι) (s : Set Plane) : E i s ↔ E i (s∩U) := phase_observed b s U (subset_iUnion D i) _
  have monot (i : ι) (s t : Set Plane) (hst : if b then s⊆t else t⊆s) :
      E i s → E i t := rectCross_mono (phase_monotone b s t hst)
  have hm (i : ι) := measurableSet_phase_rect b (lo i) (hi i) (j i)
  have aux (I : Finset ι) : MeasurableSet {ω : Sample | ∀ i∈I, E i (sites ω)} ∧
      (∏ i∈I,processLaw l {ω | E i (sites ω)}) ≤ processLaw l {ω | ∀ i∈I, E i (sites ω)} := by
    induction I using Finset.induction_on with
    | empty => simp
    | insert i I hi ih =>
      have he : {ω : Sample | ∀ j∈insert i I, E j (sites ω)} = {ω | E i (sites ω) ∧ ∀ j∈I,E j (sites ω)} := by
        ext ω; simp
      rw [he,Finset.prod_insert hi]
      refine ⟨(hm i).inter ih.1,?_⟩
      apply (mul_le_mul_right ih.2 (processLaw l {ω | E i (sites ω)})).trans
      cases b with
      | false =>
        exact decreasing_harris l U bu (E i) (fun s => ∀ k∈I,E k s) (hm i) ih.1 (fun s t h => monot i t s h)
          (fun s t h hh j hj => monot j t s h (hh j hj)) (hloc i)
          (fun s => forall_congr' fun k => forall_congr' fun _ => hloc k s)
      | true =>
        exact Colors.poisson_harris l U bu (E i) (fun s => ∀ k∈I,E k s) (hm i) ih.1 (fun s t h => monot i s t h)
          (fun s t h hh j hj => monot j s t h (hh j hj)) (hloc i)
          (fun s => forall_congr' fun k => forall_congr' fun _ => hloc k s)
  simpa [E] using (aux Finset.univ).2

end OMA.S_mo_128912.Sprinkling
end

/- Module AspectRatio -/
section
namespace OMA.S_mo_128912.Sprinkling

open MeasureTheory ProbabilityTheory Set Metric OMA.S_mo_128912.Geometry

open scoped ENNReal NNReal

noncomputable def phaseAxisProb (l : ℝ≥0) (b : Bool) (i : Fin 2) (x y s t : ℝ) : ℝ≥0∞ :=
  processLaw l {ω | axisCross (phase b (sites ω)) i x (x+s) y (y+t)}

def aspectAt (l : ℝ≥0) (b : Bool) (r a : ℝ) (c : ℝ≥0∞) : Prop :=
  ∀ i x y, c ≤ phaseAxisProb l b i x y (a*r) r

theorem aspectAt_of_origin (l : ℝ≥0) (b : Bool) (r a : ℝ) (c : ℝ≥0∞)
    (h : c ≤ phaseAxisProb l b 0 0 0 (a*r) r) : aspectAt l b r a c := by
  intro i x y
  unfold phaseAxisProb at *
  rw [measure_axisCross_shift l (phase b) (measurableSet_phase_rect b) (phase_rigid b) i x y (a*r) r]
  simpa only [zero_add] using h

theorem aspectAt_extend (l : ℝ≥0) (b : Bool) (r d : ℝ) (hr : 0<r) (hd : 0≤d) (c : ℝ≥0∞)
    (h : aspectAt l b r (1+d) c) : aspectAt l b r (1+2*d) (c^3) := by
  intro i x y
  let j := i.rev
  have hij : i≠j := by fin_cases i <;> decide
  let a := x+d*r
  let w := (1+d)*r
  let z := a+w
  let f : Fin 3 → Fin 2 := ![i,i,j]
  let lo : Fin 3 → Plane := ![axisCorner i x y,axisCorner i a y,axisCorner j y a]
  let hi : Fin 3 → Plane := ![axisCorner i (x+w) (y+r),axisCorner i z (y+r),axisCorner j (y+w) (a+r)]
  let E (k : Fin 3) (s : Set Plane) := rectCross (phase b s) (lo k) (hi k) (f k)
  have hE (k : Fin 3) : c ≤ processLaw l {ω | E k (sites ω)} := by
    fin_cases k
    · exact h i x y
    · exact h i a y
    · exact h j y a
  have hz : z=x+(1+2*d)*r := by dsimp [z,a,w]; ring
  have hw : a+r=x+w := by dsimp [a,w]; ring
  have hpos : 0≤d*r := mul_nonneg hd hr.le
  have hconnect (s : Set Plane) (he : ∀ k, E k s) :
      axisCross (phase b s) i x (x+(1+2*d)*r) y (y+r) := by
    have h0 : axisCross (phase b s) i x (x+w) y (y+r) := he 0
    have h1 : axisCross (phase b s) i a z y (y+r) := he 1
    have h2 : axisCross (phase b s) j y (y+w) a (a+r) := he 2
    rw [hw] at h2
    have h3 := axisCross_shorten h2 (l':=y) (r':=y+r) le_rfl (by linarith)
      (by dsimp [w]; nlinarith)
    rw [←hz]
    apply axisCross_glue hij _ _ _ (by linarith) h0 h1 h3
    · dsimp [a]; linarith
    · linarith
    · dsimp [z,a,w]; nlinarith
  calc
    c^3 = ∏ _k : Fin 3, c := by simp
    _ ≤ ∏ k : Fin 3, processLaw l {ω | E k (sites ω)} := Finset.prod_le_prod' (fun k _ => hE k)
    _ ≤ processLaw l {ω | ∀ k, E k (sites ω)} := phase_rectangles_product l b lo hi f
    _ ≤ _ := measure_mono (fun ω h => hconnect _ h)

theorem aspectAt_five_of_two (l : ℝ≥0) (b : Bool) {r : ℝ} (hr : 0<r) (c : ℝ≥0∞)
    (h : c ≤ phaseAxisProb l b 0 0 0 (2*r) r) : aspectAt l b r 5 (c^9) := by
  have h2 := aspectAt_of_origin l b r 2 c h
  have h3 := aspectAt_extend l b r 1 hr (by norm_num) c (by norm_num; exact h2)
  have h5 := aspectAt_extend l b r 2 hr (by norm_num) (c^3) (by norm_num at h3 ⊢; exact h3)
  norm_num at h5
  simpa [←pow_mul] using h5

private theorem contained_box_cross {O : Set Plane} {lo hi : Plane} (i : Fin 2) {r : ℝ} (hr : 0<r)
    (hw : ∀ k, r≤hi k-lo k ∧ hi k-lo k≤5*r)
    (h : axisCross O i (lo i) (lo i+5*r) (lo i.rev) (lo i.rev+r)) : rectCross O lo hi i := by
  have hs := axisCross_shorten h (l':=lo i) (r':=hi i) le_rfl (by linarith [(hw i).1]) (by linarith [(hw i).2])
  obtain ⟨a,b,ha,hb,γ,hγ⟩ := hs
  refine ⟨a,b,by simpa using ha,by simpa using hb,γ,?_⟩
  intro v hv
  refine ⟨(hγ hv).1,?_⟩
  intro k
  have hl := ((hγ hv).2 k).1
  have hh := ((hγ hv).2 k).2
  by_cases he : k=i
  · subst k; simpa using And.intro hl hh
  · have hrev : k=i.rev := by fin_cases i <;> fin_cases k <;> simp_all
    simp only [axisCorner_apply,if_neg he] at hl hh
    have hvwidth : r≤hi k-lo k := (hw k).1
    rw [←hrev] at hl hh
    exact ⟨hl,by linarith⟩

def canonicalTwo (l : ℝ≥0) : Prop := ∃ c : ℝ, 0<c ∧ ∃ L : ℕ,
  ∀ r : ℝ, (L:ℝ)≤r → ∀ b : Bool, ENNReal.ofReal c ≤ phaseAxisProb l b 0 0 0 (2*r) r

theorem rectangleBound_of_canonicalTwo (l : ℝ≥0) (h : canonicalTwo l) : twoColorRectangleBound l := by
  obtain ⟨c,hc,L,hL⟩ := h
  refine ⟨c^9,pow_pos hc _,L+1,?_⟩
  intro r hr lo hi i hw
  have hr' : (L:ℝ)+1≤r := by exact_mod_cast hr
  have hpos : 0<r := by linarith [Nat.cast_nonneg (α:=ℝ) L]
  have bound (b : Bool) : c^9 ≤ (processLaw l).real {ω | rectCross (phase b (sites ω)) lo hi i} := by
    have h5 := aspectAt_five_of_two l b hpos (ENNReal.ofReal c) (hL r (by linarith) b) i (lo i) (lo i.rev)
    have hmeasure : phaseAxisProb l b i (lo i) (lo i.rev) (5*r) r ≤
        processLaw l {ω | rectCross (phase b (sites ω)) lo hi i} :=
      measure_mono (fun ω h => contained_box_cross i hpos hw h)
    have he := ENNReal.toReal_mono (measure_ne_top _ _) (h5.trans hmeasure)
    simpa only [ENNReal.toReal_pow,ENNReal.toReal_ofReal hc.le,measureReal_def] using he
  exact ⟨bound true,bound false⟩

end OMA.S_mo_128912.Sprinkling
end

/- Module RectangleApplications -/
section
namespace OMA.S_mo_128912.Sprinkling.KST

open MeasureTheory ProbabilityTheory Set Metric OMA.S_mo_128912.Geometry

open scoped NNReal ENNReal

def platformCross (O : Set Plane) (w h : ℝ) :=
  ∃ a d : Plane, a 0=0 ∧ d 0=w ∧ ∃ γ : Path a d,
    range γ ⊆ O ∩ {z | ∀ j : Fin 2, 0 ≤ z j ∧ z j ≤ (!₂[w,h] : Plane) j}

theorem platformCross_iff (O : Set Plane) (w h : ℝ) :
    platformCross O w h ↔ axisCross O 0 0 w 0 h := by
  have h0 : axisCorner 0 0 0 = 0 := by ext j; simp [axisCorner_apply]
  have h1 : axisCorner 0 w h = (!₂[w,h] : Plane) := by ext j; fin_cases j <;> rfl
  unfold platformCross axisCross rectCross crossingRectangle
  rw [h0,h1]
  rfl

noncomputable def platformProb (l : ℝ≥0) (b : Bool) (w h : ℝ) :=
  (processLaw l).real {ω | platformCross (phase b (sites ω)) w h}

def platformWeak : Prop := ∀ l : ℝ≥0, 0<l → ∀ b : Bool,
  (∀ r : ℝ, 32 ≤ r → 1/100 ≤ platformProb l b r (4*r)) →
  ∃ c : ℝ, 0<c ∧ ∀ r : ℝ, 2 ≤ r → c ≤ platformProb l b (2*r) r

theorem platformProb_eq (l : ℝ≥0) (b : Bool) (w h : ℝ) :
    platformProb l b w h = (phaseAxisProb l b 0 0 0 w h).toReal := by
  simp only [platformProb,phaseAxisProb,measureReal_def,platformCross_iff,zero_add]

theorem critical_rectangles_from_weak (hweak : platformWeak) (l : ℝ≥0) (hl : 0<l)
    (heasy : ∀ r : ℝ, 32≤r → 1/100 ≤ platformProb l true r (4*r) ∧
      1/100 ≤ platformProb l false r (4*r)) : twoColorRectangleBound l := by
  obtain ⟨x,hx,hX⟩ := hweak l hl true (fun r hr => (heasy r hr).1)
  obtain ⟨y,hy,hY⟩ := hweak l hl false (fun r hr => (heasy r hr).2)
  apply rectangleBound_of_canonicalTwo
  refine ⟨min x y,lt_min hx hy,2,fun r hr b => ?_⟩
  have hlow : min x y ≤ platformProb l b (2*r) r := by
    cases b
    · exact (min_le_right _ _).trans (hY r (by exact_mod_cast hr))
    · exact (min_le_left _ _).trans (hX r (by exact_mod_cast hr))
  rw [platformProb_eq] at hlow
  exact (ENNReal.ofReal_le_ofReal hlow).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))

end OMA.S_mo_128912.Sprinkling.KST
end

theorem OMA.solution : OMA.R_mo_128912_R1_H4_R1_H2_R2_H1_R1.H2 := by
  exact OMA.S_mo_128912.Sprinkling.KST.critical_rectangles_from_weak

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
