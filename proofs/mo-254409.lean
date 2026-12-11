import OMAStatements.S_mo_254409
import Mathlib

-- Problem: mo-254409
-- Upstream: https://mathoverflow.net/questions/254409
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_254409

open Set MeasureTheory OMA.S_mo_254409
open scoped ENNReal unitInterval

private theorem exists_cube_map {B : Set ℂ} (hB : IsCompact B) (hunc : ¬B.Countable)
    (k : ℕ) : ∃ u : C(ℂ, Fin k → I), SurjOn u B univ := by
  obtain ⟨f, hfB, hfc, hfi⟩ :=
    hB.isClosed.exists_nat_bool_injection_of_not_countable hunc
  obtain ⟨g, hgc, hgs⟩ :=
    exists_nat_bool_continuous_surjective_of_compact (Fin k → I)
  obtain ⟨u, hu⟩ := ContinuousMap.exists_extension' (hfc.isClosedEmbedding hfi) ⟨g, hgc⟩
  refine ⟨u, ?_⟩
  intro v _
  obtain ⟨x, rfl⟩ := hgs v
  exact ⟨f x, hfB (mem_range_self x), congrFun hu x⟩

private theorem phase_norm (a : I) : ‖phase a‖ = 1 := by
  have ha0 : (0 : ℝ) ≤ a := a.property.1
  have ha1 : (a : ℝ) ≤ 1 := a.property.2
  have hrad : 0 ≤ 1 - (a : ℝ) ^ 2 := by nlinarith
  have hsq : ‖phase a‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, phase, Complex.normSq_mk, ← sq, ← sq, Real.sq_sqrt hrad]
    ring
  nlinarith [norm_nonneg (phase a)]

private theorem phase_continuous : Continuous phase := by
  change Continuous (fun a : I =>
    Complex.equivRealProdCLM.symm (Real.sqrt (1 - (a : ℝ) ^ 2), (a : ℝ)))
  exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop)

private theorem fiber_isometry {k : ℕ} [NeZero k] (v : Fin k → I) :
    Isometry (rotateFiber v) := by
  apply Isometry.of_dist_eq
  intro z w
  simp [rotateFiber, dist_eq_norm, ← mul_sub, phase_norm]

private theorem placement_embedding {k : ℕ} [NeZero k] {B F : Set ℂ}
    (hB : IsCompact B) (hF : IsCompact F) (u : C(ℂ, Fin k → I)) :
    Topology.IsEmbedding (placement (B := B) (F := F) u) := by
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let : CompactSpace F := isCompact_iff_compactSpace.mp hF
  have hbase : Continuous (fun p : B × F => u (p.1 : ℂ)) :=
    u.continuous.comp (continuous_subtype_val.comp continuous_fst)
  have hcoord (i : Fin k) : Continuous (fun p : B × F => phase (u (p.1 : ℂ) i)) :=
    phase_continuous.comp ((continuous_apply i).comp hbase)
  have hc : Continuous (placement (B := B) (F := F) u) := by
    exact (continuous_subtype_val.comp continuous_fst).prodMk
      (((hcoord 0).mul (continuous_subtype_val.comp continuous_snd)).prodMk
        (continuous_pi hcoord))
  refine (hc.isClosedEmbedding ?_).isEmbedding
  intro p q hpq
  have hb : p.1 = q.1 := Subtype.ext (congrArg Prod.fst hpq)
  refine Prod.ext hb (Subtype.ext ?_)
  have hz : rotateFiber (u (p.1 : ℂ)) (p.2 : ℂ) =
      rotateFiber (u (q.1 : ℂ)) (q.2 : ℂ) := congrArg Prod.snd hpq
  rw [← hb] at hz
  exact (fiber_isometry _).injective hz

private theorem dimH_total_ge {k : ℕ} [NeZero k] {B F : Set ℂ}
    {u : C(ℂ, Fin k → I)} (hu : SurjOn u B univ) (hF : F.Nonempty) :
    (k : ℝ≥0∞) ≤ dimH (total B F u) := by
  let project : ℂ × (ℂ × (Fin k → ℂ)) → (Fin k → ℝ) := fun p i => (p.2.2 i).im
  have hproject : LipschitzWith 1 project := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one, one_mul]
    refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
    have hi : dist (project x i) (project y i) ≤ dist (x.2.2 i) (y.2.2 i) := by
      simpa only [project, dist_eq_norm, Real.norm_eq_abs, Complex.sub_im] using
        Complex.abs_im_le_norm (x.2.2 i - y.2.2 i)
    exact hi.trans ((dist_le_pi_dist _ _ i).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  let center : Fin k → ℝ := fun _ => 1 / 2
  have hball : Metric.ball center (1 / 2 : ℝ) ⊆ project '' total B F u := by
    intro v hv
    have hdist := (dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)).1 hv
    have hunit (i : Fin k) : v i ∈ I := by
      have hi := hdist i
      change dist (v i) (1 / 2 : ℝ) < 1 / 2 at hi
      rw [Real.dist_eq, abs_lt] at hi
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
    obtain ⟨b, hb, hbu⟩ := hu (mem_univ (fun i => (⟨v i, hunit i⟩ : I)))
    obtain ⟨z, hz⟩ := hF
    let p : B × F := (⟨b, hb⟩, ⟨z, hz⟩)
    refine ⟨placement u p, mem_range_self p, ?_⟩
    funext i
    change ((u b i : I) : ℝ) = v i
    rw [hbu]
  rw [← Real.dimH_ball_pi_fin center (by norm_num : (0 : ℝ) < 1 / 2)]
  exact (dimH_mono hball).trans (hproject.dimH_image_le _)

private theorem dimH_complex_le (s : Set ℂ) : dimH s ≤ 2 := by
  simpa only [Real.dimH_univ_eq_finrank, Complex.finrank_real_complex, Nat.cast_ofNat] using
    (dimH_mono (subset_univ s))

private theorem dimH_complex_prod_le (s : Set (ℂ × ℂ)) : dimH s ≤ 4 := by
  simpa only [Real.dimH_univ_eq_finrank, Module.finrank_prod, Complex.finrank_real_complex,
    Nat.reduceAdd, Nat.cast_ofNat] using (dimH_mono (subset_univ s))

end OMA.Aux_mo_254409

open Set MeasureTheory OMA.S_mo_254409 OMA.Aux_mo_254409 in
open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_254409.main := by
  intro B F hB hunc hF hne n
  obtain ⟨u, hu⟩ := exists_cube_map hB hunc (n + 5)
  have he := placement_embedding hB hF u
  have hd := dimH_total_ge hu hne
  have hlarge : (4 : ℝ≥0∞) < dimH (total B F u) :=
    (show (4 : ℝ≥0∞) < ((n + 5 : ℕ) : ℝ≥0∞) by
      exact_mod_cast (show 4 < n + 5 by omega)).trans_le hd
  refine ⟨u, fun x => fiber_isometry (u x), ⟨he.toHomeomorph, fun _ => rfl⟩, ?_, ?_, ?_⟩
  · simpa only [Nat.cast_add, Nat.cast_ofNat] using hd
  · apply lt_of_le_of_lt _ hlarge
    calc
      dimH B + dimH F ≤ (2 : ℝ≥0∞) + 2 := add_le_add (dimH_complex_le B) (dimH_complex_le F)
      _ = 4 := by norm_num
  · exact (dimH_complex_prod_le _).trans_lt hlarge
