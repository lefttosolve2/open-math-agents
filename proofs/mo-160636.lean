import OMAStatements.S_mo_160636
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.Banach

/- Crux. For every infinite-dimensional complete complex inner product space H and every
bounded complex-linear operator D on H, there exists z : ℂ such that for every finite-dimensional
subspace E of H and every ε > 0 there are unit vectors x, y in Eᗮ satisfying
‖(z • 1 - D) x‖ < ε and ‖(z • 1 - D).adjoint y‖ < ε. -/

open Filter Set Metric
open scoped Topology InnerProductSpace BigOperators NNReal

namespace OMA
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def compactIdeal (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Ideal (H →L[ℂ] H) where
  carrier := {T | IsCompactOperator T}
  zero_mem' := isCompactOperator_zero
  add_mem' ha hb := ha.add hb
  smul_mem' T _ h := h.clm_comp T

private instance compactIdeal_twoSided : (compactIdeal H).IsTwoSided where
  mul_mem_of_left := fun T h => h.comp_clm T

private instance compactIdeal_closed : IsClosed (compactIdeal H : Set (H →L[ℂ] H)) :=
  isClosed_setOf_isCompactOperator

private abbrev Calkin (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  (H →L[ℂ] H) ⧸ compactIdeal H

private def calkinMk : (H →L[ℂ] H) →ₐ[ℂ] Calkin H :=
  Ideal.Quotient.mkₐ ℂ (compactIdeal H)

private instance calkinNormedRing : NormedRing (Calkin H) where
  __ := (inferInstance : NormedAddCommGroup (Calkin H))
  __ := (inferInstance : Ring (Calkin H))
  norm_mul_le x y := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have hlim := ((nhds_basis_ball.prod_nhds nhds_basis_ball).tendsto_iff nhds_basis_ball).mp
      (continuous_mul.tendsto (‖x‖, ‖y‖)) ε hε
    simp only [Set.mem_prod, mem_ball, and_imp, Prod.forall, Prod.exists] at hlim
    obtain ⟨δ₁, δ₂, ⟨h₁, h₂⟩, h⟩ := hlim
    obtain ⟨a, ha, han⟩ := Submodule.Quotient.norm_mk_lt x h₁
    obtain ⟨b, hb, hbn⟩ := Submodule.Quotient.norm_mk_lt y h₂
    change calkinMk a = x at ha
    change calkinMk b = y at hb
    have ha' : ‖x‖ ≤ ‖a‖ := ha ▸ Submodule.Quotient.norm_mk_le (compactIdeal H) a
    have hb' : ‖y‖ ≤ ‖b‖ := hb ▸ Submodule.Quotient.norm_mk_le (compactIdeal H) b
    simp only [dist, abs_sub_lt_iff] at h
    have hh := (h ‖a‖ ‖b‖ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).1
    have hxy : ‖x * y‖ ≤ ‖a‖ * ‖b‖ := by
      rw [← ha, ← hb, ← map_mul]
      exact (Submodule.Quotient.norm_mk_le (compactIdeal H) (a * b)).trans (norm_mul_le a b)
    linarith

private instance calkinNormedAlgebra : NormedAlgebra ℂ (Calkin H) where
  __ := (inferInstance : Algebra ℂ (Calkin H))
  norm_smul_le := norm_smul_le

private theorem isUnit_of_left_inverse_of_closure {A : Type*} [NormedRing A] [CompleteSpace A]
    {a b : A} (h : b * a = 1) (ha : a ∈ closure {u : A | IsUnit u}) : IsUnit a := by
  have hopen : IsOpen {u : A | IsUnit (b * u)} :=
    Units.isOpen.preimage (continuous_const.mul continuous_id)
  obtain ⟨u, hub, hu⟩ := mem_closure_iff.mp ha _ hopen (by simp [h])
  have hb : IsUnit b := by
    rcases hu with ⟨u, rfl⟩
    simpa only [mul_assoc, Units.mul_inv, mul_one] using hub.mul u⁻¹.isUnit
  rcases hb with ⟨b, rfl⟩
  have hba : IsUnit ((b : A) * a) := h.symm ▸ isUnit_one
  simpa only [← mul_assoc, Units.inv_mul, one_mul] using b⁻¹.isUnit.mul hba

private theorem isUnit_of_right_inverse_of_closure {A : Type*} [NormedRing A] [CompleteSpace A]
    {a b : A} (h : a * b = 1) (ha : a ∈ closure {u : A | IsUnit u}) : IsUnit a := by
  have hopen : IsOpen {u : A | IsUnit (u * b)} :=
    Units.isOpen.preimage (continuous_id.mul continuous_const)
  obtain ⟨u, hub, hu⟩ := mem_closure_iff.mp ha _ hopen (by simp [h])
  have hb : IsUnit b := by
    rcases hu with ⟨u, rfl⟩
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using u⁻¹.isUnit.mul hub
  rcases hb with ⟨b, rfl⟩
  have hab : IsUnit (a * (b : A)) := h.symm ▸ isUnit_one
  simpa only [mul_assoc, Units.mul_inv, mul_one] using hab.mul b⁻¹.isUnit

private theorem left_inverse_mod_projection (T : H →L[ℂ] H) (E : Submodule ℂ H)
    [FiniteDimensional ℂ E] {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x ∈ Eᗮ, ‖x‖ = 1 → ε ≤ ‖T x‖) :
    ∃ L : H →L[ℂ] H, L * T - 1 = (L * T - 1) * E.starProjection := by
  let f := T.domRestrict Eᗮ
  have hbound (x : Eᗮ) : ε * ‖x‖ ≤ ‖f x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    · have hn : ‖(x : H)‖ ≠ 0 := by exact norm_ne_zero_iff.mpr (Subtype.coe_injective.ne hx)
      have hunit : ‖((‖(x : H)‖⁻¹ : ℝ) : ℂ) • (x : H)‖ = 1 := by
        simp [norm_smul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), hn]
      have hh := h _ (Eᗮ.smul_mem ((‖(x : H)‖⁻¹ : ℝ) : ℂ) x.property) hunit
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), ← div_eq_inv_mul] at hh
      have hnpos : 0 < ‖(x : H)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
      exact (le_div_iff₀ hnpos).mp hh
  let c : ℝ≥0 := ⟨ε⁻¹, inv_nonneg.mpr hε.le⟩
  have hf : AntilipschitzWith c f := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    change ‖x - y‖ ≤ ε⁻¹ * ‖f (x - y)‖
    rw [le_inv_mul_iff₀ hε]
    exact hbound _
  have hclosed := hf.isClosed_range f.uniformContinuous
  letI : CompleteSpace f.range := hf.completeSpace_range_clm
  let e := f.equivRange hf.injective hclosed
  let L : H →L[ℂ] H := Eᗮ.subtypeL.comp
    (e.symm.toContinuousLinearMap.comp f.range.orthogonalProjectionOnto)
  refine ⟨L, ?_⟩
  have hL (x : Eᗮ) : L (T x) = x := by
    change (↑(e.symm (f.range.orthogonalProjectionOnto (f x))) : H) = x
    have he : f.range.orthogonalProjectionOnto (f x) = e x := by
      exact f.range.orthogonalProjectionOnto_mem_subspace_eq_self (e x)
    rw [he, e.symm_apply_apply]
  ext x
  have hx := hL ⟨x - E.starProjection x, E.sub_starProjection_mem_orthogonal x⟩
  change L (T (x - E.starProjection x)) = x - E.starProjection x at hx
  change L (T x) - x = L (T (E.starProjection x)) - E.starProjection x
  simp only [map_sub] at hx
  calc
    _ = (L (T x) - L (T (E.starProjection x))) - (x - E.starProjection x) +
        (L (T (E.starProjection x)) - E.starProjection x) := by abel
    _ = _ := by rw [hx, sub_self, zero_add]

private theorem calkinMk_eq_zero_iff {T : H →L[ℂ] H} :
    calkinMk T = 0 ↔ IsCompactOperator T := Ideal.Quotient.eq_zero_iff_mem

private theorem joint_approximate (hH : ¬ FiniteDimensional ℂ H) (D : H →L[ℂ] H) :
    ∃ z : ℂ, ∀ (E : Submodule ℂ H), FiniteDimensional ℂ E → ∀ ε > 0,
      (∃ x ∈ Eᗮ, ‖x‖ = 1 ∧ ‖(z • (1 : H →L[ℂ] H) - D) x‖ < ε) ∧
      (∃ y ∈ Eᗮ, ‖y‖ = 1 ∧ ‖(z • (1 : H →L[ℂ] H) - D).adjoint y‖ < ε) := by
  haveI : Nontrivial (Calkin H) := ⟨⟨1, 0, by
    intro h
    have hc : IsCompactOperator (1 : H →L[ℂ] H) :=
      calkinMk_eq_zero_iff.mp ((map_one calkinMk).trans h)
    exact hH (isCompactOperator_id_iff_finiteDimensional.mp hc)⟩⟩
  let d := calkinMk D
  have hs : IsCompact (spectrum ℂ d) := spectrum.isCompact d
  have hproper : spectrum ℂ d ≠ univ := by
    intro h
    have huniv : IsCompact (univ : Set ℂ) := h ▸ hs
    exact NormedSpace.unbounded_univ ℂ ℂ huniv.isBounded
  obtain ⟨z, hz⟩ := nonempty_frontier_iff.mpr ⟨spectrum.nonempty d, hproper⟩
  let T : H →L[ℂ] H := z • (1 : H →L[ℂ] H) - D
  have hT : calkinMk T = algebraMap ℂ (Calkin H) z - d := by
    simp [T, d, Algebra.algebraMap_eq_smul_one]
  have hnot : ¬ IsUnit (calkinMk T) := by
    have hspec := frontier_subset_closure hz
    rw [hs.isClosed.closure_eq] at hspec
    rw [hT, ← spectrum.mem_resolventSet_iff]
    exact hspec
  have hcl : calkinMk T ∈ closure {u : Calkin H | IsUnit u} := by
    have hz' : z ∈ closure (resolventSet ℂ d) :=
      by
        apply frontier_subset_closure
        rwa [spectrum, frontier_compl] at hz
    rw [hT]
    have hf : Continuous (fun w : ℂ => algebraMap ℂ (Calkin H) w - d) :=
      (continuous_algebraMap ℂ (Calkin H)).sub continuous_const
    exact closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact spectrum.mem_resolventSet_iff.mp hw)
      (mem_closure_image (f := fun w : ℂ => algebraMap ℂ (Calkin H) w - d)
        hf.continuousAt hz')
  refine ⟨z, fun E hE ε hε => ⟨?_, ?_⟩⟩
  · by_contra! h
    obtain ⟨L, hL⟩ := left_inverse_mod_projection T E hε h
    have hp : IsCompactOperator E.starProjection :=
      (isCompactOperator_of_locallyCompactSpace_dom E.orthogonalProjectionOnto).clm_comp E.subtypeL
    have hp0 := calkinMk_eq_zero_iff.mpr hp
    have he := congrArg calkinMk hL
    simp only [map_sub, map_mul, map_one, hp0, mul_zero, sub_eq_zero] at he
    exact hnot (isUnit_of_left_inverse_of_closure he hcl)
  · by_contra! h
    obtain ⟨L, hL⟩ := left_inverse_mod_projection T.adjoint E hε h
    have hp : IsCompactOperator E.starProjection :=
      (isCompactOperator_of_locallyCompactSpace_dom E.orthogonalProjectionOnto).clm_comp E.subtypeL
    have hp0 := calkinMk_eq_zero_iff.mpr hp
    change L * star T - 1 = (L * star T - 1) * E.starProjection at hL
    have he := congrArg (fun v : H →L[ℂ] H => calkinMk (star v)) hL
    simp only [star_mul, star_sub, star_star, star_one, isStarProjection_starProjection.isSelfAdjoint.star_eq,
      map_sub, map_mul, map_one, hp0, zero_mul, sub_eq_zero] at he
    exact hnot (isUnit_of_right_inverse_of_closure he hcl)

end
end OMA
open Filter Set Metric
open scoped Topology InnerProductSpace BigOperators NNReal ENNReal

namespace OMA
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private structure OrthoPair (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  n : ℕ
  e : Fin n → H
  f : Fin n → H
  he : Orthonormal ℂ e
  hf : Orthonormal ℂ f

private instance : Nonempty (OrthoPair H) :=
  ⟨⟨0, Fin.elim0, Fin.elim0, by simp [orthonormal_iff_ite], by simp [orthonormal_iff_ite]⟩⟩

private def sample (p : ℝ) (t : OrthoPair H) :
    (H →L[ℂ] H) →L[ℂ] PiLp (ENNReal.ofReal p) (fun _ : Fin t.n => ℂ) where
  toFun A := WithLp.toLp _ (fun i => inner ℂ (t.e i) (A (t.f i)))
  map_add' A B := by ext i; simp [inner_add_right]
  map_smul' c A := by ext i; simp [inner_smul_right]
  cont := (PiLp.continuous_toLp _ _).comp
    (continuous_pi fun i => continuous_const.inner (continuous_eval_const _))

private theorem sample_norm (p : ℝ) (hp : 1 ≤ p) (t : OrthoPair H) (A : H →L[ℂ] H) :
    ‖sample p t A‖ = (∑ i, ‖inner ℂ (t.e i) (A (t.f i))‖ ^ p) ^ p⁻¹ := by
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have hreal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp'.le
  have hh : 0 < (ENNReal.ofReal p).toReal := by rwa [hreal]
  rw [PiLp.norm_eq_sum hh, hreal, one_div]
  rfl

private theorem schatten_iff_sample (p : ℝ) (hp : 1 ≤ p) (A : H →L[ℂ] H) :
    S_mo_160636.IsSchatten H p A ↔ BddAbove (Set.range fun t : OrthoPair H => ‖sample p t A‖) := by
  have hp' : 0 < p := zero_lt_one.trans_le hp
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨(max C 0) ^ p⁻¹, ?_⟩
    rintro _ ⟨t, rfl⟩
    change ‖sample p t A‖ ≤ _
    rw [sample_norm p hp]
    apply Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
      _ (inv_nonneg.mpr hp'.le)
    apply le_max_of_le_left
    exact hC ⟨t.n, t.e, t.f, t.he, t.hf, rfl⟩
  · rintro ⟨C, hC⟩
    refine ⟨(max C 0) ^ p, ?_⟩
    rintro _ ⟨n, e, f, he, hf, rfl⟩
    have ht : ‖sample p ⟨n, e, f, he, hf⟩ A‖ ≤ max C 0 :=
      le_max_of_le_left (hC ⟨_, rfl⟩)
    have hh := Real.rpow_le_rpow (norm_nonneg _) ht hp'.le
    rw [sample_norm p hp, Real.rpow_inv_rpow (Finset.sum_nonneg
      fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hp'.ne'] at hh
    exact hh

private def schattenSub (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (p : ℝ) (hp : 1 ≤ p) : Submodule ℂ (H →L[ℂ] H) where
  carrier := {A | BddAbove (Set.range fun t : OrthoPair H => ‖sample p t A‖)}
  zero_mem' := by
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    simp
  add_mem' := by
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    rintro A B ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    rintro _ ⟨t, rfl⟩
    change ‖sample p t (A + B)‖ ≤ _
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (ha ⟨t, rfl⟩) (hb ⟨t, rfl⟩))
  smul_mem' := by
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    rintro c A ⟨a, ha⟩
    refine ⟨‖c‖ * a, ?_⟩
    rintro _ ⟨t, rfl⟩
    change ‖sample p t (c • A)‖ ≤ _
    rw [map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (ha ⟨t, rfl⟩) (norm_nonneg _)

private theorem schattenSub_mem_iff {p : ℝ} (hp : 1 ≤ p) (A : H →L[ℂ] H) :
    A ∈ schattenSub H p hp ↔ S_mo_160636.IsSchatten H p A :=
  (schatten_iff_sample p hp A).symm

private def Schatten (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (p : ℝ) (hp : 1 ≤ p) := ↥(schattenSub H p hp)

section Norm

variable {p : ℝ} {hp : 1 ≤ p}

private instance : AddCommGroup (Schatten H p hp) :=
  inferInstanceAs (AddCommGroup ↥(schattenSub H p hp))

private instance : Module ℂ (Schatten H p hp) :=
  inferInstanceAs (Module ℂ ↥(schattenSub H p hp))

private def schattenNorm (a : Schatten H p hp) : ℝ :=
  max ‖a.1‖ (⨆ t : OrthoPair H, ‖sample p t a.1‖)

private theorem sample_le_schattenNorm (a : Schatten H p hp) (t : OrthoPair H) :
    ‖sample p t a.1‖ ≤ schattenNorm a :=
  le_max_of_le_right (le_ciSup a.2 t)

private theorem schattenNorm_le (a : Schatten H p hp) {r : ℝ} (hop : ‖a.1‖ ≤ r)
    (h : ∀ t : OrthoPair H, ‖sample p t a.1‖ ≤ r) : schattenNorm a ≤ r :=
  max_le hop (ciSup_le h)

private instance (priority := 2000) : Norm (Schatten H p hp) := ⟨schattenNorm⟩

private def schattenCore : NormedSpace.Core ℂ (Schatten H p hp) where
  norm_nonneg a := (norm_nonneg a.1).trans (le_max_left _ _)
  norm_smul c a := by
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    change max ‖c • a.1‖ (⨆ t : OrthoPair H, ‖sample p t (c • a.1)‖) =
      ‖c‖ * schattenNorm a
    simp only [schattenNorm, norm_smul, map_smul,
      Real.mul_iSup_of_nonneg (norm_nonneg c), mul_max_of_nonneg _ _ (norm_nonneg c)]
  norm_triangle a b := by
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    apply schattenNorm_le
    · change ‖a.1 + b.1‖ ≤ _
      exact (norm_add_le a.1 b.1).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    · intro t
      change ‖sample p t (a.1 + b.1)‖ ≤ _
      rw [map_add]
      exact (norm_add_le _ _).trans (add_le_add (sample_le_schattenNorm a t) (sample_le_schattenNorm b t))
  norm_eq_zero_iff a := by
    change schattenNorm a = 0 ↔ a = 0
    constructor
    · intro ha
      apply Subtype.ext
      exact norm_le_zero_iff.mp ((le_max_left _ _).trans_eq ha)
    · rintro rfl
      letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
      change max ‖(0 : H →L[ℂ] H)‖ (⨆ t : OrthoPair H, ‖sample p t 0‖) = 0
      simp

private instance (priority := 2000) : NormedAddCommGroup (Schatten H p hp) :=
  NormedAddCommGroup.ofCore schattenCore

private instance (priority := 2000) : NormedSpace ℂ (Schatten H p hp) :=
  NormedSpace.ofCore schattenCore

private theorem coe_norm_le (a : Schatten H p hp) : ‖a.1‖ ≤ ‖a‖ :=
  le_max_left _ _

private def schattenInclusion : Schatten H p hp →L[ℂ] (H →L[ℂ] H) :=
  let f : Schatten H p hp →ₗ[ℂ] (H →L[ℂ] H) := (schattenSub H p hp).subtype
  f.mkContinuous 1 (fun a => by
    change ‖a.1‖ ≤ 1 * ‖a‖
    rw [one_mul]
    exact coe_norm_le a)

private instance (priority := 2000) [CompleteSpace H] : CompleteSpace (Schatten H p hp) := by
  apply Metric.complete_of_cauchySeq_tendsto
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  intro u hu
  let inc : Schatten H p hp →L[ℂ] (H →L[ℂ] H) := schattenInclusion
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (inc.uniformContinuous.comp_cauchySeq hu)
  have htail (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ n ≥ N, ‖(u n).1 - a‖ ≤ ε ∧
        ∀ t : OrthoPair H, ‖sample p t ((u n).1 - a)‖ ≤ ε := by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun n hn => ⟨?_, fun t => ?_⟩⟩
    · have hc : Continuous (fun b : H →L[ℂ] H => ‖(u n).1 - b‖) :=
        (continuous_const.sub continuous_id).norm
      have hlim : Tendsto (fun m => ‖(u n).1 - (u m).1‖) atTop (𝓝 ‖(u n).1 - a‖) :=
        (hc.tendsto a).comp ha
      apply le_of_tendsto hlim
      filter_upwards [eventually_ge_atTop N] with m hm
      exact (coe_norm_le (u n - u m)).trans (by simpa [dist_eq_norm] using (hN n hn m hm).le)
    · have hc : Continuous (fun b : H →L[ℂ] H => ‖sample p t ((u n).1 - b)‖) :=
        ((sample p t).continuous.comp (continuous_const.sub continuous_id)).norm
      have hlim : Tendsto (fun m => ‖sample p t ((u n).1 - (u m).1)‖) atTop
          (𝓝 ‖sample p t ((u n).1 - a)‖) := (hc.tendsto a).comp ha
      apply le_of_tendsto hlim
      filter_upwards [eventually_ge_atTop N] with m hm
      exact (sample_le_schattenNorm (u n - u m) t).trans (show ‖u n - u m‖ ≤ ε by
        simpa only [dist_eq_norm] using (hN n hn m hm).le)
  obtain ⟨N, hN⟩ := htail 1 zero_lt_one
  have hm : a ∈ schattenSub H p hp := by
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    refine ⟨‖u N‖ + 1, ?_⟩
    rintro _ ⟨t, rfl⟩
    have heq : a = (u N).1 - ((u N).1 - a) := by abel
    calc
      ‖sample p t a‖ ≤ ‖sample p t (u N).1‖ + ‖sample p t ((u N).1 - a)‖ := by
        conv_lhs => rw [heq, map_sub]
        exact norm_sub_le _ _
      _ ≤ _ := add_le_add (sample_le_schattenNorm (u N) t) ((hN N le_rfl).2 t)
  let b : Schatten H p hp := ⟨a, hm⟩
  refine ⟨b, Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := htail (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  exact (schattenNorm_le (u n - b) (hN n hn).1 (hN n hn).2).trans_lt (half_lt_self hε)

end Norm
private theorem rankOne_sample_bound {p : ℝ} (hp : 1 ≤ p) (x y : H) (t : OrthoPair H) :
    ‖sample p t (InnerProductSpace.rankOne ℂ x y)‖ ≤ ‖x‖ * ‖y‖ := by
  classical
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  let v := sample p t (InnerProductSpace.rankOne ℂ x y)
  have hdecomp : v = ∑ i, PiLp.single (ENNReal.ofReal p) i (v i) := by
    ext j
    change v.ofLp j = (WithLp.ofLp (∑ i, PiLp.single (ENNReal.ofReal p) i (v i))) j
    simp [WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
  calc
    ‖v‖ ≤ ∑ i, ‖v i‖ := by
      conv_lhs => rw [hdecomp]
      simpa only [PiLp.norm_single] using
        norm_sum_le Finset.univ (fun i => PiLp.single (ENNReal.ofReal p) i (v i))
    _ = ∑ i, ‖inner ℂ (t.e i) x‖ * ‖inner ℂ (t.f i) y‖ := by
      apply Finset.sum_congr rfl
      intro i _
      change ‖inner ℂ (t.e i) (InnerProductSpace.rankOne ℂ x y (t.f i))‖ = _
      rw [InnerProductSpace.rankOne_apply, inner_smul_right, norm_mul,
        norm_inner_symm (𝕜 := ℂ) y (t.f i), mul_comm]
    _ ≤ Real.sqrt (∑ i, ‖inner ℂ (t.e i) x‖ ^ 2) *
        Real.sqrt (∑ i, ‖inner ℂ (t.f i) y‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ ‖x‖ * ‖y‖ := by
      apply mul_le_mul
      · simpa only [Real.sqrt_sq (norm_nonneg x)] using Real.sqrt_le_sqrt (t.he.sum_inner_products_le x)
      · simpa only [Real.sqrt_sq (norm_nonneg y)] using Real.sqrt_le_sqrt (t.hf.sum_inner_products_le y)
      · exact Real.sqrt_nonneg _
      · exact norm_nonneg _

private def rankOneS {p : ℝ} (hp : 1 ≤ p) (x y : H) : Schatten H p hp :=
  ⟨InnerProductSpace.rankOne ℂ x y, ⟨‖x‖ * ‖y‖, by
    rintro _ ⟨t, rfl⟩
    exact rankOne_sample_bound hp x y t⟩⟩

private theorem rankOneS_norm {p : ℝ} (hp : 1 ≤ p) (x y : H) :
    ‖rankOneS hp x y‖ ≤ ‖x‖ * ‖y‖ := by
  exact schattenNorm_le _ (InnerProductSpace.norm_rankOne (𝕜 := ℂ) x y).le (rankOne_sample_bound hp x y)

variable [CompleteSpace H]

private def commuteMap (D : H →L[ℂ] H) : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  (ContinuousLinearMap.compL ℂ H H H).flip D - ContinuousLinearMap.compL ℂ H H H D

private theorem unitary_ortho (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    {n : ℕ} {v : Fin n → H} (hv : Orthonormal ℂ v) : Orthonormal ℂ (U ∘ v) := by
  let u : H →ₗᵢ[ℂ] H := ⟨U.toLinearMap,
    U.norm_map_iff_adjoint_comp_self.mpr (Unitary.star_mul_self_of_mem hU)⟩
  exact hv.comp_linearIsometry u

private theorem schatten_comp {p : ℝ} (hp : 1 ≤ p) (A D : H →L[ℂ] H)
    (hA : A ∈ schattenSub H p hp) :
    A.comp D ∈ schattenSub H p hp ∧ D.comp A ∈ schattenSub H p hp := by
  let P := schattenSub H p hp
  have hd : D ∈ Submodule.span ℂ (unitary (H →L[ℂ] H) : Set _) := by
    exact CStarAlgebra.span_unitary (A := H →L[ℂ] H) ▸ Submodule.mem_top
  refine Submodule.span_induction (p := fun D _ => A.comp D ∈ P ∧ D.comp A ∈ P)
    (fun U hU => ?_) (by simpa using And.intro P.zero_mem P.zero_mem)
    (fun U V _ _ hU hV => by
      simpa only [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp] using
        And.intro (P.add_mem hU.1 hV.1) (P.add_mem hU.2 hV.2))
    (fun c U _ hU => by
      simpa only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp] using
        And.intro (P.smul_mem c hU.1) (P.smul_mem c hU.2)) hd
  obtain ⟨b, hb⟩ := hA
  constructor
  · refine ⟨b, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hb ⟨⟨t.n, t.e, U ∘ t.f, t.he, unitary_ortho U hU t.hf⟩, rfl⟩
  · refine ⟨b, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hh := hb ⟨⟨t.n, U.adjoint ∘ t.e, t.f,
      unitary_ortho U.adjoint (Unitary.star_mem hU) t.he, t.hf⟩, rfl⟩
    simpa only [sample_norm p hp, Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left] using hh

private def schattenCommute {p : ℝ} (hp : 1 ≤ p) (D : H →L[ℂ] H) :
    Schatten H p hp →L[ℂ] Schatten H p hp := by
  let g : Schatten H p hp →ₗ[ℂ] Schatten H p hp :=
    ((commuteMap D).toLinearMap.comp (schattenInclusion (hp := hp)).toLinearMap).codRestrict
      (schattenSub H p hp) (fun A => (schattenSub H p hp).sub_mem
        (schatten_comp hp A.1 D A.2).1 (schatten_comp hp A.1 D A.2).2)
  apply ContinuousLinearMap.ofSeqClosedGraph (g := g)
  intro u x y hx hy
  apply Subtype.ext
  have h₁ := (schattenInclusion (hp := hp)).continuous.continuousAt.tendsto.comp hy
  have h₂ := ((commuteMap D).comp (schattenInclusion (hp := hp))).continuous.continuousAt.tendsto.comp hx
  exact tendsto_nhds_unique h₁ h₂

private theorem bounded_preimage_of_finite_cokernel {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [CompleteSpace V] (T : V →L[ℂ] V)
    [FiniteDimensional ℂ (V ⧸ T.range)] :
    ∃ C > 0, ∀ a : V, ∃ b : V, T b = T a ∧ ‖b‖ ≤ C * ‖T a‖ := by
  obtain ⟨Q, hQ⟩ := T.range.exists_isCompl
  let e := T.range.quotientEquivOfIsCompl Q hQ
  haveI : FiniteDimensional ℂ Q := FiniteDimensional.of_surjective e.toLinearMap e.surjective
  let F := T.coprod Q.subtypeL
  have hF : Function.Surjective F := by
    apply LinearMap.range_eq_top.mp
    change F.range = ⊤
    rw [ContinuousLinearMap.range_coprod]
    change T.range ⊔ LinearMap.range Q.subtype = ⊤
    rw [Submodule.range_subtype]
    exact hQ.sup_eq_top
  obtain ⟨C, hC, h⟩ := F.exists_preimage_norm_le hF
  refine ⟨C, hC, fun a => ?_⟩
  obtain ⟨⟨b, q⟩, hbq, hn⟩ := h (T a)
  change T b + (q : V) = T a at hbq
  have heq : (q : V) = T a - T b := eq_sub_of_add_eq (by rwa [add_comm])
  have hq : (q : V) ∈ T.range := heq ▸ (show T a - T b ∈ T.range from
    T.range.sub_mem ⟨a, rfl⟩ ⟨b, rfl⟩)
  have hzero := Submodule.disjoint_def.mp hQ.disjoint (q : V) hq q.property
  refine ⟨b, ?_, (show ‖b‖ ≤ ‖(b, q)‖ from le_max_left _ _).trans hn⟩
  simpa only [hzero, add_zero] using hbq

private theorem schattenCommute_rankOne {p : ℝ} (hp : 1 ≤ p) (D : H →L[ℂ] H)
    (z : ℂ) (x y : H) :
    let T := z • (1 : H →L[ℂ] H) - D
    schattenCommute hp D (rankOneS hp x y) =
      rankOneS hp (T x) y - rankOneS hp x (T.adjoint y) := by
  let T := z • (1 : H →L[ℂ] H) - D
  let R := InnerProductSpace.rankOne ℂ x y
  change schattenCommute hp D (rankOneS hp x y) =
    rankOneS hp (T x) y - rankOneS hp x (T.adjoint y)
  apply Subtype.ext
  change R * D - D * R =
    InnerProductSpace.rankOne ℂ (T x) y - InnerProductSpace.rankOne ℂ x (T.adjoint y)
  rw [← InnerProductSpace.comp_rankOne, ← InnerProductSpace.rankOne_comp]
  change R * D - D * R = T * R - R * T
  rw [show T = z • 1 - D from rfl, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one]
  abel

private theorem schattenCommute_infinite {p : ℝ} (hp : 1 ≤ p)
    (D : H →L[ℂ] H) (hH : ¬ FiniteDimensional ℂ H)
    (hk : FiniteDimensional ℂ (LinearMap.ker (schattenCommute hp D).toLinearMap))
    (hq : FiniteDimensional ℂ (Schatten H p hp ⧸ (schattenCommute hp D).range)) : False := by
  let δ := schattenCommute hp D
  obtain ⟨C, hC, hpre⟩ := bounded_preimage_of_finite_cokernel δ
  obtain ⟨z, hz⟩ := joint_approximate hH D
  let T := z • (1 : H →L[ℂ] H) - D
  let ε : ℝ := (4 * C)⁻¹
  have hε : 0 < ε := inv_pos.mpr (mul_pos (by norm_num) hC)
  obtain ⟨y, _, hy, hTy⟩ := (hz ⊥ inferInstance ε hε).2
  let K := LinearMap.ker δ.toLinearMap
  let f : K →ₗ[ℂ] H := (ContinuousLinearMap.apply ℂ H y).toLinearMap.comp
    ((schattenInclusion (hp := hp)).toLinearMap.comp K.subtype)
  let E := f.range
  have hE : FiniteDimensional ℂ E := LinearMap.finiteDimensional_range f
  obtain ⟨x, hxE, hx, hTx⟩ := (hz E hE ε hε).1
  let A := rankOneS hp x y
  have hδ : ‖δ A‖ ≤ ε + ε := by
    change ‖schattenCommute hp D (rankOneS hp x y)‖ ≤ _
    rw [schattenCommute_rankOne hp D z x y]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (rankOneS_norm hp (T x) y).trans (by simpa only [hy, mul_one] using hTx.le)
    · exact (rankOneS_norm hp x (T.adjoint y)).trans (by simpa only [hx, one_mul] using hTy.le)
  obtain ⟨B, hB, hn⟩ := hpre A
  have hn' : ‖B‖ < 1 := calc
    ‖B‖ ≤ C * ‖δ A‖ := hn
    _ ≤ C * (ε + ε) := mul_le_mul_of_nonneg_left hδ hC.le
    _ = 1 / 2 := by dsimp [ε]; field_simp <;> ring
    _ < 1 := by norm_num
  have hAB : A - B ∈ K := by
    change δ (A - B) = 0
    rw [map_sub, hB, sub_self]
  have hmem : (A.1 - B.1) y ∈ E := ⟨⟨A - B, hAB⟩, rfl⟩
  have hi := (E.mem_orthogonal' x).mp hxE _ hmem
  change inner ℂ x (A.1 y - B.1 y) = 0 at hi
  have hAy : A.1 y = x := by
    change InnerProductSpace.rankOne ℂ x y y = x
    simp [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hy]
  rw [inner_sub_right, hAy, inner_self_eq_norm_sq_to_K, hx] at hi
  have hBx : inner ℂ x (B.1 y) = 1 := by simpa using (sub_eq_zero.mp hi).symm
  have h₁ := norm_inner_le_norm (𝕜 := ℂ) x (B.1 y)
  rw [hBx, hx, one_mul, norm_one] at h₁
  have h₂ := B.1.le_opNorm y
  rw [hy, mul_one] at h₂
  exact (not_lt_of_ge (h₁.trans (h₂.trans (coe_norm_le B)))) hn'

end
end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_160636.main := by
  intro H _ _ _ p hp
  refine ⟨schattenSub H p hp, schattenSub_mem_iff hp, fun D => ?_⟩
  refine ⟨(schattenCommute hp D).toLinearMap, fun A => rfl, ?_⟩
  constructor
  · intro ⟨hk, hq⟩
    by_contra hH
    exact schattenCommute_infinite hp D hH hk hq
  · intro hH
    haveI : FiniteDimensional ℂ (Schatten H p hp) :=
      FiniteDimensional.of_injective (schattenInclusion (hp := hp)).toLinearMap Subtype.coe_injective
    change FiniteDimensional ℂ (LinearMap.ker (schattenCommute hp D).toLinearMap) ∧
      FiniteDimensional ℂ (Schatten H p hp ⧸ (schattenCommute hp D).range)
    exact ⟨inferInstance, inferInstance⟩

