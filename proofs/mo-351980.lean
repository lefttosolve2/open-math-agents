import OMAStatements.S_mo_351980
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Data.Rat.Denumerable
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped BigOperators ENNReal Topology InnerProductSpace

namespace OMA.S_mo_351980

noncomputable section

private abbrev Index (n : ℕ) := Fin (n + 2)
private abbrev Mat (n : ℕ) := Matrix (Index n) (Index n) ℝ
private abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Index n)

private theorem q0 (n : ℕ) :
    Continuous (fun p : Mat n × Vec n => quadraticForm p.1 p.2) := by
  simp only [quadraticForm, mulVec, dotProduct]
  have hv (i : Index n) : Continuous (fun p : Mat n × Vec n => WithLp.ofLp p.2 i) :=
    (PiLp.continuous_apply 2 (fun _ : Index n => ℝ) i).comp continuous_snd
  exact continuous_finsetSum _ fun i _ => (hv i).mul <|
    continuous_finsetSum _ fun j _ => ((continuous_apply_apply i j).comp continuous_fst).mul (hv j)

private theorem q1 (n : ℕ) :
    Continuous (largestEigenvalue (n := n)) := by
  exact (isCompact_sphere (0 : Vec n) 1).continuous_sSup (q0 n)

private theorem q2 (n : ℕ) :
    (Metric.sphere (0 : Vec n) 1).Nonempty := by
  exact NormedSpace.sphere_nonempty.mpr zero_le_one

private theorem q3 {n : ℕ} (A : Mat n) {x : Vec n}
    (hx : x ∈ Metric.sphere 0 1) :
    quadraticForm A x ≤ largestEigenvalue A := by
  have hc : Continuous (quadraticForm A) :=
    (q0 n).comp (continuous_const.prodMk continuous_id)
  exact le_csSup ((isCompact_sphere (0 : Vec n) 1).image hc).bddAbove ⟨x, hx, rfl⟩

private theorem q4 {n : ℕ} (A : Mat n) :
    ∃ x : Vec n, x ∈ Metric.sphere 0 1 ∧ quadraticForm A x = largestEigenvalue A := by
  have hc : Continuous (quadraticForm A) :=
    (q0 n).comp (continuous_const.prodMk continuous_id)
  obtain ⟨x, hx, h⟩ := (isCompact_sphere (0 : Vec n) 1).exists_sSup_image_eq
    (q2 n) hc.continuousOn
  exact ⟨x, hx, h.symm⟩

private theorem q5 {n : ℕ} (A : Mat n) (x : Vec n) :
    quadraticForm A x = ⟪A.toEuclideanLin x, x⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change quadraticForm A x = WithLp.ofLp x ⬝ᵥ star (A *ᵥ WithLp.ofLp x)
  simp [quadraticForm]

private theorem q6 {n : ℕ} {A : Mat n} (hA : A.IsHermitian)
    {x : Vec n} (hx : x ∈ Metric.sphere 0 1)
    (hmax : quadraticForm A x = largestEigenvalue A) :
    A *ᵥ WithLp.ofLp x = largestEigenvalue A • WithLp.ofLp x := by
  let T := A.toEuclideanLin.toContinuousLinearMap
  have hT : IsSelfAdjoint T := by
    exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).toSelfAdjoint.prop
  have hxnorm : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  have hinner (y : Vec n) : T.reApplyInnerSelf y = quadraticForm A y := by
    rw [q5, ContinuousLinearMap.reApplyInnerSelf_apply]
    rfl
  have hOn : IsMaxOn T.reApplyInnerSelf (Metric.sphere 0 ‖x‖) x := by
    rw [hxnorm, isMaxOn_iff]
    intro y hy
    simp only [hinner, hmax]
    exact q3 A hy
  have h := hT.eq_smul_self_of_isLocalExtrOn_real (Or.inr hOn.localize)
  have hq : T.rayleighQuotient x = largestEigenvalue A := by
    simp [ContinuousLinearMap.rayleighQuotient, hxnorm, hinner, hmax]
  rw [hq] at h
  exact congrArg WithLp.ofLp h

private theorem q7 {n : ℕ} (A D : Mat n) (t : ℝ) (x : Vec n) :
    quadraticForm (A + t • D) x = quadraticForm A x + t * quadraticForm D x := by
  simp [quadraticForm, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]

private theorem q8 {n : ℕ} (A : Mat n) (c : ℝ) :
    largestEigenvalue (A + c • (1 : Mat n)) = largestEigenvalue A + c := by
  have hq (x : Vec n) (hx : x ∈ Metric.sphere 0 1) :
      quadraticForm (A + c • (1 : Mat n)) x = quadraticForm A x + c := by
    have hxnorm : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    have h1 : quadraticForm (1 : Mat n) x = 1 := by
      rw [q5, Matrix.toLpLin_apply, Matrix.one_mulVec,
        WithLp.toLp_ofLp, real_inner_self_eq_norm_sq, hxnorm]
      norm_num
    rw [q7, h1, mul_one]
  obtain ⟨x, hx, hxm⟩ := q4 A
  obtain ⟨y, hy, hym⟩ := q4 (A + c • (1 : Mat n))
  have h₁ := q3 (A + c • (1 : Mat n)) hx
  have h₂ := q3 A hy
  rw [hq x hx, hxm] at h₁
  rw [hq y hy] at hym
  linarith

private theorem q9 {n : ℕ} {A : Mat n} (hA : A.IsHermitian)
    (d : Index n → ℝ) (t : ℝ) : (A + t • Matrix.diagonal d).IsHermitian := by
  refine hA.add ?_
  apply Matrix.IsHermitian.ext
  intro i j
  by_cases h : i = j
  · subst j
    simp
  · simp [h, Ne.symm h]

private theorem qa {n : ℕ} {A : Mat n} (hA : A.IsHermitian)
    {d : Index n → ℝ} (hd : ∀ i, d i ≠ 0) :
    {s : ℝ | ∀ t : ℝ, largestEigenvalue (A + s • Matrix.diagonal d) ≤
      largestEigenvalue (A + t • Matrix.diagonal d)}.Subsingleton := by
  intro s hs t ht
  change ∀ r : ℝ, largestEigenvalue (A + s • Matrix.diagonal d) ≤
    largestEigenvalue (A + r • Matrix.diagonal d) at hs
  change ∀ r : ℝ, largestEigenvalue (A + t • Matrix.diagonal d) ≤
    largestEigenvalue (A + r • Matrix.diagonal d) at ht
  by_contra hst
  let D := Matrix.diagonal d
  have hsame : largestEigenvalue (A + s • D) = largestEigenvalue (A + t • D) :=
    le_antisymm (hs t) (ht s)
  obtain ⟨x, hx, hmid⟩ := q4 (A + ((s + t) / 2) • D)
  have hsl := q3 (A + s • D) hx
  have htl := q3 (A + t • D) hx
  have hm := hs ((s + t) / 2)
  rw [← hmid, q7] at hm
  rw [q7] at hsl htl
  change quadraticForm A x + (s + t) / 2 * quadraticForm D x ≥
    largestEigenvalue (A + s • D) at hm
  rw [← hsame] at htl
  have hxs : quadraticForm (A + s • D) x = largestEigenvalue (A + s • D) := by
    rw [q7]
    linarith only [hsl, htl, hm]
  have hxt : quadraticForm (A + t • D) x = largestEigenvalue (A + t • D) := by
    rw [q7, ← hsame]
    linarith only [hsl, htl, hm]
  have hes := q6 (q9 hA d s) hx hxs
  have het := q6 (q9 hA d t) hx hxt
  rw [← hsame] at het
  have hxzero : x = 0 := by
    apply WithLp.ofLp_injective
    funext i
    have hi := congrFun (hes.trans het.symm) i
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_diagonal] at hi
    have hprod : (s - t) * d i * WithLp.ofLp x i = 0 := by linear_combination hi
    exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (sub_ne_zero.mpr hst) (hd i))
  simp [hxzero] at hx

private def mean (n : ℕ) : ℝ := ((n : ℝ) + 2)⁻¹

private def qb (n : ℕ) (i : Index n) : ℝ :=
  firstCoordinate n i - mean n

private theorem qc (n : ℕ) (i : Index n) : qb n i ≠ 0 := by
  have hpos : 0 < mean n := by unfold mean; positivity
  have hlt : mean n < 1 := by
    apply inv_lt_one_of_one_lt₀
    have hn : 0 ≤ (n : ℝ) := by positivity
    linarith
  unfold qb firstCoordinate
  split_ifs <;> linarith

private theorem qd (n : ℕ) : ∑ i, qb n i = 0 := by
  simp [qb, firstCoordinate, Finset.sum_sub_distrib, mean,
    show (n : ℝ) + 2 ≠ 0 by positivity]

private theorem qe (n : ℕ) (b : Entry n → ℝ) :
    (otherEntries n b).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp [otherEntries, max_comm j i, min_comm j i]

private theorem qf (n : ℕ) : Continuous (sampleMatrix n) := by
  have hb : Continuous (fun a : Sample n => otherEntries n a.1) := by
    refine continuous_matrix fun i j => ?_
    unfold otherEntries
    split_ifs <;> fun_prop
  exact hb.add (continuous_snd.smul continuous_const)

private theorem qg (n : ℕ) (b : Entry n → ℝ) (s q : ℝ) :
    sampleMatrix n (b, s) - Matrix.diagonal (fun i => q * qb n i) =
      (otherEntries n b + (s - q) • Matrix.diagonal (qb n)) +
        (s * mean n) • (1 : Mat n) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [sampleMatrix, qb]
    ring
  · simp [sampleMatrix, Matrix.one_apply_ne h, h]

private def qh (n : ℕ) (a : Sample n) (q : ℝ) : Prop :=
  largestEigenvalue (sampleMatrix n a - Matrix.diagonal (fun i => q * qb n i)) <
    largestEigenvalue (sampleMatrix n a)

private theorem qi (n : ℕ) (a : Sample n) :
    Continuous (fun q : ℝ =>
      largestEigenvalue (sampleMatrix n a - Matrix.diagonal (fun i => q * qb n i))) := by
  change Continuous (fun q : ℝ =>
    largestEigenvalue (sampleMatrix n a - Matrix.diagonal (q • qb n)))
  simp_rw [Matrix.diagonal_smul]
  exact (q1 n).comp (continuous_const.sub
    (continuous_id.smul continuous_const))

private theorem qj (n : ℕ) (q : ℝ) :
    MeasurableSet {a : Sample n | qh n a q} := by
  exact measurableSet_lt ((q1 n).comp
    ((qf n).sub continuous_const)).measurable
    ((q1 n).comp (qf n)).measurable

private theorem qk {n : ℕ} {a : Sample n}
    (h : ∃ q : ℝ, qh n a q) : ∃ q : ℚ, qh n a q := by
  have ho : IsOpen {q : ℝ | qh n a q} :=
    isOpen_lt (qi n a) continuous_const
  exact Rat.denseRange_cast.exists_mem_open ho h

private theorem ql (n : ℕ) :
    ∀ᵐ a ∂sampleLaw n, ∃ q : ℚ, qh n a q := by
  have hm : MeasurableSet {a : Sample n | ∃ q : ℚ, qh n a q} := by
    simpa only [Set.ofPred_exists] using MeasurableSet.iUnion
      (fun q : ℚ => qj n q)
  rw [sampleLaw, Measure.ae_prod_iff_ae_ae hm]
  refine ae_of_all _ fun b => ?_
  let : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  let B : Set ℝ := {s | ¬ ∃ q : ℚ, qh n (b, s) q}
  have hB : B.Subsingleton := by
    refine (qa (qe n b)
      (qc n)).anti ?_
    intro s hs t
    by_contra! ht
    apply hs
    apply qk
    refine ⟨s - t, ?_⟩
    unfold qh
    have hzero : sampleMatrix n (b, s) =
        (otherEntries n b + s • Matrix.diagonal (qb n)) +
          (s * mean n) • (1 : Mat n) := by
      simpa only [zero_mul, Matrix.diagonal_zero, sub_zero] using qg n b s 0
    rw [qg, hzero, q8, q8,
      sub_sub_cancel]
    exact add_lt_add_left ht _
  rw [ae_iff]
  exact hB.countable.measure_zero _

private def qm (k : ℕ) : ℚ := (Denumerable.eqv ℚ).symm k

private def qn (n : ℕ) (a : Sample n) (k : ℕ) : Prop :=
  qh n a (qm k) ∨ ¬ ∃ q : ℚ, qh n a q

private theorem qo (n : ℕ) (a : Sample n) : ∃ k, qn n a k := by
  by_cases h : ∃ q : ℚ, qh n a q
  · obtain ⟨q, hq⟩ := h
    obtain ⟨k, rfl⟩ := (Denumerable.eqv ℚ).symm.surjective q
    exact ⟨k, Or.inl hq⟩
  · exact ⟨0, Or.inr h⟩

open scoped Classical in
private def qp (n : ℕ) (a : Sample n) : ℕ :=
  Nat.find (qo n a)

open scoped Classical in

private def qq (n : ℕ) (a : Sample n) (i : Index n) : ℝ :=
  (if ∃ q : ℚ, qh n a q then ((qm (qp n a) : ℚ) : ℝ)
    else 0) * qb n i

private theorem qr (n : ℕ) : Measurable (qq n) := by
  have hm : MeasurableSet {a : Sample n | ∃ q : ℚ, qh n a q} := by
    simpa only [Set.ofPred_exists] using MeasurableSet.iUnion
      (fun q : ℚ => qj n q)
  have hidx : Measurable (qp n) := by
    classical
    exact measurable_find (qo n) fun k =>
      (qj n (qm k)).union hm.compl
  have hq : Measurable (fun k : ℕ => ((qm k : ℚ) : ℝ)) :=
    measurable_from_nat
  refine measurable_pi_iff.mpr fun i => ?_
  exact ((hq.comp hidx).piecewise hm measurable_const).mul measurable_const

private theorem qs (n : ℕ) :
    sampleLaw n {a | largestEigenvalue (sampleMatrix n a -
      Matrix.diagonal (qq n a)) < largestEigenvalue (sampleMatrix n a)} = 1 := by
  let : IsProbabilityMeasure (sampleLaw n) := by unfold sampleLaw; infer_instance
  calc
    _ = sampleLaw n Set.univ := by
      apply measure_congr
      filter_upwards [ql n] with a ha
      have hs : qn n a (qp n a) := by
        classical
        exact Nat.find_spec (qo n a)
      have h : qh n a (qm (qp n a)) :=
        hs.resolve_right (not_not_intro ha)
      apply propext
      change (largestEigenvalue (sampleMatrix n a - Matrix.diagonal (qq n a)) <
        largestEigenvalue (sampleMatrix n a)) ↔ True
      have hu : qq n a = fun i => (qm (qp n a) : ℝ) *
          qb n i := by
        funext i
        simp only [qq, if_pos ha]
      rw [hu]
      exact iff_true_intro h
    _ = 1 := measure_univ

end
end OMA.S_mo_351980

open OMA.S_mo_351980 in
theorem OMA.solution : type_of% @OMA.S_mo_351980.main := by
  refine ⟨qq, qr, ?_, ?_⟩
  · intro n a
    simp [qq, ← Finset.mul_sum, qd]
  · simp only [qs]
    exact tendsto_const_nhds
