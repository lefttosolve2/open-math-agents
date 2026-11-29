import InfoTheory.Problems.PoissonChannelDiscreteCapacity
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.Tannery

open scoped BigOperators Topology
open Filter

namespace InfoTheory.Solutions.PoissonChannelDiscreteCapacity

open InfoTheory
open InfoTheory.Problems.PoissonChannelDiscreteCapacity

/-- A single Shannon entropy summand in nats. -/
noncomputable def entropyTerm (p : ℝ) : ℝ := -p * Real.log p

theorem entropyTerm_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ entropyTerm p :=
  mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hp) (Real.log_nonpos hp hp')

theorem negPLogP_eq_entropyTerm_div {p : ℝ} (hp : 0 ≤ p) :
    negPLogP p = entropyTerm p / Real.log 2 := by
  rcases hp.eq_or_lt with rfl | hp
  · simp [negPLogP, entropyTerm]
  · simp [negPLogP, hp.not_ge, log2, entropyTerm]
    ring

/-- A nonnegative summand of relative entropy, extended continuously at (p=0). -/
noncomputable def relativeTerm (p q : ℝ) : ℝ :=
  p * (Real.log p - Real.log q) - p + q

theorem relativeTerm_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    0 ≤ relativeTerm p q := by
  rcases hp.eq_or_lt with rfl | hp
  · simpa [relativeTerm] using hq.le
  have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h hp.le
  rw [show p * (q / p - 1) = q - p by field_simp] at h'
  unfold relativeTerm
  linarith

theorem entropyTerm_le_crossEntropy {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    entropyTerm p ≤ -p * Real.log q - p + q := by
  have h := relativeTerm_nonneg hp hq
  unfold relativeTerm at h
  unfold entropyTerm
  linarith

theorem entropyTerm_le_geometric {p : ℝ} (hp : 0 ≤ p) (y : ℕ) :
    entropyTerm p ≤ ((1 / 2 : ℝ) ^ y) + Real.log 2 * ((y : ℝ) * p) := by
  have h := entropyTerm_le_crossEntropy hp (show 0 < (1 / 2 : ℝ) ^ y by positivity)
  rw [Real.log_pow, Real.log_div one_ne_zero (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_one, zero_sub] at h
  nlinarith

/-- Relative entropy with unit-mass cancellation performed pointwise. -/
noncomputable def countableRelativeEntropy (p q : ℕ → ℝ) : ℝ :=
  ∑' y, relativeTerm (p y) (q y)

/-- Relative entropy is convex in the first argument for a fixed positive reference. -/
theorem convexOn_relativeTerm (q : ℝ) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun p => relativeTerm p q) := by
  have h₁ : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun p : ℝ => p * Real.log p) :=
    Real.convexOn_mul_log
  have h₂ : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun p : ℝ => -(Real.log q + 1) * p + q) := by
    refine ⟨convex_Ici _, ?_⟩
    intro p _ r _ a b _ _ hab
    simp only [smul_eq_mul]
    calc
      -(Real.log q + 1) * (a * p + b * r) + q =
          -(Real.log q + 1) * (a * p + b * r) + (a + b) * q := by rw [hab, one_mul]
      _ = a * (-(Real.log q + 1) * p + q) + b * (-(Real.log q + 1) * r + q) :=
        by ring
      _ ≤ _ := le_rfl
  convert h₁.add h₂ using 1
  ext p
  simp only [Pi.add_apply, relativeTerm]
  ring

theorem relativeTerm_self (p : ℝ) : relativeTerm p p = 0 := by
  simp [relativeTerm]

theorem relativeTerm_mix_le {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    relativeTerm ((1 - t) * q + t * p) q ≤ t * relativeTerm p q := by
  simpa [smul_eq_mul, relativeTerm_self] using
    (convexOn_relativeTerm q).2 hq hp (sub_nonneg.mpr ht') ht (by ring : 1 - t + t = 1)

/-- A probability mass function on the nonnegative integers. -/
structure CountableLaw where
  pmf : ℕ → ℝ
  nonneg : ∀ y, 0 ≤ pmf y
  hasSum : HasSum pmf 1
  firstMoment : Summable (fun y : ℕ => (y : ℝ) * pmf y)

theorem CountableLaw.le_one (p : CountableLaw) (y : ℕ) : p.pmf y ≤ 1 := by
  rw [← p.hasSum.tsum_eq]
  exact p.hasSum.summable.le_tsum y (fun j _ => p.nonneg j)

noncomputable def countableEntropy (p : CountableLaw) : ℝ :=
  ∑' y, entropyTerm (p.pmf y)

theorem CountableLaw.entropySummable (p : CountableLaw) :
    Summable (fun y => entropyTerm (p.pmf y)) := by
  have h₁ := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have h₂ := p.firstMoment.mul_left (Real.log 2)
  exact (h₁.add h₂).of_nonneg_of_le
    (fun y => entropyTerm_nonneg (p.nonneg y) (p.le_one y))
    (fun y => entropyTerm_le_geometric (p.nonneg y) y)

noncomputable def mixLaw {k : ℕ} (w : ProbDist (Fin k))
    (p : Fin k → CountableLaw) : CountableLaw where
  pmf := fun y => ∑ i, w.pmf i * (p i).pmf y
  nonneg := fun y => Finset.sum_nonneg (fun i _ => mul_nonneg (w.nonneg i) ((p i).nonneg y))
  hasSum := by
    have h := hasSum_sum (s := (Finset.univ : Finset (Fin k)))
      (fun i _ => (p i).hasSum.mul_left (w.pmf i))
    simpa only [mul_one, w.sum_one] using h
  firstMoment := by
    simpa only [Finset.mul_sum, mul_left_comm] using
      (summable_sum (s := (Finset.univ : Finset (Fin k)))
        (fun i _ => (p i).firstMoment.mul_left (w.pmf i)))

noncomputable def countableMI {k : ℕ} (w : ProbDist (Fin k)) (p : Fin k → CountableLaw) : ℝ :=
  countableEntropy (mixLaw w p) - ∑ i, w.pmf i * countableEntropy (p i)

theorem countableEntropy_le_geometric (p : CountableLaw) :
    countableEntropy p ≤ 2 + Real.log 2 * (∑' y : ℕ, (y : ℝ) * p.pmf y) := by
  have h₁ := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have h₂ := p.firstMoment.mul_left (Real.log 2)
  calc
    countableEntropy p ≤ (∑' y : ℕ, ((1 / 2 : ℝ) ^ y + Real.log 2 * ((y : ℝ) * p.pmf y))) :=
      p.entropySummable.tsum_le_tsum (fun y => entropyTerm_le_geometric (p.nonneg y) y) (h₁.add h₂)
    _ = 2 + Real.log 2 * (∑' y : ℕ, (y : ℝ) * p.pmf y) := by
      rw [h₁.tsum_add h₂, tsum_geometric_of_lt_one (by norm_num) (by norm_num), tsum_mul_left]
      norm_num

theorem countableMI_le_entropy {k : ℕ} (w : ProbDist (Fin k))
    (p : Fin k → CountableLaw) :
    countableMI w p ≤ countableEntropy (mixLaw w p) :=
  sub_le_self _ (Finset.sum_nonneg (fun i _ =>
    mul_nonneg (w.nonneg i) (tsum_nonneg (fun y => entropyTerm_nonneg
      ((p i).nonneg y) ((p i).le_one y)))))

theorem relativeTerm_summable (p q : CountableLaw)
    (hlog : Summable (fun y => p.pmf y * Real.log (q.pmf y))) :
    Summable (fun y => relativeTerm (p.pmf y) (q.pmf y)) := by
  have h := ((p.entropySummable.neg.sub hlog).sub p.hasSum.summable).add q.hasSum.summable
  simpa only [relativeTerm, entropyTerm, neg_mul, neg_neg, mul_sub] using h

theorem countableRelativeEntropy_eq (p q : CountableLaw)
    (hlog : Summable (fun y => p.pmf y * Real.log (q.pmf y))) :
    countableRelativeEntropy p.pmf q.pmf =
      -countableEntropy p - ∑' y, p.pmf y * Real.log (q.pmf y) := by
  have hp := p.hasSum.summable
  have hq := q.hasSum.summable
  have he := p.entropySummable.neg
  unfold countableRelativeEntropy countableEntropy
  have h (y : ℕ) : relativeTerm (p.pmf y) (q.pmf y) =
      -entropyTerm (p.pmf y) - p.pmf y * Real.log (q.pmf y) - p.pmf y + q.pmf y := by
    unfold relativeTerm entropyTerm
    ring
  simp_rw [h]
  rw [((he.sub hlog).sub hp).tsum_add hq, (he.sub hlog).tsum_sub hp,
    he.tsum_sub hlog, tsum_neg, p.hasSum.tsum_eq, q.hasSum.tsum_eq]
  ring

/-- Shannon's output-reference identity for finite input and countable output. -/
theorem countableMI_eq_average_relative {k : ℕ} (w : ProbDist (Fin k))
    (p : Fin k → CountableLaw) (q : CountableLaw)
    (hlog : ∀ i, Summable (fun y => (p i).pmf y * Real.log (q.pmf y))) :
    countableMI w p =
      (∑ i, w.pmf i * countableRelativeEntropy (p i).pmf q.pmf) -
        countableRelativeEntropy (mixLaw w p).pmf q.pmf := by
  have hh : ∀ i : Fin k, Summable (fun y => w.pmf i * ((p i).pmf y * Real.log (q.pmf y))) :=
    fun i => (hlog i).mul_left _
  have heq (y : ℕ) :
      (mixLaw w p).pmf y * Real.log (q.pmf y) =
        ∑ i, w.pmf i * ((p i).pmf y * Real.log (q.pmf y)) := by
    simp only [mixLaw, Finset.sum_mul, mul_assoc]
  have hm : Summable (fun y => (mixLaw w p).pmf y * Real.log (q.pmf y)) := by
    simp_rw [heq]
    exact summable_sum (fun i _ => hh i)
  have ht :
      (∑' y, (mixLaw w p).pmf y * Real.log (q.pmf y)) =
        ∑ i, w.pmf i * ∑' y, (p i).pmf y * Real.log (q.pmf y) := by
    simp_rw [heq]
    rw [Summable.tsum_finsetSum (fun i _ => hh i)]
    simp_rw [tsum_mul_left]
  unfold countableMI
  rw [countableRelativeEntropy_eq _ _ hm, ht]
  simp_rw [fun i => countableRelativeEntropy_eq (p i) q (hlog i),
    mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
  ring

theorem sq_sqrt_sub_le_relativeTerm {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    (Real.sqrt p - Real.sqrt q) ^ 2 ≤ relativeTerm p q := by
  rcases hp.eq_or_lt with rfl | hp
  · simp [relativeTerm, Real.sq_sqrt hq.le]
  have hs := Real.sq_sqrt hp.le
  have ht := Real.sq_sqrt hq.le
  have hsp := Real.sqrt_pos.2 hp
  have hsq := Real.sqrt_pos.2 hq
  have h := Real.log_le_sub_one_of_pos (div_pos hsq hsp)
  rw [Real.log_div hsq.ne' hsp.ne', Real.log_sqrt hq.le, Real.log_sqrt hp.le] at h
  have hd := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * p by positivity)
  have hquot : p / Real.sqrt p = Real.sqrt p := (div_eq_iff hsp.ne').2 (by nlinarith)
  have hmul : p * (Real.sqrt q / Real.sqrt p) = Real.sqrt q * Real.sqrt p := by
    calc
      p * (Real.sqrt q / Real.sqrt p) = Real.sqrt q * (p / Real.sqrt p) := by ring
      _ = _ := by rw [hquot]
  rw [show 2 * p * (Real.sqrt q / Real.sqrt p - 1) =
      2 * (Real.sqrt q * Real.sqrt p) - 2 * p by rw [mul_sub, mul_assoc 2, hmul, mul_one]] at hd
  unfold relativeTerm
  nlinarith

theorem abs_sub_le_relativeTerm {p q ε : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hε : 0 < ε) :
    |p - q| ≤ ε * (p + q) + relativeTerm p q / (2 * ε) := by
  have hs := Real.sq_sqrt hp
  have ht := Real.sq_sqrt hq.le
  have hsum : 0 ≤ Real.sqrt p + Real.sqrt q := by positivity
  have hprod : |p - q| = |Real.sqrt p - Real.sqrt q| * (Real.sqrt p + Real.sqrt q) := by
    conv_lhs => rw [← hs, ← ht, sq_sub_sq, abs_mul, abs_of_nonneg hsum, mul_comm]
  have hsq := sq_nonneg (|Real.sqrt p - Real.sqrt q| - ε * (Real.sqrt p + Real.sqrt q))
  have hcross := sq_nonneg (Real.sqrt p - Real.sqrt q)
  have ha := sq_abs (Real.sqrt p - Real.sqrt q)
  have hrel := sq_sqrt_sub_le_relativeTerm hp hq
  have hε' := sq_nonneg ε
  have hu : (Real.sqrt p + Real.sqrt q) ^ 2 ≤ 2 * (p + q) := by nlinarith
  have hv := mul_le_mul_of_nonneg_left hu hε'
  rw [hprod]
  suffices h : |Real.sqrt p - Real.sqrt q| * (Real.sqrt p + Real.sqrt q) -
      ε * (p + q) ≤ relativeTerm p q / (2 * ε) by linarith
  apply (le_div_iff₀ (show 0 < 2 * ε by positivity)).2
  nlinarith

/-- A convenient countable form of Pinsker's implication, with an adjustable parameter. -/
theorem countableL1_le_relativeEntropy (p q : CountableLaw)
    (hq : ∀ y, 0 < q.pmf y)
    (hlog : Summable (fun y => p.pmf y * Real.log (q.pmf y))) {ε : ℝ} (hε : 0 < ε) :
    (∑' y, |p.pmf y - q.pmf y|) ≤
      2 * ε + countableRelativeEntropy p.pmf q.pmf / (2 * ε) := by
  have hp := p.hasSum.summable
  have hq' := q.hasSum.summable
  have hr := relativeTerm_summable p q hlog
  have h := (hp.add hq').mul_left ε
  have h₁ := (hp.sub hq').norm
  calc
    (∑' y, |p.pmf y - q.pmf y|) ≤
        (∑' y, (ε * (p.pmf y + q.pmf y) + relativeTerm (p.pmf y) (q.pmf y) / (2 * ε))) :=
      (by simpa only [Real.norm_eq_abs] using h₁ : Summable _).tsum_le_tsum
        (fun y => abs_sub_le_relativeTerm (p.nonneg y) (hq y) hε)
        (h.add (hr.div_const _))
    _ = _ := by
      rw [h.tsum_add (hr.div_const _), tsum_mul_left, hp.tsum_add hq', tsum_div_const,
        p.hasSum.tsum_eq, q.hasSum.tsum_eq, countableRelativeEntropy]
      ring

theorem relativeTerm_mix_hasDerivAt {p q : ℝ} (hq : 0 < q) :
    HasDerivAt (fun t : ℝ => relativeTerm ((1 - t) * q + t * p) q) 0 0 := by
  have hm : HasDerivAt (fun t : ℝ => (1 - t) * q + t * p) (p - q) 0 := by
    convert (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).mul_const q).add
      ((hasDerivAt_id (0 : ℝ)).mul_const p) using 1
    · ext t
      simp only [Pi.add_apply, Pi.sub_apply, id_eq]
    · ring
  have he : HasDerivAt (fun r : ℝ => r * Real.log r) (Real.log q + 1) q :=
    Real.hasDerivAt_mul_log hq.ne'
  have ha : HasDerivAt (fun r : ℝ => -(Real.log q + 1) * r + q)
      (-(Real.log q + 1)) q := by
    simpa using ((hasDerivAt_id q).const_mul (-(Real.log q + 1))).add_const q
  have hb : HasDerivAt (fun r : ℝ => relativeTerm r q) 0 q := by
    convert he.add ha using 1
    · ext r
      simp only [relativeTerm, Pi.add_apply]
      ring
    · ring
  have hb' : HasDerivAt (fun r : ℝ => relativeTerm r q) 0 ((1 - (0 : ℝ)) * q + 0 * p) := by
    simpa using hb
  simpa [Function.comp_def] using hb'.comp (0 : ℝ) hm

theorem countableRelativeEntropy_mix_slope {p q : CountableLaw}
    (hq : ∀ y, 0 < q.pmf y)
    (hlog : Summable (fun y => p.pmf y * Real.log (q.pmf y))) :
    Tendsto
      (fun t : ℝ =>
        countableRelativeEntropy (fun y => (1 - t) * q.pmf y + t * p.pmf y) q.pmf / t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hpoint (y : ℕ) : Tendsto
      (fun t : ℝ => relativeTerm ((1 - t) * q.pmf y + t * p.pmf y) (q.pmf y) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [relativeTerm_self, div_eq_inv_mul] using
      (relativeTerm_mix_hasDerivAt (p := p.pmf y) (hq y)).tendsto_slope_zero_right
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ y : ℕ,
      ‖relativeTerm ((1 - t) * q.pmf y + t * p.pmf y) (q.pmf y) / t‖ ≤
        relativeTerm (p.pmf y) (q.pmf y) := by
    have hi : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Set.Ioc (0 : ℝ) 1 :=
      Ioc_mem_nhdsGT (by norm_num)
    filter_upwards [hi] with t ht y
    have hm := add_nonneg
      (mul_nonneg (sub_nonneg.mpr ht.2) (q.nonneg y)) (mul_nonneg ht.1.le (p.nonneg y))
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (relativeTerm_nonneg hm (hq y)) ht.1.le)]
    refine (div_le_iff₀ ht.1).2 ?_
    calc
      _ ≤ t * relativeTerm (p.pmf y) (q.pmf y) :=
        relativeTerm_mix_le (p.nonneg y) (q.nonneg y) ht.1.le ht.2
      _ = _ := mul_comm _ _
  simpa [countableRelativeEntropy, tsum_div_const] using
    (tendsto_tsum_of_dominated_convergence (relativeTerm_summable p q hlog) hpoint hbound)

noncomputable def appendLaw {k : ℕ} (w : ProbDist (Fin k)) (t : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : ProbDist (Fin (k + 1)) where
  pmf := Fin.lastCases t (fun i => (1 - t) * w.pmf i)
  nonneg := by
    intro j
    refine Fin.lastCases (motive := fun i : Fin (k+1) => (0 : ℝ) ≤
      Fin.lastCases (motive := fun _ => ℝ) t (fun a => (1 - t) * w.pmf a) i)
      ?_ (fun i => ?_) j
    · simpa using ht
    · simpa using mul_nonneg (sub_nonneg.mpr ht') (w.nonneg i)
  sum_one := by
    simp [Fin.sum_univ_castSucc, ← Finset.mul_sum, w.sum_one]

theorem mixLaw_appendLaw_pmf {k : ℕ} (w : ProbDist (Fin k)) (p : Fin k → CountableLaw)
    (r : CountableLaw) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (y : ℕ) :
    (mixLaw (appendLaw w t ht ht') (Fin.lastCases r p)).pmf y =
      (1 - t) * (mixLaw w p).pmf y + t * r.pmf y := by
  simp [mixLaw, appendLaw, Fin.sum_univ_castSucc, mul_assoc, Finset.mul_sum]

/-- An optimal finite input admits no improving one-point perturbation. -/
theorem relativeEntropy_le_of_optimal {k : ℕ} (w : ProbDist (Fin k))
    (p : Fin k → CountableLaw) (r : CountableLaw)
    (hq : ∀ y, 0 < (mixLaw w p).pmf y)
    (hlog : ∀ i, Summable (fun y => (p i).pmf y * Real.log ((mixLaw w p).pmf y)))
    (hr : Summable (fun y => r.pmf y * Real.log ((mixLaw w p).pmf y)))
    (hopt : ∀ (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1),
      countableMI (appendLaw w t ht ht') (Fin.lastCases r p) ≤ countableMI w p) :
    countableRelativeEntropy r.pmf (mixLaw w p).pmf ≤ countableMI w p := by
  let q := mixLaw w p
  have hc : countableMI w p = ∑ i, w.pmf i * countableRelativeEntropy (p i).pmf q.pmf := by
    rw [countableMI_eq_average_relative w p q hlog]
    simp [q, countableRelativeEntropy, relativeTerm_self]
  have hstep (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
      countableRelativeEntropy r.pmf q.pmf - countableMI w p ≤
        countableRelativeEntropy (fun y => (1 - t) * q.pmf y + t * r.pmf y) q.pmf / t := by
    have h := hopt t ht.le ht'
    have hs (i : Fin (k+1)) : Summable
        (fun y => (Fin.lastCases (motive := fun _ => CountableLaw) r p i).pmf y * Real.log (q.pmf y)) := by
      refine Fin.lastCases (motive := fun i => Summable
        (fun y => (Fin.lastCases (motive := fun _ => CountableLaw) r p i).pmf y * Real.log (q.pmf y))) ?_ (fun j => ?_) i
      · simpa using hr
      · simpa using hlog j
    rw [countableMI_eq_average_relative _ _ q hs] at h
    have hm : (mixLaw (appendLaw w t ht.le ht') (Fin.lastCases r p)).pmf =
        (fun y => (1 - t) * q.pmf y + t * r.pmf y) :=
      funext (mixLaw_appendLaw_pmf w p r t ht.le ht')
    rw [hm] at h
    simp only [Fin.sum_univ_castSucc, appendLaw, Fin.lastCases_castSucc, Fin.lastCases_last,
      mul_assoc, ← Finset.mul_sum] at h
    rw [← hc] at h
    apply (le_div_iff₀ ht).2
    linarith
  have he : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), countableRelativeEntropy r.pmf q.pmf - countableMI w p ≤
        countableRelativeEntropy (fun y => (1 - t) * q.pmf y + t * r.pmf y) q.pmf / t := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact hstep t ht.1 ht.2
  have hh := ge_of_tendsto (countableRelativeEntropy_mix_slope (p := r) (q := q) hq hr) he
  linarith

end InfoTheory.Solutions.PoissonChannelDiscreteCapacity
