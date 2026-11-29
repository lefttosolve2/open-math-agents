import InfoTheory.Solutions.PoissonCapacityProof.DirectionalKL
import InfoTheory.Solutions.PoissonCapacityProof.FrozenInterface
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open scoped BigOperators
open Finset

namespace InfoTheory.Solutions.PoissonChannelDiscreteCapacity

open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity

private noncomputable def signedRelative (p q : CountableLaw) (y : ℕ) : ℝ :=
  p.pmf y * (Real.log (p.pmf y) - Real.log (q.pmf y))

private theorem signedRelative_summable (p q : CountableLaw)
    (hlog : Summable (fun y => p.pmf y * Real.log (q.pmf y))) :
    Summable (signedRelative p q) := by
  apply (p.entropySummable.neg.sub hlog).congr
  intro y
  unfold signedRelative entropyTerm
  ring

private theorem countableRelativeEntropy_eq_signed (p q : CountableLaw)
    (hs : Summable (signedRelative p q)) :
    countableRelativeEntropy p.pmf q.pmf = ∑' y, signedRelative p q y := by
  change (∑' y, (signedRelative p q y - p.pmf y + q.pmf y)) = _
  rw [(hs.sub p.hasSum.summable).tsum_add q.hasSum.summable,
    hs.tsum_sub p.hasSum.summable, p.hasSum.tsum_eq, q.hasSum.tsum_eq]
  ring

private theorem optimal_row_relative_eq {k : ℕ} (w : ProbDist (Fin k))
    (p : Fin k → CountableLaw) (i : Fin k) (hi : 0 < w.pmf i)
    (hlog : ∀ j, Summable (fun y => (p j).pmf y * Real.log ((mixLaw w p).pmf y)))
    (hrows : ∀ j, countableRelativeEntropy (p j).pmf (mixLaw w p).pmf ≤ countableMI w p) :
    countableRelativeEntropy (p i).pmf (mixLaw w p).pmf = countableMI w p := by
  let d := fun j => countableRelativeEntropy (p j).pmf (mixLaw w p).pmf
  let C := countableMI w p
  change d i = C
  have havg : C = ∑ j, w.pmf j * d j := by
    change countableMI w p = _
    rw [countableMI_eq_average_relative w p (mixLaw w p) hlog]
    simp only [d, countableRelativeEntropy, relativeTerm_self, tsum_zero, sub_zero]
  have hsum : (∑ j, w.pmf j * (C - d j)) = 0 := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, w.sum_one, one_mul, ← havg, sub_self]
  have hnonneg (j : Fin k) : 0 ≤ w.pmf j * (C - d j) :=
    mul_nonneg (w.nonneg j) (sub_nonneg.mpr (hrows j))
  have h := (single_le_sum (f := fun j => w.pmf j * (C - d j))
    (fun j _ => hnonneg j) (mem_univ i)).trans_eq hsum
  have hzero : w.pmf i * (C - d i) = 0 := le_antisymm h (hnonneg i)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hi.ne')).symm

/-- Jensen's inequality applied to a finite weighted part of a positive output law. -/
private theorem relativeEntropy_le_submixture {ι : Type*} (p q : CountableLaw)
    (r : ι → CountableLaw) (s : Finset ι) (a : ι → ℝ) (b : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (ha₁ : ∑ i ∈ s, a i = 1) (hb : 0 < b)
    (hpos : ∀ i ∈ s, ∀ y, 0 < p.pmf y → 0 < (r i).pmf y)
    (hq : ∀ y, 0 < q.pmf y)
    (hge : ∀ y, (∑ i ∈ s, a i * (b * (r i).pmf y)) ≤ q.pmf y)
    (hpq : Summable (signedRelative p q))
    (hpr : ∀ i ∈ s, Summable (signedRelative p (r i))) :
    countableRelativeEntropy p.pmf q.pmf ≤
      (∑ i ∈ s, a i * ∑' y, signedRelative p (r i) y) - Real.log b := by
  have hrow (y : ℕ) : signedRelative p q y ≤
      (∑ i ∈ s, a i * signedRelative p (r i) y) - p.pmf y * Real.log b := by
    rcases (p.nonneg y).eq_or_lt with hy | hy
    · simp [signedRelative, ← hy]
    have hab : ∀ i ∈ s, 0 < b * (r i).pmf y := fun i hi => mul_pos hb (hpos i hi y hy)
    have hm : 0 < ∑ i ∈ s, a i * (b * (r i).pmf y) := by
      obtain ⟨i, hi, hia⟩ : ∃ i ∈ s, 0 < a i := by
        by_contra! h
        have hz := sum_eq_zero (s := s) (f := a) (fun i hi => le_antisymm (h i hi) (ha i hi))
        rw [ha₁] at hz
        norm_num at hz
      exact (mul_pos hia (hab i hi)).trans_le
        (single_le_sum (f := fun i => a i * (b * (r i).pmf y))
          (fun j hj => mul_nonneg (ha j hj) (hab j hj).le) hi)
    have hj := (strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := s) (w := a)
      (p := fun i => b * (r i).pmf y) ha ha₁ (fun i hi => hab i hi))
    simp only [smul_eq_mul] at hj
    have hjq := hj.trans ((Real.log_le_log_iff hm (hq y)).2 (hge y))
    have hexpand : (∑ i ∈ s, a i * Real.log (b * (r i).pmf y)) =
        Real.log b + ∑ i ∈ s, a i * Real.log ((r i).pmf y) := by
      calc
        _ = ∑ i ∈ s, (a i * Real.log b + a i * Real.log ((r i).pmf y)) := by
          refine sum_congr rfl fun i hi => ?_
          rw [Real.log_mul hb.ne' (hpos i hi y hy).ne', mul_add]
        _ = _ := by rw [sum_add_distrib, ← sum_mul, ha₁, one_mul]
    rw [hexpand] at hjq
    have havg : (∑ i ∈ s, a i * signedRelative p (r i) y) =
        p.pmf y * (Real.log (p.pmf y) - ∑ i ∈ s, a i * Real.log ((r i).pmf y)) := by
      calc
        _ = p.pmf y * ∑ i ∈ s, a i * (Real.log (p.pmf y) - Real.log ((r i).pmf y)) := by
          rw [mul_sum]
          exact sum_congr rfl fun _ _ => by unfold signedRelative; ring
        _ = _ := by
          simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, ha₁, one_mul]
          rw [mul_sub]
    rw [havg]
    unfold signedRelative
    have h := mul_le_mul_of_nonneg_left hjq hy.le
    linarith
  have hs (i : ι) (hi : i ∈ s) := (hpr i hi).mul_left (a i)
  have hf := summable_sum (s := s) (fun i hi => hs i hi)
  have hb' := p.hasSum.summable.mul_right (Real.log b)
  rw [countableRelativeEntropy_eq_signed p q hpq]
  calc
    _ ≤ ∑' y, ((∑ i ∈ s, a i * signedRelative p (r i) y) - p.pmf y * Real.log b) :=
      hpq.tsum_le_tsum hrow (hf.sub hb')
    _ = _ := by
      rw [hf.tsum_sub hb', Summable.tsum_finsetSum (fun i hi => hs i hi), tsum_mul_right,
        p.hasSum.tsum_eq, one_mul]
      simp_rw [tsum_mul_left]

/-- Mass of a unit cell in the square-root coordinate `2√x`. -/
noncomputable def poissonRootCellMass {k : ℕ} (pts : Fin k → ℝ) (w : ProbDist (Fin k))
    (j : ℤ) : ℝ := ∑ i ∈ univ.filter (fun i => ⌊2 * Real.sqrt (pts i)⌋ = j), w.pmf i

/-- A unit cell of an optimal root-coordinate input has mass at most `exp(3/4 - I)`.
The hypothesis `hrows` is the optimal output's divergence bound against every listed row. -/
theorem poissonRootCellMass_le {k : ℕ} (pts : Fin k → ℝ) (h : ∀ i, 0 ≤ pts i)
    (w : ProbDist (Fin k))
    (hq : ∀ y, 0 < (mixLaw w (poissonRows pts h)).pmf y)
    (hlog : ∀ i, Summable (fun y => poissonTrans 0 (pts i) y *
      Real.log ((mixLaw w (poissonRows pts h)).pmf y)))
    (hrows : ∀ i, countableRelativeEntropy (poissonRows pts h i).pmf
      (mixLaw w (poissonRows pts h)).pmf ≤ countableMI w (poissonRows pts h))
    (j : ℤ) : poissonRootCellMass pts w j ≤
      Real.exp ((3 / 4 : ℝ) - countableMI w (poissonRows pts h)) := by
  let r := poissonRows pts h
  let q := mixLaw w r
  let s := univ.filter (fun i => ⌊2 * Real.sqrt (pts i)⌋ = j ∧ 0 < w.pmf i)
  let b := ∑ i ∈ s, w.pmf i
  have hmem (i : Fin k) (hi : i ∈ s) : ⌊2 * Real.sqrt (pts i)⌋ = j ∧ 0 < w.pmf i :=
    (mem_filter.mp hi).2
  have b_eq : b = poissonRootCellMass pts w j := by
    apply sum_subset
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ i, (hmem i hi).1⟩
    · intro i hi hni
      refine le_antisymm ?_ (w.nonneg i)
      exact le_of_not_gt fun hp => hni (mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hi).2, hp⟩)
  rw [← b_eq]
  have hb₀ : 0 ≤ b := sum_nonneg fun i _ => w.nonneg i
  rcases hb₀.eq_or_lt with hb₀ | hb
  · rw [← hb₀]
    exact (Real.exp_pos _).le
  have hs : s.Nonempty := by
    by_contra hn
    have hm : s = ∅ := not_nonempty_iff_eq_empty.mp hn
    simp [b, hm] at hb
  obtain ⟨i, hi, hmin⟩ := exists_min_image s pts hs
  have hopt := optimal_row_relative_eq w r i (hmem i hi).2 hlog hrows
  let a := fun i => w.pmf i / b
  have ha (t : Fin k) (ht : t ∈ s) : 0 ≤ a t := div_nonneg (w.nonneg t) hb.le
  have ha₁ : ∑ t ∈ s, a t = 1 := by
    change (∑ t ∈ s, w.pmf t / b) = 1
    rw [← sum_div]
    exact div_self hb.ne'
  have hsupport (t : Fin k) (ht : t ∈ s) (y : ℕ) (hy : 0 < (r i).pmf y) :
      0 < (r t).pmf y := by
    change 0 < poissonTrans 0 (pts t) y
    match y with
    | 0 => simp [poisson_formula, Real.exp_pos]
    | n + 1 =>
      have hpi : 0 < pts i := by
        by_contra! hnp
        have hz : pts i = 0 := le_antisymm hnp (h i)
        change 0 < poissonTrans 0 (pts i) (n + 1) at hy
        simp [hz, poisson_formula] at hy
      exact poisson_pos (hpi.trans_le (hmin t ht)) _
  have hsub (y : ℕ) : (∑ t ∈ s, a t * (b * (r t).pmf y)) ≤ q.pmf y := by
    calc
      _ = ∑ t ∈ s, w.pmf t * (r t).pmf y := by
        refine sum_congr rfl fun t _ => ?_
        dsimp [a]
        field_simp [hb.ne']
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun t _ _ => mul_nonneg (w.nonneg t) ((r t).nonneg y))
  have hsig (t : Fin k) (ht : t ∈ s) : Summable (signedRelative (r i) (r t)) :=
    (poisson_relative_hasSum (h i) (hmin t ht)).summable
  have hrel := relativeEntropy_le_submixture (r i) q r s a b ha ha₁ hb hsupport hq hsub
    (signedRelative_summable _ _ (hlog i)) hsig
  have hdiv (t : Fin k) (ht : t ∈ s) : (∑' y, signedRelative (r i) (r t) y) ≤ (3 / 4 : ℝ) := by
    have hi' : (j : ℝ) ≤ 2 * Real.sqrt (pts i) := by
      simpa only [(hmem i hi).1] using Int.floor_le (2 * Real.sqrt (pts i))
    have ht' : 2 * Real.sqrt (pts t) < (j : ℝ) + 1 := by
      simpa only [(hmem t ht).1] using Int.lt_floor_add_one (2 * Real.sqrt (pts t))
    have hd := poisson_relative_tsum_le (h i) (hmin t ht)
    have hs₀ : 0 ≤ Real.sqrt (pts t) - Real.sqrt (pts i) :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt (hmin t ht))
    have hs₁ : Real.sqrt (pts t) - Real.sqrt (pts i) ≤ 1 / 2 := by linarith
    have hsq := pow_le_pow_left₀ hs₀ hs₁ 2
    exact hd.trans (by nlinarith)
  have htotal : (∑ t ∈ s, a t * ∑' y, signedRelative (r i) (r t) y) ≤ (3 / 4 : ℝ) := by
    calc
      _ ≤ ∑ t ∈ s, a t * (3 / 4 : ℝ) :=
        sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hdiv t ht) (ha t ht)
      _ = _ := by rw [← sum_mul, ha₁, one_mul]
  change countableRelativeEntropy (r i).pmf q.pmf = countableMI w r at hopt
  rw [hopt] at hrel
  apply (Real.log_le_iff_le_exp hb).mp
  linarith

/-- An information lower bound of the form `log L - D` gives the uniform
inverse-scale bound on floor-cell masses. -/
theorem poissonRootCellMass_le_div {k : ℕ} {pts : Fin k → ℝ} {w : ProbDist (Fin k)}
    {I D L : ℝ} (hL : 0 < L) (hI : Real.log L - D ≤ I)
    (hcell : ∀ j : ℤ, poissonRootCellMass pts w j ≤ Real.exp ((3 / 4 : ℝ) - I))
    (j : ℤ) : poissonRootCellMass pts w j ≤ Real.exp ((3 / 4 : ℝ) + D) / L := by
  calc
    _ ≤ Real.exp ((3 / 4 : ℝ) - I) := hcell j
    _ ≤ Real.exp ((3 / 4 : ℝ) + D - Real.log L) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_sub, Real.exp_log hL]

end InfoTheory.Solutions.PoissonChannelDiscreteCapacity
