import InfoTheory.Solutions.PoissonCapacityProof.FrozenInterface
import InfoTheory.Solutions.PoissonCapacityProof.DualShape

open scoped BigOperators Topology
open Filter

namespace InfoTheory.Solutions.PoissonChannelDiscreteCapacity

open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity

noncomputable def squareDualLaw (m : ℕ) (hm : 0 < m) (c : ℝ) (hc : 0 ≤ c)
    (N : ℕ) : CountableLaw where
  pmf := dualPmf (m ^ 2) (Real.sqrt (2 * (m : ℝ))) c N
  nonneg := fun y => (dualPmf_pos _ (by positivity) hc N y).le
  hasSum := dualPmf_hasSum_one _ (by positivity) hc N
  firstMoment := dualPmf_firstMoment _ (by positivity) hc N

theorem poissonLog_squareDual_summable (m : ℕ) (hm : 0 < m) (c : ℝ) (hc : 0 ≤ c)
    (N : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    Summable (fun y => poissonTrans 0 x y * Real.log ((squareDualLaw m hm c hc N).pmf y)) :=
  dualPmf_log_summable _ (by positivity) hc N _ (poisson_nonneg hx)
    (poisson_hasSum_one hx).summable (poissonLaw x hx).firstMoment

theorem optimalOutput_relative_le {k : ℕ} (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i)
    (w : ProbDist (Fin k)) (q : CountableLaw)
    (hlog : ∀ i, Summable (fun y => poissonTrans 0 (x i) y * Real.log (q.pmf y)))
    (R : ℝ) (hrows : ∀ i, countableRelativeEntropy (poissonTrans 0 (x i)) q.pmf ≤ R) :
    countableRelativeEntropy (mixLaw w (poissonRows x hx)).pmf q.pmf ≤
      R - countableMI w (poissonRows x hx) := by
  have h := countableMI_eq_average_relative w (poissonRows x hx) q hlog
  have hs : (∑ i, w.pmf i * countableRelativeEntropy (poissonTrans 0 (x i)) q.pmf) ≤ R := by
    calc
      _ ≤ ∑ i, w.pmf i * R :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrows i) (w.nonneg i)
      _ = R := by rw [← Finset.sum_mul, w.sum_one, one_mul]
  change countableMI w (poissonRows x hx) =
    (∑ i, w.pmf i * countableRelativeEntropy (poissonTrans 0 (x i)) q.pmf) -
    countableRelativeEntropy (mixLaw w (poissonRows x hx)).pmf q.pmf at h
  linarith

/-- A single output reference bounds the entire frozen finite-input supremum. -/
theorem frozen_capacity_le_of_dual {A : ℝ} (hA : 0 ≤ A) (q : CountableLaw)
    (hq : ∀ y, 0 < q.pmf y)
    (hlog : ∀ x, 0 ≤ x → Summable (fun y => poissonTrans 0 x y * Real.log (q.pmf y)))
    (R : ℝ) (hr : ∀ x, 0 ≤ x → x ≤ A → countableRelativeEntropy (poissonTrans 0 x) q.pmf ≤ R) :
    Real.log 2 * dtpcCapacity 0 A A ≤ R := by
  have hb := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [mul_comm]
  apply (le_div_iff₀ hb).1
  unfold dtpcCapacity
  apply csSup_le
  · exact ⟨dtpcDiscreteMI 0 1 (fun _ => 0) ProbDist.uniform, 1,
      (fun _ => 0), ProbDist.uniform, (fun _ => ⟨le_rfl, hA⟩), by simp [hA], rfl⟩
  · rintro _ ⟨k, pts, w, hx, _, rfl⟩
    apply (le_div_iff₀ hb).2
    let h := fun i => (hx i).1
    rw [mul_comm, ← countableMI_eq_frozen pts h w]
    have hs := optimalOutput_relative_le pts h w q (fun i => hlog _ (h i)) R
      (fun i => hr _ (h i) (hx i).2)
    have hn : 0 ≤ countableRelativeEntropy (mixLaw w (poissonRows pts h)).pmf q.pmf :=
      tsum_nonneg (fun y => relativeTerm_nonneg ((mixLaw w (poissonRows pts h)).nonneg y) (hq y))
    linarith

theorem sumAbs_sub_le {p q r : ℕ → ℝ}
    (hp : Summable p) (hq : Summable q) (hr : Summable r) :
    (∑' y, |p y - r y|) ≤ (∑' y, |p y - q y|) + ∑' y, |q y - r y| := by
  have hpq : Summable (fun y => |p y - q y|) := by
    simpa only [Real.norm_eq_abs] using (hp.sub hq).norm
  have hqr : Summable (fun y => |q y - r y|) := by
    simpa only [Real.norm_eq_abs] using (hq.sub hr).norm
  have hpr : Summable (fun y => |p y - r y|) := by
    simpa only [Real.norm_eq_abs] using (hp.sub hr).norm
  rw [← hpq.tsum_add hqr]
  exact hpr.tsum_le_tsum
    (fun y => by simpa only [sub_add_sub_cancel] using abs_add_le (p y - q y) (q y - r y))
    (hpq.add hqr)

/-- A sharp lower bound on capacity and uniform dual upper bounds force flat output. -/
theorem tendsto_optimalOutput_flat_of_dual {k M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    (pts : (m : ℕ) → Fin (k m) → ℝ) (w : (m : ℕ) → ProbDist (Fin (k m)))
    (hx : ∀ m i, 0 ≤ pts m i)
    (hpeak : ∀ᶠ m : ℕ in atTop, ∀ i, pts m i ≤ (M m : ℝ)^2)
    (hopt : ∀ᶠ m : ℕ in atTop, dtpcDiscreteMI 0 (k m) (pts m) (w m) =
      dtpcCapacity 0 ((M m : ℝ)^2) ((M m : ℝ)^2))
    (H : ℝ)
    (hlower : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      Real.log (2 * (m : ℝ)) - H - ε ≤
        Real.log 2 * dtpcCapacity 0 ((m : ℝ)^2) ((m : ℝ)^2))
    (hupper : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 ≤ c ∧ ∃ N : ℕ,
      ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 0 ≤ x → x ≤ (m : ℝ)^2 →
        countableRelativeEntropy (poissonTrans 0 x)
          (dualPmf (m^2) (Real.sqrt (2 * (m : ℝ))) c N) ≤
        Real.log (2 * (m : ℝ)) - H + ε) :
    Tendsto (fun m : ℕ => ∑' y,
      |(mixLaw (w m) (poissonRows (pts m) (hx m))).pmf y - dualFlatPmf ((M m)^2) y|)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / 12
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨c, hc, N, hu⟩ := hupper (δ^2) (sq_pos_of_pos hδ)
  have hl := hlower (δ^2) (sq_pos_of_pos hδ)
  have hd := (Metric.tendsto_nhds.1 (tendsto_dualPmf_l1 hc N)) δ hδ
  filter_upwards [hM.eventually (eventually_gt_atTop (0 : ℕ)), hpeak, hopt,
    hM.eventually hl, hM.eventually hu, hM.eventually hd]
    with n hm hpm hom hlm hum hdm
  let m := M n
  let p := mixLaw (w n) (poissonRows (pts n) (hx n))
  let q := squareDualLaw m hm c hc N
  have hlog (i : Fin (k n)) : Summable
      (fun y => (poissonRows (pts n) (hx n) i).pmf y * Real.log (q.pmf y)) :=
    poissonLog_squareDual_summable m hm c hc N (pts n i) (hx n i)
  have hr := optimalOutput_relative_le (pts n) (hx n) (w n) q hlog
    (Real.log (2 * (m : ℝ)) - H + δ^2)
    (fun i => hum (pts n i) (hx n i) (hpm i))
  rw [countableMI_eq_frozen, hom] at hr
  have hrel : countableRelativeEntropy p.pmf q.pmf ≤ 2 * δ ^ 2 := by
    change countableRelativeEntropy p.pmf q.pmf ≤
      Real.log (2 * (m : ℝ)) - H + δ ^ 2 -
      Real.log 2 * dtpcCapacity 0 ((m : ℝ)^2) ((m : ℝ)^2) at hr
    change Real.log (2 * (m : ℝ)) - H - δ ^ 2 ≤ _ at hlm
    linarith
  have hlogmix : Summable (fun y => p.pmf y * Real.log (q.pmf y)) :=
    dualPmf_log_summable _ (by positivity) hc N _ p.nonneg p.hasSum.summable p.firstMoment
  have hpq := countableL1_le_relativeEntropy p q
    (dualPmf_pos _ (by positivity) hc N) hlogmix hδ
  have hpq' : (∑' y, |p.pmf y - q.pmf y|) ≤ 3 * δ := by
    calc
      _ ≤ 2 * δ + countableRelativeEntropy p.pmf q.pmf / (2 * δ) := hpq
      _ ≤ 2 * δ + δ := by
        have hratio : countableRelativeEntropy p.pmf q.pmf / (2 * δ) ≤ δ := by
          refine (div_le_iff₀ (show 0 < 2 * δ by positivity)).2 ?_
          convert hrel using 1
          ring
        exact add_le_add (le_refl _) hratio
      _ = _ := by ring
  have hrflat := (dualFlatPmf_hasSum_one (show 0 < m^2 by positivity)).summable
  have htri := sumAbs_sub_le p.hasSum.summable q.hasSum.summable hrflat
  have hq' : (∑' y, |q.pmf y - dualFlatPmf (m^2) y|) < δ := by
    refine (le_abs_self (∑' y, |q.pmf y - dualFlatPmf (m^2) y|)).trans_lt ?_
    change dist (∑' y, |q.pmf y - dualFlatPmf (m^2) y|) 0 < δ at hdm
    simpa only [Real.dist_eq, sub_zero] using hdm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg (fun _ => abs_nonneg _))]
  change (∑' y, |p.pmf y - dualFlatPmf (m^2) y|) < ε
  have hbound := lt_of_le_of_lt htri (add_lt_add_of_le_of_lt hpq' hq')
  dsimp [δ] at hbound
  linarith

end InfoTheory.Solutions.PoissonChannelDiscreteCapacity
