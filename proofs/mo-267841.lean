import OMAStatements.S_mo_267841

namespace OMA.HeineContinuation

open OMA.S_mo_267841
open Filter Topology
private noncomputable def coeff (a b c q : ℂ) (n : ℕ) :=
  qPoch a q n * qPoch b q n / (qPoch c q n * qPoch q q n)

private theorem geom_factor (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖-(a*q^n)‖) := by
  simpa [norm_mul] using (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖a‖

private theorem poch_limit (a q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (qPoch a q) atTop (𝓝 (∏' n : ℕ, (1-a*q^n))) := by
  have h := multipliable_one_add_of_summable (geom_factor a q hq)
  change Tendsto (fun n => ∏ i ∈ Finset.range n, (1-a*q^i)) _ _
  simpa [sub_eq_add_neg] using h.hasProd.tendsto_prod_nat

private theorem nonzero_limit (a q : ℂ) (hq : ‖q‖ < 1) (ha : ∀ n : ℕ, a*q^n ≠ 1) :
    (∏' n : ℕ, (1-a*q^n)) ≠ 0 := by
  simpa [sub_eq_add_neg] using tprod_one_add_ne_zero_of_summable
    (fun n : ℕ => show 1 + -(a*q^n) ≠ 0 by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr (ha n).symm)
    (geom_factor a q hq)

private theorem q_no_root (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) : q*q^n ≠ 1 := by
  intro h
  have hn := congrArg norm h
  rw [← pow_succ', norm_pow, norm_one] at hn
  exact (pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)).ne hn

private theorem coeff_bounded (a b c q : ℂ) (hq : ‖q‖ < 1)
    (hc : ∀ n : ℕ, c*q^n ≠ 1) : ∃ B : ℝ, ∀ n, ‖coeff a b c q n‖ ≤ B := by
  have h := ((poch_limit a q hq).mul (poch_limit b q hq)).div
    ((poch_limit c q hq).mul (poch_limit q q hq))
    (mul_ne_zero (nonzero_limit c q hq hc) (nonzero_limit q q hq (q_no_root q hq)))
  obtain ⟨B, hB⟩ := h.norm.isBoundedUnder_le.bddAbove_range
  exact ⟨B, fun n => hB ⟨n, rfl⟩⟩

private theorem disc_analytic (a b c q z : ℂ) (hq : ‖q‖ < 1)
    (hc : ∀ n : ℕ, c*q^n ≠ 1) (hz : ‖z‖ < 1) : AnalyticAt ℂ (phi21 a b c q) z := by
  let P := FormalMultilinearSeries.ofScalars ℂ (coeff a b c q)
  obtain ⟨B,hB⟩ := coeff_bounded a b c q hq hc
  have hR : 1 ≤ P.radius := by
    apply P.le_radius_of_bound (r := 1) B
    simpa only [P, FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one] using hB
  have hm : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact (ENNReal.ofReal_lt_one).2 hz
  have heq : phi21 a b c q = P.sum := by
    ext w
    exact (FormalMultilinearSeries.ofScalars_sum_eq (coeff a b c q) w).symm
  rw [heq]
  exact (P.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hR)).analyticAt_of_mem
    (Metric.eball_subset_eball hR hm)

private theorem coeff_step (a b c q : ℂ) (hq : ‖q‖ < 1) (hc : ∀ n : ℕ, c*q^n ≠ 1) (n : ℕ) :
    coeff a b c q (n+1) * (1-c*q^n) * (1-q*q^n) =
    coeff a b c q n * (1-a*q^n) * (1-b*q^n) := by
  have step (v : ℂ) : qPoch v q (n+1) = qPoch v q n * (1-v*q^n) := Finset.prod_range_succ ..
  have cancel (A B C D s t u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) :
      A*s*(B*t)/(C*u*(D*v))*u*v = A*B/(C*D)*s*t := by
    calc
      _ = (A*B/(C*D)*s*t)*(u⁻¹*u)*(v⁻¹*v) := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
      _ = _ := by rw [inv_mul_cancel₀ hu, inv_mul_cancel₀ hv, mul_one, mul_one]
  simpa only [coeff, step] using cancel (qPoch a q n) (qPoch b q n) (qPoch c q n)
    (qPoch q q n) _ _ _ _ (sub_ne_zero.mpr (hc n).symm) (sub_ne_zero.mpr (q_no_root q hq n).symm)

private theorem series_sum (a b c q w : ℂ) (hq : ‖q‖ < 1)
    (hc : ∀ n : ℕ, c*q^n ≠ 1) (hw : ‖w‖ < 1) :
    HasSum (fun n => coeff a b c q n * w^n) (phi21 a b c q w) := by
  obtain ⟨B,hB⟩ := coeff_bounded a b c q hq hc
  have hs := (summable_geometric_of_lt_one (norm_nonneg w) hw).mul_left B
  have hsum : Summable (fun n => coeff a b c q n * w^n) := hs.of_norm_bounded (fun n => by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hB n) (pow_nonneg (norm_nonneg w) n))
  exact hsum.hasSum

private noncomputable def extend (a b c q : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((q+c-q*(a+b)*z)*f (q*z) + (q*a*b*z-c)*f (q*(q*z))) / (q*(1-z))

private theorem contracts {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) : ‖q*z‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg z) hq.le).trans_lt hz

/-- Summing the coefficient recurrence gives the two-dilation equation on the unit disk. -/
private theorem disc_equation (a b c q z : ℂ) (h0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hc : ∀ n : ℕ, c*q^n ≠ 1) (hz : ‖z‖ < 1) :
    extend a b c q (phi21 a b c q) z = phi21 a b c q z := by
  let w := coeff a b c q
  let f := phi21 a b c q
  have H := series_sum a b c q z hq hc hz
  have J := series_sum a b c q (q*z) hq hc (contracts hq hz)
  have K := series_sum a b c q (q*(q*z)) hq hc (contracts hq (contracts hq hz))
  let L (n : ℕ) := w n * (q-c*q^n)*(1-q^n)*z^n
  let R (n : ℕ) := q*w n*(1-a*q^n)*(1-b*q^n)*z^n
  have hL : HasSum L (q*f z - (q+c)*f (q*z) + c*f (q*(q*z))) := by
    apply ((H.mul_left q |>.sub (J.mul_left (q+c))).add (K.mul_left c)).congr_fun
    intro n
    simp only [L,w,mul_pow]
    ring
  have hR : HasSum R (q*f z - q*(a+b)*f (q*z) + q*a*b*f (q*(q*z))) := by
    apply ((H.mul_left q |>.sub (J.mul_left (q*(a+b)))).add (K.mul_left (q*a*b))).congr_fun
    intro n
    simp only [R,w,mul_pow]
    ring
  have step (n : ℕ) : L (n+1) = z * R n := by
    calc
      L (n+1) = q * (coeff a b c q (n+1)*(1-c*q^n)*(1-q*q^n)) *z^(n+1) := by
        simp only [L,w,pow_succ]; ring
      _ = z * R n := by rw [coeff_step a b c q hq hc]; simp only [R,w,pow_succ]; ring
  have htail := (hR.mul_left z).congr_fun step
  have hall := (hasSum_nat_add_iff (f := L) 1).mp htail
  have hx := hL.unique hall
  simp only [Finset.sum_range_one, L, pow_zero, sub_self, mul_zero, zero_mul, add_zero] at hx
  have dz : 1-z ≠ 0 := by
    apply sub_ne_zero.mpr
    rintro rfl
    simp at hz
  apply (div_eq_iff (mul_ne_zero h0 dz)).2
  change (q+c-q*(a+b)*z)*f (q*z) + (q*a*b*z-c)*f (q*(q*z)) = f z*(q*(1-z))
  linear_combination -hx

/-- Iterating the dilation equation extends across the disks defined by ‖q‖ⁿ ‖z‖ < 1. -/
private theorem continuation (a b c q : ℂ) (hzero : q ≠ 0) (hq : ‖q‖ < 1) (f : ℂ → ℂ)
    (ha : ∀ z, ‖z‖ < 1 → AnalyticAt ℂ f z)
    (he : ∀ z, ‖z‖ < 1 → extend a b c q f z = f z) :
    ∃ g : ℂ → ℂ, Meromorphic g ∧ (∀ z, ‖z‖ < 1 → g z = f z) ∧
      ∀ z, (∀ k : ℕ, q^k*z ≠ 1) → AnalyticAt ℂ g z := by
  let D (n : ℕ) (z : ℂ) := ‖q‖^n * ‖z‖ < 1
  let F (n : ℕ) := (extend a b c q)^[n] f
  have nextF (n : ℕ) : F (n+1) = extend a b c q (F n) := Function.iterate_succ_apply' ..
  have down {n : ℕ} {z : ℂ} (h : D (n+1) z) : D n (q*z) := by
    simpa only [D,norm_mul,pow_succ,mul_assoc] using h
  have shrink {n : ℕ} {z : ℂ} (h : D n z) : D n (q*z) := by
    apply lt_of_le_of_lt _ h
    simpa only [norm_mul] using mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg z) hq.le) (pow_nonneg (norm_nonneg q) n)
  have grow {n : ℕ} {z : ℂ} (h : D n z) : D (n+1) z := by
    calc
      ‖q‖^(n+1)*‖z‖ = ‖q‖*(‖q‖^n*‖z‖) := by ring
      _ ≤ ‖q‖^n*‖z‖ := mul_le_of_le_one_left (by positivity) hq.le
      _ < 1 := h
  have compat (n : ℕ) (z : ℂ) (hz : D n z) : F (n+1) z = F n z := by
    induction n generalizing z with
    | zero => exact he z (by simpa [D] using hz)
    | succ n ih =>
      rw [nextF (n+1)]
      calc
        _ = extend a b c q (F n) z := by simp only [extend,ih _ (down hz),ih _ (shrink (down hz))]
        _ = _ := by rw [nextF n]
  have hm (n : ℕ) (z : ℂ) (hz : D n z) : MeromorphicAt (F n) z := by
    induction n generalizing z with
    | zero => exact (ha z (by simpa [D] using hz)).meromorphicAt
    | succ n ih =>
      have h₁ := (ih _ (down hz)).comp_analyticAt (g := fun x : ℂ => q*x) (by fun_prop)
      have h₂ := (ih _ (shrink (down hz))).comp_analyticAt (g := fun x : ℂ => q*(q*x)) (by fun_prop)
      change MeromorphicAt (fun x => F n (q*x)) z at h₁
      change MeromorphicAt (fun x => F n (q*(q*x))) z at h₂
      rw [nextF]
      have hA : MeromorphicAt (fun x : ℂ => q+c-q*(a+b)*x) z := by fun_prop
      have hB : MeromorphicAt (fun x : ℂ => q*a*b*x-c) z := by fun_prop
      have hC : MeromorphicAt (fun x : ℂ => q*(1-x)) z := by fun_prop
      exact ((hA.mul h₁).add (hB.mul h₂)).div hC
  have regular (n : ℕ) (z : ℂ) (hz : D n z) (away : ∀ k : ℕ, q^k*z ≠ 1) :
      AnalyticAt ℂ (F n) z := by
    induction n generalizing z with
    | zero => exact ha z (by simpa [D] using hz)
    | succ n ih =>
      have shift (w : ℂ) (h : ∀ k : ℕ, q^k*w ≠ 1) (k : ℕ) : q^k*(q*w) ≠ 1 := by
        simpa [pow_succ, mul_assoc] using h (k+1)
      have h₁ := (ih _ (down hz) (shift z away)).comp (f := fun x : ℂ => q*x) (by fun_prop)
      have h₂ := (ih _ (shrink (down hz)) (shift _ (shift z away))).comp
        (f := fun x : ℂ => q*(q*x)) (by fun_prop)
      have hA : AnalyticAt ℂ (fun x : ℂ => q+c-q*(a+b)*x) z := by fun_prop
      have hB : AnalyticAt ℂ (fun x : ℂ => q*a*b*x-c) z := by fun_prop
      have hC : AnalyticAt ℂ (fun x : ℂ => q*(1-x)) z := by fun_prop
      rw [nextF]
      exact ((hA.mul h₁).add (hB.mul h₂)).div hC (mul_ne_zero hzero
          (sub_ne_zero.mpr (by simpa using (away 0).symm)))
  have covers (z : ℂ) : ∃ n, D n z := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).mul_const ‖z‖
    exact ((h.eventually_lt_const (by simp : 0*‖z‖ < 1))).exists
  let g (z : ℂ) := F (Nat.find (covers z)) z
  have agree (n : ℕ) (z : ℂ) (hz : D n z) : g z = F n z := by
    have h := Nat.find_min' (covers z) hz
    have up (k : ℕ) (hk : Nat.find (covers z) ≤ k) : D k z ∧ g z = F k z := by
      induction k, hk using Nat.le_induction with
      | base => exact ⟨Nat.find_spec (covers z),rfl⟩
      | succ k _ ih => exact ⟨grow ih.1, ih.2.trans (compat k z ih.1).symm⟩
    exact (up n h).2
  have agreesNear (n : ℕ) (z : ℂ) (hn : D n z) : F n =ᶠ[𝓝 z] g := by
    have env : ∀ᶠ w in 𝓝 z, D n w :=
      (continuous_const.mul continuous_norm).continuousAt.eventually_lt continuousAt_const hn
    exact env.mono fun w hw => (agree n w hw).symm
  refine ⟨g, ?_, (fun z hz => agree 0 z (by simpa [D] using hz)), ?_⟩
  · intro z
    obtain ⟨n,hn⟩ := covers z
    exact (hm n z hn).congr (nhdsWithin_le_nhds (agreesNear n z hn))
  · intro z away
    obtain ⟨n,hn⟩ := covers z
    exact (regular n z hn away).congr (agreesNear n z hn)

/-- The only possible poles lie at reciprocal nonnegative powers of q. -/
theorem regularContinuation (a b c q : ℂ) (hpos : 0 < ‖q‖) (hq : ‖q‖ < 1)
    (hc : ∀ n : ℕ, c*q^n ≠ 1) :
    ∃ g : ℂ → ℂ, Meromorphic g ∧ (∀ z, ‖z‖ < 1 → g z = phi21 a b c q z) ∧
      ∀ z, (∀ k : ℕ, q^k*z ≠ 1) → AnalyticAt ℂ g z :=
  continuation a b c q (norm_pos_iff.mp hpos) hq (phi21 a b c q)
    (fun z hz => disc_analytic a b c q z hq hc hz)
    (fun z hz => disc_equation a b c q z (norm_pos_iff.mp hpos) hq hc hz)

end OMA.HeineContinuation

theorem OMA.solution : type_of% @OMA.S_mo_267841.main := by
  intro a b c q hp hq hc
  obtain ⟨g, hm, he, _⟩ := OMA.HeineContinuation.regularContinuation a b c q hp hq hc
  exact ⟨g, hm, he⟩
