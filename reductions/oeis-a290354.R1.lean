import OMAStatements.S_oeis_a290354

-- Credit: @DoyeonKim3604
-- Source: https://github.com/Mapika/open-math-agents/blob/79f47d5e9471efae7bee99874a4b6d35e262a56a/research/bell-level-ratio/inversion.md
-- Source: https://github.com/Mapika/open-math-agents/blob/79f47d5e9471efae7bee99874a4b6d35e262a56a/research/bell-level-ratio/certificate.md
-- These are the inverse exponential iteration and defect estimate for labelled
-- trees. Here the first n-K steps are Euler transforms. Their additional
-- drift is B, and the Fourier scale of the last K steps is 1 - 1/(3K).

open Real MeasureTheory Filter Asymptotics OMA.S_oeis_a290354
open scoped Topology

namespace OMA.R_oeis_a290354_R1

/-- In the first n-K Euler transforms use the angle variable for the
Riccati flow. In the last K steps compare with exp(y)-1 and use the
inverse iterate on the vertical contour. The frequency adjustment L
comes from the linear term of the logarithmic phase correction. -/
def H1 : Prop :=
  let K (n : ℕ) := ⌊(n:ℝ)^(1/8:ℝ)⌋₊
  let B := log ((π/2)/Real.sqrt 2)/3 + π/6 + π^2/16 - 1/2
  let r (n : ℕ) := π/(2*(n:ℝ)) * exp ((log ((n:ℝ)/K n)/3 - (B+10))/n)
  let F (n : ℕ) := (∫ t : ℝ in (0:ℝ)..2*π, ∑' k : ℕ,
    ((T n k:ℂ)*(r n:ℂ)^k) * Complex.exp (((k:ℂ)-n)*Complex.I*(t:ℂ))).re / (2*π)
  let P (z : ℂ) := 2 / Complex.log (1+2/z)
  let L (n : ℕ) : ℝ := (1 - 1/(3*(K n:ℝ)))⁻¹
  let G (n : ℕ) (v : ℝ) : ℝ :=
    let z := (37:ℂ) + Complex.I*(v:ℂ)
    (K n:ℝ)^(1/3:ℝ) *
      (Complex.exp ((L n:ℂ) * ((P^[K n]) z - (K n:ℂ) - 10)) / z^2).re
  Tendsto (fun n : ℕ => (n:ℝ)*(K n:ℝ)^(1/3:ℝ)*F n - (∫ v : ℝ, G n v)/π)
    atTop (𝓝 0)

/-- Convergence of the vertical-line integrands with an integrable
majorant. The inverse-iteration defect is of order 1/|z|². -/
def H2 : Prop :=
  let K (n : ℕ) := ⌊(n:ℝ)^(1/8:ℝ)⌋₊
  let P (z : ℂ) := 2 / Complex.log (1+2/z)
  let L (n : ℕ) : ℝ := (1 - 1/(3*(K n:ℝ)))⁻¹
  let G (n : ℕ) (v : ℝ) : ℝ :=
    let z := (37:ℂ) + Complex.I*(v:ℂ)
    (K n:ℝ)^(1/3:ℝ) *
      (Complex.exp ((L n:ℂ) * ((P^[K n]) z - (K n:ℂ) - 10)) / z^2).re
  ∃ g b : ℝ → ℝ, Integrable b ∧
    (∀ n, AEStronglyMeasurable (G n) volume) ∧
    (∀ n, ∀ᵐ v ∂volume, ‖G n v‖ ≤ b v) ∧
    ∀ v, Tendsto (fun n => G n v) atTop (𝓝 (g v))

/-- Numerical enclosure of the limiting contour integral, including
the drift B for trees with unlabelled leaves. -/
def H3 : Prop :=
  let K (n : ℕ) := ⌊(n:ℝ)^(1/8:ℝ)⌋₊
  let B := log ((π/2)/Real.sqrt 2)/3 + π/6 + π^2/16 - 1/2
  let P (z : ℂ) := 2 / Complex.log (1+2/z)
  let L (n : ℕ) : ℝ := (1 - 1/(3*(K n:ℝ)))⁻¹
  let G (n : ℕ) (v : ℝ) : ℝ :=
    let z := (37:ℂ) + Complex.I*(v:ℂ)
    (K n:ℝ)^(1/3:ℝ) *
      (Complex.exp ((L n:ℂ) * ((P^[K n]) z - (K n:ℂ) - 10)) / z^2).re
  ∀ g : ℝ → ℝ, (∀ v, Tendsto (fun n => G n v) atTop (𝓝 (g v))) →
    4.4923 ≤ exp (B+10) * ((∫ v : ℝ, g v)/π) ∧
    exp (B+10) * ((∫ v : ℝ, g v)/π) < 4.4924

open Finset

lemma tab_length (s : ℕ → ℚ) (n : ℕ) : (etab s n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [etab,ih]

lemma tab_value (s : ℕ → ℚ) (n k : ℕ) (h : k ≤ n) :
    (etab s n).getD k 0 = euler s k := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [etab,List.getD_append _ _ _ _ (by rw [tab_length]; omega)]
    exact ih

lemma recurrence (s : ℕ → ℚ) (n : ℕ) :
    ((n+1:ℕ):ℂ) * (euler s (n+1):ℂ) =
      ∑ k ∈ range (n+1), (cc s (k+1):ℂ) * (euler s (n-k):ℂ) := by
  have e : ((n+1:ℕ):ℚ) * euler s (n+1) =
      ∑ k ∈ range (n+1), cc s (k+1) * euler s (n-k) := by
    unfold euler
    rw [etab,List.getD_append_right _ _ _ _ (by rw [tab_length])]
    simp only [tab_length,Nat.sub_self,List.getD_eq_getElem?_getD,List.getElem?_cons_zero,
      Option.getD_some,Nat.cast_succ]
    rw [mul_div_cancel₀ _ (by positivity)]
    apply sum_congr rfl
    intro k _
    exact congrArg (cc s (k+1) * ·) (tab_value s n (n-k) (by omega))
  exact_mod_cast e

lemma cc_bound (s : ℕ → ℚ) (r : ℝ) (hr : 0 < r) (hr' : r < 1) (k : ℕ)
    (hs : Summable fun d => ‖(s d:ℂ)‖ * r^d) :
    ‖(cc s k:ℂ)‖ * r^k ≤ (k:ℝ) * ∑' d, ‖(s d:ℂ)‖ * r^d := by
  unfold cc
  push_cast
  calc
    _ ≤ (∑ d ∈ k.divisors, ‖(d:ℂ)*(s d:ℂ)‖) * r^k :=
      mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
    _ ≤ k * ∑ d ∈ k.divisors, ‖(s d:ℂ)‖ * r^d := by
      rw [sum_mul, mul_sum]
      apply sum_le_sum
      intro d hd
      have hh := Nat.mem_divisors.mp hd
      have hk := Nat.le_of_dvd (Nat.pos_of_ne_zero hh.2) hh.1
      rw [norm_mul,Complex.norm_natCast,← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (norm_nonneg _))
        (pow_le_pow_of_le_one hr.le hr'.le hk) (by positivity) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (by intros; positivity)) (by positivity)

lemma cc_summable (s : ℕ → ℚ) (r : ℝ) (hr : 0 < r) (hr' : r < 1)
    (hs : ∀ t : ℝ, 0 < t → t < 1 → Summable fun d => ‖(s d:ℂ)‖ * t^d) :
    Summable fun k => ‖(cc s k:ℂ)‖ * r^k := by
  obtain ⟨t,hrt,ht⟩ := exists_between hr'
  have ht' := hr.trans hrt
  have hg : ‖r/t‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (by positivity),div_lt_one ht']
    exact hrt
  let M := ∑' d, ‖(s d:ℂ)‖ * t^d
  have e : Summable fun k : ℕ => (k:ℝ)*(r/t)^k*M := by
    simpa using (summable_pow_mul_geometric_of_norm_lt_one 1 hg).mul_right M
  refine e.of_nonneg_of_le (by intros; positivity) ?_
  intro k
  have h := mul_le_mul_of_nonneg_right (cc_bound s t ht' ht k (hs t ht' ht))
    (by positivity : 0 ≤ (r/t)^k)
  rw [mul_assoc _ (t^k),← mul_pow,mul_div_cancel₀ _ ht'.ne'] at h
  dsimp [M]
  linarith only [h]

lemma euler_bound (s : ℕ → ℚ) (r : ℝ) (hr : 0 < r)
    (hs : Summable fun j => ‖(cc s (j+1):ℂ)‖ * r^(j+1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖(euler s k:ℂ)‖ * r^k ≤ C := by
  let M := ∑' j : ℕ, ‖(cc s (j+1):ℂ)‖ * r^(j+1)
  obtain ⟨N,hN⟩ := exists_nat_gt M
  let C := ∑ j ∈ range (N+1), ‖(euler s j:ℂ)‖ * r^j
  have hc : 0 ≤ C := sum_nonneg (by intros; positivity)
  refine ⟨C,hc,?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k ≤ N
    · exact single_le_sum (f:=fun j => ‖(euler s j:ℂ)‖ * r^j)
        (by intros; positivity) (mem_range.mpr (Nat.lt_succ_of_le hk))
    obtain ⟨n,rfl⟩ : ∃ n, k=n+1 := ⟨k-1,by omega⟩
    have hm : M < ((n+1:ℕ):ℝ) := hN.trans (by exact_mod_cast (show N<n+1 by omega))
    apply le_of_mul_le_mul_left _ (show 0 < ((n+1:ℕ):ℝ) by positivity)
    calc
      _ = ‖((n+1:ℕ):ℂ) * (euler s (n+1):ℂ)‖ * r^(n+1) := by
        rw [norm_mul,Complex.norm_natCast,mul_assoc]
      _ ≤ (∑ j ∈ range (n+1), ‖(cc s (j+1):ℂ)*(euler s (n-j):ℂ)‖) * r^(n+1) := by
        rw [recurrence]
        exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
      _ ≤ (∑ j ∈ range (n+1), ‖(cc s (j+1):ℂ)‖*r^(j+1)) * C := by
        rw [sum_mul,sum_mul]
        apply sum_le_sum
        intro j hj
        have hj' := mem_range.mp hj
        rw [norm_mul,show r^(n+1)=r^(j+1)*r^(n-j) by rw [← pow_add]; congr 1; omega,
            mul_mul_mul_comm]
        exact mul_le_mul_of_nonneg_left (ih (n-j) (by omega)) (by positivity)
      _ ≤ M * C := mul_le_mul_of_nonneg_right (hs.sum_le_tsum _ (by intros; positivity)) hc
      _ ≤ _ := mul_le_mul_of_nonneg_right hm.le hc

lemma analytic (m : ℕ) (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    Summable fun k : ℕ => ‖(T m k:ℂ)‖ * r^k := by
  induction m generalizing r with
  | zero =>
    apply summable_of_ne_finset_zero (s:=range 2)
    intro k hk
    have hb : ¬k ≤ 1 := by simp at hk; omega
    simp [T,hb]
  | succ m ih =>
    obtain ⟨t,hrt,ht⟩ := exists_between hr'
    have ht' := hr.trans hrt
    have hs := cc_summable (T m) t ht' ht ih
    obtain ⟨C,_,hC⟩ := euler_bound (T m) t ht' ((summable_nat_add_iff 1).mpr hs)
    have e := (summable_geometric_of_lt_one (by positivity : 0 ≤ r/t)
      ((div_lt_one ht').mpr hrt)).mul_left C
    refine e.of_nonneg_of_le (by intros; positivity) ?_
    intro k
    have h := mul_le_mul_of_nonneg_right (hC k) (by positivity : 0 ≤ (r/t)^k)
    rw [mul_assoc _ (t^k),← mul_pow,mul_div_cancel₀ _ ht'.ne'] at h
    exact h

lemma radius (n k : ℕ) (A : ℝ) (hn : (10:ℝ) ≤ n) (ha : -2*A ≤ n)
    (hk : 1 ≤ k) :
    0 < π/(2*(n:ℝ)) * exp ((log ((n:ℝ)/k)/3 - A)/n) ∧
    π/(2*(n:ℝ)) * exp ((log ((n:ℝ)/k)/3 - A)/n) < 1 := by
  have hn' : 0 < (n:ℝ) := by linarith
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hq : (n:ℝ)/k ≤ n := div_le_self hn'.le hk'
  have hr := Real.log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ)/k)
  have hs : (log ((n:ℝ)/k)/3-A)/n ≤ 1 := (div_le_iff₀ hn').2 (by linarith)
  have ht : exp ((log ((n:ℝ)/k)/3-A)/n) < 3 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr hs) (by linarith [Real.exp_one_lt_d9])
  refine ⟨by positivity,?_⟩
  apply lt_trans (mul_lt_mul_of_pos_left ht (by positivity : 0 < π/(2*(n:ℝ))))
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  linarith [Real.pi_lt_four]

lemma absconv_at_radius (A : ℝ) :
    let K (n : ℕ) := ⌊(n:ℝ)^(1/8:ℝ)⌋₊
    let r (n : ℕ) := π/(2*(n:ℝ)) * exp ((log ((n:ℝ)/K n)/3 - A)/n)
    ∀ᶠ n in atTop, Summable fun k : ℕ => ‖(T n k:ℂ)*(r n:ℂ)^k‖ := by
  intro K r
  obtain ⟨N,hN⟩ := exists_nat_gt (-2*A)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 10] with n hn h10
  have hk : 1 ≤ K n := Nat.floor_pos.mpr
    (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num))
  have hr : 0 < r n ∧ r n < 1 := radius n (K n) A (by exact_mod_cast h10)
    (hN.le.trans (by exact_mod_cast hn)) hk
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr.1]
  exact analytic n (r n) hr.1 hr.2

lemma orthogonal (n k : ℕ) :
    (∫ t : ℝ in (0:ℝ)..2*π,
      Complex.exp (((k:ℂ)-n)*Complex.I*(t:ℂ))) =
      if k=n then ((2*π:ℝ):ℂ) else 0 := by
  split_ifs with h
  · subst k
    simp
  · have h' : (k:ℂ) ≠ n := by exact_mod_cast h
    rw [integral_exp_mul_complex (mul_ne_zero (sub_ne_zero.mpr h') Complex.I_ne_zero)]
    have e : ((k:ℂ)-n)*Complex.I*((2*π:ℝ):ℂ) =
        (((k:ℤ)-n):ℤ) * (2*(π:ℂ)*Complex.I) := by
      push_cast
      ring
    rw [e,Complex.exp_int_mul_two_pi_mul_I]
    simp

lemma extract (n : ℕ) (b : ℕ → ℂ) (hs : Summable fun k => ‖b k‖) :
    (∫ t : ℝ in (0:ℝ)..2*π, ∑' k : ℕ,
      b k * Complex.exp (((k:ℂ)-n)*Complex.I*(t:ℂ))) = b n * ((2*π:ℝ):ℂ) := by
  let f (k : ℕ) (t : ℝ) := b k * Complex.exp (((k:ℂ)-n)*Complex.I*(t:ℂ))
  have hp : (0:ℝ) ≤ 2*π := by positivity
  have hf (k : ℕ) : IntegrableOn (f k) (Set.Ioc 0 (2*π)) := by
    apply Continuous.integrableOn_Icc (by unfold f; fun_prop) |>.mono_set
    exact Set.Ioc_subset_Icc_self
  have hnorm (k : ℕ) (t : ℝ) : ‖f k t‖ = ‖b k‖ := by
    simp [f,Complex.norm_exp]
  have hi (k : ℕ) : (∫ t in Set.Ioc (0:ℝ) (2*π), ‖f k t‖) = (2*π) * ‖b k‖ := by
    simp_rw [hnorm]
    rw [← intervalIntegral.integral_of_le hp,intervalIntegral.integral_const]
    simp
  have summ : Summable fun k => ∫ t in Set.Ioc (0:ℝ) (2*π), ‖f k t‖ := by
    simp_rw [hi]
    exact hs.mul_left _
  have hc (k : ℕ) : (∫ t in Set.Ioc (0:ℝ) (2*π), f k t) =
      if k=n then b n * ((2*π:ℝ):ℂ) else 0 := by
    rw [← intervalIntegral.integral_of_le hp]
    unfold f
    rw [intervalIntegral.integral_const_mul,orthogonal]
    split_ifs with h <;> simp [*]
  rw [intervalIntegral.integral_of_le hp,← integral_tsum_of_summable_integral_norm hf summ]
  simp_rw [hc]
  simp

lemma normalize (n K : ℕ) (hn : 0 < (n:ℝ)) (hk : 0 < (K:ℝ)) (A b : ℝ) :
    let r := π/(2*n) * exp ((log ((n:ℝ)/K)/3 - A)/n)
    exp A * ((n:ℝ)*((K:ℝ)^(1/3:ℝ))*(b*r^n)) =
      b / (2^n * (n:ℝ)^((n:ℝ)-4/3) / π^n) := by
  dsimp only
  have e : exp ((log ((n:ℝ)/K)/3 - A)/n)^n =
      (n:ℝ)^(1/3:ℝ) / (K:ℝ)^(1/3:ℝ) / exp A := by
    rw [← exp_nat_mul,mul_div_cancel₀ _ hn.ne',exp_sub,log_div hn.ne' hk.ne',
      sub_div,exp_sub,rpow_def_of_pos hn,rpow_def_of_pos hk]
    ring_nf
  have h4 : (n:ℝ)^(4/3:ℝ) = n*(n:ℝ)^(1/3:ℝ) := by
    rw [show (4/3:ℝ)=1+1/3 by norm_num,rpow_add hn,rpow_one]
  rw [mul_pow,e,div_pow,mul_pow,rpow_sub hn,rpow_natCast,h4]
  field_simp

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a290354.main := by
  intro estimate converge enclose
  let K (n : ℕ) := ⌊(n:ℝ)^(1/8:ℝ)⌋₊
  let B := log ((π/2)/Real.sqrt 2)/3 + π/6 + π^2/16 - 1/2
  let r (n : ℕ) := π/(2*(n:ℝ)) * exp ((log ((n:ℝ)/K n)/3 - (B+10))/n)
  let F (n : ℕ) := (∫ t : ℝ in (0:ℝ)..2*π, ∑' k : ℕ,
    ((T n k:ℂ)*(r n:ℂ)^k) * Complex.exp (((k:ℂ)-n)*Complex.I*(t:ℂ))).re / (2*π)
  let P (z : ℂ) := 2 / Complex.log (1+2/z)
  let L (n : ℕ) : ℝ := (1 - 1/(3*(K n:ℝ)))⁻¹
  let G (n : ℕ) (v : ℝ) : ℝ :=
    let z := (37:ℂ) + Complex.I*(v:ℂ)
    (K n:ℝ)^(1/3:ℝ) *
      (Complex.exp ((L n:ℂ) * ((P^[K n]) z - (K n:ℂ) - 10)) / z^2).re
  obtain ⟨g,b,hb,hmeas,hbound,hlim⟩ := converge
  have hint : Tendsto (fun n : ℕ => ∫ v : ℝ, G n v) atTop (𝓝 (∫ v : ℝ, g v)) :=
    tendsto_integral_of_dominated_convergence b hmeas hb hbound (ae_of_all _ hlim)
  let c := exp (B+10) * ((∫ v : ℝ, g v)/π)
  have hc : 4.4923 ≤ c ∧ c < 4.4924 := enclose g hlim
  have hcp : 0 < c := by linarith [hc.1]
  refine ⟨c,hc.1,hc.2,?_⟩
  have hshift : Tendsto (fun n : ℕ => (n:ℝ)*(K n:ℝ)^(1/3:ℝ)*F n - (∫ v : ℝ, G n v)/π)
      atTop (𝓝 0) := estimate
  have hfull : Tendsto (fun n : ℕ => exp (B+10)*((n:ℝ)*(K n:ℝ)^(1/3:ℝ)*F n))
      atTop (𝓝 c) := by
    have h := (hshift.add (hint.div_const π)).const_mul (exp (B+10))
    simp only [sub_add_cancel,zero_add] at h
    exact h
  have hrel := hfull.div_const c
  rw [div_self hcp.ne'] at hrel
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply hrel.congr'
  have hsum : ∀ᶠ n in atTop, Summable fun k : ℕ => ‖(T n k:ℂ)*(r n:ℂ)^k‖ := absconv_at_radius (B+10)
  filter_upwards [hsum,eventually_ge_atTop 1] with n hs hn
  have he : F n = (a n:ℝ)*(r n)^n := by
    unfold F
    rw [extract n (fun k => (T n k:ℂ)*(r n:ℂ)^k) hs]
    have eq : (T n n:ℂ)*(r n:ℂ)^n = (((a n:ℝ)*(r n)^n:ℝ):ℂ) := by
      simp [a]
    rw [eq,← Complex.ofReal_mul,Complex.ofReal_re]
    field_simp
  have hk : 0 < (K n:ℝ) := by
    have h : 0 < K n := Nat.floor_pos.mpr
      (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))
    exact_mod_cast h
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  rw [he,show exp (B+10) * ((n:ℝ)*(K n:ℝ)^(1/3:ℝ)*((a n:ℝ)*(r n)^n)) =
    (a n:ℝ) / (2^n * (n:ℝ)^((n:ℝ)-4/3)/π^n) from normalize n (K n) hp hk (B+10) _]
  rw [Pi.div_apply]
  ring

end OMA.R_oeis_a290354_R1
