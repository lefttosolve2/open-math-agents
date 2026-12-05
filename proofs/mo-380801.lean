import OMAStatements.S_mo_380801
import Mathlib

/-!
# A uniform Fourier coefficient limit with no representing measure

The test polynomials start at 1. At stage k multiply by 1+w-w² with
w = z^(3^k). On the unit circle this factor has norm at most 5/2, whereas
the coefficient list triples in length and every coefficient is 1 or -1.
On the frequency block from 3^k through 2·3^k-1, the limiting sequence
takes those signs times (9/10)^k. A representing measure would therefore
have variation at least (27/25)^k for every k.

The approximants are trigonometric polynomials with only nonnegative Fourier
frequencies. Their coefficients are the finite truncations of the sequence,
which tends to zero. For the order-one Cauchy transform the jth frequency
contributes z^j times the constant-frequency kernel. This kernel is bounded
on each compact subset of the disc and vanishes outside the closed disc.
-/

namespace OMA.CauchyLimit

open OMA.S_mo_380801 MeasureTheory Filter Set Topology
open scoped ComplexConjugate

private lemma char_cont (n : ℤ) : Continuous (char n) := by
  unfold char
  fun_prop

private lemma char_norm (n : ℤ) (t : ℝ) : ‖char n t‖ = 1 := by
  simp [char,Complex.norm_exp]

private lemma char_add (n m : ℤ) (t : ℝ) : char (n+m) t = char n t * char m t := by
  unfold char
  rw [← Complex.exp_add]
  push_cast
  ring_nf

private lemma char_nat (n : ℕ) (t : ℝ) : char n t = (char 1 t)^n := by
  induction n with
  | zero => simp [char]
  | succ n ih => rw [Nat.cast_succ,char_add,ih,pow_succ]

private def signAt : ℕ → ℕ → ℂ
  | 0,_ => 1
  | k+1,n => if n < 3^k then signAt k n else if n < 3^k + 3^k then signAt k (n-3^k)
    else -signAt k (n-(3^k+3^k))

private lemma signs (k n : ℕ) : signAt k n = 1 ∨ signAt k n = -1 := by
  induction k generalizing n with
  | zero => exact Or.inl rfl
  | succ k ih =>
    simp only [signAt]
    split
    · exact ih _
    split
    · exact ih _
    · rcases ih (n-(3^k+3^k)) with h | h <;> simp [h]

private def testPoly (k : ℕ) (z : ℂ) := ∑ j ∈ Finset.range (3^k), signAt k j * z^j

private lemma test_succ (k : ℕ) (z : ℂ) :
    testPoly (k+1) z = (1 + z^(3^k) - (z^(3^k))^2) * testPoly k z := by
  let N := 3^k
  have h0 (j : ℕ) (hj : j<N) : signAt (k+1) j = signAt k j := if_pos hj
  have h1 (j : ℕ) (hj : j<N) : signAt (k+1) (N+j) = signAt k j := by
    simp [signAt,show ¬N+j<N by omega,show N+j<N+N by omega,N]
  have h2 (j : ℕ) (hj : j<N) : signAt (k+1) (N+N+j) = -signAt k j := by
    change (if N+N+j<N then _ else if N+N+j<N+N then _ else _) = _
    simp [show ¬N+N+j<N by omega,show ¬N+N+j<N+N by omega,N]
  change (∑ j ∈ Finset.range (3^(k+1)), signAt (k+1) j * z^j) = _
  rw [show 3^(k+1) = (N+N)+N by dsimp [N]; ring,Finset.sum_range_add,Finset.sum_range_add]
  have s0 : (∑ j ∈ Finset.range N, signAt (k+1) j * z^j) = testPoly k z :=
    Finset.sum_congr rfl fun j hj => by rw [h0 j (Finset.mem_range.mp hj)]
  have s1 : (∑ j ∈ Finset.range N, signAt (k+1) (N+j) * z^(N+j)) = z^N * testPoly k z := by
    rw [testPoly,Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj
    rw [h1 j (Finset.mem_range.mp hj),pow_add]; ring
  have s2 : (∑ j ∈ Finset.range N, signAt (k+1) (N+N+j) * z^(N+N+j)) = -(z^N)^2 * testPoly k z := by
    rw [testPoly,Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj
    rw [h2 j (Finset.mem_range.mp hj),pow_add,pow_add]; ring
  rw [s0,s1,s2]; change _ = (1+z^N-(z^N)^2)*_; ring

private lemma factor_bound {z : ℂ} (hz : ‖z‖ = 1) : ‖1+z-z^2‖ ≤ 5/2 := by
  have hzz : z * conj z = 1 := by rw [Complex.mul_conj,← Complex.sq_norm,hz]; norm_num
  have he : 1+z-z^2 = z*(conj z+1-z) := by rw [mul_sub,mul_add,hzz]; ring
  rw [he,norm_mul,hz,one_mul]
  have h := Complex.sq_norm (conj z+1-z)
  simp [Complex.normSq_apply] at h
  have hy := Complex.abs_im_le_norm z
  rw [hz,abs_le] at hy
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1-z.im) (by linarith : 0 ≤ 1+z.im)]

private lemma test_bound (k : ℕ) {z : ℂ} (hz : ‖z‖ = 1) : ‖testPoly k z‖ ≤ (5/2:ℝ)^k := by
  induction k with
  | zero => simp [testPoly,signAt]
  | succ k ih =>
    rw [test_succ,norm_mul,pow_succ' (5/2:ℝ) k]
    exact mul_le_mul (factor_bound (by simp [norm_pow,hz])) ih (norm_nonneg _) (by norm_num)

private noncomputable def amp (n : ℕ) : ℝ := (9/10:ℝ)^(Nat.log 3 n)
private noncomputable def value (n : ℕ) : ℂ := (amp n : ℂ) * signAt (Nat.log 3 n) (n-3^(Nat.log 3 n))
private noncomputable def target (n : ℤ) : ℂ := if n < 0 then 0 else value n.toNat

private lemma target_nat (n : ℕ) : target n = value n := by
  simp only [target,Int.natCast_nonneg,not_lt_of_ge,if_false,Int.toNat_natCast]

private lemma value_norm (n : ℕ) : ‖value n‖ = amp n := by
  have hn : 0 ≤ amp n := by dsimp [amp]; positivity
  rcases signs (Nat.log 3 n) (n-3^(Nat.log 3 n)) with h | h <;>
    simp [value,h,Real.norm_eq_abs,abs_of_nonneg hn]

private lemma value_block (k j : ℕ) (hj : j<3^k) :
    signAt k j * target (3^k+j : ℕ) = ((9/10:ℝ)^k : ℂ) := by
  have hlog : Nat.log 3 (3^k+j) = k := by
    exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
  rw [target_nat]
  rcases signs k j with h | h <;> simp [value,amp,hlog,h]

private lemma small_tail (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ n ≥ M, ‖value n‖ ≤ ε := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num : (9/10:ℝ)<1)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (ht.eventually_lt_const hε)
  refine ⟨3^k,fun n hn => ?_⟩
  rw [value_norm]
  apply (hk _ _).le
  exact (Nat.le_log_iff_pow_le (by decide) ((lt_of_lt_of_le (by positivity : 0 < 3^k) hn).ne')).mpr hn

private lemma not_representable (ν : Measure ℝ) (h : ℝ → ℂ) (hh : Integrable h ν)
    (hc : ∀ n, target n = ∫ t, char n t * h t ∂ν) : False := by
  let B := ∫ t, ‖h t‖ ∂ν
  have bound (k : ℕ) : ((3:ℝ)^k)*(9/10)^k ≤ (5/2:ℝ)^k * B := by
    let N := 3^k
    let F (j : ℕ) (t : ℝ) := signAt k j * (char (↑(N+j) : ℤ) t * h t)
    have hi (j : ℕ) : Integrable (F j) ν := (hh.bdd_mul (char_cont _).aestronglyMeasurable
      (ae_of_all ν (fun t => (char_norm _ t).le))).const_mul _
    have int_eq : (∫ t, ∑ j ∈ Finset.range N, F j t ∂ν) = (N : ℂ) * ((9/10:ℝ)^k : ℂ) := by
      rw [integral_finsetSum _ (fun j _ => hi j)]
      calc
        _ = ∑ j ∈ Finset.range N, (((9/10:ℝ)^k : ℝ) : ℂ) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [show (∫ t, F j t ∂ν) = signAt k j * ∫ t, char (↑(N+j) : ℤ) t * h t ∂ν from integral_const_mul ..,← hc]
          simpa only [Complex.ofReal_pow,N] using value_block k j (Finset.mem_range.mp hj)
        _ = _ := by simp
    have hp (t : ℝ) : (∑ j ∈ Finset.range N, F j t) = char N t * testPoly k (char 1 t) * h t := by
      rw [testPoly,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      simp only [F,Nat.cast_add,char_add,char_nat j]; ring
    have hbound : ‖∫ t, ∑ j ∈ Finset.range N, F j t ∂ν‖ ≤ ∫ t, (5/2:ℝ)^k * ‖h t‖ ∂ν := by
      apply norm_integral_le_of_norm_le (hh.norm.const_mul _)
      apply ae_of_all
      intro t
      rw [hp,norm_mul,norm_mul,char_norm,one_mul]
      exact mul_le_mul_of_nonneg_right (test_bound k (char_norm 1 t)) (norm_nonneg _)
    rw [int_eq,integral_const_mul] at hbound
    simpa [N,norm_mul,norm_pow,Real.norm_eq_abs,abs_of_nonneg] using hbound
  have hb (k : ℕ) : (27/25:ℝ)^k ≤ B := by
    apply le_of_mul_le_mul_left (a:=(5/2:ℝ)^k) _ (by positivity)
    calc
      _ = (3:ℝ)^k*(9/10)^k := by rw [← mul_pow,← mul_pow]; norm_num
      _ ≤ _ := bound k
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<27/25)).eventually_gt_atTop B).exists
  exact (hb k).not_gt hk

private lemma char_integral (n : ℤ) :
    (∫ t in (0:ℝ)..1, char n t) = if n=0 then 1 else 0 := by
  by_cases hn : n=0
  · subst n; simp [char]
  rw [if_neg hn]
  let a : ℂ := (-(n:ℂ)) * (2 * Real.pi * Complex.I)
  have he (t : ℝ) : char n t = Complex.exp (a*t) := by unfold char; congr 1; dsimp [a]; ring
  simp_rw [he]
  rw [integral_exp_mul_complex (show a≠0 by dsimp [a]; exact mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hn)) (by simp [Real.pi_ne_zero]))]
  have ha : Complex.exp a = 1 := by
    simpa [a] using Complex.exp_int_mul_two_pi_mul_I (-n)
  simp [ha]

private noncomputable def density (m : ℕ) (t : ℝ) := ∑ j ∈ Finset.range m, value j * char (-(j:ℤ)) t

private lemma dense_cont (m : ℕ) : Continuous (density m) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (char_cont _)

private lemma coeff_density (m : ℕ) (n : ℤ) : coeff (density m) n =
    if 0 ≤ n ∧ n.toNat < m then target n else 0 := by
  have he (t : ℝ) : char n t * density m t = ∑ j ∈ Finset.range m, value j * char (n-j) t := by
    rw [density,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [sub_eq_add_neg,char_add]; ring
  unfold coeff
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (f:=fun j t => value j * char (n-j) t) (fun j _ => (continuous_const.mul (char_cont _)).intervalIntegrable ..)]
  simp_rw [intervalIntegral.integral_const_mul,char_integral]
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    simp [target_nat,sub_eq_zero,mul_ite]
  · have hn' (j : ℕ) : n - (j:ℤ) ≠ 0 := by omega
    simp [hn,hn']

private lemma coeff_limit (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ n : ℤ, ‖target n - coeff (density m) n‖ ≤ ε := by
  obtain ⟨M,hM⟩ := small_tail ε hε
  refine ⟨M,fun m hm n => ?_⟩
  rw [coeff_density]
  split
  · simpa using hε.le
  · rename_i h
    by_cases hn : 0 ≤ n
    · lift n to ℕ using hn
      simpa [target_nat] using hM n (by omega)
    · simp [target,lt_of_not_ge hn,hε.le]

private lemma denom_ne {z : ℂ} (hz : ‖z‖ ≠ 1) (t : ℝ) : 1 - char 1 t * z ≠ 0 := by
  intro h
  have he := congrArg norm (sub_eq_zero.mp h)
  exact hz (by simpa [norm_mul,char_norm] using he.symm)

private noncomputable def kernel (j : ℕ) (z : ℂ) :=
  ∫ t in (0:ℝ)..1, char (-(j:ℤ)) t / (1 - char 1 t * z)

private lemma kernel_continuous (j : ℕ) {z : ℂ} (hz : ‖z‖ ≠ 1) :
    Continuous (fun t => char (-(j:ℤ)) t / (1 - char 1 t * z)) :=
  (char_cont _).div (continuous_const.sub ((char_cont _).mul continuous_const)) (denom_ne hz)

private lemma kernel_formula (j : ℕ) {z : ℂ} (hz : ‖z‖ ≠ 1) :
    kernel j z = z^j * kernel 0 z := by
  induction j with
  | zero => simp
  | succ j ih =>
    have he (t : ℝ) : char (-(↑(j+1):ℤ)) t / (1 - char 1 t * z) =
        char (-(↑(j+1):ℤ)) t + z*(char (-(j:ℤ)) t / (1 - char 1 t * z)) := by
      have id : char (-(↑(j+1):ℤ)) t * char 1 t = char (-(j:ℤ)) t := by
        rw [← char_add]; congr 1; push_cast; omega
      field_simp [denom_ne hz t]
      linear_combination z * id
    change (∫ t in (0:ℝ)..1, char (-(↑(j+1):ℤ)) t / (1 - char 1 t * z)) = _
    simp_rw [he]
    rw [intervalIntegral.integral_add (f:=char (-(↑(j+1):ℤ))) (g:=fun t => z*(char (-(j:ℤ)) t / (1-char 1 t*z))) ((char_cont _).intervalIntegrable ..)
      ((continuous_const.mul (kernel_continuous j hz)).intervalIntegrable ..),
      intervalIntegral.integral_const_mul,char_integral,if_neg (by omega),zero_add]
    change z * kernel j z = _
    rw [ih,pow_succ]; ring

private lemma kernel_bound (j : ℕ) {z : ℂ} (hz : ‖z‖ ≠ 1) :
    ‖kernel j z‖ ≤ 1 / |1-‖z‖| := by
  have hden (t : ℝ) : |1-‖z‖| ≤ ‖1-char 1 t*z‖ := by
    simpa only [norm_one,norm_mul,char_norm,one_mul] using abs_norm_sub_norm_le (1 : ℂ) (char 1 t*z)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=1)
    (f:=fun t => char (-(j:ℤ)) t / (1-char 1 t*z)) (fun t _ => by
      rw [norm_div,char_norm]
      exact one_div_le_one_div_of_le (abs_pos.mpr (sub_ne_zero.mpr hz.symm)) (hden t))
  simpa [kernel] using h

private lemma outside_zero {z : ℂ} (hz : 1 < ‖z‖) : kernel 0 z = 0 := by
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  obtain ⟨j,hj⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hz).eventually_gt_atTop
    ((1 / |1-‖z‖|)/‖kernel 0 z‖)).exists
  have h := kernel_bound j hz.ne'
  rw [kernel_formula j hz.ne',norm_mul,norm_pow] at h
  exact (div_lt_iff₀ hp).mp hj |>.not_ge h

private lemma transform_formula (m : ℕ) {z : ℂ} (hz : ‖z‖ ≠ 1) :
    cauchyT 1 (density m) z = ∑ j ∈ Finset.range m, kernel 0 z * value j * z^j := by
  unfold cauchyT
  simp only [Complex.ofReal_one,Complex.cpow_one,density,Finset.sum_div]
  simp_rw [mul_div_assoc]
  rw [intervalIntegral.integral_finsetSum (f:=fun j t => value j * (char (-(j:ℤ)) t / (1-char 1 t*z)))
    (fun j _ => (continuous_const.mul (kernel_continuous j hz)).intervalIntegrable ..)]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_const_mul]
  change value j * kernel j z = _
  rw [kernel_formula j hz]; ring

private lemma value_bound (j : ℕ) : ‖value j‖ ≤ 1 := by
  rw [value_norm]
  exact pow_le_one₀ (by norm_num) (by norm_num)

private noncomputable def inside (z : ℂ) := ∑' j : ℕ, kernel 0 z * value j * z^j

private lemma inside_limit (K : Set ℂ) (hc : IsCompact K) (hs : K ⊆ Metric.ball 0 1) :
    TendstoUniformlyOn (fun m z => cauchyT 1 (density m) z) inside atTop K := by
  rcases K.eq_empty_or_nonempty with hK | hK
  · subst K
    exact Metric.tendstoUniformlyOn_iff.mpr fun _ _ => Eventually.of_forall fun _ _ hx => hx.elim
  obtain ⟨w,hw,hmax⟩ := hc.exists_isMaxOn hK (continuous_norm.continuousOn)
  have rlt : ‖w‖ < 1 := by simpa [Metric.mem_ball,dist_zero_right] using hs hw
  have series : Summable (fun j : ℕ => (1/(1-‖w‖))*‖w‖^j) :=
    (summable_geometric_of_lt_one (norm_nonneg w) rlt).mul_left _
  apply (tendstoUniformlyOn_tsum_nat (f:=fun j z => kernel 0 z * value j * z^j) series ?_).congr
  · exact Eventually.of_forall fun m z hz => (transform_formula m
      (lt_of_le_of_lt (hmax hz) rlt).ne).symm
  intro j z hz
  have hzw : ‖z‖ ≤ ‖w‖ := hmax hz
  have hz1 := hzw.trans_lt rlt
  have hk := kernel_bound 0 hz1.ne
  rw [abs_of_pos (sub_pos.mpr hz1)] at hk
  rw [norm_mul,norm_mul,norm_pow]
  apply mul_le_mul _ (pow_le_pow_left₀ (norm_nonneg _) hzw _) (by positivity) (by positivity)
  calc
    _ ≤ ‖kernel 0 z‖ * 1 := mul_le_mul_of_nonneg_left (value_bound j) (norm_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact hk.trans (one_div_le_one_div_of_le (by linarith) (by linarith))

private lemma outside_limit (K : Set ℂ) (hs : K ⊆ {z : ℂ | 1 < ‖z‖}) :
    TendstoUniformlyOn (fun m z => cauchyT 1 (density m) z) (fun _ => 0) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  exact Eventually.of_forall fun m z hz => by
    have h : 1 < ‖z‖ := hs hz
    simp [transform_formula m h.ne',outside_zero h,hε]

private lemma density_Lp (m : ℕ) :
    MemLp (density m) (ENNReal.ofReal 2) (volume.restrict (Ioc (0:ℝ) 1)) := by
  apply MemLp.of_bound (dense_cont m).aestronglyMeasurable (m:ℝ)
  apply ae_of_all
  intro t
  calc
    ‖density m t‖ ≤ ∑ j ∈ Finset.range m, ‖value j * char (-(j:ℤ)) t‖ := norm_sum_le .. 
    _ ≤ ∑ _j ∈ Finset.range m, (1:ℝ) := Finset.sum_le_sum fun j _ => by simpa [norm_mul,char_norm] using value_bound j
    _ = _ := by simp

end OMA.CauchyLimit

open OMA.CauchyLimit

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380801.main) := by
  intro h
  obtain ⟨ν,g,_,hg,hc⟩ := h 1 2 density target inside (fun _ => 0) (by norm_num) (by norm_num)
    density_Lp inside_limit (fun K _ => outside_limit K) coeff_limit
  exact not_representable ν g hg hc
