import OMAStatements.S_mo_50327

open Filter
open scoped BigOperators Topology

namespace OMA.S_mo_50327

noncomputable def hh (z : ℂ) (m : ℕ) : ℂ := z / m - Complex.log (1 + z / m)

lemma hh_zero (z : ℂ) : hh z 0 = 0 := by simp [hh]

lemma hh_bound (z : ℂ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ m : ℕ, ‖hh z m‖ ≤ A / (m:ℝ)^2 := by
  obtain ⟨M0, hM0⟩ := exists_nat_gt (2 * ‖z‖)
  have hS : 0 ≤ ∑ j ∈ Finset.range M0, ‖hh z j‖ * (j:ℝ)^2 :=
    Finset.sum_nonneg (fun j _ => by positivity)
  refine ⟨‖z‖^2 + ∑ j ∈ Finset.range M0, ‖hh z j‖ * (j:ℝ)^2, by positivity, ?_⟩
  intro m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [hh_zero]
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ (by positivity)]
  by_cases hmM : m < M0
  · have : ‖hh z m‖ * (m:ℝ)^2 ≤ ∑ j ∈ Finset.range M0, ‖hh z j‖ * (j:ℝ)^2 :=
      Finset.single_le_sum (f := fun j => ‖hh z j‖ * (j:ℝ)^2) (fun j _ => by positivity)
        (Finset.mem_range.2 hmM)
    nlinarith [sq_nonneg ‖z‖]
  · push Not at hmM
    have hM : 2 * ‖z‖ < m := lt_of_lt_of_le hM0 (by exact_mod_cast hmM)
    have hu : ‖z / (m:ℂ)‖ = ‖z‖ / m := by simp
    have hu2 : ‖z / (m:ℂ)‖ ≤ 1/2 := by rw [hu, div_le_iff₀ hm']; linarith
    have hl := Complex.norm_log_one_add_sub_self_le (z := z / (m:ℂ)) (by linarith)
    have h1 : ‖hh z m‖ = ‖Complex.log (1 + z / (m:ℂ)) - z / (m:ℂ)‖ := by
      rw [hh, norm_sub_rev]
    have hinv : (1 - ‖z / (m:ℂ)‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have h2 : ‖hh z m‖ ≤ ‖z / (m:ℂ)‖^2 := by
      rw [h1]; refine hl.trans ?_
      have := sq_nonneg ‖z / (m:ℂ)‖
      nlinarith
    have h3 : ‖z / (m:ℂ)‖^2 * (m:ℝ)^2 = ‖z‖^2 := by
      rw [hu]; field_simp
    nlinarith [sq_nonneg (m:ℝ)]

lemma hh_summable (z : ℂ) : Summable (fun m => hh z m) := by
  obtain ⟨A, hA, hb⟩ := hh_bound z
  refine Summable.of_norm_bounded (g := fun m : ℕ => A * ((m:ℝ)^2)⁻¹) ?_ ?_
  · exact (Real.summable_nat_pow_inv.2 one_lt_two).mul_left A
  · intro m; simpa [div_eq_mul_inv] using hb m

lemma prod_shift (w : ℂ) (K : ℕ) :
    ∏ j ∈ Finset.range (K+1), (1 + w + j) =
      ((K+1).factorial : ℂ) * ∏ k ∈ Finset.range (K+1), (1 + w / ((k:ℂ)+1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.prod_range_succ (fun j : ℕ => 1 + w + (j:ℂ)) (K+1), ih,
      Finset.prod_range_succ (fun k : ℕ => 1 + w / ((k:ℂ)+1)) (K+1),
      Nat.factorial_succ (K+1)]
    generalize ∏ k ∈ Finset.range (K+1), (1 + w / ((k:ℂ)+1)) = P
    push_cast
    have : ((K:ℂ) + 1 + 1) ≠ 0 := by
      have : (0:ℝ) < (K:ℝ) + 1 + 1 := by positivity
      exact_mod_cast this.ne'
    field_simp
    ring

lemma weier (w : ℂ) (hw : ∀ k : ℕ, 1 + w / ((k:ℂ)+1) ≠ 0) :
    Complex.exp ((Real.eulerMascheroniConstant : ℂ) * w) * Complex.Gamma (1 + w) =
      Complex.exp (∑' k, hh w k) := by
  have hs := hh_summable w
  have hsum' : HasSum (fun k => hh w (k+1)) (∑' k, hh w k) := by
    have h1 : Summable (fun k => hh w (k+1)) := (summable_nat_add_iff 1).2 hs
    have h2 := hs.tsum_eq_zero_add
    rw [hh_zero, zero_add] at h2
    rw [h2]; exact h1.hasSum
  have T2 : Tendsto (fun K : ℕ => Complex.exp (∑ k ∈ Finset.range (K+1), hh w (k+1))) atTop
      (𝓝 (Complex.exp (∑' k, hh w k))) :=
    ((hsum'.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)).cexp
  have T3 : Tendsto (fun K => Complex.exp ((Real.eulerMascheroniConstant : ℂ) * w) *
      Complex.GammaSeq (1+w) K) atTop
      (𝓝 (Complex.exp ((Real.eulerMascheroniConstant : ℂ) * w) * Complex.Gamma (1 + w))) :=
    (Complex.GammaSeq_tendsto_Gamma _).const_mul _
  let H : ℕ → ℝ := fun K => (harmonic (K+1) : ℝ)
  have T4r : Tendsto (fun K : ℕ => Real.eulerMascheroniConstant + Real.log K - H K) atTop
      (𝓝 0) := by
    have h1 := Real.tendsto_harmonic_sub_log
    have h2 : Tendsto (fun K:ℕ => (1:ℝ)/((K:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have : (fun K:ℕ => Real.eulerMascheroniConstant + Real.log K - H K) = fun K =>
        Real.eulerMascheroniConstant - ((harmonic K : ℝ) - Real.log K) - 1/((K:ℝ)+1) := by
      funext K; simp only [H, harmonic_succ]; push_cast; ring
    rw [this]
    have := ((tendsto_const_nhds (x := Real.eulerMascheroniConstant)).sub h1).sub h2
    simpa using this
  have T4 : Tendsto (fun K:ℕ => Complex.exp (w * ((Real.eulerMascheroniConstant + Real.log K - H K : ℝ) : ℂ))
      * ((K:ℂ)/((K:ℂ)+1))) atTop (𝓝 1) := by
    have a : Tendsto (fun K:ℕ => Complex.exp (w * ((Real.eulerMascheroniConstant + Real.log K - H K : ℝ):ℂ)))
        atTop (𝓝 1) := by
      have := ((Complex.continuous_ofReal.tendsto 0).comp T4r).const_mul w
      simpa using this.cexp
    have b : Tendsto (fun K:ℕ => (K:ℂ)/((K:ℂ)+1)) atTop (𝓝 1) := tendsto_natCast_div_add_atTop (1:ℂ)
    simpa using a.mul b
  have key : ∀ K : ℕ, 1 ≤ K → Complex.exp ((Real.eulerMascheroniConstant : ℂ) * w) *
      Complex.GammaSeq (1+w) K = Complex.exp (∑ k ∈ Finset.range (K+1), hh w (k+1)) *
      (Complex.exp (w * ((Real.eulerMascheroniConstant + Real.log K - H K : ℝ) : ℂ))
      * ((K:ℂ)/((K:ℂ)+1))) := by
    intro K hK
    have hK0 : (K:ℂ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
    have hK1 : (K:ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : K + 1 ≠ 0)
    have hP : ∏ k ∈ Finset.range (K+1), (1 + w/((k:ℂ)+1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 (fun k _ => hw k)
    have hexpS : Complex.exp (∑ k ∈ Finset.range (K+1), hh w (k+1)) *
        ∏ k ∈ Finset.range (K+1), (1 + w/((k:ℂ)+1)) = Complex.exp (w * ((H K : ℝ) : ℂ)) := by
      rw [Complex.exp_sum, ← Finset.prod_mul_distrib]
      have : ∀ k ∈ Finset.range (K+1), Complex.exp (hh w (k+1)) * (1 + w/((k:ℂ)+1)) =
          Complex.exp (w * ((k:ℂ)+1)⁻¹) := by
        intro k _
        simp only [hh]; push_cast
        rw [Complex.exp_sub, Complex.exp_log (hw k)]
        rw [div_mul_cancel₀ _ (hw k), div_eq_mul_inv]
      rw [Finset.prod_congr rfl this, ← Complex.exp_sum, ← Finset.mul_sum]
      congr 2; simp only [H, harmonic]; push_cast
      exact Finset.sum_congr rfl (fun i _ => by norm_cast)
    have e : Complex.exp (w * ((Real.eulerMascheroniConstant + Real.log K - H K : ℝ) : ℂ)) *
        Complex.exp (w * ((H K : ℝ) : ℂ)) = Complex.exp ((Real.eulerMascheroniConstant : ℂ) * w) *
        Complex.exp (Complex.log K * w) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
      rw [← Complex.natCast_log]; push_cast; ring
    have hS : Complex.exp (∑ k ∈ Finset.range (K+1), hh w (k+1)) =
        Complex.exp (w * ((H K : ℝ) : ℂ)) / ∏ k ∈ Finset.range (K+1), (1 + w/((k:ℂ)+1)) :=
      eq_div_of_mul_eq hP hexpS
    have hG : Complex.GammaSeq (1+w) K = (K:ℂ) * Complex.exp (Complex.log K * w) * K.factorial /
        (((K+1).factorial : ℂ) * ∏ k ∈ Finset.range (K+1), (1 + w / ((k:ℂ)+1))) := by
      rw [show Complex.GammaSeq (1+w) K = (K:ℂ)^(1+w) * K.factorial /
        ∏ j ∈ Finset.range (K+1), (1 + w + j) from rfl, prod_shift,
        Complex.cpow_add _ _ hK0, Complex.cpow_one, Complex.cpow_def_of_ne_zero hK0]
    rw [hG, hS, Nat.factorial_succ]
    generalize ∏ k ∈ Finset.range (K+1), (1 + w/((k:ℂ)+1)) = P at hP ⊢
    generalize Complex.exp (w * ((H K : ℝ) : ℂ)) = E3 at e ⊢
    generalize Complex.exp (w * ((Real.eulerMascheroniConstant + Real.log K - H K : ℝ) : ℂ)) = E4 at e ⊢
    rw [mul_comm (Complex.log (K:ℂ)) w] at e ⊢
    push_cast
    have hf : (K.factorial : ℂ) ≠ 0 := by exact_mod_cast K.factorial_ne_zero
    field_simp
    linear_combination (-1:ℂ) * e
  have T5 := T2.mul T4
  rw [mul_one] at T5
  refine tendsto_nhds_unique (T3.congr' ?_) T5
  filter_upwards [eventually_ge_atTop 1] with K hK using key K hK

lemma F_summable (z : ℂ) :
    Summable (fun p : ℕ × ℕ => (ArithmeticFunction.moebius p.1 : ℂ) * hh z (p.1 * p.2)) := by
  obtain ⟨A, hA, hb⟩ := hh_bound z
  have hs : Summable (fun p : ℕ × ℕ => A * (((p.1:ℝ)^2)⁻¹ * ((p.2:ℝ)^2)⁻¹)) :=
    ((Real.summable_nat_pow_inv.2 one_lt_two).mul_of_nonneg
      (Real.summable_nat_pow_inv.2 one_lt_two) (fun _ => by positivity)
      (fun _ => by positivity)).mul_left A
  refine Summable.of_norm_bounded hs ?_
  intro p
  rw [norm_mul]
  have h1 : ‖(ArithmeticFunction.moebius p.1 : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have h2 := hb (p.1 * p.2)
  have h3 : A / ((p.1 * p.2 : ℕ) : ℝ)^2 = A * (((p.1:ℝ)^2)⁻¹ * ((p.2:ℝ)^2)⁻¹) := by
    push_cast; rw [mul_pow, div_eq_mul_inv, mul_inv]
  rw [h3] at h2
  calc ‖(ArithmeticFunction.moebius p.1 : ℂ)‖ * ‖hh z (p.1 * p.2)‖ ≤ 1 * ‖hh z (p.1 * p.2)‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact h2

lemma mob_sum (m : ℕ) :
    ∑ x ∈ m.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℂ) = if m = 1 then 1 else 0 := by
  rw [Nat.sum_divisorsAntidiagonal (fun a _ => (ArithmeticFunction.moebius a : ℂ))]
  have h := congrArg (fun f : ArithmeticFunction ℤ => f m) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  have h' := congrArg (fun x : ℤ => (x : ℂ)) h
  simp only [Int.cast_sum] at h'
  rw [h']; split_ifs <;> simp

lemma regroup (z : ℂ) :
    ∑' p : ℕ × ℕ, (ArithmeticFunction.moebius p.1 : ℂ) * hh z (p.1 * p.2) = hh z 1 := by
  set F : ℕ × ℕ → ℂ := fun p => (ArithmeticFunction.moebius p.1 : ℂ) * hh z (p.1 * p.2) with hFdef
  have hF : Summable F := F_summable z
  let g : ℕ+ × ℕ+ → ℕ × ℕ := fun q => ((q.1 : ℕ), (q.2 : ℕ))
  have hg : Function.Injective g := by
    intro a b h
    simp only [g, Prod.mk.injEq] at h
    exact Prod.ext (PNat.coe_injective h.1) (PNat.coe_injective h.2)
  have hsupp : Function.support F ⊆ Set.range g := by
    intro p hp
    have h1 : p.1 ≠ 0 := by
      intro h; apply hp; simp [F, h]
    have h2 : p.2 ≠ 0 := by
      intro h; apply hp; simp [F, h, hh_zero]
    exact ⟨(⟨p.1, Nat.pos_of_ne_zero h1⟩, ⟨p.2, Nat.pos_of_ne_zero h2⟩), rfl⟩
  rw [← hg.tsum_eq hsupp]
  let e := (sigmaAntidiagonalEquivProd).symm
  let H : (Σ n : ℕ+, Nat.divisorsAntidiagonal n) → ℂ :=
    fun s => (ArithmeticFunction.moebius s.2.1.1 : ℂ) * hh z s.1
  have hGH : ∀ q, F (g q) = H (e q) := by
    intro q
    simp only [F, g, H, e, sigmaAntidiagonalEquivProd_symm_apply_fst,
      sigmaAntidiagonalEquivProd_symm_apply_snd]
    rfl
  have hGsum : Summable (F ∘ g) := hF.comp_injective hg
  have hHsum : Summable H := by
    have : (F ∘ g) = H ∘ e := funext hGH
    rw [this] at hGsum
    exact (e.summable_iff).1 hGsum
  simp_rw [hGH]
  rw [e.tsum_eq H, hHsum.tsum_sigma]
  have inner : ∀ m : ℕ+, ∑' c : Nat.divisorsAntidiagonal m, H ⟨m, c⟩ =
      if m = 1 then hh z 1 else 0 := by
    intro m
    simp only [H]
    rw [Finset.tsum_subtype (Nat.divisorsAntidiagonal m)
      (fun x => (ArithmeticFunction.moebius x.1 : ℂ) * hh z m), ← Finset.sum_mul, mob_sum]
    by_cases hm : m = 1
    · subst hm; simp
    · have : (m : ℕ) ≠ 1 := fun h => hm (PNat.coe_eq_one_iff.1 h)
      simp [hm, this]
  simp_rw [inner]
  simp

lemma gamma_factor (z : ℂ) (hz : ∀ n : ℕ, z ≠ -((n : ℂ) + 1)) (n : ℕ) (hn : 1 ≤ n) :
    Complex.Gamma (1 + z / n) * Complex.exp ((Real.eulerMascheroniConstant : ℂ) * (z / n)) =
      Complex.exp (∑' k, hh z (n * k)) := by
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hw : ∀ k : ℕ, 1 + z / n / ((k:ℂ)+1) ≠ 0 := by
    intro k h
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n * (k+1) by nlinarith)
    apply hz j
    have hk : (k:ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : k + 1 ≠ 0)
    have hj' : ((j:ℂ) + 1) = (n:ℂ) * ((k:ℂ)+1) := by
      have := congrArg (fun x : ℕ => (x:ℂ)) hj; push_cast at this; rw [this]; ring
    rw [hj']
    field_simp at h
    linear_combination h
  rw [mul_comm, weier (z / n) hw]
  congr 1
  refine tsum_congr (fun k => ?_)
  simp only [hh]; push_cast; rw [div_div]

lemma corrected_eq (z : ℂ) (hz : ∀ n : ℕ, z ≠ -((n : ℂ) + 1)) (N : ℕ) :
    correctedProduct z N = (1 + z) * Complex.exp (∑ n ∈ Finset.Icc 1 N,
      (ArithmeticFunction.moebius n : ℂ) * ∑' k, hh z (n * k)) := by
  unfold correctedProduct gammaProduct mobiusPartial
  rw [mul_assoc]; congr 1
  have : (Real.eulerMascheroniConstant : ℂ) * z *
      ((∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) : ℝ) : ℂ) =
      ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius n : ℤ) : ℂ) *
        ((Real.eulerMascheroniConstant : ℂ) * (z / n)) := by
    push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun n _ => ?_); ring
  rw [this, Complex.exp_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun n hn => ?_)
  have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
  rw [Complex.exp_int_mul, Complex.exp_int_mul, ← mul_zpow, gamma_factor z hz n hn1]

lemma sum_Icc_eq_range (f : ℕ → ℂ) (hf : f 0 = 0) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ n ∈ Finset.range (N+1), f n := by
  apply Finset.sum_subset
  · intro x hx; simp only [Finset.mem_Icc] at hx; simp only [Finset.mem_range]; omega
  · intro x hx hx'
    simp only [Finset.mem_Icc, Finset.mem_range] at hx hx'
    have : x = 0 := by omega
    rw [this, hf]

/-- Weierstrass product + Möbius regrouping. -/
theorem corrected_tendsto (z : ℂ) (hz : ∀ n : ℕ, z ≠ -((n : ℂ) + 1)) :
    Tendsto (correctedProduct z) atTop (𝓝 (Complex.exp z)) := by
  have hF := F_summable z
  have hrow : ∀ n : ℕ, (ArithmeticFunction.moebius n : ℂ) * ∑' k, hh z (n*k) =
      ∑' k, (ArithmeticFunction.moebius (n, k).1 : ℂ) * hh z ((n, k).1 * (n, k).2) := by
    intro n; exact tsum_mul_left.symm
  have hsum2 := hF.prod
  have hV := regroup z
  rw [hF.tsum_prod] at hV
  have T := hsum2.hasSum.tendsto_sum_nat
  rw [hV] at T
  have T' := T.comp (tendsto_add_atTop_nat 1)
  have T2 : Tendsto (fun N => (1 + z) * Complex.exp (∑ n ∈ Finset.Icc 1 N,
      (ArithmeticFunction.moebius n : ℂ) * ∑' k, hh z (n * k))) atTop
      (𝓝 ((1 + z) * Complex.exp (hh z 1))) := by
    refine (T'.cexp.const_mul (1 + z)).congr (fun N => ?_)
    simp only [Function.comp]
    congr 2
    rw [sum_Icc_eq_range _ (by simp)]
    exact Finset.sum_congr rfl (fun n _ => (hrow n).symm)
  have h1z : (1 + z) ≠ 0 := by
    intro h; apply hz 0; push_cast; linear_combination h
  have hlim : (1 + z) * Complex.exp (hh z 1) = Complex.exp z := by
    simp only [hh, Nat.cast_one, div_one]
    rw [Complex.exp_sub, Complex.exp_log h1z]; field_simp
  rw [hlim] at T2
  exact T2.congr (fun N => (corrected_eq z hz N).symm)


section Newman
open Complex

lemma int_log (u v : ℂ) (a b : ℝ) (h : ∀ t ∈ Set.uIcc a b, u + (t:ℂ) * v ∈ Complex.slitPlane) :
    ∫ t in a..b, v / (u + (t:ℂ) * v) = Complex.log (u + (b:ℂ) * v) - Complex.log (u + (a:ℂ) * v) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    have h0 : HasDerivAt (fun w : ℂ => u + w * v) (1 * v) (t:ℂ) :=
      ((hasDerivAt_id (t:ℂ)).mul_const v).const_add u
    have h2 := (h0.comp_ofReal).clog_real (h t ht)
    simpa using h2
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const
    · fun_prop
    · intro t ht; exact Complex.slitPlane_ne_zero (h t ht)

lemma log_sub_log_neg_pos (w : ℂ) (hw : 0 < w.im) :
    Complex.log w - Complex.log (-w) = Real.pi * I := by
  apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hw]

lemma log_sub_log_neg_neg (w : ℂ) (hw : w.im < 0) :
    Complex.log w - Complex.log (-w) = -Real.pi * I := by
  apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, Complex.arg_neg_eq_arg_add_pi_of_im_neg hw]

lemma rect_inv (a b c d : ℝ) (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d) :
    (∫ x in a..b, 1 / ((x:ℂ) + c * I)) - (∫ x in a..b, 1 / ((x:ℂ) + d * I)) +
      I • (∫ y in c..d, 1 / ((b:ℂ) + y * I)) - I • (∫ y in c..d, 1 / ((a:ℂ) + y * I)) =
      2 * Real.pi * I := by
  have e1 : (∫ x in a..b, 1 / ((x:ℂ) + c * I)) =
      Complex.log (c * I + (b:ℂ) * 1) - Complex.log (c * I + (a:ℂ) * 1) := by
    rw [← int_log]
    · congr 1; funext x; ring_nf
    · intro t _; rw [Complex.mem_slitPlane_iff]; right; simp; exact hc.ne
  have e2 : (∫ x in a..b, 1 / ((x:ℂ) + d * I)) =
      Complex.log (d * I + (b:ℂ) * 1) - Complex.log (d * I + (a:ℂ) * 1) := by
    rw [← int_log]
    · congr 1; funext x; ring_nf
    · intro t _; rw [Complex.mem_slitPlane_iff]; right; simp; exact hd.ne'
  have e3 : I • (∫ y in c..d, 1 / ((b:ℂ) + y * I)) =
      Complex.log (b + (d:ℂ) * I) - Complex.log (b + (c:ℂ) * I) := by
    rw [← int_log, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    · congr 1; funext x; ring_nf
    · intro t _; rw [Complex.mem_slitPlane_iff]; left; simp; exact hb
  have e4 : I • (∫ y in c..d, 1 / ((a:ℂ) + y * I)) =
      Complex.log (-a + (d:ℂ) * (-I)) - Complex.log (-a + (c:ℂ) * (-I)) := by
    rw [← int_log, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    · congr 1; funext x
      rw [show (-(a:ℂ) + (x:ℂ) * -I) = -((a:ℂ) + x * I) by ring, div_neg, neg_div, neg_neg]
      ring
    · intro t _; rw [Complex.mem_slitPlane_iff]; left; simp; linarith
  rw [e1, e2, e3, e4]
  have p1 := log_sub_log_neg_pos ((a:ℂ) + d * I) (by simp; exact hd)
  have p2 := log_sub_log_neg_neg ((a:ℂ) + c * I) (by simp; exact hc)
  have q1 : (-(a:ℂ) + (d:ℂ) * (-I)) = -((a:ℂ) + d * I) := by ring
  have q2 : (-(a:ℂ) + (c:ℂ) * (-I)) = -((a:ℂ) + c * I) := by ring
  rw [q1, q2]
  have r1 : (c:ℂ) * I + (b:ℂ) * 1 = b + c * I := by ring
  have r2 : (c:ℂ) * I + (a:ℂ) * 1 = a + c * I := by ring
  have r3 : (d:ℂ) * I + (b:ℂ) * 1 = b + d * I := by ring
  have r4 : (d:ℂ) * I + (a:ℂ) * 1 = a + d * I := by ring
  rw [r1, r2, r3, r4]
  linear_combination p1 - p2

noncomputable def BI (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x in a..b, f ((x:ℂ) + c * I)) - (∫ x in a..b, f ((x:ℂ) + d * I)) +
    I • (∫ y in c..d, f ((b:ℂ) + y * I)) - I • (∫ y in c..d, f ((a:ℂ) + y * I))

lemma BI_cauchy (f : ℂ → ℂ) (a b c d : ℝ)
    (H : DifferentiableOn ℂ f (Set.uIcc a b ×ℂ Set.uIcc c d)) : BI f a b c d = 0 := by
  have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (a + c * I) (b + d * I)
    (by simpa using H)
  simpa [BI] using this

lemma mem_rect (a b c d x y : ℝ) (hx : x ∈ Set.uIcc a b) (hy : y ∈ Set.uIcc c d) :
    (x:ℂ) + y * I ∈ Set.uIcc a b ×ℂ Set.uIcc c d := by
  simp [Complex.mem_reProdIm, hx, hy]

lemma BI_res (a b c d : ℝ) (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d)
    (φ : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (hR : Set.uIcc a b ×ℂ Set.uIcc c d ⊆ U)
    (hφ : DifferentiableOn ℂ φ U) :
    BI (fun z => φ z / z) a b c d = 2 * Real.pi * I * φ 0 := by
  set ψ := dslope φ 0
  have h0 : (0:ℂ) ∈ U := hR (by
    have := mem_rect a b c d 0 0 (Set.mem_uIcc.2 (Or.inl ⟨ha.le, hb.le⟩))
      (Set.mem_uIcc.2 (Or.inl ⟨hc.le, hd.le⟩))
    simpa using this)
  have hψ : DifferentiableOn ℂ ψ U := (Complex.differentiableOn_dslope (hU.mem_nhds h0)).2 hφ
  have hψc : ContinuousOn ψ U := hψ.continuousOn
  have hz : BI ψ a b c d = 0 := BI_cauchy ψ a b c d (hψ.mono hR)
  have key : ∀ z : ℂ, z ≠ 0 → φ z / z = ψ z + φ 0 * (1 / z) := by
    intro z hz
    simp only [ψ, dslope_of_ne _ hz, slope, vsub_eq_sub, smul_eq_mul, sub_zero]
    field_simp; ring
  have ne1 : ∀ (x : ℝ) (y : ℝ), y ≠ 0 → (x:ℂ) + y * I ≠ 0 := by
    intro x y hy h; apply hy; have := congrArg Complex.im h; simpa using this
  have ne2 : ∀ (x : ℝ) (y : ℝ), x ≠ 0 → (x:ℂ) + y * I ≠ 0 := by
    intro x y hx h; apply hx; have := congrArg Complex.re h; simpa using this
  -- integrability
  have iH : ∀ y ∈ Set.uIcc c d, IntervalIntegrable (fun x:ℝ => ψ ((x:ℂ) + y * I)) MeasureTheory.volume a b := by
    intro y hy
    apply ContinuousOn.intervalIntegrable
    refine hψc.comp (by fun_prop) (fun x hx => hR (mem_rect a b c d x y hx hy))
  have iV : ∀ x ∈ Set.uIcc a b, IntervalIntegrable (fun y:ℝ => ψ ((x:ℂ) + y * I)) MeasureTheory.volume c d := by
    intro x hx
    apply ContinuousOn.intervalIntegrable
    refine hψc.comp (by fun_prop) (fun y hy => hR (mem_rect a b c d x y hx hy))
  have jH : ∀ y : ℝ, y ≠ 0 → IntervalIntegrable (fun x:ℝ => 1 / ((x:ℂ) + y * I)) MeasureTheory.volume a b := by
    intro y hy
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x _; exact ne1 x y hy
  have jV : ∀ x : ℝ, x ≠ 0 → IntervalIntegrable (fun y:ℝ => 1 / ((x:ℂ) + y * I)) MeasureTheory.volume c d := by
    intro x hx
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro y _; exact ne2 x y hx
  have ca : a ∈ Set.uIcc a b := Set.left_mem_uIcc
  have cb : b ∈ Set.uIcc a b := Set.right_mem_uIcc
  have cc : c ∈ Set.uIcc c d := Set.left_mem_uIcc
  have cd : d ∈ Set.uIcc c d := Set.right_mem_uIcc
  have E1 : (∫ x in a..b, φ ((x:ℂ) + c * I) / ((x:ℂ) + c * I)) =
      (∫ x in a..b, ψ ((x:ℂ) + c * I)) + φ 0 * ∫ x in a..b, 1 / ((x:ℂ) + c * I) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (iH c cc)
      ((jH c hc.ne).const_mul _)]
    congr 1; funext x; exact key _ (ne1 x c hc.ne)
  have E2 : (∫ x in a..b, φ ((x:ℂ) + d * I) / ((x:ℂ) + d * I)) =
      (∫ x in a..b, ψ ((x:ℂ) + d * I)) + φ 0 * ∫ x in a..b, 1 / ((x:ℂ) + d * I) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (iH d cd)
      ((jH d hd.ne').const_mul _)]
    congr 1; funext x; exact key _ (ne1 x d hd.ne')
  have E3 : (∫ y in c..d, φ ((b:ℂ) + y * I) / ((b:ℂ) + y * I)) =
      (∫ y in c..d, ψ ((b:ℂ) + y * I)) + φ 0 * ∫ y in c..d, 1 / ((b:ℂ) + y * I) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (iV b cb)
      ((jV b hb.ne').const_mul _)]
    congr 1; funext y; exact key _ (ne2 b y hb.ne')
  have E4 : (∫ y in c..d, φ ((a:ℂ) + y * I) / ((a:ℂ) + y * I)) =
      (∫ y in c..d, ψ ((a:ℂ) + y * I)) + φ 0 * ∫ y in c..d, 1 / ((a:ℂ) + y * I) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (iV a ca)
      ((jV a ha.ne).const_mul _)]
    congr 1; funext y; exact key _ (ne2 a y ha.ne)
  have hr := rect_inv a b c d ha hb hc hd
  simp only [BI] at hz ⊢
  rw [E1, E2, E3, E4]
  simp only [smul_eq_mul] at hz hr ⊢
  linear_combination hz + φ 0 * hr

lemma edgeH (k : ℂ → ℂ) (a b c d y p q : ℝ) (hk : ContinuousOn k ((Set.uIcc a b ×ℂ Set.uIcc c d) \ {0}))
    (hy : y ∈ Set.uIcc c d) (hy0 : y ≠ 0) (hp : p ∈ Set.uIcc a b) (hq : q ∈ Set.uIcc a b) :
    IntervalIntegrable (fun x:ℝ => k ((x:ℂ) + y * I)) MeasureTheory.volume p q := by
  apply ContinuousOn.intervalIntegrable
  refine hk.comp (by fun_prop) (fun x hx => ⟨mem_rect a b c d x y
    (Set.uIcc_subset_uIcc hp hq hx) hy, ?_⟩)
  intro h; apply hy0; have := congrArg Complex.im (Set.mem_singleton_iff.1 h); simpa using this

lemma edgeV (k : ℂ → ℂ) (a b c d x : ℝ) (hk : ContinuousOn k ((Set.uIcc a b ×ℂ Set.uIcc c d) \ {0}))
    (hx : x ∈ Set.uIcc a b) (hx0 : x ≠ 0) :
    IntervalIntegrable (fun y:ℝ => k ((x:ℂ) + y * I)) MeasureTheory.volume c d := by
  apply ContinuousOn.intervalIntegrable
  refine hk.comp (by fun_prop) (fun y hy => ⟨mem_rect a b c d x y hx hy, ?_⟩)
  intro h; apply hx0; have := congrArg Complex.re (Set.mem_singleton_iff.1 h); simpa using this

lemma BI_split (k : ℂ → ℂ) (a b c d : ℝ) (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d)
    (hk : ContinuousOn k ((Set.uIcc a b ×ℂ Set.uIcc c d) \ {0})) :
    BI k a b c d = ((∫ x in a..0, k ((x:ℂ) + c * I)) - (∫ x in a..0, k ((x:ℂ) + d * I)) -
      I • ∫ y in c..d, k ((a:ℂ) + y * I)) + ((∫ x in (0:ℝ)..b, k ((x:ℂ) + c * I)) -
      (∫ x in (0:ℝ)..b, k ((x:ℂ) + d * I)) + I • ∫ y in c..d, k ((b:ℂ) + y * I)) := by
  have m0 : (0:ℝ) ∈ Set.uIcc a b := Set.mem_uIcc.2 (Or.inl ⟨ha.le, hb.le⟩)
  have mc : c ∈ Set.uIcc c d := Set.left_mem_uIcc
  have md : d ∈ Set.uIcc c d := Set.right_mem_uIcc
  have ma : a ∈ Set.uIcc a b := Set.left_mem_uIcc
  have mb : b ∈ Set.uIcc a b := Set.right_mem_uIcc
  simp only [BI]
  rw [← intervalIntegral.integral_add_adjacent_intervals (edgeH k a b c d c a 0 hk mc hc.ne ma m0)
      (edgeH k a b c d c 0 b hk mc hc.ne m0 mb),
    ← intervalIntegral.integral_add_adjacent_intervals (edgeH k a b c d d a 0 hk md hd.ne' ma m0)
      (edgeH k a b c d d 0 b hk md hd.ne' m0 mb)]
  ring

noncomputable def SN (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ) / (n:ℂ) ^ s

noncomputable def Hz (s : ℂ) : ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1 s

noncomputable def Gz (s : ℂ) : ℂ := (s - 1) / Hz s

lemma Hz_diff : Differentiable ℂ Hz := by
  set f : ℂ → ℂ := fun s => (s - 1) * riemannZeta s with hf
  have hlim : limUnder (𝓝[≠] (1:ℂ)) f = 1 := riemannZeta_residue_one.limUnder_eq
  have hd : DifferentiableOn ℂ f (Set.univ \ {1}) := fun s hs =>
    ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs.2)).differentiableWithinAt
  have ho : (fun z => f z - f 1) =o[𝓝[≠] 1] fun z => (z - 1)⁻¹ := by
    have h1 : (fun z => f z - f 1) =O[𝓝[≠] 1] (fun _ => (1:ℂ)) :=
      (riemannZeta_residue_one.sub_const (f 1)).isBigO_one ℂ
    refine h1.trans_isLittleO ?_
    rw [Asymptotics.isLittleO_one_left_iff]
    have : Tendsto (fun z:ℂ => z - 1) (𝓝[≠] 1) (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have : Tendsto (fun z:ℂ => z - 1) (𝓝 1) (𝓝 (1 - 1)) := (continuous_id.sub continuous_const).tendsto 1
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact sub_ne_zero.2 hz
    exact (tendsto_norm_inv_nhdsNE_zero_atTop).comp this
  have := Complex.differentiableOn_update_limUnder_of_isLittleO Filter.univ_mem hd ho
  rw [hlim] at this
  intro s
  exact (this s (Set.mem_univ _)).differentiableAt Filter.univ_mem

lemma Hz_ne (s : ℂ) (hs : 1 ≤ s.re) : Hz s ≠ 0 := by
  by_cases h : s = 1
  · subst h; simp [Hz]
  · simp only [Hz, Function.update_of_ne h]
    exact mul_ne_zero (sub_ne_zero.2 h) (riemannZeta_ne_zero_of_one_le_re hs)

lemma Gz_eq (s : ℂ) (hs : 1 < s.re) :
    Gz s = LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s := by
  have h1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
  have hz := riemannZeta_ne_zero_of_one_le_re hs.le
  have e := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at e
  simp only [Gz, Hz, Function.update_of_ne h1]
  have : s - 1 ≠ 0 := sub_ne_zero.2 h1
  field_simp
  linear_combination -e

lemma Gz_one : Gz 1 = 0 := by simp [Gz]

lemma SN_one (N : ℕ) : SN N 1 = (mobiusPartial N : ℂ) := by
  simp [SN, mobiusPartial]

lemma R1 (N : ℕ) (hN : 1 ≤ N) (x : ℝ) (hx : 0 < x) (M : ℕ) :
    ∑ i ∈ Finset.range M, ((N:ℝ) + ((i + 1 : ℕ) : ℝ)) ^ (-1 - x) ≤ (N:ℝ) ^ (-x) / x := by
  have hN0 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hanti : AntitoneOn (fun t : ℝ => t ^ (-1 - x)) (Set.Icc (N:ℝ) (N + M)) := by
    intro a ha b hb hab
    exact Real.rpow_le_rpow_of_nonpos (by linarith [ha.1]) hab (by linarith)
  refine (hanti.sum_le_integral).trans ?_
  rw [integral_rpow (Or.inr ⟨by intro h; linarith, by
    rw [Set.uIcc_of_le (le_add_of_nonneg_right (Nat.cast_nonneg M))]; intro h; linarith [h.1]⟩)]
  have e : -1 - x + 1 = -x := by ring
  rw [e]
  have : 0 ≤ ((N:ℝ) + M) ^ (-x) := by positivity
  rw [div_neg, ← neg_div, neg_sub]
  gcongr
  linarith

lemma Icc_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ i ∈ Finset.range N, f (1 + i) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ, add_comm 1 n]

lemma R2 (N : ℕ) (hN : 1 ≤ N) (u : ℝ) (hu : 0 < u) (huN : u ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (n:ℝ) ^ (u - 1) ≤ 3 * (N:ℝ) ^ u / u := by
  have hN0 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0:ℝ) < N := by linarith
  rw [Icc_range (fun n : ℕ => (n:ℝ) ^ (u - 1))]
  push_cast
  have hNu : 1 ≤ (N:ℝ) ^ u := Real.one_le_rpow hN0 hu.le
  rcases le_or_gt 1 u with h1 | h1
  · have hmono : MonotoneOn (fun t : ℝ => t ^ (u - 1)) (Set.Icc 1 (1 + N)) := by
      intro a ha b hb hab
      exact Real.rpow_le_rpow (by linarith [ha.1]) hab (by linarith)
    refine (hmono.sum_le_integral).trans ?_
    rw [integral_rpow (Or.inl (by linarith))]
    have e : u - 1 + 1 = u := by ring
    rw [e]
    have key : (1 + (N:ℝ)) ^ u ≤ 3 * (N:ℝ) ^ u := by
      have : (1 + (N:ℝ)) = N * (1 + 1 / N) := by field_simp; ring
      rw [this, Real.mul_rpow hNp.le (by positivity), mul_comm]
      gcongr
      calc (1 + 1 / (N:ℝ)) ^ u ≤ (Real.exp (1 / N)) ^ u := by
            gcongr
            linarith [Real.add_one_le_exp (1 / (N:ℝ))]
        _ = Real.exp (1 / N * u) := (Real.exp_mul _ _).symm
        _ ≤ Real.exp 1 := by
            apply Real.exp_le_exp.2
            rw [div_mul_eq_mul_div, one_mul, div_le_one hNp]; exact huN
        _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    rw [Real.one_rpow]
    gcongr
    linarith
  · obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
    rw [Finset.sum_range_succ']
    have hanti : AntitoneOn (fun t : ℝ => t ^ (u - 1)) (Set.Icc 1 (1 + K)) := by
      intro a ha b hb hab
      exact Real.rpow_le_rpow_of_nonpos (by linarith [ha.1]) hab (by linarith)
    have hs := hanti.sum_le_integral
    rw [integral_rpow (Or.inl (by linarith))] at hs
    have e : u - 1 + 1 = u := by ring
    rw [e, Real.one_rpow] at hs
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, Real.one_rpow] at hs ⊢
    have e2 : ∀ i : ℕ, (1 + ((i:ℝ) + 1)) = 1 + ((i + 1 : ℕ) : ℝ) := by intro i; push_cast; ring
    have hs' : ∑ i ∈ Finset.range K, (1 + ((i:ℝ) + 1)) ^ (u - 1) ≤ ((1 + K) ^ u - 1) / u := by
      simpa [e2] using hs
    have hKN : (1 + (K:ℝ)) = (K:ℝ) + 1 := by ring
    rw [hKN] at hs'
    have hNu' : 1 ≤ ((K:ℝ) + 1) ^ u := by push_cast at hNu; exact hNu
    have h3 : ((K:ℝ) + 1) ^ u ≤ ((K:ℝ) + 1) ^ u / u := by
      rw [le_div_iff₀ hu]; nlinarith
    have h4 : (((K:ℝ) + 1) ^ u - 1) / u ≤ ((K:ℝ) + 1) ^ u / u := by
      gcongr; all_goals linarith
    have h5 : 0 ≤ ((K:ℝ) + 1) ^ u / u := by positivity
    have h6 : 3 * ((K:ℝ) + 1) ^ u / u = 3 * (((K:ℝ) + 1) ^ u / u) := by ring
    push_cast
    rw [h6]
    linarith

lemma term_norm (n : ℕ) (hn : 1 ≤ n) (z : ℂ) :
    ‖(ArithmeticFunction.moebius n : ℂ) / (n:ℂ) ^ (1 + z)‖ ≤ (n:ℝ) ^ (-1 - z.re) := by
  have hnp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [norm_div, Complex.norm_natCast_cpow_of_pos (by omega), Complex.norm_intCast]
  have h1 : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have e : (n:ℝ) ^ (-1 - z.re) = 1 / (n:ℝ) ^ ((1 + z).re) := by
    rw [one_div, ← Real.rpow_neg hnp.le]; congr 1; simp; ring
  rw [e]
  gcongr

lemma SN_norm (N : ℕ) (z : ℂ) :
    ‖SN N (1 + z)‖ ≤ ∑ n ∈ Finset.Icc 1 N, (n:ℝ) ^ (-1 - z.re) := by
  unfold SN
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  exact term_norm n (Finset.mem_Icc.1 hn).1 z

lemma SN_diff (N : ℕ) : Differentiable ℂ (fun z => SN N (1 + z)) := by
  unfold SN
  have : (fun z : ℂ => ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ) / (n:ℂ) ^ (1 + z)) =
      ∑ n ∈ Finset.Icc 1 N, fun z : ℂ => (ArithmeticFunction.moebius n : ℂ) / (n:ℂ) ^ (1 + z) := by
    ext z; simp
  rw [this]
  refine Differentiable.sum fun n hn => ?_
  have hn0 : (n:ℂ) ≠ 0 := by
    have := (Finset.mem_Icc.1 hn).1; exact_mod_cast (by omega : n ≠ 0)
  refine (differentiable_const _).div ((differentiable_const _ |>.add differentiable_id).const_cpow
    (Or.inl hn0)) fun z => ?_
  exact Complex.cpow_ne_zero_iff.2 (Or.inl hn0)

lemma tail_bound (N : ℕ) (hN : 1 ≤ N) (z : ℂ) (hz : 0 < z.re) :
    ‖Gz (1 + z) - SN N (1 + z)‖ ≤ (N:ℝ) ^ (-z.re) / z.re := by
  have hs : 1 < (1 + z).re := by simp; linarith
  have hsum : Summable (LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) (1 + z)) :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.2 hs
  have hsplit := hsum.sum_add_tsum_nat_add (N + 1)
  have hfin : ∑ i ∈ Finset.range (N + 1),
      LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) (1 + z) i = SN N (1 + z) := by
    rw [Finset.sum_range_succ', LSeries.term_zero, add_zero, SN, Icc_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LSeries.term_of_ne_zero (by omega), add_comm 1 i]
  have hG : Gz (1 + z) - SN N (1 + z) =
      ∑' i, LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) (1 + z) (i + (N + 1)) := by
    rw [Gz_eq _ hs, LSeries, ← hsplit, hfin]; ring
  rw [hG]
  set g : ℕ → ℝ := fun i => (((i + (N + 1) : ℕ)) : ℝ) ^ (-1 - z.re) with hg
  have hgs : Summable g :=
    (Real.summable_nat_rpow.2 (by linarith : -1 - z.re < -1)).comp_injective (add_left_injective (N + 1))
  refine tsum_of_norm_bounded hgs.hasSum (fun i => ?_) |>.trans ?_
  · rw [LSeries.term_of_ne_zero (by omega)]
    exact term_norm _ (by omega) z
  · refine Real.tsum_le_of_sum_range_le (fun i => by positivity) (fun M => ?_)
    refine le_trans (le_of_eq ?_) (R1 N hN z.re hz M)
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hg]; push_cast; ring_nf

lemma left_bound (N : ℕ) (z : ℂ) (hz : z.re < 0) (hN : -z.re ≤ N) :
    ‖SN N (1 + z) * (N:ℂ) ^ z‖ ≤ 3 / (-z.re) := by
  have hu : 0 < -z.re := by linarith
  have hN1 : 1 ≤ N := by
    have : (0:ℝ) < N := by linarith
    exact_mod_cast this
  have hNp : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega)]
  have h1 := SN_norm N z
  have h2 := R2 N hN1 (-z.re) hu hN
  have e : -1 - z.re = -z.re - 1 := by ring
  rw [e] at h1
  have hp : 0 < (N:ℝ) ^ z.re := Real.rpow_pos_of_pos hNp _
  calc ‖SN N (1 + z)‖ * (N:ℝ) ^ z.re ≤ 3 * (N:ℝ) ^ (-z.re) / (-z.re) * (N:ℝ) ^ z.re := by
        gcongr; exact h1.trans h2
    _ = 3 / (-z.re) := by
        rw [Real.rpow_neg hNp.le]; field_simp

lemma cpowN_norm (N : ℕ) (hN : 1 ≤ N) (z : ℂ) : ‖(N:ℂ) ^ z‖ = (N:ℝ) ^ z.re :=
  Complex.norm_natCast_cpow_of_pos (by omega) z

lemma Kh (R x y : ℝ) (hR : 0 < R) (hy : |y| = R) (hx : |x| ≤ R) :
    ‖(1 + ((x:ℂ) + y * I) ^ 2 / (R:ℂ) ^ 2) / ((x:ℂ) + y * I)‖ ≤ 3 * |x| / R ^ 2 := by
  have hy2' : y ^ 2 = R ^ 2 := by rw [← sq_abs, hy]
  have hy2 : (y:ℂ) ^ 2 = (R:ℂ) ^ 2 := by exact_mod_cast hy2'
  have hzR : R ≤ ‖(x:ℂ) + y * I‖ := by
    have := Complex.abs_im_le_norm ((x:ℂ) + y * I); simp at this; rwa [hy] at this
  have hR2 : (R:ℂ) ^ 2 ≠ 0 := by
    have : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    exact pow_ne_zero 2 this
  have e : 1 + ((x:ℂ) + y * I) ^ 2 / (R:ℂ) ^ 2 = (x:ℂ) * ((x:ℂ) + 2 * y * I) / (R:ℂ) ^ 2 := by
    rw [eq_div_iff hR2, add_mul, div_mul_cancel₀ _ hR2]
    linear_combination (-1:ℂ) * hy2 + (y:ℂ) ^ 2 * Complex.I_sq
  rw [e]
  have hw : ‖(x:ℂ) + 2 * y * I‖ ≤ 3 * R := by
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖(x:ℂ)‖ = |x| := by simp
    have h2 : ‖2 * (y:ℂ) * I‖ = 2 * |y| := by simp
    rw [h1, h2, hy]; linarith
  rw [norm_div, norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hR]
  calc |x| * ‖(x:ℂ) + 2 * y * I‖ / R ^ 2 / ‖(x:ℂ) + y * I‖ ≤ |x| * (3 * R) / R ^ 2 / R := by
        gcongr
    _ = 3 * |x| / R ^ 2 := by field_simp

lemma Kv (R x y : ℝ) (hx0 : 0 < |x|) (hx : |x| ≤ R) (hy : |y| ≤ R) :
    ‖(1 + ((x:ℂ) + y * I) ^ 2 / (R:ℂ) ^ 2) / ((x:ℂ) + y * I)‖ ≤ 3 / |x| := by
  have hR : 0 < R := lt_of_lt_of_le hx0 hx
  have hzx : |x| ≤ ‖(x:ℂ) + y * I‖ := by
    have := Complex.abs_re_le_norm ((x:ℂ) + y * I); simpa using this
  have hn2 : ‖(x:ℂ) + y * I‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hx2 : x ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; gcongr
  have hy2 : y ^ 2 ≤ R ^ 2 := by rw [← sq_abs y]; gcongr
  have hnum : ‖1 + ((x:ℂ) + y * I) ^ 2 / (R:ℂ) ^ 2‖ ≤ 3 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_pow, norm_pow, hn2, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [norm_one]
    have : (x ^ 2 + y ^ 2) / R ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  rw [norm_div]
  calc _ ≤ 3 / ‖(x:ℂ) + y * I‖ := by gcongr
    _ ≤ 3 / |x| := by gcongr

lemma norm9 (a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℂ) :
    ‖(a1 - a2 - I • a3) + (a4 - a5 + I • a6) - (a7 - a8 - I • a9)‖ ≤
      ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖a4‖ + ‖a5‖ + ‖a6‖ + ‖a7‖ + ‖a8‖ + ‖a9‖ := by
  have h3 : ‖I • a3‖ = ‖a3‖ := by simp
  have h6 : ‖I • a6‖ = ‖a6‖ := by simp
  have h9 : ‖I • a9‖ = ‖a9‖ := by simp
  have := norm_sub_le ((a1 - a2 - I • a3) + (a4 - a5 + I • a6)) (a7 - a8 - I • a9)
  have := norm_add_le (a1 - a2 - I • a3) (a4 - a5 + I • a6)
  have := norm_sub_le (a1 - a2) (I • a3)
  have := norm_sub_le a1 a2
  have := norm_add_le (a4 - a5) (I • a6)
  have := norm_sub_le a4 a5
  have := norm_sub_le (a7 - a8) (I • a9)
  have := norm_sub_le a7 a8
  linarith

lemma rect_sub_cthick (R δ δ0 : ℝ) (hδ : 0 ≤ δ) (hδ0 : δ ≤ δ0) (hR : 0 ≤ R) :
    Set.uIcc (-δ) R ×ℂ Set.uIcc (-R) R ⊆
      Metric.cthickening δ0 (Set.uIcc 0 R ×ℂ Set.uIcc (-R) R) := by
  intro z hz
  rw [Complex.mem_reProdIm] at hz
  obtain ⟨h1, h2⟩ := hz
  rw [Set.uIcc_of_le (by linarith)] at h1
  by_cases hre : 0 ≤ z.re
  · apply Metric.self_subset_cthickening
    rw [Complex.mem_reProdIm, Set.uIcc_of_le hR]
    exact ⟨⟨hre, h1.2⟩, h2⟩
  · push Not at hre
    apply Metric.mem_cthickening_of_dist_le z ((z.im:ℂ) * I)
    · rw [Complex.mem_reProdIm]; simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      simp only [mul_zero, mul_one, add_zero, sub_self]
      exact ⟨Set.mem_uIcc.2 (Or.inl ⟨le_refl _, hR⟩), h2⟩
    · rw [Complex.dist_eq]
      have : z - (z.im:ℂ) * I = (z.re:ℂ) := by
        apply Complex.ext <;> simp
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hre]
      linarith [h1.1]

lemma ptT (N : ℕ) (hN : 1 ≤ N) (z : ℂ) (hz : 0 < z.re) (Kz : ℂ) (C : ℝ)
    (hK : ‖Kz‖ ≤ C * z.re) : ‖(SN N (1 + z) - Gz (1 + z)) * (N:ℂ) ^ z * Kz‖ ≤ C := by
  have h1 := tail_bound N hN z hz
  rw [norm_sub_rev] at h1
  have hNp : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [norm_mul, norm_mul, cpowN_norm N hN]
  have hp : (0:ℝ) < (N:ℝ) ^ z.re := Real.rpow_pos_of_pos hNp _
  have e : (N:ℝ) ^ (-z.re) / z.re * (N:ℝ) ^ z.re * (C * z.re) = C := by
    rw [Real.rpow_neg hNp.le]; field_simp
  calc ‖SN N (1 + z) - Gz (1 + z)‖ * (N:ℝ) ^ z.re * ‖Kz‖
      ≤ (N:ℝ) ^ (-z.re) / z.re * (N:ℝ) ^ z.re * (C * z.re) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right h1 hp.le) hK (norm_nonneg _)
        positivity
    _ = C := e

lemma ptG (N : ℕ) (hN : 1 ≤ N) (z X Kz : ℂ) (M Kb : ℝ) (hX : ‖X‖ ≤ M) (hK : ‖Kz‖ ≤ Kb) :
    ‖X * (N:ℂ) ^ z * Kz‖ ≤ M * (N:ℝ) ^ z.re * Kb := by
  rw [norm_mul, norm_mul, cpowN_norm N hN]
  have hNp : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hp : (0:ℝ) < (N:ℝ) ^ z.re := Real.rpow_pos_of_pos hNp _
  have hM : 0 ≤ M := (norm_nonneg _).trans hX
  apply mul_le_mul (mul_le_mul_of_nonneg_right hX hp.le) hK (norm_nonneg _) (by positivity)

lemma ptS (N : ℕ) (R : ℝ) (hR : 0 < R) (z Kz : ℂ) (hz : z.re ≤ 0) (hN : -z.re ≤ N)
    (hK : ‖Kz‖ ≤ 3 * |z.re| / R ^ 2) : ‖SN N (1 + z) * (N:ℂ) ^ z * Kz‖ ≤ 9 / R ^ 2 := by
  rcases hz.lt_or_eq with hz | hz
  · have h1 := left_bound N z hz hN
    have hu : 0 < -z.re := by linarith
    rw [abs_of_neg hz] at hK
    rw [norm_mul]
    calc ‖SN N (1 + z) * (N:ℂ) ^ z‖ * ‖Kz‖ ≤ 3 / (-z.re) * (3 * (-z.re) / R ^ 2) :=
          mul_le_mul h1 hK (norm_nonneg _) (by positivity)
      _ = 9 / R ^ 2 := by have : z.re ≠ 0 := by linarith
                          field_simp; ring
  · rw [hz] at hK; simp at hK
    rw [norm_mul, hK]; simp; positivity

theorem newman_R (R : ℝ) (hR : 1 ≤ R) : ∀ᶠ N : ℕ in atTop, ‖SN N 1‖ ≤ 51 / R := by
  have hR0 : 0 < R := by linarith
  set U1 : Set ℂ := {z | Hz (1 + z) ≠ 0} with hU1def
  have hU1 : IsOpen U1 :=
    isOpen_ne_fun (Hz_diff.continuous.comp (continuous_const.add continuous_id)) continuous_const
  set K0 := Set.uIcc 0 R ×ℂ Set.uIcc (-R) R with hK0def
  have hK0 : IsCompact K0 := isCompact_uIcc.reProdIm isCompact_uIcc
  have hK0U : K0 ⊆ U1 := by
    intro z hz
    rw [hK0def, Complex.mem_reProdIm, Set.uIcc_of_le hR0.le] at hz
    show Hz (1 + z) ≠ 0
    apply Hz_ne; simp; linarith [hz.1.1]
  obtain ⟨δ0, hδ0, hsub⟩ := hK0.exists_cthickening_subset_open hU1 hK0U
  set δ1 := min δ0 1 with hδ1def
  have hδ1 : 0 < δ1 := lt_min hδ0 one_pos
  have Gdiff : DifferentiableOn ℂ (fun z => Gz (1 + z)) U1 := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    simp only [Gz]
    apply DifferentiableAt.div (by fun_prop)
      ((Hz_diff (1 + z)).comp z (by fun_prop)) hz
  have sub1 : Set.uIcc (-δ1) R ×ℂ Set.uIcc (-R) R ⊆ U1 :=
    (rect_sub_cthick R δ1 δ0 hδ1.le (min_le_left _ _) hR0.le).trans hsub
  obtain ⟨M, hM⟩ : ∃ M, ∀ z ∈ Set.uIcc (-δ1) R ×ℂ Set.uIcc (-R) R, ‖Gz (1 + z)‖ ≤ M :=
    (isCompact_uIcc.reProdIm isCompact_uIcc).exists_bound_of_continuousOn
      (Gdiff.continuousOn.mono sub1)
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by
    rw [Complex.mem_reProdIm]; simp only [Complex.zero_re, Complex.zero_im]
    exact ⟨Set.mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩),
      Set.mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)⟩))
  have hM1 : 0 < M + 1 := by linarith
  set δ := min δ1 (1 / (3 * M + 1)) with hδdef
  have hδpos : 0 < δ := lt_min hδ1 (div_pos one_pos (by linarith))
  have hδδ1 : δ ≤ δ1 := min_le_left _ _
  have hδ1le : δ1 ≤ 1 := min_le_right _ _
  have hδle1 : δ ≤ 1 := hδδ1.trans hδ1le
  have hδM : 3 * M * δ ≤ 1 := by
    have : δ ≤ 1 / (3 * M + 1) := min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at this
    nlinarith
  have ev : ∀ᶠ N : ℕ in atTop, (N:ℝ) ^ (-δ) ≤ δ / (6 * (M + 1) * R ^ 2) := by
    have t := (tendsto_rpow_neg_atTop hδpos).comp tendsto_natCast_atTop_atTop
    exact (t.eventually (ge_mem_nhds (div_pos hδpos (by positivity))))
  filter_upwards [ev, eventually_ge_atTop (⌈R⌉₊ + 1)] with N hNδ hNR
  have hN1 : 1 ≤ N := by omega
  have hRN : R ≤ N := (Nat.le_ceil R).trans (by exact_mod_cast (by omega : ⌈R⌉₊ ≤ N))
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have dN : Differentiable ℂ (fun z : ℂ => (N:ℂ) ^ z) :=
    differentiable_id.const_cpow (Or.inl (by exact_mod_cast (by omega : N ≠ 0)))
  set φ1 : ℂ → ℂ := fun z => Gz (1 + z) * (N:ℂ) ^ z * (1 + z ^ 2 / (R:ℂ) ^ 2) with hφ1
  set φ2 : ℂ → ℂ := fun z => SN N (1 + z) * (N:ℂ) ^ z * (1 + z ^ 2 / (R:ℂ) ^ 2) with hφ2
  have dφ1 : DifferentiableOn ℂ φ1 U1 :=
    (Gdiff.mul dN.differentiableOn).mul (by fun_prop)
  have dφ2 : DifferentiableOn ℂ φ2 Set.univ :=
    (((SN_diff N).mul dN).mul (by fun_prop)).differentiableOn
  have subδ : Set.uIcc (-δ) R ×ℂ Set.uIcc (-R) R ⊆ Set.uIcc (-δ1) R ×ℂ Set.uIcc (-R) R := by
    intro z hz
    rw [Complex.mem_reProdIm] at hz ⊢
    refine ⟨?_, hz.2⟩
    have := hz.1
    rw [Set.uIcc_of_le (by linarith)] at this ⊢
    exact ⟨by linarith [this.1], this.2⟩
  have e1 := BI_res (-δ) R (-R) R (by linarith) hR0 (by linarith) hR0 φ1 U1 hU1
    (subδ.trans sub1) dφ1
  have e2 := BI_res (-R) R (-R) R (by linarith) hR0 (by linarith) hR0 φ2 Set.univ isOpen_univ
    (Set.subset_univ _) dφ2
  have z1 : φ1 0 = 0 := by simp [φ1, Gz_one]
  have z2 : φ2 0 = SN N 1 := by simp [φ2]
  rw [z1, mul_zero] at e1
  rw [z2] at e2
  have c1 : ContinuousOn (fun z => φ1 z / z) ((Set.uIcc (-δ) R ×ℂ Set.uIcc (-R) R) \ {0}) :=
    ((dφ1.continuousOn.mono ((Set.sdiff_subset).trans (subδ.trans sub1)))).div continuousOn_id
      (fun z hz => hz.2)
  have c2 : ContinuousOn (fun z => φ2 z / z) ((Set.uIcc (-R) R ×ℂ Set.uIcc (-R) R) \ {0}) :=
    ((dφ2.continuousOn.mono (Set.subset_univ _))).div continuousOn_id (fun z hz => hz.2)
  rw [BI_split _ _ _ _ _ (by linarith) hR0 (by linarith) hR0 c1] at e1
  rw [BI_split _ _ _ _ _ (by linarith) hR0 (by linarith) hR0 c2] at e2
  set k1 : ℂ → ℂ := fun z => φ1 z / z with hk1
  set k2 : ℂ → ℂ := fun z => φ2 z / z with hk2
  have mR : ((-R:ℝ)) ∈ Set.uIcc (-R) R := Set.left_mem_uIcc
  have mR' : R ∈ Set.uIcc (-R) R := Set.right_mem_uIcc
  have m0a : (0:ℝ) ∈ Set.uIcc (-δ) R := Set.mem_uIcc.2 (Or.inl ⟨by linarith, hR0.le⟩)
  have m0b : (0:ℝ) ∈ Set.uIcc (-R) R := Set.mem_uIcc.2 (Or.inl ⟨by linarith, hR0.le⟩)
  have mRa : R ∈ Set.uIcc (-δ) R := Set.right_mem_uIcc
  have i1 := intervalIntegral.integral_sub
    (edgeH k2 (-R) R (-R) R (-R) 0 R c2 mR (by linarith) m0b mR')
    (edgeH k1 (-δ) R (-R) R (-R) 0 R c1 mR (by linarith) m0a mRa)
  have i2 := intervalIntegral.integral_sub
    (edgeH k2 (-R) R (-R) R R 0 R c2 mR' hR0.ne' m0b mR')
    (edgeH k1 (-δ) R (-R) R R 0 R c1 mR' hR0.ne' m0a mRa)
  have i3 := intervalIntegral.integral_sub
    (edgeV k2 (-R) R (-R) R R c2 mR' hR0.ne')
    (edgeV k1 (-δ) R (-R) R R c1 mRa hR0.ne')
  have key : 2 * Real.pi * I * SN N 1 =
      (((∫ x in (-R)..0, k2 ((x:ℂ) + ((-R:ℝ):ℂ) * I)) - (∫ x in (-R)..0, k2 ((x:ℂ) + (R:ℂ) * I)) -
        I • ∫ y in (-R)..R, k2 (((-R:ℝ):ℂ) + (y:ℂ) * I)) +
      ((∫ x in (0:ℝ)..R, (k2 ((x:ℂ) + ((-R:ℝ):ℂ) * I) - k1 ((x:ℂ) + ((-R:ℝ):ℂ) * I))) -
        (∫ x in (0:ℝ)..R, (k2 ((x:ℂ) + (R:ℂ) * I) - k1 ((x:ℂ) + (R:ℂ) * I))) +
        I • ∫ y in (-R)..R, (k2 ((R:ℂ) + (y:ℂ) * I) - k1 ((R:ℂ) + (y:ℂ) * I))) -
      ((∫ x in (-δ)..0, k1 ((x:ℂ) + ((-R:ℝ):ℂ) * I)) - (∫ x in (-δ)..0, k1 ((x:ℂ) + (R:ℂ) * I)) -
        I • ∫ y in (-R)..R, k1 (((-δ:ℝ):ℂ) + (y:ℂ) * I))) := by
    rw [i1, i2, i3]
    simp only [smul_eq_mul, k1, k2] at e1 e2 ⊢
    linear_combination e1 - e2
  set K : ℂ → ℂ := fun z => (1 + z ^ 2 / (R:ℂ) ^ 2) / z with hKdef
  have f1 : ∀ z, k1 z = Gz (1 + z) * (N:ℂ) ^ z * K z := by
    intro z; simp only [k1, φ1, K]; ring
  have f2 : ∀ z, k2 z = SN N (1 + z) * (N:ℂ) ^ z * K z := by
    intro z; simp only [k2, φ2, K]; ring
  have f3 : ∀ z, k2 z - k1 z = (SN N (1 + z) - Gz (1 + z)) * (N:ℂ) ^ z * K z := by
    intro z; rw [f1, f2]; ring
  have absR : |R| = R := abs_of_pos hR0
  have absmR : |-R| = R := by rw [abs_neg, absR]
  have hNR' : (1:ℝ) ≤ N := by exact_mod_cast hN1
  -- T pieces
  have bT1 : ‖∫ x in (0:ℝ)..R, (k2 ((x:ℂ) + ((-R:ℝ):ℂ) * I) - k1 ((x:ℂ) + ((-R:ℝ):ℂ) * I))‖ ≤ 3 / R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 3 / R ^ 2)
      (a := 0) (b := R) (f := fun x:ℝ => k2 ((x:ℂ) + ((-R:ℝ):ℂ) * I) - k1 ((x:ℂ) + ((-R:ℝ):ℂ) * I))
      (by
        intro x hx
        rw [Set.uIoc_of_le hR0.le] at hx
        rw [f3]
        apply ptT N hN1 _ (by simp; exact hx.1)
        have := Kh R x (-R) hR0 absmR (abs_le.2 ⟨by linarith [hx.1], hx.2⟩)
        simp only [K]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero]
        rw [abs_of_pos hx.1] at this
        calc _ ≤ 3 * x / R ^ 2 := this
          _ = 3 / R ^ 2 * x := by ring)
    calc _ ≤ 3 / R ^ 2 * |R - 0| := h
      _ = 3 / R := by rw [sub_zero, absR]; field_simp
  have bT2 : ‖∫ x in (0:ℝ)..R, (k2 ((x:ℂ) + (R:ℂ) * I) - k1 ((x:ℂ) + (R:ℂ) * I))‖ ≤ 3 / R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 3 / R ^ 2)
      (a := 0) (b := R) (f := fun x:ℝ => k2 ((x:ℂ) + (R:ℂ) * I) - k1 ((x:ℂ) + (R:ℂ) * I))
      (by
        intro x hx
        rw [Set.uIoc_of_le hR0.le] at hx
        rw [f3]
        apply ptT N hN1 _ (by simp; exact hx.1)
        have := Kh R x R hR0 absR (abs_le.2 ⟨by linarith [hx.1], hx.2⟩)
        simp only [K]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero]
        rw [abs_of_pos hx.1] at this
        calc _ ≤ 3 * x / R ^ 2 := this
          _ = 3 / R ^ 2 * x := by ring)
    calc _ ≤ 3 / R ^ 2 * |R - 0| := h
      _ = 3 / R := by rw [sub_zero, absR]; field_simp
  have bT3 : ‖∫ y in (-R)..R, (k2 ((R:ℂ) + (y:ℂ) * I) - k1 ((R:ℂ) + (y:ℂ) * I))‖ ≤ 6 / R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 3 / R ^ 2)
      (a := -R) (b := R) (f := fun y:ℝ => k2 ((R:ℂ) + (y:ℂ) * I) - k1 ((R:ℂ) + (y:ℂ) * I))
      (by
        intro y hy
        rw [Set.uIoc_of_le (by linarith)] at hy
        rw [f3]
        apply ptT N hN1 _ (by simp; exact hR0)
        have := Kv R R y (by rw [absR]; exact hR0) absR.le (abs_le.2 ⟨hy.1.le, hy.2⟩)
        simp only [K]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero]
        rw [absR] at this
        calc _ ≤ 3 / R := this
          _ = 3 / R ^ 2 * R := by field_simp)
    calc _ ≤ 3 / R ^ 2 * |R - (-R)| := h
      _ = 6 / R := by rw [show R - -R = 2 * R by ring, abs_of_pos (by linarith)]; field_simp; ring
  have hRR : -R ≤ R := by linarith
  have memδ : ∀ x y : ℝ, -δ ≤ x → x ≤ R → -R ≤ y → y ≤ R →
      ‖Gz (1 + ((x:ℂ) + (y:ℂ) * I))‖ ≤ M := by
    intro x y h1 h2 h3 h4
    apply hM
    apply mem_rect
    · rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, h2⟩
    · rw [Set.uIcc_of_le hRR]; exact ⟨h3, h4⟩
  have reZ : ∀ x y : ℝ, ((x:ℂ) + (y:ℂ) * I).re = x := by intro x y; simp
  -- U pieces
  have bU1 : ∀ yy : ℝ, |yy| = R → ‖∫ x in (-δ)..0, k1 ((x:ℂ) + (yy:ℂ) * I)‖ ≤ 1 / R := by
    intro yy hyy
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := M * 1 * (3 * δ / R ^ 2))
      (a := -δ) (b := 0) (f := fun x:ℝ => k1 ((x:ℂ) + (yy:ℂ) * I))
      (by
        intro x hx
        rw [Set.uIoc_of_le (by linarith)] at hx
        rw [f1]
        have hy := abs_le.1 hyy.le
        have := ptG N hN1 ((x:ℂ) + (yy:ℂ) * I) _ _ M (3 * δ / R ^ 2)
          (memδ x yy hx.1.le (by linarith [hx.2]) hy.1 hy.2)
          (by
            have k := Kh R x yy hR0 hyy (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
            refine k.trans ?_
            have : |x| ≤ δ := abs_le.2 ⟨hx.1.le, by linarith [hx.2]⟩
            gcongr)
        refine this.trans ?_
        rw [reZ]
        gcongr
        exact Real.rpow_le_one_of_one_le_of_nonpos hNR' hx.2)
    calc _ ≤ M * 1 * (3 * δ / R ^ 2) * |0 - (-δ)| := h
      _ = (3 * M * δ) * δ / R ^ 2 := by rw [show (0:ℝ) - -δ = δ by ring, abs_of_pos hδpos]; ring
      _ ≤ 1 * 1 / R ^ 2 := by gcongr
      _ ≤ 1 / R := by
        rw [div_le_div_iff₀ (by positivity) hR0]; nlinarith
  have bU3 : ‖∫ y in (-R)..R, k1 (((-δ:ℝ):ℂ) + (y:ℂ) * I)‖ ≤ 1 / R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := M * (N:ℝ) ^ (-δ) * (3 / δ))
      (a := -R) (b := R) (f := fun y:ℝ => k1 (((-δ:ℝ):ℂ) + (y:ℂ) * I))
      (by
        intro y hy
        rw [Set.uIoc_of_le hRR] at hy
        rw [f1]
        have := ptG N hN1 (((-δ:ℝ):ℂ) + (y:ℂ) * I) _ _ M (3 / δ)
          (memδ (-δ) y le_rfl (by linarith) hy.1.le hy.2)
          (by
            have k := Kv R (-δ) y (by rw [abs_neg, abs_of_pos hδpos]; exact hδpos)
              (by rw [abs_neg, abs_of_pos hδpos]; linarith) (abs_le.2 ⟨hy.1.le, hy.2⟩)
            rwa [abs_neg, abs_of_pos hδpos] at k)
        rwa [reZ] at this)
    have hp : 0 ≤ (N:ℝ) ^ (-δ) := Real.rpow_nonneg hNpos.le _
    calc _ ≤ M * (N:ℝ) ^ (-δ) * (3 / δ) * |R - (-R)| := h
      _ = 6 * R * M * (N:ℝ) ^ (-δ) / δ := by
          rw [show R - -R = 2 * R by ring, abs_of_pos (by linarith)]; field_simp; ring
      _ ≤ 6 * R * (M + 1) * (δ / (6 * (M + 1) * R ^ 2)) / δ := by
          (gcongr; linarith)
      _ = 1 / R := by field_simp
  -- V pieces
  have bV1 : ∀ yy : ℝ, |yy| = R → ‖∫ x in (-R)..0, k2 ((x:ℂ) + (yy:ℂ) * I)‖ ≤ 9 / R := by
    intro yy hyy
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 9 / R ^ 2)
      (a := -R) (b := 0) (f := fun x:ℝ => k2 ((x:ℂ) + (yy:ℂ) * I))
      (by
        intro x hx
        rw [Set.uIoc_of_le (by linarith)] at hx
        rw [f2]
        apply ptS N R hR0 _ _ (by rw [reZ]; exact hx.2) (by rw [reZ]; linarith [hx.1])
        rw [reZ]
        exact Kh R x yy hR0 hyy (abs_le.2 ⟨hx.1.le, by linarith [hx.2]⟩))
    calc _ ≤ 9 / R ^ 2 * |0 - (-R)| := h
      _ = 9 / R := by rw [show (0:ℝ) - -R = R by ring, absR]; field_simp
  have bV3 : ‖∫ y in (-R)..R, k2 (((-R:ℝ):ℂ) + (y:ℂ) * I)‖ ≤ 18 / R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 9 / R ^ 2)
      (a := -R) (b := R) (f := fun y:ℝ => k2 (((-R:ℝ):ℂ) + (y:ℂ) * I))
      (by
        intro y hy
        rw [Set.uIoc_of_le hRR] at hy
        rw [f2]
        apply ptS N R hR0 _ _ (by rw [reZ]; linarith) (by rw [reZ]; linarith)
        rw [reZ, absmR]
        have k := Kv R (-R) y (by rw [absmR]; exact hR0) absmR.le (abs_le.2 ⟨hy.1.le, hy.2⟩)
        rw [absmR] at k
        calc _ ≤ 3 / R := k
          _ = 3 * R / R ^ 2 := by field_simp)
    calc _ ≤ 9 / R ^ 2 * |R - (-R)| := h
      _ = 18 / R := by rw [show R - -R = 2 * R by ring, abs_of_pos (by linarith)]; field_simp; ring
  have tot := norm9 (∫ x in (-R)..0, k2 ((x:ℂ) + ((-R:ℝ):ℂ) * I)) (∫ x in (-R)..0, k2 ((x:ℂ) + (R:ℂ) * I))
    (∫ y in (-R)..R, k2 (((-R:ℝ):ℂ) + (y:ℂ) * I))
    (∫ x in (0:ℝ)..R, (k2 ((x:ℂ) + ((-R:ℝ):ℂ) * I) - k1 ((x:ℂ) + ((-R:ℝ):ℂ) * I)))
    (∫ x in (0:ℝ)..R, (k2 ((x:ℂ) + (R:ℂ) * I) - k1 ((x:ℂ) + (R:ℂ) * I)))
    (∫ y in (-R)..R, (k2 ((R:ℂ) + (y:ℂ) * I) - k1 ((R:ℂ) + (y:ℂ) * I)))
    (∫ x in (-δ)..0, k1 ((x:ℂ) + ((-R:ℝ):ℂ) * I)) (∫ x in (-δ)..0, k1 ((x:ℂ) + (R:ℂ) * I))
    (∫ y in (-R)..R, k1 (((-δ:ℝ):ℂ) + (y:ℂ) * I))
  rw [← key] at tot
  have a1 := bV1 (-R) absmR
  have a2 := bV1 R absR
  have a7 := bU1 (-R) absmR
  have a8 := bU1 R absR
  have hn : ‖2 * Real.pi * I * SN N 1‖ = 2 * Real.pi * ‖SN N 1‖ := by
    simp [abs_of_pos Real.pi_pos]
  rw [hn] at tot
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hS : 0 ≤ ‖SN N 1‖ := norm_nonneg _
  have : 2 * Real.pi * ‖SN N 1‖ ≤ 51 / R := by
    have e : (51:ℝ) / R = 9/R + 9/R + 18/R + 3/R + 3/R + 6/R + 1/R + 1/R + 1/R := by ring
    rw [e]; linarith
  nlinarith

end Newman

/-- PNT-strength input: ∑_{n ≤ N} μ(n)/n → 0. -/
theorem mobius_pnt : Tendsto mobiusPartial atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set R := max 1 (52 / ε)
  have hR : 1 ≤ R := le_max_left _ _
  filter_upwards [newman_R R hR] with N hN
  rw [SN_one, Complex.norm_real, Real.norm_eq_abs] at hN
  rw [Real.dist_eq, sub_zero]
  have hR0 : 0 < R := by linarith
  have : 52 / ε ≤ R := le_max_right _ _
  rw [div_le_iff₀ hε] at this
  rw [le_div_iff₀ hR0] at hN
  nlinarith [abs_nonneg (mobiusPartial N)]

lemma gamma_eq (z : ℂ) (N : ℕ) :
    gammaProduct z N = correctedProduct z N *
      Complex.exp (-((Real.eulerMascheroniConstant : ℂ) * z * (mobiusPartial N : ℂ))) := by
  unfold correctedProduct
  rw [mul_assoc, ← Complex.exp_add]
  simp

theorem gamma_tendsto (z : ℂ) (hz : ∀ n : ℕ, z ≠ -((n : ℂ) + 1)) :
    Tendsto (gammaProduct z) atTop (𝓝 (Complex.exp z)) := by
  have h1 := corrected_tendsto z hz
  have h2 : Tendsto (fun N => Complex.exp
      (-((Real.eulerMascheroniConstant : ℂ) * z * (mobiusPartial N : ℂ)))) atTop (𝓝 1) := by
    have : Tendsto (fun N => (mobiusPartial N : ℂ)) atTop (𝓝 ((0:ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp mobius_pnt
    have h3 := ((this.const_mul ((Real.eulerMascheroniConstant : ℂ) * z)).neg).cexp
    simpa using h3
  have := h1.mul h2
  simp only [mul_one] at this
  refine this.congr ?_
  intro N; rw [gamma_eq]

end OMA.S_mo_50327

open OMA.S_mo_50327 in
theorem OMA.solution : type_of% @OMA.S_mo_50327.main := by
  refine ⟨fun z hz => ⟨corrected_tendsto z hz, gamma_tendsto z hz⟩, fun x hx _ => ?_⟩
  refine ⟨fun _ => mobius_pnt, fun _ => gamma_tendsto (x : ℂ) ?_⟩
  intro n h
  have := congrArg Complex.re h
  simp at this
  have : (0:ℝ) ≤ n := n.cast_nonneg
  linarith
