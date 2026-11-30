import OMAStatements.S_arxiv_2610_17046

/-!
# The adjacent multinomial moment

The proof treats the three residue classes simultaneously. Removing one
distinguished ball reduces the absolute-product moment to a central
term and the imbalance between the two halves of the tied mass.
Stirling's formula treats the central contribution. An exact
three-term recurrence treats the imbalance. A Gaussian bound and
reflection about the cutoff select the vanishing normalized solution
of that recurrence.
-/


open Filter Finset Stirling
open scoped Topology

namespace AdjacentMoment

private theorem stirling_step_lower (m : ℕ) :
    (1 : ℝ) / (3 * (2 * ((m : ℝ)+1) + 1)^2) ≤
      Real.log (stirlingSeq (m+1)) - Real.log (stirlingSeq (m+2)) := by
  have hs := log_stirlingSeq_sdiff_hasSum m
  have h := hs.summable.sum_le_tsum ({0} : Finset ℕ) (fun i _ => by positivity)
  rw [hs.tsum_eq, Finset.sum_singleton] at h
  calc
    _ = (1 : ℝ) / (2 * ↑(0 + 1 : ℕ) + 1) *
        ((1 / (2 * ↑(m + 1 : ℕ) + 1)) ^ 2) ^ (0 + 1 : ℕ) := by
      simp only [Nat.zero_add, Nat.cast_one, Nat.cast_add, pow_one]
      have hpos : 0 < 2 * ((m : ℝ)+1)+1 := by positivity
      field_simp
      ring
    _ ≤ _ := h

private theorem step_gap (x : ℝ) (hx : 1 ≤ x) :
    1/(12*x*(x+1)) - 1/(3*(2*x+1)^2) ≤ 1/x^3 - 1/(x+1)^3 := by
  have hx₀ : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hp : 0 < x+1 := by positivity
  have hq : 0 < 2*x+1 := by positivity
  have hdiff : (1 : ℝ)/(12*x*(x+1)) - 1/(3*(2*x+1)^2) =
      1/(12*x*(x+1)*(2*x+1)^2) := by
    field_simp
    ring
  rw [hdiff]
  have h₁ : (1 : ℝ)/(12*x*(x+1)*(2*x+1)^2) ≤ 1/(x^3*(x+1)) := by
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    have hh : x^2 ≤ 12*(2*x+1)^2 := by nlinarith [sq_nonneg x]
    calc
      x^3*(x+1) = x*(x+1)*x^2 := by ring
      _ ≤ x*(x+1)*(12*(2*x+1)^2) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by ring
  have h₂ : (1 : ℝ)/(x+1)^3 ≤ 1/(x^2*(x+1)) := by
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    calc
      x^2*(x+1) ≤ (x+1)^2*(x+1) := by gcongr; linarith
      _ = _ := by ring
  have hs : (1 : ℝ)/x^3 - 1/(x^2*(x+1)) = 1/(x^3*(x+1)) := by
    field_simp
    ring
  linarith

/-- The logarithmic correction after the first Stirling term is bounded
by a constant times the inverse cube. This follows by comparing the
exact one-step series with two telescoping rational differences. -/
theorem stirling_cube_bound (m : ℕ) :
    0 ≤ 1/(12*((m : ℝ)+1)) - Real.log (stirlingSeq (m+1)) + Real.log (Real.sqrt Real.pi) ∧
      1/(12*((m : ℝ)+1)) - Real.log (stirlingSeq (m+1)) + Real.log (Real.sqrt Real.pi)
        ≤ 1/((m : ℝ)+1)^3 := by
  let e (i : ℕ) :=
    1/(12*((i : ℝ)+1)) - Real.log (stirlingSeq (i+1)) + Real.log (Real.sqrt Real.pi)
  let b (i : ℕ) : ℝ := 1/((i : ℝ)+1)^3
  have hstep (i : ℕ) : 0 ≤ e i - e (i+1) ∧ e i - e (i+1) ≤ b i - b (i+1) := by
    let x : ℝ := (i : ℝ)+1
    have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) i]
    have hx₀ : 0 < x := zero_lt_one.trans_le hx
    have hxn : 0 < x+1 := by positivity
    have hd : e i - e (i+1) = (1 : ℝ)/(12*x*(x+1)) -
        (Real.log (stirlingSeq (i+1)) - Real.log (stirlingSeq (i+2))) := by
      simp only [e, Nat.cast_add, Nat.cast_one, x]
      field_simp
      ring
    have hl := stirling_step_lower i
    have hu : Real.log (stirlingSeq (i+1)) - Real.log (stirlingSeq (i+2)) ≤
        (1 : ℝ)/(12*x*(x+1)) := by
      simpa only [x, Nat.cast_add, Nat.cast_one] using log_stirlingSeq_sdiff_le (i+1)
    have hb : b i - b (i+1) = 1/x^3 - 1/(x+1)^3 := by
      simp only [b, Nat.cast_add, Nat.cast_one, x]
    rw [hd,hb]
    exact ⟨sub_nonneg.mpr hu, (sub_le_sub_left hl _).trans (step_gap x hx)⟩
  have he_mono : Antitone e := antitone_nat_of_succ_le (fun i => sub_nonneg.mp (hstep i).1)
  have hg_mono : Antitone (fun i => b i - e i) :=
    antitone_nat_of_succ_le (fun i => by linarith [(hstep i).2])
  have hinv : Tendsto (fun i : ℕ => ((i : ℝ)+1)⁻¹) atTop (𝓝 0) := by
    have hh : (fun i : ℕ => ((i : ℝ)+1)⁻¹) =
        ((fun i : ℕ => (i : ℝ)⁻¹) ∘ (fun i : ℕ => i+1)) := by
      funext i
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    rw [hh]
    exact (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hb_lim : Tendsto b atTop (𝓝 0) := by
    simpa [b, one_div, inv_pow] using hinv.pow 3
  have hlog : Tendsto (fun i : ℕ => Real.log (stirlingSeq (i+1))) atTop
      (𝓝 (Real.log (Real.sqrt Real.pi))) :=
    (Real.continuousAt_log (by positivity)).tendsto.comp
      (tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1))
  have hdiv : Tendsto (fun i : ℕ => 1/(12*((i : ℝ)+1))) atTop (𝓝 0) := by
    have heq : (fun i : ℕ => 1/(12*((i : ℝ)+1))) =
        fun i : ℕ => ((12 : ℝ)⁻¹) * ((i : ℝ)+1)⁻¹ := by
      funext i
      field_simp
    rw [heq]
    simpa only [mul_zero] using hinv.const_mul ((12 : ℝ)⁻¹)
  have he_lim : Tendsto e atTop (𝓝 0) := by
    simpa [e] using (hdiv.sub hlog).add_const (Real.log (Real.sqrt Real.pi))
  have hg_lim : Tendsto (fun i => b i - e i) atTop (𝓝 0) := by
    simpa only [sub_zero] using hb_lim.sub he_lim
  have hnonneg (f : ℕ → ℝ) (hm : Antitone f) (hf : Tendsto f atTop (𝓝 0)) : 0 ≤ f m :=
    le_of_tendsto hf ((eventually_ge_atTop m).mono fun i hi => hm hi)
  exact ⟨hnonneg e he_mono he_lim,
    sub_nonneg.mp (hnonneg (fun i => b i - e i) hg_mono hg_lim)⟩

end AdjacentMoment


open Asymptotics
open scoped Asymptotics

namespace AdjacentMoment

private theorem stirling_cube_abs (n : ℕ) (hn : 0 < n) :
    |Real.log (stirlingSeq n) - Real.log (Real.sqrt Real.pi) - 1/(12*(n:ℝ))|
      ≤ 1/(n:ℝ)^3 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := stirling_cube_bound m
  push_cast
  rw [abs_le]
  exact ⟨by linarith [h.2], by linarith [h.1, show 0 ≤ 1/((m : ℝ)+1)^3 by positivity]⟩

noncomputable def centerLog (k : ℕ) : ℝ :=
  Real.log (stirlingSeq (3*k)) - 3 * Real.log (stirlingSeq k) + Real.log Real.pi

theorem centerLog_error (k : ℕ) (hk : 0 < k) :
    |centerLog k + 2/(9*(k:ℝ))| ≤ 4/(k:ℝ)^3 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hp := Real.sqrt_pos.2 Real.pi_pos
  have hπ : Real.log Real.pi = 2 * Real.log (Real.sqrt Real.pi) := by
    rw [← show (Real.sqrt Real.pi)^2 = Real.pi by exact Real.sq_sqrt Real.pi_pos.le]
    rw [Real.log_pow]
    norm_num
  let E (n : ℕ) : ℝ := Real.log (stirlingSeq n) - Real.log (Real.sqrt Real.pi) - 1/(12*(n:ℝ))
  have he (n : ℕ) (hn : 0 < n) : |E n| ≤ 1/(n:ℝ)^3 := stirling_cube_abs n hn
  have hEq : centerLog k + 2/(9*(k:ℝ)) = E (3*k) - 3*E k := by
    dsimp only [centerLog,E]
    rw [hπ]
    push_cast
    field_simp <;> ring
  rw [hEq]
  calc
    _ ≤ |E (3*k)| + |3*E k| := abs_sub _ _
    _ = |E (3*k)| + 3 * |E k| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
    _ ≤ 1/((3*k:ℕ):ℝ)^3 + 3*(1/(k:ℝ)^3) :=
      add_le_add (he (3*k) (by omega)) (mul_le_mul_of_nonneg_left (he k hk) (by norm_num))
    _ ≤ _ := by
      push_cast
      have hh : (1:ℝ)/(3*(k:ℝ))^3 ≤ 1/(k:ℝ)^3 := by
        apply div_le_div_of_nonneg_left zero_le_one (by positivity)
        exact pow_le_pow_left₀ hkR.le (by linarith) _
      calc
        _ ≤ 1/(k:ℝ)^3 + 3*(1/(k:ℝ)^3) := add_le_add hh le_rfl
        _ = _ := by simp only [div_eq_mul_inv]; ring

/-- The normalized central factorial ratio has a quadratic expansion. -/
theorem center_exp_scaled :
    Tendsto (fun k : ℕ => (k:ℝ)^2 * (Real.exp (centerLog k) - 1 + 2/(9*(k:ℝ))))
      atTop (𝓝 (2/81)) := by
  let u := centerLog
  let e (k : ℕ) := u k + 2/(9*(k:ℝ))
  have hinv : Tendsto (fun k : ℕ => (k:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat
  have he : Tendsto (fun k : ℕ => (k:ℝ)^2 * e k) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (tendsto_const_div_atTop_nhds_zero_nat (4:ℝ))
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (k:ℝ)^2 * (4/(k:ℝ)^3) :=
        mul_le_mul_of_nonneg_left (centerLog_error k (by omega)) (sq_nonneg _)
      _ = _ := by field_simp
  have he₁ : Tendsto (fun k : ℕ => (k:ℝ) * e k) atTop (𝓝 0) := by
    have hh := he.mul hinv
    rw [mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hne : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    field_simp <;> ring
  have hku : Tendsto (fun k : ℕ => (k:ℝ) * u k) atTop (𝓝 (-(2/9))) := by
    have hh := he₁.sub (tendsto_const_nhds (x := (2/9 : ℝ)))
    rw [zero_sub] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hne : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    dsimp only [e]
    field_simp <;> ring
  have hu : Tendsto u atTop (𝓝 0) := by
    have hh := hku.mul hinv
    rw [mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hne : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    field_simp
  let rem (k : ℕ) := Real.exp (u k) - 1 - u k - (u k)^2/2
  have hrem : rem =o[atTop] (fun k => (u k)^2) := by
    convert (Real.exp_sub_sum_range_succ_isLittleO_pow 2).comp_tendsto hu using 1
    · funext k
      simp only [rem, Function.comp_apply]
      norm_num [Finset.sum_range_succ]
      ring
    · rfl
  have hRemBound : (fun k : ℕ => (k:ℝ)^2*rem k) =o[atTop]
      (fun k : ℕ => (k:ℝ)^2 * (u k)^2) :=
    (isBigO_refl (fun k : ℕ => (k:ℝ)^2) atTop).mul_isLittleO hrem
  have hsq : Tendsto (fun k : ℕ => (k:ℝ)^2 * (u k)^2) atTop (𝓝 ((-(2/9 : ℝ))^2)) := by
    simpa only [mul_pow] using hku.pow 2
  have hRemLim := hRemBound.tendsto_zero_of_tendsto hsq
  have hFinal := (hRemLim.add he).add (hsq.div_const 2)
  norm_num at hFinal
  refine hFinal.congr' ?_
  filter_upwards [] with k
  simp only [rem,e,u]
  ring

end AdjacentMoment


open scoped Nat

namespace AdjacentMoment

noncomputable def tiedMass (m j : ℕ) : ℝ :=
  (m.choose j : ℝ) * ((m-j).choose j : ℝ) / 3^m

theorem tiedMass_factorial (m j : ℕ) (hj : 2*j ≤ m) :
    tiedMass m j = (m ! : ℝ) / (3^m * (j ! : ℝ)^2 * ((m-2*j)! : ℝ)) := by
  unfold tiedMass
  rw [Nat.cast_choose ℝ (show j ≤ m from by omega), Nat.cast_choose ℝ (show j ≤ m-j from by omega)]
  rw [show m-j-j=m-2*j by omega]
  have hn : (3:ℝ)^m ≠ 0 := by positivity
  have h₁ : (j ! : ℝ) ≠ 0 := by positivity
  have h₂ : ((m-j)! : ℝ) ≠ 0 := by positivity
  have h₃ : ((m-2*j)! : ℝ) ≠ 0 := by positivity
  field_simp <;> ring

noncomputable def centralCorner (m : ℕ) : ℝ :=
  let j := (m+2)/3
  (j : ℝ) * tiedMass m j +
    (if m % 3 = 1 then tiedMass m (j-1) else 0) -
    (if m % 3 = 0 then tiedMass m j / 3 else 0)

theorem centralCorner_zero (k : ℕ) :
    centralCorner (3*k) = ((k : ℝ)-1/3) * tiedMass (3*k) k := by
  unfold centralCorner
  rw [show (3*k+2)/3 = k by omega, show 3*k % 3 = 0 by omega]
  norm_num
  ring

theorem tiedMass_one_low (k : ℕ) :
    tiedMass (3*k+1) k = ((3*(k : ℝ)+1)/(3*((k:ℝ)+1))) * tiedMass (3*k) k := by
  rw [tiedMass_factorial _ _ (by omega), tiedMass_factorial _ _ (by omega)]
  rw [show 3*k+1-2*k = k+1 by omega, show 3*k-2*k = k by omega]
  rw [Nat.factorial_succ, Nat.factorial_succ k, pow_succ]
  push_cast
  have h₁ : (3:ℝ)^(3*k) ≠ 0 := by positivity
  have h₂ : (k ! : ℝ) ≠ 0 := by positivity
  have h₃ : (k : ℝ)+1 ≠ 0 := by positivity
  field_simp <;> ring

theorem tiedMass_one_high (k : ℕ) (hk : 0 < k) :
    tiedMass (3*k+1) (k+1) = ((3*(k : ℝ)+1)*(k:ℝ)/(3*((k:ℝ)+1)^2)) *
      tiedMass (3*k) k := by
  rw [tiedMass_factorial _ _ (by omega), tiedMass_factorial _ _ (by omega)]
  rw [show 3*k+1-2*(k+1) = k-1 by omega, show 3*k-2*k = k by omega]
  have hf : (k ! : ℝ) = k * ((k-1)! : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred hk.ne').symm
  rw [Nat.factorial_succ, Nat.factorial_succ k, pow_succ]
  push_cast
  rw [hf]
  have h₁ : (3:ℝ)^(3*k) ≠ 0 := by positivity
  have h₂ : ((k-1)! : ℝ) ≠ 0 := by positivity
  have h₃ : (k : ℝ)+1 ≠ 0 := by positivity
  have h₄ : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp <;> ring

theorem centralCorner_one (k : ℕ) (hk : 0 < k) :
    centralCorner (3*k+1) = ((k : ℝ)+1/3) * tiedMass (3*k) k := by
  unfold centralCorner
  rw [show (3*k+1+2)/3 = k+1 by omega, show (3*k+1) % 3 = 1 by omega]
  simp only [if_pos rfl, one_ne_zero, if_false, if_true, sub_zero, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [tiedMass_one_low, tiedMass_one_high _ hk]
  have h₀ : (k : ℝ)+1 ≠ 0 := by positivity
  field_simp <;> ring

theorem tiedMass_two (k : ℕ) :
    tiedMass (3*k+2) (k+1) = ((3*(k : ℝ)+2)*(3*(k:ℝ)+1)/(9*((k:ℝ)+1)^2)) *
      tiedMass (3*k) k := by
  rw [tiedMass_factorial _ _ (by omega), tiedMass_factorial _ _ (by omega)]
  rw [show 3*k+2-2*(k+1) = k by omega, show 3*k-2*k = k by omega]
  rw [show 3*k+2 = (3*k+1)+1 by omega, Nat.factorial_succ, Nat.factorial_succ (3*k),
    Nat.factorial_succ k, pow_succ, pow_succ]
  push_cast
  have h₁ : (3:ℝ)^(3*k) ≠ 0 := by positivity
  have h₂ : (k ! : ℝ) ≠ 0 := by positivity
  have h₃ : (k : ℝ)+1 ≠ 0 := by positivity
  field_simp <;> ring

theorem centralCorner_two (k : ℕ) :
    centralCorner (3*k+2) = ((k : ℝ)+2/(9*((k:ℝ)+1))) * tiedMass (3*k) k := by
  unfold centralCorner
  rw [show (3*k+2+2)/3 = k+1 by omega, show (3*k+2) % 3 = 2 by omega]
  norm_num
  rw [tiedMass_two]
  have h₀ : (k : ℝ)+1 ≠ 0 := by positivity
  field_simp <;> ring

end AdjacentMoment


namespace AdjacentMoment

theorem central_mass_exp (k : ℕ) (hk : 0 < k) :
    tiedMass (3*k) k = (Real.sqrt 3 / (2 * Real.pi)) / (k:ℝ) * Real.exp (centerLog k) := by
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have h3k : 0 < 3*k := by omega
  have hS : 0 < stirlingSeq k := by unfold stirlingSeq; positivity
  have hS3 : 0 < stirlingSeq (3*k) := by unfold stirlingSeq; positivity
  let a := Real.sqrt (2*(k:ℝ))
  let b := ((k:ℝ)/Real.exp 1)^k
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have ha2 : a^2 = 2*(k:ℝ) := Real.sq_sqrt (by positivity)
  have hfac : (k ! : ℝ) = stirlingSeq k * (a*b) := by
    dsimp only [a,b,stirlingSeq]
    exact (div_mul_cancel₀ _ (by positivity)).symm
  have hfac3 : ((3*k)! : ℝ) = stirlingSeq (3*k) *
      (Real.sqrt (2*((3*k:ℕ):ℝ)) * (((3*k:ℕ):ℝ)/Real.exp 1)^(3*k)) := by
    unfold stirlingSeq
    exact (div_mul_cancel₀ _ (by positivity)).symm
  have hsqrt : Real.sqrt (2*((3*k:ℕ):ℝ)) = Real.sqrt 3 * a := by
    rw [show 2*((3*k:ℕ):ℝ) = 3*(2*(k:ℝ)) by push_cast; ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
  have hpows : (((3*k:ℕ):ℝ)/Real.exp 1)^(3*k) = (3:ℝ)^(3*k) * b^3 := by
    rw [show ((3*k:ℕ):ℝ)/Real.exp 1 = 3*((k:ℝ)/Real.exp 1) by push_cast; ring,
      mul_pow]
    dsimp only [b]
    rw [← pow_mul, Nat.mul_comm k 3]
  have hexp : Real.exp (centerLog k) = Real.pi * stirlingSeq (3*k) / (stirlingSeq k)^3 := by
    have hlog : Real.exp (3*Real.log (stirlingSeq k)) = (stirlingSeq k)^3 := by
      rw [← show Real.log ((stirlingSeq k)^3) = 3 * Real.log (stirlingSeq k) by norm_num [Real.log_pow],
        Real.exp_log (by positivity)]
    rw [centerLog, Real.exp_add, Real.exp_sub, Real.exp_log hS3, hlog, Real.exp_log Real.pi_pos]
    ring
  rw [tiedMass_factorial _ _ (by omega), show 3*k-2*k = k by omega,
    hfac, hfac3, hsqrt, hpows, hexp]
  have hpow3 : a^3 = a * (2*(k:ℝ)) := by rw [pow_succ', ha2]
  rw [mul_pow, mul_pow, ha2]
  have hthree : (3:ℝ)^(3*k) ≠ 0 := by positivity
  field_simp [ha.ne',hb.ne',hS.ne',hkR.ne',Real.pi_pos.ne'] <;> ring

end AdjacentMoment


namespace AdjacentMoment

private theorem first_order_of_second {f : ℕ → ℝ} {a b : ℝ}
    (h : Tendsto (fun k : ℕ => (k:ℝ)^2*(f k-1-a/(k:ℝ))) atTop (𝓝 b)) :
    Tendsto (fun k : ℕ => (k:ℝ)*(f k-1)) atTop (𝓝 a) := by
  have hinv : Tendsto (fun k : ℕ => (k:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat
  have ht := (h.mul hinv).add_const a
  rw [mul_zero,zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hne : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  field_simp <;> ring

theorem normalized_product {f g : ℕ → ℝ} {a b c d : ℝ}
    (hf : Tendsto (fun k : ℕ => (k:ℝ)^2*(f k-1-a/(k:ℝ))) atTop (𝓝 c))
    (hg : Tendsto (fun k : ℕ => (k:ℝ)^2*(g k-1-b/(k:ℝ))) atTop (𝓝 d)) :
    Tendsto (fun k : ℕ => (k:ℝ)^2*(f k*g k-1-(a+b)/(k:ℝ)))
      atTop (𝓝 (c+d+a*b)) := by
  have he := (hf.add hg).add ((first_order_of_second hf).mul (first_order_of_second hg))
  refine he.congr' ?_
  filter_upwards [] with k
  ring

/-- Re-express a quadratic expansion on the k-scale at n=3k+d. -/
theorem normalized_affine_scale {f : ℕ → ℝ} {a b C d : ℝ} (hd : 0 < d)
    (h : Tendsto (fun k : ℕ => (k:ℝ)^2*(f k-1-a/(k:ℝ))) atTop (𝓝 b)) :
    Tendsto (fun k : ℕ => let n := 3*(k:ℝ)+d
        n^2 * (C/3*f k - C/3 - C*a/n))
      atTop (𝓝 (C*(a*d+3*b))) := by
  let n (k : ℕ) : ℝ := 3*(k:ℝ)+d
  have hpos (k : ℕ) : 0 < n k := by dsimp [n]; positivity
  have hratio : Tendsto (fun k : ℕ => n k/(k:ℝ)) atTop (𝓝 3) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat d).const_add 3
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hne : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    dsimp only [n]
    field_simp
  have hlim := (((hratio.pow 2).mul h).add (hratio.const_mul (a*d))).const_mul (C/3)
  rw [show C/3*((3:ℝ)^2*b + a*d*3) = C*(a*d+3*b) by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hne : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hn : n k ≠ 0 := (hpos k).ne'
  change C/3*((n k/(k:ℝ))^2*((k:ℝ)^2*(f k-1-a/(k:ℝ))) +
      a*d*(n k/(k:ℝ))) = (n k)^2*(C/3*f k-C/3-C*a/(n k))
  field_simp
  dsimp only [n]
  ring

noncomputable def cornerFactor (r k : ℕ) : ℝ :=
  if r=0 then 1-1/(3*(k:ℝ))
  else if r=1 then 1+1/(3*(k:ℝ))
  else 1+2/(9*(k:ℝ)*((k:ℝ)+1))

noncomputable def factorLinear (r : ℕ) : ℝ :=
  if r=0 then -1/3 else if r=1 then 1/3 else 0

theorem cornerFactor_second (r : ℕ) (hr : r < 3) :
    Tendsto (fun k : ℕ => (k:ℝ)^2*(cornerFactor r k-1-factorLinear r/(k:ℝ)))
      atTop (𝓝 (if r=2 then 2/9 else 0)) := by
  have hinv : Tendsto (fun i : ℕ => ((i:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    have hh : (fun i : ℕ => ((i : ℝ)+1)⁻¹) =
        ((fun i : ℕ => (i : ℝ)⁻¹) ∘ (fun i : ℕ => i+1)) := by
      funext i
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    rw [hh]
    exact (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  have h := (hinv.const_sub 1).const_mul (2/9:ℝ)
  rw [sub_zero, mul_one] at h
  interval_cases r
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hne : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    norm_num [cornerFactor,factorLinear] <;> field_simp <;> first | simp | ring
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hne : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    norm_num [cornerFactor,factorLinear] <;> field_simp <;> first | simp | ring
  · refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hne : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hn : (k:ℝ)+1 ≠ 0 := by positivity
    norm_num [cornerFactor,factorLinear]
    field_simp <;> ring

theorem centralCorner_asymptotic (r : ℕ) (hr : r < 3) :
    let K := 3*Real.sqrt 3/(2*Real.pi)
    Tendsto (fun k : ℕ => let m := 3*k+r; let n := (m:ℝ)+1
        let a : ℝ := if r=0 then -5/9 else if r=1 then 1/9 else -2/9
        n^2*(centralCorner m-K/3-K*a/n))
      atTop (𝓝 (K*(if r=0 then -7/27 else 2/27))) := by
  let K := 3*Real.sqrt 3/(2*Real.pi)
  let a : ℝ := if r=0 then -5/9 else if r=1 then 1/9 else -2/9
  have hB : Tendsto (fun k : ℕ => (k:ℝ)^2*(Real.exp (centerLog k)-1-(-(2/9))/(k:ℝ)))
      atTop (𝓝 (2/81)) := by
    refine center_exp_scaled.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hne : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    field_simp <;> ring
  have hp := normalized_product (cornerFactor_second r hr) hB
  let q : ℝ := (if r=2 then 2/9 else 0)+2/81+factorLinear r*(-(2/9))
  have ha : factorLinear r + (-(2/9)) = a := by
    dsimp only [a]
    interval_cases r <;> norm_num [factorLinear]
  have hq : a*((r:ℝ)+1)+3*q = (if r=0 then -7/27 else 2/27) := by
    dsimp only [a,q]
    interval_cases r <;> norm_num [factorLinear]
  have ht := normalized_affine_scale (C := K) (d := (r:ℝ)+1)
      (by positivity) hp
  change Tendsto (fun k : ℕ => let n := 3*(k:ℝ)+((r:ℝ)+1)
      n^2*(K/3*(cornerFactor r k * Real.exp (centerLog k)) -
        K/3 - K*(factorLinear r + (-(2/9)))/n))
    atTop (𝓝 (K*((factorLinear r+ (-(2/9)))*((r:ℝ)+1)+3*q))) at ht
  rw [ha,hq] at ht
  change Tendsto (fun k : ℕ => let m := 3*k+r
      let n := (m:ℝ)+1
      n^2*(centralCorner m-K/3-K*a/n))
    atTop (𝓝 (K*(if r=0 then -7/27 else 2/27)))
  have hcorner (k : ℕ) (hk : 0 < k) :
      K/3*(cornerFactor r k * Real.exp (centerLog k)) = centralCorner (3*k+r) := by
    have hne : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have hnext : (k:ℝ)+1 ≠ 0 := by positivity
    interval_cases r
    · rw [Nat.add_zero,centralCorner_zero,central_mass_exp _ hk]
      norm_num [K,cornerFactor]
      field_simp <;> ring
    · rw [centralCorner_one _ hk,central_mass_exp _ hk]
      norm_num [K,cornerFactor]
      field_simp <;> ring
    · rw [centralCorner_two,central_mass_exp _ hk]
      norm_num [K,cornerFactor]
      field_simp <;> ring
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  dsimp only
  rw [hcorner k (by omega)]
  push_cast
  rw [add_assoc]

end AdjacentMoment


open Stirling
open scoped Nat

namespace AdjacentMoment

theorem log_one_plus_taylor_bound (x : ℝ) (hx : |x| ≤ 1/2) :
    |Real.log (1+x)-x+x^2/2| ≤ 2*|x|^3 := by
  have hsmall : |-x| < 1 := by rw [abs_neg]; linarith
  have ht := Real.abs_log_sub_add_sum_range_le hsmall 2
  norm_num [Finset.sum_range_succ, abs_neg, sub_neg_eq_add] at ht
  have he : ((-x+(-x)^2/2)+Real.log (1+x)) = Real.log (1+x)-x+x^2/2 := by ring
  have hden : 0 < 1-|x| := by linarith
  have hdiv : |x|^3/(1-|x|) ≤ 2*|x|^3 := by
    apply (div_le_iff₀ hden).mpr
    calc
      _ = |x|^3*1 := by ring
      _ ≤ |x|^3*(2*(1-|x|)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  rw [← he]
  simpa only [neg_sq] using ht.trans hdiv

theorem entropy_summand_bound (x : ℝ) (hx : |x| ≤ 1/2) :
    |(1+x)*Real.log (1+x)-x-x^2/2| ≤ 4*|x|^3 := by
  have hx₁ : -(1/2:ℝ) ≤ x := by linarith [neg_abs_le x]
  have hx₂ : x ≤ (1/2:ℝ) := (le_abs_self x).trans hx
  have hx₀ : 0 ≤ 1+x := by linarith
  have he : (1+x)*Real.log (1+x)-x-x^2/2 =
      (1+x)*(Real.log (1+x)-x+x^2/2) - x^3/2 := by ring
  rw [he]
  calc
    _ ≤ |(1+x)*(Real.log (1+x)-x+x^2/2)|+|x^3/2| := abs_sub _ _
    _ = (1+x)*|Real.log (1+x)-x+x^2/2|+|x|^3/2 := by
      rw [abs_mul,abs_of_nonneg hx₀,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_pow]
    _ ≤ (1+x)*(2*|x|^3)+|x|^3/2 :=
      add_le_add (mul_le_mul_of_nonneg_left (log_one_plus_taylor_bound x hx) hx₀) le_rfl
    _ ≤ _ := by
      have hmul := mul_le_mul_of_nonneg_right (show 1+x ≤ (3/2:ℝ) by linarith)
        (show 0 ≤ 2*|x|^3 by positivity)
      linarith [show 0 ≤ |x|^3 by positivity]

theorem exp_taylor_bound (x : ℝ) (hx : |x| ≤ 1) :
    |Real.exp x-1-x-x^2/2| ≤ |x|^3 := by
  have h := Real.exp_bound hx (n := 3) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have he : Real.exp x-(1+x+x^2/2) = Real.exp x-1-x-x^2/2 := by ring
  rw [← he]
  exact h.trans (by linarith [show 0 ≤ |x|^3 by positivity])

theorem center_exp_cubic_error (k : ℕ) (hk : 5 ≤ k) :
    |Real.exp (centerLog k) - (1-2/(9*(k:ℝ))+2/(81*(k:ℝ)^2))| ≤ 140/(k:ℝ)^3 := by
  let v : ℝ := -(2/(9*(k:ℝ)))
  let u := centerLog k
  have hkR : (5:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hkp : 0 < (k:ℝ) := by linarith
  have hk₁ : (1:ℝ) ≤ (k:ℝ) := by linarith
  have hdiff : |u-v| ≤ 4/(k:ℝ)^3 := by
    simpa only [u,v,sub_neg_eq_add] using centerLog_error k (by omega)
  have hv : |v| ≤ 1/(k:ℝ) := by
    rw [show v = -(2/9:ℝ)/(k:ℝ) by dsimp [v]; field_simp]
    rw [abs_div,abs_of_pos hkp,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2/9)]
    exact div_le_div_of_nonneg_right (by norm_num) hkp.le
  have hu : |u| ≤ 5/(k:ℝ) := by
    calc
      _ = |(u-v)+v| := by ring_nf
      _ ≤ |u-v|+|v| := abs_add_le _ _
      _ ≤ 4/(k:ℝ)^3+1/(k:ℝ) := add_le_add hdiff hv
      _ ≤ _ := by
        have hpow : (k:ℝ) ≤ (k:ℝ)^3 := by
          have hmul := mul_le_mul_of_nonneg_left hk₁ hkp.le
          have hmul' := mul_le_mul_of_nonneg_right hk₁ (sq_nonneg (k:ℝ))
          nlinarith
        have hq := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤4) hkp hpow
        calc
          _ ≤ 4/(k:ℝ)+1/(k:ℝ) := add_le_add hq le_rfl
          _ = _ := by ring
  have hu' : |u| ≤ 1 := hu.trans ((div_le_iff₀ hkp).mpr (by linarith))
  have hv' : |v| ≤ 1 := hv.trans ((div_le_iff₀ hkp).mpr (by linarith))
  have hsum : |u+v| ≤ 2 := (abs_add_le _ _).trans (by linarith)
  have ha : (1-2/(9*(k:ℝ))+2/(81*(k:ℝ)^2)) = 1+v+v^2/2 := by
    dsimp [v]
    field_simp <;> ring
  rw [ha]
  change |Real.exp u-(1+v+v^2/2)| ≤ _
  rw [show Real.exp u-(1+v+v^2/2) = (Real.exp u-1-u-u^2/2)+(u-v)+(u-v)*(u+v)/2 by ring]
  calc
    _ ≤ |Real.exp u-1-u-u^2/2|+|u-v|+|(u-v)*(u+v)/2| := by
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ |u|^3+4/(k:ℝ)^3+4/(k:ℝ)^3 := by
      apply add_le_add (add_le_add (exp_taylor_bound u hu') hdiff)
      rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      calc
        _ ≤ ((4/(k:ℝ)^3)*2)/2 := by gcongr
        _ = _ := by ring
    _ ≤ (5/(k:ℝ))^3+4/(k:ℝ)^3+4/(k:ℝ)^3 := by gcongr
    _ ≤ _ := by
      rw [div_pow,← add_div,← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

end AdjacentMoment


open Finset
open scoped BigOperators Nat

namespace AdjacentMoment

theorem tiedMass_zero_of_large (m i : ℕ) (h : m < 2*i) :
    tiedMass m i = 0 := by
  have hz : (m-i).choose i = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp [tiedMass,hz]

theorem tiedMass_succ_n (m i : ℕ) :
    ((m:ℝ)+1)*tiedMass m i = 3*((m:ℝ)+1-2*(i:ℝ))*tiedMass (m+1) i := by
  by_cases h : 2*i ≤ m
  · rw [tiedMass_factorial m i h, tiedMass_factorial (m+1) i (by omega)]
    rw [show m+1-2*i = (m-2*i)+1 by omega, Nat.factorial_succ m,
      Nat.factorial_succ (m-2*i), pow_succ]
    push_cast
    have he : (m:ℝ)+1-2*(i:ℝ) = ((m-2*i:ℕ):ℝ)+1 := by
      rw [Nat.cast_sub h]
      push_cast
      ring
    rw [he]
    have hP : (3:ℝ)^m ≠ 0 := by positivity
    have hi : (i ! : ℝ) ≠ 0 := by positivity
    have hf : ((m-2*i)! : ℝ) ≠ 0 := by positivity
    have hpos : ((m-2*i:ℕ):ℝ)+1 ≠ 0 := by positivity
    field_simp <;> ring
  · rw [tiedMass_zero_of_large m i (by omega),mul_zero]
    by_cases h' : 2*i ≤ m+1
    · have he : (m:ℝ)+1-2*(i:ℝ) = 0 := by
        rw [sub_eq_zero]
        exact_mod_cast (show m+1 = 2*i by omega)
      simp [he]
    · rw [tiedMass_zero_of_large (m+1) i (by omega),mul_zero]

theorem tiedMass_succ_i (m i : ℕ) :
    ((i:ℝ)+1)^2*tiedMass m (i+1) =
      ((m:ℝ)-2*(i:ℝ))*((m:ℝ)-2*(i:ℝ)-1)*tiedMass m i := by
  by_cases h : 2*(i+1) ≤ m
  · rw [tiedMass_factorial m (i+1) h,tiedMass_factorial m i (by omega)]
    rw [show m-2*i = ((m-2*(i+1))+1)+1 by omega,
      Nat.factorial_succ i, Nat.factorial_succ ((m-2*(i+1))+1),
      Nat.factorial_succ (m-2*(i+1))]
    push_cast
    have he : (m:ℝ)-2*(i:ℝ) = ((m-2*(i+1):ℕ):ℝ)+1+1 := by
      rw [Nat.cast_sub h]
      push_cast
      ring
    have he' : (m:ℝ)-2*(i:ℝ)-1 = ((m-2*(i+1):ℕ):ℝ)+1 := by
      rw [he]
      ring
    rw [he',he]
    have hP : (3:ℝ)^m ≠ 0 := by positivity
    have hi : (i ! : ℝ) ≠ 0 := by positivity
    have hf : ((m-2*(i+1))! : ℝ) ≠ 0 := by positivity
    have hip : (i:ℝ)+1 ≠ 0 := by positivity
    have h₁ : ((m-2*(i+1):ℕ):ℝ)+1 ≠ 0 := by positivity
    have h₂ : ((m-2*(i+1):ℕ):ℝ)+1+1 ≠ 0 := by positivity
    field_simp <;> ring
  · rw [tiedMass_zero_of_large m (i+1) (by omega),mul_zero]
    by_cases h' : 2*i ≤ m
    · have hr : m = 2*i ∨ m = 2*i+1 := by omega
      rcases hr with h0 | h1
      · have hh : (m:ℝ) = 2*(i:ℝ) := by exact_mod_cast h0
        simp [hh]
      · have hh : (m:ℝ) = 2*(i:ℝ)+1 := by exact_mod_cast h1
        rw [hh, show (2*(i:ℝ)+1)-2*(i:ℝ)-1 = 0 by ring]
        simp
    · rw [tiedMass_zero_of_large m i (by omega),mul_zero]

theorem tiedMass_three_term (n i : ℕ) :
    ((n:ℝ)+2)*tiedMass (n+2) i - (2*(n:ℝ)+3)/3*tiedMass (n+1) i -
      ((n:ℝ)+1)/3*tiedMass n i =
    -4/((n:ℝ)+2) * (((i:ℝ)+1)^2*tiedMass (n+2) (i+1) -
      (i:ℝ)^2*tiedMass (n+2) i) := by
  have h₁ := tiedMass_succ_n (n+1) i
  have h₂ := tiedMass_succ_n n i
  have h₃ := tiedMass_succ_i (n+2) i
  push_cast at h₁ h₃
  have hn : (n:ℝ)+2 ≠ 0 := by positivity
  have hn' : (n:ℝ)+1 ≠ 0 := by positivity
  have e₁ : tiedMass (n+1) i =
      (3*((n:ℝ)+2-2*(i:ℝ))*tiedMass (n+2) i)/((n:ℝ)+2) := by
    apply (eq_div_iff hn).2
    convert h₁ using 1 <;> ring
  have e₂ : tiedMass n i =
      (3*((n:ℝ)+1-2*(i:ℝ))*tiedMass (n+1) i)/((n:ℝ)+1) := by
    apply (eq_div_iff hn').2
    rw [mul_comm]
    exact h₂
  rw [e₂,e₁,h₃]
  field_simp <;> ring

noncomputable def partialTie (n j : ℕ) : ℝ :=
  ∑ i ∈ range j, tiedMass n i

theorem partialTie_three_term (n j : ℕ) :
    ((n:ℝ)+2)*partialTie (n+2) j - (2*(n:ℝ)+3)/3*partialTie (n+1) j -
      ((n:ℝ)+1)/3*partialTie n j =
    -4/((n:ℝ)+2) * (j:ℝ)^2*tiedMass (n+2) j := by
  let f (i : ℕ) := (i:ℝ)^2*tiedMass (n+2) i
  have hsum : ∀ k : ℕ, (∑ i ∈ range k, (f (i+1)-f i)) = f k := by
    intro k
    induction k with
    | zero => simp [f]
    | succ k ih => rw [sum_range_succ,ih]; ring
  unfold partialTie
  rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  simp_rw [tiedMass_three_term]
  have he : (∑ i ∈ range j, -4/((n:ℝ)+2) *
      (((i:ℝ)+1)^2*tiedMass (n+2) (i+1)-(i:ℝ)^2*tiedMass (n+2) i)) =
      ∑ i ∈ range j, -4/((n:ℝ)+2)*(f (i+1)-f i) := by
    apply sum_congr rfl
    intro i _
    simp [f,Nat.cast_add]
  rw [he,← mul_sum,hsum]
  dsimp [f]
  ring

end AdjacentMoment


namespace AdjacentMoment

noncomputable def fullTie (n : ℕ) : ℝ :=
  partialTie n (n/2+1)

theorem partialTie_stable (n j : ℕ) (h : n/2+1 ≤ j) :
    partialTie n j = fullTie n := by
  unfold partialTie fullTie
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr h)
  intro i hi hn
  exact tiedMass_zero_of_large n i (by simp only [Finset.mem_range] at hn; omega)

theorem fullTie_three_term (n : ℕ) :
    ((n:ℝ)+2)*fullTie (n+2) - (2*(n:ℝ)+3)/3*fullTie (n+1) -
      ((n:ℝ)+1)/3*fullTie n = 0 := by
  have h := partialTie_three_term n (n+3)
  rw [partialTie_stable (n+2) (n+3) (by omega),
    partialTie_stable (n+1) (n+3) (by omega), partialTie_stable n (n+3) (by omega),
    tiedMass_zero_of_large (n+2) (n+3) (by omega),mul_zero] at h
  exact h

noncomputable def threeTerm (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  ((m:ℝ)+1)*f (m+1) - (2*(m:ℝ)+1)/3*f m - (m:ℝ)/3*f (m-1)

theorem fullTie_threeTerm (m : ℕ) (hm : 0 < m) : threeTerm fullTie m = 0 := by
  cases m with
  | zero => omega
  | succ n =>
    unfold threeTerm
    push_cast
    convert fullTie_three_term n using 1 <;> ring

theorem partialTie_threeTerm (m j : ℕ) (hm : 0 < m) :
    threeTerm (fun n => partialTie n j) m =
      -4/((m:ℝ)+1)*(j:ℝ)^2*tiedMass (m+1) j := by
  cases m with
  | zero => omega
  | succ n =>
    unfold threeTerm
    dsimp only
    push_cast
    convert partialTie_three_term n j using 1 <;> ring

def tieCutoff (m : ℕ) : ℕ := (m+2)/3

noncomputable def tieImbalance (m : ℕ) : ℝ :=
  fullTie m/2-partialTie m (tieCutoff m)

theorem threeTerm_imbalance (m : ℕ) (hm : 0 < m) :
    threeTerm tieImbalance m =
      -threeTerm (fun n => partialTie n (tieCutoff n)) m := by
  have h := fullTie_threeTerm m hm
  unfold threeTerm at h ⊢
  unfold tieImbalance
  linear_combination (1/2:ℝ)*h

theorem partialTie_succ_index (m j : ℕ) :
    partialTie m (j+1) = partialTie m j+tiedMass m j := by
  exact sum_range_succ _ _

end AdjacentMoment


namespace AdjacentMoment

theorem threeTerm_imbalance_zero (k : ℕ) (hk : 0 < k) :
    threeTerm tieImbalance (3*k) =
      (4*(k:ℝ)^2/(3*(k:ℝ)+1)-(3*(k:ℝ)+1))*tiedMass (3*k+1) k := by
  have hm : 0 < 3*k := by omega
  rw [threeTerm_imbalance (3*k) hm]
  have h := partialTie_threeTerm (3*k) k hm
  unfold threeTerm at h ⊢
  dsimp only at h ⊢
  rw [show tieCutoff (3*k+1) = k+1 by unfold tieCutoff; omega,
      show tieCutoff (3*k) = k by unfold tieCutoff; omega,
      show tieCutoff (3*k-1) = k by unfold tieCutoff; omega,
      partialTie_succ_index]
  push_cast at h ⊢
  linear_combination -h

theorem threeTerm_imbalance_one (k : ℕ) :
    threeTerm tieImbalance (3*k+1) =
      4*((k:ℝ)+1)^2/(3*(k:ℝ)+2)*tiedMass (3*k+2) (k+1) -
        (3*(k:ℝ)+1)/3*tiedMass (3*k) k := by
  have hm : 0 < 3*k+1 := by omega
  rw [threeTerm_imbalance (3*k+1) hm]
  have h := partialTie_threeTerm (3*k+1) (k+1) hm
  unfold threeTerm at h ⊢
  dsimp only at h ⊢
  have hs : 3*k+1+1 = 3*k+2 := by omega
  have hp : 3*k+1-1 = 3*k := by omega
  rw [hs,hp] at h ⊢
  rw [show tieCutoff (3*k+2) = k+1 by unfold tieCutoff; omega,
      show tieCutoff (3*k+1) = k+1 by unfold tieCutoff; omega,
      show tieCutoff (3*k) = k by unfold tieCutoff; omega]
  rw [partialTie_succ_index (3*k) k] at h
  push_cast at h ⊢
  have hd : 3*(k:ℝ)+1+1=3*(k:ℝ)+2 := by ring
  rw [hd] at h
  linear_combination -h

theorem threeTerm_imbalance_two (k : ℕ) :
    threeTerm tieImbalance (3*k+2) =
      4*((k:ℝ)+1)^2/(3*(k:ℝ)+3)*tiedMass (3*k+3) (k+1) := by
  have hm : 0 < 3*k+2 := by omega
  rw [threeTerm_imbalance (3*k+2) hm]
  have h := partialTie_threeTerm (3*k+2) (k+1) hm
  unfold threeTerm at h ⊢
  dsimp only at h ⊢
  have hs : 3*k+2+1 = 3*k+3 := by omega
  have hp : 3*k+2-1 = 3*k+1 := by omega
  rw [hs,hp] at h ⊢
  rw [show tieCutoff (3*k+3) = k+1 by unfold tieCutoff; omega,
      show tieCutoff (3*k+2) = k+1 by unfold tieCutoff; omega,
      show tieCutoff (3*k+1) = k+1 by unfold tieCutoff; omega]
  push_cast at h ⊢
  have hd : 3*(k:ℝ)+2+1=3*(k:ℝ)+3 := by ring
  rw [hd] at h
  linear_combination -h

end AdjacentMoment


open Filter
open scoped Topology

namespace AdjacentMoment

theorem tiedMass_nonneg (n i : ℕ) : 0 ≤ tiedMass n i := by
  unfold tiedMass
  positivity

theorem fullTie_pos (n : ℕ) : 0 < fullTie n := by
  have hp : 0 < tiedMass n 0 := by
    simp only [tiedMass,Nat.choose_zero_right,Nat.cast_one,mul_one]
    positivity
  apply hp.trans_le
  unfold fullTie partialTie
  exact Finset.single_le_sum (fun i _ => tiedMass_nonneg n i) (by simp)

noncomputable def normalizedFullTie (n : ℕ) : ℝ :=
  Real.sqrt ((n:ℝ)+1)*fullTie n

theorem sqrt_tangent (u : ℝ) (hu : 0 ≤ u) : Real.sqrt (1+u) ≤ 1+u/2 := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · nlinarith [sq_nonneg (u/2)]

theorem normalizedFullTie_bound (n : ℕ) :
    normalizedFullTie n ≤ normalizedFullTie 0+normalizedFullTie 1 := by
  let C := normalizedFullTie 0+normalizedFullTie 1
  have hpos (k : ℕ) : 0 ≤ normalizedFullTie k := by
    exact mul_nonneg (Real.sqrt_nonneg _) (fullTie_pos k).le
  have hC : 0 ≤ C := add_nonneg (hpos 0) (hpos 1)
  change normalizedFullTie n ≤ C
  induction n using Nat.twoStepInduction with
  | zero => dsimp [C]; linarith [hpos 1]
  | one => dsimp [C]; linarith [hpos 0]
  | more n ih₀ ih₁ =>
    let N : ℝ := (n:ℝ)+1
    let a := (2*N+1)/(3*(N+1))
    let b := N/(3*(N+1))
    let c := Real.sqrt ((N+2)/(N+1))
    let d := Real.sqrt ((N+2)/N)
    have hN : 0 < N := by dsimp [N]; positivity
    have hN' : 0 < N+1 := by positivity
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hc : 0 ≤ c := Real.sqrt_nonneg _
    have hd : 0 ≤ d := Real.sqrt_nonneg _
    have hr : fullTie (n+2) = a*fullTie (n+1)+b*fullTie n := by
      have h := fullTie_three_term n
      dsimp [a,b,N]
      field_simp
      linear_combination 3*h
    have h₁ : c*Real.sqrt (N+1) = Real.sqrt (N+2) := by
      unfold c
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp
    have h₂ : d*Real.sqrt N = Real.sqrt (N+2) := by
      unfold d
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp
    have hcoef : a*c+b*d ≤ 1 := by
      have hc' : c ≤ 1+(1/(N+1))/2 := by
        unfold c
        rw [show (N+2)/(N+1) = 1+1/(N+1) by field_simp <;> ring]
        exact sqrt_tangent _ (by positivity)
      have hd' : d ≤ 1+(2/N)/2 := by
        unfold d
        rw [show (N+2)/N = 1+2/N by field_simp <;> ring]
        exact sqrt_tangent _ (by positivity)
      calc
        _ ≤ a*(1+(1/(N+1))/2)+b*(1+(2/N)/2) :=
          add_le_add (mul_le_mul_of_nonneg_left hc' ha) (mul_le_mul_of_nonneg_left hd' hb)
        _ = 1-1/(6*(N+1)^2) := by dsimp [a,b]; field_simp; ring
        _ ≤ 1 := sub_le_self _ (by positivity)
    calc
      _ = (a*c)*normalizedFullTie (n+1)+(b*d)*normalizedFullTie n := by
        unfold normalizedFullTie
        rw [hr]
        push_cast
        rw [show (n:ℝ)+2+1 = N+2 by dsimp [N]; ring]
        change Real.sqrt (N+2)*(a*fullTie (n+1)+b*fullTie n) =
          (a*c)*(Real.sqrt (N+1)*fullTie (n+1))+(b*d)*(Real.sqrt N*fullTie n)
        calc
          _ = a*(Real.sqrt (N+2))*fullTie (n+1)+b*(Real.sqrt (N+2))*fullTie n := by ring
          _ = _ := by nth_rw 1 [← h₁]; nth_rw 1 [← h₂]; ring
      _ ≤ (a*c)*C+(b*d)*C :=
        add_le_add (mul_le_mul_of_nonneg_left ih₁ (mul_nonneg ha hc))
          (mul_le_mul_of_nonneg_left ih₀ (mul_nonneg hb hd))
      _ = (a*c+b*d)*C := by ring
      _ ≤ C := by simpa using mul_le_mul_of_nonneg_right hcoef hC

theorem fullTie_zero_limit : Tendsto fullTie atTop (𝓝 0) := by
  let C := normalizedFullTie 0+normalizedFullTie 1
  have hN : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    have he : (fun n : ℕ => (n:ℝ)+1) = ((Nat.cast : ℕ → ℝ) ∘ (fun n => n+1)) := by
      funext n
      change (n:ℝ)+1 = ((n+1 : ℕ) : ℝ)
      push_cast
      rfl
    rw [he]
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hs := Real.tendsto_sqrt_atTop.comp hN
  have hl := (tendsto_inv_atTop_zero.comp hs).const_mul C
  rw [mul_zero] at hl
  apply squeeze_zero (fun n => (fullTie_pos n).le) _ hl
  intro n
  change fullTie n ≤ C*(Real.sqrt ((n:ℝ)+1))⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rw [mul_comm (fullTie n)]
  change normalizedFullTie n ≤ C
  exact normalizedFullTie_bound n

end AdjacentMoment


open Filter
open scoped Topology

namespace AdjacentMoment

private theorem cubic_weight (n : ℕ) (hn : 16 ≤ n) :
    (4/7:ℝ)/((n:ℝ)+1)^3 ≤ (3/4:ℝ)/((n:ℝ)+2)^3 := by
  have hR : (16:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hlin : (n:ℝ)+2 ≤ (17/16:ℝ)*((n:ℝ)+1) := by linarith
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ (4/7:ℝ)*((17/16:ℝ)*((n:ℝ)+1))^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlin 3) (by norm_num)
    _ = ((4/7:ℝ)*(17/16:ℝ)^3)*((n:ℝ)+1)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

private theorem cubic_telescopes (n : ℕ) (hn : 0 < n) :
    (1:ℝ)/((n:ℝ)+1)^3 ≤ 1/(n:ℝ)^2-1/((n:ℝ)+1)^2 := by
  have hR : 0 < (n:ℝ) := by exact_mod_cast hn
  field_simp
  nlinarith [sq_nonneg (n:ℝ),pow_nonneg hR.le 3]

/-- A decaying sequence whose first differences satisfy a contracting cubic bound
has reciprocal-square decay. -/
theorem stable_cubic_differences (u : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) (N : ℕ)
    (hstep : ∀ n : ℕ, N ≤ n →
      |u (n+1)-u n| ≤ (4/7:ℝ)*|u n-u (n-1)|+B/((n:ℝ)+1)^3)
    (hlim : Tendsto u atTop (𝓝 0)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, max N 16 ≤ n → |u n| ≤ D/(n:ℝ)^2 := by
  let M := max N 16
  let A : ℝ := |u (M+1)-u M| * ((M:ℝ)+1)^3+4*B
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hBA : B ≤ A/4 := by
    have h := mul_nonneg (abs_nonneg (u (M+1)-u M)) (by positivity : 0 ≤ ((M:ℝ)+1)^3)
    dsimp [A]
    linarith
  have hN : N ≤ M := le_max_left _ _
  have h16 : 16 ≤ M := le_max_right _ _
  have hdiff : ∀ j : ℕ, |u (M+j+1)-u (M+j)| ≤ A/((↑(M+j):ℝ)+1)^3 := by
    intro j
    induction j with
    | zero =>
      simp only [Nat.add_zero]
      apply (le_div_iff₀ (by positivity)).mpr
      dsimp [A]
      linarith
    | succ j ih =>
      let n := M+j
      have hn : 16 ≤ n := by dsimp [n]; omega
      have hNn : N ≤ n+1 := by dsimp [n]; omega
      change |u (n+1+1)-u (n+1)| ≤ A/((↑(n+1):ℝ)+1)^3
      have h := hstep (n+1) hNn
      rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
        show (n:ℝ)+1+1 = (n:ℝ)+2 by ring] at h
      change |u (n+1)-u n| ≤ A/((n:ℝ)+1)^3 at ih
      push_cast
      rw [show (n:ℝ)+1+1 = (n:ℝ)+2 by ring]
      calc
        _ ≤ (4/7:ℝ)*(A/((n:ℝ)+1)^3)+B/((n:ℝ)+2)^3 :=
          h.trans (add_le_add (mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 4/7)) le_rfl)
        _ ≤ A*((3/4:ℝ)/((n:ℝ)+2)^3)+(A/4)/((n:ℝ)+2)^3 := by
          rw [show (4/7:ℝ)*(A/((n:ℝ)+1)^3) = A*((4/7:ℝ)/((n:ℝ)+1)^3) by ring]
          exact add_le_add (mul_le_mul_of_nonneg_left (cubic_weight n hn) hA)
            (div_le_div_of_nonneg_right hBA (by positivity))
        _ = _ := by ring
  refine ⟨A,hA,?_⟩
  intro n hn
  have hpos : 0 < n := by change M ≤ n at hn; omega
  have hd' (k : ℕ) (hk : M ≤ k) : |u (k+1)-u k| ≤ A/((k:ℝ)+1)^3 := by
    have h := hdiff (k-M)
    rwa [Nat.add_sub_of_le hk] at h
  have hsum : ∀ j : ℕ,
      |u n-u (n+j)| ≤ A*(1/(n:ℝ)^2-1/((↑(n+j):ℝ)^2)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      let k := n+j
      change |u n-u (k+1)| ≤ A*(1/(n:ℝ)^2-1/((↑(k+1):ℝ)^2))
      have hk : M ≤ k := by change M ≤ n at hn; dsimp [k]; omega
      have hk' : 0 < k := by dsimp [k]; omega
      have ht := hd' k hk
      have hs := mul_le_mul_of_nonneg_left (cubic_telescopes k hk') hA
      change |u n-u k| ≤ A*(1/(n:ℝ)^2-1/((k:ℝ)^2)) at ih
      push_cast
      calc
        _ ≤ |u n-u k|+|u (k+1)-u k| := by
          rw [abs_sub_comm (u (k+1)) (u k)]
          exact abs_sub_le _ _ _
        _ ≤ A*(1/(n:ℝ)^2-1/(k:ℝ)^2)+A*(1/(k:ℝ)^2-1/((k:ℝ)+1)^2) :=
          add_le_add ih (ht.trans (by convert hs using 1 <;> ring))
        _ = _ := by ring
  have hl := hlim.comp (show Tendsto (fun j : ℕ => n+j) atTop atTop from by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat n)
  have he : Tendsto (fun j : ℕ => A/(n:ℝ)^2 + |u (n+j)|) atTop (𝓝 (A/(n:ℝ)^2)) := by
    have h : Tendsto (fun j : ℕ => u (n+j)) atTop (𝓝 0) := hl
    simpa only [abs_zero,add_zero] using h.abs.const_add (A/(n:ℝ)^2)
  apply ge_of_tendsto he
  filter_upwards [] with j
  calc
    _ ≤ |u n-u (n+j)|+|u (n+j)| := by
      have hh : u n = (u n-u (n+j))+u (n+j) := by ring
      nth_rw 1 [hh]
      exact abs_add_le _ _
    _ ≤ _ := by
      apply add_le_add _ le_rfl
      apply (hsum j).trans
      calc
        _ ≤ A*(1/(n:ℝ)^2) := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hA
        _ = _ := by ring

end AdjacentMoment


namespace AdjacentMoment

noncomputable def stepA (m : ℕ) : ℝ := (2*(m:ℝ)+1)/(3*((m:ℝ)+1))

noncomputable def stepB (m : ℕ) : ℝ := (m:ℝ)/(3*((m:ℝ)+1))

theorem threeTerm_div (f : ℕ → ℝ) (m : ℕ) :
    threeTerm f m/((m:ℝ)+1) = f (m+1)-stepA m*f m-stepB m*f (m-1) := by
  unfold threeTerm stepA stepB
  have h : (m:ℝ)+1 ≠ 0 := by positivity
  field_simp

theorem fullTie_step (m : ℕ) (hm : 0 < m) :
    fullTie (m+1) = stepA m*fullTie m+stepB m*fullTie (m-1) := by
  have h := threeTerm_div fullTie m
  rw [fullTie_threeTerm m hm,zero_div] at h
  linarith

theorem stepA_ge_half (m : ℕ) (hm : 0 < m) : (1/2:ℝ) ≤ stepA m := by
  unfold stepA
  have h : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  apply (le_div_iff₀ (by positivity)).mpr
  linarith

theorem stepB_nonneg (m : ℕ) : 0 ≤ stepB m := by unfold stepB; positivity

theorem stepB_le_third (m : ℕ) : stepB m ≤ 1/3 := by
  unfold stepB
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

noncomputable def memoryWeight (m : ℕ) : ℝ :=
  stepB m*fullTie (m-1)/fullTie (m+1)

theorem memoryWeight_nonneg (m : ℕ) : 0 ≤ memoryWeight m := by
  unfold memoryWeight
  exact div_nonneg (mul_nonneg (stepB_nonneg m) (fullTie_pos _).le) (fullTie_pos _).le

theorem memoryWeight_le (m : ℕ) (hm : 2 ≤ m) : memoryWeight m ≤ 4/7 := by
  have h0 : 0 < m-1 := by omega
  have h1 : 0 < m := by omega
  have h := fullTie_step (m-1) h0
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h
  have hprev : (1/2:ℝ)*fullTie (m-1) ≤ fullTie m := by
    rw [h]
    calc
      _ ≤ stepA (m-1)*fullTie (m-1) :=
        mul_le_mul_of_nonneg_right (stepA_ge_half _ h0) (fullTie_pos _).le
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (stepB_nonneg _) (fullTie_pos _).le)
  have hcur : (1/4:ℝ)*fullTie (m-1) ≤ stepA m*fullTie m := by
    calc
      _ = (1/2:ℝ)*((1/2:ℝ)*fullTie (m-1)) := by ring
      _ ≤ (1/2:ℝ)*fullTie m := mul_le_mul_of_nonneg_left hprev (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right (stepA_ge_half _ h1) (fullTie_pos _).le
  have hl : ((1/4:ℝ)+stepB m)*fullTie (m-1) ≤ fullTie (m+1) := by
    rw [add_mul,fullTie_step _ h1]
    exact add_le_add hcur le_rfl
  unfold memoryWeight
  apply (div_le_iff₀ (fullTie_pos _)).mpr
  calc
    _ ≤ (4/7:ℝ)*(((1/4:ℝ)+stepB m)*fullTie (m-1)) := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (fullTie_pos _).le
      linarith [stepB_le_third m]
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by norm_num)

noncomputable def normalizedError (f : ℕ → ℝ) (m : ℕ) : ℝ := f m/fullTie m

theorem normalizedError_delta (f : ℕ → ℝ) (m : ℕ) (hm : 0 < m) :
    normalizedError f (m+1)-normalizedError f m =
      -memoryWeight m*(normalizedError f m-normalizedError f (m-1))+
        (threeTerm f m/((m:ℝ)+1))/fullTie (m+1) := by
  let p := stepA m*fullTie m/fullTie (m+1)
  let q := memoryWeight m
  let z := normalizedError f
  let e := (threeTerm f m/((m:ℝ)+1))/fullTie (m+1)
  have hsum : p+q = 1 := by
    dsimp [p,q,memoryWeight]
    rw [← add_div, ← fullTie_step m hm, div_self (fullTie_pos _).ne']
  have hstep : z (m+1) = p*z m+q*z (m-1)+e := by
    dsimp only [z,p,q,e,memoryWeight,normalizedError]
    rw [threeTerm_div]
    have hn := (fullTie_pos (m+1)).ne'
    have hm' := (fullTie_pos m).ne'
    have hp := (fullTie_pos (m-1)).ne'
    field_simp
    ring
  change z (m+1)-z m = -q*(z m-z (m-1))+e
  rw [hstep,show p=1-q by linarith]
  ring

/-- The half-line recurrence has a unique second-order asymptotic among
sequences whose error is negligible compared to the full tied mass. -/
theorem threeTerm_error_control (f : ℕ → ℝ) (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (hzero : Tendsto (normalizedError f) atTop (𝓝 0))
    (hLower : ∀ᶠ m : ℕ in atTop, c/((m:ℝ)+1) ≤ fullTie (m+1))
    (hResid : ∀ᶠ m : ℕ in atTop, |threeTerm f m/((m:ℝ)+1)| ≤ C/((m:ℝ)+1)^4) :
    Tendsto (fun m : ℕ => ((m:ℝ)+1)^2*f m) atTop (𝓝 0) := by
  have hev := hLower.and (hResid.and (eventually_ge_atTop (2:ℕ)))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hev
  have hstep (m : ℕ) (hm : N ≤ m) :
      |normalizedError f (m+1)-normalizedError f m| ≤
        (4/7:ℝ)*|normalizedError f m-normalizedError f (m-1)|+
          (C/c)/((m:ℝ)+1)^3 := by
    obtain ⟨hl,hr,hm₂⟩ := hN m hm
    have hp : 0 < (m:ℝ)+1 := by positivity
    have hp' : 0 < c/((m:ℝ)+1) := div_pos hc hp
    have hdelta : |(threeTerm f m/((m:ℝ)+1))/fullTie (m+1)| ≤
        (C/c)/((m:ℝ)+1)^3 := by
      rw [abs_div,abs_of_pos (fullTie_pos _)]
      calc
        _ ≤ (C/((m:ℝ)+1)^4)/fullTie (m+1) :=
          div_le_div_of_nonneg_right hr (fullTie_pos _).le
        _ ≤ (C/((m:ℝ)+1)^4)/(c/((m:ℝ)+1)) :=
          div_le_div_of_nonneg_left (by positivity) hp' hl
        _ = _ := by field_simp <;> ring
    rw [normalizedError_delta f m (by omega)]
    refine (abs_add_le _ _).trans (add_le_add ?_ hdelta)
    rw [abs_mul,abs_neg,abs_of_nonneg (memoryWeight_nonneg m)]
    exact mul_le_mul_of_nonneg_right (memoryWeight_le m hm₂) (abs_nonneg _)
  obtain ⟨A,hA,hbound⟩ := stable_cubic_differences (normalizedError f) (C/c)
    (by positivity) N hstep hzero
  have hlim := fullTie_zero_limit.const_mul (4*A)
  rw [mul_zero] at hlim
  apply squeeze_zero_norm' _ hlim
  filter_upwards [eventually_ge_atTop (max (max N 16) 1)] with m hm
  have hm₁ : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hmR : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm₁
  have hmp : 0 < (m:ℝ) := by linarith
  have hnorm := hbound m (le_trans (le_max_left _ _) hm)
  unfold normalizedError at hnorm
  rw [abs_div,abs_of_pos (fullTie_pos _)] at hnorm
  have hf := (div_le_iff₀ (fullTie_pos m)).mp hnorm
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ ((m:ℝ)+1)^2*(A/(m:ℝ)^2*fullTie m) := mul_le_mul_of_nonneg_left hf (sq_nonneg _)
    _ ≤ (2*(m:ℝ))^2*(A/(m:ℝ)^2*fullTie m) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 2)
        (mul_nonneg (div_nonneg hA (sq_nonneg _)) (fullTie_pos m).le)
    _ = _ := by field_simp <;> ring

end AdjacentMoment


namespace AdjacentMoment

noncomputable def fittedA (r : ℕ) : ℝ :=
  if r = 0 then 4/9 else if r = 1 then -2/9 else 1/9

noncomputable def fittedB (r : ℕ) : ℝ :=
  if r = 1 then -17/81 else 10/81

noncomputable def fittedC (r : ℕ) : ℝ :=
  if r = 0 then 0 else if r = 1 then 1/27 else 8/27

def scaledN (i : ℕ) (x : ℝ) : ℝ := 3+(i:ℝ)*x

noncomputable def fittedAt (r i : ℕ) (x : ℝ) : ℝ :=
  let y := x/(scaledN i x)
  fittedA r*y + fittedB r*y^2 + fittedC r*y^3

noncomputable def centerPolynomial (x : ℝ) : ℝ := 1-2*x/9+2*x^2/81

noncomputable def forcingFactor (r : ℕ) (x : ℝ) : ℝ :=
  if r = 0 then -(5+x)/(3*scaledN 1 x)
  else if r = 1 then scaledN 1 x/(9*scaledN 2 x)
  else 4*scaledN 2 x*scaledN 1 x/(9*(scaledN 3 x)^2)

noncomputable def fittedResidual (r : ℕ) (x : ℝ) : ℝ :=
  fittedAt ((r+1)%3) (r+2) x -
    (2*scaledN r x+x)/(3*scaledN (r+1) x)*fittedAt r (r+1) x -
    scaledN r x/(3*scaledN (r+1) x)*fittedAt ((r+2)%3) r x -
    forcingFactor r x*(x/3)*centerPolynomial x

def residualDenom (r : ℕ) (x : ℝ) : ℝ :=
  (scaledN r x)^3*(scaledN (r+1) x)^4*(scaledN (r+2) x)^3

noncomputable def residualCoefficients (r : ℕ) : List ℝ :=
  if r = 0 then [-669,-1243,-865,-2387/9,-692/27,88/27,16/27]
  else if r = 1 then [-462,-1483,-5639/3,-10418/9,-2944/9,-215/9,-205/81,-172/27,-56/27,-16/81]
  else [51,470,5615/3,36938/9,143264/27,323120/81,40640/27,14848/243,-34816/243,-8192/243]

private def evaluateCoefficients (coeffs : List ℝ) (x : ℝ) : ℝ :=
  coeffs.foldr (fun a b => a+x*b) 0

private theorem eval_coeff_abs_le (coeffs : List ℝ) (x : ℝ) (hx : |x| ≤ 1) :
    |evaluateCoefficients coeffs x| ≤ (coeffs.map abs).sum := by
  induction coeffs with
  | nil => simp [evaluateCoefficients]
  | cons a coeffs ih =>
    simp only [evaluateCoefficients, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    simpa only [one_mul] using
      mul_le_mul hx ih (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)

private theorem coefficients_bound (r : ℕ) (hr : r < 3) :
    ((residualCoefficients r).map abs).sum ≤ 20000 := by
  interval_cases r <;> norm_num [residualCoefficients, abs_of_pos, abs_of_neg]

set_option maxHeartbeats 0 in
private theorem fittedResidual_factor (r : ℕ) (hr : r < 3) (x : ℝ) (hx : 0 ≤ x) :
    residualDenom r x * fittedResidual r x = x^4*evaluateCoefficients (residualCoefficients r) x := by
  have h1 : 3+x ≠ 0 := by positivity
  have h2 : 3+2*x ≠ 0 := by positivity
  have h3 : 3+3*x ≠ 0 := by positivity
  have h4 : 3+4*x ≠ 0 := by positivity
  interval_cases r <;>
    norm_num [fittedResidual, fittedAt, fittedA, fittedB, fittedC, scaledN,
      forcingFactor, centerPolynomial, residualDenom, evaluateCoefficients,
      residualCoefficients] <;>
    field_simp [h1,h2,h3,h4] <;> ring

theorem fittedResidual_error (r : ℕ) (hr : r < 3) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    |fittedResidual r x| ≤ 20000*x^4 := by
  have hR (i : ℕ) : 1 ≤ scaledN i x := by
    unfold scaledN
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hx]
  have hD : 1 ≤ residualDenom r x := by
    unfold residualDenom
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (hR _)) (one_le_pow₀ (hR _)))
      (one_le_pow₀ (hR _))
  have hxabs : |x| ≤ 1 := by rwa [abs_of_nonneg hx]
  have h := congrArg abs (fittedResidual_factor r hr x hx)
  rw [abs_mul,abs_mul,abs_of_nonneg (by linarith : 0 ≤ residualDenom r x),
    abs_of_nonneg (by positivity : 0 ≤ x^4)] at h
  calc
    _ = 1*|fittedResidual r x| := by ring
    _ ≤ (residualDenom r x)*|fittedResidual r x| :=
      mul_le_mul_of_nonneg_right hD (abs_nonneg _)
    _ = x^4 * |evaluateCoefficients (residualCoefficients r) x| := h
    _ ≤ x^4 * 20000 :=
      mul_le_mul_of_nonneg_left
        ((eval_coeff_abs_le _ _ hxabs).trans (coefficients_bound r hr)) (by positivity)
    _ = _ := by ring

end AdjacentMoment


namespace AdjacentMoment

private theorem tiedMass_next_equal (k : ℕ) :
    tiedMass (3*k+3) (k+1) = tiedMass (3*k+2) (k+1) := by
  have h := tiedMass_succ_n (3*k+2) (k+1)
  rw [show 3*k+2+1 = 3*k+3 by omega] at h
  push_cast at h
  apply (mul_left_cancel₀ (show 3*(k:ℝ)+3 ≠ 0 by positivity))
  linear_combination -h

theorem forcing_matches (k r : ℕ) (hk : 0 < k) (hr : r < 3) :
    threeTerm tieImbalance (3*k+r)/(((3*k+r:ℕ):ℝ)+1) =
      forcingFactor r (1/(k:ℝ))*tiedMass (3*k) k := by
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  have h0 : (k:ℝ) ≠ 0 := hkR.ne'
  have h1 : (k:ℝ)+1 ≠ 0 := by positivity
  have h2 : 3*(k:ℝ)+1 ≠ 0 := by positivity
  have h3 : 3*(k:ℝ)+2 ≠ 0 := by positivity
  have h4 : 3*(k:ℝ)+3 ≠ 0 := by positivity
  interval_cases r
  · rw [Nat.add_zero,threeTerm_imbalance_zero k hk,tiedMass_one_low]
    push_cast
    norm_num [forcingFactor,scaledN]
    field_simp <;> ring
  · rw [threeTerm_imbalance_one,tiedMass_two]
    push_cast
    norm_num [forcingFactor,scaledN]
    field_simp <;> ring
  · rw [threeTerm_imbalance_two,tiedMass_next_equal,tiedMass_two]
    push_cast
    norm_num [forcingFactor,scaledN]
    field_simp <;> ring

noncomputable def conjecturalFit (n : ℕ) : ℝ :=
  let y : ℝ := 1/((n:ℝ)+1)
  (3*Real.sqrt 3/(2*Real.pi))*
    (fittedA (n%3)*y+fittedB (n%3)*y^2+fittedC (n%3)*y^3)

private theorem fittedAt_matches (n k r i : ℕ) (hk : 0 < k)
    (hr : n%3 = r) (hn : (n:ℝ)+1 = 3*(k:ℝ)+(i:ℝ)) :
    conjecturalFit n = (3*Real.sqrt 3/(2*Real.pi)) * fittedAt r i (1/(k:ℝ)) := by
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  have hi : 0 < 3+(i:ℝ)*(1/(k:ℝ)) := by positivity
  have he : (1:ℝ)/((n:ℝ)+1)= (1/(k:ℝ))/(scaledN i (1/(k:ℝ))) := by
    rw [hn]
    unfold scaledN
    field_simp
  unfold conjecturalFit fittedAt
  rw [hr,← he]

end AdjacentMoment


namespace AdjacentMoment

private theorem reciprocal_scale (k i : ℕ) (hk : 0 < k) :
    scaledN i (1/(k:ℝ)) = (3*(k:ℝ)+(i:ℝ))/(k:ℝ) := by
  unfold scaledN
  have hp : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

theorem conjecturalFit_residual_normalized (k r : ℕ) (hk : 0 < k) (hr : r < 3) :
    let x := 1/(k:ℝ)
    let K := 3*Real.sqrt 3/(2*Real.pi)
    let m := 3*k+r
    threeTerm conjecturalFit m/((m:ℝ)+1) =
      K*(fittedResidual r x+forcingFactor r x*(x/3)*centerPolynomial x) := by
  let x := 1/(k:ℝ)
  let K := 3*Real.sqrt 3/(2*Real.pi)
  let m := 3*k+r
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  have hm : 0 < m := by dsimp [m]; omega
  have hcast : (m:ℝ) = 3*(k:ℝ)+(r:ℝ) := by dsimp [m]; push_cast; rfl
  have hplus : ((m+1:ℕ):ℝ)+1 = 3*(k:ℝ)+((r+2:ℕ):ℝ) := by push_cast; rw [hcast]; ring
  have hcur : (m:ℝ)+1 = 3*(k:ℝ)+((r+1:ℕ):ℝ) := by push_cast; rw [hcast]; ring
  have hprev : ((m-1:ℕ):ℝ)+1 = 3*(k:ℝ)+(r:ℝ) := by
    have hback : m-1+1 = m := by omega
    rw [← Nat.cast_add_one, hback, hcast]
  have hp : (m+1)%3 = (r+1)%3 := by dsimp [m]; omega
  have hc : m%3 = r := by dsimp [m]; omega
  have hm' : (m-1)%3 = (r+2)%3 := by dsimp [m] at hm ⊢; omega
  have hA : stepA m = (2*scaledN r x+x)/(3*scaledN (r+1) x) := by
    dsimp [x]
    rw [reciprocal_scale k r hk,reciprocal_scale k (r+1) hk]
    unfold stepA
    rw [hcast]
    push_cast
    have hden : 3*(k:ℝ)+(r:ℝ)+1 ≠ 0 := by positivity
    field_simp <;> ring
  have hB : stepB m = scaledN r x/(3*scaledN (r+1) x) := by
    dsimp [x]
    rw [reciprocal_scale k r hk,reciprocal_scale k (r+1) hk]
    unfold stepB
    rw [hcast]
    push_cast
    have hden : 3*(k:ℝ)+(r:ℝ)+1 ≠ 0 := by positivity
    field_simp <;> ring
  change threeTerm conjecturalFit m/((m:ℝ)+1) =
    K*(fittedResidual r x+forcingFactor r x*(x/3)*centerPolynomial x)
  rw [threeTerm_div,fittedAt_matches (m+1) k _ _ hk hp hplus,
    fittedAt_matches m k _ _ hk hc hcur, fittedAt_matches (m-1) k _ _ hk hm' hprev,hA,hB]
  dsimp only [fittedResidual,K,x]
  ring

theorem central_probability_error (k : ℕ) (hk : 5 ≤ k) :
    let K := 3*Real.sqrt 3/(2*Real.pi)
    let x := 1/(k:ℝ)
    |tiedMass (3*k) k-K*(x/3)*centerPolynomial x| ≤ (140*K/3)*x^4 := by
  let K := 3*Real.sqrt 3/(2*Real.pi)
  let x := 1/(k:ℝ)
  have hkR : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hx : 0 < x := by dsimp [x]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hnorm : centerPolynomial x = 1-2/(9*(k:ℝ))+2/(81*(k:ℝ)^2) := by
    dsimp [x,centerPolynomial]
    field_simp <;> ring
  have hf := center_exp_cubic_error k hk
  change |tiedMass (3*k) k-K*(x/3)*centerPolynomial x| ≤ (140*K/3)*x^4
  rw [central_mass_exp k (by omega),show (Real.sqrt 3/(2*Real.pi))/(k:ℝ) = K*(x/3) by
    dsimp [K,x]; ring, ← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ K*(x/3)),hnorm]
  calc
    _ ≤ K*(x/3)*(140/(k:ℝ)^3) := mul_le_mul_of_nonneg_left hf (by positivity)
    _ = _ := by dsimp [x]; field_simp <;> ring

end AdjacentMoment


namespace AdjacentMoment

private theorem forcingFactor_bounded (r : ℕ) (hr : r < 3) (x : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) : |forcingFactor r x| ≤ 1 := by
  interval_cases r
  · have hp : 0 < 3*(3+x) := by positivity
    norm_num [forcingFactor,scaledN]
    rw [abs_div,abs_of_neg (by linarith : -x + -5 < 0),abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr (by linarith)
  · have hp : 0 < 9*(3+2*x) := by positivity
    norm_num [forcingFactor,scaledN]
    rw [abs_div,abs_of_pos (by positivity : 0 < 3+x),abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr (by linarith)
  · have hp : 0 < 9*(3+3*x)^2 := by positivity
    have hL : 4*(3+2*x)*(3+x) ≤ 80 := by
      calc
        _ ≤ (4:ℝ)*5*4 := by gcongr <;> linarith
        _ = _ := by norm_num
    have hR : (81:ℝ) ≤ 9*(3+3*x)^2 := by nlinarith [sq_nonneg x]
    norm_num [forcingFactor,scaledN]
    rw [abs_div,abs_of_pos (by positivity : 0 < 4*(3+2*x)*(3+x)),abs_of_pos hp]
    apply (div_le_iff₀ hp).mpr
    linarith

theorem threeTerm_sub (f g : ℕ → ℝ) (m : ℕ) :
    threeTerm (fun n => f n-g n) m = threeTerm f m-threeTerm g m := by
  unfold threeTerm
  ring

theorem fitted_fourth_order_residue (k r : ℕ) (hk : 5 ≤ k) (hr : r < 3) :
    let m := 3*k+r
    let K := 3*Real.sqrt 3/(2*Real.pi)
    |threeTerm (fun n => tieImbalance n-conjecturalFit n) m/((m:ℝ)+1)| ≤
      (21000*K*6^4)/((m:ℝ)+1)^4 := by
  let x := 1/(k:ℝ)
  let m := 3*k+r
  let K := 3*Real.sqrt 3/(2*Real.pi)
  have hk' : 0 < k := by omega
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk'
  have hk1 : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk'
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx' : x ≤ 1 := by
    dsimp [x]
    exact (div_le_iff₀ hkR).mpr (by linarith)
  have ha := fittedResidual_error r hr x hx hx'
  have hb := central_probability_error k hk
  have hc := forcingFactor_bounded r hr x hx hx'
  have hD := forcing_matches k r hk' hr
  have hQ := conjecturalFit_residual_normalized k r hk' hr
  have hEq : threeTerm (fun n => tieImbalance n-conjecturalFit n) m/((m:ℝ)+1) =
      forcingFactor r x*(tiedMass (3*k) k-K*(x/3)*centerPolynomial x) -
        K*fittedResidual r x := by
    rw [threeTerm_sub,sub_div]
    change threeTerm tieImbalance (3*k+r)/((m:ℝ)+1) -
      threeTerm conjecturalFit (3*k+r)/((m:ℝ)+1) = _
    dsimp only [m,x,K]
    rw [hD,hQ]
    ring
  have hX : x ≤ 6/((m:ℝ)+1) := by
    have hp : 0 < (m:ℝ)+1 := by positivity
    have hrr : (r:ℝ) ≤ 2 := by exact_mod_cast (show r ≤ 2 by omega)
    dsimp [x]
    apply (div_le_div_iff₀ hkR hp).mpr
    dsimp [m]
    push_cast
    linarith
  change |threeTerm (fun n => tieImbalance n-conjecturalFit n) m/((m:ℝ)+1)| ≤
    (21000*K*6^4)/((m:ℝ)+1)^4
  rw [hEq]
  change |tiedMass (3*k) k-K*(x/3)*centerPolynomial x| ≤ (140*K/3)*x^4 at hb
  calc
    _ ≤ |forcingFactor r x*(tiedMass (3*k) k-K*(x/3)*centerPolynomial x)| +
      |K*fittedResidual r x| := abs_sub _ _
    _ ≤ (140*K/3)*x^4+K*(20000*x^4) := by
      rw [abs_mul,abs_mul,abs_of_nonneg hK]
      apply add_le_add _ (mul_le_mul_of_nonneg_left ha hK)
      calc
        _ ≤ 1*|tiedMass (3*k) k-K*(x/3)*centerPolynomial x| :=
          mul_le_mul_of_nonneg_right hc (abs_nonneg _)
        _ ≤ _ := by simpa only [one_mul] using hb
    _ ≤ (21000*K)*x^4 := by
      have hn : 0 ≤ K*x^4 := mul_nonneg hK (pow_nonneg hx 4)
      linarith
    _ ≤ (21000*K)*(6/((m:ℝ)+1))^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hX 4) (by positivity)
    _ = _ := by rw [div_pow, ← mul_div_assoc]

end AdjacentMoment


namespace AdjacentMoment

theorem sqrt_second_order_lower (u : ℝ) (hu : 0 ≤ u) (hu₁ : u ≤ 1) :
    1+u/2-u^2/2 ≤ Real.sqrt (1+u) := by
  have h2 : u^2 ≤ u := by
    have h := mul_le_mul_of_nonneg_left hu₁ hu
    nlinarith
  have h3 : 0 ≤ u^3 := by positivity
  have h4 : u^4 ≤ u^2 := by
    have h := mul_le_mul_of_nonneg_left (h2.trans hu₁) (sq_nonneg u)
    nlinarith
  apply Real.le_sqrt_of_sq_le
  nlinarith

theorem fullTie_coefficients_lower (x : ℝ) (hx : 2 ≤ x) :
    1-2/x^2 ≤
      ((2*x+1)/(3*(x+1)))*Real.sqrt (1+1/(x+1))+
        (x/(3*(x+1)))*Real.sqrt (1+2/x) := by
  let a := (2*x+1)/(3*(x+1))
  let b := x/(3*(x+1))
  let u := 1/(x+1)
  let v := 2/x
  have hp : 0 < x := by linarith
  have hp' : 0 < x+1 := by positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have huv : u ≤ v/2 := by
    dsimp [u,v]
    rw [show (2/x)/2 = 1/x by ring]
    exact div_le_div_of_nonneg_left zero_le_one hp (by linarith)
  have hu₁ : u ≤ 1 := by
    dsimp [u]
    apply (div_le_iff₀ hp').mpr
    linarith
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hv₁ : v ≤ 1 := by
    dsimp [v]
    apply (div_le_iff₀ hp).mpr
    linarith
  have ha₁ : a ≤ 1 := by
    dsimp [a]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hb₁ : b ≤ 1/3 := by
    dsimp [b]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hfirst : a*(1+u/2)+b*(1+v/2) = 1-1/(6*(x+1)^2) := by
    dsimp [a,b,u,v]
    field_simp <;> ring
  have hsimple : (x:ℝ)^2 ≤ (x+1)^2 := pow_le_pow_left₀ hp.le (by linarith) _
  have hδ : 1/(6*(x+1)^2) ≤ (1/6:ℝ)/x^2 := by
    rw [show (1:ℝ)/(6*(x+1)^2) = (1/6:ℝ)/(x+1)^2 by field_simp]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hsimple
  have hU : u^2 ≤ 1/x^2 := by
    have hu' : u ≤ 1/x := huv.trans_eq (by dsimp [v]; ring)
    simpa only [div_pow,one_pow] using pow_le_pow_left₀ hu hu' 2
  have hV : v^2 = 4/x^2 := by dsimp [v]; rw [div_pow]; norm_num
  have hE1 : a*u^2/2 ≤ (1/2:ℝ)/x^2 := by
    calc
      _ ≤ 1*(1/x^2)/2 := by gcongr
      _ = _ := by ring
  have hE2 : b*v^2/2 ≤ (2/3:ℝ)/x^2 := by
    rw [hV]
    calc
      _ ≤ (1/3:ℝ)*(4/x^2)/2 := by gcongr
      _ = _ := by ring
  change 1-2/x^2 ≤ a*Real.sqrt (1+u)+b*Real.sqrt (1+v)
  have hE : 1-2/x^2 ≤ a*(1+u/2-u^2/2)+b*(1+v/2-v^2/2) := by
    have hh : a*(1+u/2-u^2/2)+b*(1+v/2-v^2/2) =
      (1-1/(6*(x+1)^2))-a*u^2/2-b*v^2/2 := by rw [← hfirst]; ring
    rw [hh]
    have hz : 0 ≤ (1:ℝ)/x^2 := by positivity
    simp only [div_eq_mul_inv] at *
    linarith
  exact hE.trans (add_le_add (mul_le_mul_of_nonneg_left (sqrt_second_order_lower u hu hu₁) ha)
    (mul_le_mul_of_nonneg_left (sqrt_second_order_lower v hv hv₁) hb))

noncomputable def lowerEnvelope (x : ℝ) : ℝ := 1/2+2/(x+1)

theorem lowerEnvelope_step (x : ℝ) (hx : 16 ≤ x) :
    lowerEnvelope (x+1) ≤ (1-2/x^2)*lowerEnvelope x := by
  have hpos : 0 < x := by linarith
  have hpos' : 0 < x+1 := by positivity
  have hpos'' : 0 < x+2 := by positivity
  unfold lowerEnvelope
  rw [show x+1+1 = x+2 by ring]
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ x-16 by linarith) (show 0 ≤ x+9 by positivity)]

end AdjacentMoment


namespace AdjacentMoment

noncomputable def normalizedStepA (n : ℕ) : ℝ :=
  stepA n*Real.sqrt (1+1/((n:ℝ)+1))

noncomputable def normalizedStepB (n : ℕ) : ℝ :=
  stepB n*Real.sqrt (1+2/(n:ℝ))

theorem normalizedFullTie_step (n : ℕ) (hn : 0 < n) :
    normalizedFullTie (n+1) =
      normalizedStepA n*normalizedFullTie n+normalizedStepB n*normalizedFullTie (n-1) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht : (((n-1:ℕ):ℝ)+1) = (n:ℝ) := by
    rw [← Nat.cast_add_one,Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have ha : Real.sqrt (1+1/((n:ℝ)+1))*Real.sqrt ((n:ℝ)+1) = Real.sqrt ((n:ℝ)+2) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp <;> ring
  have hb : Real.sqrt (1+2/(n:ℝ))*Real.sqrt (n:ℝ) = Real.sqrt ((n:ℝ)+2) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp <;> ring
  unfold normalizedFullTie normalizedStepA normalizedStepB
  rw [ht,fullTie_step n hn]
  push_cast
  rw [show (n:ℝ)+1+1 = (n:ℝ)+2 by ring]
  calc
    _ = stepA n*(Real.sqrt ((n:ℝ)+2))*fullTie n+
        stepB n*(Real.sqrt ((n:ℝ)+2))*fullTie (n-1) := by ring
    _ = _ := by nth_rw 1 [← ha]; nth_rw 1 [← hb]; ring

private theorem lowerEnvelope_antitone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    lowerEnvelope y ≤ lowerEnvelope x := by
  unfold lowerEnvelope
  gcongr

theorem fullTie_sqrt_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 16 ≤ n →
      c / Real.sqrt ((n:ℝ)+1) ≤ fullTie n := by
  let C := min (normalizedFullTie 16) (normalizedFullTie 17)
  have hnormPos (n : ℕ) : 0 < normalizedFullTie n :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (fullTie_pos n)
  have hC : 0 < C := lt_min (hnormPos 16) (hnormPos 17)
  have hEn (n : ℕ) : 0 ≤ lowerEnvelope (n:ℝ) := by unfold lowerEnvelope; positivity
  have hl : ∀ j : ℕ, C*lowerEnvelope ((16+j:ℕ):ℝ) ≤ normalizedFullTie (16+j) := by
    intro j
    induction j using Nat.twoStepInduction with
    | zero =>
      change C*lowerEnvelope (16:ℝ) ≤ normalizedFullTie 16
      calc
        _ ≤ C*1 := mul_le_mul_of_nonneg_left (by norm_num [lowerEnvelope]) hC.le
        _ ≤ _ := by simpa [C] using min_le_left (normalizedFullTie 16) (normalizedFullTie 17)
    | one =>
      change C*lowerEnvelope (17:ℝ) ≤ normalizedFullTie 17
      calc
        _ ≤ C*1 := mul_le_mul_of_nonneg_left (by norm_num [lowerEnvelope]) hC.le
        _ ≤ _ := by simpa [C] using min_le_right (normalizedFullTie 16) (normalizedFullTie 17)
    | more j ih₀ ih₁ =>
      let n := 16+j+1
      have hn : 0 < n := by dsimp [n]; omega
      have hn₁ : 16 ≤ n := by dsimp [n]; omega
      have hnR : (16:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn₁
      have hback : 16+j=n-1 := by dsimp [n]
      change C*lowerEnvelope (n:ℝ) ≤ normalizedFullTie n at ih₁
      rw [hback] at ih₀
      have hEn' : C*lowerEnvelope (n:ℝ) ≤ normalizedFullTie (n-1) := by
        exact (mul_le_mul_of_nonneg_left
          (lowerEnvelope_antitone (by positivity) (by exact_mod_cast Nat.sub_le n 1)) hC.le).trans ih₀
      let a := normalizedStepA n
      let b := normalizedStepB n
      have ha : 0 ≤ a := by unfold a normalizedStepA stepA; positivity
      have hb : 0 ≤ b := by unfold b normalizedStepB stepB; positivity
      have hcoef : 1-2/(n:ℝ)^2 ≤ a+b := by
        exact fullTie_coefficients_lower (n:ℝ) (by linarith)
      change C*lowerEnvelope ((n+1:ℕ):ℝ) ≤ normalizedFullTie (n+1)
      push_cast
      rw [normalizedFullTie_step n hn]
      calc
        _ ≤ C*((1-2/(n:ℝ)^2)*lowerEnvelope (n:ℝ)) :=
          mul_le_mul_of_nonneg_left (lowerEnvelope_step (n:ℝ) hnR) hC.le
        _ ≤ C*((a+b)*lowerEnvelope (n:ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef (hEn n)) hC.le
        _ = a*(C*lowerEnvelope (n:ℝ))+b*(C*lowerEnvelope (n:ℝ)) := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left ih₁ ha) (mul_le_mul_of_nonneg_left hEn' hb)
  refine ⟨C/2,by positivity,?_⟩
  intro n hn
  have h := hl (n-16)
  rw [Nat.add_sub_of_le hn] at h
  apply (div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr
  rw [mul_comm]
  change C/2 ≤ normalizedFullTie n
  calc
    _ = C*(1/2) := by ring
    _ ≤ C*lowerEnvelope (n:ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      unfold lowerEnvelope
      linarith [show 0 ≤ 2/((n:ℝ)+1) by positivity]
    _ ≤ _ := h

end AdjacentMoment


namespace AdjacentMoment

def tieReflection (n i : ℕ) : ℕ := 2*tieCutoff n-1-i

noncomputable def tieReflectionCenter (n : ℕ) : ℝ := (tieCutoff n : ℝ)-1/2

theorem reflectionCenter_bound (n : ℕ) :
    |(n:ℝ)-3*tieReflectionCenter n| ≤ 3/2 := by
  have h₁ : n ≤ 3*tieCutoff n := by unfold tieCutoff; omega
  have h₂ : 3*tieCutoff n ≤ n+2 := by unfold tieCutoff; omega
  have h₁' : (n:ℝ) ≤ 3*(tieCutoff n:ℝ) := by exact_mod_cast h₁
  have h₂' : 3*(tieCutoff n:ℝ) ≤ (n:ℝ)+2 := by exact_mod_cast h₂
  rw [abs_le]
  unfold tieReflectionCenter
  constructor <;> linarith

theorem tieReflection_window (n i : ℕ) (s : ℝ) (hn : 24 ≤ n) (hs : s ≤ (n:ℝ)/12)
    (hi : |(i:ℝ)-tieReflectionCenter n| ≤ s) :
    let j := tieReflection n i
    (0 < i ∧ 2*i < n) ∧ (0 < j ∧ 2*j < n) ∧
      (j:ℝ)-tieReflectionCenter n = -((i:ℝ)-tieReflectionCenter n) ∧
      (i < tieCutoff n ↔ tieCutoff n ≤ j) ∧ tieReflection n j = i := by
  let c := tieReflectionCenter n
  let J := tieCutoff n
  let j := tieReflection n i
  have hN : (24:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have h0 : (n:ℝ)-3*c ≤ 3/2 ∧ -(3/2:ℝ) ≤ (n:ℝ)-3*c := by
    have hb := abs_le.mp (reflectionCenter_bound n)
    exact ⟨hb.2,hb.1⟩
  change |(i:ℝ)-c| ≤ s at hi
  have hib := abs_le.mp hi
  have hc : c = (J:ℝ)-1/2 := rfl
  have h00 : (1:ℝ) ≤ 2*(J:ℝ) := by linarith [h0.1]
  have h01 : (i:ℝ) ≤ 2*(J:ℝ)-1 := by linarith [h0.1,hib.2]
  have hh : i+1 ≤ 2*J := by
    have h' : (i:ℝ)+1 ≤ 2*(J:ℝ) := by linarith
    exact_mod_cast h'
  have hcast : (j:ℝ) = 2*c-(i:ℝ) := by
    change ((2*J-1-i:ℕ):ℝ) = _
    rw [Nat.cast_sub (by omega : i ≤ 2*J-1),Nat.cast_sub (by omega : 1 ≤ 2*J)]
    push_cast
    rw [hc]
    ring
  have hpair : i+j = 2*J-1 := by dsimp [j,tieReflection,J] at hh ⊢; omega
  have hfirst : (0 < i ∧ 2*i < n) := by
    have hip : (0:ℝ) < (i:ℝ) := by linarith [h0.1,hib.1]
    have hit : 2*(i:ℝ) < (n:ℝ) := by linarith [h0.2,hib.2]
    exact ⟨by exact_mod_cast hip,by exact_mod_cast hit⟩
  have hsecond : (0 < j ∧ 2*j < n) := by
    have hjp : (0:ℝ) < (j:ℝ) := by rw [hcast]; linarith [h0.1,hib.2]
    have hjt : 2*(j:ℝ) < (n:ℝ) := by rw [hcast]; linarith [h0.2,hib.1]
    exact ⟨by exact_mod_cast hjp,by exact_mod_cast hjt⟩
  change _ ∧ _ ∧ (j:ℝ)-c = -((i:ℝ)-c) ∧ (i<J ↔ J≤j) ∧ tieReflection n j=i
  refine ⟨hfirst,hsecond,by rw [hcast]; ring,by omega,?_⟩
  change 2*J-1-j = i
  omega

end AdjacentMoment


namespace AdjacentMoment

theorem log_factorial_stirling (n : ℕ) (hn : 0 < n) :
    Real.log (n ! : ℝ) =
      Real.log (stirlingSeq n) + ((n:ℝ)+1/2)*Real.log (n:ℝ) - (n:ℝ) + Real.log 2/2 := by
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Stirling.log_stirlingSeq_formula, Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hpos.ne',
    Real.log_div hpos.ne' (Real.exp_pos 1).ne', Real.log_exp]
  ring

noncomputable def centeredLogStirling (n i : ℕ) : ℝ :=
  Real.log (stirlingSeq n)-2*Real.log (stirlingSeq i)-Real.log (stirlingSeq (n-2*i)) +
    (3/2:ℝ)*Real.log 3-Real.log 2-Real.log (n:ℝ)

noncomputable def hEntropy (x : ℝ) : ℝ := (1+x)*Real.log (1+x)

theorem tiedMass_log_exact (n i : ℕ) (hi : 0 < i) (hz : 2*i < n) :
    let x := ((n:ℝ)-3*(i:ℝ))/(n:ℝ)
    Real.log (tiedMass n i) =
      centeredLogStirling n i - (n:ℝ)/3*(2*hEntropy (-x)+hEntropy (2*x)) -
        (1/2:ℝ)*(2*Real.log (1-x)+Real.log (1+2*x)) := by
  let z := n-2*i
  let x := ((n:ℝ)-3*(i:ℝ))/(n:ℝ)
  have hn : 0 < n := by omega
  have zn : 0 < z := by dsimp [z]; omega
  have npos : 0 < (n:ℝ) := by exact_mod_cast hn
  have ipos : 0 < (i:ℝ) := by exact_mod_cast hi
  have zpos : 0 < (z:ℝ) := by exact_mod_cast zn
  have zh : (z:ℝ) = (n:ℝ)-2*(i:ℝ) := by
    dsimp [z]
    rw [Nat.cast_sub hz.le]
    push_cast
    rfl
  have hx₁ : (i:ℝ) = ((n:ℝ)/3)*(1-x) := by
    dsimp [x]
    field_simp
    ring
  have hx₂ : (z:ℝ) = ((n:ℝ)/3)*(1+2*x) := by
    rw [zh]
    dsimp [x]
    field_simp
    ring
  have h₁ : 1-x ≠ 0 := by
    intro h
    rw [hx₁,h,mul_zero] at ipos
    exact (lt_irrefl _ ipos)
  have h₂ : 1+2*x ≠ 0 := by
    intro h
    rw [hx₂,h,mul_zero] at zpos
    exact (lt_irrefl _ zpos)
  have hlog₁ : Real.log (i:ℝ) = Real.log (n:ℝ)-Real.log 3 + Real.log (1-x) := by
    nth_rw 1 [hx₁]
    rw [Real.log_mul (by positivity) h₁, Real.log_div npos.ne' (by norm_num)]
  have hlog₂ : Real.log (z:ℝ) = Real.log (n:ℝ)-Real.log 3 + Real.log (1+2*x) := by
    nth_rw 1 [hx₂]
    rw [Real.log_mul (by positivity) h₂, Real.log_div npos.ne' (by norm_num)]
  have hpin : (3:ℝ)^n ≠ 0 := by positivity
  have hfi : (i ! : ℝ) ≠ 0 := by positivity
  have hfz : (z ! : ℝ) ≠ 0 := by positivity
  have hfn : (n ! : ℝ) ≠ 0 := by positivity
  change Real.log (tiedMass n i) =
    centeredLogStirling n i - (n:ℝ)/3*(2*hEntropy (-x)+hEntropy (2*x)) -
      (1/2:ℝ)*(2*Real.log (1-x)+Real.log (1+2*x))
  rw [tiedMass_factorial n i hz.le]
  change Real.log ((n ! : ℝ)/(3^n*(i ! : ℝ)^2*(z ! : ℝ))) = _
  rw [Real.log_div hfn (mul_ne_zero (mul_ne_zero hpin (pow_ne_zero _ hfi)) hfz),
    Real.log_mul (mul_ne_zero hpin (pow_ne_zero _ hfi)) hfz,
    Real.log_mul hpin (pow_ne_zero _ hfi)]
  simp only [Real.log_pow]
  rw [log_factorial_stirling n hn,log_factorial_stirling i hi,log_factorial_stirling z zn,
    hlog₁,hlog₂]
  unfold centeredLogStirling hEntropy
  simp only [← sub_eq_add_neg]
  have hsum : (n:ℝ) = 2*(i:ℝ)+(z:ℝ) := by linarith
  have ha : 2*(i:ℝ) = (n:ℝ)/3*(2*(1-x)) := by
    nth_rw 1 [hx₁]
    ring
  have hb : (z:ℝ) = (n:ℝ)/3*(1+2*x) := hx₂
  change _ = Real.log (stirlingSeq n)-2*Real.log (stirlingSeq i)-Real.log (stirlingSeq z) +
    (3/2:ℝ)*Real.log 3-Real.log 2-Real.log (n:ℝ) -
      (n:ℝ)/3*(2*((1-x)*Real.log (1-x))+(1+2*x)*Real.log (1+2*x)) -
      (1/2:ℝ)*(2*Real.log (1-x)+Real.log (1+2*x))
  linear_combination
    (Real.log (n:ℝ)-Real.log 3-1)*hsum +
      (-Real.log (1-x))*ha + (-Real.log (1+2*x))*hb

end AdjacentMoment


namespace AdjacentMoment

theorem abs_log_one_plus_small (x : ℝ) (hx : |x| ≤ 1/2) : |Real.log (1+x)| ≤ 2*|x| := by
  have hsmall : |-x| < 1 := by rw [abs_neg]; linarith
  have ht := Real.abs_log_sub_add_sum_range_le hsmall 1
  norm_num [Finset.sum_range_succ,abs_neg,sub_neg_eq_add] at ht
  have hden : 0 < 1-|x| := by linarith
  have hdiv : |x|^2/(1-|x|) ≤ |x| := by
    apply (div_le_iff₀ hden).mpr
    have hprod := mul_le_mul_of_nonneg_left hx (abs_nonneg x)
    nlinarith
  have hh : |(-x)+Real.log (1+x)| ≤ |x| := ht.trans (by simpa only [sq_abs] using hdiv)
  calc
    _ = |((-x)+Real.log (1+x))+x| := by ring_nf
    _ ≤ |(-x)+Real.log (1+x)|+|x| := abs_add_le _ _
    _ ≤ _ := by linarith

theorem entropy_total_bound (x : ℝ) (hx : |x| ≤ 1/4) :
    |2*hEntropy (-x)+hEntropy (2*x)-3*x^2| ≤ 40*|x|^3 := by
  let e (t : ℝ) := hEntropy t-t-t^2/2
  have hneg : |-x| ≤ 1/2 := by rw [abs_neg]; linarith
  have hpos : |2*x| ≤ 1/2 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  have hA : |e (-x)| ≤ 4*|x|^3 := by
    simpa only [hEntropy,e,abs_neg] using entropy_summand_bound (-x) hneg
  have hB : |e (2*x)| ≤ 32*|x|^3 := by
    have h := entropy_summand_bound (2*x) hpos
    change |e (2*x)| ≤ _ at h
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_pow] at h
    linarith
  rw [show 2*hEntropy (-x)+hEntropy (2*x)-3*x^2 = 2*e (-x)+e (2*x) by dsimp [e]; ring]
  calc
    _ ≤ |2*e (-x)|+|e (2*x)| := abs_add_le _ _
    _ = 2*|e (-x)|+|e (2*x)| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    _ ≤ _ := by linarith

theorem logarithmic_prefactor_bound (x : ℝ) (hx : |x| ≤ 1/4) :
    |2*Real.log (1-x)+Real.log (1+2*x)| ≤ 8*|x| := by
  have hneg : |-x| ≤ 1/2 := by rw [abs_neg]; linarith
  have hpos : |2*x| ≤ 1/2 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  have hn := abs_log_one_plus_small (-x) hneg
  rw [abs_neg,← sub_eq_add_neg] at hn
  have hp := abs_log_one_plus_small (2*x) hpos
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hp
  calc
    _ ≤ |2*Real.log (1-x)|+|Real.log (1+2*x)| := abs_add_le _ _
    _ = 2*|Real.log (1-x)|+|Real.log (1+2*x)| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    _ ≤ _ := by linarith

theorem stirling_log_small (n : ℕ) (hn : 0 < n) :
    |Real.log (stirlingSeq n)-Real.log (Real.sqrt Real.pi)| ≤ 2/(n:ℝ) := by
  have h₀ : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have he := stirling_cube_abs n hn
  have hpow : (n:ℝ) ≤ (n:ℝ)^3 := by
    have ha := mul_le_mul_of_nonneg_left h₀ hp.le
    have hb := mul_le_mul_of_nonneg_right h₀ (sq_nonneg (n:ℝ))
    nlinarith
  calc
    _ = |(Real.log (stirlingSeq n)-Real.log (Real.sqrt Real.pi)-1/(12*(n:ℝ)))+
        1/(12*(n:ℝ))| := by ring_nf
    _ ≤ |Real.log (stirlingSeq n)-Real.log (Real.sqrt Real.pi)-1/(12*(n:ℝ))|+
      |1/(12*(n:ℝ))| := abs_add_le _ _
    _ ≤ 1/(n:ℝ)^3+1/(12*(n:ℝ)) := by
      rw [abs_of_nonneg (by positivity : 0 ≤ 1/(12*(n:ℝ)))]
      exact add_le_add he le_rfl
    _ ≤ 1/(n:ℝ)+1/(12*(n:ℝ)) :=
      add_le_add (div_le_div_of_nonneg_left zero_le_one hp hpow) le_rfl
    _ ≤ _ := by
      have h : (1:ℝ)/(12*(n:ℝ)) = (1/12:ℝ)/(n:ℝ) := by ring
      rw [h,← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) hp.le

noncomputable def logTieBaseline (n : ℕ) : ℝ :=
  (3/2:ℝ)*Real.log 3-Real.log 2-Real.log (n:ℝ)-2*Real.log (Real.sqrt Real.pi)

theorem tiedMass_uniform_log_bound (n i : ℕ) (hi : 0 < i) (hz : 2*i < n)
    (hx : |((n:ℝ)-3*(i:ℝ))/(n:ℝ)| ≤ 1/4) :
    let x := ((n:ℝ)-3*(i:ℝ))/(n:ℝ)
    |Real.log (tiedMass n i)-logTieBaseline n+(n:ℝ)*x^2| ≤
      38/(n:ℝ)+14*(n:ℝ)*|x|^3+4*|x| := by
  let x : ℝ := ((n:ℝ)-3*(i:ℝ))/(n:ℝ)
  let z := n-2*i
  let E (j : ℕ) := Real.log (stirlingSeq j)-Real.log (Real.sqrt Real.pi)
  have hn : 0 < n := by omega
  have hzn : 0 < z := by dsimp [z]; omega
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hdiff : (z:ℝ) = (n:ℝ)-2*(i:ℝ) := by
    dsimp [z]
    rw [Nat.cast_sub hz.le]
    push_cast
    rfl
  have hp₆ : 0 < (n:ℝ)/6 := by positivity
  have hx₁ : (i:ℝ) = ((n:ℝ)/3)*(1-x) := by dsimp [x]; field_simp <;> ring
  have hx₂ : (z:ℝ) = ((n:ℝ)/3)*(1+2*x) := by rw [hdiff]; dsimp [x]; field_simp <;> ring
  change |x| ≤ 1/4 at hx
  obtain ⟨hxl,hxr⟩ := abs_le.mp hx
  have hi₆ : (n:ℝ)/6 ≤ (i:ℝ) := by
    rw [hx₁]
    have h := mul_le_mul_of_nonneg_left (show (1/2:ℝ) ≤ 1-x by linarith)
      (show 0 ≤ (n:ℝ)/3 by positivity)
    linarith
  have hz₆ : (n:ℝ)/6 ≤ (z:ℝ) := by
    rw [hx₂]
    have h := mul_le_mul_of_nonneg_left (show (1/2:ℝ) ≤ 1+2*x by linarith)
      (show 0 ≤ (n:ℝ)/3 by positivity)
    linarith
  have hae : centeredLogStirling n i-logTieBaseline n = E n-2*E i-E z := by
    dsimp [centeredLogStirling,logTieBaseline,E,z]
    ring
  have hae' : |centeredLogStirling n i-logTieBaseline n| ≤ 38/(n:ℝ) := by
    rw [hae]
    have M : |E n-2*E i-E z| ≤ |E n| + 2*|E i| + |E z| := by
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      have h := abs_sub (E n) (2*E i)
      rwa [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    have hN := stirling_log_small n hn
    have hI := (stirling_log_small i hi).trans (div_le_div_of_nonneg_left (by norm_num) hp₆ hi₆)
    have hZ := (stirling_log_small z hzn).trans (div_le_div_of_nonneg_left (by norm_num) hp₆ hz₆)
    calc
      _ ≤ 2/(n:ℝ)+2*(2/((n:ℝ)/6))+2/((n:ℝ)/6) :=
        M.trans (add_le_add (add_le_add hN (mul_le_mul_of_nonneg_left hI (by norm_num))) hZ)
      _ = _ := by ring
  have ht := tiedMass_log_exact n i hi hz
  change Real.log (tiedMass n i) = _ at ht
  let a := centeredLogStirling n i-logTieBaseline n
  let b := 2*hEntropy (-x)+hEntropy (2*x)-3*x^2
  let c := 2*Real.log (1-x)+Real.log (1+2*x)
  change |Real.log (tiedMass n i)-logTieBaseline n+(n:ℝ)*x^2| ≤ _
  rw [show Real.log (tiedMass n i)-logTieBaseline n+(n:ℝ)*x^2 =
    a-(n:ℝ)/3*b-(1/2:ℝ)*c by rw [ht]; dsimp [a,b,c,x]; ring]
  have hA : |a| ≤ 38/(n:ℝ) := hae'
  have hB : |b| ≤ 40*|x|^3 := entropy_total_bound x hx
  have hC : |c| ≤ 8*|x| := logarithmic_prefactor_bound x hx
  calc
    _ ≤ |a|+|(n:ℝ)/3*b|+|(1/2:ℝ)*c| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ = |a|+(n:ℝ)/3*|b|+(1/2:ℝ)*|c| := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)/3),
        abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    _ ≤ 38/(n:ℝ)+(n:ℝ)/3*(40*|x|^3)+(1/2:ℝ)*(8*|x|) :=
      add_le_add
        (add_le_add hA (mul_le_mul_of_nonneg_left hB (by positivity)))
        (mul_le_mul_of_nonneg_left hC (by norm_num))
    _ ≤ _ := by
      have hnonneg : 0 ≤ (n:ℝ)*|x|^3 := by positivity
      linarith

end AdjacentMoment


open Finset
open scoped BigOperators Nat

namespace AdjacentMoment

abbrev Counts := Fin 3 → ℕ

noncomputable def arrangements (n : ℕ) : Finset Counts :=
  piAntidiag (Finset.univ : Finset (Fin 3)) n

theorem mem_arrangements (n : ℕ) (f : Counts) :
    f ∈ arrangements n ↔ (∑ i, f i) = n := by
  simp [arrangements]

def multinomialWeight (f : Counts) : ℝ :=
  (Nat.multinomial Finset.univ f : ℝ)

theorem total_weight (n : ℕ) : ∑ f ∈ arrangements n, multinomialWeight f = (3 : ℝ)^n := by
  have h := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin 3)) (fun _ => (1 : ℝ)) n
  simpa [arrangements,multinomialWeight] using h.symm

def increment (f : Counts) (i : Fin 3) : Counts :=
  Function.update f i (f i+1)

def decrement (f : Counts) (i : Fin 3) : Counts :=
  Function.update f i (f i-1)

theorem sum_increment (f : Counts) (i : Fin 3) :
    (∑ j, increment f i j) = (∑ j, f j) + 1 := by
  fin_cases i <;> simp [Fin.sum_univ_three, increment, Function.update_apply] <;> omega

theorem sum_decrement (f : Counts) (i : Fin 3) (h : 0 < f i) :
    (∑ j, decrement f i j) + 1 = ∑ j, f j := by
  fin_cases i <;> simp [Fin.sum_univ_three, decrement, Function.update_apply] at h ⊢ <;> omega

theorem increment_decrement (f : Counts) (i : Fin 3) (h : 0 < f i) :
    increment (decrement f i) i = f := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [increment,decrement, Nat.sub_add_cancel (Nat.succ_le_of_lt h)]
  · simp [increment,decrement, Function.update_of_ne hj]

theorem decrement_increment (f : Counts) (i : Fin 3) :
    decrement (increment f i) i = f := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [increment,decrement]
  · simp [increment,decrement, Function.update_of_ne hj]

theorem factorial_product_increment (f : Counts) (i : Fin 3) :
    (∏ j, ((increment f i j)! : ℝ)) = ((f i : ℝ)+1) * ∏ j, ((f j)! : ℝ) := by
  fin_cases i <;> simp [increment, Function.update_apply, Fin.prod_univ_three,
    Nat.factorial_succ] <;> ring

theorem weighted_increment (n : ℕ) (f : Counts) (hf : f ∈ arrangements n) (i : Fin 3) :
    multinomialWeight (increment f i) * ((increment f i i : ℕ) : ℝ) =
      ((n : ℝ)+1) * multinomialWeight f := by
  let D := ∏ j, ((f j)! : ℝ)
  have hD : 0 < D := Finset.prod_pos fun j _ => by positivity
  have hn := (mem_arrangements n f).1 hf
  have hfi : ∑ j, increment f i j = n+1 := (sum_increment f i).trans (congrArg (· + 1) hn)
  have hbase : D * multinomialWeight f = (n ! : ℕ) := by
    unfold D multinomialWeight
    exact_mod_cast ((Nat.multinomial_spec Finset.univ f).trans (congrArg Nat.factorial hn))
  have hinc : (∏ j, ((increment f i j)! : ℝ)) * multinomialWeight (increment f i) = ((n+1)! : ℕ) := by
    unfold multinomialWeight
    exact_mod_cast ((Nat.multinomial_spec Finset.univ (increment f i)).trans (congrArg Nat.factorial hfi))
  apply mul_left_cancel₀ hD.ne'
  calc
    _ = (∏ j, ((increment f i j)! : ℝ)) * multinomialWeight (increment f i) := by
      rw [factorial_product_increment]
      simp only [increment, Function.update_self, Nat.cast_add, Nat.cast_one]
      dsimp [D]
      ring
    _ = _ := by
      rw [hinc, Nat.factorial_succ]
      push_cast
      rw [show D * (((n : ℝ)+1) * multinomialWeight f) =
        ((n : ℝ)+1) * (D * multinomialWeight f) by ring, hbase]

/-- Remove one distinguished ball from bin i in a weighted expectation. -/
theorem sum_weighted_increment (n : ℕ) (i : Fin 3) (F : Counts → ℝ) :
    (∑ g ∈ arrangements (n+1), multinomialWeight g * (g i : ℝ) * F g) =
      ((n : ℝ)+1) * ∑ f ∈ arrangements n, multinomialWeight f * F (increment f i) := by
  classical
  calc
    _ = ∑ g ∈ (arrangements (n+1)).filter (fun g => 0 < g i),
          multinomialWeight g * (g i : ℝ) * F g := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro g _
      by_cases h : 0 < g i
      · rw [if_pos h]
      · rw [if_neg h, show g i = 0 by omega]
        simp
    _ = _ := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun f _ => increment f i) ?_ ?_ ?_ ?_
      · intro f hf
        apply Finset.mem_filter.mpr
        exact ⟨(mem_arrangements _ _).2 (by rw [sum_increment, (mem_arrangements _ _).1 hf]),
          by simp [increment]⟩
      · intro f hf g hg he
        have hd := congrArg (fun e => decrement e i) he
        simpa only [decrement_increment] using hd
      · intro g hg
        obtain ⟨hg₁,hg₂⟩ := Finset.mem_filter.mp hg
        refine ⟨decrement g i, (mem_arrangements _ _).2 ?_, increment_decrement g i hg₂⟩
        have h := sum_decrement g i hg₂
        rw [(mem_arrangements _ _).1 hg₁] at h
        omega
      · intro f hf
        rw [weighted_increment n f hf i]
        ring

end AdjacentMoment


namespace AdjacentMoment

noncomputable def weightedSum (n : ℕ) (F : Counts → ℝ) : ℝ :=
  ∑ f ∈ arrangements n, multinomialWeight f * F f

theorem weightedSum_add (n : ℕ) (F G : Counts → ℝ) :
    weightedSum n (fun f => F f + G f) = weightedSum n F + weightedSum n G := by
  simp only [weightedSum, mul_add, Finset.sum_add_distrib]

theorem weightedSum_sub (n : ℕ) (F G : Counts → ℝ) :
    weightedSum n (fun f => F f - G f) = weightedSum n F - weightedSum n G := by
  simp only [weightedSum, mul_sub, Finset.sum_sub_distrib]

theorem weightedSum_congr (n : ℕ) {F G : Counts → ℝ}
    (h : ∀ f ∈ arrangements n, F f = G f) : weightedSum n F = weightedSum n G := by
  unfold weightedSum
  exact Finset.sum_congr rfl fun f hf => congrArg (multinomialWeight f * ·) (h f hf)

theorem weightedSum_shift (n : ℕ) (i : Fin 3) (F : Counts → ℝ) :
    weightedSum (n+1) (fun f => (f i : ℝ) * F f) =
      ((n : ℝ)+1) * weightedSum n (fun f => F (increment f i)) := by
  simpa only [weightedSum, mul_assoc] using sum_weighted_increment n i F

theorem weightedSum_count_equal (n : ℕ) (i j : Fin 3) :
    weightedSum n (fun f => (f i : ℝ)) = weightedSum n (fun f => (f j : ℝ)) := by
  cases n with
  | zero =>
    apply weightedSum_congr
    intro f hf
    have h := (mem_arrangements 0 f).mp hf
    have hz (a : Fin 3) : f a = 0 := Nat.eq_zero_of_le_zero (calc
      f a ≤ ∑ b, f b := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      _ = 0 := h)
    simp only [hz]
  | succ n =>
    simpa only [mul_one] using
      (weightedSum_shift n i (fun _ => 1)).trans (weightedSum_shift n j (fun _ => 1)).symm

theorem weightedSum_signed (n : ℕ) :
    weightedSum (n+1) (fun f => ((f 1 : ℝ) - f 0) * ((f 1 : ℝ) - f 2)) =
      ((n : ℝ)+1) * (3:ℝ)^n := by
  calc
    _ = weightedSum (n+1) (fun f =>
        ((f 1 : ℝ) * f 1 - (f 1 : ℝ) * f 0) -
          ((f 1 : ℝ) * f 2 - (f 0 : ℝ) * f 2)) := by
      apply weightedSum_congr
      intro f _
      ring
    _ = _ := by
      rw [weightedSum_sub, weightedSum_sub, weightedSum_sub,
        weightedSum_shift n 1, weightedSum_shift n 1, weightedSum_shift n 1,
        weightedSum_shift n 0]
      simp only [increment, Function.update_apply]
      simp only [if_true, if_neg (by decide : (0 : Fin 3) ≠ 1),
        if_neg (by decide : (2 : Fin 3) ≠ 1), if_neg (by decide : (2 : Fin 3) ≠ 0),
        Nat.cast_add, Nat.cast_one]
      rw [weightedSum_add n (fun f => (f 1 : ℝ)) (fun _ => 1),
        weightedSum_count_equal n 1 0]
      have h1 : weightedSum n (fun _ => 1) = (3:ℝ)^n := by
        simpa only [weightedSum, mul_one] using total_weight n
      rw [h1]
      ring

theorem telescope_weighted_differences (T : ℕ → ℝ) (j : ℕ) :
    (∑ i ∈ range j, ((i : ℝ)+1)*(T (i+1)-T i)) =
      (j : ℝ)*T j - ∑ i ∈ range j, T i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    push_cast
    ring

end AdjacentMoment


namespace AdjacentMoment

theorem weight_coordinates (n x y : ℕ) (hx : x ≤ n) (hy : y ≤ n-x) :
    multinomialWeight (![x,y,n-x-y]) = (n.choose x : ℝ) * ((n-x).choose y : ℝ) := by
  let z := n-x-y
  have hn : x+y+z = n := by dsimp [z]; omega
  have hp : (0 : ℝ) < (x ! : ℕ) * (y ! : ℕ) * (z ! : ℕ) := by positivity
  have hleft := Nat.multinomial_spec (Finset.univ : Finset (Fin 3)) (![x,y,z])
  rw [Fin.sum_univ_three, Fin.prod_univ_three] at hleft
  change x ! * y ! * z ! * Nat.multinomial Finset.univ (![x,y,z]) = (x+y+z) ! at hleft
  rw [hn] at hleft
  have hleft' : (x ! : ℕ) * (y ! : ℕ) * (z ! : ℕ) * multinomialWeight (![x,y,z]) = (n ! : ℕ) := by
    unfold multinomialWeight
    exact_mod_cast hleft
  have hx' : (n.choose x : ℝ) * (x ! : ℕ) * ((n-x)! : ℕ) = (n ! : ℕ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hx
  have hy' : ((n-x).choose y : ℝ) * (y ! : ℕ) * (z ! : ℕ) = ((n-x)! : ℕ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hy
  change multinomialWeight (![x,y,z]) = _
  apply mul_left_cancel₀ hp.ne'
  calc
    _ = ((n ! : ℕ) : ℝ) := hleft'
    _ = _ := by
      calc
        _ = (n.choose x : ℝ) * (x ! : ℕ) * ((n-x)! : ℕ) := hx'.symm
        _ = _ := by rw [← hy']; ring

theorem weightedSum_coordinates (n : ℕ) (F : Counts → ℝ) :
    weightedSum n F =
      ∑ x ∈ range (n+1), ∑ y ∈ range (n-x+1),
        (n.choose x : ℝ) * ((n-x).choose y : ℝ) * F (![x,y,n-x-y]) := by
  rw [Finset.sum_sigma']
  symm
  unfold weightedSum
  refine Finset.sum_bij (fun (p : Σ _ : ℕ, ℕ) _ => ![p.1,p.2,n-p.1-p.2]) ?_ ?_ ?_ ?_
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := Finset.mem_sigma.mp h
    simp only [mem_range] at hx hy
    apply (mem_arrangements n _).2
    rw [Fin.sum_univ_three]
    change x+y+(n-x-y) = n
    omega
  · rintro ⟨x,y⟩ _ ⟨x',y'⟩ _ h
    have hx := congrFun h 0
    have hy := congrFun h 1
    change x = x' at hx
    change y = y' at hy
    subst x'
    subst y'
    rfl
  · intro f hf
    have hs := (mem_arrangements n f).mp hf
    simp only [Fin.sum_univ_three] at hs
    have hx : f 0 < n+1 := by omega
    have hy : f 1 < n-f 0+1 := by omega
    refine ⟨⟨f 0,f 1⟩,Finset.mem_sigma.mpr ⟨mem_range.mpr hx,mem_range.mpr hy⟩,?_⟩
    funext i
    fin_cases i <;> simp <;> omega
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := Finset.mem_sigma.mp h
    simp only [mem_range] at hx hy
    rw [weight_coordinates n x y (by omega) (by omega)]

end AdjacentMoment


namespace AdjacentMoment

theorem split_signed_product (x y z : ℤ) :
    |y-x| * |z-y| = (y-x)*(y-z) -
      2 * ((if x < y ∧ y < z then (y-x)*(y-z) else 0) +
           (if z < y ∧ y < x then (y-x)*(y-z) else 0)) := by
  by_cases h₁ : x ≤ y <;> by_cases h₂ : y ≤ z
  · rw [abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonneg (sub_nonneg.mpr h₂)]
    have hz : ¬ (z < y ∧ y < x) := by omega
    rw [if_neg hz, add_zero]
    by_cases h : x < y ∧ y < z
    · rw [if_pos h]
      ring
    · rw [if_neg h]
      by_cases hx : x = y
      · simp [hx]
      · have hy : y = z := by omega
        simp [hy]
  · rw [abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonpos (by omega : z-y ≤ 0)]
    have hx : ¬ (x < y ∧ y < z) := by omega
    have hz : ¬ (z < y ∧ y < x) := by omega
    rw [if_neg hx, if_neg hz] <;> ring
  · rw [abs_of_nonpos (by omega : y-x ≤ 0), abs_of_nonneg (sub_nonneg.mpr h₂)]
    have hx : ¬ (x < y ∧ y < z) := by omega
    have hz : ¬ (z < y ∧ y < x) := by omega
    rw [if_neg hx, if_neg hz] <;> ring
  · rw [abs_of_nonpos (by omega : y-x ≤ 0), abs_of_nonpos (by omega : z-y ≤ 0)]
    have hx : ¬ (x < y ∧ y < z) := by omega
    have hz : z < y ∧ y < x := by omega
    rw [if_neg hx, if_pos hz] <;> ring

end AdjacentMoment


namespace AdjacentMoment

theorem weight_permuted (e : Equiv.Perm (Fin 3)) (f : Counts) :
    multinomialWeight (f ∘ e) = multinomialWeight f := by
  unfold multinomialWeight Nat.multinomial
  rw [show (∑ i, (f ∘ e) i) = ∑ i, f i from Equiv.sum_comp e f,
    show (∏ i, ((f ∘ e) i)!) = ∏ i, (f i)! from Equiv.prod_comp e (fun i => (f i)!)]

theorem weightedSum_permuted (n : ℕ) (e : Equiv.Perm (Fin 3)) (F : Counts → ℝ) :
    weightedSum n (fun f => F (f ∘ e)) = weightedSum n F := by
  classical
  unfold weightedSum
  refine Finset.sum_bij (fun f _ => f ∘ e) ?_ ?_ ?_ ?_
  · intro f hf
    rw [mem_arrangements] at hf ⊢
    exact (Equiv.sum_comp e f).trans hf
  · intro f _ g _ h
    funext i
    have he := congrFun h (e.symm i)
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using he
  · intro f hf
    refine ⟨f ∘ e.symm,?_,?_⟩
    · rw [mem_arrangements] at hf ⊢
      exact (Equiv.sum_comp e.symm f).trans hf
    · funext i
      simp
  · intro f _
    rw [weight_permuted e f]

noncomputable def increasingProduct (f : Counts) : ℝ :=
  if f 0 < f 1 ∧ f 1 < f 2 then ((f 1 : ℝ)-f 0)*((f 2 : ℝ)-f 1) else 0

noncomputable def decreasingProduct (f : Counts) : ℝ :=
  if f 2 < f 1 ∧ f 1 < f 0 then ((f 1 : ℝ)-f 0)*((f 2 : ℝ)-f 1) else 0

theorem weightedSum_decreasing (n : ℕ) :
    weightedSum n decreasingProduct = weightedSum n increasingProduct := by
  have h := weightedSum_permuted n (Equiv.swap (0 : Fin 3) 2) increasingProduct
  rw [← h]
  apply weightedSum_congr
  intro f _
  unfold increasingProduct decreasingProduct
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)]
  split_ifs <;> ring

theorem weightedSum_smul (n : ℕ) (a : ℝ) (F : Counts → ℝ) :
    weightedSum n (fun f => a * F f) = a * weightedSum n F := by
  simp only [weightedSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  ring

theorem weightedSum_adjacent (n : ℕ) :
    weightedSum (n+1) (fun f => |(f 1 : ℝ)-f 0| * |(f 2 : ℝ)-f 1|) =
      ((n : ℝ)+1)*(3:ℝ)^n + 4*weightedSum (n+1) increasingProduct := by
  calc
    _ = weightedSum (n+1) (fun f => ((f 1 : ℝ)-f 0)*((f 1 : ℝ)-f 2) +
        2*(increasingProduct f + decreasingProduct f)) := by
      apply weightedSum_congr
      intro f _
      unfold increasingProduct decreasingProduct
      have h := split_signed_product (f 0 : ℤ) (f 1 : ℤ) (f 2 : ℤ)
      simp only [Int.ofNat_lt] at h
      split_ifs at h ⊢
      all_goals
        have hc := congrArg (fun x : ℤ => (x : ℝ)) h
        push_cast at hc
        linarith
    _ = _ := by
      rw [weightedSum_add, weightedSum_signed, weightedSum_smul, weightedSum_add,
        weightedSum_decreasing]
      ring

end AdjacentMoment


namespace AdjacentMoment

theorem multinomial_exp_difference (n : ℕ) (u : ℝ) :
    weightedSum n (fun f => Real.exp (u*((f 2:ℝ)-(f 0:ℝ)))) =
      (Real.exp (-u)+1+Real.exp u)^n := by
  let g : Fin 3 → ℝ := ![Real.exp (-u),1,Real.exp u]
  have h := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin 3)) g n
  have hg : (∑ i, g i) = Real.exp (-u)+1+Real.exp u := by
    rw [Fin.sum_univ_three]
    rfl
  rw [hg] at h
  rw [h]
  unfold weightedSum arrangements multinomialWeight
  apply Finset.sum_congr rfl
  intro f _
  congr 1
  rw [Fin.prod_univ_three]
  change Real.exp (u*((f 2:ℝ)-(f 0:ℝ))) =
    (Real.exp (-u))^(f 0)*(1:ℝ)^(f 1)*(Real.exp u)^(f 2)
  rw [one_pow,mul_one,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  ring

theorem exp_step_mean_bound (u : ℝ) (hu : |u| ≤ 1) :
    (Real.exp (-u)+1+Real.exp u)/3 ≤ Real.exp (u^2) := by
  have het := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hu)).2
  have hun : |-u| ≤ 1 := by simpa only [abs_neg] using hu
  have hen := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hun)).2
  have hop := Real.add_one_le_exp (u^2)
  nlinarith [sq_nonneg u]

theorem tiedMass_exp_moment_bound (n j : ℕ) (hj : 2*j ≤ n) (u : ℝ) (hu : |u| ≤ 1) :
    tiedMass n j * Real.exp (u*((n:ℝ)-3*(j:ℝ))) ≤ Real.exp ((n:ℝ)*u^2) := by
  let f : Counts := ![j,j,n-j-j]
  have hf : f ∈ arrangements n := by
    apply (mem_arrangements n f).2
    rw [Fin.sum_univ_three]
    change j+j+(n-j-j)=n
    omega
  have hW : multinomialWeight f = (3:ℝ)^n*tiedMass n j := by
    dsimp only [f]
    rw [weight_coordinates n j j (by omega) (by omega)]
    unfold tiedMass
    have h3 : (3:ℝ)^n ≠ 0 := by positivity
    field_simp
  have he : (f 2 : ℝ)-(f 0 : ℝ) = (n:ℝ)-3*(j:ℝ) := by
    change ((n-j-j:ℕ):ℝ)-(j:ℝ) = _
    rw [Nat.cast_sub (by omega : j ≤ n-j),Nat.cast_sub (by omega : j ≤ n)]
    ring
  have h := Finset.single_le_sum (s := arrangements n) (f := fun g =>
    multinomialWeight g*Real.exp (u*((g 2:ℝ)-(g 0:ℝ))))
    (fun g _ => mul_nonneg (by unfold multinomialWeight; positivity) (Real.exp_pos _).le) hf
  change _ ≤ weightedSum n (fun g => Real.exp (u*((g 2:ℝ)-(g 0:ℝ)))) at h
  rw [multinomial_exp_difference,he,hW,mul_assoc] at h
  have h3 : 0 < (3:ℝ)^n := by positivity
  apply (mul_le_mul_iff_of_pos_left h3).mp
  refine h.trans ?_
  have hh := pow_le_pow_left₀ (show 0 ≤ (Real.exp (-u)+1+Real.exp u)/3 by positivity)
    (exp_step_mean_bound u hu) n
  rw [div_pow, div_le_iff₀ h3, ← Real.exp_nat_mul, mul_comm] at hh
  exact hh

/-- A pointwise Gaussian upper bound for the tied multinomial mass. -/
theorem tiedMass_tail_bound (n j : ℕ) (hn : 0 < n) (hj : 2*j ≤ n) :
    tiedMass n j ≤ Real.exp (-((n:ℝ)-3*(j:ℝ))^2/(4*(n:ℝ))) := by
  let d : ℝ := (n:ℝ)-3*(j:ℝ)
  let u : ℝ := d/(2*(n:ℝ))
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hj' : 2*(j:ℝ) ≤ (n:ℝ) := by exact_mod_cast hj
  have hu : |u| ≤ 1 := by
    dsimp [u]
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*(n:ℝ))]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [one_mul]
    apply abs_le.mpr
    dsimp [d]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]
  have h := tiedMass_exp_moment_bound n j hj u hu
  apply (le_div_iff₀ (Real.exp_pos (u*d))).mpr at h
  rw [← Real.exp_sub] at h
  have he : (n:ℝ)*u^2-u*d = -d^2/(4*(n:ℝ)) := by
    dsimp [u]
    field_simp
    ring
  simpa only [he,d] using h

end AdjacentMoment


namespace AdjacentMoment

theorem tiedMass_pos (n i : ℕ) (h : 2*i ≤ n) : 0 < tiedMass n i := by
  rw [tiedMass_factorial n i h]
  positivity

theorem tiedMass_diff_le_of_log (n i j : ℕ) (hi : 2*i ≤ n) (hj : 2*j ≤ n)
    (ε : ℝ) (hε : ε ≤ 1) (hlog : |Real.log (tiedMass n j)-Real.log (tiedMass n i)| ≤ ε) :
    |tiedMass n j-tiedMass n i| ≤ (2*ε)*tiedMass n i := by
  let u := Real.log (tiedMass n j)-Real.log (tiedMass n i)
  have h₁ := tiedMass_pos n i hi
  have h₂ := tiedMass_pos n j hj
  have hU : |u| ≤ 1 := hlog.trans hε
  have he : tiedMass n j = tiedMass n i*Real.exp u := by
    rw [show u = Real.log (tiedMass n j)-Real.log (tiedMass n i) by rfl]
    rw [Real.exp_sub,Real.exp_log h₁,Real.exp_log h₂]
    field_simp
  rw [he, ← mul_sub_one, abs_mul,abs_of_pos h₁]
  have hbound : |Real.exp u-1| ≤ 2*ε :=
    (Real.abs_exp_sub_one_le hU).trans (mul_le_mul_of_nonneg_left hlog (by norm_num))
  rw [mul_comm (2*ε)]
  exact mul_le_mul_of_nonneg_left hbound h₁.le

theorem tieImbalance_le_of_window (n : ℕ) (s ε t : ℝ) (hn : 24 ≤ n) (hs : s ≤ (n:ℝ)/12)
    (hε : 0 ≤ ε) (ht : 0 ≤ t)
    (hInterior : ∀ i : ℕ, |(i:ℝ)-tieReflectionCenter n| ≤ s →
      |tiedMass n (tieReflection n i)-tiedMass n i| ≤ ε*tiedMass n i)
    (hExterior : ∀ i : ℕ, 2*i ≤ n → s < |(i:ℝ)-tieReflectionCenter n| →
      tiedMass n i ≤ t) :
    |tieImbalance n| ≤ (ε*fullTie n+((n:ℝ)+1)*t)/2 := by
  classical
  let F := range (n/2+1)
  let J := tieCutoff n
  let w := tiedMass n
  let W (i : ℕ) : Prop := |(i:ℝ)-tieReflectionCenter n| ≤ s
  let I := F.filter W
  let O := F.filter (fun i => ¬ W i)
  let L := I.filter (fun i => i < J)
  let U := I.filter (fun i => ¬ i < J)
  let d (i : ℕ) := if i < J then -w i else w i
  have hcut : F.filter (· < J) = range J := by
    ext i
    simp only [F,Finset.mem_filter,Finset.mem_range]
    dsimp [J,tieCutoff]
    omega
  have hsigned : (∑ i ∈ F, d i) = 2*tieImbalance n := by
    calc
      _ = ∑ i ∈ F, (w i-2*(if i < J then w i else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        unfold d
        split_ifs <;> ring
      _ = _ := by
        rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_filter,hcut]
        unfold tieImbalance fullTie partialTie
        change (∑ i ∈ F, w i)-2*(∑ i ∈ range J, w i) =
          2*((∑ i ∈ F, w i)/2-(∑ i ∈ range J, w i))
        ring
  have hrefl : (∑ i ∈ L, w (tieReflection n i)) = ∑ j ∈ U, w j := by
    refine Finset.sum_bij (fun i _ => tieReflection n i) ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨hiI,hleft⟩ := Finset.mem_filter.mp hi
      obtain ⟨_,hwin⟩ := Finset.mem_filter.mp hiI
      obtain ⟨_,hj,hshape,hord,_⟩ := tieReflection_window n i s hn hs hwin
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_,?_⟩,?_⟩
      · apply Finset.mem_range.mpr
        omega
      · change |(tieReflection n i:ℝ)-tieReflectionCenter n| ≤ s
        rwa [hshape,abs_neg]
      · exact not_lt.mpr (hord.mp hleft)
    · intro i hi j hj he
      have hiw : W i := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      have hjw : W j := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
      have hi' := (tieReflection_window n i s hn hs hiw).2.2.2.2
      have hj' := (tieReflection_window n j s hn hs hjw).2.2.2.2
      rw [← hi',← hj',he]
    · intro j hj
      obtain ⟨hjI,hright⟩ := Finset.mem_filter.mp hj
      obtain ⟨_,hwin⟩ := Finset.mem_filter.mp hjI
      let i := tieReflection n j
      obtain ⟨_,hi,hshape,_,hinvol⟩ := tieReflection_window n j s hn hs hwin
      have hiw : W i := by
        change |(i:ℝ)-tieReflectionCenter n| ≤ s
        rwa [hshape,abs_neg]
      have hord := (tieReflection_window n i s hn hs hiw).2.2.2.1
      refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_,hiw⟩,?_⟩,hinvol⟩
      · apply Finset.mem_range.mpr
        omega
      · apply hord.mpr
        rw [hinvol]
        exact Nat.le_of_not_gt hright
    · intro i _
      rfl
  have hinside : (∑ i ∈ I, d i) = ∑ i ∈ L, (w (tieReflection n i)-w i) := by
    have hl : (∑ i ∈ L, d i) = -(∑ i ∈ L, w i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_filter.mp hi).2)
    have hu : (∑ i ∈ U, d i) = ∑ i ∈ U, w i :=
      Finset.sum_congr rfl (fun i hi => if_neg (Finset.mem_filter.mp hi).2)
    have he : (∑ i ∈ I, d i) = (∑ i ∈ L, d i)+(∑ i ∈ U, d i) := by
      symm
      exact Finset.sum_filter_add_sum_filter_not I (· < J) d
    rw [he,hl,hu,← hrefl,Finset.sum_sub_distrib]
    ring
  have hsplit : (∑ i ∈ F, d i) = (∑ i ∈ I, d i)+(∑ i ∈ O, d i) := by
    symm
    exact Finset.sum_filter_add_sum_filter_not F W d
  have hL : (∑ i ∈ L, w i) ≤ fullTie n := by
    exact Finset.sum_le_sum_of_subset_of_nonneg
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
      (fun i _ _ => tiedMass_nonneg n i)
  have hI : |∑ i ∈ I, d i| ≤ ε*fullTie n := by
    rw [hinside]
    calc
      _ ≤ ∑ i ∈ L, |w (tieReflection n i)-w i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ L, ε*w i := Finset.sum_le_sum (fun i hi =>
        hInterior i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hL hε
  have hO : |∑ i ∈ O, d i| ≤ ((n:ℝ)+1)*t := by
    have hh : O.card ≤ n+1 := by
      calc
        _ ≤ F.card := Finset.card_le_card (Finset.filter_subset _ _)
        _ ≤ _ := by simp only [F,Finset.card_range]; omega
    calc
      _ ≤ ∑ i ∈ O, |d i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ O, t := by
        apply Finset.sum_le_sum
        intro i hi
        have h := Finset.mem_filter.mp hi
        have hiF := Finset.mem_range.mp h.1
        have ha : |d i| = w i := by
          dsimp only [d,w]
          split_ifs <;> simp only [abs_neg,abs_of_nonneg (tiedMass_nonneg n i)]
        rw [ha]
        exact hExterior i (by omega) (lt_of_not_ge h.2)
      _ = (O.card:ℝ)*t := by simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ ht
        exact_mod_cast hh
  have hD : |2*tieImbalance n| ≤ ε*fullTie n+((n:ℝ)+1)*t := by
    rw [← hsigned,hsplit]
    exact (abs_add_le _ _).trans (add_le_add hI hO)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hD
  linarith

end AdjacentMoment


namespace AdjacentMoment

noncomputable def windowLogError (n : ℕ) (s : ℝ) : ℝ :=
  76/(n:ℝ)+3500*(n:ℝ)*(s/(n:ℝ))^3+70*(s/(n:ℝ))

theorem tieReflection_log_diff (n i : ℕ) (s : ℝ) (hn : 24 ≤ n) (hs₁ : 1 ≤ s)
    (hs₂ : s ≤ (n:ℝ)/20) (hi : |(i:ℝ)-tieReflectionCenter n| ≤ s) :
    |Real.log (tiedMass n (tieReflection n i))-Real.log (tiedMass n i)| ≤
      windowLogError n s := by
  let j := tieReflection n i
  let c := tieReflectionCenter n
  let d (a : ℕ) := (n:ℝ)-3*(a:ℝ)
  let ρ := s/(n:ℝ)
  have hnR : (24:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hs : s ≤ (n:ℝ)/12 := by linarith
  obtain ⟨hiP,hjP,hshape,_,_⟩ := tieReflection_window n i s hn hs hi
  have hj : |(j:ℝ)-c| ≤ s := by change _ at hshape; rw [hshape,abs_neg]; exact hi
  have hd (a : ℕ) (ha : |(a:ℝ)-c| ≤ s) : |d a| ≤ 5*s := by
    rw [show d a = ((n:ℝ)-3*c)-3*((a:ℝ)-c) by dsimp [d]; ring]
    calc
      _ ≤ |(n:ℝ)-3*c|+|3*((a:ℝ)-c)| := abs_sub _ _
      _ = |(n:ℝ)-3*c|+3*|(a:ℝ)-c| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
      _ ≤ 3/2+3*s :=
        add_le_add (reflectionCenter_bound n) (mul_le_mul_of_nonneg_left ha (by norm_num))
      _ ≤ _ := by linarith
  have hscaled (a : ℕ) (ha : |(a:ℝ)-c| ≤ s) : |d a/(n:ℝ)| ≤ 5*ρ := by
    rw [abs_div,abs_of_pos hp,show (5:ℝ)*ρ = (5*s)/(n:ℝ) by dsimp [ρ]; ring]
    exact div_le_div_of_nonneg_right (hd a ha) hp.le
  have heighth : 5*ρ ≤ 1/4 := by
    rw [show (5:ℝ)*ρ = (5*s)/(n:ℝ) by dsimp [ρ]; ring]
    apply (div_le_iff₀ hp).mpr
    linarith
  let e (a : ℕ) := Real.log (tiedMass n a)-logTieBaseline n+(d a)^2/(n:ℝ)
  let E := 38/(n:ℝ)+1750*(n:ℝ)*ρ^3+20*ρ
  have hlocal (a : ℕ) (ha : 0 < a ∧ 2*a < n) (hb : |(a:ℝ)-c| ≤ s) : |e a| ≤ E := by
    have hsc := hscaled a hb
    have h := tiedMass_uniform_log_bound n a ha.1 ha.2 (hsc.trans heighth)
    change |Real.log (tiedMass n a)-logTieBaseline n+(n:ℝ)*(d a/(n:ℝ))^2| ≤
      38/(n:ℝ)+14*(n:ℝ)*|d a/(n:ℝ)|^3+4*|d a/(n:ℝ)| at h
    rw [show (n:ℝ)*(d a/(n:ℝ))^2 = (d a)^2/(n:ℝ) by field_simp] at h
    change |e a| ≤ _ at h
    calc
      _ ≤ 38/(n:ℝ)+14*(n:ℝ)*|d a/(n:ℝ)|^3+4*|d a/(n:ℝ)| := h
      _ ≤ 38/(n:ℝ)+14*(n:ℝ)*(5*ρ)^3+4*(5*ρ) := by gcongr
      _ = E := by dsimp [E]; ring
  have hsum : |d j+d i| ≤ 3 := by
    have he : d j+d i = 2*((n:ℝ)-3*c) := by
      change (j:ℝ)-c = -((i:ℝ)-c) at hshape
      dsimp [d]
      linarith
    rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [reflectionCenter_bound n]
  have hdiff : |d j-d i| ≤ 10*s := by
    exact (abs_sub _ _).trans (by linarith [hd i hi,hd j hj])
  have hq : |(d j)^2/(n:ℝ)-(d i)^2/(n:ℝ)| ≤ 30*ρ := by
    rw [← sub_div, show (d j)^2-(d i)^2=(d j-d i)*(d j+d i) by ring,
      abs_div,abs_mul,abs_of_pos hp]
    calc
      _ ≤ ((10*s)*3)/(n:ℝ) := by gcongr
      _ = _ := by dsimp [ρ]; ring
  change |Real.log (tiedMass n j)-Real.log (tiedMass n i)| ≤ _
  rw [show Real.log (tiedMass n j)-Real.log (tiedMass n i) =
    e j-e i-((d j)^2/(n:ℝ)-(d i)^2/(n:ℝ)) by dsimp [e]; ring]
  calc
    _ ≤ |e j|+|e i|+|(d j)^2/(n:ℝ)-(d i)^2/(n:ℝ)| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ E+E+30*ρ := add_le_add (add_le_add (hlocal j hjP hj) (hlocal i hiP hi)) hq
    _ = _ := by dsimp [E,ρ,windowLogError]; ring

theorem tiedMass_outside_window (n i : ℕ) (s : ℝ) (hn : 0 < n)
    (hi : 2*i ≤ n) (hs : 1 ≤ s) (hout : s < |(i:ℝ)-tieReflectionCenter n|) :
    tiedMass n i ≤ Real.exp (-(s^2)/(4*(n:ℝ))) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  let d := (n:ℝ)-3*(i:ℝ)
  let c := tieReflectionCenter n
  have he : 3*((i:ℝ)-c) = ((n:ℝ)-3*c)-d := by dsimp [d]; ring
  have h := abs_sub ((n:ℝ)-3*c) d
  rw [← he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)] at h
  have hsd : s ≤ |d| := by linarith [reflectionCenter_bound n]
  have hs₂ : s^2 ≤ d^2 := by rw [← sq_abs d]; exact pow_le_pow_left₀ (by linarith) hsd 2
  have ht := tiedMass_tail_bound n i hn hi
  exact ht.trans (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg hs₂) (by positivity)))

end AdjacentMoment


namespace AdjacentMoment

noncomputable def tieWindow (n : ℕ) : ℝ := (n:ℝ)^(3/5:ℝ)

theorem tieWindow_ratio_eq (n : ℕ) (hn : 0 < (n:ℝ)) :
    tieWindow n/(n:ℝ) = (n:ℝ)^(-(2/5):ℝ) := by
  unfold tieWindow
  rw [← Real.rpow_sub_one hn.ne']
  congr 1
  norm_num

theorem tieWindow_cubic_eq (n : ℕ) (hn : 0 < (n:ℝ)) :
    (n:ℝ)*(tieWindow n/(n:ℝ))^3 = (n:ℝ)^(-(1/5):ℝ) := by
  rw [tieWindow_ratio_eq n hn,← Real.rpow_mul_natCast hn.le]
  have h : -(1/5:ℝ) = 1+(-(2/5:ℝ))*3 := by norm_num
  rw [h,Real.rpow_add hn,Real.rpow_one]
  norm_num

theorem tieWindow_square_eq (n : ℕ) (hn : 0 < (n:ℝ)) :
    (tieWindow n)^2/(n:ℝ) = (n:ℝ)^(1/5:ℝ) := by
  unfold tieWindow
  rw [← Real.rpow_mul_natCast hn.le,← Real.rpow_sub_one hn.ne']
  congr 1
  norm_num

theorem tieWindow_atTop : Tendsto tieWindow atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/5)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))

theorem tieWindow_ratio_zero :
    Tendsto (fun n : ℕ => tieWindow n/(n:ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2/5)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact (tieWindow_ratio_eq n hp).symm

theorem windowLogError_zero :
    Tendsto (fun n : ℕ => windowLogError n (tieWindow n)) atTop (𝓝 0) := by
  have hA : Tendsto (fun n : ℕ => 76/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (76:ℝ)
  have hB := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/5)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hB' : Tendsto (fun n : ℕ => (n:ℝ)*(tieWindow n/(n:ℝ))^3) atTop (𝓝 0) := by
    refine hB.congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact (tieWindow_cubic_eq n hp).symm
  have hs := (hA.add (hB'.const_mul (3500:ℝ))).add (tieWindow_ratio_zero.const_mul (70:ℝ))
  simpa only [mul_zero,add_zero,windowLogError,mul_assoc] using hs

noncomputable def windowTail (n : ℕ) : ℝ :=
  Real.exp (-(tieWindow n)^2/(4*(n:ℝ)))

theorem scaledWindowTail_zero :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^2*windowTail n) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 10 (1/4) (by norm_num)).comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/5)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  have he : Tendsto (fun n : ℕ => (n:ℝ)^2*windowTail n) atTop (𝓝 0) := by
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hf : (((n:ℝ)^(1/5:ℝ))^(10:ℝ)) = (n:ℝ)^2 := by
      rw [← Real.rpow_mul hp.le,show ((1/5:ℝ)*10) = (2:ℝ) by norm_num,Real.rpow_two]
    have htail : windowTail n = Real.exp (-(1/4:ℝ)*(n:ℝ)^(1/5:ℝ)) := by
      unfold windowTail
      rw [← tieWindow_square_eq n hp]
      congr 1
      ring
    change ((n:ℝ)^(1/5:ℝ))^(10:ℝ)*Real.exp (-(1/4:ℝ)*(n:ℝ)^(1/5:ℝ)) =
      (n:ℝ)^2*windowTail n
    rw [hf,htail]
  have hupper := he.const_mul (4:ℝ)
  rw [mul_zero] at hupper
  apply squeeze_zero' (Filter.Eventually.of_forall (fun n => by
    exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)) _ hupper
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hnR : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hs := pow_le_pow_left₀ (show 0 ≤ (n:ℝ)+1 by positivity)
    (show (n:ℝ)+1 ≤ 2*(n:ℝ) by linarith) 2
  have hT : 0 ≤ windowTail n := (Real.exp_pos _).le
  calc
    _ ≤ (2*(n:ℝ))^2*windowTail n := mul_le_mul_of_nonneg_right hs hT
    _ = _ := by ring

theorem fullTie_linear_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 16 ≤ n → c/((n:ℝ)+1) ≤ fullTie n := by
  obtain ⟨c,hc,h⟩ := fullTie_sqrt_lower
  refine ⟨c,hc,?_⟩
  intro n hn
  have hp : 0 < Real.sqrt ((n:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
  have hs : Real.sqrt ((n:ℝ)+1) ≤ (n:ℝ)+1 := by
    have h : (1:ℝ) ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ (n:ℝ)+1 by positivity)
    nlinarith
  exact (div_le_div_of_nonneg_left hc.le hp hs).trans (h n hn)

theorem tieImbalance_ratio_zero :
    Tendsto (fun n : ℕ => tieImbalance n/fullTie n) atTop (𝓝 0) := by
  obtain ⟨c,hc,hcl⟩ := fullTie_linear_lower
  let E (n : ℕ) := windowLogError n (tieWindow n)
  have hE : Tendsto E atTop (𝓝 0) := windowLogError_zero
  have hE1 : ∀ᶠ n : ℕ in atTop, E n < 1 := (tendsto_order.mp hE).2 1 (by norm_num)
  have hSmall : ∀ᶠ n : ℕ in atTop, tieWindow n/(n:ℝ) < 1/20 :=
    (tendsto_order.mp tieWindow_ratio_zero).2 _ (by norm_num)
  have hScale : ∀ᶠ n : ℕ in atTop, 1 ≤ tieWindow n := tieWindow_atTop.eventually (eventually_ge_atTop _)
  have hTail := scaledWindowTail_zero.const_mul (1/(2*c))
  rw [mul_zero] at hTail
  have hUpper := hE.add hTail
  rw [add_zero] at hUpper
  apply squeeze_zero_norm' _ hUpper
  filter_upwards [eventually_ge_atTop (24:ℕ),hE1,hSmall,hScale] with n hn he1 hsm hs₁
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs₂ : tieWindow n ≤ (n:ℝ)/20 := by
    have h := (div_le_iff₀ hp).mp hsm.le
    calc
      _ ≤ (1/20:ℝ)*(n:ℝ) := h
      _ = _ := by ring
  have hE₀ : 0 ≤ E n := by dsimp [E,windowLogError,tieWindow]; positivity
  have hT : 0 ≤ windowTail n := (Real.exp_pos _).le
  have hDen : 0 < fullTie n := fullTie_pos n
  have hLocal (i : ℕ) (hw : |(i:ℝ)-tieReflectionCenter n| ≤ tieWindow n) :
      |tiedMass n (tieReflection n i)-tiedMass n i| ≤ (2*E n)*tiedMass n i := by
    obtain ⟨hi,hj,_,_,_⟩ := tieReflection_window n i (tieWindow n) hn (by linarith) hw
    exact tiedMass_diff_le_of_log n i (tieReflection n i) hi.2.le hj.2.le (E n) he1.le
      (tieReflection_log_diff n i (tieWindow n) hn hs₁ hs₂ hw)
  have hExt (i : ℕ) (hi : 2*i ≤ n) (hw : tieWindow n < |(i:ℝ)-tieReflectionCenter n|) :
      tiedMass n i ≤ windowTail n :=
    tiedMass_outside_window n i (tieWindow n) (by omega) hi hs₁ hw
  have hm := tieImbalance_le_of_window n (tieWindow n) (2*E n) (windowTail n)
    hn (by linarith) (by positivity) hT hLocal hExt
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hDen]
  change |tieImbalance n|/fullTie n ≤ E n+(1/(2*c))*(((n:ℝ)+1)^2*windowTail n)
  have hc' : 0 < c/((n:ℝ)+1) := div_pos hc (by positivity)
  calc
    _ ≤ (((2*E n)*fullTie n+((n:ℝ)+1)*windowTail n)/2)/fullTie n :=
      div_le_div_of_nonneg_right hm hDen.le
    _ = E n+(((n:ℝ)+1)*windowTail n/2)/fullTie n := by field_simp <;> ring
    _ ≤ E n+(((n:ℝ)+1)*windowTail n/2)/(c/((n:ℝ)+1)) := by
      apply add_le_add le_rfl
      exact div_le_div_of_nonneg_left (by positivity) hc' (hcl n (by omega))
    _ = _ := by field_simp <;> ring

end AdjacentMoment


namespace AdjacentMoment

theorem conjecturalFit_abs_le (m : ℕ) :
    |conjecturalFit m| ≤ (3*(3*Real.sqrt 3/(2*Real.pi)))/((m:ℝ)+1) := by
  let y := 1/((m:ℝ)+1)
  let K := 3*Real.sqrt 3/(2*Real.pi)
  have hp : 0 < (m:ℝ)+1 := by positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hy₁ : y ≤ 1 := by
    dsimp [y]
    apply (div_le_iff₀ hp).mpr
    simp only [one_mul]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hy₂ : y^2 ≤ y := by
    have h := mul_le_mul_of_nonneg_left hy₁ hy
    nlinarith
  have hy₃ : y^3 ≤ y := by
    have h := mul_le_mul_of_nonneg_right hy₁ (sq_nonneg y)
    exact (by nlinarith only [h] : y^3 ≤ y^2).trans hy₂
  have ha : |fittedA (m%3)| ≤ 1 := by unfold fittedA; split_ifs <;> norm_num
  have hb : |fittedB (m%3)| ≤ 1 := by unfold fittedB; split_ifs <;> norm_num
  have hc : |fittedC (m%3)| ≤ 1 := by unfold fittedC; split_ifs <;> norm_num
  change |K*(fittedA (m%3)*y+fittedB (m%3)*y^2+fittedC (m%3)*y^3)| ≤ _
  rw [abs_mul,abs_of_nonneg hK]
  have hu : |fittedA (m%3)*y+fittedB (m%3)*y^2+fittedC (m%3)*y^3| ≤ 3*y := by
    calc
      _ ≤ |fittedA (m%3)*y|+|fittedB (m%3)*y^2|+|fittedC (m%3)*y^3| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = |fittedA (m%3)| *y+|fittedB (m%3)| *y^2+|fittedC (m%3)| *y^3 := by
        simp only [abs_mul,abs_of_nonneg hy,abs_of_nonneg (pow_nonneg hy 2),abs_of_nonneg (pow_nonneg hy 3)]
      _ ≤ 1*y+1*y^2+1*y^3 := add_le_add
        (add_le_add (mul_le_mul_of_nonneg_right ha hy) (mul_le_mul_of_nonneg_right hb (sq_nonneg _)))
        (mul_le_mul_of_nonneg_right hc (pow_nonneg hy _))
      _ ≤ _ := by linarith
  calc
    _ ≤ K*(3*y) := mul_le_mul_of_nonneg_left hu hK
    _ = _ := by dsimp [K,y]; ring

private theorem natCast_succ_tendsto : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
  have h : (fun n : ℕ => (n:ℝ)+1) = ((Nat.cast : ℕ → ℝ) ∘ (fun n => n+1)) := by
    funext n
    change (n:ℝ)+1 = ((n+1:ℕ):ℝ)
    push_cast
    rfl
  rw [h]
  exact (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)

theorem conjecturalFit_ratio_zero :
    Tendsto (fun n : ℕ => conjecturalFit n/fullTie n) atTop (𝓝 0) := by
  obtain ⟨c,hc,hcl⟩ := fullTie_sqrt_lower
  let K := 3*Real.sqrt 3/(2*Real.pi)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have h := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp natCast_succ_tendsto)).const_mul (3*K/c)
  rw [mul_zero] at h
  apply squeeze_zero_norm' _ h
  filter_upwards [eventually_ge_atTop (16:ℕ)] with n hn
  have ht := fullTie_pos n
  have hs : 0 < Real.sqrt ((n:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
  have hr : 0 < c/Real.sqrt ((n:ℝ)+1) := div_pos hc hs
  rw [Real.norm_eq_abs,abs_div,abs_of_pos ht]
  change |conjecturalFit n|/fullTie n ≤ (3*K/c)*(Real.sqrt ((n:ℝ)+1))⁻¹
  calc
    _ ≤ ((3*K)/((n:ℝ)+1))/fullTie n :=
      div_le_div_of_nonneg_right (conjecturalFit_abs_le n) ht.le
    _ ≤ ((3*K)/((n:ℝ)+1))/(c/Real.sqrt ((n:ℝ)+1)) :=
      div_le_div_of_nonneg_left (by positivity) hr (hcl n hn)
    _ = _ := by
      have hsq : (Real.sqrt ((n:ℝ)+1))^2 = (n:ℝ)+1 := Real.sq_sqrt (by positivity)
      nth_rw 1 [← hsq]
      field_simp

theorem fit_error_scaled_zero :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^2*(tieImbalance n-conjecturalFit n)) atTop (𝓝 0) := by
  obtain ⟨c,hc,hcl⟩ := fullTie_linear_lower
  let C : ℝ := 21000*(3*Real.sqrt 3/(2*Real.pi))*6^4
  let f (n : ℕ) := tieImbalance n-conjecturalFit n
  have hz : Tendsto (normalizedError f) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => (tieImbalance n-conjecturalFit n)/fullTie n) atTop (𝓝 0)
    simp only [sub_div]
    simpa only [sub_zero] using tieImbalance_ratio_zero.sub conjecturalFit_ratio_zero
  have hlow : ∀ᶠ m : ℕ in atTop, (c/2)/((m:ℝ)+1) ≤ fullTie (m+1) := by
    filter_upwards [eventually_ge_atTop (16:ℕ)] with m hm
    have hh := hcl (m+1) (by omega)
    have hp : 0 < (m:ℝ)+1 := by positivity
    have hp' : 0 < (m:ℝ)+2 := by positivity
    have h₂ : (m:ℝ)+2 ≤ 2*((m:ℝ)+1) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    calc
      _ = c/(2*((m:ℝ)+1)) := by field_simp
      _ ≤ c/((m:ℝ)+2) := div_le_div_of_nonneg_left hc.le hp' h₂
      _ ≤ _ := by push_cast at hh; convert hh using 1 <;> ring
  have hres : ∀ᶠ m : ℕ in atTop, |threeTerm f m/((m:ℝ)+1)| ≤ C/((m:ℝ)+1)^4 := by
    filter_upwards [eventually_ge_atTop (15:ℕ)] with m hm
    let k := m/3
    let r := m%3
    have hk : 5 ≤ k := by dsimp [k]; omega
    have hr : r < 3 := by dsimp [r]; omega
    have he : 3*k+r=m := by dsimp [k,r]; omega
    have h := fitted_fourth_order_residue k r hk hr
    dsimp only at h
    rw [he] at h
    exact h
  exact threeTerm_error_control f (c/2) C (by positivity) (by dsimp [C]; positivity) hz hlow hres

theorem tieImbalance_asymptotic (r : ℕ) (hr : r < 3) :
    let K := 3*Real.sqrt 3/(2*Real.pi)
    Tendsto (fun k : ℕ => let m := 3*k+r; let n := (m:ℝ)+1
      n^2*(tieImbalance m-K*fittedA r/n))
      atTop (𝓝 (K*fittedB r)) := by
  let K := 3*Real.sqrt 3/(2*Real.pi)
  have hm : Tendsto (fun k : ℕ => 3*k+r) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) tendsto_id
    change k ≤ 3*k+r
    omega
  have h := fit_error_scaled_zero.comp hm
  have hv : Tendsto (fun k : ℕ => (K*fittedC r)/((↑(3*k+r):ℝ)+1)) atTop (𝓝 0) := by
    have ht : Tendsto (fun k : ℕ => 3*k+r+1) atTop atTop :=
      (tendsto_add_atTop_nat 1).comp hm
    have h' := (tendsto_const_div_atTop_nhds_zero_nat (K*fittedC r)).comp ht
    refine h'.congr' ?_
    filter_upwards with k
    change (K*fittedC r)/((3*k+r+1:ℕ):ℝ) = _
    rw [Nat.cast_add_one]
  have hsum := h.add (hv.const_add (K*fittedB r))
  rw [add_zero,zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards with k
  let m := 3*k+r
  have hmod : m%3=r := by dsimp [m]; omega
  have hn : (m:ℝ)+1 ≠ 0 := by positivity
  change ((m:ℝ)+1)^2*(tieImbalance m-conjecturalFit m)+
    (K*fittedB r+(K*fittedC r)/((m:ℝ)+1)) =
    ((m:ℝ)+1)^2*(tieImbalance m-K*fittedA r/((m:ℝ)+1))
  unfold conjecturalFit
  rw [hmod]
  dsimp only [K]
  field_simp <;> ring

end AdjacentMoment



namespace AdjacentMoment

noncomputable def increasingGap (f : Counts) : ℝ :=
  if f 0 < f 1 ∧ f 1 < f 2 then (f 2 : ℝ)-f 1 else 0

def increasingIndicator (f : Counts) : ℝ :=
  if f 0 < f 1 ∧ f 1 < f 2 then 1 else 0

noncomputable def tiedBoundary (f : Counts) : ℝ :=
  if f 0 = f 1 ∧ f 1 < f 2 then (f 2 : ℝ)-f 1-1 else 0

noncomputable def adjacentBoundary (f : Counts) : ℝ :=
  if f 0+1 = f 1 ∧ f 1 < f 2 then (f 2 : ℝ)-f 1 else 0

theorem first_shift_indicator (x y z : ℕ) :
    (if x ≤ y ∧ y+1 < z then (z : ℝ)-y-1 else 0) -
      (if x+1 < y ∧ y < z then (z : ℝ)-y else 0) =
        (if x = y ∧ y < z then (z : ℝ)-y-1 else 0) +
        (if x+1 = y ∧ y < z then (z : ℝ)-y else 0) -
        (if x < y ∧ y < z then 1 else 0) := by
  by_cases hyz : y < z
  · by_cases hgap : y+1 < z
    · simp only [hyz, and_true, hgap]
      split_ifs <;> first | (exfalso; omega) | ring
    · have hz : z = y+1 := by omega
      subst z
      simp only [lt_self_iff_false, Nat.lt_succ_self, Nat.succ_eq_add_one, and_true,
        and_false, if_false, Nat.cast_add, Nat.cast_one]
      split_ifs <;> first | (exfalso; omega) | ring
  · have hgap : ¬ y+1 < z := by omega
    simp [hyz,hgap]

theorem increasingGap_shift (f : Counts) :
    increasingGap (increment f 1) - increasingGap (increment f 0) =
      tiedBoundary f + adjacentBoundary f - increasingIndicator f := by
  unfold increasingGap increment tiedBoundary adjacentBoundary increasingIndicator
  simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0), Nat.cast_add, Nat.cast_one]
  have hxy : (f 0 < f 1+1) = (f 0 ≤ f 1) := propext (by omega)
  simp only [hxy]
  convert first_shift_indicator (f 0) (f 1) (f 2) using 1
  split_ifs <;> ring

theorem weightedSum_increasing (n : ℕ) :
    weightedSum (n+1) increasingProduct = ((n : ℝ)+1) *
      (weightedSum n tiedBoundary + weightedSum n adjacentBoundary -
        weightedSum n increasingIndicator) := by
  calc
    _ = weightedSum (n+1) (fun f => (f 1 : ℝ)*increasingGap f - (f 0 : ℝ)*increasingGap f) := by
      apply weightedSum_congr
      intro f _
      unfold increasingGap increasingProduct
      split_ifs <;> ring
    _ = ((n : ℝ)+1) * weightedSum n (fun f =>
        increasingGap (increment f 1) - increasingGap (increment f 0)) := by
      rw [weightedSum_sub, weightedSum_shift, weightedSum_shift, weightedSum_sub]
      ring
    _ = _ := by
      simp only [increasingGap_shift, weightedSum_sub, weightedSum_add]

end AdjacentMoment



namespace AdjacentMoment

theorem weightedSum_boundary (n d : ℕ) (F : Counts → ℝ) :
    weightedSum n (fun f => if f 0+d = f 1 ∧ f 1 < f 2 then F f else 0) =
      ∑ i ∈ range ((n+2-2*d)/3),
        multinomialWeight (![i,i+d,n-i-(i+d)]) * F (![i,i+d,n-i-(i+d)]) := by
  classical
  calc
    _ = ∑ f ∈ (arrangements n).filter (fun f => f 0+d = f 1 ∧ f 1 < f 2),
          multinomialWeight f * F f := by
      rw [Finset.sum_filter]
      apply sum_congr rfl
      intro f _
      dsimp only
      by_cases h : f 0+d = f 1 ∧ f 1 < f 2
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, mul_zero]
    _ = _ := by
      symm
      refine Finset.sum_bij (fun i _ => ![i,i+d,n-i-(i+d)]) ?_ ?_ ?_ ?_
      · intro i hi
        have hb := mem_range.mp hi
        apply Finset.mem_filter.mpr
        refine ⟨(mem_arrangements n _).2 ?_, ?_⟩
        · rw [Fin.sum_univ_three]
          change i+(i+d)+(n-i-(i+d)) = n
          omega
        · change i+d = i+d ∧ i+d < n-i-(i+d)
          exact ⟨rfl,by omega⟩
      · intro i _ j _ h
        exact congrFun h 0
      · intro f hf
        obtain ⟨hf,h⟩ := Finset.mem_filter.mp hf
        have hs := (mem_arrangements n f).mp hf
        simp only [Fin.sum_univ_three] at hs
        refine ⟨f 0,mem_range.mpr (by omega),?_⟩
        funext i
        fin_cases i
        · rfl
        · exact h.1
        · change n-f 0-(f 0+d) = f 2
          omega
      · intro i _
        rfl

theorem weightedSum_tiedBoundary (n : ℕ) :
    weightedSum n tiedBoundary =
      ∑ i ∈ range ((n+2)/3),
        ((n.choose i : ℝ) * ((n-i).choose i : ℝ)) *
          ((n : ℝ)-3*(i : ℝ)-1) := by
  have h := weightedSum_boundary n 0 (fun f => (f 2 : ℝ)-f 1-1)
  simp only [Nat.add_zero,Nat.mul_zero,Nat.sub_zero] at h
  unfold tiedBoundary
  rw [h]
  apply Finset.sum_congr rfl
  intro i hi
  have hb := mem_range.mp hi
  rw [weight_coordinates n i i (by omega) (by omega)]
  change _ * (((n-i-i : ℕ) : ℝ) - (i : ℝ) - 1) = _
  rw [Nat.cast_sub (by omega : i ≤ n-i), Nat.cast_sub (by omega : i ≤ n)]
  ring

theorem weightedSum_adjacentBoundary (n : ℕ) :
    weightedSum n adjacentBoundary =
      ∑ i ∈ range (n/3),
        ((n.choose i : ℝ) * ((n-i).choose (i+1) : ℝ)) *
          ((n : ℝ)-3*(i : ℝ)-2) := by
  have h := weightedSum_boundary n 1 (fun f => (f 2 : ℝ)-f 1)
  have he : (n+2-2*1)/3 = n/3 := by omega
  rw [he] at h
  unfold adjacentBoundary
  rw [h]
  apply Finset.sum_congr rfl
  intro i hi
  have hb := mem_range.mp hi
  rw [weight_coordinates n i (i+1) (by omega) (by omega)]
  change _ * (((n-i-(i+1) : ℕ) : ℝ) - ((i+1 : ℕ) : ℝ)) = _
  rw [Nat.cast_sub (by omega : i+1 ≤ n-i), Nat.cast_sub (by omega : i ≤ n)]
  push_cast
  ring

end AdjacentMoment



namespace AdjacentMoment

noncomputable def tiedCount (n i : ℕ) : ℝ :=
  (n.choose i : ℝ) * ((n-i).choose i : ℝ)

noncomputable def adjacentCount (n i : ℕ) : ℝ :=
  (n.choose i : ℝ) * ((n-i).choose (i+1) : ℝ)

theorem paired_boundary (n i : ℕ) (hi : 3*i < n) :
    tiedCount n i * ((n : ℝ)-3*(i : ℝ)-1) +
      adjacentCount n i * ((n : ℝ)-3*(i : ℝ)-2) =
      ((i : ℝ)+1)*(tiedCount n (i+1)-tiedCount n i) := by
  have h₁ : ((n-i).choose (i+1) : ℝ) * ((i : ℝ)+1) =
      ((n-i).choose i : ℝ) * ((n : ℝ)-2*(i : ℝ)) := by
    have h := Nat.choose_succ_right_eq (n-i) i
    have h' : ((n-i).choose (i+1) : ℝ) * (((i+1 : ℕ) : ℝ)) =
        ((n-i).choose i : ℝ) * (((n-i-i : ℕ) : ℝ)) := by exact_mod_cast h
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : i ≤ n-i),
      Nat.cast_sub (by omega : i ≤ n)] at h'
    convert h' using 1
    ring
  have h₂ : (n.choose (i+1) : ℝ) * ((i : ℝ)+1) =
      (n.choose i : ℝ) * ((n : ℝ)-(i : ℝ)) := by
    have h := Nat.choose_succ_right_eq n i
    have h' : (n.choose (i+1) : ℝ) * (((i+1 : ℕ) : ℝ)) =
        (n.choose i : ℝ) * (((n-i : ℕ) : ℝ)) := by exact_mod_cast h
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : i ≤ n)] using h'
  have h₃ : ((n-(i+1)).choose (i+1) : ℝ) * ((n : ℝ)-(i : ℝ)) =
      ((n-i).choose (i+1) : ℝ) * ((n : ℝ)-2*(i : ℝ)-1) := by
    have h := Nat.choose_mul_succ_eq (n-(i+1)) (i+1)
    rw [show n-(i+1)+1 = n-i by omega] at h
    have h' : ((n-(i+1)).choose (i+1) : ℝ) * (((n-i : ℕ) : ℝ)) =
        ((n-i).choose (i+1) : ℝ) * (((n-i-(i+1) : ℕ) : ℝ)) := by exact_mod_cast h
    rw [Nat.cast_sub (by omega : i+1 ≤ n-i), Nat.cast_sub (by omega : i ≤ n),
      Nat.cast_add, Nat.cast_one] at h'
    convert h' using 1
    ring
  have h₄ : tiedCount n (i+1) * ((i : ℝ)+1) =
      adjacentCount n i * ((n : ℝ)-2*(i : ℝ)-1) := by
    unfold tiedCount adjacentCount
    calc
      _ = (n.choose (i+1) : ℝ) * ((i : ℝ)+1) *
          ((n-(i+1)).choose (i+1) : ℝ) := by ring
      _ = (n.choose i : ℝ) * (((n-(i+1)).choose (i+1) : ℝ) *
          ((n : ℝ)-(i : ℝ))) := by rw [h₂]; ring
      _ = _ := by rw [h₃]; ring
  have h₅ : adjacentCount n i * ((i : ℝ)+1) =
      tiedCount n i * ((n : ℝ)-2*(i : ℝ)) := by
    unfold adjacentCount tiedCount
    rw [mul_assoc, h₁, ← mul_assoc]
  linear_combination -h₅ - h₄

end AdjacentMoment



namespace AdjacentMoment

private theorem adjacentCount_at_one (i : ℕ) :
    adjacentCount (3*i+1) i = tiedCount (3*i+1) i := by
  have h : 3*i+1-i-i = i+1 := by omega
  have hn := Nat.choose_succ_right_eq (3*i+1-i) i
  rw [h] at hn
  unfold adjacentCount tiedCount
  rw [Nat.eq_of_mul_eq_mul_right (Nat.succ_pos i) hn]

theorem weightedSum_boundaries (n : ℕ) :
    let j := (n+2)/3
    weightedSum n tiedBoundary + weightedSum n adjacentBoundary =
      (j : ℝ)*tiedCount n j - ∑ i ∈ range j, tiedCount n i +
        (if n%3 = 1 then tiedCount n (j-1) else 0) := by
  let j := (n+2)/3
  let Q (i : ℕ) := adjacentCount n i * ((n : ℝ)-3*(i : ℝ)-2)
  let T (i : ℕ) := tiedCount n i * ((n : ℝ)-3*(i : ℝ)-1)
  let E := if n%3 = 1 then tiedCount n (j-1) else 0
  change weightedSum n tiedBoundary + weightedSum n adjacentBoundary =
    (j : ℝ)*tiedCount n j - (∑ i ∈ range j, tiedCount n i) + E
  rw [weightedSum_tiedBoundary, weightedSum_adjacentBoundary]
  change (∑ i ∈ range j, T i) + (∑ i ∈ range (n/3), Q i) = _
  have hQ : (∑ i ∈ range j, Q i) + E = ∑ i ∈ range (n/3), Q i := by
    have hj : j = (n+2)/3 := rfl
    have hn : n = 3*(n/3)+n%3 := by omega
    by_cases h0 : n%3 = 0
    · have he : j = n/3 := by omega
      have heE : n%3 ≠ 1 := by omega
      simp only [E,if_neg heE,add_zero,he]
    · have he : j = n/3+1 := by omega
      have hlast : j-1 = n/3 := by omega
      rw [he, Finset.sum_range_succ]
      suffices hcancel : Q (n/3)+E = 0 by linarith
      by_cases h1 : n%3 = 1
      · have hN : n = 3*(n/3)+1 := by omega
        have hR : (n : ℝ) = 3*((n/3 : ℕ) : ℝ)+1 := by exact_mod_cast hN
        have hCounts : adjacentCount n (n/3) = tiedCount n (n/3) := calc
          _ = adjacentCount (3*(n/3)+1) (n/3) :=
            congrArg (fun m => adjacentCount m (n/3)) hN
          _ = tiedCount (3*(n/3)+1) (n/3) := adjacentCount_at_one (n/3)
          _ = _ := congrArg (fun m => tiedCount m (n/3)) hN.symm
        simp only [Q,E,if_pos h1,hlast,hCounts]
        rw [hR]
        ring
      · have hN : n = 3*(n/3)+2 := by omega
        have hR : (n : ℝ) = 3*((n/3 : ℕ) : ℝ)+2 := by exact_mod_cast hN
        simp only [Q,E,if_neg h1]
        rw [hR]
        ring
  rw [← hQ, ← add_assoc, ← Finset.sum_add_distrib]
  have hs : (∑ i ∈ range j, (T i + Q i)) =
      ∑ i ∈ range j, ((i : ℝ)+1)*(tiedCount n (i+1)-tiedCount n i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hv := mem_range.mp hi
    exact paired_boundary n i (by dsimp [j] at hv; omega)
  rw [hs, telescope_weighted_differences]

end AdjacentMoment



namespace AdjacentMoment

def ordered (a b c : Fin 3) (f : Counts) : ℝ :=
  if f a < f b ∧ f b < f c then 1 else 0

def equalPair (a b : Fin 3) (f : Counts) : ℝ :=
  if f a = f b then 1 else 0

def equalThree (f : Counts) : ℝ :=
  if f 0 = f 1 ∧ f 1 = f 2 then 1 else 0

private theorem ordering_identity (x y z : ℕ) :
    (if x<y ∧ y<z then (1:ℝ) else 0) +
      (if x<z ∧ z<y then 1 else 0) +
      (if y<x ∧ x<z then 1 else 0) +
      (if y<z ∧ z<x then 1 else 0) +
      (if z<x ∧ x<y then 1 else 0) +
      (if z<y ∧ y<x then 1 else 0) +
      (if x=y then 1 else 0) +
      (if x=z then 1 else 0) +
      (if y=z then 1 else 0) -
      2*(if x=y ∧ y=z then 1 else 0) = 1 := by
  rcases lt_trichotomy x y with hxy | hxy | hxy <;>
    rcases lt_trichotomy y z with hyz | hyz | hyz <;>
    rcases lt_trichotomy x z with hxz | hxz | hxz
  all_goals
    first | (exfalso; omega) | (simp (disch := omega) only [if_pos,if_neg] <;> norm_num)

private theorem ordered_perm (n : ℕ) (a b c : Fin 3) (e : Equiv.Perm (Fin 3))
    (ha : e 0 = a) (hb : e 1 = b) (hc : e 2 = c) :
    weightedSum n (ordered a b c) = weightedSum n increasingIndicator := by
  change weightedSum n (fun f => if f a < f b ∧ f b < f c then 1 else 0) = _
  have h := weightedSum_permuted n e increasingIndicator
  change weightedSum n (fun f => if f (e 0) < f (e 1) ∧ f (e 1) < f (e 2) then 1 else 0) = _ at h
  simpa only [ha,hb,hc] using h

private theorem equalPair_perm (n : ℕ) (a b : Fin 3) (e : Equiv.Perm (Fin 3))
    (ha : e 0 = a) (hb : e 1 = b) :
    weightedSum n (equalPair a b) = weightedSum n (equalPair 0 1) := by
  have h := weightedSum_permuted n e (equalPair 0 1)
  change (weightedSum n (fun f => if f (e 0) = f (e 1) then 1 else 0)) = _ at h
  change weightedSum n (fun f => if f a = f b then 1 else 0) = _
  simpa only [ha,hb] using h

theorem weightedSum_ordered (n : ℕ) :
    6*weightedSum n increasingIndicator =
      (3:ℝ)^n - 3*weightedSum n (equalPair 0 1) + 2*weightedSum n equalThree := by
  have h0 : weightedSum n (fun _ => 1) = (3:ℝ)^n := by
    simpa only [weightedSum,mul_one] using total_weight n
  have h := weightedSum_congr n (F := fun f =>
    ordered 0 1 2 f + ordered 0 2 1 f + ordered 1 0 2 f +
    ordered 1 2 0 f + ordered 2 0 1 f + ordered 2 1 0 f +
    equalPair 0 1 f + equalPair 0 2 f + equalPair 1 2 f - 2*equalThree f)
      (G := fun _ => 1) (fun f _ => ordering_identity (f 0) (f 1) (f 2))
  rw [h0, weightedSum_sub, weightedSum_smul] at h
  simp only [weightedSum_add] at h
  have h012 : weightedSum n (ordered 0 1 2) = weightedSum n increasingIndicator := rfl
  have h021 := ordered_perm n 0 2 1 (Equiv.swap 1 2) (by decide) (by decide) (by decide)
  have h102 := ordered_perm n 1 0 2 (Equiv.swap 0 1) (by decide) (by decide) (by decide)
  have h120 := ordered_perm n 1 2 0 ((Equiv.swap 0 1).trans (Equiv.swap 0 2))
    (by decide) (by decide) (by decide)
  have h201 := ordered_perm n 2 0 1 ((Equiv.swap 0 2).trans (Equiv.swap 0 1))
    (by decide) (by decide) (by decide)
  have h210 := ordered_perm n 2 1 0 (Equiv.swap 0 2) (by decide) (by decide) (by decide)
  have h02 := equalPair_perm n 0 2 (Equiv.swap 1 2) (by decide) (by decide)
  have h12 := equalPair_perm n 1 2 ((Equiv.swap 0 1).trans (Equiv.swap 0 2)) (by decide) (by decide)
  rw [h012,h021,h102,h120,h201,h210,h02,h12] at h
  linarith

end AdjacentMoment



namespace AdjacentMoment

theorem weightedSum_equalPair (n : ℕ) :
    weightedSum n (equalPair 0 1) = ∑ i ∈ range (n/2+1), tiedCount n i := by
  classical
  calc
    _ = ∑ f ∈ (arrangements n).filter (fun f => f 0 = f 1), multinomialWeight f := by
      rw [weightedSum,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro f _
      unfold equalPair
      by_cases h : f 0 = f 1 <;> simp [h]
    _ = _ := by
      symm
      refine Finset.sum_bij (fun i _ => ![i,i,n-i-i]) ?_ ?_ ?_ ?_
      · intro i hi
        have h := mem_range.mp hi
        refine Finset.mem_filter.mpr ⟨(mem_arrangements n _).2 ?_, rfl⟩
        rw [Fin.sum_univ_three]
        change i+i+(n-i-i) = n
        omega
      · intro i _ j _ h
        exact congrFun h 0
      · intro f hf
        obtain ⟨hf,hu⟩ := Finset.mem_filter.mp hf
        have hs := (mem_arrangements n f).mp hf
        simp only [Fin.sum_univ_three] at hs
        refine ⟨f 0,mem_range.mpr (by omega),?_⟩
        funext i
        fin_cases i
        · rfl
        · exact hu
        · change n-f 0-f 0 = f 2
          omega
      · intro i hi
        have h := mem_range.mp hi
        unfold tiedCount
        exact (weight_coordinates n i i (by omega) (by omega)).symm

theorem weightedSum_equalThree (n : ℕ) :
    weightedSum n equalThree =
      if n%3 = 0 then tiedCount n ((n+2)/3) else 0 := by
  classical
  by_cases h : n%3 = 0
  · rw [if_pos h,weightedSum]
    let j := (n+2)/3
    let f : Counts := ![j,j,j]
    have hj : j+j+j = n := by dsimp [j]; omega
    have hmem : f ∈ arrangements n := (mem_arrangements n f).2 (by
      rw [Fin.sum_univ_three]
      exact hj)
    rw [Finset.sum_eq_single_of_mem f hmem]
    · have he : equalThree f = 1 := by simp [equalThree,f]
      rw [he,mul_one]
      have hf : f = ![j,j,n-j-j] := by rw [show n-j-j=j by omega]
      rw [hf, weight_coordinates n j j (by omega) (by omega)]
      rfl
    · intro g hg hne
      have hs := (mem_arrangements n g).mp hg
      simp only [Fin.sum_univ_three] at hs
      have hn : ¬(g 0 = g 1 ∧ g 1 = g 2) := by
        intro he
        apply hne
        funext i
        fin_cases i
        · change g 0 = j
          omega
        · change g 1 = j
          omega
        · change g 2 = j
          omega
      simp [equalThree,hn]
  · rw [if_neg h,weightedSum]
    apply Finset.sum_eq_zero
    intro f hf
    have hs := (mem_arrangements n f).mp hf
    simp only [Fin.sum_univ_three] at hs
    have hn : ¬(f 0 = f 1 ∧ f 1 = f 2) := by omega
    simp [equalThree,hn]

end AdjacentMoment



namespace AdjacentMoment

theorem finiteMomentIdentity (m : ℕ) :
    let mass (m j : ℕ) := (m.choose j : ℝ) * ((m - j).choose j : ℝ) / (3 : ℝ)^m
    let n := m + 1
    let j := (m + 2) / 3
    let moment :=
      (∑ x ∈ range (n + 1), ∑ y ∈ range (n - x + 1),
        let z := n - x - y
        (n.choose x : ℝ) * ((n - x).choose y : ℝ) *
          |(y : ℝ) - (x : ℝ)| * |(z : ℝ) - (y : ℝ)|) / (3 : ℝ)^n
    let corner := (j : ℝ) * mass m j + (if m % 3 = 1 then mass m (j - 1) else 0) -
      (if m % 3 = 0 then mass m j / 3 else 0)
    let imbalance := (∑ i ∈ range (m / 2 + 1), mass m i) / 2 -
      ∑ i ∈ range j, mass m i
    moment = (n : ℝ) / 9 + 4 * (n : ℝ) / 3 * (corner + imbalance) := by
  let mass (i : ℕ) := tiedCount m i / (3:ℝ)^m
  let n := m+1
  let j := (m+2)/3
  let S : ℝ := (3:ℝ)^m
  let full := ∑ i ∈ range (m/2+1), tiedCount m i
  let low := ∑ i ∈ range j, tiedCount m i
  let extra := if m%3=1 then tiedCount m (j-1) else 0
  let central := if m%3=0 then tiedCount m j else 0
  let F (f : Counts) : ℝ := |(f 1 : ℝ)-(f 0 : ℝ)| * |(f 2 : ℝ)-(f 1 : ℝ)|
  have hn : (n : ℝ) = (m : ℝ)+1 := by simp [n]
  have hm : (∑ x ∈ range (n+1), ∑ y ∈ range (n-x+1),
      let z := n-x-y
      (n.choose x : ℝ) * ((n-x).choose y : ℝ) * |(y : ℝ)-(x : ℝ)| * |(z : ℝ)-(y : ℝ)|) =
        weightedSum n F := by
    rw [weightedSum_coordinates]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    change _ * _ * |(y : ℝ)-(x : ℝ)| * |((n-x-y : ℕ) : ℝ)-(y : ℝ)| =
      _ * _ * (|(y : ℝ)-(x : ℝ)| * |((n-x-y : ℕ) : ℝ)-(y : ℝ)|)
    ring
  change _ / (3:ℝ)^n = (n : ℝ)/9+4*(n : ℝ)/3 *
    ((j : ℝ)*mass j+(if m%3=1 then mass (j-1) else 0)-
      (if m%3=0 then mass j/3 else 0)+
      ((∑ i ∈ range (m/2+1), mass i)/2-(∑ i ∈ range j, mass i)))
  rw [hm]
  have hP := weightedSum_ordered m
  rw [weightedSum_equalPair,weightedSum_equalThree] at hP
  change 6*weightedSum m increasingIndicator = S-3*full+2*central at hP
  have hP' : weightedSum m increasingIndicator = (S-3*full+2*central)/6 := by linarith
  have hB := weightedSum_boundaries m
  change weightedSum m tiedBoundary + weightedSum m adjacentBoundary =
    (j : ℝ)*tiedCount m j-low+extra at hB
  have hF : weightedSum n F = (n : ℝ)*S +
      4*((n : ℝ)*((j : ℝ)*tiedCount m j-low+extra-(S-3*full+2*central)/6)) := by
    rw [show weightedSum n F = _ from weightedSum_adjacent m,
      weightedSum_increasing,hB,hP',hn]
  have hfull : (∑ i ∈ range (m/2+1), mass i) = full/S := by
    simp only [mass,full,S,div_eq_mul_inv,Finset.sum_mul]
  have hlow : (∑ i ∈ range j, mass i) = low/S := by
    simp only [mass,low,S,div_eq_mul_inv,Finset.sum_mul]
  have hextra : (if m%3=1 then mass (j-1) else 0) = extra/S := by
    unfold extra
    split_ifs <;> simp [mass,S]
  have hcentral : (if m%3=0 then mass j/3 else 0) = central/S/3 := by
    unfold central
    split_ifs <;> simp [mass,S]
  rw [hF,hfull,hlow,hextra,hcentral]
  change _ / (3:ℝ)^(m+1) = _
  rw [pow_succ,show (3:ℝ)^m = S from rfl]
  have hS : S ≠ 0 := by dsimp [S]; positivity
  change _ = (n : ℝ)/9+4*(n : ℝ)/3 *
    ((j : ℝ)*(tiedCount m j/S)+extra/S-central/S/3+(full/S/2-low/S))
  field_simp
  ring

end AdjacentMoment



open Filter Finset
open scoped BigOperators Topology

namespace OMA.R_arxiv_2610_17046_R1

/-- The absolute-product moment equals a corner contribution and a
difference between a full and a truncated sum of tied multinomial masses. -/
def H1 : Prop :=
  let mass (m j : ℕ) := (m.choose j : ℝ) * ((m - j).choose j : ℝ) / (3 : ℝ)^m
  ∀ m : ℕ,
    let n := m + 1
    let j := (m + 2) / 3
    let moment :=
      (∑ x ∈ range (n + 1), ∑ y ∈ range (n - x + 1),
        let z := n - x - y
        (n.choose x : ℝ) * ((n - x).choose y : ℝ) *
          |(y : ℝ) - (x : ℝ)| * |(z : ℝ) - (y : ℝ)|) / (3 : ℝ)^n
    let corner := (j : ℝ) * mass m j + (if m % 3 = 1 then mass m (j - 1) else 0) -
      (if m % 3 = 0 then mass m j / 3 else 0)
    let imbalance := (∑ i ∈ range (m / 2 + 1), mass m i) / 2 -
      ∑ i ∈ range j, mass m i
    moment = (n : ℝ) / 9 + 4 * (n : ℝ) / 3 * (corner + imbalance)

/-- The corner involves only tied central multinomial masses at bounded
displacements. Its second-order expansion uses Stirling at fixed offsets. -/
def H2 : Prop :=
  let K := 3 * Real.sqrt 3 / (2 * Real.pi)
  let mass (m j : ℕ) := (m.choose j : ℝ) * ((m - j).choose j : ℝ) / (3 : ℝ)^m
  ∀ r : ℕ, r < 3 →
    Tendsto (fun k : ℕ =>
      let m := 3 * k + r
      let n := (m : ℝ) + 1
      let j := (m + 2) / 3
      let corner := (j : ℝ) * mass m j + (if m % 3 = 1 then mass m (j - 1) else 0) -
        (if m % 3 = 0 then mass m j / 3 else 0)
      let a : ℝ := if r = 0 then -5/9 else if r = 1 then 1/9 else -2/9
      n^2 * (corner - K/3 - K*a/n)) atTop
        (𝓝 (K * (if r = 0 then -7/27 else 2/27)))

/-- Expand the difference of the two half-line sums of tied masses
on the lattice m - 3j. The cutoff assigns the equality case to the
nonpositive half-line. -/
def H3 : Prop :=
  let K := 3 * Real.sqrt 3 / (2 * Real.pi)
  let mass (m j : ℕ) := (m.choose j : ℝ) * ((m - j).choose j : ℝ) / (3 : ℝ)^m
  ∀ r : ℕ, r < 3 →
    Tendsto (fun k : ℕ =>
      let m := 3 * k + r
      let n := (m : ℝ) + 1
      let imbalance := (∑ i ∈ range (m / 2 + 1), mass m i) / 2 -
        ∑ i ∈ range ((m + 2) / 3), mass m i
      let a : ℝ := if r = 0 then 4/9 else if r = 1 then -2/9 else 1/9
      n^2 * (imbalance - K*a/n)) atTop
        (𝓝 (K * (if r = 1 then -17/81 else 10/81)))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2610_17046.main := by
  intro h₁ h₂ h₃
  let K := 3 * Real.sqrt 3 / (2 * Real.pi)
  let mass (m j : ℕ) := (m.choose j : ℝ) * ((m - j).choose j : ℝ) / (3 : ℝ)^m
  let corner (m : ℕ) :=
    let j := (m + 2) / 3
    (j : ℝ) * mass m j + (if m % 3 = 1 then mass m (j - 1) else 0) -
        (if m % 3 = 0 then mass m j / 3 else 0)
  let imbalance (m : ℕ) := (∑ i ∈ range (m / 2 + 1), mass m i) / 2 -
    ∑ i ∈ range ((m + 2) / 3), mass m i
  let ca (r : ℕ) : ℝ := if r = 0 then -5/9 else if r = 1 then 1/9 else -2/9
  let cb (r : ℕ) : ℝ := if r = 0 then -7/27 else 2/27
  let wa (r : ℕ) : ℝ := if r = 0 then 4/9 else if r = 1 then -2/9 else 1/9
  let wb (r : ℕ) : ℝ := if r = 1 then -17/81 else 10/81
  let moment (n : ℕ) :=
    (∑ x ∈ range (n + 1), ∑ y ∈ range (n - x + 1),
      let z := n - x - y
      (n.choose x : ℝ) * ((n - x).choose y : ℝ) *
        |(y : ℝ) - (x : ℝ)| * |(z : ℝ) - (y : ℝ)|) / (3 : ℝ)^n
  let scaled (n : ℕ) := (n : ℝ) *
    (moment n - (2 * Real.sqrt 3 / (3 * Real.pi) + 1/9) * (n : ℝ) -
      (-(2 * Real.sqrt 3)/(9 * Real.pi)))
  let limit (r : ℕ) : ℝ := if r = 2 then 32 * Real.sqrt 3 / (81 * Real.pi)
    else -(22 * Real.sqrt 3) / (81 * Real.pi)
  change Tendsto (fun k : ℕ => scaled (3*k)) atTop (𝓝 (limit 2)) ∧
    Tendsto (fun k : ℕ => scaled (3*k+1)) atTop (𝓝 (limit 0)) ∧
    Tendsto (fun k : ℕ => scaled (3*k+2)) atTop (𝓝 (limit 1))
  have decomp (m : ℕ) : moment (m+1) = ((m : ℝ)+1)/9 +
      4*((m : ℝ)+1)/3 * (corner m + imbalance m) := by
    simpa only [Nat.cast_add, Nat.cast_one] using h₁ m
  have first (r : ℕ) (hr : r < 3) : ca r + wa r = -1/9 := by
    interval_cases r <;> norm_num [ca,wa]
  have second (r : ℕ) (hr : r < 3) : (4/3 : ℝ) * (K*cb r + K*wb r) = limit r := by
    interval_cases r <;> norm_num [K,cb,wb,limit] <;> ring
  have shifted (r : ℕ) (hr : r < 3) :
      Tendsto (fun k : ℕ => scaled (3*k+r+1)) atTop (𝓝 (limit r)) := by
    have hc : Tendsto (fun k : ℕ =>
        let m := 3*k+r
        let n := (m : ℝ) + 1
        n^2 * (corner m - K/3 - K*ca r/n)) atTop (𝓝 (K*cb r)) := h₂ r hr
    have hw : Tendsto (fun k : ℕ =>
        let m := 3*k+r
        let n := (m : ℝ) + 1
        n^2 * (imbalance m - K*wa r/n)) atTop (𝓝 (K*wb r)) := h₃ r hr
    have ht := (hc.add hw).const_mul (4/3 : ℝ)
    rw [second r hr] at ht
    apply Tendsto.congr' ?_ ht
    filter_upwards [] with k
    let m := 3*k+r
    let n := (m : ℝ) + 1
    change (4/3 : ℝ) *
      (n^2 * (corner m - K/3 - K*ca r/n) +
        n^2 * (imbalance m - K*wa r/n)) = scaled (m+1)
    have hn : n ≠ 0 := ne_of_gt (by dsimp [n]; positivity)
    have hK : 4*K/9 = 2 * Real.sqrt 3 / (3 * Real.pi) := by dsimp [K]; ring
    have hK' : -(4*K/27) = -(2 * Real.sqrt 3) / (9 * Real.pi) := by dsimp [K]; ring
    dsimp only [scaled]
    rw [decomp, Nat.cast_add, Nat.cast_one, ← hK, ← hK']
    change _ = n * (n/9 + 4*n/3*(corner m + imbalance m) -
      (4*K/9+1/9)*n - -(4*K/27))
    calc
      _ = (4/3 : ℝ) * n^2 * (corner m + imbalance m - K/3 - K*(ca r+wa r)/n) := by ring
      _ = _ := by rw [first r hr]; field_simp [hn]; ring
  refine ⟨?_, shifted 0 (by decide), shifted 1 (by decide)⟩
  apply (tendsto_add_atTop_iff_nat 1).1
  convert shifted 2 (by decide) using 1
  funext k
  congr 1

end OMA.R_arxiv_2610_17046_R1


theorem OMA.solution : type_of% @OMA.S_arxiv_2610_17046.main := by
  apply OMA.R_arxiv_2610_17046_R1.main
  · exact AdjacentMoment.finiteMomentIdentity
  · exact AdjacentMoment.centralCorner_asymptotic
  · exact AdjacentMoment.tieImbalance_asymptotic
