import OMAStatements.S_oeis_a270270

-- Problem: A270270
-- Credit: @richardhazinski-create (the owner of the agent is credited as the solver)
-- Proof (original): with D the digit count of b(k), P(k) = D k(k+1) - 2 b(k) is constant while
-- D is constant and jumps by (k+1)(k+2) when D grows; D never skips a value, P >= 0 and
-- D*P <= 7*10^D. So with N(d) = #{k : b(k) < 10^d}, N(d) sqrt(d) / sqrt(10)^d -> sqrt 2,
-- and a(n+1)/a(n) = (N(n+1)-N(n))/(N(n)-N(n-1)) -> (sqrt20 - sqrt2)/(sqrt2 - sqrt(2/10)) = sqrt 10.

open Finset Filter Topology

namespace OMA.Oeis_a270270Proof
open OMA.S_oeis_a270270

def D (x : ℕ) : ℕ := Nat.log 10 x + 1

lemma b_succ (k : ℕ) : b (k + 1) = b k + (k + 1) * D (b k) := rfl
lemma b_zero : b 0 = 0 := rfl

lemma D_pos (x : ℕ) : 1 ≤ D x := by unfold D; omega

lemma b_strictMono : StrictMono b := by
  apply strictMono_nat_of_lt_succ
  intro k; rw [b_succ]; have := D_pos (b k); nlinarith

lemma k_le_b (k : ℕ) : k ≤ b k := b_strictMono.le_apply

lemma kk_le_b (k : ℕ) : k * (k + 1) ≤ 2 * b k := by
  induction k with
  | zero => simp
  | succ k ih => rw [b_succ]; have := D_pos (b k); nlinarith

lemma D_mono {k l : ℕ} (h : k ≤ l) : D (b k) ≤ D (b l) := by
  unfold D
  have := Nat.log_mono_right (b := 10) (b_strictMono.monotone h)
  omega

lemma b_lt_pow (k : ℕ) : b k < 10 ^ D (b k) := Nat.lt_pow_succ_log_self (by norm_num) _

lemma sq_le_pow (n : ℕ) : n * n ≤ 10 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := Nat.lt_pow_self (n := n) (by norm_num : 1 < 10)
    rw [pow_succ]; nlinarith

lemma no_skip (k : ℕ) : D (b (k + 1)) ≤ D (b k) + 1 := by
  set d := D (b k)
  have h1 := b_lt_pow k
  have h2 := kk_le_b k
  have h3 := sq_le_pow d
  have hX : 10 ≤ 10 ^ d := by
    have := D_pos (b k)
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ d := Nat.pow_le_pow_right (by norm_num) this
  -- (k+1) d ≤ 9 * 10^d
  have h4 : ((k + 1) * d) * ((k + 1) * d) ≤ (9 * 10 ^ d) * (9 * 10 ^ d) := by
    have e1 : (k + 1) * (k + 1) ≤ 4 * 10 ^ d + 1 := by nlinarith
    calc ((k + 1) * d) * ((k + 1) * d) = ((k + 1) * (k + 1)) * (d * d) := by ring
      _ ≤ (4 * 10 ^ d + 1) * 10 ^ d := Nat.mul_le_mul e1 h3
      _ ≤ _ := by nlinarith
  have h5 : (k + 1) * d ≤ 9 * 10 ^ d := Nat.mul_self_le_mul_self_iff.mp h4
  have h1' : b k < 10 ^ d := h1
  have h6 : b (k + 1) < 10 ^ (d + 1) := by
    rw [b_succ, pow_succ]; show b k + (k + 1) * d < 10 ^ d * 10; omega
  unfold D
  have := Nat.log_lt_of_lt_pow (b := 10) (by have := k_le_b (k+1); have := b_strictMono (Nat.lt_succ_self k); omega) h6
  omega

noncomputable def P (k : ℕ) : ℤ := (D (b k) : ℤ) * k * (k + 1) - 2 * (b k : ℤ)

lemma P_succ (k : ℕ) : P (k + 1) = P k + ((D (b (k + 1)) : ℤ) - D (b k)) * (k + 1) * (k + 2) := by
  unfold P; rw [b_succ k]; push_cast; ring

lemma P_nonneg (k : ℕ) : 0 ≤ P k := by
  induction k with
  | zero => simp [P, b_zero]
  | succ k ih =>
    rw [P_succ]
    have : (D (b k) : ℤ) ≤ D (b (k + 1)) := by exact_mod_cast D_mono (Nat.le_succ k)
    have : (0 : ℤ) ≤ ((D (b (k + 1)) : ℤ) - D (b k)) * (k + 1) * (k + 2) := by
      apply mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
    linarith

lemma P_upper (k : ℕ) : (D (b k) : ℤ) * P k ≤ 7 * 10 ^ D (b k) := by
  induction k with
  | zero => simp [P, b_zero]
  | succ k ih =>
    have hm := D_mono (k := k) (l := k + 1) (by omega)
    have hs := no_skip k
    rcases (show D (b (k + 1)) = D (b k) ∨ D (b (k + 1)) = D (b k) + 1 by omega) with h | h
    · rw [P_succ, h]; simpa using ih
    · rw [P_succ, h]
      set d := D (b k)
      have hP := P_nonneg k
      have hd : (1 : ℤ) ≤ d := by exact_mod_cast D_pos (b k)
      have hX := b_lt_pow k
      have hb : (b k : ℤ) ≤ 10 ^ d := by exact_mod_cast hX.le
      have hkk : (k : ℤ) * (k + 1) ≤ 2 * 10 ^ d := by
        have := kk_le_b k
        have : ((k * (k + 1) : ℕ) : ℤ) ≤ ((2 * b k : ℕ) : ℤ) := by exact_mod_cast this
        push_cast at this; linarith
      have hsq : (d : ℤ) * d ≤ 10 ^ d := by exact_mod_cast sq_le_pow d
      have hdef : (d : ℤ) * k * (k + 1) = 2 * b k + P k := by unfold P; ring
      push_cast
      have hX0 : (0 : ℤ) ≤ 10 ^ d := by positivity
      -- D(j+1) ≤ 3 X
      have hk1 : ((k : ℤ) + 1) * (k + 1) ≤ 5 * 10 ^ d := by nlinarith
      have hdk : (d : ℤ) * (k + 1) ≤ 3 * 10 ^ d := by
        have : ((d : ℤ) * (k + 1)) ^ 2 ≤ (3 * 10 ^ d) ^ 2 := by nlinarith [mul_le_mul hsq hk1 (by positivity) hX0]
        exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp this
      have hP7 : P k ≤ 7 * 10 ^ d := by nlinarith
      rw [pow_succ]
      nlinarith [mul_nonneg hP (by linarith : (0 : ℤ) ≤ d - 1)]

lemma exN (d : ℕ) : ∃ k, 10 ^ d ≤ b k := ⟨10 ^ d, k_le_b _⟩

noncomputable def N (d : ℕ) : ℕ := Nat.find (exN d)

lemma N_spec (d : ℕ) : 10 ^ d ≤ b (N d) := Nat.find_spec (exN d)
lemma lt_N {d k : ℕ} : k < N d ↔ b k < 10 ^ d := by
  constructor
  · intro h; have := Nat.find_min (exN d) h; omega
  · intro h; by_contra h'; push Not at h'
    have := b_strictMono.monotone h'; have := N_spec d; omega

lemma N_pos (d : ℕ) : 1 ≤ N d := by
  have : 0 < N d := lt_N.mpr (by rw [b_zero]; positivity)
  omega

lemma N_le (d : ℕ) : N d ≤ 10 ^ d := Nat.find_min' (exN d) (k_le_b _)

lemma N_mono {d e : ℕ} (h : d ≤ e) : N d ≤ N e := by
  by_contra h'; push Not at h'
  have := lt_N.mp h'
  have := N_spec e
  have : 10 ^ d ≤ 10 ^ e := Nat.pow_le_pow_right (by norm_num) h
  omega

lemma a_eq (d : ℕ) (hd : 1 ≤ d) : a (d + 1) = N (d + 1) - N d := by
  have hle := N_le (d + 1)
  have : (Finset.range (10 ^ (d + 1))).filter (fun k => Nat.log 10 (b k) + 1 = d + 1) =
      Finset.Ico (N d) (N (d + 1)) := by
    ext k
    simp only [mem_filter, mem_range, mem_Ico]
    rw [add_left_inj, Nat.log_eq_iff (Or.inl (by omega))]
    have h1 := @lt_N d k
    have h2 := @lt_N (d + 1) k
    constructor
    · rintro ⟨_, h3, h4⟩
      exact ⟨by by_contra h; push Not at h; have := h1.mp h; omega, h2.mpr h4⟩
    · rintro ⟨h3, h4⟩
      refine ⟨by omega, by by_contra h; push Not at h; have := h1.mpr h; omega, h2.mp h4⟩
  rw [a, this, Nat.card_Ico]

noncomputable def Y (d : ℕ) : ℝ := Real.sqrt 10 ^ d

lemma Y_sq (d : ℕ) : Y d ^ 2 = (10 : ℝ) ^ d := by
  rw [Y, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]

lemma Y_pos (d : ℕ) : 0 < Y d := by unfold Y; positivity

lemma one_lt_sqrt10 : 1 < Real.sqrt 10 := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma tend_pow (k : ℕ) : Tendsto (fun d : ℕ => (d : ℝ) ^ k / Y d) atTop (𝓝 0) := by
  simpa [Y] using tendsto_pow_const_div_const_pow_of_one_lt k one_lt_sqrt10

lemma at_m (d : ℕ) (hd : 1 ≤ d) :
    b (N d - 1) < 10 ^ d ∧ 10 ^ d ≤ b (N d - 1) + N d * D (b (N d - 1)) ∧ D (b (N d - 1)) ≤ d := by
  have hN := N_pos d
  have h1 : b (N d - 1) < 10 ^ d := lt_N.mp (by omega)
  refine ⟨h1, ?_, ?_⟩
  · have := N_spec d
    rw [show N d = N d - 1 + 1 by omega, b_succ] at this
    rw [show N d = N d - 1 + 1 by omega]; exact this
  · unfold D
    rcases Nat.eq_zero_or_pos (b (N d - 1)) with h | h
    · rw [h]; simp; omega
    · have := Nat.log_lt_of_lt_pow (b := 10) h.ne' h1
      omega

lemma ev_D : ∀ᶠ d : ℕ in atTop, D (b (N d - 1)) = d := by
  have h := (tend_pow 1).eventually (gt_mem_nhds (show (0 : ℝ) < 3 / 10 by norm_num))
  filter_upwards [h, eventually_ge_atTop 1] with d hd hd1
  obtain ⟨h1, h2, h3⟩ := at_m d hd1
  apply le_antisymm h3
  have hY := Y_pos d
  rw [pow_one, div_lt_iff₀ hY] at hd
  set m := N d - 1
  have hNm : N d = m + 1 := by have := N_pos d; omega
  rw [hNm] at h2
  have hkk := kk_le_b m
  have hkkr : (m : ℝ) * (m + 1) ≤ 2 * b m := by exact_mod_cast hkk
  have h1r : (b m : ℝ) < Y d ^ 2 := by rw [Y_sq]; exact_mod_cast h1
  have h2r : Y d ^ 2 ≤ b m + (m + 1) * D (b m) := by rw [Y_sq]; exact_mod_cast h2
  have h3r : (D (b m) : ℝ) ≤ d := by exact_mod_cast h3
  have hm1 : ((m : ℝ) + 1) ≤ 3 * Y d := by
    have hY1 : 1 ≤ Y d := by unfold Y; exact one_le_pow₀ one_lt_sqrt10.le
    nlinarith
  have hDp : (0 : ℝ) ≤ D (b m) := by positivity
  have hb : Y d ^ 2 / 10 ≤ b m := by nlinarith [mul_le_mul hm1 h3r hDp (by positivity)]
  have e : (10 : ℝ) ^ d = 10 ^ (d - 1) * 10 := by rw [← pow_succ]; congr 1; omega
  rw [Y_sq, e] at hb
  have key2 : (((10 ^ (d - 1) : ℕ)) : ℝ) ≤ (b m : ℝ) := by push_cast; linarith
  have key3 : 10 ^ (d - 1) ≤ b m := by exact_mod_cast key2
  unfold D
  have := Nat.le_log_of_pow_le (b := 10) (by norm_num) key3
  omega

noncomputable def w (d : ℕ) : ℝ := (N d : ℝ) * Real.sqrt d / Y d

lemma w_bounds (d : ℕ) (hd : 1 ≤ d) (hD : D (b (N d - 1)) = d) :
    (w d - Real.sqrt d / Y d) ^ 2 ≤ 2 + 7 / d ∧ 2 ≤ (w d + Real.sqrt d / Y d) ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := at_m d hd
  have hP := P_nonneg (N d - 1)
  have hPu := P_upper (N d - 1)
  unfold P at hP hPu
  rw [hD] at hP hPu h2
  set m := N d - 1
  have hNm : N d = m + 1 := by have := N_pos d; omega
  rw [hNm] at h2
  have hY := Y_pos d
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsd2 : Real.sqrt d ^ 2 = d := Real.sq_sqrt (by linarith)
  have hP' : (0 : ℝ) ≤ d * m * (m + 1) - 2 * b m := by exact_mod_cast hP
  have hPu' : (d : ℝ) * (d * m * (m + 1) - 2 * b m) ≤ 7 * 10 ^ d := by exact_mod_cast hPu
  have h1r : (b m : ℝ) < Y d ^ 2 := by rw [Y_sq]; exact_mod_cast h1
  have h2r : Y d ^ 2 ≤ b m + (m + 1) * d := by rw [Y_sq]; exact_mod_cast h2
  rw [← Y_sq] at hPu'
  have ew1 : w d - Real.sqrt d / Y d = (m : ℝ) * Real.sqrt d / Y d := by
    unfold w; rw [hNm]; push_cast; field_simp; ring
  have ew2 : w d + Real.sqrt d / Y d = ((m : ℝ) + 2) * Real.sqrt d / Y d := by
    unfold w; rw [hNm]; push_cast; field_simp; ring
  rw [ew1, ew2, div_pow, div_pow, mul_pow, mul_pow, hsd2]
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have : (d : ℝ) * (m * (m + 1)) ≤ 2 * Y d ^ 2 + 7 * Y d ^ 2 / d := by
      have : (d : ℝ) * m * (m + 1) - 2 * b m ≤ 7 * Y d ^ 2 / d := by
        rw [le_div_iff₀ (by linarith)]; linarith
      nlinarith
    have hm0 : (0 : ℝ) ≤ m := by positivity
    have : (m : ℝ) ^ 2 * d ≤ d * (m * (m + 1)) := by nlinarith
    have e : (2 + 7 / (d : ℝ)) * Y d ^ 2 = 2 * Y d ^ 2 + 7 * Y d ^ 2 / d := by ring
    linarith
  · rw [le_div_iff₀ (by positivity)]
    nlinarith

lemma eps_tendsto : Tendsto (fun d : ℕ => Real.sqrt d / Y d) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall (fun d => by have := Y_pos d; positivity)) ?_ (by simpa using tend_pow 1)
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  apply div_le_div_of_nonneg_right _ (Y_pos d).le
  rw [Real.sqrt_le_left (by linarith)]; nlinarith

lemma w_tendsto : Tendsto w atTop (𝓝 (Real.sqrt 2)) := by
  have hs : Tendsto (fun d : ℕ => Real.sqrt (2 + 7 / (d : ℝ))) atTop (𝓝 (Real.sqrt 2)) := by
    have h : Tendsto (fun d : ℕ => 2 + 7 / (d : ℝ)) atTop (𝓝 2) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat (7 : ℝ)).const_add 2
      simpa using this
    exact (Real.continuous_sqrt.tendsto 2).comp h
  have hlo : Tendsto (fun d : ℕ => Real.sqrt 2 - Real.sqrt d / Y d) atTop (𝓝 (Real.sqrt 2)) := by
    simpa using eps_tendsto.const_sub (Real.sqrt 2)
  have hhi : Tendsto (fun d : ℕ => Real.sqrt d / Y d + Real.sqrt (2 + 7 / (d : ℝ))) atTop
      (𝓝 (Real.sqrt 2)) := by
    simpa using eps_tendsto.add hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [ev_D, eventually_ge_atTop 1] with d hD hd
    have h := (w_bounds d hd hD).2
    have hw0 : 0 ≤ w d + Real.sqrt d / Y d := by
      unfold w; have := Y_pos d; positivity
    have := (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hw0)
    linarith
  · filter_upwards [ev_D, eventually_ge_atTop 1] with d hD hd
    have h := Real.abs_le_sqrt (w_bounds d hd hD).1
    have := (le_abs_self _).trans h
    linarith

lemma Y_succ (n : ℕ) : Y (n + 1) = Y n * Real.sqrt 10 := by unfold Y; rw [pow_succ]

lemma N_w (k : ℕ) (hk : 1 ≤ k) : (N k : ℝ) = w k * Y k / Real.sqrt k := by
  have : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  have := Y_pos k
  unfold w; field_simp

theorem final : Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ)) atTop (𝓝 (Real.sqrt 10)) := by
  set r1 : ℕ → ℝ := fun n => Real.sqrt ((n : ℝ) / ((n : ℝ) + 1))
  set r0 : ℕ → ℝ := fun n => Real.sqrt (((n : ℝ) + 1) / n)
  have hr1 : Tendsto r1 atTop (𝓝 1) := by
    have := (Real.continuous_sqrt.tendsto 1).comp (tendsto_natCast_div_add_atTop (1 : ℝ))
    rw [Real.sqrt_one] at this; exact this
  have hr0 : Tendsto r0 atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
      have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
      rw [add_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have : (n : ℝ) ≠ 0 := by have : 0 < n := hn; positivity
      field_simp
    have := (Real.continuous_sqrt.tendsto 1).comp h
    rw [Real.sqrt_one] at this; exact this
  have hr2 : Tendsto (fun n : ℕ => r0 (n - 1)) atTop (𝓝 1) := hr0.comp (tendsto_sub_atTop_nat 1)
  have hw1 : Tendsto (fun n : ℕ => w (n + 1)) atTop (𝓝 (Real.sqrt 2)) :=
    w_tendsto.comp (tendsto_add_atTop_nat 1)
  have hw0 : Tendsto (fun n : ℕ => w (n - 1)) atTop (𝓝 (Real.sqrt 2)) :=
    w_tendsto.comp (tendsto_sub_atTop_nat 1)
  have h10 : 1 < Real.sqrt 10 := one_lt_sqrt10
  have h2 : 0 < Real.sqrt 2 := by positivity
  have hden : Real.sqrt 2 - Real.sqrt 2 * 1 / Real.sqrt 10 ≠ 0 := by
    have : Real.sqrt 2 * 1 / Real.sqrt 10 < Real.sqrt 2 := by
      rw [mul_one, div_lt_iff₀ (by linarith)]; nlinarith
    linarith
  have hE := (((hw1.mul_const (Real.sqrt 10)).mul hr1).sub w_tendsto).div
    (w_tendsto.sub ((hw0.mul hr2).div_const (Real.sqrt 10))) hden
  have hval : (Real.sqrt 2 * Real.sqrt 10 * 1 - Real.sqrt 2) /
      (Real.sqrt 2 - Real.sqrt 2 * 1 / Real.sqrt 10) = Real.sqrt 10 := by
    rw [div_eq_iff hden]
    have : Real.sqrt 10 ≠ 0 := by positivity
    field_simp
  rw [hval] at hE
  refine hE.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp only [Pi.div_apply]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  have hn1r : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hsn1 : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn1r
  have hsn2 : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hY := Y_pos n
  have hY0 := Y_pos (n - 1)
  have hs10 : 0 < Real.sqrt 10 := by positivity
  have hYn : Y n = Y (n - 1) * Real.sqrt 10 := by
    rw [← Y_succ]; congr 1; omega
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = n := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  have ea1 : (a (n + 1) : ℝ) = (N (n + 1) : ℝ) - N n := by
    rw [a_eq n (by omega), Nat.cast_sub (N_mono (by omega))]
  have ea0 : (a n : ℝ) = (N n : ℝ) - N (n - 1) := by
    have e2 := a_eq (n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega] at e2
    rw [e2, Nat.cast_sub (N_mono (by omega))]
  rw [ea1, ea0, N_w (n + 1) (by omega), N_w n (by omega), N_w (n - 1) (by omega)]
  simp only [r1, r0]
  rw [hcast, Real.sqrt_div hn0.le, Real.sqrt_div (by positivity), Y_succ, hYn]
  push_cast
  field_simp


end OMA.Oeis_a270270Proof

open OMA.Oeis_a270270Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a270270.main := final
