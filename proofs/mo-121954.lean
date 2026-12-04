import OMAStatements.S_mo_121954
import Mathlib

namespace OMA.MO121954

open OMA.S_mo_121954
open Finset

/-! ### coefficient bounds -/

def Good (a : ℕ → ℚ) (K L : ℝ) : Prop := ∀ n, |(a n : ℝ)| ≤ K * L ^ n / (n.factorial : ℝ)

lemma exp_hasSum (x : ℝ) : HasSum (fun n => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (Real.summable_pow_div_factorial x).hasSum

lemma good_norm_le (a : ℕ → ℚ) (K L : ℝ) (h : Good a K L) (z : ℂ) (n : ℕ) :
    ‖(a n : ℂ) * z ^ n‖ ≤ K * ((L * ‖z‖) ^ n / (n.factorial : ℝ)) := by
  have hc : ((a n : ℚ) : ℂ) = (((a n : ℚ) : ℝ) : ℂ) := by push_cast; rfl
  rw [norm_mul, norm_pow, hc, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  have := h n
  have hz : 0 ≤ ‖z‖ ^ n := by positivity
  calc |(a n : ℝ)| * ‖z‖ ^ n ≤ K * L ^ n / (n.factorial : ℝ) * ‖z‖ ^ n := by gcongr
    _ = _ := by ring

lemma good_summable (a : ℕ → ℚ) (K L : ℝ) (h : Good a K L) (z : ℂ) :
    Summable (fun n => ‖(a n : ℂ) * z ^ n‖) :=
  Summable.of_nonneg_of_le (fun n => norm_nonneg _) (good_norm_le a K L h z)
    ((Real.summable_pow_div_factorial (L * ‖z‖)).mul_left K)

lemma good_tsum_le (a : ℕ → ℚ) (K L : ℝ) (h : Good a K L) (z : ℂ) :
    ‖∑' n, (a n : ℂ) * z ^ n‖ ≤ K * Real.exp (L * ‖z‖) := by
  calc ‖∑' n, (a n : ℂ) * z ^ n‖ ≤ ∑' n, ‖(a n : ℂ) * z ^ n‖ :=
        norm_tsum_le_tsum_norm (good_summable a K L h z)
    _ ≤ ∑' n, K * ((L * ‖z‖) ^ n / (n.factorial : ℝ)) :=
        Summable.tsum_le_tsum (good_norm_le a K L h z) (good_summable a K L h z)
          ((Real.summable_pow_div_factorial (L * ‖z‖)).mul_left K)
    _ = K * Real.exp (L * ‖z‖) := by rw [tsum_mul_left, (exp_hasSum _).tsum_eq]

lemma good_hasSum (a : ℕ → ℚ) (K L : ℝ) (h : Good a K L) (z : ℂ) :
    HasSum (fun n => (a n : ℂ) * z ^ n) (∑' n, (a n : ℂ) * z ^ n) :=
  (good_summable a K L h z).of_norm.hasSum

lemma inv_fact_mul_le (i j : ℕ) :
    1 / ((i.factorial : ℝ) * j.factorial) ≤ 2 ^ (i + j) / ((i + j).factorial : ℝ) := by
  have h1 := Nat.add_choose_mul_factorial_mul_factorial i j
  have h2 := Nat.choose_le_two_pow (i + j) j
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1' : ((i + j).choose j : ℝ) * i.factorial * j.factorial = (i + j).factorial := by
    exact_mod_cast h1
  have h2' : ((i + j).choose j : ℝ) ≤ 2 ^ (i + j) := by exact_mod_cast h2
  rw [← h1']
  have : (0 : ℝ) ≤ i.factorial * j.factorial := by positivity
  nlinarith

/-- Cauchy square of a sequence. -/
def conv (a : ℕ → ℚ) (m : ℕ) : ℚ := ∑ kl ∈ antidiagonal m, a kl.1 * a kl.2

lemma good_conv (a : ℕ → ℚ) (K L : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) (h : Good a K L) :
    Good (conv a) (K ^ 2) (4 * L) := by
  intro m
  unfold conv
  push_cast
  calc |∑ kl ∈ antidiagonal m, (a kl.1 : ℝ) * (a kl.2 : ℝ)|
      ≤ ∑ kl ∈ antidiagonal m, |(a kl.1 : ℝ) * (a kl.2 : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ kl ∈ antidiagonal m, K ^ 2 * L ^ m * (2 ^ m / (m.factorial : ℝ)) := by
        apply Finset.sum_le_sum
        intro kl hkl
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
        rw [abs_mul]
        have h1 := h kl.1
        have h2 := h kl.2
        have h3 := inv_fact_mul_le kl.1 kl.2
        rw [hkl] at h3
        calc |(a kl.1 : ℝ)| * |(a kl.2 : ℝ)|
            ≤ (K * L ^ kl.1 / kl.1.factorial) * (K * L ^ kl.2 / kl.2.factorial) :=
              mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = K ^ 2 * L ^ m * (1 / ((kl.1.factorial : ℝ) * kl.2.factorial)) := by
              rw [← hkl, pow_add]; field_simp
          _ ≤ K ^ 2 * L ^ m * (2 ^ m / (m.factorial : ℝ)) := by gcongr
    _ = ((m : ℝ) + 1) * (K ^ 2 * L ^ m * (2 ^ m / (m.factorial : ℝ))) := by
        rw [Finset.sum_const, Finset.Nat.card_antidiagonal]; simp
    _ ≤ 2 ^ m * (K ^ 2 * L ^ m * (2 ^ m / (m.factorial : ℝ))) := by
        have : (m : ℝ) + 1 ≤ 2 ^ m := by
          have := Nat.lt_two_pow_self (n := m)
          exact_mod_cast this
        gcongr
    _ = K ^ 2 * (4 * L) ^ m / (m.factorial : ℝ) := by
        rw [mul_pow, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring

lemma conv_hasSum (a : ℕ → ℚ) (K L : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) (h : Good a K L) (z : ℂ) :
    HasSum (fun m => (conv a m : ℂ) * z ^ m) ((∑' n, (a n : ℂ) * z ^ n) ^ 2) := by
  have hs := good_summable a K L h z
  have e := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs hs
  have h2 : ∀ m, ∑ kl ∈ antidiagonal m, ((a kl.1 : ℂ) * z ^ kl.1) * ((a kl.2 : ℂ) * z ^ kl.2)
      = (conv a m : ℂ) * z ^ m := by
    intro m
    unfold conv
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro kl hkl
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    rw [← hkl, pow_add]; ring
  simp_rw [h2] at e
  rw [sq, e]
  exact good_hasSum (conv a) _ _ (good_conv a K L hK hL h) z


/-! ### rational approximations of √2 -/

noncomputable def r (k : ℕ) : ℚ := (⌊Real.sqrt 2 * (k.factorial : ℝ)⌋ : ℚ) / (k.factorial : ℚ)

lemma r_cast (k : ℕ) :
    ((r k : ℚ) : ℝ) = (⌊Real.sqrt 2 * (k.factorial : ℝ)⌋ : ℝ) / (k.factorial : ℝ) := by
  unfold r; push_cast; ring

lemma r_le (k : ℕ) : ((r k : ℚ) : ℝ) ≤ Real.sqrt 2 := by
  rw [r_cast, div_le_iff₀ (by positivity)]; exact Int.floor_le _

lemma r_gt (k : ℕ) : Real.sqrt 2 - 1 / (k.factorial : ℝ) < ((r k : ℚ) : ℝ) := by
  rw [r_cast]
  have hf : (0 : ℝ) < k.factorial := by positivity
  have := Int.lt_floor_add_one (Real.sqrt 2 * (k.factorial : ℝ))
  rw [lt_div_iff₀ hf]
  have e : (Real.sqrt 2 - 1 / (k.factorial : ℝ)) * k.factorial
      = Real.sqrt 2 * k.factorial - 1 := by field_simp
  linarith

noncomputable def t : ℕ → ℚ
  | 0 => r 0
  | (k + 1) => r (k + 1) - r k

noncomputable def c (k : ℕ) : ℚ := t k / 2 ^ k

lemma sum_t (K : ℕ) : ∑ k ∈ Finset.range (K + 1), t k = r K := by
  induction K with
  | zero => simp [t]
  | succ K ih => rw [Finset.sum_range_succ, ih]; simp [t]

lemma sqrt2_lt_two : Real.sqrt 2 < 2 := by
  rw [show (2:ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq]; norm_num]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma one_lt_sqrt2 : 1 < Real.sqrt 2 := by
  rw [show (1:ℝ) = Real.sqrt (1 ^ 2) by rw [Real.sqrt_sq]; norm_num]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma t_bound (k : ℕ) : |((t k : ℚ) : ℝ)| ≤ 2 * (k + 1) / (k.factorial : ℝ) := by
  cases k with
  | zero =>
    simp only [t, Nat.factorial_zero, Nat.cast_one, CharP.cast_eq_zero, zero_add, mul_one, div_one]
    have h1 := r_le 0
    have h2 := r_gt 0
    simp at h2
    rw [abs_le]; constructor <;> nlinarith [one_lt_sqrt2, sqrt2_lt_two]
  | succ k =>
    simp only [t]
    push_cast
    have h1 := r_le (k + 1)
    have h2 := r_gt (k + 1)
    have h3 := r_le k
    have h4 := r_gt k
    have hf : (0 : ℝ) < k.factorial := by positivity
    have hfs : ((k + 1).factorial : ℝ) = (k + 1) * k.factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    have e1 : 1 / ((k + 1).factorial : ℝ) ≤ 1 / (k.factorial : ℝ) := by
      rw [hfs]; apply one_div_le_one_div_of_le hf; nlinarith
    have e2 : 1 / (k.factorial : ℝ) ≤ 2 * ((k : ℝ) + 1 + 1) / ((k + 1).factorial : ℝ) := by
      rw [hfs, div_le_div_iff₀ hf (by positivity)]; nlinarith
    rw [abs_le]; constructor <;> linarith

lemma good_c : Good c 2 1 := by
  intro k
  unfold c
  push_cast
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 ^ k), div_le_iff₀ (by positivity)]
  have h := t_bound k
  have hk : ((k : ℝ) + 1) ≤ 2 ^ k := by
    have := Nat.lt_two_pow_self (n := k)
    exact_mod_cast this
  have hf : (0 : ℝ) < k.factorial := by positivity
  calc |((t k : ℚ) : ℝ)| ≤ 2 * (k + 1) / (k.factorial : ℝ) := h
    _ ≤ 2 * 2 ^ k / (k.factorial : ℝ) := by gcongr
    _ = 2 * 1 ^ k / (k.factorial : ℝ) * 2 ^ k := by ring

lemma t_summable : Summable (fun k => ((t k : ℚ) : ℝ)) := by
  refine Summable.of_norm_bounded (g := fun k => 4 * (2 ^ k / (k.factorial : ℝ)))
    ((Real.summable_pow_div_factorial (2:ℝ)).mul_left 4) (fun k => ?_)
  rw [Real.norm_eq_abs]
  have h := t_bound k
  have hk : ((k : ℝ) + 1) ≤ 2 ^ k := by
    have := Nat.lt_two_pow_self (n := k)
    exact_mod_cast this
  calc |((t k : ℚ) : ℝ)| ≤ 2 * (k + 1) / (k.factorial : ℝ) := h
    _ ≤ 2 * 2 ^ k / (k.factorial : ℝ) := by gcongr
    _ ≤ 4 * (2 ^ k / (k.factorial : ℝ)) := by
        rw [mul_div_assoc]; gcongr; norm_num

lemma t_hasSum : HasSum (fun k => ((t k : ℚ) : ℝ)) (Real.sqrt 2) := by
  rw [t_summable.hasSum_iff_tendsto_nat]
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have e : ∀ K, ∑ i ∈ Finset.range (K + 1), ((t i : ℚ) : ℝ) = ((r K : ℚ) : ℝ) := by
    intro K; rw [← sum_t K]; push_cast; rfl
  simp_rw [e]
  have hlow : Filter.Tendsto (fun K : ℕ => Real.sqrt 2 - 1 / (K.factorial : ℝ)) Filter.atTop
      (nhds (Real.sqrt 2)) := by
    have h0 : Filter.Tendsto (fun K : ℕ => 1 / (K.factorial : ℝ)) Filter.atTop (nhds 0) := by
      have : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ))) Filter.atTop (nhds 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      refine squeeze_zero' (Filter.Eventually.of_forall (fun K => by positivity))
        (Filter.eventually_atTop.2 ⟨1, fun K hK => ?_⟩) this
      apply one_div_le_one_div_of_le (by exact_mod_cast hK)
      exact_mod_cast Nat.self_le_factorial K
    simpa using h0.const_sub (Real.sqrt 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun K => (r_gt K).le) (fun K => r_le K)

/-- `A y = ∑ c_k y^k`, an entire function with `A 2 = √2`. -/
noncomputable def A (y : ℂ) : ℂ := ∑' k, (c k : ℂ) * y ^ k

lemma A_two : A 2 = (Real.sqrt 2 : ℂ) := by
  have h := Complex.hasSum_ofReal.mpr t_hasSum
  have e : ∀ k, (((t k : ℚ) : ℝ) : ℂ) = (c k : ℂ) * 2 ^ k := by
    intro k; unfold c; push_cast; field_simp
  simp_rw [e] at h
  exact h.tsum_eq


/-! ### the quotient `(A(y)^2 - y)/(y - 2)` -/

noncomputable def E (m : ℕ) : ℚ := conv c m - (if m = 1 then 1 else 0)

lemma good_E : Good E 5 4 := by
  intro m
  have h := good_conv c 2 1 (by norm_num) (by norm_num) good_c m
  unfold E
  push_cast
  have hf : (0 : ℝ) < m.factorial := by positivity
  split_ifs with hm
  · subst hm
    have h1 : |(conv c 1 : ℝ)| ≤ 16 := by norm_num at h; linarith
    simp only [Rat.cast_one]
    calc |(conv c 1 : ℝ) - 1| ≤ |(conv c 1 : ℝ)| + |(1 : ℝ)| := abs_sub _ _
      _ ≤ 5 * 4 ^ 1 / ((1 : ℕ).factorial : ℝ) := by norm_num; linarith
  · simp only [Rat.cast_zero, sub_zero]
    calc |(conv c m : ℝ)| ≤ 2 ^ 2 * (4 * 1) ^ m / (m.factorial : ℝ) := h
      _ ≤ 5 * 4 ^ m / (m.factorial : ℝ) := by
          gcongr <;> norm_num

lemma E_hasSum (y : ℂ) : HasSum (fun m => (E m : ℂ) * y ^ m) (A y ^ 2 - y) := by
  have h1 := conv_hasSum c 2 1 (by norm_num) (by norm_num) good_c y
  have h2 : HasSum (fun m : ℕ => (if m = 1 then y else 0)) y := hasSum_ite_eq 1 y
  have key : (fun m => (E m : ℂ) * y ^ m)
      = (fun m => (conv c m : ℂ) * y ^ m - (if m = 1 then y else 0)) := by
    funext m
    unfold E
    split_ifs with hm
    · subst hm; push_cast; ring
    · push_cast; ring
  rw [key]
  exact h1.sub h2

lemma E_summable2 : Summable (fun m => (E m : ℂ) * 2 ^ m) :=
  (good_summable E 5 4 good_E 2).of_norm

lemma E_sum_zero : ∑' m, (E m : ℂ) * 2 ^ m = 0 := by
  rw [(E_hasSum 2).tsum_eq, A_two, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  push_cast; ring

noncomputable def b : ℕ → ℚ
  | 0 => - E 0 / 2
  | (j + 1) => (b j - E (j + 1)) / 2

noncomputable def T (j : ℕ) : ℂ := ∑' m, (E (m + j + 1) : ℂ) * 2 ^ (m + j + 1)

lemma T_summable (j : ℕ) : Summable (fun m => (E (m + j + 1) : ℂ) * 2 ^ (m + j + 1)) := by
  have := (summable_nat_add_iff (j + 1)).mpr E_summable2
  have e : ∀ m : ℕ, m + j + 1 = m + (j + 1) := fun m => by omega
  simp only [e]
  exact this

lemma T_succ (j : ℕ) : T j = (E (j + 1) : ℂ) * 2 ^ (j + 1) + T (j + 1) := by
  unfold T
  rw [(T_summable j).tsum_eq_zero_add]
  have e : ∀ m : ℕ, m + 1 + j + 1 = m + (j + 1) + 1 := fun m => by omega
  simp only [e, zero_add]

lemma T_zero : (E 0 : ℂ) + T 0 = 0 := by
  have h := E_sum_zero
  rw [E_summable2.tsum_eq_zero_add] at h
  unfold T
  simpa using h

lemma b_eq (j : ℕ) : (b j : ℂ) = T j / 2 ^ (j + 1) := by
  induction j with
  | zero =>
    simp only [b]
    have := T_zero
    push_cast
    have e : (E 0 : ℂ) = - T 0 := by linear_combination this
    rw [e]; ring
  | succ j ih =>
    simp only [b]
    push_cast
    rw [ih, T_succ j]
    field_simp
    ring

lemma real_tail_le : ∑' m : ℕ, (8 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) ≤ Real.exp 8 := by
  have h := (exp_hasSum 8)
  have hs := Real.summable_pow_div_factorial (8 : ℝ)
  rw [← h.tsum_eq, hs.tsum_eq_zero_add]
  simp

lemma good_b : Good b (5 * Real.exp 8) 4 := by
  intro j
  have hT : ‖T j‖ ≤ 5 * (8 ^ j / (j.factorial : ℝ)) * Real.exp 8 := by
    unfold T
    have hs8 : Summable (fun m : ℕ => (8 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) :=
      (summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial (8 : ℝ))
    have hterm : ∀ m : ℕ, ‖(E (m + j + 1) : ℂ) * 2 ^ (m + j + 1)‖ ≤
        5 * (8 ^ j / (j.factorial : ℝ)) * ((8 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
      intro m
      have h1 := good_norm_le E 5 4 good_E 2 (m + j + 1)
      have h2 : ((m + j + 1).factorial : ℝ) ≥ (j.factorial : ℝ) * ((m + 1).factorial : ℝ) := by
        have := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add j (m + 1))
        have e : j + (m + 1) = m + j + 1 := by omega
        rw [e] at this
        exact_mod_cast this
      have hn : ‖(2 : ℂ)‖ = 2 := by simp
      rw [hn] at h1
      calc ‖(E (m + j + 1) : ℂ) * 2 ^ (m + j + 1)‖
          ≤ 5 * ((4 * 2) ^ (m + j + 1) / ((m + j + 1).factorial : ℝ)) := h1
        _ ≤ 5 * ((8 : ℝ) ^ (m + j + 1) / ((j.factorial : ℝ) * ((m + 1).factorial : ℝ))) := by
            norm_num
            gcongr
        _ = 5 * (8 ^ j / (j.factorial : ℝ)) * ((8 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
            rw [show m + j + 1 = j + (m + 1) by omega, pow_add]
            field_simp
    calc ‖∑' m, (E (m + j + 1) : ℂ) * 2 ^ (m + j + 1)‖
        ≤ ∑' m, ‖(E (m + j + 1) : ℂ) * 2 ^ (m + j + 1)‖ :=
          norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
            (hs8.mul_left _))
      _ ≤ ∑' m : ℕ, 5 * (8 ^ j / (j.factorial : ℝ)) * ((8 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) :=
          Summable.tsum_le_tsum hterm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
            (hs8.mul_left _)) (hs8.mul_left _)
      _ = 5 * (8 ^ j / (j.factorial : ℝ)) * ∑' m : ℕ, (8 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) :=
          tsum_mul_left
      _ ≤ 5 * (8 ^ j / (j.factorial : ℝ)) * Real.exp 8 := by
          gcongr
          exact real_tail_le
  have hb : |((b j : ℚ) : ℝ)| = ‖T j‖ / 2 ^ (j + 1) := by
    have := congrArg norm (b_eq j)
    rw [norm_div, norm_pow] at this
    simp only [Complex.norm_ratCast, RCLike.norm_ofNat] at this
    rw [← this]
  rw [hb, div_le_iff₀ (by positivity)]
  have hf : (0 : ℝ) < j.factorial := by positivity
  calc ‖T j‖ ≤ 5 * (8 ^ j / (j.factorial : ℝ)) * Real.exp 8 := hT
    _ ≤ 5 * Real.exp 8 * 4 ^ j / (j.factorial : ℝ) * 2 ^ (j + 1) := by
        rw [show (8 : ℝ) ^ j = 4 ^ j * 2 ^ j by rw [← mul_pow]; norm_num, pow_succ]
        have : (0 : ℝ) ≤ 4 ^ j * 2 ^ j / (j.factorial : ℝ) * Real.exp 8 := by positivity
        have e : 5 * Real.exp 8 * 4 ^ j / (j.factorial : ℝ) * (2 ^ j * 2)
            = 2 * (5 * (4 ^ j * 2 ^ j / (j.factorial : ℝ)) * Real.exp 8) := by ring
        rw [e]
        nlinarith

noncomputable def KK (y : ℂ) : ℂ := ∑' j, (b j : ℂ) * y ^ j

lemma KK_identity (y : ℂ) : (y - 2) * KK y = A y ^ 2 - y := by
  have hb := good_hasSum b _ _ good_b y
  have h1 : HasSum (fun m => (b m : ℂ) * y ^ (m + 1)) (y * KK y) := by
    have := hb.mul_left y
    have key : (fun m => (b m : ℂ) * y ^ (m + 1)) = (fun m => y * ((b m : ℂ) * y ^ m)) := by
      funext m; ring
    rw [key]; exact this
  have h2 : HasSum (fun m => (b (m + 1) : ℂ) * y ^ (m + 1)) (KK y - (b 0 : ℂ)) := by
    have := (hasSum_nat_add_iff' 1).mpr hb
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at this
    exact this
  have h3 : HasSum (fun m => (E (m + 1) : ℂ) * y ^ (m + 1)) (y * KK y - 2 * (KK y - (b 0 : ℂ))) := by
    have := h1.sub (h2.mul_left 2)
    have key : (fun m => (E (m + 1) : ℂ) * y ^ (m + 1))
        = (fun m => (b m : ℂ) * y ^ (m + 1) - 2 * ((b (m + 1) : ℂ) * y ^ (m + 1))) := by
      funext m
      have e : (E (m + 1) : ℂ) = (b m : ℂ) - 2 * (b (m + 1) : ℂ) := by
        rw [show b (m + 1) = (b m - E (m + 1)) / 2 from rfl]; push_cast; ring
      rw [e]; ring
    rw [key]; exact this
  have h4 : HasSum (fun m => (E m : ℂ) * y ^ m) ((y - 2) * KK y) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
    have e : (b 0 : ℂ) = - (E 0 : ℂ) / 2 := by
      rw [show b 0 = - E 0 / 2 from rfl]; push_cast; ring
    have v : (y - 2) * KK y - (E 0 : ℂ) = y * KK y - 2 * (KK y - (b 0 : ℂ)) := by
      rw [e]; ring
    rw [v]; exact h3
  exact h4.unique (E_hasSum y)

/-! ### even extension of coefficient sequences -/

def ev (a : ℕ → ℚ) (n : ℕ) : ℚ := if Even n then a (n / 2) else 0

lemma ev_hasSum (a : ℕ → ℚ) (S : ℂ → ℂ) (h : ∀ y, HasSum (fun k => (a k : ℂ) * y ^ k) (S y))
    (z : ℂ) : HasSum (fun n => (ev a n : ℂ) * z ^ n) (S (z ^ 2)) := by
  have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun x y hxy => by simpa using hxy
  rw [← hinj.hasSum_iff]
  · convert h (z ^ 2) using 1
    funext k
    simp only [Function.comp, ev]
    rw [if_pos (even_two_mul k), show 2 * k / 2 = k by omega, pow_mul]
  · intro n hn
    simp only [Set.mem_range, not_exists] at hn
    have : ¬ Even n := by
      rintro ⟨k, hk⟩; exact hn k (by omega)
    simp [ev, this]


/-! ### order bounds -/

lemma order_two (K L : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ r : ℝ, 0 ≤ r → K * Real.exp (L * r ^ 2) + r ≤ C * Real.exp (r ^ ((2 : ℝ) + ε)) := by
  set R : ℝ := (L + 1) ^ ε⁻¹ with hR
  have hR0 : 0 ≤ R := by positivity
  refine ⟨(K + 1) * Real.exp ((L + 1) * R ^ 2), fun r hr => ?_⟩
  have h1 : r ≤ Real.exp ((L + 1) * r ^ 2) := by
    have := Real.add_one_le_exp ((L + 1) * r ^ 2)
    nlinarith [sq_nonneg (r - 1)]
  have h2 : Real.exp (L * r ^ 2) ≤ Real.exp ((L + 1) * r ^ 2) := by
    apply Real.exp_le_exp.2; nlinarith [sq_nonneg r]
  have h3 : Real.exp ((L + 1) * r ^ 2) ≤ Real.exp ((L + 1) * R ^ 2) * Real.exp (r ^ ((2 : ℝ) + ε)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hpos : 0 ≤ r ^ ((2 : ℝ) + ε) := by positivity
    rcases le_or_gt r R with hrR | hrR
    · have : r ^ 2 ≤ R ^ 2 := by gcongr
      nlinarith
    · have hr0 : 0 < r := lt_of_le_of_lt hR0 hrR
      have hRe : R ^ ε = L + 1 := by
        rw [hR, ← Real.rpow_mul (by linarith), inv_mul_cancel₀ hε.ne', Real.rpow_one]
      have hre : L + 1 ≤ r ^ ε := by
        rw [← hRe]; exact Real.rpow_le_rpow hR0 hrR.le hε.le
      have hsplit : r ^ ((2 : ℝ) + ε) = r ^ 2 * r ^ ε := by
        rw [Real.rpow_add hr0, Real.rpow_two]
      rw [hsplit]
      have : 0 ≤ (L + 1) * R ^ 2 := by positivity
      nlinarith [sq_nonneg r]
  calc K * Real.exp (L * r ^ 2) + r ≤ K * Real.exp ((L + 1) * r ^ 2) + Real.exp ((L + 1) * r ^ 2) := by
        gcongr
    _ = (K + 1) * Real.exp ((L + 1) * r ^ 2) := by ring
    _ ≤ (K + 1) * (Real.exp ((L + 1) * R ^ 2) * Real.exp (r ^ ((2 : ℝ) + ε))) := by gcongr
    _ = _ := by ring

/-! ### the three functions -/

noncomputable def Ff (z : ℂ) : ℂ := A (z ^ 2) - z
noncomputable def Gf (z : ℂ) : ℂ := A (z ^ 2) + z
noncomputable def Hf (z : ℂ) : ℂ := KK (z ^ 2)

lemma A_hasSum (y : ℂ) : HasSum (fun k => (c k : ℂ) * y ^ k) (A y) := good_hasSum c 2 1 good_c y

lemma A_norm (z : ℂ) : ‖A (z ^ 2)‖ ≤ 2 * Real.exp (1 * ‖z‖ ^ 2) := by
  have := good_tsum_le c 2 1 good_c (z ^ 2)
  rw [norm_pow] at this
  exact this

lemma single_hasSum (z : ℂ) :
    HasSum (fun n : ℕ => (((if n = 1 then 1 else 0 : ℚ)) : ℂ) * z ^ n) z := by
  have key : (fun n : ℕ => (((if n = 1 then 1 else 0 : ℚ)) : ℂ) * z ^ n)
      = (fun n : ℕ => if n = 1 then z else 0) := by
    funext n; split_ifs with h <;> simp [h]
  rw [key]; exact hasSum_ite_eq 1 z

lemma Ff_mem : Ff ∈ R 2 := by
  refine ⟨⟨fun n => ev c n - (if n = 1 then 1 else 0), fun z => ?_⟩, fun ε hε => ?_⟩
  · have h1 := ev_hasSum c A A_hasSum z
    have h2 := single_hasSum z
    have key : (fun n => ((ev c n - (if n = 1 then 1 else 0) : ℚ) : ℂ) * z ^ n)
        = (fun n => (ev c n : ℂ) * z ^ n - (((if n = 1 then 1 else 0 : ℚ)) : ℂ) * z ^ n) := by
      funext n; push_cast; ring
    rw [key]; exact h1.sub h2
  · obtain ⟨C, hC⟩ := order_two 2 1 (by norm_num) (by norm_num) ε hε
    refine ⟨C, fun z => ?_⟩
    calc ‖Ff z‖ ≤ ‖A (z ^ 2)‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ 2 * Real.exp (1 * ‖z‖ ^ 2) + ‖z‖ := by gcongr; exact A_norm z
      _ ≤ C * Real.exp (‖z‖ ^ ((2 : ℝ) + ε)) := hC ‖z‖ (norm_nonneg _)

lemma Gf_mem : Gf ∈ R 2 := by
  refine ⟨⟨fun n => ev c n + (if n = 1 then 1 else 0), fun z => ?_⟩, fun ε hε => ?_⟩
  · have h1 := ev_hasSum c A A_hasSum z
    have h2 := single_hasSum z
    have key : (fun n => ((ev c n + (if n = 1 then 1 else 0) : ℚ) : ℂ) * z ^ n)
        = (fun n => (ev c n : ℂ) * z ^ n + (((if n = 1 then 1 else 0 : ℚ)) : ℂ) * z ^ n) := by
      funext n; push_cast; ring
    rw [key]; exact h1.add h2
  · obtain ⟨C, hC⟩ := order_two 2 1 (by norm_num) (by norm_num) ε hε
    refine ⟨C, fun z => ?_⟩
    calc ‖Gf z‖ ≤ ‖A (z ^ 2)‖ + ‖z‖ := norm_add_le _ _
      _ ≤ 2 * Real.exp (1 * ‖z‖ ^ 2) + ‖z‖ := by gcongr; exact A_norm z
      _ ≤ C * Real.exp (‖z‖ ^ ((2 : ℝ) + ε)) := hC ‖z‖ (norm_nonneg _)

lemma Hf_mem : Hf ∈ R 2 := by
  refine ⟨⟨fun n => ev b n, fun z => ?_⟩, fun ε hε => ?_⟩
  · exact ev_hasSum b KK (fun y => good_hasSum b _ _ good_b y) z
  · obtain ⟨C, hC⟩ := order_two (5 * Real.exp 8) 4 (by positivity) (by norm_num) ε hε
    refine ⟨C, fun z => ?_⟩
    have h := good_tsum_le b _ _ good_b (z ^ 2)
    rw [norm_pow] at h
    calc ‖Hf z‖ ≤ 5 * Real.exp 8 * Real.exp (4 * ‖z‖ ^ 2) := h
      _ ≤ 5 * Real.exp 8 * Real.exp (4 * ‖z‖ ^ 2) + ‖z‖ := by linarith [norm_nonneg z]
      _ ≤ C * Real.exp (‖z‖ ^ ((2 : ℝ) + ε)) := hC ‖z‖ (norm_nonneg _)

lemma irred : Irreducible (Polynomial.X ^ 2 - Polynomial.C 2 : Polynomial ℚ) := by
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
  intro q hq
  have h1 : ((q : ℝ)) ^ 2 = 2 := by exact_mod_cast hq
  have h2 : Real.sqrt 2 = ((|q| : ℚ) : ℝ) := by
    rw [← h1, Real.sqrt_sq_eq_abs]; push_cast; rfl
  exact irrational_sqrt_two.ne_rat |q| h2

lemma aeval_p (z : ℂ) :
    Polynomial.aeval z (Polynomial.X ^ 2 - Polynomial.C 2 : Polynomial ℚ) = z ^ 2 - 2 := by
  simp

lemma sqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; rfl

lemma sqrt2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero]; exact (Real.sqrt_pos.2 (by norm_num)).ne'

end OMA.MO121954

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_121954.main) := by
  intro hmain
  obtain ⟨_, hprime⟩ := hmain 2 (by norm_num) _ OMA.MO121954.irred
  have hprod : OMA.MO121954.Ff * OMA.MO121954.Gf =
      (fun z => Polynomial.aeval z (Polynomial.X ^ 2 - Polynomial.C 2 : Polynomial ℚ)) *
        OMA.MO121954.Hf := by
    funext z
    simp only [Pi.mul_apply, OMA.MO121954.aeval_p, OMA.MO121954.Ff, OMA.MO121954.Gf,
      OMA.MO121954.Hf]
    have := OMA.MO121954.KK_identity (z ^ 2)
    rw [this]; ring
  rcases hprime _ OMA.MO121954.Ff_mem _ OMA.MO121954.Gf_mem
      ⟨_, OMA.MO121954.Hf_mem, hprod⟩ with ⟨H', _, e⟩ | ⟨H', _, e⟩
  · have := congr_fun e (-((Real.sqrt 2 : ℝ) : ℂ))
    simp only [Pi.mul_apply, OMA.MO121954.aeval_p, OMA.MO121954.Ff, neg_sq,
      OMA.MO121954.sqrt2_sq, OMA.MO121954.A_two, sub_self, zero_mul, sub_neg_eq_add] at this
    have h2 : (2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 0 := by linear_combination this
    rcases mul_eq_zero.1 h2 with h | h
    · norm_num at h
    · exact OMA.MO121954.sqrt2_ne h
  · have := congr_fun e ((Real.sqrt 2 : ℝ) : ℂ)
    simp only [Pi.mul_apply, OMA.MO121954.aeval_p, OMA.MO121954.Gf,
      OMA.MO121954.sqrt2_sq, OMA.MO121954.A_two, sub_self, zero_mul] at this
    have h2 : (2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 0 := by linear_combination this
    rcases mul_eq_zero.1 h2 with h | h
    · norm_num at h
    · exact OMA.MO121954.sqrt2_ne h
