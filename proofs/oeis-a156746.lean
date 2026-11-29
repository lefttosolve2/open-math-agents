import OMAStatements.S_oeis_a156746
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Proof of OEIS A156746

We prove Sergei N. Gladkovskii's continued fraction formula for the ordinary generating function
of OEIS A156746, the numerators of the Euler polynomials `E_n(1/20)`.

## Proof outline
1. Define an integer sequence `f : ℕ → ℤ` by the recurrence for `20^n * E_n(1/20)`, show
   `eulerVal (1 / 20) n = (f n : ℚ) / 20^n`, `f n % 10 = 1`, and deduce
   `oeis_a156746Val n = f n` via coprimality with `20^n`.
2. Define the Stieltjes array `b : ℕ → ℕ → ℚ` for the hyperbolic secant EGF `ch⁻¹ * (sh * ch⁻¹)^k`,
   identify `b n 0 = 2^n * eulerVal (1/2) n`, and use the EGF shift identity
   `E (1/20) = rescale (-9/20) (exp ℚ) * E (1/2)` to express `(f n : ℚ)` as a binomial
   transform of `b k 0`.
3. Derive the Stieltjes continued fraction for the OGF `G 0 = ∑ b n 0 * X^n`, substitute
   `y = 10 * X / (1 + 9 * X)` to match `gladStep`, prove coefficient agreement of `gladFold`
   up to degree `2 * d`, and extract coefficients of `W 0 / (1 + 9 * X)` to conclude.
-/

namespace OMA.A156746Proof

open OMA.S_oeis_a156746 PowerSeries

/-! ### Part 1: Integer numerator formula for `eulerVal (1 / 20) n` -/

/-- Integer sequence `f n = 20^n * E_n(1/20)`. -/
def f : ℕ → ℤ
  | 0 => 1
  | n + 1 => 1 - ∑ k : Fin (n + 1),
      (Nat.choose (n + 1) k.val : ℤ) * 10 * 20 ^ (n - k.val) * f k.val

lemma eulerVal_eq_f_div (n : ℕ) :
    eulerVal (1 / 20 : ℚ) n = (f n : ℚ) / (20 : ℚ) ^ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [eulerVal, f]
    | succ n =>
      have hpow : (20 : ℚ) ^ (n + 1) ≠ 0 := by positivity
      rw [eq_div_iff hpow, eulerVal, f]
      push_cast
      rw [sub_mul, one_div_pow, one_div_mul_cancel hpow, mul_assoc, Finset.sum_mul]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ih k.val k.isLt]
      have hk : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
      have hpowk : (20 : ℚ) ^ k.val ≠ 0 := by positivity
      have hsplit : (20 : ℚ) ^ (n + 1) = 20 * (20 : ℚ) ^ (n - k.val) * (20 : ℚ) ^ k.val := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hk, pow_succ']
      rw [hsplit]
      field_simp [hpowk]
      ring

lemma f_mod_ten (n : ℕ) : f n % 10 = 1 := by
  cases n with
  | zero => simp [f]
  | succ n =>
    rw [f]
    have hdvd : (10 : ℤ) ∣ ∑ k : Fin (n + 1),
        (Nat.choose (n + 1) k.val : ℤ) * 10 * 20 ^ (n - k.val) * f k.val := by
      refine Finset.dvd_sum fun k _ => ?_
      exact ⟨(Nat.choose (n + 1) k.val : ℤ) * 20 ^ (n - k.val) * f k.val, by ring⟩
    obtain ⟨m, hm⟩ := hdvd
    rw [hm]
    omega

lemma f_coprime_twenty_pow (n : ℕ) : Nat.Coprime (f n).natAbs (20 ^ n) := by
  have h10 : Nat.Coprime (f n).natAbs 10 := by
    have hmod := f_mod_ten n
    have hgcd : Int.gcd (f n) 10 = 1 := by
      rw [← Int.gcd_emod, hmod]
      decide
    simpa [Int.gcd] using hgcd
  have h100 : Nat.Coprime (f n).natAbs (10 ^ 2) := h10.pow_right 2
  have h20 : Nat.Coprime (f n).natAbs 20 := h100.coprime_dvd_right (by decide : 20 ∣ 10 ^ 2)
  exact h20.pow_right n

lemma oeis_a156746Val_eq_f (n : ℕ) : oeis_a156746Val n = f n := by
  rw [oeis_a156746Val, eulerVal_eq_f_div]
  have hpos : (0 : ℤ) < (20 ^ n : ℕ) := by positivity
  have hcop : Nat.Coprime (f n).natAbs ((20 ^ n : ℕ) : ℤ).natAbs := by
    simpa using f_coprime_twenty_pow n
  have hcast : ((f n : ℚ) / (20 : ℚ) ^ n) = (f n : ℚ) / ((20 ^ n : ℕ) : ℤ) := by
    push_cast; rfl
  rw [hcast]
  exact Rat.num_div_eq_of_coprime hpos hcop

/-! ### Part 2: Basic properties of `invUnit1` -/

lemma coeff_mul_range (n : ℕ) (p₁ p₂ : PowerSeries ℚ) :
    coeff n (p₁ * p₂) = ∑ i ∈ Finset.range (n + 1), coeff i p₁ * coeff (n - i) p₂ := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i p₁ * coeff j p₂) n

lemma constantCoeff_invOneSub (g : PowerSeries ℚ) : constantCoeff (invOneSub g) = 1 := by
  simp [invOneSub, invOneSubAux]

lemma constantCoeff_invUnit1 (g : PowerSeries ℚ) : constantCoeff (invUnit1 g) = 1 :=
  constantCoeff_invOneSub _

lemma one_sub_X_mul_invOneSub (g : PowerSeries ℚ) :
    (1 - X * g) * invOneSub g = 1 := by
  ext n
  cases n with
  | zero =>
    simp [invOneSub, invOneSubAux]
  | succ n =>
    rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_succ_X_mul, coeff_mul_range]
    simp [invOneSub, invOneSubAux, coeff_one]

lemma mul_invUnit1 {g : PowerSeries ℚ} (hg : constantCoeff g = 1) :
    g * invUnit1 g = 1 := by
  have hrew : g = 1 - X * PowerSeries.mk (fun n => -coeff (n + 1) g) := by
    ext n
    cases n with
    | zero => simpa using hg
    | succ n => simp
  have hinv : invUnit1 g = invOneSub (PowerSeries.mk (fun n => -coeff (n + 1) g)) := rfl
  rw [hinv]
  nth_rw 1 [hrew]
  exact one_sub_X_mul_invOneSub _

lemma invUnit1_mul {g : PowerSeries ℚ} (hg : constantCoeff g = 1) :
    invUnit1 g * g = 1 := by
  rw [mul_comm, mul_invUnit1 hg]

lemma eq_invUnit1_of_mul_eq_one {g h : PowerSeries ℚ} (hg : constantCoeff g = 1)
    (hmul : g * h = 1) : h = invUnit1 g := by
  calc h = 1 * h := (one_mul h).symm
    _ = (invUnit1 g * g) * h := by rw [invUnit1_mul hg]
    _ = invUnit1 g * (g * h) := mul_assoc _ _ _
    _ = invUnit1 g := by rw [hmul, mul_one]

lemma coeff_eq_of_mul_coeff_eq {g h₁ h₂ : PowerSeries ℚ} {M : ℕ}
    (hg : constantCoeff g = 1)
    (heq : ∀ m ≤ M, coeff m (g * h₁) = coeff m (g * h₂)) :
    ∀ m ≤ M, coeff m h₁ = coeff m h₂ := by
  intro m hm
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have hmul := heq m hm
    rw [coeff_mul_range, coeff_mul_range, Finset.sum_range_succ', Finset.sum_range_succ'] at hmul
    simp only [Nat.sub_zero, coeff_zero_eq_constantCoeff, hg, one_mul] at hmul
    have hsum : ∑ i ∈ Finset.range m, coeff (i + 1) g * coeff (m - (i + 1)) h₁ =
        ∑ i ∈ Finset.range m, coeff (i + 1) g * coeff (m - (i + 1)) h₂ := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hlt : m - (i + 1) < m := by
        have := Finset.mem_range.mp hi
        omega
      rw [ih _ hlt (le_trans (le_of_lt hlt) hm)]
    linarith

lemma coeff_invUnit1_congr {g₁ g₂ : PowerSeries ℚ} {M : ℕ}
    (h1 : constantCoeff g₁ = 1) (h2 : constantCoeff g₂ = 1)
    (heq : ∀ m ≤ M, coeff m g₁ = coeff m g₂) :
    ∀ m ≤ M, coeff m (invUnit1 g₁) = coeff m (invUnit1 g₂) := by
  refine coeff_eq_of_mul_coeff_eq h1 fun m hm => ?_
  rw [mul_invUnit1 h1]
  have hmul : coeff m (g₁ * invUnit1 g₂) = coeff m (g₂ * invUnit1 g₂) := by
    rw [coeff_mul_range, coeff_mul_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ M := by
      have := Finset.mem_range.mp hi
      omega
    rw [heq i hi']
  rw [hmul, mul_invUnit1 h2]

/-! ### Part 3: Stieltjes array `b`, hyperbolic secant EGF, and binomial shift -/

/-- Stieltjes array `b n k` whose `k`-th column has EGF `sech(x) * tanh(x)^k`. -/
def b : ℕ → ℕ → ℚ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => -b n 1
  | n + 1, k + 1 => (k + 1 : ℚ) * b n k - (k + 2 : ℚ) * b n (k + 2)

/-- Hyperbolic cosine and sine as formal power series over `ℚ`. -/
noncomputable def ch : PowerSeries ℚ :=
  C (1 / 2 : ℚ) * (exp ℚ + rescale (-1 : ℚ) (exp ℚ))

noncomputable def sh : PowerSeries ℚ :=
  C (1 / 2 : ℚ) * (exp ℚ - rescale (-1 : ℚ) (exp ℚ))

lemma constantCoeff_rescale_eq (c : ℚ) (g : PowerSeries ℚ) :
    constantCoeff (rescale c g) = constantCoeff g := by
  rw [← coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul, coeff_zero_eq_constantCoeff]

lemma constantCoeff_ch : constantCoeff ch = 1 := by
  simp [ch, constantCoeff_exp, constantCoeff_rescale_eq]
  norm_num

lemma constantCoeff_sh : constantCoeff sh = 0 := by
  simp [sh, constantCoeff_exp, constantCoeff_rescale_eq]

lemma ch_sq_sub_sh_sq : ch ^ 2 - sh ^ 2 = 1 := by
  have hexp : exp ℚ * rescale (-1 : ℚ) (exp ℚ) = 1 := by
    have h := exp_mul_exp_eq_exp_add (A := ℚ) 1 (-1)
    simpa [rescale_one, rescale_zero] using h
  have h1 : ch ^ 2 - sh ^ 2 = (ch + sh) * (ch - sh) := by ring
  have hC2 : C (2 : ℚ) = 1 + 1 := by
    rw [← map_one C, ← map_add]
    norm_num
  have hadd : ch + sh = exp ℚ := by
    simp only [ch, sh]
    rw [← mul_add]
    have : exp ℚ + rescale (-1 : ℚ) (exp ℚ) + (exp ℚ - rescale (-1 : ℚ) (exp ℚ)) =
        C 2 * exp ℚ := by
      rw [hC2]; ring
    rw [this, ← mul_assoc, ← map_mul]
    norm_num
  have hsub : ch - sh = rescale (-1 : ℚ) (exp ℚ) := by
    simp only [ch, sh]
    rw [← mul_sub]
    have : exp ℚ + rescale (-1 : ℚ) (exp ℚ) - (exp ℚ - rescale (-1 : ℚ) (exp ℚ)) =
        C 2 * rescale (-1 : ℚ) (exp ℚ) := by
      rw [hC2]; ring
    rw [this, ← mul_assoc, ← map_mul]
    norm_num
  rw [h1, hadd, hsub, hexp]

lemma derivative_C_mul (c : ℚ) (g : PowerSeries ℚ) :
    d⁄dX ℚ (C c * g) = C c * d⁄dX ℚ g := by
  rw [Derivation.leibniz, derivative_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]

lemma derivative_rescale (c : ℚ) (g : PowerSeries ℚ) :
    d⁄dX ℚ (rescale c g) = C c * rescale c (d⁄dX ℚ g) := by
  ext n
  simp [coeff_derivative, coeff_rescale, pow_succ]
  ring

lemma derivative_ch : d⁄dX ℚ ch = sh := by
  simp only [ch, sh, derivative_C_mul, map_add, derivative_exp, derivative_rescale]
  have hneg : C (-1 : ℚ) = -1 := by simp
  rw [hneg]
  ring

lemma derivative_sh : d⁄dX ℚ sh = ch := by
  simp only [ch, sh, derivative_C_mul, map_sub, derivative_exp, derivative_rescale]
  have hneg : C (-1 : ℚ) = -1 := by simp
  rw [hneg]
  ring

noncomputable def sech : PowerSeries ℚ := invUnit1 ch

noncomputable def tanh : PowerSeries ℚ := sh * sech

lemma ch_mul_sech : ch * sech = 1 := mul_invUnit1 constantCoeff_ch

lemma derivative_sech : d⁄dX ℚ sech = -(sech * tanh) := by
  have h0 : d⁄dX ℚ (ch * sech) = 0 := by rw [ch_mul_sech, derivative_one]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_ch] at h0
  have h1 : ch * d⁄dX ℚ sech = -(sh * sech) := by linear_combination h0
  calc d⁄dX ℚ sech = (sech * ch) * d⁄dX ℚ sech := by rw [mul_comm sech ch, ch_mul_sech, one_mul]
    _ = sech * (ch * d⁄dX ℚ sech) := mul_assoc _ _ _
    _ = -(sech * tanh) := by rw [h1, tanh]; ring

lemma derivative_tanh : d⁄dX ℚ tanh = 1 - tanh ^ 2 := by
  rw [tanh, Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_sh, derivative_sech]
  have h1 : ch * sech = 1 := ch_mul_sech
  simp only [tanh]
  linear_combination h1

/-- Closed-form EGF `B k = sech * tanh^k`. -/
noncomputable def B (k : ℕ) : PowerSeries ℚ := sech * tanh ^ k

lemma derivative_B_zero : d⁄dX ℚ (B 0) = -B 1 := by
  simp [B, derivative_sech]

lemma derivative_B_succ (k : ℕ) :
    d⁄dX ℚ (B (k + 1)) = C (k + 1 : ℚ) * B k - C (k + 2 : ℚ) * B (k + 2) := by
  simp only [B]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_sech, derivative_pow,
    derivative_tanh, Nat.add_sub_cancel]
  have hcast : ((k + 1 : ℕ) : PowerSeries ℚ) = C (k + 1 : ℚ) := by simp
  have hcast2 : C (k + 2 : ℚ) = C (k + 1 : ℚ) + 1 := by
    rw [← map_one C, ← map_add]
    congr 1; ring
  rw [hcast, hcast2]
  ring

lemma coeff_B (n k : ℕ) : coeff n (B k) = b n k / (n.factorial : ℚ) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [B, b, sech, constantCoeff_invUnit1]
    | succ k => simp [B, b, tanh, constantCoeff_sh]
  | succ n ih =>
    have hder : ((n + 1 : ℕ) : ℚ) * coeff (n + 1) (B k) = coeff n (d⁄dX ℚ (B k)) := by
      rw [coeff_derivative]
      push_cast
      ring
    rw [eq_div_iff (by positivity : ((n + 1).factorial : ℚ) ≠ 0)]
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hre : coeff (n + 1) (B k) * (((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ)) =
        (n.factorial : ℚ) * (((n + 1 : ℕ) : ℚ) * coeff (n + 1) (B k)) := by ring
    rw [hre, hder]
    cases k with
    | zero =>
      rw [derivative_B_zero, map_neg, ih 1, b]
      field_simp [Nat.factorial_ne_zero]
    | succ k =>
      rw [derivative_B_succ, map_sub, coeff_C_mul, coeff_C_mul, ih k, ih (k + 2), b]
      field_simp [Nat.factorial_ne_zero]

/-- Exponential generating function of `eulerVal t`. -/
noncomputable def E (t : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => eulerVal t n / (n.factorial : ℚ))

lemma exp_add_one_mul_E (t : ℚ) :
    (exp ℚ + 1) * E t = C 2 * rescale t (exp ℚ) := by
  ext n
  cases n with
  | zero =>
    simp [E, eulerVal, constantCoeff_exp]
    norm_num
  | succ n =>
    rw [add_mul, one_mul, mul_comm (exp ℚ) (E t), map_add, coeff_mul_range,
      coeff_C_mul, coeff_rescale, coeff_exp]
    simp only [E, coeff_mk, coeff_exp, Algebra.algebraMap_self, RingHom.id_apply]
    rw [Finset.sum_range_succ, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    have hsum : ∑ i ∈ Finset.range (n + 1),
        (eulerVal t i / (i.factorial : ℚ)) * (1 / ((n + 1 - i).factorial : ℚ)) =
        (∑ k : Fin (n + 1), ((Nat.choose (n + 1) k.val : ℕ) : ℚ) * eulerVal t k.val) /
          ((n + 1).factorial : ℚ) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => ((Nat.choose (n + 1) i : ℕ) : ℚ) * eulerVal t i),
        div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hle : i ≤ n + 1 := le_of_lt (Finset.mem_range.mp hi)
      have hch := Nat.choose_mul_factorial_mul_factorial hle
      have hchQ : (Nat.choose (n + 1) i : ℚ) * (i.factorial : ℚ) * ((n + 1 - i).factorial : ℚ) =
          ((n + 1).factorial : ℚ) := by exact_mod_cast hch
      have h1 : (i.factorial : ℚ) ≠ 0 := by positivity
      have h2 : ((n + 1 - i).factorial : ℚ) ≠ 0 := by positivity
      have hchne : (Nat.choose (n + 1) i : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos hle).ne'
      rw [← hchQ]
      field_simp [h1, h2, hchne]
    rw [hsum, eulerVal]
    have h3 : ((n + 1).factorial : ℚ) ≠ 0 := by positivity
    field_simp [h3]
    ring

lemma rescale_C_eq (c r : ℚ) : rescale c (C r) = C r := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [coeff_rescale]

lemma rescale_two_E_half : rescale (2 : ℚ) (E (1 / 2 : ℚ)) = B 0 := by
  have h1 := congr_arg (rescale (2 : ℚ)) (exp_add_one_mul_E (1 / 2 : ℚ))
  simp only [map_mul, map_add, map_one, rescale_C_eq, rescale_rescale] at h1
  have h2 : (1 / 2 : ℚ) * 2 = 1 := by norm_num
  rw [h2, rescale_one, RingHom.id_apply] at h1
  have hmul : ch * rescale (2 : ℚ) (E (1 / 2 : ℚ)) = 1 := by
    have h3 := congr_arg (fun p => C (1 / 2 : ℚ) * rescale (-1 : ℚ) (exp ℚ) * p) h1
    have h4 : rescale (-1 : ℚ) (exp ℚ) * rescale (2 : ℚ) (exp ℚ) = exp ℚ := by
      have := exp_mul_exp_eq_exp_add (A := ℚ) (-1) 2
      simpa [show (-1 : ℚ) + 2 = 1 by norm_num, rescale_one] using this
    have h5 : rescale (-1 : ℚ) (exp ℚ) * exp ℚ = 1 := by
      have := exp_mul_exp_eq_exp_add (A := ℚ) (-1) 1
      simpa [rescale_one, rescale_zero] using this
    have hlhs : C (1 / 2 : ℚ) * rescale (-1 : ℚ) (exp ℚ) *
        ((rescale (2 : ℚ) (exp ℚ) + 1) * rescale (2 : ℚ) (E (1 / 2 : ℚ))) =
        ch * rescale (2 : ℚ) (E (1 / 2 : ℚ)) := by
      simp only [ch]
      calc C (1 / 2 : ℚ) * rescale (-1 : ℚ) (exp ℚ) *
            ((rescale (2 : ℚ) (exp ℚ) + 1) * rescale (2 : ℚ) (E (1 / 2 : ℚ)))
          = C (1 / 2 : ℚ) * (rescale (-1 : ℚ) (exp ℚ) * rescale (2 : ℚ) (exp ℚ) +
              rescale (-1 : ℚ) (exp ℚ)) * rescale (2 : ℚ) (E (1 / 2 : ℚ)) := by ring
        _ = C (1 / 2 : ℚ) * (exp ℚ + rescale (-1 : ℚ) (exp ℚ)) *
              rescale (2 : ℚ) (E (1 / 2 : ℚ)) := by rw [h4]
    have hrhs : C (1 / 2 : ℚ) * rescale (-1 : ℚ) (exp ℚ) * (C 2 * exp ℚ) = 1 := by
      calc C (1 / 2 : ℚ) * rescale (-1 : ℚ) (exp ℚ) * (C 2 * exp ℚ)
          = (C (1 / 2 : ℚ) * C 2) * (rescale (-1 : ℚ) (exp ℚ) * exp ℚ) := by ring
        _ = 1 * 1 := by rw [← map_mul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, map_one, h5]
        _ = 1 := one_mul 1
    rw [hlhs, hrhs] at h3
    exact h3
  have hsec := eq_invUnit1_of_mul_eq_one constantCoeff_ch hmul
  simpa [B, sech] using hsec

lemma E_shift : E (1 / 20 : ℚ) = rescale (-9 / 20 : ℚ) (exp ℚ) * E (1 / 2 : ℚ) := by
  have hmul : (exp ℚ + 1) * E (1 / 20 : ℚ) =
      (exp ℚ + 1) * (rescale (-9 / 20 : ℚ) (exp ℚ) * E (1 / 2 : ℚ)) := by
    rw [exp_add_one_mul_E, ← mul_assoc, mul_comm (exp ℚ + 1), mul_assoc, exp_add_one_mul_E]
    have hadd : rescale (-9 / 20 : ℚ) (exp ℚ) * rescale (1 / 2 : ℚ) (exp ℚ) =
        rescale (1 / 20 : ℚ) (exp ℚ) := by
      have h := exp_mul_exp_eq_exp_add (A := ℚ) (-9 / 20) (1 / 2)
      rw [show (-9 / 20 : ℚ) + 1 / 2 = 1 / 20 by norm_num] at h
      exact h
    calc C 2 * rescale (1 / 20 : ℚ) (exp ℚ)
        = C 2 * (rescale (-9 / 20 : ℚ) (exp ℚ) * rescale (1 / 2 : ℚ) (exp ℚ)) := by rw [hadd]
      _ = rescale (-9 / 20 : ℚ) (exp ℚ) * (C 2 * rescale (1 / 2 : ℚ) (exp ℚ)) := by ring
  have hne : exp ℚ + 1 ≠ 0 := by
    intro h0
    have := congr_arg constantCoeff h0
    simp [constantCoeff_exp] at this
  exact mul_left_cancel₀ hne hmul

lemma f_eq_binomial_b (n : ℕ) :
    (f n : ℚ) = ∑ k ∈ Finset.range (n + 1),
      (Nat.choose n k : ℚ) * (-9 : ℚ) ^ (n - k) * (10 : ℚ) ^ k * b k 0 := by
  have hres := congr_arg (rescale (20 : ℚ)) E_shift
  rw [map_mul, rescale_rescale] at hres
  have h20 : (-9 / 20 : ℚ) * 20 = -9 := by norm_num
  have h10 : rescale (20 : ℚ) (E (1 / 2 : ℚ)) = rescale (10 : ℚ) (B 0) := by
    rw [← rescale_two_E_half, rescale_rescale]
    norm_num
  rw [h20, h10, mul_comm] at hres
  have hcoeff := congr_arg (coeff n) hres
  rw [coeff_rescale, coeff_mul_range] at hcoeff
  simp only [E, coeff_mk, coeff_rescale, coeff_exp, coeff_B,
    Algebra.algebraMap_self, RingHom.id_apply] at hcoeff
  rw [eulerVal_eq_f_div] at hcoeff
  have hpow : (20 : ℚ) ^ n ≠ 0 := by positivity
  have hfac : (n.factorial : ℚ) ≠ 0 := by positivity
  have hlhs : (20 : ℚ) ^ n * ((f n : ℚ) / (20 : ℚ) ^ n / (n.factorial : ℚ)) =
      (f n : ℚ) / (n.factorial : ℚ) := by
    field_simp [hpow, hfac]
  rw [hlhs] at hcoeff
  refine (div_left_inj' hfac).mp ?_
  rw [hcoeff, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch := Nat.choose_mul_factorial_mul_factorial hle
  have hchQ : (Nat.choose n k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := by exact_mod_cast hch
  have h1 : (k.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((n - k).factorial : ℚ) ≠ 0 := by positivity
  have hchne : (Nat.choose n k : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hle).ne'
  rw [← hchQ]
  field_simp [h1, h2, hchne]

/-! ### Part 4: Stieltjes continued fraction for the OGF `G 0` -/

lemma b_eq_zero_of_lt {n k : ℕ} (h : n < k) : b n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [b, ih (by omega), ih (by omega)]
      ring

lemma b_diag (k : ℕ) : b k k = (k.factorial : ℚ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [b, ih, b_eq_zero_of_lt (by omega), Nat.factorial_succ]
    push_cast
    ring

/-- Ordinary generating function `G k = ∑_n b n k * X^n`. -/
noncomputable def G (k : ℕ) : PowerSeries ℚ := PowerSeries.mk (fun n => b n k)

lemma G_zero_eq : G 0 = 1 - X * G 1 := by
  ext n
  cases n with
  | zero => simp [G, b]
  | succ n => simp [G, b]

lemma G_succ_eq (k : ℕ) :
    G (k + 1) = C (k + 1 : ℚ) * (X * G k) - C (k + 2 : ℚ) * (X * G (k + 2)) := by
  ext n
  cases n with
  | zero => simp [G, b]
  | succ n =>
    rw [map_sub, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul, coeff_succ_X_mul]
    simp [G, b]

/-- Normalized OGF `U k` satisfying `G k = k! * X^k * U k` and `constantCoeff (U k) = 1`. -/
noncomputable def U (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => b (n + k) k / (k.factorial : ℚ))

lemma constantCoeff_U (k : ℕ) : constantCoeff (U k) = 1 := by
  simp only [U, constantCoeff_mk, zero_add, b_diag]
  exact div_self (by positivity)

lemma G_eq_U (k : ℕ) : G k = C (k.factorial : ℚ) * X ^ k * U k := by
  ext n
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  simp only [G, U, coeff_mk]
  split_ifs with h
  · rw [Nat.sub_add_cancel h]
    exact (mul_div_cancel₀ _ (by positivity)).symm
  · rw [mul_zero]
    exact b_eq_zero_of_lt (Nat.lt_of_not_ge h)

lemma U_zero_rec : U 0 = 1 - X ^ 2 * U 1 := by
  have h0 := G_zero_eq
  rw [G_eq_U 0, G_eq_U 1] at h0
  simpa [pow_two, mul_assoc] using h0

lemma U_succ_rec (k : ℕ) :
    U (k + 1) = U k - C (((k + 2 : ℕ) ^ 2 : ℕ) : ℚ) * X ^ 2 * U (k + 2) := by
  have h := G_succ_eq k
  rw [G_eq_U (k + 1), G_eq_U k, G_eq_U (k + 2)] at h
  have hfac1 : C (((k + 1).factorial : ℕ) : ℚ) * X ^ (k + 1) * U (k + 1) =
      C (((k + 1).factorial : ℕ) : ℚ) * X ^ (k + 1) *
        (U k - C (((k + 2 : ℕ) ^ 2 : ℕ) : ℚ) * X ^ 2 * U (k + 2)) := by
    rw [h]
    have hf1 : C (((k + 1).factorial : ℕ) : ℚ) = C (k + 1 : ℚ) * C (k.factorial : ℚ) := by
      rw [← map_mul]; congr 1; rw [Nat.factorial_succ]; push_cast; ring
    have hf2 : C (((k + 2).factorial : ℕ) : ℚ) =
        C (k + 2 : ℚ) * C (((k + 1).factorial : ℕ) : ℚ) := by
      rw [← map_mul]; congr 1; rw [Nat.factorial_succ]; push_cast; ring
    have hsq : C (((k + 2 : ℕ) ^ 2 : ℕ) : ℚ) = C (k + 2 : ℚ) * C (k + 2 : ℚ) := by
      rw [← map_mul]; congr 1; push_cast; ring
    rw [hf2, hsq]
    have hpow1 : (X : PowerSeries ℚ) ^ (k + 1) = X * X ^ k := pow_succ' X k
    have hpow3 : (X : PowerSeries ℚ) ^ (k + 1) * X ^ 2 = X * X ^ (k + 2) := by ring
    calc C (k + 1 : ℚ) * (X * (C (k.factorial : ℚ) * X ^ k * U k)) -
          C (k + 2 : ℚ) * (X * (C (k + 2 : ℚ) * C (((k + 1).factorial : ℕ) : ℚ) *
            X ^ (k + 2) * U (k + 2)))
        = C (k + 1 : ℚ) * C (k.factorial : ℚ) * (X * X ^ k) * U k -
          C (((k + 1).factorial : ℕ) : ℚ) * (C (k + 2 : ℚ) * C (k + 2 : ℚ)) *
            (X * X ^ (k + 2)) * U (k + 2) := by ring
      _ = C (((k + 1).factorial : ℕ) : ℚ) * X ^ (k + 1) * U k -
          C (((k + 1).factorial : ℕ) : ℚ) * (C (k + 2 : ℚ) * C (k + 2 : ℚ)) *
            (X ^ (k + 1) * X ^ 2) * U (k + 2) := by rw [← hf1, ← hpow1, ← hpow3]
      _ = C (((k + 1).factorial : ℕ) : ℚ) * X ^ (k + 1) *
            (U k - C (k + 2 : ℚ) * C (k + 2 : ℚ) * X ^ 2 * U (k + 2)) := by ring
  have hne : C (((k + 1).factorial : ℕ) : ℚ) * X ^ (k + 1) ≠ 0 := by
    refine mul_ne_zero ?_ (pow_ne_zero _ X_ne_zero)
    intro h0
    have h0' := congr_arg constantCoeff h0
    simp only [constantCoeff_C, map_zero] at h0'
    exact absurd h0' (by positivity)
  exact mul_left_cancel₀ hne hfac1

/-- Ratios `V k = U k / U (k - 1)` (with `V 0 = U 0 = G 0`). -/
noncomputable def V : ℕ → PowerSeries ℚ
  | 0 => U 0
  | k + 1 => U (k + 1) * invUnit1 (U k)

lemma constantCoeff_V (k : ℕ) : constantCoeff (V k) = 1 := by
  cases k with
  | zero => exact constantCoeff_U 0
  | succ k => simp [V, constantCoeff_U, constantCoeff_invUnit1]

lemma V_rec (k : ℕ) :
    (1 + C (((k + 1) ^ 2 : ℕ) : ℚ) * X ^ 2 * V (k + 1)) * V k = 1 := by
  cases k with
  | zero =>
    simp only [V, Nat.zero_add, one_pow, Nat.cast_one, map_one, one_mul]
    have h0 := U_zero_rec
    calc (1 + X ^ 2 * (U 1 * invUnit1 (U 0))) * U 0
        = U 0 + X ^ 2 * U 1 * (invUnit1 (U 0) * U 0) := by ring
      _ = U 0 + X ^ 2 * U 1 := by rw [invUnit1_mul (constantCoeff_U 0), mul_one]
      _ = 1 := by linear_combination h0
  | succ k =>
    have h := U_succ_rec k
    simp only [V]
    calc (1 + C (((k + 1 + 1) ^ 2 : ℕ) : ℚ) * X ^ 2 * (U (k + 2) * invUnit1 (U (k + 1)))) *
          (U (k + 1) * invUnit1 (U k))
        = (U (k + 1) + C (((k + 2) ^ 2 : ℕ) : ℚ) * X ^ 2 * U (k + 2) *
            (invUnit1 (U (k + 1)) * U (k + 1))) * invUnit1 (U k) := by ring
      _ = (U (k + 1) + C (((k + 2) ^ 2 : ℕ) : ℚ) * X ^ 2 * U (k + 2)) * invUnit1 (U k) := by
            rw [invUnit1_mul (constantCoeff_U (k + 1)), mul_one]
      _ = U k * invUnit1 (U k) := by
            have : U (k + 1) + C (((k + 2) ^ 2 : ℕ) : ℚ) * X ^ 2 * U (k + 2) = U k := by
              linear_combination h
            rw [this]
      _ = 1 := mul_invUnit1 (constantCoeff_U k)

/-! ### Part 5: Substitution `y = 10 * X / (1 + 9 * X)` and Gladkovskii's continued fraction -/

noncomputable def q : PowerSeries ℚ := invUnit1 (1 + C (9 : ℚ) * X)

lemma constantCoeff_one_add_nine_X : constantCoeff (1 + C (9 : ℚ) * X) = 1 := by
  simp

lemma one_add_nine_X_mul_q : (1 + C (9 : ℚ) * X) * q = 1 :=
  mul_invUnit1 constantCoeff_one_add_nine_X

noncomputable def y : PowerSeries ℚ := C (10 : ℚ) * X * q

lemma constantCoeff_y : constantCoeff y = 0 := by
  simp [y]

lemma hasSubst_y : HasSubst y := HasSubst.of_constantCoeff_zero' constantCoeff_y

/-- Substituted continued fraction tails `W k = (V k).subst y`. -/
noncomputable def W (k : ℕ) : PowerSeries ℚ := (V k).subst y

lemma constantCoeff_W (k : ℕ) : constantCoeff (W k) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, W, coeff_subst' hasSubst_y]
  have hsupp : ∀ d ≠ 0, coeff d (V k) • coeff 0 (y ^ d) = 0 := by
    intro d hd
    rw [coeff_zero_eq_constantCoeff, map_pow, constantCoeff_y, zero_pow hd, smul_zero]
  rw [finsum_eq_single _ 0 hsupp]
  simp [constantCoeff_V]

lemma gladStep_W (k : ℕ) : gladStep k (W (k + 1)) = W k := by
  let a : PowerSeries ℚ := C ((100 * (k + 1) ^ 2 : ℕ) : ℚ) * X ^ 2
  let bk : PowerSeries ℚ := (1 + C (9 : ℚ) * X) ^ 2
  have hsub := congr_arg (substAlgHom hasSubst_y) (V_rec k)
  simp only [map_mul, map_add, map_one, map_pow, substAlgHom_X, coe_substAlgHom,
    subst_C] at hsub
  have hy2 : C (((k + 1) ^ 2 : ℕ) : ℚ) * y ^ 2 = a * q ^ 2 := by
    simp only [y, a]
    have h100 : C ((100 * (k + 1) ^ 2 : ℕ) : ℚ) =
        C (((k + 1) ^ 2 : ℕ) : ℚ) * C (10 : ℚ) ^ 2 := by
      rw [← map_pow, ← map_mul]; congr 1; push_cast; ring
    rw [h100]; ring
  change (1 + C (((k + 1) ^ 2 : ℕ) : ℚ) * y ^ 2 * W (k + 1)) * W k = 1 at hsub
  rw [hy2] at hsub
  let u : PowerSeries ℚ := a + bk * invUnit1 (W (k + 1))
  have hcu : constantCoeff u = 1 := by
    simp [u, a, bk, constantCoeff_invUnit1]
  have hbkq : bk * q ^ 2 = 1 := by
    simp only [bk, ← mul_pow, one_add_nine_X_mul_q, one_pow]
  have huW : u * W k = bk * invUnit1 (W (k + 1)) := by
    have h1 : bk * invUnit1 (W (k + 1)) * (1 + a * q ^ 2 * W (k + 1)) = u := by
      calc bk * invUnit1 (W (k + 1)) * (1 + a * q ^ 2 * W (k + 1))
          = bk * invUnit1 (W (k + 1)) +
              a * (bk * q ^ 2) * (invUnit1 (W (k + 1)) * W (k + 1)) := by ring
        _ = bk * invUnit1 (W (k + 1)) + a * 1 * 1 := by
              rw [hbkq, invUnit1_mul (constantCoeff_W (k + 1))]
        _ = u := by simp [u]; ring
    calc u * W k = bk * invUnit1 (W (k + 1)) * ((1 + a * q ^ 2 * W (k + 1)) * W k) := by
            rw [← h1, mul_assoc]
      _ = bk * invUnit1 (W (k + 1)) := by rw [hsub, mul_one]
  have huW' : u * W k = u - a := by rw [huW]; simp [u]
  change 1 - a * invUnit1 u = W k
  calc 1 - a * invUnit1 u
      = (u - a) * invUnit1 u := by rw [sub_mul, mul_invUnit1 hcu]
    _ = (u * W k) * invUnit1 u := by rw [huW']
    _ = (u * invUnit1 u) * W k := by ring
    _ = W k := by rw [mul_invUnit1 hcu, one_mul]

lemma constantCoeff_gladStep (k : ℕ) (t : PowerSeries ℚ) :
    constantCoeff (gladStep k t) = 1 := by
  simp [gladStep]

lemma constantCoeff_gladFold (k d : ℕ) :
    constantCoeff (gladFold k d 1) = 1 := by
  induction d generalizing k with
  | zero => simp [gladFold]
  | succ d _ => exact constantCoeff_gladStep k _

lemma coeff_gladStep_congr (k : ℕ) {t₁ t₂ : PowerSeries ℚ} {M : ℕ}
    (h1 : constantCoeff t₁ = 1) (h2 : constantCoeff t₂ = 1)
    (heq : ∀ m ≤ M, coeff m t₁ = coeff m t₂) :
    ∀ m ≤ M + 2, coeff m (gladStep k t₁) = coeff m (gladStep k t₂) := by
  let a : PowerSeries ℚ := C ((100 * (k + 1) ^ 2 : ℕ) : ℚ) * X ^ 2
  let bk : PowerSeries ℚ := (1 + C (9 : ℚ) * X) ^ 2
  let u₁ : PowerSeries ℚ := a + bk * invUnit1 t₁
  let u₂ : PowerSeries ℚ := a + bk * invUnit1 t₂
  have hinvt := coeff_invUnit1_congr h1 h2 heq
  have hu : ∀ m ≤ M, coeff m u₁ = coeff m u₂ := by
    intro m hm
    simp only [u₁, u₂, map_add, coeff_mul_range]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hmi : m - i ≤ M := by omega
    rw [hinvt _ hmi]
  have hcu1 : constantCoeff u₁ = 1 := by simp [u₁, a, bk, constantCoeff_invUnit1]
  have hcu2 : constantCoeff u₂ = 1 := by simp [u₂, a, bk, constantCoeff_invUnit1]
  have hinvu := coeff_invUnit1_congr hcu1 hcu2 hu
  intro m hm
  change coeff m (1 - a * invUnit1 u₁) = coeff m (1 - a * invUnit1 u₂)
  simp only [map_sub, a, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs with hge
  · rw [hinvu (m - 2) (by omega)]
  · rfl

lemma coeff_gladFold_eq_W (d k : ℕ) :
    ∀ m ≤ 2 * d, coeff m (gladFold k d 1) = coeff m (W k) := by
  induction d generalizing k with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    simp [gladFold, constantCoeff_W]
  | succ d ih =>
    intro m hm
    rw [gladFold, ← gladStep_W k]
    exact coeff_gladStep_congr k (constantCoeff_gladFold (k + 1) d)
      (constantCoeff_W (k + 1)) (ih (k + 1)) m (by omega)

/-! ### Part 6: Coefficient extraction for `W 0 * q` -/

lemma coeff_q (m : ℕ) : coeff m q = (-9 : ℚ) ^ m := by
  induction m with
  | zero => simpa [q] using constantCoeff_invUnit1 (1 + C (9 : ℚ) * X)
  | succ m ih =>
    have h := congr_arg (coeff (m + 1)) one_add_nine_X_mul_q
    rw [add_mul, one_mul, map_add, mul_assoc, coeff_C_mul, coeff_succ_X_mul] at h
    simp only [coeff_one, Nat.succ_ne_zero, ↓reduceIte] at h
    rw [ih] at h
    rw [pow_succ']
    linarith

lemma sum_choose_add (k m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), Nat.choose (i + k) k =
      Nat.choose (m + (k + 1)) (k + 1) := by
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [Finset.sum_range_succ, ihm, show m + 1 + (k + 1) = (m + (k + 1)) + 1 by omega,
      Nat.choose_succ_succ, show m + 1 + k = m + (k + 1) by omega]
    ring

lemma coeff_q_pow (k m : ℕ) :
    coeff m (q ^ (k + 1)) = (Nat.choose (m + k) k : ℚ) * (-9 : ℚ) ^ m := by
  induction k generalizing m with
  | zero => simp [coeff_q]
  | succ k ih =>
    rw [pow_succ, coeff_mul_range]
    have hsum : ∑ i ∈ Finset.range (m + 1),
        coeff i (q ^ (k + 1)) * coeff (m - i) q =
        (-9 : ℚ) ^ m * ∑ i ∈ Finset.range (m + 1), (Nat.choose (i + k) k : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hle : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [ih i, coeff_q, mul_assoc, ← pow_add, Nat.add_sub_cancel' hle]
      ring
    rw [hsum]
    have hstickQ : ∑ i ∈ Finset.range (m + 1), (Nat.choose (i + k) k : ℚ) =
        (Nat.choose (m + (k + 1)) (k + 1) : ℚ) := by exact_mod_cast sum_choose_add k m
    rw [hstickQ, mul_comm]

lemma coeff_y_pow_eq_zero_of_lt {k i : ℕ} (h : i < k) : coeff i (y ^ k) = 0 := by
  have hyk : y ^ k = X ^ k * (C (10 : ℚ) * q) ^ k := by
    simp only [y]; ring
  rw [hyk, coeff_X_pow_mul']
  simp [Nat.not_le.mpr h]

lemma coeff_y_pow_mul_q {n k : ℕ} (hk : k ≤ n) :
    coeff n (y ^ k * q) = (Nat.choose n k : ℚ) * (-9 : ℚ) ^ (n - k) * (10 : ℚ) ^ k := by
  have hyk : y ^ k * q = C ((10 : ℚ) ^ k) * (X ^ k * q ^ (k + 1)) := by
    simp only [y, map_pow]; ring
  rw [hyk, coeff_C_mul, coeff_X_pow_mul', if_pos hk, coeff_q_pow, Nat.sub_add_cancel hk]
  ring

lemma coeff_W_zero_mul_q (n : ℕ) :
    coeff n (W 0 * q) = (f n : ℚ) := by
  rw [f_eq_binomial_b, coeff_mul_range]
  have hW : ∀ i ∈ Finset.range (n + 1),
      coeff i (W 0) = ∑ k ∈ Finset.range (n + 1), b k 0 * coeff i (y ^ k) := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [W, coeff_subst' hasSubst_y]
    have hV0 : V 0 = G 0 := by simp [V, G_eq_U 0]
    rw [hV0]
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp [G]
    · intro k hk
      simp only [Function.mem_support, ne_eq] at hk
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra hge
      have hlt : i < k := by omega
      exact hk (by rw [coeff_y_pow_eq_zero_of_lt hlt, smul_zero])
  have hswap : ∑ i ∈ Finset.range (n + 1), coeff i (W 0) * coeff (n - i) q =
      ∑ k ∈ Finset.range (n + 1),
        b k 0 * (∑ i ∈ Finset.range (n + 1), coeff i (y ^ k) * coeff (n - i) q) := by
    calc ∑ i ∈ Finset.range (n + 1), coeff i (W 0) * coeff (n - i) q
        = ∑ i ∈ Finset.range (n + 1),
            (∑ k ∈ Finset.range (n + 1), b k 0 * coeff i (y ^ k)) * coeff (n - i) q := by
              refine Finset.sum_congr rfl fun i hi => by rw [hW i hi]
      _ = ∑ i ∈ Finset.range (n + 1),
            ∑ k ∈ Finset.range (n + 1), b k 0 * (coeff i (y ^ k) * coeff (n - i) q) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
      _ = ∑ k ∈ Finset.range (n + 1),
            ∑ i ∈ Finset.range (n + 1), b k 0 * (coeff i (y ^ k) * coeff (n - i) q) :=
              Finset.sum_comm
      _ = ∑ k ∈ Finset.range (n + 1),
            b k 0 * (∑ i ∈ Finset.range (n + 1), coeff i (y ^ k) * coeff (n - i) q) := by
              refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  rw [hswap]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hmul : ∑ i ∈ Finset.range (n + 1), coeff i (y ^ k) * coeff (n - i) q =
      coeff n (y ^ k * q) := (coeff_mul_range n (y ^ k) q).symm
  rw [hmul, coeff_y_pow_mul_q hkn]
  ring

theorem main_proof :
    ∀ n N : ℕ, n ≤ 2 * N → PowerSeries.coeff n (gladGF N) = (oeis_a156746Val n : ℚ) := by
  intro n N hn
  rw [oeis_a156746Val_eq_f, ← coeff_W_zero_mul_q]
  change coeff n (gladFold 0 N 1 * q) = coeff n (W 0 * q)
  rw [coeff_mul_range, coeff_mul_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ 2 * N := by
    have := Finset.mem_range.mp hi
    omega
  rw [coeff_gladFold_eq_W N 0 i hi']

end OMA.A156746Proof

open OMA.A156746Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a156746.main :=
  main_proof
