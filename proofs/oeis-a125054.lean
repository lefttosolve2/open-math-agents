import OMAStatements.S_oeis_a125054
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Proof of `oeis-a125054`

Proves Peter Bala's continued-fraction generating function for the binomial transform of the
tangent numbers (OEIS A125054):
`sum_{n>=0} a(n) x^n = 1/(1-x) * (1 + 2x/(1 - 9x/(1 - 8x/(1 - 25x/(1 - 24x/...)))))`.

Proof outline:
1. Establish the bivariate Entringer identity `R(p+1, q) - R(p, q+1) = R(q, p)` to prove that
   the formal power series `tanPS(t) = sum_{k>=0} tangent(k) t^(2k+1)/(2k+1)!` satisfies
   `cosPS * tanPS = sinPS` and the differential equation `tanPS' = 1 + tanPS^2`.
2. Express `coeff n (tanPS^m)` via the tridiagonal recurrence `W n m`, giving
   `tangent k = W (2k+1) 1`.
3. Define the restricted-height recurrence `P h n i` (with `P 0 n i = W (n+1) (i+1)`) and prove
   its first-return convolution identity, yielding Stieltjes continued-fraction tails `U h`
   satisfying `U h * (1 - (h+1)(h+2) X * U (h+1)) = 1` with `coeff k (U 0) = tangent k`.
4. Substitute `Y = X * (1 - X)^(-1)` into `U h` to obtain `V h` whose binomial-transform series
   `(1 - X)^(-1) * V 0` has coefficients `a n`.
5. Define the exact infinite continued-fraction tails `H j` in terms of `V`, prove the
   two-step equivalence contraction `H j = 1 - c(j) X * (H (j+1))^(-1)` and
   `1 + 2 X * (H 0)^(-1) = V 0`, and show by induction on `d` that `T d j` agrees with `H j`
   through degree `d`.
-/

namespace OMA.P_oeis_a125054

open OMA.S_oeis_a125054

/-! ## Part 1: Entringer identity and formal tangent power series -/

private def C_seq (m : ℕ) : ℚ :=
  if m % 2 = 0 then (-1 : ℚ) ^ (m / 2) else 0

private def S_seq (m : ℕ) : ℚ :=
  if m % 2 = 1 then (-1 : ℚ) ^ (m / 2) else 0

private lemma C_seq_zero : C_seq 0 = 1 := by simp [C_seq]

private lemma S_seq_zero : S_seq 0 = 0 := by simp [S_seq]

private lemma S_seq_succ (n : ℕ) : S_seq (n + 1) = C_seq n := by
  unfold S_seq C_seq
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : (2 * k) % 2 = 0 := by omega
    have h3 : (2 * k + 1) / 2 = k := by omega
    have h4 : (2 * k) / 2 = k := by omega
    simp [h1, h2, h3, h4]
  · have h1 : (2 * k + 1 + 1) % 2 = 0 := by omega
    have h2 : (2 * k + 1) % 2 = 1 := by omega
    simp [h1, h2]

private lemma C_seq_succ (n : ℕ) : C_seq (n + 1) = -S_seq n := by
  unfold S_seq C_seq
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : (2 * k) % 2 = 0 := by omega
    simp [h1, h2]
  · have h1 : (2 * k + 1 + 1) % 2 = 0 := by omega
    have h2 : (2 * k + 1) % 2 = 1 := by omega
    have h3 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h4 : (2 * k + 1) / 2 = k := by omega
    simp [h1, h2, h3, h4, pow_succ]

private lemma sum_choose_succ (n : ℕ) (f : ℕ → ℚ) :
    ∑ a ∈ Finset.range (n + 2), ((n + 1).choose a : ℚ) * f a =
    ∑ a ∈ Finset.range (n + 1), (n.choose a : ℚ) * f a +
    ∑ a ∈ Finset.range (n + 1), (n.choose a : ℚ) * f (a + 1) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
  have hsplit : ∀ a ∈ Finset.range (n + 1),
      ((n + 1).choose (a + 1) : ℚ) * f (a + 1) =
      (n.choose (a + 1) : ℚ) * f (a + 1) + (n.choose a : ℚ) * f (a + 1) := by
    intro a _
    rw [Nat.choose_succ_succ]
    push_cast
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hshift :
      ∑ a ∈ Finset.range (n + 1), (n.choose (a + 1) : ℚ) * f (a + 1) + f 0 =
      ∑ a ∈ Finset.range (n + 1), (n.choose a : ℚ) * f a := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
  linarith

private def R (p q : ℕ) : ℚ :=
  ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
    (p.choose a : ℚ) * (q.choose b : ℚ) * C_seq (a + b) *
      (entringer (p + q - a - b) (p - a) : ℚ)

private lemma R_step (p q : ℕ) : R (p + 1) q - R p (q + 1) = R q p := by
  have hL : R (p + 1) q =
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
        (p.choose a : ℚ) * (q.choose b : ℚ) * C_seq (a + b) *
          (entringer (p + 1 + q - a - b) (p + 1 - a) : ℚ) +
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
        (p.choose a : ℚ) * (q.choose b : ℚ) * C_seq (a + 1 + b) *
          (entringer (p + q - a - b) (p - a) : ℚ) := by
    unfold R
    have := sum_choose_succ p (fun a => ∑ b ∈ Finset.range (q + 1),
      (q.choose b : ℚ) * C_seq (a + b) * (entringer (p + 1 + q - a - b) (p + 1 - a) : ℚ))
    simp only [Finset.mul_sum] at this
    have h1 : ∀ a ∈ Finset.range (p + 2),
        ∑ b ∈ Finset.range (q + 1),
          ((p + 1).choose a : ℚ) * ((q.choose b : ℚ) * C_seq (a + b) *
            (entringer (p + 1 + q - a - b) (p + 1 - a) : ℚ)) =
        ∑ b ∈ Finset.range (q + 1),
          ((p + 1).choose a : ℚ) * (q.choose b : ℚ) * C_seq (a + b) *
            (entringer (p + 1 + q - a - b) (p + 1 - a) : ℚ) := by
      intro a _; apply Finset.sum_congr rfl; intro b _; ring
    rw [← Finset.sum_congr rfl h1, this]
    congr 1
    · apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _; ring
    · apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
      have hsub1 : p + 1 + q - (a + 1) - b = p + q - a - b := by omega
      have hsub2 : p + 1 - (a + 1) = p - a := by omega
      rw [hsub1, hsub2]; ring
  have hR : R p (q + 1) =
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
        (p.choose a : ℚ) * (q.choose b : ℚ) * C_seq (a + b) *
          (entringer (p + (q + 1) - a - b) (p - a) : ℚ) +
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
        (p.choose a : ℚ) * (q.choose b : ℚ) * C_seq (a + 1 + b) *
          (entringer (p + q - a - b) (p - a) : ℚ) := by
    unfold R
    have hinner : ∀ a ∈ Finset.range (p + 1),
        ∑ b ∈ Finset.range (q + 2),
          (p.choose a : ℚ) * ((q + 1).choose b : ℚ) * C_seq (a + b) *
            (entringer (p + (q + 1) - a - b) (p - a) : ℚ) =
        ∑ b ∈ Finset.range (q + 1),
          (p.choose a : ℚ) * (q.choose b : ℚ) * C_seq (a + b) *
            (entringer (p + (q + 1) - a - b) (p - a) : ℚ) +
        ∑ b ∈ Finset.range (q + 1),
          (p.choose a : ℚ) * (q.choose b : ℚ) * C_seq (a + 1 + b) *
            (entringer (p + q - a - b) (p - a) : ℚ) := by
      intro a _
      have := sum_choose_succ q (fun b =>
        (p.choose a : ℚ) * C_seq (a + b) * (entringer (p + (q + 1) - a - b) (p - a) : ℚ))
      have h1 : ∀ b ∈ Finset.range (q + 2),
          (p.choose a : ℚ) * ((q + 1).choose b : ℚ) * C_seq (a + b) *
            (entringer (p + (q + 1) - a - b) (p - a) : ℚ) =
          ((q + 1).choose b : ℚ) * ((p.choose a : ℚ) * C_seq (a + b) *
            (entringer (p + (q + 1) - a - b) (p - a) : ℚ)) := by intro b _; ring
      rw [Finset.sum_congr rfl h1, this]
      congr 1
      · apply Finset.sum_congr rfl; intro b _; ring
      · apply Finset.sum_congr rfl; intro b _
        have hsub1 : p + (q + 1) - a - (b + 1) = p + q - a - b := by omega
        have hadd : a + (b + 1) = a + 1 + b := by omega
        rw [hsub1, hadd]; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
  rw [hL, hR, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  have hdiff :
      ∑ a ∈ Finset.range (p + 1),
        (∑ b ∈ Finset.range (q + 1),
          (p.choose a : ℚ) * (q.choose b : ℚ) * C_seq (a + b) *
            (entringer (p + 1 + q - a - b) (p + 1 - a) : ℚ) -
        ∑ b ∈ Finset.range (q + 1),
          (p.choose a : ℚ) * (q.choose b : ℚ) * C_seq (a + b) *
            (entringer (p + (q + 1) - a - b) (p - a) : ℚ)) =
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
        (p.choose a : ℚ) * (q.choose b : ℚ) * C_seq (a + b) *
          (entringer (p + q - a - b) (q - b) : ℚ) := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    have ha' : a ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hb' : b ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hn1 : p + 1 + q - a - b = (p + q - a - b) + 1 := by omega
    have hn2 : p + (q + 1) - a - b = (p + q - a - b) + 1 := by omega
    have hk1 : p + 1 - a = (p - a) + 1 := by omega
    have hnk : (p + q - a - b) - (p - a) = q - b := by omega
    rw [hn1, hn2, hk1, entringer, hnk]
    push_cast
    ring
  rw [hdiff, Finset.sum_comm]
  unfold R
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro a _
  have h1 : q + p - b - a = p + q - a - b := by omega
  have h2 : b + a = a + b := by omega
  rw [h1, h2]; ring

private lemma R_zero (q : ℕ) : R 0 q = C_seq q := by
  unfold R
  simp only [Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add,
    tsub_zero, zero_tsub]
  rw [Finset.sum_eq_single q]
  · simp [entringer]
  · intro b hb hne
    have hblt : b < q := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)) hne
    have hpos : q - b = (q - b - 1) + 1 := by omega
    rw [hpos, entringer]
    simp
  · intro hq; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self q)) hq

private lemma R_eq_aux : ∀ n p q, p + q = n →
    R p q = (if p = 0 then C_seq q else 0) + (if q = 0 then S_seq p else 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p
    induction p with
    | zero =>
      intro q _
      rw [R_zero]
      simp [S_seq_zero]
    | succ p ihp =>
      intro q hpq
      have hstep := R_step p q
      have h1 : R p (q + 1) = (if p = 0 then C_seq (q + 1) else 0) + 0 := by
        have := ihp (q + 1) (by omega)
        simpa using this
      have h2 : R q p = (if q = 0 then C_seq p else 0) + (if p = 0 then S_seq q else 0) :=
        ih (q + p) (by omega) q p rfl
      have hR : R (p + 1) q = R p (q + 1) + R q p := by linarith
      rw [hR, h1, h2]
      by_cases hp : p = 0 <;> by_cases hq : q = 0 <;> simp [hp, hq, C_seq_succ, S_seq_succ]

private lemma entringer_cos_conv (n : ℕ) :
    ∑ a ∈ Finset.range (n + 1), (n.choose a : ℚ) * C_seq a * (entringer (n - a) (n - a) : ℚ) =
    (if n = 0 then 1 else 0) + S_seq n := by
  have h := R_eq_aux n n 0 (add_zero n)
  unfold R at h
  simp only [zero_add, Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero,
    tsub_zero, ↓reduceIte, C_seq_zero] at h
  exact h

private noncomputable def cosPS : PowerSeries ℚ :=
  PowerSeries.mk fun n => C_seq n / (n.factorial : ℚ)

private noncomputable def sinPS : PowerSeries ℚ :=
  PowerSeries.mk fun n => S_seq n / (n.factorial : ℚ)

private noncomputable def tanPS : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n % 2 = 1 then (entringer n n : ℚ) / (n.factorial : ℚ) else 0

private noncomputable def dPS (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) f

private lemma coeff_dPS (n : ℕ) (f : PowerSeries ℚ) :
    PowerSeries.coeff n (dPS f) = ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) f := by
  simp [dPS]

private lemma dPS_add (f g : PowerSeries ℚ) : dPS (f + g) = dPS f + dPS g := by
  ext n; simp [coeff_dPS, mul_add]

private lemma dPS_neg (f : PowerSeries ℚ) : dPS (-f) = -dPS f := by
  ext n; simp [coeff_dPS]

private lemma dPS_one : dPS 1 = 0 := by
  ext n; simp [coeff_dPS, PowerSeries.coeff_one]

private lemma dPS_C_mul (c : ℚ) (f : PowerSeries ℚ) :
    dPS (PowerSeries.C c * f) = PowerSeries.C c * dPS f := by
  ext n; simp [coeff_dPS]; ring

private lemma dPS_mul (f g : PowerSeries ℚ) : dPS (f * g) = dPS f * g + f * dPS g := by
  ext n
  rw [coeff_dPS, PowerSeries.coeff_mul, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_dPS]
  rw [Finset.mul_sum]
  have h1 : ∀ k ∈ Finset.range (n + 2),
      ((n + 1 : ℕ) : ℚ) * (PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g) =
      (k : ℚ) * PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g +
      PowerSeries.coeff k f * ((n + 1 - k : ℕ) : ℚ) * PowerSeries.coeff (n + 1 - k) g := by
    intro k hk
    have hk' : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsum : (k : ℚ) + ((n + 1 - k : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) := by
      exact_mod_cast Nat.add_sub_of_le hk'
    rw [← hsum]; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl; intro k _
    have : n + 1 - (k + 1) = n - k := by omega
    rw [this]
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl; intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : n + 1 - k = (n - k) + 1 := by omega
    rw [hsub]; ring

private lemma dPS_pow (f : PowerSeries ℚ) :
    ∀ m : ℕ, dPS (f ^ (m + 1)) = PowerSeries.C ((m + 1 : ℕ) : ℚ) * f ^ m * dPS f
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, dPS_mul, dPS_pow f m]
    have hC : PowerSeries.C (((m + 1 + 1 : ℕ) : ℚ)) =
        PowerSeries.C ((m + 1 : ℕ) : ℚ) + 1 := by
      rw [← map_one PowerSeries.C, ← map_add]; congr 1; push_cast; ring
    rw [hC, pow_succ]
    ring

private lemma eq_of_dPS_eq {f g : PowerSeries ℚ} (h0 : PowerSeries.coeff 0 f = PowerSeries.coeff 0 g)
    (hd : dPS f = dPS g) : f = g := by
  ext n
  cases n with
  | zero => exact h0
  | succ n =>
    have h := congrArg (PowerSeries.coeff n) hd
    simp only [coeff_dPS] at h
    have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    exact mul_left_cancel₀ hne h

private lemma dPS_cosPS : dPS cosPS = -sinPS := by
  ext n
  simp only [coeff_dPS, cosPS, sinPS, PowerSeries.coeff_mk, map_neg, C_seq_succ,
    Nat.factorial_succ, Nat.cast_mul]
  have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp

private lemma dPS_sinPS : dPS sinPS = cosPS := by
  ext n
  simp only [coeff_dPS, cosPS, sinPS, PowerSeries.coeff_mk, S_seq_succ,
    Nat.factorial_succ, Nat.cast_mul]
  have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp

private lemma cosPS_sq_add_sinPS_sq : cosPS * cosPS + sinPS * sinPS = 1 := by
  apply eq_of_dPS_eq
  · simp [cosPS, sinPS, C_seq_zero, S_seq_zero]
  · rw [dPS_add, dPS_mul, dPS_mul, dPS_cosPS, dPS_sinPS, dPS_one]
    ring

private lemma cosPS_mul_tanPS : cosPS * tanPS = sinPS := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [cosPS, tanPS, sinPS, PowerSeries.coeff_mk]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hzero : ∀ a ∈ Finset.range (2 * k + 1),
        C_seq a / (a.factorial : ℚ) *
          (if (2 * k - a) % 2 = 1 then (entringer (2 * k - a) (2 * k - a) : ℚ) /
            ((2 * k - a).factorial : ℚ) else 0) = 0 := by
      intro a ha
      have ha' : a ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      by_cases hpar : a % 2 = 0
      · have : (2 * k - a) % 2 = 0 := by omega
        simp [this]
      · simp [C_seq, hpar]
    rw [Finset.sum_eq_zero hzero]
    have : (2 * k) % 2 = 0 := by omega
    simp [S_seq, this]
  · have hfact : ((2 * k + 1).factorial : ℚ) ≠ 0 := by positivity
    apply mul_right_cancel₀ hfact
    rw [Finset.sum_mul, div_mul_cancel₀ _ hfact]
    have hterm : ∀ a ∈ Finset.range (2 * k + 1 + 1),
        C_seq a / (a.factorial : ℚ) *
          (if (2 * k + 1 - a) % 2 = 1 then (entringer (2 * k + 1 - a) (2 * k + 1 - a) : ℚ) /
            ((2 * k + 1 - a).factorial : ℚ) else 0) * ((2 * k + 1).factorial : ℚ) =
        ((2 * k + 1).choose a : ℚ) * C_seq a *
          (entringer (2 * k + 1 - a) (2 * k + 1 - a) : ℚ) := by
      intro a ha
      have ha' : a ≤ 2 * k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      by_cases hpar : a % 2 = 0
      · have hodd : (2 * k + 1 - a) % 2 = 1 := by omega
        rw [if_pos hodd]
        have hch : ((2 * k + 1).choose a : ℚ) * (a.factorial : ℚ) *
            ((2 * k + 1 - a).factorial : ℚ) = ((2 * k + 1).factorial : ℚ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha'
        have hfa : (a.factorial : ℚ) ≠ 0 := by positivity
        have hfb : ((2 * k + 1 - a).factorial : ℚ) ≠ 0 := by positivity
        rw [← hch]
        field_simp
      · simp [C_seq, hpar]
    rw [Finset.sum_congr rfl hterm, entringer_cos_conv]
    simp

private lemma dPS_tanPS : dPS tanPS = 1 + tanPS ^ 2 := by
  have h1 : dPS (cosPS * tanPS) = dPS sinPS := congrArg dPS cosPS_mul_tanPS
  rw [dPS_mul, dPS_cosPS, dPS_sinPS] at h1
  have h2 : cosPS * cosPS * dPS tanPS = cosPS * cosPS * (1 + tanPS ^ 2) := by
    have hcs : cosPS * cosPS * dPS tanPS = cosPS * (cosPS * dPS tanPS) := by ring
    have hcd : cosPS * dPS tanPS = cosPS + sinPS * tanPS := by
      linear_combination h1
    rw [hcs, hcd]
    have hct : cosPS * tanPS = sinPS := cosPS_mul_tanPS
    have hsq : cosPS * cosPS + sinPS * sinPS = 1 := cosPS_sq_add_sinPS_sq
    calc cosPS * (cosPS + sinPS * tanPS)
        = cosPS * cosPS + sinPS * (cosPS * tanPS) := by ring
      _ = cosPS * cosPS + sinPS * sinPS := by rw [hct]
      _ = 1 := hsq
      _ = cosPS * cosPS + (cosPS * tanPS) ^ 2 := by rw [hct, sq]; exact hsq.symm
      _ = cosPS * cosPS * (1 + tanPS ^ 2) := by ring
  have hne : cosPS * cosPS ≠ 0 := by
    intro h0
    have := congrArg (PowerSeries.coeff 0) h0
    simp [cosPS, PowerSeries.coeff_mul, C_seq_zero] at this
  exact mul_left_cancel₀ hne h2

/-! ## Part 2: Tridiagonal array `W n m` and `tangent k = W (2k+1) 1` -/

private def W : ℕ → ℕ → ℚ
  | 0, m => if m = 0 then 1 else 0
  | _ + 1, 0 => 0
  | n + 1, m + 1 => ((m + 1 : ℕ) : ℚ) * W n m + ((m + 1 : ℕ) : ℚ) * W n (m + 2)

private lemma coeff_tanPS_pow : ∀ n m : ℕ,
    PowerSeries.coeff n (tanPS ^ m) = W n m / (n.factorial : ℚ)
  | 0, m => by
    cases m with
    | zero => simp [W]
    | succ m =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
      have h0 : PowerSeries.constantCoeff tanPS = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [tanPS]
      simp [h0, W]
  | n + 1, 0 => by
    simp [W, PowerSeries.coeff_one]
  | n + 1, m + 1 => by
    have hd : PowerSeries.coeff n (dPS (tanPS ^ (m + 1))) =
        ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) (tanPS ^ (m + 1)) :=
      coeff_dPS n (tanPS ^ (m + 1))
    rw [dPS_pow, dPS_tanPS] at hd
    have hsplit : PowerSeries.C ((m + 1 : ℕ) : ℚ) * tanPS ^ m * (1 + tanPS ^ 2) =
        PowerSeries.C ((m + 1 : ℕ) : ℚ) * tanPS ^ m +
        PowerSeries.C ((m + 1 : ℕ) : ℚ) * tanPS ^ (m + 2) := by
      rw [pow_add]; ring
    rw [hsplit, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      coeff_tanPS_pow n m, coeff_tanPS_pow n (m + 2)] at hd
    rw [W, Nat.factorial_succ, Nat.cast_mul]
    have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hnf : (n.factorial : ℚ) ≠ 0 := by positivity
    field_simp at hd ⊢
    linarith

private lemma tangent_eq_W (k : ℕ) : (tangent k : ℚ) = W (2 * k + 1) 1 := by
  have h := coeff_tanPS_pow (2 * k + 1) 1
  rw [pow_one] at h
  have hodd : (2 * k + 1) % 2 = 1 := by omega
  simp only [tanPS, PowerSeries.coeff_mk, hodd, ↓reduceIte] at h
  have hnf : ((2 * k + 1).factorial : ℚ) ≠ 0 := by positivity
  unfold tangent
  exact div_left_inj' hnf |>.mp h

/-! ## Part 3: Restricted-height recurrence `P h n i` and S-fraction tails `U h` -/

private def P (h : ℕ) : ℕ → ℕ → ℚ
  | 0, i => if i = 0 then 1 else 0
  | n + 1, 0 => ((h + 1 : ℕ) : ℚ) * P h n 1
  | n + 1, i + 1 => ((h + i + 2 : ℕ) : ℚ) * P h n i + ((h + i + 2 : ℕ) : ℚ) * P h n (i + 2)

private lemma P_zero_eq_W : ∀ n i : ℕ, P 0 n i = W (n + 1) (i + 1)
  | 0, 0 => by simp [P, W]
  | 0, i + 1 => by simp [P, W]
  | n + 1, 0 => by
    rw [P, W, W]
    simp only [zero_add, Nat.cast_one, one_mul, mul_zero]
    rw [P_zero_eq_W n 1]
  | n + 1, i + 1 => by
    rw [P, W]
    rw [P_zero_eq_W n i, P_zero_eq_W n (i + 2)]
    simp only [zero_add]

private lemma P_parity (h : ℕ) : ∀ n i : ℕ, n % 2 ≠ i % 2 → P h n i = 0
  | 0, i, hpar => by
    have hi : i ≠ 0 := by omega
    simp [P, hi]
  | n + 1, 0, hpar => by
    rw [P, P_parity h n 1 (by omega), mul_zero]
  | n + 1, i + 1, hpar => by
    rw [P, P_parity h n i (by omega), P_parity h n (i + 2) (by omega)]
    ring

private lemma P_conv (h : ℕ) : ∀ n i : ℕ,
    P h (n + 1) (i + 1) =
    ((h + 2 : ℕ) : ℚ) * ∑ r ∈ Finset.range (n + 1), P (h + 1) r i * P h (n - r) 0
  | 0, i => by
    rw [P, Finset.sum_range_one]
    cases i with
    | zero => simp [P]
    | succ i => simp [P]
  | n + 1, 0 => by
    rw [P]
    simp only [add_zero]
    rw [P_conv h n 1]
    conv_rhs => rw [Finset.sum_range_succ']
    have h0 : P (h + 1) 0 0 = 1 := by simp [P]
    rw [h0, one_mul, Nat.sub_zero]
    have hterm : ∀ r ∈ Finset.range (n + 1),
        P (h + 1) (r + 1) 0 * P h (n + 1 - (r + 1)) 0 =
        ((h + 2 : ℕ) : ℚ) * (P (h + 1) r 1 * P h (n - r) 0) := by
      intro r _
      rw [P]
      have : n + 1 - (r + 1) = n - r := by omega
      rw [this]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    ring
  | n + 1, i + 1 => by
    rw [P, P_conv h n i, P_conv h n (i + 2)]
    conv_rhs => rw [Finset.sum_range_succ']
    have h0 : P (h + 1) 0 (i + 1) = 0 := by simp [P]
    rw [h0, zero_mul, add_zero]
    have hterm : ∀ r ∈ Finset.range (n + 1),
        P (h + 1) (r + 1) (i + 1) * P h (n + 1 - (r + 1)) 0 =
        ((h + (i + 1) + 2 : ℕ) : ℚ) * (P (h + 1) r i * P h (n - r) 0) +
        ((h + (i + 1) + 2 : ℕ) : ℚ) * (P (h + 1) r (i + 2) * P h (n - r) 0) := by
      intro r _
      rw [P]
      have h1 : n + 1 - (r + 1) = n - r := by omega
      have h2 : h + 1 + i + 2 = h + (i + 1) + 2 := by omega
      rw [h1, h2]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring

private lemma P_even_rec (h k : ℕ) :
    P h (2 * (k + 1)) 0 =
    (((h + 1) * (h + 2) : ℕ) : ℚ) *
      ∑ j ∈ Finset.range (k + 1), P (h + 1) (2 * j) 0 * P h (2 * (k - j)) 0 := by
  have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  rw [h1, P, P_conv h (2 * k) 0]
  have hsum :
      ∑ r ∈ Finset.range (2 * k + 1), P (h + 1) r 0 * P h (2 * k - r) 0 =
      ∑ j ∈ Finset.range (k + 1), P (h + 1) (2 * j) 0 * P h (2 * (k - j)) 0 := by
    have hrange : ∀ m : ℕ,
        ∑ r ∈ Finset.range (2 * m + 1), P (h + 1) r 0 * P h (2 * k - r) 0 =
        ∑ j ∈ Finset.range (m + 1), P (h + 1) (2 * j) 0 * P h (2 * k - 2 * j) 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        have hr : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
        rw [hr, Finset.sum_range_succ, Finset.sum_range_succ, ihm]
        have hodd : P (h + 1) (2 * m + 1) 0 = 0 := P_parity (h + 1) (2 * m + 1) 0 (by omega)
        rw [hodd, zero_mul, add_zero]
        have heq : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
        rw [heq]
        conv_rhs => rw [Finset.sum_range_succ]
    rw [hrange k]
    apply Finset.sum_congr rfl; intro j hj
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have : 2 * k - 2 * j = 2 * (k - j) := by omega
    rw [this]
  rw [hsum]
  push_cast
  ring

private noncomputable def U (h : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => P h (2 * k) 0

private lemma coeff_U_zero (k : ℕ) : PowerSeries.coeff k (U 0) = (tangent k : ℚ) := by
  simp only [U, PowerSeries.coeff_mk, P_zero_eq_W, tangent_eq_W]

private lemma U_rec (h : ℕ) :
    U h * (1 - PowerSeries.C (((h + 1) * (h + 2) : ℕ) : ℚ) * PowerSeries.X * U (h + 1)) = 1 := by
  have h1 : U h = 1 + PowerSeries.C (((h + 1) * (h + 2) : ℕ) : ℚ) * PowerSeries.X * U (h + 1) * U h := by
    ext k
    cases k with
    | zero =>
      simp [U, P]
    | succ k =>
      simp only [map_add, PowerSeries.coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, zero_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [U, PowerSeries.coeff_mk]
      exact P_even_rec h k
  linear_combination h1

/-! ## Part 4: Binomial transform via substitution `Y = X * (1 - X)⁻¹` -/

private noncomputable def inv1mX : PowerSeries ℚ := (1 - PowerSeries.X)⁻¹

private lemma inv1mX_mul : (1 - PowerSeries.X) * inv1mX = 1 := by
  unfold inv1mX
  apply PowerSeries.mul_inv_cancel
  simp

private lemma coeff_inv1mX : ∀ m : ℕ, PowerSeries.coeff m inv1mX = 1
  | 0 => by
    have h := congrArg (PowerSeries.coeff 0) inv1mX_mul
    simp [PowerSeries.coeff_mul] at h
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact h
  | m + 1 => by
    have h := congrArg (PowerSeries.coeff (m + 1)) inv1mX_mul
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one] at h
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h
    have : PowerSeries.coeff (m + 1) inv1mX = PowerSeries.coeff m inv1mX := by linarith
    rw [this, coeff_inv1mX m]

private lemma coeff_inv1mX_pow (k : ℕ) :
    ∀ m : ℕ, PowerSeries.coeff m (inv1mX ^ (k + 1)) = ((m + k).choose k : ℚ) := by
  induction k with
  | zero =>
    intro m
    rw [zero_add, pow_one, coeff_inv1mX]
    simp
  | succ k ihk =>
    intro m
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        PowerSeries.coeff j (inv1mX ^ (k + 1)) * PowerSeries.coeff (m - j) inv1mX =
        ((j + k).choose k : ℚ) := by
      intro j _
      rw [ihk j, coeff_inv1mX, mul_one]
    rw [Finset.sum_congr rfl hterm]
    exact_mod_cast Nat.sum_range_add_choose m k

private noncomputable def Y : PowerSeries ℚ := PowerSeries.X * inv1mX

private lemma hasSubst_Y : PowerSeries.HasSubst Y :=
  PowerSeries.HasSubst.of_constantCoeff_zero (by
    change PowerSeries.constantCoeff Y = 0
    simp [Y])

private noncomputable def V (h : ℕ) : PowerSeries ℚ := PowerSeries.subst Y (U h)

private lemma constantCoeff_V (h : ℕ) : PowerSeries.constantCoeff (V h) = 1 := by
  unfold V
  have hY0 : MvPowerSeries.constantCoeff Y = 0 := by
    change PowerSeries.constantCoeff Y = 0
    simp [Y]
  have hcs := PowerSeries.constantCoeff_subst hasSubst_Y (U h)
  change PowerSeries.constantCoeff (PowerSeries.subst Y (U h)) = _ at hcs
  rw [hcs, finsum_eq_single _ 0]
  · simp [U, P]
  · intro d hd
    rw [map_pow, hY0, zero_pow hd, smul_zero]

private lemma V_rec (h : ℕ) :
    V h * ((1 - PowerSeries.X) -
      PowerSeries.C (((h + 1) * (h + 2) : ℕ) : ℚ) * PowerSeries.X * V (h + 1)) =
    1 - PowerSeries.X := by
  have hsub := congrArg (PowerSeries.substAlgHom hasSubst_Y) (U_rec h)
  simp only [map_mul, map_sub, map_one] at hsub
  have hC : PowerSeries.substAlgHom hasSubst_Y (PowerSeries.C (((h + 1) * (h + 2) : ℕ) : ℚ)) =
      PowerSeries.C (((h + 1) * (h + 2) : ℕ) : ℚ) :=
    AlgHom.commutes (PowerSeries.substAlgHom hasSubst_Y) (((h + 1) * (h + 2) : ℕ) : ℚ)
  have hX : PowerSeries.substAlgHom hasSubst_Y (PowerSeries.X : PowerSeries ℚ) = Y := by
    rw [PowerSeries.coe_substAlgHom]; exact PowerSeries.subst_X hasSubst_Y
  rw [hC, hX, PowerSeries.coe_substAlgHom] at hsub
  change V h * (1 - PowerSeries.C (((h + 1) * (h + 2) : ℕ) : ℚ) * Y * V (h + 1)) = 1 at hsub
  have hmul := congrArg (fun p => (1 - PowerSeries.X) * p) hsub
  simp only [mul_one] at hmul
  have hY : (1 - PowerSeries.X) * Y = PowerSeries.X := by
    unfold Y
    calc (1 - PowerSeries.X) * (PowerSeries.X * inv1mX)
        = PowerSeries.X * ((1 - PowerSeries.X) * inv1mX) := by ring
      _ = PowerSeries.X * 1 := by rw [inv1mX_mul]
      _ = PowerSeries.X := mul_one _
  calc V h * ((1 - PowerSeries.X) -
          PowerSeries.C (((h + 1) * (h + 2) : ℕ) : ℚ) * PowerSeries.X * V (h + 1))
      = V h * ((1 - PowerSeries.X) -
          PowerSeries.C (((h + 1) * (h + 2) : ℕ) : ℚ) * ((1 - PowerSeries.X) * Y) * V (h + 1)) := by
        rw [hY]
    _ = (1 - PowerSeries.X) * (V h * (1 - PowerSeries.C (((h + 1) * (h + 2) : ℕ) : ℚ) * Y * V (h + 1))) := by
        ring
    _ = 1 - PowerSeries.X := hmul

private lemma coeff_inv1mX_mul_V_zero (n : ℕ) :
    PowerSeries.coeff n (inv1mX * V 0) = (a n : ℚ) := by
  have hcoeff : ∀ k : ℕ,
      PowerSeries.coeff n (inv1mX * Y ^ k) = if k ≤ n then (n.choose k : ℚ) else 0 := by
    intro k
    have hpow : inv1mX * Y ^ k = PowerSeries.X ^ k * inv1mX ^ (k + 1) := by
      unfold Y; rw [mul_pow, pow_succ]; ring
    rw [hpow]
    by_cases hk : k ≤ n
    · rw [if_pos hk, PowerSeries.coeff_X_pow_mul']
      simp only [hk, ↓reduceIte, coeff_inv1mX_pow]
      have : n - k + k = n := Nat.sub_add_cancel hk
      rw [this]
    · rw [if_neg hk, PowerSeries.coeff_X_pow_mul']
      simp [hk]
  -- Expand subst via truncation at degree n
  have htrunc : PowerSeries.coeff n (inv1mX * V 0) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k (U 0) * PowerSeries.coeff n (inv1mX * Y ^ k) := by
    unfold V
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsubst : ∀ m ∈ Finset.range (n + 1),
        PowerSeries.coeff (n - m) (PowerSeries.subst Y (U 0)) =
        ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k (U 0) * PowerSeries.coeff (n - m) (Y ^ k) := by
      intro m _
      have hcs := PowerSeries.coeff_subst hasSubst_Y (U 0) (Finsupp.single () (n - m))
      change PowerSeries.coeff (n - m) (PowerSeries.subst Y (U 0)) = _ at hcs
      rw [hcs]
      rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
      · apply Finset.sum_congr rfl; intro k _
        change PowerSeries.coeff k (U 0) • PowerSeries.coeff (n - m) (Y ^ k) = _
        simp [smul_eq_mul]
      · intro k hk
        simp only [Function.mem_support, ne_eq] at hk
        rw [Finset.mem_coe, Finset.mem_range]
        by_contra hge
        have hlt : n + 1 ≤ k := Nat.le_of_not_lt hge
        have hYpow : PowerSeries.coeff (n - m) (Y ^ k) = 0 := by
          unfold Y
          rw [mul_pow, PowerSeries.coeff_X_pow_mul']
          have : ¬ k ≤ n - m := by omega
          simp [this]
        exact hk (by
          change PowerSeries.coeff k (U 0) • PowerSeries.coeff (n - m) (Y ^ k) = 0
          rw [hYpow, smul_zero])
    rw [Finset.sum_congr rfl (fun m hm => by rw [hsubst m hm, Finset.mul_sum])]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m _; ring
  rw [htrunc]
  unfold a
  push_cast
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_U_zero, hcoeff k, if_pos hk']
  ring

/-! ## Part 5: Infinite continued-fraction tails `H j` and truncation agreement -/

private noncomputable def H (j : ℕ) : PowerSeries ℚ :=
  if j % 2 = 0 then
    1 - PowerSeries.C ((2 * (j / 2) + 3 : ℕ) : ℚ) * PowerSeries.X -
      PowerSeries.C (((2 * (j / 2) + 2) * (2 * (j / 2) + 3) : ℕ) : ℚ) * PowerSeries.X *
        V (2 * (j / 2) + 2)
  else
    PowerSeries.C ((2 * (j / 2) + 3 : ℕ) : ℚ) *
      (1 + PowerSeries.C ((2 * (j / 2) + 2 : ℕ) : ℚ) * V (2 * (j / 2) + 2))⁻¹

private lemma H_even (m : ℕ) :
    H (2 * m) = 1 - PowerSeries.C ((2 * m + 3 : ℕ) : ℚ) * PowerSeries.X -
      PowerSeries.C (((2 * m + 2) * (2 * m + 3) : ℕ) : ℚ) * PowerSeries.X * V (2 * m + 2) := by
  unfold H
  have h1 : (2 * m) % 2 = 0 := by omega
  have h2 : (2 * m) / 2 = m := by omega
  simp [h1, h2]

private lemma H_odd (m : ℕ) :
    H (2 * m + 1) = PowerSeries.C ((2 * m + 3 : ℕ) : ℚ) *
      (1 + PowerSeries.C ((2 * m + 2 : ℕ) : ℚ) * V (2 * m + 2))⁻¹ := by
  unfold H
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  simp [h1, h2]

private lemma constantCoeff_denom_odd (m : ℕ) :
    PowerSeries.constantCoeff (1 + PowerSeries.C ((2 * m + 2 : ℕ) : ℚ) * V (2 * m + 2)) =
    ((2 * m + 3 : ℕ) : ℚ) := by
  simp only [map_add, map_one, map_mul, PowerSeries.constantCoeff_C, constantCoeff_V, mul_one]
  push_cast; ring

private lemma constantCoeff_H (j : ℕ) : PowerSeries.constantCoeff (H j) = 1 := by
  rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
  · rw [H_even]; simp
  · rw [H_odd, map_mul, PowerSeries.constantCoeff_C]
    have hinv : PowerSeries.constantCoeff
        (1 + PowerSeries.C ((2 * m + 2 : ℕ) : ℚ) * V (2 * m + 2))⁻¹ =
        (((2 * m + 3 : ℕ) : ℚ))⁻¹ := by
      have hne : PowerSeries.constantCoeff
          (1 + PowerSeries.C ((2 * m + 2 : ℕ) : ℚ) * V (2 * m + 2)) ≠ 0 := by
        rw [constantCoeff_denom_odd]; positivity
      have hmul := congrArg PowerSeries.constantCoeff
        (PowerSeries.mul_inv_cancel _ hne)
      rw [map_mul, map_one, constantCoeff_denom_odd] at hmul
      have hne' : ((2 * m + 3 : ℕ) : ℚ) ≠ 0 := by positivity
      exact mul_left_cancel₀ hne' (by rw [hmul, mul_inv_cancel₀ hne'])
    rw [hinv]
    have hne' : ((2 * m + 3 : ℕ) : ℚ) ≠ 0 := by positivity
    exact mul_inv_cancel₀ hne'

private lemma H_rec_even (m : ℕ) :
    H (2 * m) = 1 - PowerSeries.C (c (2 * m) : ℚ) * PowerSeries.X * (H (2 * m + 1))⁻¹ := by
  have hc : (c (2 * m) : ℚ) = ((2 * m + 3 : ℕ) : ℚ) * ((2 * m + 3 : ℕ) : ℚ) := by
    unfold c
    have h1 : (2 * m) / 2 = m := by omega
    have h2 : (2 * m) % 2 = 0 := by omega
    rw [h1, h2, Nat.sub_zero, sq]
    push_cast; ring
  have hHodd_inv : (H (2 * m + 1))⁻¹ =
      PowerSeries.C (((2 * m + 3 : ℕ) : ℚ)⁻¹) *
        (1 + PowerSeries.C ((2 * m + 2 : ℕ) : ℚ) * V (2 * m + 2)) := by
    have hmul : H (2 * m + 1) *
        (PowerSeries.C (((2 * m + 3 : ℕ) : ℚ)⁻¹) *
          (1 + PowerSeries.C ((2 * m + 2 : ℕ) : ℚ) * V (2 * m + 2))) = 1 := by
      rw [H_odd]
      have hne : PowerSeries.constantCoeff
          (1 + PowerSeries.C ((2 * m + 2 : ℕ) : ℚ) * V (2 * m + 2)) ≠ 0 := by
        rw [constantCoeff_denom_odd]; positivity
      have hinv := PowerSeries.inv_mul_cancel _ hne
      have hC : PowerSeries.C ((2 * m + 3 : ℕ) : ℚ) * PowerSeries.C (((2 * m + 3 : ℕ) : ℚ)⁻¹) = 1 := by
        rw [← map_mul, mul_inv_cancel₀ (by positivity), map_one]
      calc PowerSeries.C ((2 * m + 3 : ℕ) : ℚ) *
              (1 + PowerSeries.C ((2 * m + 2 : ℕ) : ℚ) * V (2 * m + 2))⁻¹ *
              (PowerSeries.C (((2 * m + 3 : ℕ) : ℚ)⁻¹) *
                (1 + PowerSeries.C ((2 * m + 2 : ℕ) : ℚ) * V (2 * m + 2)))
          = (PowerSeries.C ((2 * m + 3 : ℕ) : ℚ) * PowerSeries.C (((2 * m + 3 : ℕ) : ℚ)⁻¹)) *
              ((1 + PowerSeries.C ((2 * m + 2 : ℕ) : ℚ) * V (2 * m + 2))⁻¹ *
                (1 + PowerSeries.C ((2 * m + 2 : ℕ) : ℚ) * V (2 * m + 2))) := by ring
        _ = 1 * 1 := by rw [hC, hinv]
        _ = 1 := mul_one 1
    have hinvL : (H (2 * m + 1))⁻¹ * H (2 * m + 1) = 1 := by
      apply PowerSeries.inv_mul_cancel
      rw [constantCoeff_H]; norm_num
    calc (H (2 * m + 1))⁻¹
        = (H (2 * m + 1))⁻¹ * 1 := (mul_one _).symm
      _ = (H (2 * m + 1))⁻¹ * (H (2 * m + 1) *
            (PowerSeries.C (((2 * m + 3 : ℕ) : ℚ)⁻¹) *
              (1 + PowerSeries.C ((2 * m + 2 : ℕ) : ℚ) * V (2 * m + 2)))) := by rw [hmul]
      _ = ((H (2 * m + 1))⁻¹ * H (2 * m + 1)) *
            (PowerSeries.C (((2 * m + 3 : ℕ) : ℚ)⁻¹) *
              (1 + PowerSeries.C ((2 * m + 2 : ℕ) : ℚ) * V (2 * m + 2))) := by ring
      _ = PowerSeries.C (((2 * m + 3 : ℕ) : ℚ)⁻¹) *
            (1 + PowerSeries.C ((2 * m + 2 : ℕ) : ℚ) * V (2 * m + 2)) := by rw [hinvL, one_mul]
  rw [H_even, hc, hHodd_inv]
  have hC : PowerSeries.C (((2 * m + 3 : ℕ) : ℚ) * ((2 * m + 3 : ℕ) : ℚ)) *
      PowerSeries.C (((2 * m + 3 : ℕ) : ℚ)⁻¹) = PowerSeries.C ((2 * m + 3 : ℕ) : ℚ) := by
    rw [← map_mul]; congr 1
    have hne : ((2 * m + 3 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp
  have hC2 : PowerSeries.C ((2 * m + 3 : ℕ) : ℚ) * PowerSeries.C ((2 * m + 2 : ℕ) : ℚ) =
      PowerSeries.C (((2 * m + 2) * (2 * m + 3) : ℕ) : ℚ) := by
    rw [← map_mul]; congr 1; push_cast; ring
  calc 1 - PowerSeries.C ((2 * m + 3 : ℕ) : ℚ) * PowerSeries.X -
          PowerSeries.C (((2 * m + 2) * (2 * m + 3) : ℕ) : ℚ) * PowerSeries.X * V (2 * m + 2)
      = 1 - (PowerSeries.C ((2 * m + 3 : ℕ) : ℚ) * PowerSeries.X +
          (PowerSeries.C ((2 * m + 3 : ℕ) : ℚ) * PowerSeries.C ((2 * m + 2 : ℕ) : ℚ)) *
            PowerSeries.X * V (2 * m + 2)) := by rw [hC2]; ring
    _ = 1 - PowerSeries.C ((2 * m + 3 : ℕ) : ℚ) * PowerSeries.X *
          (1 + PowerSeries.C ((2 * m + 2 : ℕ) : ℚ) * V (2 * m + 2)) := by ring
    _ = 1 - (PowerSeries.C (((2 * m + 3 : ℕ) : ℚ) * ((2 * m + 3 : ℕ) : ℚ)) *
          PowerSeries.C (((2 * m + 3 : ℕ) : ℚ)⁻¹)) * PowerSeries.X *
          (1 + PowerSeries.C ((2 * m + 2 : ℕ) : ℚ) * V (2 * m + 2)) := by rw [hC]
    _ = 1 - PowerSeries.C (((2 * m + 3 : ℕ) : ℚ) * ((2 * m + 3 : ℕ) : ℚ)) * PowerSeries.X *
          (PowerSeries.C (((2 * m + 3 : ℕ) : ℚ)⁻¹) *
            (1 + PowerSeries.C ((2 * m + 2 : ℕ) : ℚ) * V (2 * m + 2))) := by ring

private lemma V_two_step (k : ℕ) :
    V (2 * k) * (1 - PowerSeries.C ((2 * k + 3 : ℕ) : ℚ) * PowerSeries.X -
      PowerSeries.C (((2 * k + 2) * (2 * k + 3) : ℕ) : ℚ) * PowerSeries.X * V (2 * k + 2) -
      PowerSeries.C ((2 * k * (2 * k + 2) : ℕ) : ℚ) * PowerSeries.X) =
    1 - PowerSeries.C ((2 * k + 3 : ℕ) : ℚ) * PowerSeries.X -
      PowerSeries.C (((2 * k + 2) * (2 * k + 3) : ℕ) : ℚ) * PowerSeries.X * V (2 * k + 2) +
      PowerSeries.C ((2 * k + 2 : ℕ) : ℚ) * PowerSeries.X := by
  set E : PowerSeries ℚ :=
    1 - PowerSeries.C ((2 * k + 3 : ℕ) : ℚ) * PowerSeries.X -
      PowerSeries.C (((2 * k + 2) * (2 * k + 3) : ℕ) : ℚ) * PowerSeries.X * V (2 * k + 2)
  have hV1 : V (2 * k + 1) * (E + PowerSeries.C ((2 * k + 2 : ℕ) : ℚ) * PowerSeries.X) =
      1 - PowerSeries.X := by
    have h := V_rec (2 * k + 1)
    have heq : (1 - PowerSeries.X) -
        PowerSeries.C (((2 * k + 1 + 1) * (2 * k + 1 + 2) : ℕ) : ℚ) * PowerSeries.X *
          V (2 * k + 1 + 1) =
        E + PowerSeries.C ((2 * k + 2 : ℕ) : ℚ) * PowerSeries.X := by
      simp only [E]
      have hC1 : PowerSeries.C ((2 * k + 3 : ℕ) : ℚ) - PowerSeries.C ((2 * k + 2 : ℕ) : ℚ) = 1 := by
        rw [← map_sub, ← map_one PowerSeries.C]; congr 1; push_cast; ring
      have hC2 : ((2 * k + 1 + 1) * (2 * k + 1 + 2) : ℕ) = (2 * k + 2) * (2 * k + 3) := by ring
      have hV2 : 2 * k + 1 + 1 = 2 * k + 2 := by omega
      rw [hC2, hV2]
      linear_combination PowerSeries.X * hC1
    rw [heq] at h
    exact h
  have hV0 := V_rec (2 * k)
  have hmul : (1 - PowerSeries.X) *
      (V (2 * k) * (E - PowerSeries.C ((2 * k * (2 * k + 2) : ℕ) : ℚ) * PowerSeries.X)) =
      (1 - PowerSeries.X) * (E + PowerSeries.C ((2 * k + 2 : ℕ) : ℚ) * PowerSeries.X) := by
    have hC : PowerSeries.C (((2 * k + 1) * (2 * k + 2) : ℕ) : ℚ) -
        PowerSeries.C ((2 * k + 2 : ℕ) : ℚ) =
        PowerSeries.C ((2 * k * (2 * k + 2) : ℕ) : ℚ) := by
      rw [← map_sub]; congr 1; push_cast; ring
    calc (1 - PowerSeries.X) *
            (V (2 * k) * (E - PowerSeries.C ((2 * k * (2 * k + 2) : ℕ) : ℚ) * PowerSeries.X))
        = V (2 * k) * ((1 - PowerSeries.X) * (E + PowerSeries.C ((2 * k + 2 : ℕ) : ℚ) * PowerSeries.X) -
            PowerSeries.C (((2 * k + 1) * (2 * k + 2) : ℕ) : ℚ) * PowerSeries.X * (1 - PowerSeries.X)) := by
          linear_combination V (2 * k) * (1 - PowerSeries.X) * PowerSeries.X * hC
      _ = V (2 * k) * ((1 - PowerSeries.X) * (E + PowerSeries.C ((2 * k + 2 : ℕ) : ℚ) * PowerSeries.X) -
            PowerSeries.C (((2 * k + 1) * (2 * k + 2) : ℕ) : ℚ) * PowerSeries.X *
              (V (2 * k + 1) * (E + PowerSeries.C ((2 * k + 2 : ℕ) : ℚ) * PowerSeries.X))) := by
          rw [hV1]
      _ = (V (2 * k) * ((1 - PowerSeries.X) -
            PowerSeries.C (((2 * k + 1) * (2 * k + 2) : ℕ) : ℚ) * PowerSeries.X * V (2 * k + 1))) *
            (E + PowerSeries.C ((2 * k + 2 : ℕ) : ℚ) * PowerSeries.X) := by ring
      _ = (1 - PowerSeries.X) * (E + PowerSeries.C ((2 * k + 2 : ℕ) : ℚ) * PowerSeries.X) := by
          rw [hV0]
  have h1mX : (1 - PowerSeries.X : PowerSeries ℚ) ≠ 0 := by
    intro h0
    have := congrArg (PowerSeries.coeff 0) h0
    simp at this
  exact mul_left_cancel₀ h1mX hmul

private lemma H_rec_odd (m : ℕ) :
    H (2 * m + 1) = 1 - PowerSeries.C (c (2 * m + 1) : ℚ) * PowerSeries.X * (H (2 * m + 2))⁻¹ := by
  have hc : (c (2 * m + 1) : ℚ) = (((2 * m + 2) * (2 * m + 4) : ℕ) : ℚ) := by
    unfold c
    have h1 : (2 * m + 1) / 2 = m := by omega
    have h2 : (2 * m + 1) % 2 = 1 := by omega
    rw [h1, h2]
    have hle : 1 ≤ (2 * m + 3) ^ 2 := by nlinarith
    rw [Nat.cast_sub hle]
    push_cast; ring
  have h2m2 : 2 * m + 2 = 2 * (m + 1) := by omega
  have hstep := V_two_step (m + 1)
  have hH2 : H (2 * m + 2) =
      1 - PowerSeries.C ((2 * (m + 1) + 3 : ℕ) : ℚ) * PowerSeries.X -
        PowerSeries.C (((2 * (m + 1) + 2) * (2 * (m + 1) + 3) : ℕ) : ℚ) * PowerSeries.X *
          V (2 * (m + 1) + 2) := by
    rw [h2m2, H_even]
  rw [← hH2] at hstep
  have hVidx : 2 * (m + 1) = 2 * m + 2 := by omega
  rw [hVidx] at hstep
  have hC1 : ((2 * m + 2) * (2 * m + 2 + 2) : ℕ) = (2 * m + 2) * (2 * m + 4) := by ring
  have hC2 : (2 * m + 2 + 2 : ℕ) = 2 * m + 4 := by omega
  rw [hC1, hC2] at hstep
  -- Multiply both sides by (1 + (2m+2) V_{2m+2}) * H_{2m+2}
  set D : PowerSeries ℚ := 1 + PowerSeries.C ((2 * m + 2 : ℕ) : ℚ) * V (2 * m + 2)
  have hD_ne : PowerSeries.constantCoeff D ≠ 0 := by
    simp only [D, constantCoeff_denom_odd]; positivity
  have hH2_ne : PowerSeries.constantCoeff (H (2 * m + 2)) ≠ 0 := by
    rw [constantCoeff_H]; norm_num
  have hkey : PowerSeries.C ((2 * m + 3 : ℕ) : ℚ) * H (2 * m + 2) =
      D * (H (2 * m + 2) - PowerSeries.C (((2 * m + 2) * (2 * m + 4) : ℕ) : ℚ) * PowerSeries.X) := by
    have hCa : PowerSeries.C ((2 * m + 3 : ℕ) : ℚ) = 1 + PowerSeries.C ((2 * m + 2 : ℕ) : ℚ) := by
      rw [← map_one PowerSeries.C, ← map_add]; congr 1; push_cast; ring
    have hCb : PowerSeries.C (((2 * m + 2) * (2 * m + 4) : ℕ) : ℚ) =
        PowerSeries.C ((2 * m + 2 : ℕ) : ℚ) * PowerSeries.C ((2 * m + 4 : ℕ) : ℚ) := by
      rw [← map_mul]; congr 1; push_cast; ring
    simp only [D]
    rw [hCa]
    linear_combination -PowerSeries.C ((2 * m + 2 : ℕ) : ℚ) * hstep + PowerSeries.X * hCb
  rw [H_odd, hc]
  have hDinv := PowerSeries.inv_mul_cancel D hD_ne
  have hH2inv := PowerSeries.mul_inv_cancel (H (2 * m + 2)) hH2_ne
  calc PowerSeries.C ((2 * m + 3 : ℕ) : ℚ) * D⁻¹
      = D⁻¹ * (PowerSeries.C ((2 * m + 3 : ℕ) : ℚ) * H (2 * m + 2)) * (H (2 * m + 2))⁻¹ := by
        calc PowerSeries.C ((2 * m + 3 : ℕ) : ℚ) * D⁻¹
            = PowerSeries.C ((2 * m + 3 : ℕ) : ℚ) * D⁻¹ * 1 := (mul_one _).symm
          _ = PowerSeries.C ((2 * m + 3 : ℕ) : ℚ) * D⁻¹ * (H (2 * m + 2) * (H (2 * m + 2))⁻¹) := by
              rw [hH2inv]
          _ = D⁻¹ * (PowerSeries.C ((2 * m + 3 : ℕ) : ℚ) * H (2 * m + 2)) * (H (2 * m + 2))⁻¹ := by
              ring
    _ = D⁻¹ * (D * (H (2 * m + 2) -
          PowerSeries.C (((2 * m + 2) * (2 * m + 4) : ℕ) : ℚ) * PowerSeries.X)) *
          (H (2 * m + 2))⁻¹ := by rw [hkey]
    _ = (D⁻¹ * D) * (H (2 * m + 2) * (H (2 * m + 2))⁻¹ -
          PowerSeries.C (((2 * m + 2) * (2 * m + 4) : ℕ) : ℚ) * PowerSeries.X *
            (H (2 * m + 2))⁻¹) := by ring
    _ = 1 - PowerSeries.C (((2 * m + 2) * (2 * m + 4) : ℕ) : ℚ) * PowerSeries.X *
          (H (2 * m + 2))⁻¹ := by rw [hDinv, hH2inv, one_mul]

private lemma H_rec (j : ℕ) :
    H j = 1 - PowerSeries.C (c j : ℚ) * PowerSeries.X * (H (j + 1))⁻¹ := by
  rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
  · exact H_rec_even m
  · exact H_rec_odd m

private lemma G_limit :
    1 + PowerSeries.C (2 : ℚ) * PowerSeries.X * (H 0)⁻¹ = V 0 := by
  have h0 := V_two_step 0
  have hH0 : H 0 = 1 - PowerSeries.C ((2 * 0 + 3 : ℕ) : ℚ) * PowerSeries.X -
      PowerSeries.C (((2 * 0 + 2) * (2 * 0 + 3) : ℕ) : ℚ) * PowerSeries.X * V (2 * 0 + 2) :=
    H_even 0
  rw [← hH0] at h0
  simp only [mul_zero, zero_mul, Nat.cast_zero, map_zero, sub_zero, zero_add, Nat.cast_ofNat] at h0
  have hH0_inv : H 0 * (H 0)⁻¹ = 1 := by
    apply PowerSeries.mul_inv_cancel
    rw [constantCoeff_H]; norm_num
  calc 1 + PowerSeries.C (2 : ℚ) * PowerSeries.X * (H 0)⁻¹
      = (H 0 + PowerSeries.C (2 : ℚ) * PowerSeries.X) * (H 0)⁻¹ := by
        rw [add_mul, hH0_inv]
    _ = (V 0 * H 0) * (H 0)⁻¹ := by rw [h0]
    _ = V 0 * (H 0 * (H 0)⁻¹) := by ring
    _ = V 0 := by rw [hH0_inv, mul_one]

private lemma coeff_mul_eq_of_le {f₁ f₂ g₁ g₂ : PowerSeries ℚ} {d : ℕ}
    (hf : ∀ k ≤ d, PowerSeries.coeff k f₁ = PowerSeries.coeff k f₂)
    (hg : ∀ k ≤ d, PowerSeries.coeff k g₁ = PowerSeries.coeff k g₂) :
    ∀ k ≤ d, PowerSeries.coeff k (f₁ * g₁) = PowerSeries.coeff k (f₂ * g₂) := by
  intro k hk
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hf i (le_trans hi' hk), hg (k - i) (by omega)]

private lemma coeff_inv_eq_of_le {f g : PowerSeries ℚ} {d : ℕ}
    (hf0 : PowerSeries.constantCoeff f = 1) (hg0 : PowerSeries.constantCoeff g = 1)
    (hfg : ∀ k ≤ d, PowerSeries.coeff k f = PowerSeries.coeff k g) :
    ∀ k ≤ d, PowerSeries.coeff k f⁻¹ = PowerSeries.coeff k g⁻¹ := by
  have hfi : f * f⁻¹ = 1 := PowerSeries.mul_inv_cancel f (by rw [hf0]; norm_num)
  have hgi : g * g⁻¹ = 1 := PowerSeries.mul_inv_cancel g (by rw [hg0]; norm_num)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have h1 := congrArg (PowerSeries.coeff k) hfi
    have h2 := congrArg (PowerSeries.coeff k) hgi
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h1 h2
    rw [Finset.sum_range_succ'] at h1 h2
    simp only [Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff, hf0, hg0, one_mul] at h1 h2
    have hsum :
        ∑ i ∈ Finset.range k, PowerSeries.coeff (i + 1) f * PowerSeries.coeff (k - (i + 1)) f⁻¹ =
        ∑ i ∈ Finset.range k, PowerSeries.coeff (i + 1) g * PowerSeries.coeff (k - (i + 1)) g⁻¹ := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i < k := Finset.mem_range.mp hi
      rw [hfg (i + 1) (by omega), ih (k - (i + 1)) (by omega) (by omega)]
    linarith

private lemma constantCoeff_T : ∀ d j : ℕ, PowerSeries.constantCoeff (T d j) = 1
  | 0, _ => by simp [T]
  | d + 1, j => by simp [T]

private lemma coeff_T_eq_H : ∀ d j k : ℕ, k ≤ d →
    PowerSeries.coeff k (T d j) = PowerSeries.coeff k (H j)
  | 0, j, k, hk => by
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_T, constantCoeff_H]
  | d + 1, j, k, hk => by
    rw [T, H_rec j]
    simp only [map_sub]
    congr 1
    cases k with
    | zero =>
      simp only [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul]
    | succ k =>
      simp only [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      congr 1
      exact coeff_inv_eq_of_le (constantCoeff_T d (j + 1)) (constantCoeff_H (j + 1))
        (fun m hm => coeff_T_eq_H d (j + 1) m hm) k (Nat.succ_le_succ_iff.mp hk)

end OMA.P_oeis_a125054

theorem OMA.solution : type_of% @OMA.S_oeis_a125054.main := by
  intro n
  refine ⟨n, fun d hd => ?_⟩
  rw [OMA.S_oeis_a125054.G]
  have hinv : ∀ k ≤ n, PowerSeries.coeff k (OMA.S_oeis_a125054.T d 0)⁻¹ =
      PowerSeries.coeff k (OMA.P_oeis_a125054.H 0)⁻¹ :=
    OMA.P_oeis_a125054.coeff_inv_eq_of_le
      (OMA.P_oeis_a125054.constantCoeff_T d 0)
      (OMA.P_oeis_a125054.constantCoeff_H 0)
      (fun k hk => OMA.P_oeis_a125054.coeff_T_eq_H d 0 k (le_trans hk hd))
  have hinner : ∀ k ≤ n,
      PowerSeries.coeff k (1 + PowerSeries.C (2 : ℚ) * PowerSeries.X * (OMA.S_oeis_a125054.T d 0)⁻¹) =
      PowerSeries.coeff k (1 + PowerSeries.C (2 : ℚ) * PowerSeries.X * (OMA.P_oeis_a125054.H 0)⁻¹) := by
    intro k hk
    cases k with
    | zero =>
      simp only [map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul]
    | succ k =>
      simp only [map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      rw [hinv k (by omega)]
  have hprod := OMA.P_oeis_a125054.coeff_mul_eq_of_le
    (f₁ := (1 - PowerSeries.X)⁻¹) (f₂ := (1 - PowerSeries.X)⁻¹)
    (fun _ _ => rfl) hinner n le_rfl
  rw [hprod, OMA.P_oeis_a125054.G_limit]
  exact OMA.P_oeis_a125054.coeff_inv1mX_mul_V_zero n
