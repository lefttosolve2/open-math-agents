import FormalConjectures.Mathoverflow.«75792»

/-!
Reduction Mathoverflow75792.complexity_two_pow.R3.
Combines an unconditional kernel proof up to exponent 45 (H1) with a reassociation normal-form
reduction for minimal counterexamples at `46 ≤ n`, splitting `2^n = x + u * v` (`1 < u, v`,
`8^(n-1) * x^3 ≤ 3^(2n-1)`) by parity of `x` into `Even x` (H2) and `Odd x` with odd factors (H3).
-/

namespace OMA.R_Mathoverflow75792_complexity_two_pow_R3

open Mathoverflow75792

/-- Finite range lower bound through `n = 45`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 45 → ∀ k < 2 * n, ¬ Mathoverflow75792.Reachable (2 ^ n) k

/-- Even-addend multiplicative normal form for `46 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 46 ≤ n → (∀ i : ℕ, 0 < i → i < n → ∀ k < 2 * i, ¬ Mathoverflow75792.Reachable (2 ^ i) k) →
    ∀ x u v a b c : ℕ, x + u * v = 2 ^ n → x ≤ u * v →
      8 ^ (n - 1) * x ^ 3 ≤ 3 ^ (2 * n - 1) → Even x → 1 < u → 1 < v →
      Mathoverflow75792.Reachable x a → Mathoverflow75792.Reachable u b →
      Mathoverflow75792.Reachable v c → 2 * n ≤ a + b + c

/-- Odd-addend multiplicative normal form for `46 ≤ n`, forcing both factors odd. -/
def H3 : Prop :=
  ∀ n : ℕ, 46 ≤ n → (∀ i : ℕ, 0 < i → i < n → ∀ k < 2 * i, ¬ Mathoverflow75792.Reachable (2 ^ i) k) →
    ∀ x u v a b c : ℕ, x + u * v = 2 ^ n → x ≤ u * v →
      8 ^ (n - 1) * x ^ 3 ≤ 3 ^ (2 * n - 1) → Odd x → 1 < u → 1 < v → Odd u → Odd v →
      Mathoverflow75792.Reachable x a → Mathoverflow75792.Reachable u b →
      Mathoverflow75792.Reachable v c → 2 * n ≤ a + b + c

lemma selfridge_cube {m k : ℕ} (h : Reachable m k) : m ^ 3 ≤ 3 ^ k := by
  have one (y B : ℕ) (hy : (y + 1) ^ 3 ≤ B * 3) : (y + 2) ^ 3 ≤ B * 9 := by
    rcases y with _ | _ | y <;> first | omega | nlinarith [Nat.zero_le (y ^ 3), Nat.zero_le (y ^ 2)]
  induction h with
  | one => decide
  | mul _ _ h1 h2 => rw [mul_pow, pow_add]; exact Nat.mul_le_mul h1 h2
  | @add x y a b hx hy h1 h2 =>
    obtain ⟨x, a, rfl, rfl⟩ := hx.dec
    obtain ⟨y, b, rfl, rfl⟩ := hy.dec
    have := Nat.one_le_pow a 3 (by decide)
    have := Nat.one_le_pow b 3 (by decide)
    rw [pow_add 3 (a + 1), pow_succ 3 a, pow_succ 3 b] at *
    generalize 3 ^ a = A at *
    generalize 3 ^ b = B at *
    rcases x with _ | x
    · nlinarith [one y B h2]
    rcases y with _ | y
    · nlinarith [one _ A h1]
    nlinarith [Nat.mul_le_mul h1 h2,
      Nat.pow_le_pow_left (show x + 1 + 1 + (y + 1 + 1) ≤ (x + 1 + 1) * (y + 1 + 1) by nlinarith) 3]

lemma exp_gap_six {n : ℕ} (hn : 7 ≤ n) : 3 ^ (2 * n - 1) < 2 ^ (6 * n - 15) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : 2 * (k + 1) - 1 = (2 * k - 1) + 2 := by omega
    have h2 : 6 * (k + 1) - 15 = (6 * k - 15) + 6 := by omega
    rw [h1, h2, pow_add, pow_add]
    have hs : 3 ^ (2 * k - 1) * 3 ^ 2 < 2 ^ (6 * k - 15) * 3 ^ 2 := by nlinarith
    have hr : 2 ^ (6 * k - 15) * 3 ^ 2 ≤ 2 ^ (6 * k - 15) * 2 ^ 6 := by
      exact Nat.mul_le_mul_left _ (by decide)
    exact lt_of_lt_of_le hs hr

lemma x_lt_quarter {n x : ℕ} (hn : 46 ≤ n) (hx : 8 ^ (n - 1) * x ^ 3 ≤ 3 ^ (2 * n - 1)) :
    x < 2 ^ (n - 3) := by
  by_contra! hle
  have h1 : 2 ^ (6 * n - 12) ≤ 8 ^ (n - 1) * x ^ 3 := by
    have hpow : 8 ^ (n - 1) * (2 ^ (n - 3)) ^ 3 = 2 ^ (6 * n - 12) := by
      have h8 : 8 ^ (n - 1) = 2 ^ (3 * (n - 1)) := by
        rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul]
      rw [h8, ← pow_mul, ← pow_add]
      congr 1
      omega
    calc
      2 ^ (6 * n - 12) = 8 ^ (n - 1) * (2 ^ (n - 3)) ^ 3 := hpow.symm
      _ ≤ 8 ^ (n - 1) * x ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 3)
  have h2 : 3 ^ (2 * n - 1) < 2 ^ (6 * n - 12) := by
    have hgap := exp_gap_six (by omega : 7 ≤ n)
    have hpow : 2 ^ (6 * n - 15) ≤ 2 ^ (6 * n - 12) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_lt_of_le hgap hpow
  omega

lemma reassociate_add {n : ℕ} (hn : 46 ≤ n)
    (ih : ∀ i : ℕ, 0 < i → i < n → ∀ k < 2 * i, ¬ Reachable (2 ^ i) k)
    (h2 : H2) (h3 : H3) :
    ∀ y x a b : ℕ, x + y = 2 ^ n → x ≤ y → 8 ^ (n - 1) * x ^ 3 ≤ 3 ^ (2 * n - 1) →
      Reachable x a → Reachable y b → a + b < 2 * n → False := by
  intro y
  induction y using Nat.strong_induction_on with
  | h y ihy =>
    intro x a b hxy hle hbound hx hy hab
    have hx_lt : x < 2 ^ (n - 3) := x_lt_quarter hn hbound
    have h2n_eq : 2 ^ n = 8 * 2 ^ (n - 3) := by
      have : n = 3 + (n - 3) := by omega
      conv_lhs => rw [this, pow_add]
      norm_num
    have hy_lo : 7 * 2 ^ (n - 3) < y := by omega
    have hy2 : 2 ≤ y := by
      have : 1 ≤ 2 ^ (n - 3) := Nat.one_le_pow _ 2 (by decide)
      omega
    obtain ⟨u, hu_lt, v, hv_lt, p, _, q, _, hpq, hru, hrv, hop⟩ :=
      (reachable_iff_of_two_le y b hy2).1 hy
    rcases hop with hadd | hmul
    · have step : ∀ s w p q : ℕ, w < y → s + w = y → s ≤ w → p + q = b →
          Reachable s p → Reachable w q → False := by
        intro s w p q hw_lt hsw hsle hpq_sub hrs hrw
        have hw_lo : 2 ^ (n - 2) ≤ w := by
          have : 2 * 2 ^ (n - 3) = 2 ^ (n - 2) := by
            rw [← pow_succ']
            congr 1
            omega
          omega
        have hs_lt : s < 2 ^ (n - 3) := by
          by_contra! hsge
          have hpow : 2 ^ (6 * n - 15) ≤ s ^ 3 * w ^ 3 := by
            have hleft : (2 ^ (n - 3)) ^ 3 * (2 ^ (n - 2)) ^ 3 = 2 ^ (6 * n - 15) := by
              rw [← pow_mul, ← pow_mul, ← pow_add]
              congr 1
              omega
            calc
              2 ^ (6 * n - 15) = (2 ^ (n - 3)) ^ 3 * (2 ^ (n - 2)) ^ 3 := hleft.symm
              _ ≤ s ^ 3 * w ^ 3 := Nat.mul_le_mul (Nat.pow_le_pow_left hsge 3) (Nat.pow_le_pow_left hw_lo 3)
          have hcube : s ^ 3 * w ^ 3 ≤ 3 ^ (2 * n - 1) := by
            calc
              s ^ 3 * w ^ 3 ≤ 3 ^ p * 3 ^ q := Nat.mul_le_mul (selfridge_cube hrs) (selfridge_cube hrw)
              _ = 3 ^ (p + q) := (pow_add 3 p q).symm
              _ ≤ 3 ^ (2 * n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have hgap := exp_gap_six (by omega : 7 ≤ n)
          omega
        have hxs_lt : x + s < 2 ^ (n - 2) := by
          have : 2 * 2 ^ (n - 3) = 2 ^ (n - 2) := by
            rw [← pow_succ']
            congr 1
            omega
          omega
        have hw_half : 2 ^ (n - 1) ≤ w := by
          have hpow1 : 2 ^ n = 2 * 2 ^ (n - 1) := by
            rw [← pow_succ']
            congr 1
            omega
          have hpow2 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
            rw [← pow_succ']
            congr 1
            omega
          omega
        have hxs_le : x + s ≤ w := by
          have hpow2 : 2 ^ (n - 2) ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hxs_bound : 8 ^ (n - 1) * (x + s) ^ 3 ≤ 3 ^ (2 * n - 1) := by
          have h8 : 8 ^ (n - 1) = (2 ^ (n - 1)) ^ 3 := by
            rw [← pow_mul, mul_comm, pow_mul]
            norm_num
          calc
            8 ^ (n - 1) * (x + s) ^ 3 = (2 ^ (n - 1)) ^ 3 * (x + s) ^ 3 := by rw [h8]
            _ ≤ w ^ 3 * (x + s) ^ 3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw_half 3)
            _ = (x + s) ^ 3 * w ^ 3 := mul_comm _ _
            _ ≤ 3 ^ (a + p) * 3 ^ q := Nat.mul_le_mul (selfridge_cube (hx.add hrs)) (selfridge_cube hrw)
            _ = 3 ^ (a + p + q) := (pow_add 3 (a + p) q).symm
            _ ≤ 3 ^ (2 * n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        exact ihy w hw_lt (x + s) (a + p) q (by omega) hxs_le hxs_bound (hx.add hrs) hrw (by omega)
      rcases le_total u v with huv | hvu
      · exact step u v p q hv_lt hadd huv hpq hru hrv
      · exact step v u q p hu_lt (by omega) hvu (by omega) hrv hru
    · obtain ⟨u0, _, hu0, _⟩ := hru.dec
      obtain ⟨v0, _, hv0, _⟩ := hrv.dec
      have hu1 : 1 < u := by
        by_contra! hle1
        have heq1 : u = 1 := by omega
        rw [heq1, one_mul] at hmul
        omega
      have hv1 : 1 < v := by
        by_contra! hle1
        have heq1 : v = 1 := by omega
        rw [heq1, mul_one] at hmul
        omega
      rw [← hmul] at hxy hle
      rcases Nat.even_or_odd x with hx_even | hx_odd
      · have hle_cost := h2 n hn ih x u v a p q hxy hle hbound hx_even hu1 hv1 hx hru hrv
        omega
      · have h2n_even : Even (2 ^ n) := even_iff_two_dvd.2 (dvd_pow_self 2 (by omega))
        have huv_odd : Odd (u * v) := by
          rw [← hxy] at h2n_even
          exact (Nat.even_add.1 h2n_even |> fun h => by
            by_contra he
            have he' : Even (u * v) := Nat.not_odd_iff_even.1 he
            exact (Nat.not_odd_iff_even.2 (h.2 he')) hx_odd)
        obtain ⟨hu_odd, hv_odd⟩ := Nat.odd_mul.1 huv_odd
        have hle_cost := h3 n hn ih x u v a p q hxy hle hbound hx_odd hu1 hv1 hu_odd hv_odd hx hru hrv
        omega

theorem main : H1 → H2 → H3 → type_of% @Mathoverflow75792.complexity_two_pow := by
  intro h1 h2 h3 n
  have hlower : ∀ n : ℕ, 0 < n → ∀ k < 2 * n, ¬ Reachable (2 ^ n) k := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn k hk hr
      by_cases hsmall : n ≤ 45
      · exact h1 n hn hsmall k hk hr
      · have hn46 : 46 ≤ n := by omega
        have h2le : 2 ≤ 2 ^ n := by
          calc
            2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
        obtain ⟨m₁, hm₁, m₂, hm₂, n₁, hn₁, n₂, hn₂, hsum, hr₁, hr₂, hop⟩ :=
          (reachable_iff_of_two_le (2 ^ n) k h2le).1 hr
        rcases hop with hadd | hmul
        · have check_add : ∀ x y a b : ℕ, x + y = 2 ^ n → x ≤ y → Reachable x a → Reachable y b →
              a + b = k → False := by
            intro x y a b hxy hle hx hy hab
            have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
              rw [← pow_succ']
              congr 1
              omega
            have hy_half : 2 ^ (n - 1) ≤ y := by omega
            have hbound : 8 ^ (n - 1) * x ^ 3 ≤ 3 ^ (2 * n - 1) := by
              have h8 : 8 ^ (n - 1) = (2 ^ (n - 1)) ^ 3 := by
                rw [← pow_mul, mul_comm, pow_mul]
                norm_num
              calc
                8 ^ (n - 1) * x ^ 3 = (2 ^ (n - 1)) ^ 3 * x ^ 3 := by rw [h8]
                _ ≤ y ^ 3 * x ^ 3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hy_half 3)
                _ = x ^ 3 * y ^ 3 := mul_comm _ _
                _ ≤ 3 ^ a * 3 ^ b := Nat.mul_le_mul (selfridge_cube hx) (selfridge_cube hy)
                _ = 3 ^ (a + b) := (pow_add 3 a b).symm
                _ ≤ 3 ^ (2 * n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
            exact reassociate_add hn46 (fun i hi hin => ih i hin hi) h2 h3 y x a b hxy hle hbound hx hy (by omega)
          rcases le_total m₁ m₂ with hle | hle
          · exact check_add m₁ m₂ n₁ n₂ hadd hle hr₁ hr₂ hsum
          · exact check_add m₂ m₁ n₂ n₁ (by omega) hle hr₂ hr₁ (by omega)
        · obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ hmul)
          have hm₂' : m₂ = 2 ^ (n - i) := by
            apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ i)
            rw [hmul, ← pow_add]
            congr 1
            omega
          subst hm₂'
          have hin : i < n := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hm₁
          have hi0 : 0 < i := by
            by_contra h0
            have : n - i = n := by omega
            rw [this] at hm₂
            exact lt_irrefl _ hm₂
          have a1 : 2 * i ≤ n₁ := by
            by_contra hlt
            exact ih i hin hi0 n₁ (by omega) hr₁
          have a2 : 2 * (n - i) ≤ n₂ := by
            by_contra hlt
            exact ih (n - i) (by omega) (by omega) n₂ (by omega) hr₂
          omega
  intro hn
  exact Reachable.complexity_eq (Reachable.pow 2 n (by decide) hn) (hlower n hn)

end OMA.R_Mathoverflow75792_complexity_two_pow_R3
