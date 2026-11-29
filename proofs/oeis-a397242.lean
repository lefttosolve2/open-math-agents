import OMAStatements.S_oeis_a397242
import Mathlib

/-!
# OEIS A397242: Parity and Modulo 3 Characterization

We prove the three conjectures for the sequence `a : ℕ → ℤ` defined by `a 0 = 1`, `a 1 = 1`, and
`a n = n * (a (n - 1) + ∑ k ∈ Finset.Icc 2 (n - 1), ((k^2 - 1) / k) * a k * a (n - k))` for `n ≥ 2`:

1. `a n` is odd iff `n + 1` is a power of `2`.
2. For `n ≥ 1`, `a n ≡ 1 (mod 3)` iff `n + 2` is of the form `3^k` or `2 * 3^k`.
3. For `n ≥ 1`, `a n ≡ 2 (mod 3)` iff `n + 2` is a sum of two distinct powers of `3`.

The proof first establishes `n ∣ a n` for all `n ≥ 1` by strong induction, yielding an exact
integer recurrence for `b n = a n / n`. Reducing modulo `2` gives the Catalan convolution
recurrence for `a (2 * r + 1) mod 2`, which immediately implies the parity characterization.
Reducing modulo `3` gives a coupled power-series system over `ZMod 3` whose unique solution is
expressed in terms of `S(X) = ∑_{k ≥ 0} X^(3^k)`, from which the modulo `3` characterizations
follow directly.
-/

namespace OEISA397242Aux

private def b (a : ℕ → ℤ) (n : ℕ) : ℤ := a n / (n : ℤ)

private lemma div_and_b_rec (a : ℕ → ℤ) (ha1 : a 1 = 1)
    (hrec : ∀ n : ℕ, 2 ≤ n →
      (a n : ℚ) = (n : ℚ) * ((a (n - 1) : ℚ) +
        ∑ k ∈ Finset.Icc 2 (n - 1),
          ((k ^ 2 - 1 : ℕ) : ℚ) / (k : ℚ) * (a k : ℚ) * (a (n - k) : ℚ))) :
    ∀ n : ℕ, 1 ≤ n →
      a n = (n : ℤ) * b a n ∧
      (2 ≤ n → b a n = a (n - 1) +
        ∑ k ∈ Finset.Icc 2 (n - 1),
          ((k ^ 2 - 1 : ℕ) : ℤ) * b a k * a (n - k)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h2 : 2 ≤ n
    · set S : ℤ := a (n - 1) +
        ∑ k ∈ Finset.Icc 2 (n - 1),
          ((k ^ 2 - 1 : ℕ) : ℤ) * b a k * a (n - k)
      have hsum :
          ∑ k ∈ Finset.Icc 2 (n - 1),
            ((k ^ 2 - 1 : ℕ) : ℚ) / (k : ℚ) * (a k : ℚ) * (a (n - k) : ℚ) =
          ∑ k ∈ Finset.Icc 2 (n - 1),
            ((((k ^ 2 - 1 : ℕ) : ℤ) * b a k * a (n - k) : ℤ) : ℚ) := by
        apply Finset.sum_congr rfl
        intro k hk
        simp only [Finset.mem_Icc] at hk
        have hkn : k < n := by omega
        have hk1 : 1 ≤ k := by omega
        have hk_div := (ih k hkn hk1).1
        have hk_q : (a k : ℚ) = (k : ℚ) * (b a k : ℚ) := by
          exact_mod_cast hk_div
        have hk_ne : (k : ℚ) ≠ 0 := by positivity
        rw [hk_q]
        push_cast
        field_simp [hk_ne]
      have ha_q : (a n : ℚ) = ((n : ℤ) * S : ℤ) := by
        rw [hrec n h2, hsum]
        push_cast [S]
        rfl
      have ha_z : a n = (n : ℤ) * S := Int.cast_injective ha_q
      have hn_ne : (n : ℤ) ≠ 0 := by omega
      have hb_eq : b a n = S := by
        dsimp only [b]
        rw [ha_z, Int.mul_ediv_cancel_left S hn_ne]
      exact ⟨by rw [hb_eq]; exact ha_z, fun _ => hb_eq⟩
    · have hn1 : n = 1 := by omega
      subst hn1
      refine ⟨?_, fun h => by omega⟩
      simp [b, ha1]

/-! ### Part 1: Parity (Modulo 2) -/

private lemma conv_self_zmod2 (f : ℕ → ZMod 2) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), f j * f (n - j) =
      if n % 2 = 0 then f (n / 2) else 0 := by
  have hchar2 : ∀ x : ZMod 2, x + x = 0 := by decide
  have hsq2 : ∀ x : ZMod 2, x * x = x := by decide
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hmod : (m + m) % 2 = 0 := by omega
    have hdiv : (m + m) / 2 = m := by omega
    rw [if_pos hmod, hdiv]
    have hsplit : Finset.range (m + m + 1) =
        Finset.range m ∪ {m} ∪ (Finset.range m).image (fun j => m + m - j) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
      constructor
      · intro hx
        by_cases h1 : x < m
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : x = m
          · exact Or.inl (Or.inr h2)
          · exact Or.inr ⟨m + m - x, by omega, by omega⟩
      · rintro ((h1 | rfl) | ⟨j, hj, rfl⟩) <;> omega
    have hd1 : Disjoint (Finset.range m) {m} := by
      simp [Finset.disjoint_singleton_right]
    have hd2 : Disjoint (Finset.range m ∪ {m})
        ((Finset.range m).image (fun j => m + m - j)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton,
        Finset.mem_image] at hx1 hx2
      rcases hx2 with ⟨j, hj, rfl⟩
      omega
    rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
    have himg : ∑ x ∈ (Finset.range m).image (fun j => m + m - j),
        f x * f (m + m - x) = ∑ j ∈ Finset.range m, f j * f (m + m - j) := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro j hj
        simp only [Finset.mem_range] at hj
        have hsub : m + m - (m + m - j) = j := by omega
        rw [hsub, mul_comm]
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb
        dsimp only at hab
        omega
    rw [himg, show m + m - m = m by omega, hsq2]
    have : (∑ j ∈ Finset.range m, f j * f (m + m - j)) + f m +
        (∑ j ∈ Finset.range m, f j * f (m + m - j)) =
        ((∑ j ∈ Finset.range m, f j * f (m + m - j)) +
        (∑ j ∈ Finset.range m, f j * f (m + m - j))) + f m := by ring
    rw [this, hchar2, zero_add]
  · have hmod : ¬((2 * m + 1) % 2 = 0) := by omega
    rw [if_neg hmod]
    have hsplit : Finset.range (2 * m + 1 + 1) =
        Finset.range (m + 1) ∪ (Finset.range (m + 1)).image (fun j => 2 * m + 1 - j) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hx
        by_cases h1 : x < m + 1
        · exact Or.inl h1
        · exact Or.inr ⟨2 * m + 1 - x, by omega, by omega⟩
      · rintro (h1 | ⟨j, hj, rfl⟩) <;> omega
    have hd : Disjoint (Finset.range (m + 1))
        ((Finset.range (m + 1)).image (fun j => 2 * m + 1 - j)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_image] at hx1 hx2
      rcases hx2 with ⟨j, hj, rfl⟩
      omega
    rw [hsplit, Finset.sum_union hd]
    have himg : ∑ x ∈ (Finset.range (m + 1)).image (fun j => 2 * m + 1 - j),
        f x * f (2 * m + 1 - x) = ∑ j ∈ Finset.range (m + 1), f j * f (2 * m + 1 - j) := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro j hj
        simp only [Finset.mem_range] at hj
        have hsub : 2 * m + 1 - (2 * m + 1 - j) = j := by omega
        rw [hsub, mul_comm]
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb
        dsimp only at hab
        omega
    rw [himg, hchar2]

private lemma odd_iff_zmod2 (z : ℤ) : Odd z ↔ (z : ZMod 2) = 1 := by
  constructor
  · rintro ⟨k, rfl⟩
    push_cast
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_mul, zero_add]
  · intro hz
    have hmod : z % 2 = 1 := by
      have h01 : z % 2 = 0 ∨ z % 2 = 1 := by omega
      rcases h01 with h0 | h1
      · exfalso
        have hdvd : (2 : ℤ) ∣ z := Int.dvd_of_emod_eq_zero h0
        rcases hdvd with ⟨k, rfl⟩
        push_cast at hz
        have h2 : (2 : ZMod 2) = 0 := rfl
        rw [h2, zero_mul] at hz
        exact absurd hz (by decide)
      · exact h1
    exact ⟨z / 2, by omega⟩

private lemma part1_parity (a : ℕ → ℤ) (ha0 : a 0 = 1) (ha1 : a 1 = 1)
    (hdiv : ∀ n : ℕ, 1 ≤ n →
      a n = (n : ℤ) * b a n ∧
      (2 ≤ n → b a n = a (n - 1) +
        ∑ k ∈ Finset.Icc 2 (n - 1),
          ((k ^ 2 - 1 : ℕ) : ℤ) * b a k * a (n - k))) :
    ∀ n : ℕ, Odd (a n) ↔ ∃ k : ℕ, n + 1 = 2 ^ k := by
  have ha_even : ∀ m : ℕ, 1 ≤ m → (a (2 * m) : ZMod 2) = 0 := by
    intro m hm
    have hcast := congrArg (Int.cast (R := ZMod 2)) (hdiv (2 * m) (by omega)).1
    push_cast at hcast
    rw [hcast]
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_mul, zero_mul]
  have hb_even : ∀ m : ℕ, 1 ≤ m → (b a (2 * m) : ZMod 2) = (a (2 * m - 1) : ZMod 2) := by
    intro m hm
    have hcast := congrArg (Int.cast (R := ZMod 2)) ((hdiv (2 * m) (by omega)).2 (by omega))
    push_cast at hcast
    rw [hcast]
    have hsum0 : ∑ k ∈ Finset.Icc 2 (2 * m - 1),
        ((k ^ 2 - 1 : ℕ) : ZMod 2) * (b a k : ZMod 2) * (a (2 * m - k) : ZMod 2) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp only [Finset.mem_Icc] at hk
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hsub : 2 * m - (j + j) = 2 * (m - j) := by omega
        rw [hsub, ha_even (m - j) (by omega), mul_zero]
      · have hsq : ((2 * j + 1) ^ 2 - 1 : ℕ) = 2 * (2 * j ^ 2 + 2 * j) := by
          have : (2 * j + 1) ^ 2 = 2 * (2 * j ^ 2 + 2 * j) + 1 := by ring
          omega
        rw [hsq]
        push_cast
        have h2 : (2 : ZMod 2) = 0 := rfl
        rw [h2, zero_mul, zero_mul, zero_mul]
    rw [hsum0, add_zero]
  let c : ℕ → ZMod 2 := fun r => (a (2 * r + 1) : ZMod 2)
  have hc0 : c 0 = 1 := by simp [c, ha1]
  have hc_rec : ∀ r : ℕ, 1 ≤ r → c r = ∑ j ∈ Finset.range r, c j * c (r - 1 - j) := by
    intro r hr
    have h1 := congrArg (Int.cast (R := ZMod 2)) (hdiv (2 * r + 1) (by omega)).1
    push_cast at h1
    have h2 := (hdiv (2 * r + 1) (by omega)).2 (by omega)
    have harg0 : 2 * r + 1 - 1 = 2 * r := by omega
    rw [harg0] at h2
    have hcast2 := congrArg (Int.cast (R := ZMod 2)) h2
    push_cast at hcast2
    have h2z : (2 : ZMod 2) = 0 := rfl
    have hca : c r = (b a (2 * r + 1) : ZMod 2) := by
      dsimp only [c]
      rw [h1, h2z, zero_mul, zero_add, one_mul]
    rw [hca, hcast2, ha_even r hr, zero_add]
    have hsub_eq :
        ∑ k ∈ Finset.Icc 2 (2 * r),
          ((k ^ 2 - 1 : ℕ) : ZMod 2) * (b a k : ZMod 2) * (a (2 * r + 1 - k) : ZMod 2) =
        ∑ k ∈ (Finset.range r).image (fun j => 2 * (j + 1)),
          ((k ^ 2 - 1 : ℕ) : ZMod 2) * (b a k : ZMod 2) * (a (2 * r + 1 - k) : ZMod 2) := by
      symm
      apply Finset.sum_subset
      · intro k hk
        simp only [Finset.mem_image, Finset.mem_range] at hk
        rcases hk with ⟨j, hj, rfl⟩
        simp only [Finset.mem_Icc]
        omega
      · intro k hk hnot
        simp only [Finset.mem_Icc] at hk
        simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and] at hnot
        have hkodd : k % 2 = 1 := by
          by_contra hev
          have h0 : k % 2 = 0 := by omega
          exact hnot (k / 2 - 1) (by omega) (by omega)
        set q := k / 2
        have hk' : k = 2 * q + 1 := by omega
        have hsq : (k ^ 2 - 1 : ℕ) = 2 * (2 * q ^ 2 + 2 * q) := by
          have : k ^ 2 = 2 * (2 * q ^ 2 + 2 * q) + 1 := by rw [hk']; ring
          omega
        rw [hsq]
        push_cast
        rw [h2z, zero_mul, zero_mul, zero_mul]
    rw [hsub_eq, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.mem_range] at hj
      have hsq : ((2 * (j + 1)) ^ 2 - 1 : ℕ) = 2 * (2 * (j + 1) ^ 2 - 1) + 1 := by
        have : 1 ≤ 2 * (j + 1) ^ 2 := by nlinarith
        have : (2 * (j + 1)) ^ 2 = 4 * (j + 1) ^ 2 := by ring
        omega
      have hsqz : (((2 * (j + 1)) ^ 2 - 1 : ℕ) : ZMod 2) = 1 := by
        rw [hsq]
        push_cast
        rw [h2z, zero_mul, zero_add]
      have hbe := hb_even (j + 1) (by omega)
      have harg1 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
      have harg2 : 2 * r + 1 - 2 * (j + 1) = 2 * (r - 1 - j) + 1 := by omega
      rw [hsqz, one_mul, hbe, harg1, harg2]
    · intro x _ y _ hxy
      dsimp only at hxy
      omega
  have hc_char : ∀ r : ℕ, c r = 1 ↔ ∃ k : ℕ, r + 1 = 2 ^ k := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      rcases r with _ | r'
      · simp only [hc0, true_iff]
        exact ⟨0, by norm_num⟩
      · have hconv := conv_self_zmod2 c r'
        have hcr : c (r' + 1) = ∑ j ∈ Finset.range (r' + 1), c j * c (r' - j) := by
          have := hc_rec (r' + 1) (by omega)
          simpa using this
        rw [hcr, hconv]
        by_cases hmod : r' % 2 = 0
        · rw [if_pos hmod, ih (r' / 2) (by omega)]
          constructor
          · rintro ⟨k, hk⟩
            exact ⟨k + 1, by rw [pow_succ']; omega⟩
          · rintro ⟨k, hk⟩
            rcases k with _ | k'
            · simp at hk
            · exact ⟨k', by rw [pow_succ'] at hk; omega⟩
        · rw [if_neg hmod]
          constructor
          · intro h01; exact absurd h01 (by decide)
          · rintro ⟨k, hk⟩
            rcases k with _ | k'
            · simp at hk
            · rw [pow_succ'] at hk; omega
  intro n
  rw [odd_iff_zmod2]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rcases m with _ | m'
    · simp only [ha0, Int.cast_one, true_iff]
      exact ⟨0, by norm_num⟩
    · have h2m : m' + 1 + (m' + 1) = 2 * (m' + 1) := by omega
      rw [h2m, ha_even (m' + 1) (by omega)]
      constructor
      · intro h01; exact absurd h01 (by decide)
      · rintro ⟨k, hk⟩
        rcases k with _ | k'
        · simp at hk
        · rw [pow_succ'] at hk; omega
  · have := hc_char m
    dsimp only [c] at this
    rw [this]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k + 1, by rw [pow_succ']; omega⟩
    · rintro ⟨k, hk⟩
      rcases k with _ | k'
      · simp at hk
      · exact ⟨k', by rw [pow_succ'] at hk; omega⟩

/-! ### Part 2 & 3: Modulo 3 via Formal Power Series over `ZMod 3` -/

private lemma coeff_mul_congr_left {R : Type*} [Semiring R] {f g h : PowerSeries R} {n : ℕ}
    (hfg : ∀ k ≤ n, PowerSeries.coeff k f = PowerSeries.coeff k g) :
    PowerSeries.coeff n (f * h) = PowerSeries.coeff n (g * h) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => PowerSeries.coeff x f * PowerSeries.coeff y h),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => PowerSeries.coeff x g * PowerSeries.coeff y h)]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [Finset.mem_range] at hx
  rw [hfg x (by omega)]

private lemma coeff_mul_congr_right {R : Type*} [Semiring R] {f g h : PowerSeries R} {n : ℕ}
    (hfg : ∀ k ≤ n, PowerSeries.coeff k f = PowerSeries.coeff k g) :
    PowerSeries.coeff n (h * f) = PowerSeries.coeff n (h * g) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => PowerSeries.coeff x h * PowerSeries.coeff y f),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => PowerSeries.coeff x h * PowerSeries.coeff y g)]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [Finset.mem_range] at hx
  rw [hfg (n - x) (by omega)]

private lemma coeff_cube_zmod3 (f : PowerSeries (ZMod 3)) (n : ℕ) :
    PowerSeries.coeff n (f ^ 3) =
      if n % 3 = 0 then PowerSeries.coeff (n / 3) f else 0 := by
  let g : PowerSeries (ZMod 3) :=
    ∑ i ∈ Finset.range (n + 1), PowerSeries.C (PowerSeries.coeff i f) * PowerSeries.X ^ i
  have hfg : ∀ k ≤ n, PowerSeries.coeff k f = PowerSeries.coeff k g := by
    intro k hk
    simp only [g, map_sum, PowerSeries.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (Finset.range (n + 1)) k]
    simp [Finset.mem_range, Nat.lt_succ_of_le hk]
  have hpow_eq : PowerSeries.coeff n (f ^ 3) = PowerSeries.coeff n (g ^ 3) := by
    rw [pow_three, pow_three]
    calc PowerSeries.coeff n (f * (f * f))
        = PowerSeries.coeff n (g * (f * f)) := coeff_mul_congr_left hfg
      _ = PowerSeries.coeff n (g * (g * f)) := by
          apply coeff_mul_congr_right
          intro k hk
          exact coeff_mul_congr_left (fun j hj => hfg j (by omega))
      _ = PowerSeries.coeff n (g * (g * g)) := by
          apply coeff_mul_congr_right
          intro k hk
          exact coeff_mul_congr_right (fun j hj => hfg j (by omega))
  rw [hpow_eq]
  have h3 : (3 : PowerSeries (ZMod 3)) = 0 := by
    rw [← map_ofNat PowerSeries.C 3]
    have h3z : (3 : ZMod 3) = 0 := rfl
    rw [h3z, map_zero]
  have hadd3 : ∀ x y : PowerSeries (ZMod 3), (x + y) ^ 3 = x ^ 3 + y ^ 3 := by
    intro x y
    calc (x + y) ^ 3 = x ^ 3 + 3 * (x ^ 2 * y + x * y ^ 2) + y ^ 3 := by ring
      _ = x ^ 3 + y ^ 3 := by rw [h3, zero_mul, add_zero]
  have hsum3 : ∀ (s : Finset ℕ) (u : ℕ → PowerSeries (ZMod 3)),
      (∑ i ∈ s, u i) ^ 3 = ∑ i ∈ s, (u i) ^ 3 := by
    intro s u
    induction s using Finset.cons_induction_on with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, hadd3, ih, Finset.sum_cons]
  have hg3 : g ^ 3 =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.C (PowerSeries.coeff i f) * PowerSeries.X ^ (3 * i) := by
    dsimp only [g]
    rw [hsum3]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow, ← map_pow, ← pow_mul, mul_comm i 3]
    have hcube : ∀ x : ZMod 3, x ^ 3 = x := by decide
    rw [hcube]
  rw [hg3, map_sum]
  simp only [PowerSeries.coeff_C_mul_X_pow]
  by_cases hmod : n % 3 = 0
  · rw [if_pos hmod]
    have hmem : n / 3 ∈ Finset.range (n + 1) := by
      rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single (n / 3)]
    · rw [if_pos (by omega)]
    · intro i _ hi
      rw [if_neg (by omega)]
    · intro hnot; exact absurd hmem hnot
  · rw [if_neg hmod]
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg (by omega)]

private lemma pow3_ne_sum_two_pow3 (a b c : ℕ) : 3 ^ a ≠ 3 ^ b + 3 ^ c := by
  intro h
  have hmin : min b c ≤ a := by
    by_contra hlt
    have hab : a < b := by omega
    have h1 : 3 ^ a < 3 ^ b := Nat.pow_lt_pow_right (by omega) hab
    have hpos : 0 < 3 ^ c := by positivity
    omega
  set m := min b c
  have hbm : m ≤ b := min_le_left b c
  have hcm : m ≤ c := min_le_right b c
  have hdvd : 3 ^ m * 3 ^ (a - m) = 3 ^ m * (3 ^ (b - m) + 3 ^ (c - m)) := by
    rw [mul_add, ← pow_add, ← pow_add, ← pow_add]
    rw [Nat.add_sub_cancel' hmin, Nat.add_sub_cancel' hbm, Nat.add_sub_cancel' hcm]
    exact h
  have hcancel : 3 ^ (a - m) = 3 ^ (b - m) + 3 ^ (c - m) :=
    Nat.eq_of_mul_eq_mul_left (by positivity) hdvd
  have hzero : b - m = 0 ∨ c - m = 0 := by omega
  rcases hzero with hb0 | hc0
  · rw [hb0, pow_zero] at hcancel
    rcases Nat.eq_zero_or_pos (a - m) with ha0 | hapos
    · rw [ha0, pow_zero] at hcancel
      have : 0 < 3 ^ (c - m) := by positivity
      omega
    · have h3a : 3 ∣ 3 ^ (a - m) := dvd_pow_self 3 (by omega)
      rcases Nat.eq_zero_or_pos (c - m) with hc0' | hcpos
      · rw [hc0', pow_zero] at hcancel
        omega
      · have h3c : 3 ∣ 3 ^ (c - m) := dvd_pow_self 3 (by omega)
        omega
  · rw [hc0, pow_zero] at hcancel
    rcases Nat.eq_zero_or_pos (a - m) with ha0 | hapos
    · rw [ha0, pow_zero] at hcancel
      have : 0 < 3 ^ (b - m) := by positivity
      omega
    · have h3a : 3 ∣ 3 ^ (a - m) := dvd_pow_self 3 (by omega)
      rcases Nat.eq_zero_or_pos (b - m) with hb0' | hbpos
      · rw [hb0', pow_zero] at hcancel
        omega
      · have h3b : 3 ∣ 3 ^ (b - m) := dvd_pow_self 3 (by omega)
        omega

private lemma sum_two_pow3_unique {j₁ k₁ j₂ k₂ : ℕ} (h1 : j₁ ≤ k₁) (h2 : j₂ ≤ k₂)
    (heq : 3 ^ j₁ + 3 ^ k₁ = 3 ^ j₂ + 3 ^ k₂) : j₁ = j₂ ∧ k₁ = k₂ := by
  have hj : j₁ = j₂ := by
    by_contra hne
    wlog hlt : j₁ < j₂ generalizing j₁ k₁ j₂ k₂
    · exact this h2 h1 heq.symm (Ne.symm hne) (by omega)
    have hdvd : 3 ^ j₁ * (1 + 3 ^ (k₁ - j₁)) = 3 ^ j₁ * (3 ^ (j₂ - j₁) + 3 ^ (k₂ - j₁)) := by
      rw [mul_add, mul_add, mul_one, ← pow_add, ← pow_add, ← pow_add]
      rw [Nat.add_sub_cancel' h1, Nat.add_sub_cancel' (le_of_lt hlt),
        Nat.add_sub_cancel' (le_trans (le_of_lt hlt) h2)]
      exact heq
    have hcancel : 1 + 3 ^ (k₁ - j₁) = 3 ^ (j₂ - j₁) + 3 ^ (k₂ - j₁) :=
      Nat.eq_of_mul_eq_mul_left (by positivity) hdvd
    have h3j : 3 ∣ 3 ^ (j₂ - j₁) := dvd_pow_self 3 (by omega)
    have h3k : 3 ∣ 3 ^ (k₂ - j₁) := dvd_pow_self 3 (by omega)
    rcases Nat.eq_zero_or_pos (k₁ - j₁) with hk0 | hkpos
    · rw [hk0, pow_zero] at hcancel
      omega
    · have h3k1 : 3 ∣ 3 ^ (k₁ - j₁) := dvd_pow_self 3 (by omega)
      omega
  subst hj
  have hk_pow : 3 ^ k₁ = 3 ^ k₂ := by omega
  exact ⟨rfl, Nat.pow_right_injective (by omega : 2 ≤ 3) hk_pow⟩

private lemma part23_mod3 (a : ℕ → ℤ) (ha1 : a 1 = 1)
    (hdiv : ∀ n : ℕ, 1 ≤ n →
      a n = (n : ℤ) * b a n ∧
      (2 ≤ n → b a n = a (n - 1) +
        ∑ k ∈ Finset.Icc 2 (n - 1),
          ((k ^ 2 - 1 : ℕ) : ℤ) * b a k * a (n - k))) :
    (∀ n : ℕ, 1 ≤ n →
      ((a n : ZMod 3) = 1 ↔ (∃ k : ℕ, n + 2 = 3 ^ k) ∨ (∃ k : ℕ, n + 2 = 2 * 3 ^ k))) ∧
    (∀ n : ℕ, 1 ≤ n →
      ((a n : ZMod 3) = 2 ↔ ∃ j k : ℕ, j < k ∧ n + 2 = 3 ^ j + 3 ^ k)) := by
  classical
  have ha_mul3 : ∀ m : ℕ, 1 ≤ m → (a (3 * m) : ZMod 3) = 0 := by
    intro m hm
    have hcast := congrArg (Int.cast (R := ZMod 3)) (hdiv (3 * m) (by omega)).1
    push_cast at hcast
    rw [hcast]
    have h3 : (3 : ZMod 3) = 0 := rfl
    rw [h3, zero_mul, zero_mul]
  have hsq_mod3 : ∀ k : ℕ, 1 ≤ k →
      ((k ^ 2 - 1 : ℕ) : ZMod 3) = if k % 3 = 0 then (-1 : ZMod 3) else 0 := by
    intro k hk
    have hcast : ((k ^ 2 - 1 : ℕ) : ZMod 3) = ((k : ZMod 3) ^ 2 - 1) := by
      have hk1 : 1 ≤ k ^ 2 := by nlinarith
      rw [Nat.cast_sub hk1, Nat.cast_pow, Nat.cast_one]
    rw [hcast]
    have hmod : (k : ZMod 3) = ((k % 3 : ℕ) : ZMod 3) := by
      have hdiv3 : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
      conv_lhs => rw [hdiv3]
      push_cast
      have h3 : (3 : ZMod 3) = 0 := rfl
      rw [h3, zero_mul, zero_add]
    rw [hmod]
    have hcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [h0, if_pos rfl]; decide
    · rw [h1, if_neg (by omega)]; decide
    · rw [h2, if_neg (by omega)]; decide
  have hb_mod3 : ∀ n : ℕ, 2 ≤ n →
      (b a n : ZMod 3) = (a (n - 1) : ZMod 3) -
        ∑ j ∈ Finset.Icc 1 ((n - 1) / 3),
          (b a (3 * j) : ZMod 3) * (a (n - 3 * j) : ZMod 3) := by
    intro n hn
    have hcast := congrArg (Int.cast (R := ZMod 3)) ((hdiv n (by omega)).2 hn)
    push_cast at hcast
    rw [hcast, sub_eq_add_neg]
    congr 1
    have hsub :
        ∑ k ∈ Finset.Icc 2 (n - 1),
          ((k ^ 2 - 1 : ℕ) : ZMod 3) * (b a k : ZMod 3) * (a (n - k) : ZMod 3) =
        ∑ k ∈ (Finset.Icc 1 ((n - 1) / 3)).image (fun j => 3 * j),
          ((k ^ 2 - 1 : ℕ) : ZMod 3) * (b a k : ZMod 3) * (a (n - k) : ZMod 3) := by
      symm
      apply Finset.sum_subset
      · intro k hk
        simp only [Finset.mem_image, Finset.mem_Icc] at hk
        rcases hk with ⟨j, ⟨hj1, hj2⟩, rfl⟩
        simp only [Finset.mem_Icc]
        omega
      · intro k hk hnot
        simp only [Finset.mem_Icc] at hk
        simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and] at hnot
        have hne : k % 3 ≠ 0 := by
          intro h0
          exact hnot (k / 3) ⟨by omega, by omega⟩ (by omega)
        rw [hsq_mod3 k (by omega), if_neg hne, zero_mul, zero_mul]
    rw [hsub, Finset.sum_image, ← Finset.sum_neg_distrib]
    · apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.mem_Icc] at hj
      rw [hsq_mod3 (3 * j) (by omega), if_pos (by omega)]
      ring
    · intro x _ y _ hxy
      dsimp only at hxy
      omega
  have hb_mul3 : ∀ m : ℕ, 1 ≤ m → (b a (3 * m) : ZMod 3) = (a (3 * m - 1) : ZMod 3) := by
    intro m hm
    rw [hb_mod3 (3 * m) (by omega)]
    have hsum0 : ∑ j ∈ Finset.Icc 1 ((3 * m - 1) / 3),
        (b a (3 * j) : ZMod 3) * (a (3 * m - 3 * j) : ZMod 3) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp only [Finset.mem_Icc] at hj
      have hsub : 3 * m - 3 * j = 3 * (m - j) := by omega
      rw [hsub, ha_mul3 (m - j) (by omega), mul_zero]
    rw [hsum0, sub_zero]
  let P : PowerSeries (ZMod 3) := PowerSeries.mk (fun m => (a (3 * m + 1) : ZMod 3))
  let Q : PowerSeries (ZMod 3) := PowerSeries.mk (fun m => (a (3 * m + 2) : ZMod 3))
  have hPQ1 : P * (1 + PowerSeries.X * Q) = 1 := by
    ext m
    rw [mul_add, mul_one, map_add, PowerSeries.coeff_one]
    rcases m with _ | m'
    · simp [P, ha1]
    · rw [if_neg (Nat.succ_ne_zero m')]
      have h1 := congrArg (Int.cast (R := ZMod 3)) (hdiv (3 * (m' + 1) + 1) (by omega)).1
      push_cast at h1
      have h3 : (3 : ZMod 3) = 0 := rfl
      have hap : PowerSeries.coeff (m' + 1) P = (b a (3 * (m' + 1) + 1) : ZMod 3) := by
        simp only [P, PowerSeries.coeff_mk]
        rw [h1, h3, zero_mul, zero_add, one_mul]
      rw [hap, hb_mod3 (3 * (m' + 1) + 1) (by omega)]
      have harg1 : 3 * (m' + 1) + 1 - 1 = 3 * (m' + 1) := by omega
      have harg2 : (3 * (m' + 1)) / 3 = m' + 1 := by omega
      rw [harg1, harg2, ha_mul3 (m' + 1) (by omega), zero_sub]
      have hcoeff_mul : PowerSeries.coeff (m' + 1) (P * (PowerSeries.X * Q)) =
          ∑ j ∈ Finset.Icc 1 (m' + 1),
            (b a (3 * j) : ZMod 3) * (a (3 * (m' + 1) + 1 - 3 * j) : ZMod 3) := by
        rw [mul_left_comm, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun x y => PowerSeries.coeff x P * PowerSeries.coeff y Q)]
        refine Finset.sum_nbij' (fun x => m' + 1 - x) (fun j => m' + 1 - j) ?_ ?_ ?_ ?_ ?_
        · intro x hx; simp only [Finset.mem_range] at hx; simp only [Finset.mem_Icc]; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
        · intro x hx; simp only [Finset.mem_range] at hx; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj; omega
        · intro x hx
          simp only [Finset.mem_range] at hx
          rw [hb_mul3 (m' + 1 - x) (by omega)]
          simp only [P, Q, PowerSeries.coeff_mk]
          have hq1 : 3 * (m' + 1 - x) - 1 = 3 * (m' - x) + 2 := by omega
          have hp1 : 3 * (m' + 1) + 1 - 3 * (m' + 1 - x) = 3 * x + 1 := by omega
          rw [hq1, hp1, mul_comm]
      rw [hcoeff_mul, neg_add_cancel]
  have hPQ2 : Q = -P + PowerSeries.X * Q ^ 2 := by
    ext m
    rw [map_add, map_neg]
    have h1 := congrArg (Int.cast (R := ZMod 3)) (hdiv (3 * m + 2) (by omega)).1
    push_cast at h1
    have h3 : (3 : ZMod 3) = 0 := rfl
    have h2m : (2 : ZMod 3) = -1 := by decide
    have haq : PowerSeries.coeff m Q = -(b a (3 * m + 2) : ZMod 3) := by
      simp only [Q, PowerSeries.coeff_mk]
      rw [h1, h3, zero_mul, zero_add, h2m, neg_one_mul]
    rw [haq, hb_mod3 (3 * m + 2) (by omega)]
    have harg1 : 3 * m + 2 - 1 = 3 * m + 1 := by omega
    have harg2 : (3 * m + 1) / 3 = m := by omega
    rw [harg1, harg2, neg_sub, sub_eq_neg_add]
    have hp_eq : PowerSeries.coeff m P = (a (3 * m + 1) : ZMod 3) := by
      simp [P]
    rw [← hp_eq]
    congr 1
    rcases m with _ | m'
    · simp
    · rw [PowerSeries.coeff_succ_X_mul, sq, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun x y => PowerSeries.coeff x Q * PowerSeries.coeff y Q)]
      symm
      refine Finset.sum_nbij' (fun x => x + 1) (fun j => j - 1) ?_ ?_ ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_range] at hx; simp only [Finset.mem_Icc]; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
      · intro x _; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj; omega
      · intro x hx
        simp only [Finset.mem_range] at hx
        rw [hb_mul3 (x + 1) (by omega)]
        simp only [Q, PowerSeries.coeff_mk]
        have hq1 : 3 * (x + 1) - 1 = 3 * x + 2 := by omega
        have hq2 : 3 * (m' + 1) + 2 - 3 * (x + 1) = 3 * (m' - x) + 2 := by omega
        rw [hq1, hq2]
  -- Construct the explicit solution using S(X) = ∑_{k ≥ 0} X^(3^k)
  let S : PowerSeries (ZMod 3) :=
    PowerSeries.mk (fun n => if ∃ k : ℕ, n = 3 ^ k then (1 : ZMod 3) else 0)
  have hS_eq : S = PowerSeries.X + S ^ 3 := by
    ext n
    rw [map_add, PowerSeries.coeff_X, coeff_cube_zmod3]
    simp only [S, PowerSeries.coeff_mk]
    rcases n with _ | n'
    · have h0 : ¬∃ k : ℕ, 0 = 3 ^ k := by
        rintro ⟨k, hk⟩
        have hpos : 0 < 3 ^ k := by positivity
        omega
      simp [h0]
    · rcases n' with _ | n''
      · have h1 : ∃ k : ℕ, 1 = 3 ^ k := ⟨0, by norm_num⟩
        simp [h1]
      · have hne1 : ¬(n'' + 2 = 1) := by omega
        rw [if_neg hne1, zero_add]
        by_cases hmod : (n'' + 2) % 3 = 0
        · rw [if_pos hmod]
          by_cases hex : ∃ k : ℕ, (n'' + 2) / 3 = 3 ^ k
          · rw [if_pos hex, if_pos]
            rcases hex with ⟨k, hk⟩
            exact ⟨k + 1, by rw [pow_succ']; omega⟩
          · rw [if_neg hex, if_neg]
            rintro ⟨k, hk⟩
            rcases k with _ | k'
            · simp at hk
            · exact hex ⟨k', by rw [pow_succ'] at hk; omega⟩
        · rw [if_neg hmod, if_neg]
          rintro ⟨k, hk⟩
          rcases k with _ | k'
          · simp at hk
          · rw [pow_succ'] at hk; omega
  have hS0 : PowerSeries.constantCoeff S = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp only [S, PowerSeries.coeff_mk]
    rw [if_neg]
    rintro ⟨k, hk⟩
    have hpos : 0 < 3 ^ k := by positivity
    omega
  let Q₀ : PowerSeries (ZMod 3) := PowerSeries.mk (fun m => 2 * PowerSeries.coeff (m + 1) S)
  let P₀ : PowerSeries (ZMod 3) := PowerSeries.mk (fun m => PowerSeries.coeff (m + 1) (S + S ^ 2))
  have hXQ₀ : PowerSeries.X * Q₀ = -S := by
    ext n
    rcases n with _ | n'
    · simp [hS0]
    · rw [PowerSeries.coeff_succ_X_mul, map_neg]
      simp only [Q₀, PowerSeries.coeff_mk]
      have h2 : (2 : ZMod 3) = -1 := by decide
      rw [h2, neg_one_mul]
  have hXP₀ : PowerSeries.X * P₀ = S + S ^ 2 := by
    ext n
    rcases n with _ | n'
    · simp [sq, hS0]
    · rw [PowerSeries.coeff_succ_X_mul]
      simp [P₀]
  have hX_cancel : ∀ F G : PowerSeries (ZMod 3), PowerSeries.X * F = PowerSeries.X * G → F = G := by
    intro F G hFG
    ext n
    have := congrArg (PowerSeries.coeff (n + 1)) hFG
    simpa [PowerSeries.coeff_succ_X_mul] using this
  have hP₀Q₀_1 : P₀ * (1 + PowerSeries.X * Q₀) = 1 := by
    apply hX_cancel
    calc PowerSeries.X * (P₀ * (1 + PowerSeries.X * Q₀))
        = (PowerSeries.X * P₀) * (1 + PowerSeries.X * Q₀) := by ring
      _ = (S + S ^ 2) * (1 + (-S)) := by rw [hXP₀, hXQ₀]
      _ = S - S ^ 3 := by ring
      _ = PowerSeries.X := sub_eq_of_eq_add hS_eq
      _ = PowerSeries.X * 1 := (mul_one _).symm
  have hP₀Q₀_2 : Q₀ = -P₀ + PowerSeries.X * Q₀ ^ 2 := by
    apply hX_cancel
    calc PowerSeries.X * Q₀ = -S := hXQ₀
      _ = -(S + S ^ 2) + (-S) ^ 2 := by ring
      _ = -(PowerSeries.X * P₀) + (PowerSeries.X * Q₀) ^ 2 := by rw [hXP₀, hXQ₀]
      _ = PowerSeries.X * (-P₀ + PowerSeries.X * Q₀ ^ 2) := by ring
  -- Uniqueness of (P, Q)
  have huniq : ∀ m : ℕ,
      PowerSeries.coeff m P = PowerSeries.coeff m P₀ ∧
      PowerSeries.coeff m Q = PowerSeries.coeff m Q₀ := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      have hp_eq : PowerSeries.coeff m P = PowerSeries.coeff m P₀ := by
        have h1 := congrArg (PowerSeries.coeff m) (hPQ1.trans hP₀Q₀_1.symm)
        rw [mul_add, mul_one, map_add, mul_add, mul_one, map_add] at h1
        have hmul_eq : PowerSeries.coeff m (P * (PowerSeries.X * Q)) =
            PowerSeries.coeff m (P₀ * (PowerSeries.X * Q₀)) := by
          rcases m with _ | m'
          · simp
          · rw [mul_left_comm, mul_left_comm P₀, PowerSeries.coeff_succ_X_mul,
              PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                (fun x y => PowerSeries.coeff x P * PowerSeries.coeff y Q),
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                (fun x y => PowerSeries.coeff x P₀ * PowerSeries.coeff y Q₀)]
            apply Finset.sum_congr rfl
            intro x hx
            simp only [Finset.mem_range] at hx
            rw [(ih x (by omega)).1, (ih (m' - x) (by omega)).2]
        rw [hmul_eq] at h1
        exact add_right_cancel h1
      have hq_eq : PowerSeries.coeff m Q = PowerSeries.coeff m Q₀ := by
        have h2 := congrArg (PowerSeries.coeff m) hPQ2
        have h2' := congrArg (PowerSeries.coeff m) hP₀Q₀_2
        rw [map_add, map_neg] at h2 h2'
        rw [h2, h2', hp_eq]
        congr 1
        rcases m with _ | m'
        · simp
        · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, sq, sq,
            PowerSeries.coeff_mul, PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun x y => PowerSeries.coeff x Q * PowerSeries.coeff y Q),
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun x y => PowerSeries.coeff x Q₀ * PowerSeries.coeff y Q₀)]
          apply Finset.sum_congr rfl
          intro x hx
          simp only [Finset.mem_range] at hx
          rw [(ih x (by omega)).2, (ih (m' - x) (by omega)).2]
      exact ⟨hp_eq, hq_eq⟩
  -- Characterize coeff n (S + S ^ 2) for all n
  have hS_sq : ∀ n : ℕ,
      (PowerSeries.coeff n (S + S ^ 2) = 1 ↔
        (∃ k : ℕ, n = 3 ^ k) ∨ (∃ k : ℕ, n = 2 * 3 ^ k)) ∧
      (PowerSeries.coeff n (S + S ^ 2) = 2 ↔
        ∃ j k : ℕ, j < k ∧ n = 3 ^ j + 3 ^ k) := by
    intro n
    have hcoeff_S2 : PowerSeries.coeff n (S ^ 2) =
        ∑ x ∈ Finset.range (n + 1), PowerSeries.coeff x S * PowerSeries.coeff (n - x) S := by
      rw [sq, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun x y => PowerSeries.coeff x S * PowerSeries.coeff y S)]
    have hval :
        (∃ k : ℕ, n = 3 ^ k) → PowerSeries.coeff n (S + S ^ 2) = 1 := by
      rintro ⟨k, rfl⟩
      rw [map_add, hcoeff_S2]
      have h1 : PowerSeries.coeff (3 ^ k) S = 1 := by
        simp only [S, PowerSeries.coeff_mk]
        rw [if_pos ⟨k, rfl⟩]
      have h0 : ∑ x ∈ Finset.range (3 ^ k + 1),
          PowerSeries.coeff x S * PowerSeries.coeff (3 ^ k - x) S = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        simp only [Finset.mem_range] at hx
        simp only [S, PowerSeries.coeff_mk]
        split_ifs with h1' h2'
        · rcases h1' with ⟨j, hj⟩
          rcases h2' with ⟨l, hl⟩
          exfalso
          exact pow3_ne_sum_two_pow3 k j l (by omega)
        · simp
        · simp
        · simp
      rw [h1, h0, add_zero]
    have hval2 :
        (∃ k : ℕ, n = 2 * 3 ^ k) → PowerSeries.coeff n (S + S ^ 2) = 1 := by
      rintro ⟨k, rfl⟩
      rw [map_add, hcoeff_S2]
      have h0 : PowerSeries.coeff (2 * 3 ^ k) S = 0 := by
        simp only [S, PowerSeries.coeff_mk]
        rw [if_neg]
        rintro ⟨l, hl⟩
        exact pow3_ne_sum_two_pow3 l k k (by omega)
      have hmem : 3 ^ k ∈ Finset.range (2 * 3 ^ k + 1) := by
        rw [Finset.mem_range]; omega
      have h1 : ∑ x ∈ Finset.range (2 * 3 ^ k + 1),
          PowerSeries.coeff x S * PowerSeries.coeff (2 * 3 ^ k - x) S = 1 := by
        rw [Finset.sum_eq_single (3 ^ k)]
        · have hsub : 2 * 3 ^ k - 3 ^ k = 3 ^ k := by omega
          rw [hsub]
          simp only [S, PowerSeries.coeff_mk]
          rw [if_pos ⟨k, rfl⟩, mul_one]
        · intro x hx hne
          simp only [Finset.mem_range] at hx
          simp only [S, PowerSeries.coeff_mk]
          split_ifs with h1' h2'
          · rcases h1' with ⟨j, hj⟩
            rcases h2' with ⟨l, hl⟩
            exfalso
            rcases le_total j l with hjl | hlj
            · have ⟨hj', hl'⟩ := sum_two_pow3_unique hjl (le_refl k) (by omega)
              exact hne (by rw [hj, hj'])
            · have ⟨hl', hj'⟩ := sum_two_pow3_unique hlj (le_refl k) (by omega)
              exact hne (by rw [hj, hj'])
          · simp
          · simp
          · simp
        · intro hnot; exact absurd hmem hnot
      rw [h0, h1, zero_add]
    have hval3 :
        (∃ j k : ℕ, j < k ∧ n = 3 ^ j + 3 ^ k) → PowerSeries.coeff n (S + S ^ 2) = 2 := by
      rintro ⟨j, k, hjk, rfl⟩
      rw [map_add, hcoeff_S2]
      have h0 : PowerSeries.coeff (3 ^ j + 3 ^ k) S = 0 := by
        simp only [S, PowerSeries.coeff_mk]
        rw [if_neg]
        rintro ⟨l, hl⟩
        exact pow3_ne_sum_two_pow3 l j k hl.symm
      have hne_pair : 3 ^ j ≠ 3 ^ k := by
        intro heq
        have := Nat.pow_right_injective (by omega : 2 ≤ 3) heq
        omega
      have hsub : ({3 ^ j, 3 ^ k} : Finset ℕ) ⊆ Finset.range (3 ^ j + 3 ^ k + 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_range]
        rcases hx with rfl | rfl
        · exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
        · exact Nat.lt_succ_of_le (Nat.le_add_left _ _)
      have h2 : ∑ x ∈ Finset.range (3 ^ j + 3 ^ k + 1),
          PowerSeries.coeff x S * PowerSeries.coeff (3 ^ j + 3 ^ k - x) S = 2 := by
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair hne_pair]
          rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel]
          simp only [S, PowerSeries.coeff_mk]
          rw [if_pos ⟨j, rfl⟩, if_pos ⟨k, rfl⟩, mul_one]
          decide
        · intro x hx hnot
          simp only [Finset.mem_range] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          simp only [S, PowerSeries.coeff_mk]
          split_ifs with h1' h2'
          · rcases h1' with ⟨j', hj'⟩
            rcases h2' with ⟨k', hk'⟩
            exfalso
            rcases le_total j' k' with hle | hle
            · have ⟨e1, _⟩ := sum_two_pow3_unique hle (le_of_lt hjk) (by omega)
              exact hnot.1 (by rw [hj', e1])
            · have ⟨_, e2⟩ := sum_two_pow3_unique hle (le_of_lt hjk) (by omega)
              exact hnot.2 (by rw [hj', e2])
          · simp
          · simp
          · simp
      rw [h0, h2, zero_add]
    have hval0 :
        ¬(∃ k : ℕ, n = 3 ^ k) → ¬(∃ k : ℕ, n = 2 * 3 ^ k) →
        ¬(∃ j k : ℕ, j < k ∧ n = 3 ^ j + 3 ^ k) →
        PowerSeries.coeff n (S + S ^ 2) = 0 := by
      intro h1 h2 h3
      rw [map_add, hcoeff_S2]
      have hS0' : PowerSeries.coeff n S = 0 := by
        simp only [S, PowerSeries.coeff_mk, if_neg h1]
      have hS20 : ∑ x ∈ Finset.range (n + 1),
          PowerSeries.coeff x S * PowerSeries.coeff (n - x) S = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        simp only [Finset.mem_range] at hx
        simp only [S, PowerSeries.coeff_mk]
        split_ifs with ha' hb'
        · rcases ha' with ⟨j, hj⟩
          rcases hb' with ⟨k, hk⟩
          exfalso
          rcases lt_trichotomy j k with hlt | rfl | hgt
          · exact h3 ⟨j, k, hlt, by omega⟩
          · exact h2 ⟨j, by omega⟩
          · exact h3 ⟨k, j, hgt, by omega⟩
        · simp
        · simp
        · simp
      rw [hS0', hS20, add_zero]
    constructor
    · constructor
      · intro h
        by_contra hnot
        have hnot1 : ¬∃ k : ℕ, n = 3 ^ k := fun hc => hnot (Or.inl hc)
        have hnot2 : ¬∃ k : ℕ, n = 2 * 3 ^ k := fun hc => hnot (Or.inr hc)
        by_cases h3 : ∃ j k : ℕ, j < k ∧ n = 3 ^ j + 3 ^ k
        · rw [hval3 h3] at h; exact absurd h (by decide)
        · rw [hval0 hnot1 hnot2 h3] at h; exact absurd h (by decide)
      · rintro (h1 | h2)
        · exact hval h1
        · exact hval2 h2
    · constructor
      · intro h
        by_contra h3
        by_cases h1 : ∃ k : ℕ, n = 3 ^ k
        · rw [hval h1] at h; exact absurd h (by decide)
        · by_cases h2 : ∃ k : ℕ, n = 2 * 3 ^ k
          · rw [hval2 h2] at h; exact absurd h (by decide)
          · rw [hval0 h1 h2 h3] at h; exact absurd h (by decide)
      · exact hval3
  -- Combine all three residue classes mod 3
  constructor
  · intro n hn
    have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · have hn0 : n = 3 * (n / 3) := by omega
      have hm1 : 1 ≤ n / 3 := by omega
      conv_lhs => rw [hn0]
      rw [ha_mul3 (n / 3) hm1]
      constructor
      · intro hc; exact absurd hc (by decide)
      · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
        · rcases k with _ | k'
          · simp at hk
          · rw [pow_succ'] at hk; omega
        · rcases k with _ | k'
          · simp at hk; omega
          · rw [pow_succ'] at hk; omega
    · have hn1 : n = 3 * (n / 3) + 1 := by omega
      have haP : (a n : ZMod 3) = PowerSeries.coeff (n / 3 + 1) (S + S ^ 2) := by
        conv_lhs => rw [hn1]
        have := (huniq (n / 3)).1
        simpa [P, P₀] using this
      rw [haP, (hS_sq (n / 3 + 1)).1]
      constructor
      · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
        · exact Or.inl ⟨k + 1, by rw [pow_succ']; omega⟩
        · exact Or.inr ⟨k + 1, by rw [pow_succ']; omega⟩
      · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
        · rcases k with _ | k'
          · simp at hk
          · exact Or.inl ⟨k', by rw [pow_succ'] at hk; omega⟩
        · rcases k with _ | k'
          · simp at hk; omega
          · exact Or.inr ⟨k', by rw [pow_succ'] at hk; omega⟩
    · have hn2 : n = 3 * (n / 3) + 2 := by omega
      have haQ : (a n : ZMod 3) = 2 * PowerSeries.coeff (n / 3 + 1) S := by
        conv_lhs => rw [hn2]
        have := (huniq (n / 3)).2
        simpa [Q, Q₀] using this
      rw [haQ]
      constructor
      · intro h
        exfalso
        simp only [S, PowerSeries.coeff_mk] at h
        split_ifs at h <;> exact absurd h (by decide)
      · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
        · rcases k with _ | k'
          · simp at hk
          · rw [pow_succ'] at hk; omega
        · rcases k with _ | k'
          · simp at hk; omega
          · rw [pow_succ'] at hk; omega
  · intro n hn
    have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · have hn0 : n = 3 * (n / 3) := by omega
      have hm1 : 1 ≤ n / 3 := by omega
      conv_lhs => rw [hn0]
      rw [ha_mul3 (n / 3) hm1]
      constructor
      · intro hc; exact absurd hc (by decide)
      · rintro ⟨j, k, hjk, hk⟩
        rcases j with _ | j'
        · rcases k with _ | k'
          · omega
          · rw [pow_zero, pow_succ'] at hk; omega
        · rcases k with _ | k'
          · omega
          · rw [pow_succ', pow_succ'] at hk; omega
    · have hn1 : n = 3 * (n / 3) + 1 := by omega
      have haP : (a n : ZMod 3) = PowerSeries.coeff (n / 3 + 1) (S + S ^ 2) := by
        conv_lhs => rw [hn1]
        have := (huniq (n / 3)).1
        simpa [P, P₀] using this
      rw [haP, (hS_sq (n / 3 + 1)).2]
      constructor
      · rintro ⟨j, k, hjk, hk⟩
        exact ⟨j + 1, k + 1, by omega, by rw [pow_succ', pow_succ']; omega⟩
      · rintro ⟨j, k, hjk, hk⟩
        rcases j with _ | j'
        · rcases k with _ | k'
          · omega
          · rw [pow_zero, pow_succ'] at hk; omega
        · rcases k with _ | k'
          · omega
          · rw [pow_succ', pow_succ'] at hk
            exact ⟨j', k', by omega, by omega⟩
    · have hn2 : n = 3 * (n / 3) + 2 := by omega
      have haQ : (a n : ZMod 3) = 2 * PowerSeries.coeff (n / 3 + 1) S := by
        conv_lhs => rw [hn2]
        have := (huniq (n / 3)).2
        simpa [Q, Q₀] using this
      rw [haQ]
      simp only [S, PowerSeries.coeff_mk]
      constructor
      · intro h
        have hex : ∃ k : ℕ, n / 3 + 1 = 3 ^ k := by
          by_contra hnot
          rw [if_neg hnot, mul_zero] at h
          exact absurd h (by decide)
        rcases hex with ⟨k, hk⟩
        exact ⟨0, k + 1, by omega, by rw [pow_zero, pow_succ']; omega⟩
      · rintro ⟨j, k, hjk, hk⟩
        rcases j with _ | j'
        · rcases k with _ | k'
          · omega
          · rw [pow_zero, pow_succ'] at hk
            have hex : ∃ l : ℕ, n / 3 + 1 = 3 ^ l := ⟨k', by omega⟩
            rw [if_pos hex, mul_one]
        · rcases k with _ | k'
          · omega
          · rw [pow_succ', pow_succ'] at hk; omega

end OEISA397242Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a397242.main := by
  intro a ha0 ha1 hrec
  have hdiv := OEISA397242Aux.div_and_b_rec a ha1 hrec
  exact ⟨OEISA397242Aux.part1_parity a ha0 ha1 hdiv,
    OEISA397242Aux.part23_mod3 a ha1 hdiv⟩
