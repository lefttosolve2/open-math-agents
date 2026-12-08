import OMAReductions.R_oeis_a048331_R1

/-! The base-6 repdigits in increasing order are `0` followed by `rd L d` (the number with `L`
base-6 digits all equal to `d`) for `L = 1, 2, ...` and `d = 1, ..., 5`. We define the explicit
sequence `g 0 = 0`, `g (n + 1) = rd (n / 5 + 1) (n % 5 + 1)` and check:
* `5 rd L d + d = d 6 ^ L`, which gives `g n < g (n + 1)`;
* the base-6 digits of `rd (L + 1) d` are `L + 1` copies of `d` (induction with `Nat.digits_add`),
  so every `g n` is a repdigit, and every repdigit `m ≠ 0` with `L + 1` digits equal to `d` is
  `g (5 L + d)`.
Hence `a = g` by `Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn`. From `rd (L + 1) d = d + 6 rd L d`
we get `a n + 6 a (n - 10) = 7 a (n - 5)` for `n ≥ 10`, and `a 0, ..., a 9 = 0, 1, 2, 3, 4, 5, 7,
14, 21, 28`. The polynomial factor is `1 - 7 X ^ 5 + 6 X ^ 10`, so the coefficient of `X ^ n` on the
left is `a n - 7 a (n - 5) + 6 a (n - 10)` (terms present when the index is nonnegative), which is
`n` for `1 ≤ n ≤ 5` and `0` otherwise, matching `X + 2 X ^ 2 + 3 X ^ 3 + 4 X ^ 4 + 5 X ^ 5`. -/

namespace OMA.Sol_oeis_a048331_R1_H1
open OMA.S_oeis_a048331

/-- The number whose base-6 expansion is `L` copies of the digit `d`. -/
def rd (L d : ℕ) : ℕ := Nat.ofDigits 6 (List.replicate L d)

/-- The explicit list of base-6 repdigits. -/
def g : ℕ → ℕ
  | 0 => 0
  | n + 1 => rd (n / 5 + 1) (n % 5 + 1)

theorem rd_zero (d : ℕ) : rd 0 d = 0 := rfl

theorem rd_succ (L d : ℕ) : rd (L + 1) d = d + 6 * rd L d := rfl

theorem rd_closed (L d : ℕ) : 5 * rd L d + d = d * 6 ^ L := by
  induction L with
  | zero => simp [rd_zero]
  | succ L ih =>
    rw [rd_succ, pow_succ]
    nlinarith [ih]

theorem digits_rd (L d : ℕ) (hd1 : 1 ≤ d) (hd6 : d < 6) :
    Nat.digits 6 (rd (L + 1) d) = List.replicate (L + 1) d := by
  induction L with
  | zero =>
    show Nat.digits 6 (d + 6 * 0) = [d]
    rw [mul_zero, add_zero, Nat.digits_of_lt 6 d (by omega) hd6]
  | succ L ih =>
    show Nat.digits 6 (d + 6 * rd (L + 1) d) = d :: List.replicate (L + 1) d
    rw [Nat.digits_add 6 (by norm_num) d (rd (L + 1) d) hd6 (Or.inl (by omega)), ih]

theorem g_eq (L e : ℕ) (he : e < 5) : g (5 * L + e + 1) = rd (L + 1) (e + 1) := by
  have h1 : (5 * L + e) / 5 = L := by omega
  have h2 : (5 * L + e) % 5 = e := by omega
  show rd ((5 * L + e) / 5 + 1) ((5 * L + e) % 5 + 1) = rd (L + 1) (e + 1)
  rw [h1, h2]

theorem g_rep (n : ℕ) : Rep (g n) := by
  cases n with
  | zero =>
    intro x hx
    change x ∈ Nat.digits 6 0 at hx
    simp at hx
  | succ m =>
    intro x hx y hy
    have hd := digits_rd (m / 5) (m % 5 + 1) (by omega) (by omega)
    change x ∈ Nat.digits 6 (rd (m / 5 + 1) (m % 5 + 1)) at hx
    change y ∈ Nat.digits 6 (rd (m / 5 + 1) (m % 5 + 1)) at hy
    rw [hd, List.mem_replicate] at hx hy
    omega

theorem g_lt_succ (n : ℕ) : g n < g (n + 1) := by
  cases n with
  | zero => decide
  | succ m =>
    change rd (m / 5 + 1) (m % 5 + 1) < rd ((m + 1) / 5 + 1) ((m + 1) % 5 + 1)
    rcases Nat.lt_or_ge (m % 5) 4 with h4 | h4
    · have e1 : (m + 1) / 5 = m / 5 := by omega
      have e2 : (m + 1) % 5 = m % 5 + 1 := by omega
      rw [e1, e2]
      have c1 := rd_closed (m / 5 + 1) (m % 5 + 1)
      have c2 := rd_closed (m / 5 + 1) (m % 5 + 1 + 1)
      have hP : 6 ^ 1 ≤ 6 ^ (m / 5 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_one] at hP
      nlinarith
    · have e1 : (m + 1) / 5 = m / 5 + 1 := by omega
      have e2 : (m + 1) % 5 = 0 := by omega
      have e3 : m % 5 + 1 = 5 := by omega
      rw [e1, e2, e3, zero_add]
      have c1 := rd_closed (m / 5 + 1) 5
      have c2 := rd_closed (m / 5 + 1 + 1) 1
      rw [pow_succ] at c2
      nlinarith

theorem g_strictMono : StrictMono g := strictMono_nat_of_lt_succ g_lt_succ

theorem g_surj {m : ℕ} (hm : Rep m) : ∃ n, g n = m := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · exact ⟨0, rfl⟩
  · have hm0 : m ≠ 0 := hpos.ne'
    have hne : Nat.digits 6 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm0
    have hd0 : (Nat.digits 6 m).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero 6 hm0
    have hd6 : (Nat.digits 6 m).getLast hne < 6 :=
      Nat.digits_lt_base (by norm_num) (List.getLast_mem hne)
    have hrep : Nat.digits 6 m =
        List.replicate (Nat.digits 6 m).length ((Nat.digits 6 m).getLast hne) :=
      List.eq_replicate_length.mpr (fun b hb => hm b hb _ (List.getLast_mem hne))
    have hlen : (Nat.digits 6 m).length ≠ 0 := fun h => hne (List.eq_nil_of_length_eq_zero h)
    obtain ⟨d, hd⟩ : ∃ d, (Nat.digits 6 m).getLast hne = d := ⟨_, rfl⟩
    rw [hd] at hd0 hd6 hrep
    obtain ⟨L, hL⟩ : ∃ L, (Nat.digits 6 m).length = L := ⟨_, rfl⟩
    rw [hL] at hrep hlen
    obtain ⟨K, rfl⟩ : ∃ K, L = K + 1 := ⟨L - 1, by omega⟩
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    refine ⟨5 * K + e + 1, ?_⟩
    rw [g_eq K e (by omega)]
    calc rd (K + 1) (e + 1) = Nat.ofDigits 6 (List.replicate (K + 1) (e + 1)) := rfl
      _ = Nat.ofDigits 6 (Nat.digits 6 m) := by rw [hrep]
      _ = m := Nat.ofDigits_digits 6 m

theorem a_eq_g (n : ℕ) : a n = g n := by
  have hinf : (Set.ofPred Rep).Infinite :=
    (Set.infinite_range_of_injective g_strictMono.injective).mono (by
      rintro _ ⟨k, rfl⟩
      exact g_rep k)
  have hall : ∀ k : ℕ, k ∈ {k : ℕ | ∀ hf : (Set.ofPred Rep).Finite, k < hf.toFinset.card} :=
    fun k hf => absurd hf hinf
  exact (Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p := Rep) g
    (fun m hm => (g_surj hm).elim fun k hk => ⟨k, hall k, hk⟩)
    (fun k _ => g_rep k)
    (fun x _ y _ hxy => g_strictMono hxy) (hall n)).symm

theorem g_small : g 0 = 0 ∧ g 1 = 1 ∧ g 2 = 2 ∧ g 3 = 3 ∧ g 4 = 4 ∧ g 5 = 5 ∧ g 6 = 7 ∧
    g 7 = 14 ∧ g 8 = 21 ∧ g 9 = 28 := by
  decide

theorem a_rec (n : ℕ) (hn : 10 ≤ n) : a n + 6 * a (n - 10) = 7 * a (n - 5) := by
  simp only [a_eq_g]
  rcases Nat.lt_or_ge n 11 with h | h
  · obtain rfl : n = 10 := by omega
    decide
  · obtain ⟨M, e, he, rfl⟩ : ∃ M e, e < 5 ∧ n = 5 * (M + 1 + 1) + e + 1 :=
      ⟨(n - 1) / 5 - 2, (n - 1) % 5, Nat.mod_lt _ (by norm_num), by omega⟩
    have h1 : 5 * (M + 1 + 1) + e + 1 - 10 = 5 * M + e + 1 := by omega
    have h2 : 5 * (M + 1 + 1) + e + 1 - 5 = 5 * (M + 1) + e + 1 := by omega
    rw [h1, h2, g_eq _ _ he, g_eq _ _ he, g_eq _ _ he, rd_succ (M + 1 + 1), rd_succ (M + 1)]
    omega

end OMA.Sol_oeis_a048331_R1_H1

open OMA.S_oeis_a048331 OMA.Sol_oeis_a048331_R1_H1 PowerSeries in
theorem OMA.solution : OMA.R_oeis_a048331_R1.H1 := by
  unfold OMA.R_oeis_a048331_R1.H1
  have hL : PowerSeries.mk (fun n => (a n : ℚ)) *
        ((X - 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * (6 * X ^ 5 - 1)) =
      PowerSeries.mk (fun n => (a n : ℚ)) - C (7 : ℚ) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 5)
        + C (6 : ℚ) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 10) := by
    rw [map_ofNat C 7, map_ofNat C 6]
    ring
  have hR : (X : PowerSeries ℚ) * (1 + 2 * X + 3 * X ^ 2 + 4 * X ^ 3 + 5 * X ^ 4) =
      C (1 : ℚ) * X ^ 1 + C (2 : ℚ) * X ^ 2 + C (3 : ℚ) * X ^ 3 + C (4 : ℚ) * X ^ 4
        + C (5 : ℚ) * X ^ 5 := by
    rw [map_one, map_ofNat C 2, map_ofNat C 3, map_ofNat C 4, map_ofNat C 5]
    ring
  refine hL.trans (Eq.trans ?_ hR.symm)
  ext n
  simp only [map_add, map_sub, coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  rcases Nat.lt_or_ge n 10 with h | h
  · obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9⟩ := g_small
    interval_cases n <;> norm_num [a_eq_g, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]
  · have hq : (a n : ℚ) + 6 * (a (n - 10) : ℚ) = 7 * (a (n - 5) : ℚ) := by
      exact_mod_cast a_rec n h
    rw [if_pos (by omega : 5 ≤ n), if_pos h, if_neg (by omega : ¬ n = 1),
      if_neg (by omega : ¬ n = 2), if_neg (by omega : ¬ n = 3), if_neg (by omega : ¬ n = 4),
      if_neg (by omega : ¬ n = 5)]
    linarith
