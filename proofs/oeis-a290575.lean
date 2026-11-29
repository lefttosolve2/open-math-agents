import OMAStatements.S_oeis_a290575

namespace OMA.P_oeis_a290575

open OMA.S_oeis_a290575

/-!
## Part 1: Integer Square Root of the Generating Function of A290575

For every n >= 1 and k : Nat, C(n, k) * C(2*k, n) = C(2*k, k) * C(k, n - k) when k <= n,
and C(2*k, k) = 2 * C(2*k - 1, k - 1) is even for k >= 1. Hence 4 divides a n for all n >= 1,
allowing recursive construction of an integer power series G with G ^ 2 = PowerSeries.mk a.
-/

private lemma two_dvd_central_binom (k : ℕ) (hk : 1 ≤ k) : 2 ∣ (2 * k).choose k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  rw [h1, Nat.choose_succ_succ]
  have hsymm : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    have := Nat.choose_symm (n := 2 * m + 1) (k := m) (by omega)
    have hsub : 2 * m + 1 - m = m + 1 := by omega
    rw [hsub] at this
    exact this
  rw [hsymm, ← two_mul]
  exact dvd_mul_right 2 _

private lemma two_dvd_term (n k : ℕ) (hn : 1 ≤ n) :
    2 ∣ n.choose k * (2 * k).choose n := by
  by_cases hk0 : k = 0
  · subst hk0
    have h0 : (2 * 0).choose n = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h0, mul_zero]
    exact dvd_zero 2
  · by_cases hkn : k ≤ n
    · have hmul : (2 * k).choose n * n.choose k =
          (2 * k).choose k * (2 * k - k).choose (n - k) := Nat.choose_mul hkn
      rw [mul_comm, hmul]
      exact dvd_mul_of_dvd_left (two_dvd_central_binom k (by omega)) _
    · have h0 : n.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h0, zero_mul]
      exact dvd_zero 2

private lemma four_dvd_a (n : ℕ) (hn : 1 ≤ n) : 4 ∣ a n := by
  unfold a
  apply Finset.dvd_sum
  intro k _
  obtain ⟨q, hq⟩ := two_dvd_term n k hn
  refine ⟨q ^ 2, ?_⟩
  rw [hq]
  ring

private def g : ℕ → ℤ
  | 0 => 1
  | n + 1 =>
    ((a (n + 1) : ℤ) -
      ∑ j ∈ (Finset.range n).attach, g (j.1 + 1) * g (n - j.1)) / 2
termination_by n => n
decreasing_by
  all_goals
    have hj := Finset.mem_range.mp j.2
    omega

private lemma g_zero : g 0 = 1 := by
  rw [g]

private lemma g_succ (n : ℕ) :
    g (n + 1) = ((a (n + 1) : ℤ) - ∑ j ∈ Finset.range n, g (j + 1) * g (n - j)) / 2 := by
  conv_lhs => rw [g]
  congr 1
  congr 1
  exact Finset.sum_attach (Finset.range n) (fun j => g (j + 1) * g (n - j))

private lemma g_spec (n : ℕ) :
    (1 ≤ n → (2 : ℤ) ∣ g n) ∧ ∑ j ∈ Finset.range (n + 1), g j * g (n - j) = (a n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      refine ⟨fun h => by omega, ?_⟩
      simp [g_zero, a]
    | succ m =>
      have hS4 : (4 : ℤ) ∣ ∑ j ∈ Finset.range m, g (j + 1) * g (m - j) := by
        apply Finset.dvd_sum
        intro j hj
        have hjm : j < m := Finset.mem_range.mp hj
        have h1 : (2 : ℤ) ∣ g (j + 1) := (ih (j + 1) (by omega)).1 (by omega)
        have h2 : (2 : ℤ) ∣ g (m - j) := (ih (m - j) (by omega)).1 (by omega)
        obtain ⟨u, hu⟩ := h1
        obtain ⟨v, hv⟩ := h2
        refine ⟨u * v, ?_⟩
        rw [hu, hv]
        ring
      have ha4 : (4 : ℤ) ∣ (a (m + 1) : ℤ) := by
        obtain ⟨q, hq⟩ := four_dvd_a (m + 1) (by omega)
        exact ⟨(q : ℤ), by exact_mod_cast hq⟩
      have hdiff4 : (4 : ℤ) ∣ (a (m + 1) : ℤ) - ∑ j ∈ Finset.range m, g (j + 1) * g (m - j) :=
        dvd_sub ha4 hS4
      obtain ⟨q, hq⟩ := hdiff4
      have hgm : g (m + 1) = 2 * q := by
        rw [g_succ, hq]
        omega
      refine ⟨fun _ => ⟨q, hgm⟩, ?_⟩
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.sub_self, Nat.sub_zero, g_zero, one_mul, mul_one,
        Nat.succ_sub_succ_eq_sub]
      have hsum_eq : ∑ x ∈ Finset.range m, g (x + 1) * g (m - x) =
          (a (m + 1) : ℤ) - 4 * q := by omega
      rw [hsum_eq, hgm]
      ring

private lemma part1 : ∃ G : PowerSeries ℤ, G ^ 2 = PowerSeries.mk fun n => (a n : ℤ) := by
  refine ⟨PowerSeries.mk g, ?_⟩
  ext n
  rw [sq, PowerSeries.coeff_mul, PowerSeries.coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    (PowerSeries.coeff i) (PowerSeries.mk g) * (PowerSeries.coeff j) (PowerSeries.mk g))]
  have hcongr : ∑ j ∈ Finset.range (n + 1),
      (PowerSeries.coeff j) (PowerSeries.mk g) * (PowerSeries.coeff (n - j)) (PowerSeries.mk g) =
      ∑ j ∈ Finset.range (n + 1), g j * g (n - j) := by
    apply Finset.sum_congr rfl
    intro j _
    simp [PowerSeries.coeff_mk]
  rw [hcongr]
  exact (g_spec n).2

/-!
## Section 2: Three-Term Apery Recurrence for a(n) via WZ Certificate
-/

private def aperyRec (u : ℕ → ℚ) (n : ℕ) : Prop :=
  ((n + 2 : ℚ) ^ 3) * u (n + 2) -
    4 * (2 * (n : ℚ) + 3) * (3 * (n : ℚ) ^ 2 + 9 * (n : ℚ) + 7) * u (n + 1) +
    16 * ((n + 1 : ℚ) ^ 3) * u n = 0

private lemma aperyRec_unique_01 (u v : ℕ → ℚ)
    (hu : ∀ n, aperyRec u n) (hv : ∀ n, aperyRec v n)
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : ∀ n, u n = v n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact h0
    | 1 => exact h1
    | m + 2 =>
      have hru := hu m
      have hrv := hv m
      unfold aperyRec at hru hrv
      have hm1 : u (m + 1) = v (m + 1) := ih (m + 1) (by omega)
      have hm0 : u m = v m := ih m (by omega)
      rw [hm1, hm0] at hru
      have hne : ((m + 2 : ℚ) ^ 3) ≠ 0 := by positivity
      have hdiff : ((m + 2 : ℚ) ^ 3) * (u (m + 2) - v (m + 2)) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne)

private lemma aperyRec_unique_012 (u v : ℕ → ℚ)
    (hu : ∀ n, 1 ≤ n → aperyRec u n) (hv : ∀ n, 1 ≤ n → aperyRec v n)
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : ∀ n, u n = v n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | m + 3 =>
      have hru := hu (m + 1) (by omega)
      have hrv := hv (m + 1) (by omega)
      unfold aperyRec at hru hrv
      have hm2 : u (m + 2) = v (m + 2) := ih (m + 2) (by omega)
      have hm1 : u (m + 1) = v (m + 1) := ih (m + 1) (by omega)
      rw [hm2, hm1] at hru
      have hne : (((m + 1 : ℕ) + 2 : ℚ) ^ 3) ≠ 0 := by positivity
      have hdiff : (((m + 1 : ℕ) + 2 : ℚ) ^ 3) * (u (m + 3) - v (m + 3)) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne)

private def wzF (n k : ℕ) : ℚ :=
  (((n.choose k * (2 * k).choose n : ℕ) : ℚ) ^ 2)

private def wzH (n k : ℕ) : ℚ :=
  if k ≤ n + 2 ∧ n ≤ 2 * k then
    ((Nat.factorial (2 * k) : ℚ) /
      ((Nat.factorial k : ℚ) * (Nat.factorial (n + 2 - k) : ℚ) *
        (Nat.factorial (2 * k - n) : ℚ))) ^ 2
  else 0

private def wzQ (n k : ℚ) : ℚ :=
  (2 * k - n) * (2 * k - n - 1) *
    (-80 * k + 256 * k ^ 2 - 216 * k ^ 3 + 48 * k ^ 4 +
      40 * n - 344 * n * k + 588 * n * k ^ 2 - 288 * n * k ^ 3 + 32 * n * k ^ 4 +
      108 * n ^ 2 - 452 * n ^ 2 * k + 428 * n ^ 2 * k ^ 2 - 96 * n ^ 2 * k ^ 3 +
      106 * n ^ 3 - 238 * n ^ 3 * k + 100 * n ^ 3 * k ^ 2 +
      45 * n ^ 4 - 44 * n ^ 4 * k + 7 * n ^ 5)

private def wzG (n k : ℕ) : ℚ := wzQ (n : ℚ) (k : ℚ) * wzH n k

private lemma choose_mul_choose_eq_fact (m k : ℕ) (hkm : k ≤ m) (hm2k : m ≤ 2 * k) :
    ((m.choose k * (2 * k).choose m : ℕ) : ℚ) =
      (Nat.factorial (2 * k) : ℚ) /
        ((Nat.factorial k : ℚ) * (Nat.factorial (m - k) : ℚ) * (Nat.factorial (2 * k - m) : ℚ)) := by
  have h1 : (m.choose k : ℚ) * (k.factorial : ℚ) * ((m - k).factorial : ℚ) = (m.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
  have h2 : ((2 * k).choose m : ℚ) * (m.factorial : ℚ) * ((2 * k - m).factorial : ℚ) =
      ((2 * k).factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm2k
  have hfk : (k.factorial : ℚ) ≠ 0 := by positivity
  have hfm : (m.factorial : ℚ) ≠ 0 := by positivity
  have hfmk : ((m - k).factorial : ℚ) ≠ 0 := by positivity
  have hf2km : ((2 * k - m).factorial : ℚ) ≠ 0 := by positivity
  rw [Nat.cast_mul]
  field_simp
  calc
    (m.choose k : ℚ) * ((2 * k).choose m : ℚ) * (k.factorial : ℚ) * ((m - k).factorial : ℚ) *
        ((2 * k - m).factorial : ℚ)
      = ((m.choose k : ℚ) * (k.factorial : ℚ) * ((m - k).factorial : ℚ)) *
          ((2 * k).choose m : ℚ) * ((2 * k - m).factorial : ℚ) := by ring
    _ = ((2 * k).choose m : ℚ) * (m.factorial : ℚ) * ((2 * k - m).factorial : ℚ) := by
        rw [h1]; ring
    _ = ((2 * k).factorial : ℚ) := h2

private lemma fact_succ_sub (a b : ℕ) (h : b ≤ a) :
    ((a + 1 - b).factorial : ℚ) = ((a + 1 : ℚ) - (b : ℚ)) * ((a - b).factorial : ℚ) := by
  have h1 : a + 1 - b = (a - b) + 1 := by omega
  rw [h1, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_sub h, Nat.cast_one]
  ring

private lemma fact_add2_sub (n k : ℕ) (h : k ≤ n + 1) :
    ((n + 2 - k).factorial : ℚ) = ((n + 2 : ℚ) - (k : ℚ)) * ((n + 1 - k).factorial : ℚ) := by
  have hs := fact_succ_sub (n + 1) k h
  have h1 : n + 1 + 1 = n + 2 := by omega
  rw [h1] at hs
  push_cast at hs
  linarith

private lemma wzF_eq_0 (n k : ℕ) (hk : k ≤ n + 2) (h2k : n ≤ 2 * k) :
    wzF n k = (((n + 2 : ℚ) - k) * ((n + 1 : ℚ) - k)) ^ 2 * wzH n k := by
  unfold wzF wzH
  rw [if_pos ⟨hk, h2k⟩]
  by_cases hkn : k ≤ n
  · rw [choose_mul_choose_eq_fact n k hkn h2k]
    have hf1 := fact_add2_sub n k (by omega)
    have hf2 := fact_succ_sub n k hkn
    rw [hf1, hf2]
    have hfk : (k.factorial : ℚ) ≠ 0 := by positivity
    have hfnk : ((n - k).factorial : ℚ) ≠ 0 := by positivity
    have hf2kn : ((2 * k - n).factorial : ℚ) ≠ 0 := by positivity
    have hd1 : ((n + 2 : ℚ) - k) ≠ 0 := by
      have : (k : ℚ) ≤ n := by exact_mod_cast hkn
      linarith
    have hd2 : ((n + 1 : ℚ) - k) ≠ 0 := by
      have : (k : ℚ) ≤ n := by exact_mod_cast hkn
      linarith
    field_simp
  · have hch : n.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hcases : k = n + 1 ∨ k = n + 2 := by omega
    rcases hcases with rfl | rfl <;> simp [hch]

private lemma wzF_eq_1 (n k : ℕ) (hk : k ≤ n + 2) (h2k : n ≤ 2 * k) :
    wzF (n + 1) k = (((n + 2 : ℚ) - k) * (2 * (k : ℚ) - n)) ^ 2 * wzH n k := by
  unfold wzF wzH
  rw [if_pos ⟨hk, h2k⟩]
  by_cases hkn1 : k ≤ n + 1
  · by_cases h2kn1 : n + 1 ≤ 2 * k
    · rw [choose_mul_choose_eq_fact (n + 1) k hkn1 h2kn1]
      have hf1 := fact_add2_sub n k hkn1
      have hf2 : ((2 * k - n).factorial : ℚ) =
          (2 * (k : ℚ) - n) * ((2 * k - (n + 1)).factorial : ℚ) := by
        have hs : 2 * k - n = (2 * k - (n + 1)) + 1 := by omega
        rw [hs, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_sub h2kn1,
          Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        ring
      rw [hf1, hf2]
      have hfk : (k.factorial : ℚ) ≠ 0 := by positivity
      have hfn1k : ((n + 1 - k).factorial : ℚ) ≠ 0 := by positivity
      have hf2kn1 : ((2 * k - (n + 1)).factorial : ℚ) ≠ 0 := by positivity
      have hd1 : ((n + 2 : ℚ) - k) ≠ 0 := by
        have : (k : ℚ) ≤ n + 1 := by exact_mod_cast hkn1
        linarith
      have hd2 : (2 * (k : ℚ) - n) ≠ 0 := by
        have : (n : ℚ) + 1 ≤ 2 * (k : ℚ) := by exact_mod_cast h2kn1
        linarith
      field_simp
    · have hch : (2 * k).choose (n + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have heq : 2 * k = n := by omega
      have heqQ : 2 * (k : ℚ) = (n : ℚ) := by exact_mod_cast heq
      simp [hch, heqQ]
  · have hch : (n + 1).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have heq : k = n + 2 := by omega
    subst heq
    simp

private lemma wzF_eq_2 (n k : ℕ) (hk : k ≤ n + 2) (h2k : n ≤ 2 * k) :
    wzF (n + 2) k = ((2 * (k : ℚ) - n) * (2 * (k : ℚ) - n - 1)) ^ 2 * wzH n k := by
  unfold wzF wzH
  rw [if_pos ⟨hk, h2k⟩]
  by_cases h2kn2 : n + 2 ≤ 2 * k
  · rw [choose_mul_choose_eq_fact (n + 2) k hk h2kn2]
    have hf1 : ((2 * k - n).factorial : ℚ) =
        (2 * (k : ℚ) - n) * ((2 * k - (n + 1)).factorial : ℚ) := by
      have hs : 2 * k - n = (2 * k - (n + 1)) + 1 := by omega
      rw [hs, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega),
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
    have hf2 : ((2 * k - (n + 1)).factorial : ℚ) =
        (2 * (k : ℚ) - n - 1) * ((2 * k - (n + 2)).factorial : ℚ) := by
      have hs : 2 * k - (n + 1) = (2 * k - (n + 2)) + 1 := by omega
      rw [hs, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_sub h2kn2,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      push_cast
      ring
    rw [hf1, hf2]
    have hfk : (k.factorial : ℚ) ≠ 0 := by positivity
    have hfn2k : ((n + 2 - k).factorial : ℚ) ≠ 0 := by positivity
    have hf2kn2 : ((2 * k - (n + 2)).factorial : ℚ) ≠ 0 := by positivity
    have hd1 : (2 * (k : ℚ) - n) ≠ 0 := by
      have : (n : ℚ) + 2 ≤ 2 * (k : ℚ) := by exact_mod_cast h2kn2
      linarith
    have hd2 : (2 * (k : ℚ) - n - 1) ≠ 0 := by
      have : (n : ℚ) + 2 ≤ 2 * (k : ℚ) := by exact_mod_cast h2kn2
      linarith
    field_simp
  · have hch : (2 * k).choose (n + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hcases : 2 * k = n ∨ 2 * k = n + 1 := by omega
    rcases hcases with heq | heq
    · have heqQ : 2 * (k : ℚ) = (n : ℚ) := by exact_mod_cast heq
      simp [hch, heqQ]
    · have heqQ : 2 * (k : ℚ) = (n : ℚ) + 1 := by exact_mod_cast heq
      rw [hch, mul_zero, Nat.cast_zero, zero_pow (by norm_num), heqQ]
      ring

private lemma wzH_succ (n k : ℕ) (hk : k ≤ n + 2) (h2k : n ≤ 2 * k) :
    ((2 * (k : ℚ) - n + 2) * (2 * (k : ℚ) - n + 1)) ^ 2 * wzH n (k + 1) =
      (2 * (2 * (k : ℚ) + 1) * ((n + 2 : ℚ) - k)) ^ 2 * wzH n k := by
  unfold wzH
  by_cases hk1 : k + 1 ≤ n + 2
  · rw [if_pos ⟨hk1, by omega⟩, if_pos ⟨hk, h2k⟩]
    have h2k_s : ((2 * (k + 1)).factorial : ℚ) =
        (2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1) * ((2 * k).factorial : ℚ) := by
      have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hk_s : ((k + 1).factorial : ℚ) = ((k : ℚ) + 1) * (k.factorial : ℚ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hnk_s : ((n + 2 - k).factorial : ℚ) =
        ((n + 2 : ℚ) - k) * ((n + 2 - (k + 1)).factorial : ℚ) := by
      have h1 : n + 2 - k = (n + 2 - (k + 1)) + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hk1]
      push_cast
      ring
    have h2kn_s : ((2 * (k + 1) - n).factorial : ℚ) =
        (2 * (k : ℚ) - n + 2) * (2 * (k : ℚ) - n + 1) * ((2 * k - n).factorial : ℚ) := by
      have h1 : 2 * (k + 1) - n = ((2 * k - n) + 1) + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      rw [Nat.cast_sub h2k]
      push_cast
      ring
    rw [h2k_s, hk_s, hnk_s, h2kn_s]
    have hfk : (k.factorial : ℚ) ≠ 0 := by positivity
    have hfnk1 : ((n + 2 - (k + 1)).factorial : ℚ) ≠ 0 := by positivity
    have hf2kn : ((2 * k - n).factorial : ℚ) ≠ 0 := by positivity
    have hk1_ne : ((k : ℚ) + 1) ≠ 0 := by positivity
    have hd1 : ((n + 2 : ℚ) - k) ≠ 0 := by
      have : (k : ℚ) + 1 ≤ (n : ℚ) + 2 := by exact_mod_cast hk1
      linarith
    have hd2 : (2 * (k : ℚ) - n + 2) ≠ 0 := by
      have : (n : ℚ) ≤ 2 * (k : ℚ) := by exact_mod_cast h2k
      linarith
    have hd3 : (2 * (k : ℚ) - n + 1) ≠ 0 := by
      have : (n : ℚ) ≤ 2 * (k : ℚ) := by exact_mod_cast h2k
      linarith
    field_simp
  · rw [if_neg (fun h => hk1 h.1), if_pos ⟨hk, h2k⟩]
    have heq : k = n + 2 := by omega
    subst heq
    simp

private lemma wz_step (n k : ℕ) :
    ((n + 2 : ℚ) ^ 3) * wzF (n + 2) k -
      4 * (2 * (n : ℚ) + 3) * (3 * (n : ℚ) ^ 2 + 9 * (n : ℚ) + 7) * wzF (n + 1) k +
      16 * ((n + 1 : ℚ) ^ 3) * wzF n k =
    wzG n (k + 1) - wzG n k := by
  by_cases hcond : k ≤ n + 2 ∧ n ≤ 2 * k
  · rcases hcond with ⟨hk, h2k⟩
    have hden_pos : (0 : ℚ) < ((2 * (k : ℚ) - n + 2) * (2 * (k : ℚ) - n + 1)) ^ 2 := by
      have h1 : (n : ℚ) ≤ 2 * (k : ℚ) := by exact_mod_cast h2k
      have h2 : (0 : ℚ) < (2 * (k : ℚ) - n + 2) * (2 * (k : ℚ) - n + 1) := by nlinarith
      exact sq_pos_of_pos h2
    have hden_ne : ((2 * (k : ℚ) - n + 2) * (2 * (k : ℚ) - n + 1)) ^ 2 ≠ 0 := ne_of_gt hden_pos
    apply mul_left_cancel₀ hden_ne
    rw [mul_sub]
    unfold wzG
    have hG1 : ((2 * (k : ℚ) - n + 2) * (2 * (k : ℚ) - n + 1)) ^ 2 *
        (wzQ (n : ℚ) ((k + 1 : ℕ) : ℚ) * wzH n (k + 1)) =
        wzQ (n : ℚ) ((k : ℚ) + 1) * ((2 * (2 * (k : ℚ) + 1) * ((n + 2 : ℚ) - k)) ^ 2 * wzH n k) := by
      rw [Nat.cast_add, Nat.cast_one, ← wzH_succ n k hk h2k]
      ring
    rw [hG1, wzF_eq_0 n k hk h2k, wzF_eq_1 n k hk h2k, wzF_eq_2 n k hk h2k]
    unfold wzQ
    ring
  · have hF0 : wzF n k = 0 := by
      unfold wzF
      by_cases h1 : k ≤ n + 2
      · have h2 : 2 * k < n := by omega
        rw [Nat.choose_eq_zero_of_lt h2, mul_zero, Nat.cast_zero, zero_pow (by norm_num)]
      · rw [Nat.choose_eq_zero_of_lt (by omega : n < k), zero_mul, Nat.cast_zero,
          zero_pow (by norm_num)]
    have hF1 : wzF (n + 1) k = 0 := by
      unfold wzF
      by_cases h1 : k ≤ n + 2
      · have h2 : 2 * k < n := by omega
        rw [Nat.choose_eq_zero_of_lt (by omega : 2 * k < n + 1), mul_zero, Nat.cast_zero,
          zero_pow (by norm_num)]
      · rw [Nat.choose_eq_zero_of_lt (by omega : n + 1 < k), zero_mul, Nat.cast_zero,
          zero_pow (by norm_num)]
    have hF2 : wzF (n + 2) k = 0 := by
      unfold wzF
      by_cases h1 : k ≤ n + 2
      · have h2 : 2 * k < n := by omega
        rw [Nat.choose_eq_zero_of_lt (by omega : 2 * k < n + 2), mul_zero, Nat.cast_zero,
          zero_pow (by norm_num)]
      · rw [Nat.choose_eq_zero_of_lt (by omega : n + 2 < k), zero_mul, Nat.cast_zero,
          zero_pow (by norm_num)]
    have hG0 : wzG n k = 0 := by
      unfold wzG wzH
      rw [if_neg hcond, mul_zero]
    have hG1 : wzG n (k + 1) = 0 := by
      unfold wzG wzH
      by_cases h1 : k ≤ n + 2
      · have h2 : 2 * k < n := by omega
        by_cases h3 : n ≤ 2 * (k + 1)
        · have hcases : 2 * (k + 1) = n ∨ 2 * (k + 1) = n + 1 := by omega
          unfold wzQ
          rcases hcases with heq | heq
          · have heqQ : 2 * ((k + 1 : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast heq
            rw [heqQ]; ring
          · have heqQ : 2 * ((k + 1 : ℕ) : ℚ) = (n : ℚ) + 1 := by exact_mod_cast heq
            rw [heqQ]; ring
        · rw [if_neg (fun h => h3 h.2), mul_zero]
      · rw [if_neg (fun h => h1 (by omega : k ≤ n + 2)), mul_zero]
    rw [hF0, hF1, hF2, hG0, hG1]
    ring

private lemma sum_wzF_eq_a (m N : ℕ) (h : m ≤ N) :
    ∑ k ∈ Finset.range (N + 1), wzF m k = (a m : ℚ) := by
  unfold a wzF
  rw [Nat.cast_sum]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ N + 1))
  intro k _ hk
  have hlt : m < k := by
    simp only [Finset.mem_range] at hk
    omega
  rw [Nat.choose_eq_zero_of_lt hlt, zero_mul, zero_pow (by norm_num), Nat.cast_zero]

private lemma a_aperyRec (n : ℕ) : aperyRec (fun m => (a m : ℚ)) n := by
  unfold aperyRec
  have hsum := Finset.sum_range_sub (wzG n) (n + 3)
  have hG0 : wzG n 0 = 0 := by
    unfold wzG wzH wzQ
    cases n with
    | zero => simp
    | succ m => rw [if_neg (by omega)]; ring
  have hGend : wzG n (n + 3) = 0 := by
    unfold wzG wzH
    rw [if_neg (by omega), mul_zero]
  rw [hG0, hGend, sub_zero] at hsum
  have hstep : ∑ k ∈ Finset.range (n + 3), (wzG n (k + 1) - wzG n k) =
      ((n + 2 : ℚ) ^ 3) * (∑ k ∈ Finset.range (n + 3), wzF (n + 2) k) -
      4 * (2 * (n : ℚ) + 3) * (3 * (n : ℚ) ^ 2 + 9 * (n : ℚ) + 7) *
        (∑ k ∈ Finset.range (n + 3), wzF (n + 1) k) +
      16 * ((n + 1 : ℚ) ^ 3) * (∑ k ∈ Finset.range (n + 3), wzF n k) := by
    have h1 : ∀ k, wzG n (k + 1) - wzG n k =
        ((n + 2 : ℚ) ^ 3) * wzF (n + 2) k -
        4 * (2 * (n : ℚ) + 3) * (3 * (n : ℚ) ^ 2 + 9 * (n : ℚ) + 7) * wzF (n + 1) k +
        16 * ((n + 1 : ℚ) ^ 3) * wzF n k := fun k => (wz_step n k).symm
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hstep, sum_wzF_eq_a (n + 2) (n + 2) le_rfl,
    sum_wzF_eq_a (n + 1) (n + 2) (by omega),
    sum_wzF_eq_a n (n + 2) (by omega)] at hsum
  exact hsum

private lemma a_0 : a 0 = 1 := by decide
private lemma a_1 : a 1 = 4 := by decide
private lemma a_2 : a 2 = 40 := by decide

/-!
## Section 3: Verified Nested Dense Polynomial Engine for Certificate Checks
-/

private class RingOps (α : Type) where
  zero : α
  isZero : α → Bool
  add : α → α → α
  neg : α → α
  smul : Int → α → α
  mul : α → α → α

private instance : RingOps Int where
  zero := 0
  isZero x := x == 0
  add := Int.add
  neg := Int.neg
  smul := Int.mul
  mul := Int.mul

private def pAdd [RingOps α] : List α → List α → List α
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => RingOps.add a b :: pAdd p q

private def pNeg [RingOps α] : List α → List α
  | [] => []
  | a :: p => RingOps.neg a :: pNeg p

private def pSmul [RingOps α] (c : Int) : List α → List α
  | [] => []
  | a :: p => if c == 0 then [] else RingOps.smul c a :: pSmul c p

private def pScale [RingOps α] (c : α) : List α → List α
  | [] => []
  | a :: p => RingOps.mul c a :: pScale c p

private def pMul [RingOps α] : List α → List α → List α
  | [], _ => []
  | _, [] => []
  | a :: p, q =>
    let rest := match pMul p q with
      | [] => []
      | r => RingOps.zero :: r
    if RingOps.isZero a then rest else pAdd (pScale a q) rest

private def pIsZero [RingOps α] : List α → Bool
  | [] => true
  | a :: p => RingOps.isZero a && pIsZero p

private instance [RingOps α] : RingOps (List α) where
  zero := []
  isZero := pIsZero
  add := pAdd
  neg := pNeg
  smul := pSmul
  mul := pMul

private def pEulerAux [RingOps α] (k : Int) : List α → List α
  | [] => []
  | a :: p => RingOps.smul k a :: pEulerAux (k + 1) p

private def pEuler [RingOps α] (p : List α) : List α := pEulerAux 0 p

private def pSub [RingOps α] (p q : α) : α := RingOps.add p (RingOps.neg q)

private def pCoeff [RingOps α] : ℕ → List α → α
  | _, [] => RingOps.zero
  | 0, a :: _ => a
  | k + 1, _ :: p => pCoeff k p

private structure PolyModel (α : Type) [RingOps α] (R : Type) [CommRing R] where
  eval : α → R
  eval_zero : eval RingOps.zero = 0
  eval_isZero : ∀ a, RingOps.isZero a = true → eval a = 0
  eval_add : ∀ a b, eval (RingOps.add a b) = eval a + eval b
  eval_neg : ∀ a, eval (RingOps.neg a) = -eval a
  eval_smul : ∀ c a, eval (RingOps.smul c a) = (c : R) * eval a
  eval_mul : ∀ a b, eval (RingOps.mul a b) = eval a * eval b

private lemma PolyModel.eval_sub {α R : Type} [RingOps α] [CommRing R]
    (M : PolyModel α R) (a b : α) : M.eval (pSub a b) = M.eval a - M.eval b := by
  unfold pSub
  rw [M.eval_add, M.eval_neg, sub_eq_add_neg]

private def intModel (R : Type) [CommRing R] : PolyModel Int R where
  eval n := (n : R)
  eval_zero := by simp [RingOps.zero]
  eval_isZero a h := by
    have : a = 0 := by simpa [RingOps.isZero] using h
    simp [this]
  eval_add a b := by simp [RingOps.add]
  eval_neg a := by
    change ((-a : ℤ) : R) = -(a : R)
    exact Int.cast_neg a
  eval_smul c a := by simp [RingOps.smul]
  eval_mul a b := by simp [RingOps.mul]

private def listEval {α R : Type} [CommRing R] (ev : α → R) (x : R) : List α → R
  | [] => 0
  | a :: p => ev a + x * listEval ev x p

private lemma listEval_pIsZero {α R : Type} [RingOps α] [CommRing R]
    (M : PolyModel α R) (x : R) : ∀ p, pIsZero p = true → listEval M.eval x p = 0
  | [], _ => rfl
  | a :: p, h => by
    simp only [pIsZero, Bool.and_eq_true] at h
    simp only [listEval, M.eval_isZero a h.1, listEval_pIsZero M x p h.2, mul_zero, add_zero]

private lemma listEval_pAdd {α R : Type} [RingOps α] [CommRing R]
    (M : PolyModel α R) (x : R) :
    ∀ p q, listEval M.eval x (pAdd p q) = listEval M.eval x p + listEval M.eval x q
  | [], q => by simp [pAdd, listEval]
  | a :: p, [] => by simp [pAdd, listEval]
  | a :: p, b :: q => by
    simp only [pAdd, listEval, M.eval_add, listEval_pAdd M x p q]
    ring

private lemma listEval_pNeg {α R : Type} [RingOps α] [CommRing R]
    (M : PolyModel α R) (x : R) :
    ∀ p, listEval M.eval x (pNeg p) = -listEval M.eval x p
  | [] => by simp [pNeg, listEval]
  | a :: p => by
    simp only [pNeg, listEval, M.eval_neg, listEval_pNeg M x p]
    ring

private lemma listEval_pSmul {α R : Type} [RingOps α] [CommRing R]
    (M : PolyModel α R) (x : R) (c : Int) :
    ∀ p, listEval M.eval x (pSmul c p) = (c : R) * listEval M.eval x p
  | [] => by simp [pSmul, listEval]
  | a :: p => by
    unfold pSmul
    by_cases hc : c == 0
    · have hc0 : c = 0 := by simpa using hc
      simp [hc0, listEval]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, listEval, M.eval_smul,
        listEval_pSmul M x c p]
      ring

private lemma listEval_pScale {α R : Type} [RingOps α] [CommRing R]
    (M : PolyModel α R) (x : R) (c : α) :
    ∀ q, listEval M.eval x (pScale c q) = M.eval c * listEval M.eval x q
  | [] => by simp [pScale, listEval]
  | b :: q => by
    simp only [pScale, listEval, M.eval_mul, listEval_pScale M x c q]
    ring

private lemma listEval_pMul {α R : Type} [RingOps α] [CommRing R]
    (M : PolyModel α R) (x : R) :
    ∀ p q, listEval M.eval x (pMul p q) = listEval M.eval x p * listEval M.eval x q
  | [], q => by simp [pMul, listEval]
  | a :: p, [] => by simp [pMul, listEval]
  | a :: p, b :: q => by
    have ih := listEval_pMul M x p (b :: q)
    unfold pMul
    have hrest : listEval M.eval x (match pMul p (b :: q) with
        | [] => []
        | r => RingOps.zero :: r) = x * listEval M.eval x (pMul p (b :: q)) := by
      cases h : pMul p (b :: q) with
      | nil => simp [listEval]
      | cons r rs => simp [listEval, M.eval_zero]
    by_cases ha : RingOps.isZero a = true
    · rw [if_pos ha, hrest, ih]
      simp only [listEval, M.eval_isZero a ha, zero_add]
      ring
    · rw [if_neg ha, listEval_pAdd, listEval_pScale, hrest, ih]
      simp only [listEval]
      ring

private def liftModel {α R : Type} [RingOps α] [CommRing R]
    (M : PolyModel α R) (x : R) : PolyModel (List α) R where
  eval := listEval M.eval x
  eval_zero := rfl
  eval_isZero := listEval_pIsZero M x
  eval_add := listEval_pAdd M x
  eval_neg := listEval_pNeg M x
  eval_smul := listEval_pSmul M x
  eval_mul := listEval_pMul M x

private structure EulerOp (R : Type) [CommRing R] where
  fn : R → R
  map_zero : fn 0 = 0
  map_add : ∀ u v, fn (u + v) = fn u + fn v
  map_smul_int : ∀ (c : ℤ) u, fn ((c : R) * u) = (c : R) * fn u
  map_mul : ∀ u v, fn (u * v) = fn u * v + u * fn v

private lemma listEval_pEulerAux {α R : Type} [RingOps α] [CommRing R]
    (M : PolyModel α R) (x : R) (D : EulerOp R)
    (hx : D.fn x = x) (hconst : ∀ a, D.fn (M.eval a) = 0) :
    ∀ (k : Int) (p : List α),
      listEval M.eval x (pEulerAux k p) = (k : R) * listEval M.eval x p + D.fn (listEval M.eval x p)
  | k, [] => by simp [pEulerAux, listEval, D.map_zero]
  | k, a :: p => by
    simp only [pEulerAux, listEval, M.eval_smul,
      listEval_pEulerAux M x D hx hconst (k + 1) p, D.map_add, D.map_mul, hx, hconst a,
      Int.cast_add, Int.cast_one]
    ring

private lemma listEval_pEuler {α R : Type} [RingOps α] [CommRing R]
    (M : PolyModel α R) (x : R) (D : EulerOp R)
    (hx : D.fn x = x) (hconst : ∀ a, D.fn (M.eval a) = 0) (p : List α) :
    listEval M.eval x (pEuler p) = D.fn (listEval M.eval x p) := by
  unfold pEuler
  rw [listEval_pEulerAux M x D hx hconst 0 p]
  simp

private lemma listEval_map {α R : Type} [RingOps α] [CommRing R]
    (M : PolyModel α R) (x : R) (D : EulerOp R) (f : α → α)
    (hx : D.fn x = 0) (hf : ∀ a, M.eval (f a) = D.fn (M.eval a)) :
    ∀ p : List α, listEval M.eval x (p.map f) = D.fn (listEval M.eval x p)
  | [] => by simp [listEval, D.map_zero]
  | a :: p => by
    simp only [List.map_cons, listEval, hf a, listEval_map M x D f hx hf p,
      D.map_add, D.map_mul, hx, zero_mul, zero_add]

private lemma EulerOp.map_listEval_const {α R : Type} [CommRing R]
    (ev : α → R) (x : R) (D : EulerOp R)
    (hx : D.fn x = 0) (hev : ∀ a, D.fn (ev a) = 0) :
    ∀ p : List α, D.fn (listEval ev x p) = 0
  | [] => D.map_zero
  | a :: p => by
    simp only [listEval, D.map_add, D.map_mul, hx, hev a,
      EulerOp.map_listEval_const ev x D hx hev p, zero_mul, mul_zero, add_zero]

private abbrev P1 := List Int
private abbrev P2 := List P1
private abbrev P3 := List P2
private abbrev P4 := List P3

private def e4_0 (p : P4) : P4 := pEuler p
private def e4_1 (p : P4) : P4 := p.map pEuler
private def e4_2 (p : P4) : P4 := p.map (·.map pEuler)
private def e4_3 (p : P4) : P4 := p.map (·.map (·.map pEuler))

private def e3_0 (p : P3) : P3 := pEuler p
private def e3_1 (p : P3) : P3 := p.map pEuler
private def e3_2 (p : P3) : P3 := p.map (·.map pEuler)

private noncomputable def dropCoord {m : ℕ} (i : Fin m) (α : Fin m →₀ ℕ) : Fin m →₀ ℕ :=
  α - Finsupp.single i (α i)

private lemma dropCoord_apply {m : ℕ} (i j : Fin m) (α : Fin m →₀ ℕ) :
    dropCoord i α j = if j = i then 0 else α j := by
  unfold dropCoord
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj, Finsupp.single_eq_of_ne hj]

/-!
## Part 2: Diagonal of 1 / den via Creative Telescoping Certificate
-/

private noncomputable def diag4 (n : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun _ => n

private lemma diag4_apply (n : ℕ) (i : Fin 4) : diag4 n i = n := rfl

private lemma diag4_zero : diag4 0 = 0 := by
  ext i
  simp [diag4_apply]

private def euler4Fn (i : Fin 4) (f : MvPowerSeries (Fin 4) ℚ) : MvPowerSeries (Fin 4) ℚ :=
  fun α => (α i : ℚ) * MvPowerSeries.coeff α f

private lemma coeff_euler4 (i : Fin 4) (α : Fin 4 →₀ ℕ) (f : MvPowerSeries (Fin 4) ℚ) :
    MvPowerSeries.coeff α (euler4Fn i f) = (α i : ℚ) * MvPowerSeries.coeff α f := rfl

private lemma euler4_zero (i : Fin 4) : euler4Fn i 0 = 0 := by
  ext α
  simp [coeff_euler4]

private lemma euler4_add (i : Fin 4) (u v : MvPowerSeries (Fin 4) ℚ) :
    euler4Fn i (u + v) = euler4Fn i u + euler4Fn i v := by
  ext α
  simp only [coeff_euler4, map_add]
  ring

private lemma euler4_smul_int (i : Fin 4) (c : ℤ) (u : MvPowerSeries (Fin 4) ℚ) :
    euler4Fn i ((c : MvPowerSeries (Fin 4) ℚ) * u) = (c : MvPowerSeries (Fin 4) ℚ) * euler4Fn i u := by
  ext α
  have hc : (c : MvPowerSeries (Fin 4) ℚ) = MvPowerSeries.C (c : ℚ) := by simp
  rw [coeff_euler4, hc, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C_mul, coeff_euler4]
  ring

private lemma euler4_mul (i : Fin 4) (u v : MvPowerSeries (Fin 4) ℚ) :
    euler4Fn i (u * v) = euler4Fn i u * v + u * euler4Fn i v := by
  ext α
  simp only [coeff_euler4, map_add, MvPowerSeries.coeff_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hadd : p.1 + p.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hi : (α i : ℚ) = (p.1 i : ℚ) + (p.2 i : ℚ) := by
    rw [← hadd, Finsupp.add_apply, Nat.cast_add]
  rw [hi]
  ring

private def euler4Op (i : Fin 4) : EulerOp (MvPowerSeries (Fin 4) ℚ) where
  fn := euler4Fn i
  map_zero := euler4_zero i
  map_add := euler4_add i
  map_smul_int := euler4_smul_int i
  map_mul := euler4_mul i

private lemma euler4_X (i j : Fin 4) :
    euler4Fn i (MvPowerSeries.X j : MvPowerSeries (Fin 4) ℚ) =
      if i = j then MvPowerSeries.X j else 0 := by
  ext α
  rw [coeff_euler4, MvPowerSeries.coeff_X]
  by_cases h1 : α = Finsupp.single j 1
  · subst h1
    by_cases h2 : i = j
    · subst h2
      simp [MvPowerSeries.coeff_X]
    · simp [h2]
  · by_cases h2 : i = j
    · simp [h1, h2, MvPowerSeries.coeff_X]
    · simp [h1, h2]

private lemma euler4_int (i : Fin 4) (c : ℤ) :
    euler4Fn i (c : MvPowerSeries (Fin 4) ℚ) = 0 := by
  ext α
  rw [coeff_euler4]
  have hc : (c : MvPowerSeries (Fin 4) ℚ) = MvPowerSeries.C (c : ℚ) := by simp
  rw [hc, MvPowerSeries.coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

private noncomputable def M4_0 : PolyModel Int (MvPowerSeries (Fin 4) ℚ) := intModel _
private noncomputable def M4_1 : PolyModel P1 (MvPowerSeries (Fin 4) ℚ) :=
  liftModel M4_0 (MvPowerSeries.X 3)
private noncomputable def M4_2 : PolyModel P2 (MvPowerSeries (Fin 4) ℚ) :=
  liftModel M4_1 (MvPowerSeries.X 2)
private noncomputable def M4_3 : PolyModel P3 (MvPowerSeries (Fin 4) ℚ) :=
  liftModel M4_2 (MvPowerSeries.X 1)
private noncomputable def M4 : PolyModel P4 (MvPowerSeries (Fin 4) ℚ) :=
  liftModel M4_3 (MvPowerSeries.X 0)

private lemma M4_e0 (p : P4) : M4.eval (e4_0 p) = euler4Fn 0 (M4.eval p) := by
  apply listEval_pEuler M4_3 (MvPowerSeries.X 0) (euler4Op 0)
  · simp [euler4Op, euler4_X]
  · intro a
    apply EulerOp.map_listEval_const _ _ (euler4Op 0) (by simp [euler4Op, euler4_X])
    intro b
    apply EulerOp.map_listEval_const _ _ (euler4Op 0) (by simp [euler4Op, euler4_X])
    intro c
    apply EulerOp.map_listEval_const _ _ (euler4Op 0) (by simp [euler4Op, euler4_X])
    intro d
    exact euler4_int 0 d

private lemma M4_e1 (p : P4) : M4.eval (e4_1 p) = euler4Fn 1 (M4.eval p) := by
  apply listEval_map M4_3 (MvPowerSeries.X 0) (euler4Op 1) pEuler (by simp [euler4Op, euler4_X])
  intro a
  apply listEval_pEuler M4_2 (MvPowerSeries.X 1) (euler4Op 1) (by simp [euler4Op, euler4_X])
  intro b
  apply EulerOp.map_listEval_const _ _ (euler4Op 1) (by simp [euler4Op, euler4_X])
  intro c
  apply EulerOp.map_listEval_const _ _ (euler4Op 1) (by simp [euler4Op, euler4_X])
  intro d
  exact euler4_int 1 d

private lemma M4_e2 (p : P4) : M4.eval (e4_2 p) = euler4Fn 2 (M4.eval p) := by
  apply listEval_map M4_3 (MvPowerSeries.X 0) (euler4Op 2) _ (by simp [euler4Op, euler4_X])
  intro a
  apply listEval_map M4_2 (MvPowerSeries.X 1) (euler4Op 2) pEuler (by simp [euler4Op, euler4_X])
  intro b
  apply listEval_pEuler M4_1 (MvPowerSeries.X 2) (euler4Op 2) (by simp [euler4Op, euler4_X])
  intro c
  apply EulerOp.map_listEval_const _ _ (euler4Op 2) (by simp [euler4Op, euler4_X])
  intro d
  exact euler4_int 2 d

private lemma M4_e3 (p : P4) : M4.eval (e4_3 p) = euler4Fn 3 (M4.eval p) := by
  apply listEval_map M4_3 (MvPowerSeries.X 0) (euler4Op 3) _ (by simp [euler4Op, euler4_X])
  intro a
  apply listEval_map M4_2 (MvPowerSeries.X 1) (euler4Op 3) _ (by simp [euler4Op, euler4_X])
  intro b
  apply listEval_map M4_1 (MvPowerSeries.X 2) (euler4Op 3) pEuler (by simp [euler4Op, euler4_X])
  intro c
  apply listEval_pEuler M4_0 (MvPowerSeries.X 3) (euler4Op 3) (by simp [euler4Op, euler4_X])
  intro d
  exact euler4_int 3 d

private def den4 : P4 :=
  [ [ [ [1, -1], [1, -2] ], [ [-1], [-2] ] ],
    [ [ [-1], [-2, 4] ], [ [0, 4], [0, 8] ] ] ]

private def S4 : P4 := [[], [[], [[], [0, 1]]]]
private def S4_2 : P4 := RingOps.mul S4 S4
private def one4 : P4 := [[[[1]]]]

private lemma M4_den4 : M4.eval den4 = den := by
  simp only [M4, M4_3, M4_2, M4_1, M4_0, liftModel, intModel, listEval, den4, den]
  push_cast
  ring

private lemma M4_one4 : M4.eval one4 = 1 := by
  simp [M4, M4_3, M4_2, M4_1, M4_0, liftModel, intModel, listEval, one4]

private lemma M4_S4 :
    M4.eval S4 =
      MvPowerSeries.X (0 : Fin 4) * MvPowerSeries.X 1 * MvPowerSeries.X 2 * MvPowerSeries.X 3 := by
  simp only [M4, M4_3, M4_2, M4_1, M4_0, liftModel, intModel, listEval, S4]
  push_cast
  ring

private lemma den_constantCoeff : MvPowerSeries.constantCoeff den = 1 := by
  unfold den
  simp [map_add, map_sub, map_mul, map_one, MvPowerSeries.constantCoeff_X]

private lemma den_mul_inv : den * den⁻¹ = 1 :=
  MvPowerSeries.mul_inv_cancel den (by rw [den_constantCoeff]; exact one_ne_zero)

private lemma euler4_inv_pow (i : Fin 4) :
    ∀ k : ℕ, euler4Fn i ((den⁻¹) ^ k) =
      -((k : ℚ) • (euler4Fn i den * (den⁻¹) ^ (k + 1)))
  | 0 => by
    have h1 : (1 : MvPowerSeries (Fin 4) ℚ) = ((1 : ℤ) : MvPowerSeries (Fin 4) ℚ) := by simp
    simp only [pow_zero, h1, euler4_int, Nat.cast_zero, zero_smul, neg_zero]
  | k + 1 => by
    have hinv1 : euler4Fn i (den⁻¹) = -(euler4Fn i den * (den⁻¹) ^ 2) := by
      have h0 : euler4Fn i (den * den⁻¹) = 0 := by
        rw [den_mul_inv]
        have h1 : (1 : MvPowerSeries (Fin 4) ℚ) = ((1 : ℤ) : MvPowerSeries (Fin 4) ℚ) := by simp
        rw [h1]
        exact euler4_int i 1
      rw [euler4_mul] at h0
      have hmul := congrArg (fun x => den⁻¹ * x) h0
      simp only [mul_zero, mul_add] at hmul
      have hdd : den⁻¹ * den = 1 := by rw [mul_comm, den_mul_inv]
      have h2 : den⁻¹ * (den * euler4Fn i den⁻¹) = euler4Fn i den⁻¹ := by
        rw [← mul_assoc, hdd, one_mul]
      rw [h2] at hmul
      have h3 : den⁻¹ * (euler4Fn i den * den⁻¹) = euler4Fn i den * (den⁻¹) ^ 2 := by ring
      rw [h3] at hmul
      exact eq_neg_of_add_eq_zero_right hmul
    rw [pow_succ, euler4_mul, euler4_inv_pow i k, hinv1]
    have hsmul : ∀ (c : ℚ) (u : MvPowerSeries (Fin 4) ℚ), c • u = MvPowerSeries.C c * u := by
      intro c u
      ext α
      simp [MvPowerSeries.coeff_C_mul]
    simp only [hsmul, Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

private lemma euler4_rat (i : Fin 4) (N : MvPowerSeries (Fin 4) ℚ) (k : ℕ) :
    euler4Fn i (N * (den⁻¹) ^ k) =
      (den * euler4Fn i N - ((k : ℤ) : MvPowerSeries (Fin 4) ℚ) * (N * euler4Fn i den)) *
        (den⁻¹) ^ (k + 1) := by
  rw [euler4_mul, euler4_inv_pow i k]
  have hsmul : ∀ (c : ℚ) (u : MvPowerSeries (Fin 4) ℚ), c • u = MvPowerSeries.C c * u := by
    intro c u
    ext α
    simp [MvPowerSeries.coeff_C_mul]
  rw [hsmul]
  have hcast : ((k : ℤ) : MvPowerSeries (Fin 4) ℚ) = MvPowerSeries.C (k : ℚ) := by simp
  rw [hcast]
  have hpow : den * (den⁻¹) ^ (k + 1) = (den⁻¹) ^ k := by
    rw [pow_succ', ← mul_assoc, den_mul_inv, one_mul]
  calc
    euler4Fn i N * den⁻¹ ^ k + N * -(MvPowerSeries.C (k : ℚ) * (euler4Fn i den * den⁻¹ ^ (k + 1)))
      = euler4Fn i N * (den * den⁻¹ ^ (k + 1)) -
          MvPowerSeries.C (k : ℚ) * (N * euler4Fn i den) * den⁻¹ ^ (k + 1) := by
          rw [hpow]; ring
    _ = (den * euler4Fn i N - MvPowerSeries.C (k : ℚ) * (N * euler4Fn i den)) * den⁻¹ ^ (k + 1) := by
          ring

private def applyDx4 (num : P4) (k : Int) : P4 :=
  pSub (RingOps.mul den4 (e4_0 num)) (RingOps.smul k (RingOps.mul num (e4_0 den4)))

private lemma eval_applyDx4 (num : P4) (k : ℕ) :
    euler4Fn 0 (M4.eval num * (den⁻¹) ^ k) = M4.eval (applyDx4 num (k : Int)) * (den⁻¹) ^ (k + 1) := by
  rw [euler4_rat 0 (M4.eval num) k]
  unfold applyDx4
  simp only [M4.eval_sub, M4.eval_mul, M4.eval_smul, M4_e0, M4_den4]

private def lhs4 : P4 :=
  let f0 := one4
  let f1 := applyDx4 f0 1
  let f2 := applyDx4 f1 2
  let f3 := applyDx4 f2 3
  let sf0 := S4
  let sf1 := applyDx4 sf0 1
  let sf2 := applyDx4 sf1 2
  let sf3 := applyDx4 sf2 3
  let s2f0 := S4_2
  let s2f1 := applyDx4 s2f0 1
  let s2f2 := applyDx4 s2f1 2
  let s2f3 := applyDx4 s2f2 3
  let el1 (p : P4) := RingOps.mul den4 (RingOps.mul den4 (RingOps.mul den4 p))
  let el2 (p : P4) := RingOps.mul den4 (RingOps.mul den4 p)
  let el3 (p : P4) := RingOps.mul den4 p
  let t1 := RingOps.add (RingOps.smul (-24) sf3)
            (RingOps.add (RingOps.smul 36 (el3 sf2))
            (RingOps.add (RingOps.smul (-20) (el2 sf1)) (RingOps.smul 4 (el1 sf0))))
  let t2 := RingOps.add (RingOps.smul 16 s2f3)
            (RingOps.add (RingOps.smul (-48) (el3 s2f2))
            (RingOps.add (RingOps.smul 48 (el2 s2f1)) (RingOps.smul (-16) (el1 s2f0))))
  RingOps.add f3 (RingOps.add t1 t2)

private def N1 : P4 := [[[[88,-50650,-13428,-1808,576],[-2311,-92762,-11068,-18936,3456],[26196,-76456,60688,-31840,4480],[1184,-3632,4288,-384,-256],[336,-768,0,384]],[[-264,12580,-24540,1728],[-11378,65420,-82048,8000],[-56008,78224,-60320,8512],[-3504,4704,7360,-1920],[-1152,1536,0,-768]],[[264,10780,-496],[1936,31544,-416],[16448,18016,1248],[3648,-5568,-384],[992,-1024,-384]],[[-88,16],[-688,128],[-1760,416],[-1504,640],[-64,384]]],[[[28503,57884,-4952,-1432,-496],[77900,115072,-83312,60080,-9888],[-920,-51600,47456,-27328,3456],[-13168,31168,-26112,24704,-768],[-2016,4608,0,-2304]],[[10332],[36384,-10544],[39344],[25024],[2880]],[[704,-1528,-40896,6624],[-5328,-8976,-126976,19008],[-26976,-127264,-100480,10752],[-26336,-89728,-10624,4608],[-192,-9984,6912,9216]],[[176,960,-288],[1824,7424,-1728],[4992,18944,-4992],[4096,16256,-7680],[0,768,-4608]]],[[[-5676,-17332,15424,-1872,352],[3096,-5736,-6384,-29568,7296],[32144,6432,-13184,-9088,-2304],[17600,-44544,6912,18432,1536],[800,-5632,10496,-3584,-2560]],[[-2488,-9216,55824,-16512,1984],[4288,-52480,-82880,-87936,15744],[20000,-79264,45632,69888,-6144],[6432,-103296,74112,35328],[-64,-4992,22272,-13824,-6144]],[[-16],[-1888],[-4864,0,100864],[-1280],[512]],[[0,576,-3840,1152],[0,3456,-38400,6912],[0,6912,-113152,22528],[0,3072,-107520,40960],[0,-3072,-8192,28672]],[[],[],[0,0,1024],[0,0,4096],[0,0,4096]]],[[[-8],[0,832,-5344,512,-1408],[-448,1632,7232,-2176,1792],[-288,3584,-9216,7168,-512],[320,-1024,512,1024,-1024]],[[],[128,128,2304,384,-3072],[128,3200,1664,-20736,9216],[768,2432,-28160,37376,-6144],[512,-3840,4608,3072,-6144]],[[],[0,0,-512,-15360,3072],[0,-768,-3072,-9216,12288],[0,-6144,-11264,49152,-16384],[0,-3072,10240,-4096,-8192]],[],[[],[],[0,0,0,4096],[0,0,0,16384],[0,0,0,16384]]]]
private def N2 : P4 := [[[[80,-23210,-12744,-1080,336],[240,-15180,-26584,576],[240,8896,21416,672,-1184],[80,1912,-3664,-1056,320]],[[12383,-4066,12976,-168],[54956,-73688,70040,-4688],[56048,-127464,80736,-8096],[-15136,-464,-13440,1600],[-864,-960,1152,768]],[[-30,-3844,-640],[-20,-9824,-2944],[6496,0,-3456],[13280,8448,-1024],[896,-256,-1536]],[[8,8],[48,16],[96],[64]]],[[[-7977,100230,-30328,-2256,496],[-39860,228992,-226968,71200,-10464],[-49720,112328,-97920,37664,-5376],[10048,-24400,15264,-10688,1152],[1184,-1792,-2560,2560,512]],[[3336,-76564,-51784,29552,-4032],[2008,-190272],[2608,-72448,182240,-108416,14208],[4224,77312,-45632,18944,-3840],[-1920,2304,1536,-3072]],[[-9080],[-17056],[20800],[37504],[512]],[[-272],[-2400],[-6144],[-4608],[512]]],[[[-1494,4372,18416,-2224,-480],[-2916,-19096,-8256,-30016,5248],[-6800,0,14208],[-14336,36480,8064,-44544],[-640,3584,-5632,1024,2048]],[[10664,-8576,12432,-13248,1792],[27008],[],[-22272],[1024]],[[384,31968,6592,51136,-8064],[4096,78912,57728,127872,-20736],[11264,0,156160],[9216,-61440,140800,-110592,20480],[0,-3072,13312,-16384,4096]]],[[[-176,-1112,128,384],[-1056,-4368,-4192,768,-512],[-2112,-4032,-8064],[-1408,0,0,10752]],[[80,160,448,-320,896],[352],[512],[],[-512]],[[0,0,128,0,256]],[[0,0,-768,5120,-1536],[0,0,-4608,26624,-9216],[0,0,-8192,38912,-16384],[],[0,0,8192,-24576,16384]]]]
private def N3 : P4 := [[[[8,-24,24,-8],[-3718,-43560,99800,-17920,2016],[-4756,31504,-52928,18688,-1664],[16,-96,192,-128]],[[25104,63770,-25044,1392],[55486,234048,-96488,6272],[6872,-1328,-21920],[3776,-12768,10624,-640]],[[2178,11044,-272],[1660,20776,-800],[-6240,11392,-1536],[-2816]],[[-16],[16,32],[],[-192]]],[[[-20990,-91330,2136,9304,-960],[-36698,0,189720,-16448,960],[72]],[[-29824,0,170704,-32864,3648],[-76312,8736,-1152,7232,-2304]],[[6592],[57072],[51232]],[[96],[-192],[],[1280]]],[[[7762,7896,-12520,832,256],[-3764,0,-528,128,512],[-6736,11392,0,7168]],[[-6480],[-2448],[-16096]],[[-96,36480,0,-56320,4608],[1216],[3072,-4608,-6656,5120,-5120]]],[[[8],[-32,-288,9152,0,-1024],[32]],[[],[-128],[],[256]],[],[[],[],[],[0,0,4096,0,-8192]]]]

private def rhs4 : P4 :=
  let d01 := pSub (e4_0 den4) (e4_1 den4)
  let d02 := pSub (e4_0 den4) (e4_2 den4)
  let d03 := pSub (e4_0 den4) (e4_3 den4)
  let t1 := pSub (RingOps.mul den4 (pSub (e4_0 N1) (e4_1 N1))) (RingOps.smul 3 (RingOps.mul N1 d01))
  let t2 := pSub (RingOps.mul den4 (pSub (e4_0 N2) (e4_2 N2))) (RingOps.smul 3 (RingOps.mul N2 d02))
  let t3 := pSub (RingOps.mul den4 (pSub (e4_0 N3) (e4_3 N3))) (RingOps.smul 3 (RingOps.mul N3 d03))
  RingOps.add t1 (RingOps.add t2 t3)

private lemma check_den :
    RingOps.isZero (pSub (RingOps.smul 64 lhs4) rhs4) = true := by
  decide

private lemma eval_lhs4_mul :
    M4.eval lhs4 * (den⁻¹) ^ 4 =
      euler4Fn 0 (euler4Fn 0 (euler4Fn 0 den⁻¹)) +
      ((-24 : MvPowerSeries (Fin 4) ℚ) * euler4Fn 0 (euler4Fn 0 (euler4Fn 0 (M4.eval S4 * den⁻¹))) +
        36 * euler4Fn 0 (euler4Fn 0 (M4.eval S4 * den⁻¹)) +
        (-20) * euler4Fn 0 (M4.eval S4 * den⁻¹) +
        4 * (M4.eval S4 * den⁻¹)) +
      (16 * euler4Fn 0 (euler4Fn 0 (euler4Fn 0 (M4.eval S4_2 * den⁻¹))) +
        (-48) * euler4Fn 0 (euler4Fn 0 (M4.eval S4_2 * den⁻¹)) +
        48 * euler4Fn 0 (M4.eval S4_2 * den⁻¹) +
        (-16) * (M4.eval S4_2 * den⁻¹)) := by
  have h1 : ∀ p : P4, M4.eval p * den⁻¹ =
      M4.eval (RingOps.mul den4 (RingOps.mul den4 (RingOps.mul den4 p))) * (den⁻¹) ^ 4 := by
    intro p
    simp only [M4.eval_mul, M4_den4]
    have hpow : den * (den * (den * M4.eval p)) * (den⁻¹) ^ 4 =
        M4.eval p * ((den * den⁻¹) ^ 3 * den⁻¹) := by ring
    rw [hpow, den_mul_inv, one_pow, one_mul]
  have h2 : ∀ p : P4, M4.eval p * (den⁻¹) ^ 2 =
      M4.eval (RingOps.mul den4 (RingOps.mul den4 p)) * (den⁻¹) ^ 4 := by
    intro p
    simp only [M4.eval_mul, M4_den4]
    have hpow : den * (den * M4.eval p) * (den⁻¹) ^ 4 =
        M4.eval p * ((den * den⁻¹) ^ 2 * (den⁻¹) ^ 2) := by ring
    rw [hpow, den_mul_inv, one_pow, one_mul]
  have h3 : ∀ p : P4, M4.eval p * (den⁻¹) ^ 3 =
      M4.eval (RingOps.mul den4 p) * (den⁻¹) ^ 4 := by
    intro p
    simp only [M4.eval_mul, M4_den4]
    have hpow : den * M4.eval p * (den⁻¹) ^ 4 =
        M4.eval p * ((den * den⁻¹) * (den⁻¹) ^ 3) := by ring
    rw [hpow, den_mul_inv, one_mul]
  have hiter : ∀ p : P4,
      euler4Fn 0 (M4.eval p * den⁻¹) = M4.eval (applyDx4 p 1) * (den⁻¹) ^ 2 ∧
      euler4Fn 0 (euler4Fn 0 (M4.eval p * den⁻¹)) =
        M4.eval (applyDx4 (applyDx4 p 1) 2) * (den⁻¹) ^ 3 ∧
      euler4Fn 0 (euler4Fn 0 (euler4Fn 0 (M4.eval p * den⁻¹))) =
        M4.eval (applyDx4 (applyDx4 (applyDx4 p 1) 2) 3) * (den⁻¹) ^ 4 := by
    intro p
    have e1 : euler4Fn 0 (M4.eval p * den⁻¹) = M4.eval (applyDx4 p 1) * (den⁻¹) ^ 2 := by
      simpa using eval_applyDx4 p 1
    have e2 : euler4Fn 0 (euler4Fn 0 (M4.eval p * den⁻¹)) =
        M4.eval (applyDx4 (applyDx4 p 1) 2) * (den⁻¹) ^ 3 := by
      rw [e1]; simpa using eval_applyDx4 (applyDx4 p 1) 2
    have e3 : euler4Fn 0 (euler4Fn 0 (euler4Fn 0 (M4.eval p * den⁻¹))) =
        M4.eval (applyDx4 (applyDx4 (applyDx4 p 1) 2) 3) * (den⁻¹) ^ 4 := by
      rw [e2]; simpa using eval_applyDx4 (applyDx4 (applyDx4 p 1) 2) 3
    exact ⟨e1, e2, e3⟩
  have hf := hiter one4
  have hsf := hiter S4
  have hs2f := hiter S4_2
  rw [M4_one4, one_mul] at hf
  rw [hf.2.2, hsf.2.2, hsf.2.1, hsf.1, hs2f.2.2, hs2f.2.1, hs2f.1]
  rw [h3 (applyDx4 (applyDx4 S4 1) 2), h2 (applyDx4 S4 1), h1 S4]
  rw [h3 (applyDx4 (applyDx4 S4_2 1) 2), h2 (applyDx4 S4_2 1), h1 S4_2]
  unfold lhs4
  simp only [M4.eval_add, M4.eval_smul]
  push_cast
  ring

private lemma eval_rhs4_mul :
    M4.eval rhs4 * (den⁻¹) ^ 4 =
      (euler4Fn 0 (M4.eval N1 * (den⁻¹) ^ 3) - euler4Fn 1 (M4.eval N1 * (den⁻¹) ^ 3)) +
      (euler4Fn 0 (M4.eval N2 * (den⁻¹) ^ 3) - euler4Fn 2 (M4.eval N2 * (den⁻¹) ^ 3)) +
      (euler4Fn 0 (M4.eval N3 * (den⁻¹) ^ 3) - euler4Fn 3 (M4.eval N3 * (den⁻¹) ^ 3)) := by
  rw [euler4_rat 0 _ 3, euler4_rat 1 _ 3, euler4_rat 0 _ 3, euler4_rat 2 _ 3,
    euler4_rat 0 _ 3, euler4_rat 3 _ 3]
  unfold rhs4
  simp only [M4.eval_add, M4.eval_sub, M4.eval_mul, M4.eval_smul,
    M4_den4, M4_e0, M4_e1, M4_e2, M4_e3]
  push_cast
  ring

private lemma coeff_S_mul (n : ℕ) (f : MvPowerSeries (Fin 4) ℚ) :
    MvPowerSeries.coeff (diag4 (n + 1)) (M4.eval S4 * f) =
      MvPowerSeries.coeff (diag4 n) f := by
  have hS : M4.eval S4 = MvPowerSeries.monomial (diag4 1) (1 : ℚ) := by
    rw [M4_S4]
    have hX : ∀ i : Fin 4, (MvPowerSeries.X i : MvPowerSeries (Fin 4) ℚ) =
        MvPowerSeries.monomial (Finsupp.single i 1) 1 := fun _ => rfl
    rw [hX 0, hX 1, hX 2, hX 3, MvPowerSeries.monomial_mul_monomial,
      MvPowerSeries.monomial_mul_monomial, MvPowerSeries.monomial_mul_monomial]
    simp only [mul_one]
    refine congrArg (fun d => MvPowerSeries.monomial d (1 : ℚ)) ?_
    ext i
    fin_cases i <;> simp [diag4_apply]
  rw [hS, MvPowerSeries.coeff_monomial_mul]
  have hle : diag4 1 ≤ diag4 (n + 1) := fun i => by simp [diag4_apply]
  rw [if_pos hle, one_mul]
  refine congrArg (fun d => MvPowerSeries.coeff d f) ?_
  ext i
  simp [diag4_apply]

private lemma coeff_S2_mul (n : ℕ) (f : MvPowerSeries (Fin 4) ℚ) :
    MvPowerSeries.coeff (diag4 (n + 2)) (M4.eval S4_2 * f) =
      MvPowerSeries.coeff (diag4 n) f := by
  unfold S4_2
  rw [M4.eval_mul, mul_assoc, coeff_S_mul (n + 1), coeff_S_mul n]

private lemma den_aperyRec (n : ℕ) :
    aperyRec (fun m => MvPowerSeries.coeff (diag4 m) den⁻¹) n := by
  have h0 : M4.eval (pSub (RingOps.smul 64 lhs4) rhs4) = 0 := M4.eval_isZero _ check_den
  rw [M4.eval_sub, M4.eval_smul] at h0
  have heq : (64 : MvPowerSeries (Fin 4) ℚ) * (M4.eval lhs4 * (den⁻¹) ^ 4) =
      M4.eval rhs4 * (den⁻¹) ^ 4 := by
    have h1 := sub_eq_zero.mp h0
    have h2 : ((64 : ℤ) : MvPowerSeries (Fin 4) ℚ) = (64 : MvPowerSeries (Fin 4) ℚ) := by
      norm_cast
    rw [h2] at h1
    calc
      (64 : MvPowerSeries (Fin 4) ℚ) * (M4.eval lhs4 * (den⁻¹) ^ 4)
        = ((64 : MvPowerSeries (Fin 4) ℚ) * M4.eval lhs4) * (den⁻¹) ^ 4 := by ring
      _ = M4.eval rhs4 * (den⁻¹) ^ 4 := by rw [h1]
  rw [eval_lhs4_mul, eval_rhs4_mul] at heq
  have hc := congrArg (MvPowerSeries.coeff (diag4 (n + 2))) heq
  have hkill : ∀ (i j : Fin 4) (H : MvPowerSeries (Fin 4) ℚ),
      MvPowerSeries.coeff (diag4 (n + 2)) (euler4Fn i H - euler4Fn j H) = 0 := by
    intro i j H
    rw [map_sub, coeff_euler4, coeff_euler4, diag4_apply, diag4_apply, sub_self]
  have hrhs : MvPowerSeries.coeff (diag4 (n + 2))
      ((euler4Fn 0 (M4.eval N1 * den⁻¹ ^ 3) - euler4Fn 1 (M4.eval N1 * den⁻¹ ^ 3)) +
       (euler4Fn 0 (M4.eval N2 * den⁻¹ ^ 3) - euler4Fn 2 (M4.eval N2 * den⁻¹ ^ 3)) +
       (euler4Fn 0 (M4.eval N3 * den⁻¹ ^ 3) - euler4Fn 3 (M4.eval N3 * den⁻¹ ^ 3))) = 0 := by
    rw [map_add, map_add, hkill, hkill, hkill, add_zero, add_zero]
  rw [hrhs] at hc
  have hC : ∀ (c : ℚ) (H : MvPowerSeries (Fin 4) ℚ),
      MvPowerSeries.coeff (diag4 (n + 2)) (MvPowerSeries.C c * H) =
        c * MvPowerSeries.coeff (diag4 (n + 2)) H := fun c H => MvPowerSeries.coeff_C_mul _ _ _
  have hnat : ∀ (k : ℤ) (H : MvPowerSeries (Fin 4) ℚ),
      MvPowerSeries.coeff (diag4 (n + 2)) ((k : MvPowerSeries (Fin 4) ℚ) * H) =
        (k : ℚ) * MvPowerSeries.coeff (diag4 (n + 2)) H := by
    intro k H
    have hk : (k : MvPowerSeries (Fin 4) ℚ) = MvPowerSeries.C (k : ℚ) := by simp
    rw [hk, hC]
  have h64 : (64 : MvPowerSeries (Fin 4) ℚ) = ((64 : ℤ) : MvPowerSeries (Fin 4) ℚ) := by
    norm_cast
  rw [h64, hnat] at hc
  simp only [map_add] at hc
  have hc_lhs :
      (64 : ℚ) * (
        ((n + 2 : ℚ) ^ 3) * MvPowerSeries.coeff (diag4 (n + 2)) den⁻¹ -
        4 * (2 * (n : ℚ) + 3) * (3 * (n : ℚ) ^ 2 + 9 * (n : ℚ) + 7) *
          MvPowerSeries.coeff (diag4 (n + 1)) den⁻¹ +
        16 * ((n + 1 : ℚ) ^ 3) * MvPowerSeries.coeff (diag4 n) den⁻¹) = 0 := by
    have he1 : ∀ H, MvPowerSeries.coeff (diag4 (n + 2)) (euler4Fn 0 H) =
        ((n + 2 : ℕ) : ℚ) * MvPowerSeries.coeff (diag4 (n + 2)) H := by
      intro H; rw [coeff_euler4, diag4_apply]
    have hneg24 : (-24 : MvPowerSeries (Fin 4) ℚ) = MvPowerSeries.C (-24 : ℚ) := by
      rw [map_neg, map_ofNat]
    have h36 : (36 : MvPowerSeries (Fin 4) ℚ) = MvPowerSeries.C (36 : ℚ) := by
      rw [map_ofNat]
    have hneg20 : (-20 : MvPowerSeries (Fin 4) ℚ) = MvPowerSeries.C (-20 : ℚ) := by
      rw [map_neg, map_ofNat]
    have h4 : (4 : MvPowerSeries (Fin 4) ℚ) = MvPowerSeries.C (4 : ℚ) := by
      rw [map_ofNat]
    have hneg16 : (-16 : MvPowerSeries (Fin 4) ℚ) = MvPowerSeries.C (-16 : ℚ) := by
      rw [map_neg, map_ofNat]
    have h16 : (16 : MvPowerSeries (Fin 4) ℚ) = MvPowerSeries.C (16 : ℚ) := by
      rw [map_ofNat]
    have hneg48 : (-48 : MvPowerSeries (Fin 4) ℚ) = MvPowerSeries.C (-48 : ℚ) := by
      rw [map_neg, map_ofNat]
    have h48 : (48 : MvPowerSeries (Fin 4) ℚ) = MvPowerSeries.C (48 : ℚ) := by
      rw [map_ofNat]
    rw [hneg24, h36, hneg20, h4, hneg16, h16, hneg48, h48] at hc
    simp only [hC, he1, coeff_S_mul (n + 1), coeff_S2_mul n] at hc
    push_cast at hc ⊢
    linarith
  unfold aperyRec
  linarith

-- Base cases for Part 2: d 0 = 1 and d 1 = 4
private lemma den_inv_0 : MvPowerSeries.coeff (diag4 0) den⁻¹ = 1 := by
  rw [diag4_zero, MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.constantCoeff_inv,
    den_constantCoeff, inv_one]

private lemma coeff_listEval_mps {α : Type} [RingOps α] (M : PolyModel α (MvPowerSeries (Fin 4) ℚ))
    (i : Fin 4) (hfree : ∀ a α, MvPowerSeries.coeff α (M.eval a) ≠ 0 → α i = 0) :
    ∀ (p : List α) (α : Fin 4 →₀ ℕ),
      MvPowerSeries.coeff α (listEval M.eval (MvPowerSeries.X i) p) =
        MvPowerSeries.coeff (dropCoord i α) (M.eval (pCoeff (α i) p))
  | [], α => by simp [listEval, pCoeff, M.eval_zero]
  | a :: p, α => by
    simp only [listEval, map_add]
    have hXmul : MvPowerSeries.coeff α (MvPowerSeries.X i * listEval M.eval (MvPowerSeries.X i) p) =
        if 1 ≤ α i then
          MvPowerSeries.coeff (α - Finsupp.single i 1) (listEval M.eval (MvPowerSeries.X i) p)
        else 0 := by
      have hX : (MvPowerSeries.X i : MvPowerSeries (Fin 4) ℚ) =
          MvPowerSeries.monomial (Finsupp.single i 1) 1 := rfl
      rw [hX, MvPowerSeries.coeff_monomial_mul]
      have hle : Finsupp.single i 1 ≤ α ↔ 1 ≤ α i := by
        constructor
        · intro h; simpa using h i
        · intro h j
          by_cases hj : j = i
          · subst hj; simpa using h
          · simp [Finsupp.single_eq_of_ne hj]
      simp [hle]
    rw [hXmul]
    cases hαi : α i with
    | zero =>
      have hdrop : dropCoord i α = α := by
        ext j
        rw [dropCoord_apply]
        split_ifs with h
        · subst h; exact hαi.symm
        · rfl
      simp [hdrop, pCoeff]
    | succ k =>
      have ha0 : MvPowerSeries.coeff α (M.eval a) = 0 := by
        by_contra hne
        have := hfree a α hne
        omega
      rw [ha0, zero_add, if_pos (by omega)]
      simp only [pCoeff]
      rw [coeff_listEval_mps M i hfree p (α - Finsupp.single i 1)]
      have hk : ((α - Finsupp.single i 1 : Fin 4 →₀ ℕ) i) = k := by
        simp [Finsupp.tsub_apply, hαi]
      rw [hk]
      refine congrArg (fun d => MvPowerSeries.coeff d (M.eval (pCoeff k p))) ?_
      ext j
      rw [dropCoord_apply, dropCoord_apply]
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hj]

private lemma coeff_M4_eval (p : P4) (α : Fin 4 →₀ ℕ) :
    MvPowerSeries.coeff α (M4.eval p) =
      ((pCoeff (α 3) (pCoeff (α 2) (pCoeff (α 1) (pCoeff (α 0) p))) : ℤ) : ℚ) := by
  have hC0 : ∀ (a : Int), M4_0.eval a = MvPowerSeries.C (a : ℚ) := fun _ => by
    simp [M4_0, intModel]
  have hf3 : ∀ (a : Int) (β : Fin 4 →₀ ℕ),
      MvPowerSeries.coeff β (M4_0.eval a) ≠ 0 → β 3 = 0 := by
    intro a β h
    rw [hC0, MvPowerSeries.coeff_C] at h
    by_cases hβ : β = 0
    · subst hβ; simp
    · rw [if_neg hβ] at h; exact absurd rfl h
  have hf2 : ∀ (a : P1) (β : Fin 4 →₀ ℕ),
      MvPowerSeries.coeff β (M4_1.eval a) ≠ 0 → β 2 = 0 := by
    intro a β h
    change MvPowerSeries.coeff β (listEval M4_0.eval (MvPowerSeries.X 3) a) ≠ 0 at h
    rw [coeff_listEval_mps M4_0 3 hf3 a β, hC0, MvPowerSeries.coeff_C] at h
    by_cases hβ : dropCoord 3 β = 0
    · have h2 := congrArg (fun f : Fin 4 →₀ ℕ => f 2) hβ
      simpa [dropCoord_apply] using h2
    · rw [if_neg hβ] at h; exact absurd rfl h
  have hf1 : ∀ (a : P2) (β : Fin 4 →₀ ℕ),
      MvPowerSeries.coeff β (M4_2.eval a) ≠ 0 → β 1 = 0 := by
    intro a β h
    change MvPowerSeries.coeff β (listEval M4_1.eval (MvPowerSeries.X 2) a) ≠ 0 at h
    rw [coeff_listEval_mps M4_1 2 hf2 a β] at h
    change MvPowerSeries.coeff _ (listEval M4_0.eval (MvPowerSeries.X 3) _) ≠ 0 at h
    rw [coeff_listEval_mps M4_0 3 hf3 _ _, hC0, MvPowerSeries.coeff_C] at h
    by_cases hβ : dropCoord 3 (dropCoord 2 β) = 0
    · have h1 := congrArg (fun f : Fin 4 →₀ ℕ => f 1) hβ
      simpa [dropCoord_apply] using h1
    · rw [if_neg hβ] at h; exact absurd rfl h
  have hf0 : ∀ (a : P3) (β : Fin 4 →₀ ℕ),
      MvPowerSeries.coeff β (M4_3.eval a) ≠ 0 → β 0 = 0 := by
    intro a β h
    change MvPowerSeries.coeff β (listEval M4_2.eval (MvPowerSeries.X 1) a) ≠ 0 at h
    rw [coeff_listEval_mps M4_2 1 hf1 a β] at h
    change MvPowerSeries.coeff _ (listEval M4_1.eval (MvPowerSeries.X 2) _) ≠ 0 at h
    rw [coeff_listEval_mps M4_1 2 hf2 _ _] at h
    change MvPowerSeries.coeff _ (listEval M4_0.eval (MvPowerSeries.X 3) _) ≠ 0 at h
    rw [coeff_listEval_mps M4_0 3 hf3 _ _, hC0, MvPowerSeries.coeff_C] at h
    by_cases hβ : dropCoord 3 (dropCoord 2 (dropCoord 1 β)) = 0
    · have h0 := congrArg (fun f : Fin 4 →₀ ℕ => f 0) hβ
      simpa [dropCoord_apply] using h0
    · rw [if_neg hβ] at h; exact absurd rfl h
  change MvPowerSeries.coeff α (listEval M4_3.eval (MvPowerSeries.X 0) p) = _
  rw [coeff_listEval_mps M4_3 0 hf0 p α]
  change MvPowerSeries.coeff _ (listEval M4_2.eval (MvPowerSeries.X 1) _) = _
  rw [coeff_listEval_mps M4_2 1 hf1 _ _]
  change MvPowerSeries.coeff _ (listEval M4_1.eval (MvPowerSeries.X 2) _) = _
  rw [coeff_listEval_mps M4_1 2 hf2 _ _]
  change MvPowerSeries.coeff _ (listEval M4_0.eval (MvPowerSeries.X 3) _) = _
  rw [coeff_listEval_mps M4_0 3 hf3 _ _]
  have h1 : dropCoord 0 α 1 = α 1 := by simp [dropCoord_apply]
  have h2 : dropCoord 1 (dropCoord 0 α) 2 = α 2 := by simp [dropCoord_apply]
  have h3 : dropCoord 2 (dropCoord 1 (dropCoord 0 α)) 3 = α 3 := by simp [dropCoord_apply]
  rw [h1, h2, h3]
  have hzero : dropCoord 3 (dropCoord 2 (dropCoord 1 (dropCoord 0 α))) = 0 := by
    ext i
    fin_cases i <;> simp [dropCoord_apply]
  rw [hzero, hC0, MvPowerSeries.coeff_C, if_pos rfl]

private def inv1 : P4 := [[[[1,1],[-1]],[[1,2],[0,2]]],[[[1,2],[0,-2]],[[2,2],[2,4]]]]

private lemma check_inv1 :
    ∀ a b c d : Fin 2,
      pCoeff d.1 (pCoeff c.1 (pCoeff b.1 (pCoeff a.1 (pSub (RingOps.mul den4 inv1) one4)))) = 0 := by
  decide

private lemma den_inv_1 : MvPowerSeries.coeff (diag4 1) den⁻¹ = 4 := by
  let H : MvPowerSeries (Fin 4) ℚ := den⁻¹ - M4.eval inv1
  have hprod : ∀ α : Fin 4 →₀ ℕ, α ≤ diag4 1 → MvPowerSeries.coeff α (den * H) = 0 := by
    intro α hα
    have hmul : den * H = -(M4.eval (pSub (RingOps.mul den4 inv1) one4)) := by
      rw [M4.eval_sub, M4.eval_mul, M4_den4, M4_one4]
      dsimp only [H]
      rw [mul_sub, den_mul_inv]
      ring
    rw [hmul, map_neg, coeff_M4_eval]
    have ha : α 0 < 2 := Nat.lt_succ_of_le (hα 0)
    have hb : α 1 < 2 := Nat.lt_succ_of_le (hα 1)
    have hc : α 2 < 2 := Nat.lt_succ_of_le (hα 2)
    have hd : α 3 < 2 := Nat.lt_succ_of_le (hα 3)
    have h0 := check_inv1 ⟨α 0, ha⟩ ⟨α 1, hb⟩ ⟨α 2, hc⟩ ⟨α 3, hd⟩
    simp [h0]
  have hH_zero : ∀ s : ℕ, ∀ α : Fin 4 →₀ ℕ,
      α ≤ diag4 1 → α 0 + α 1 + α 2 + α 3 = s → MvPowerSeries.coeff α H = 0 := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro α hα hs
      have h0 := hprod α hα
      rw [MvPowerSeries.coeff_mul] at h0
      have hmem : (0, α) ∈ Finset.HasAntidiagonal.antidiagonal α :=
        Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add α)
      rw [← Finset.add_sum_erase _ _ hmem] at h0
      have hrest : ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal α).erase (0, α),
          MvPowerSeries.coeff x.1 den * MvPowerSeries.coeff x.2 H = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        have hne : x ≠ (0, α) := (Finset.mem_erase.mp hx).1
        have hadd : x.1 + x.2 = α :=
          Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
        have hx2_le : x.2 ≤ diag4 1 := fun i => by
          have : x.1 i + x.2 i = α i := by rw [← hadd, Finsupp.add_apply]
          have := hα i
          omega
        have hx1_ne : x.1 ≠ 0 := by
          intro h1
          apply hne
          exact Prod.ext h1 (by rwa [h1, zero_add] at hadd)
        have hlt : x.2 0 + x.2 1 + x.2 2 + x.2 3 < s := by
          have hsum_eq : (x.1 0 + x.1 1 + x.1 2 + x.1 3) + (x.2 0 + x.2 1 + x.2 2 + x.2 3) = s := by
            have h0' : x.1 0 + x.2 0 = α 0 := by rw [← hadd, Finsupp.add_apply]
            have h1' : x.1 1 + x.2 1 = α 1 := by rw [← hadd, Finsupp.add_apply]
            have h2' : x.1 2 + x.2 2 = α 2 := by rw [← hadd, Finsupp.add_apply]
            have h3' : x.1 3 + x.2 3 = α 3 := by rw [← hadd, Finsupp.add_apply]
            omega
          have hpos : 0 < x.1 0 + x.1 1 + x.1 2 + x.1 3 := by
            by_contra hle
            apply hx1_ne
            ext i
            fin_cases i <;> simp <;> omega
          omega
        rw [ih _ hlt x.2 hx2_le rfl, mul_zero]
      rw [hrest, add_zero, MvPowerSeries.coeff_zero_eq_constantCoeff, den_constantCoeff,
        one_mul] at h0
      exact h0
  have h1 := hH_zero 4 (diag4 1) le_rfl (by simp [diag4_apply])
  dsimp only [H] at h1
  rw [map_sub, sub_eq_zero, coeff_M4_eval] at h1
  rw [h1]
  simp only [diag4_apply]
  decide

private lemma part2 :
    ∀ n : ℕ, MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin 4 => n) den⁻¹ =
      (a n : ℚ) := by
  exact aperyRec_unique_01
    (fun n => MvPowerSeries.coeff (diag4 n) den⁻¹)
    (fun n => (a n : ℚ))
    den_aperyRec a_aperyRec
    (by rw [den_inv_0, a_0]; norm_num)
    (by rw [den_inv_1, a_1]; norm_num)

/-!
## Part 3: Coefficient of (xyz)^n in P^n via Creative Telescoping Certificate
-/

private noncomputable def diag3 (n : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun _ => n

private lemma diag3_apply (n : ℕ) (i : Fin 3) : diag3 n i = n := rfl

private lemma diag3_zero : diag3 0 = 0 := by
  ext i
  simp [diag3_apply]

private noncomputable def euler3Fn (i : Fin 3) (f : MvPolynomial (Fin 3) ℤ) :
    MvPolynomial (Fin 3) ℤ :=
  MvPolynomial.X i * MvPolynomial.pderiv i f

private lemma coeff_euler3 (i : Fin 3) (α : Fin 3 →₀ ℕ) (f : MvPolynomial (Fin 3) ℤ) :
    MvPolynomial.coeff α (euler3Fn i f) = (α i : ℤ) * MvPolynomial.coeff α f := by
  unfold euler3Fn
  rw [MvPolynomial.coeff_X_mul']
  by_cases h : i ∈ α.support
  · rw [if_pos h, MvPolynomial.coeff_pderiv]
    have hpos : 1 ≤ α i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h))
    have hadd : α - Finsupp.single i 1 + Finsupp.single i 1 = α := by
      ext j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [Finsupp.single_eq_of_ne hj]
    have hsub : (((α - Finsupp.single i 1 : Fin 3 →₀ ℕ) i) : ℤ) + 1 = (α i : ℤ) := by
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    rw [hadd, hsub, mul_comm]
  · rw [if_neg h]
    have h0 : α i = 0 := Finsupp.notMem_support_iff.mp h
    simp [h0]

private lemma euler3_zero (i : Fin 3) : euler3Fn i 0 = 0 := by
  simp [euler3Fn]

private lemma euler3_add (i : Fin 3) (u v : MvPolynomial (Fin 3) ℤ) :
    euler3Fn i (u + v) = euler3Fn i u + euler3Fn i v := by
  simp only [euler3Fn, map_add, mul_add]

private lemma euler3_smul_int (i : Fin 3) (c : ℤ) (u : MvPolynomial (Fin 3) ℤ) :
    euler3Fn i ((c : MvPolynomial (Fin 3) ℤ) * u) =
      (c : MvPolynomial (Fin 3) ℤ) * euler3Fn i u := by
  unfold euler3Fn
  have hc : (c : MvPolynomial (Fin 3) ℤ) = MvPolynomial.C c := by simp
  rw [hc, Derivation.leibniz, MvPolynomial.pderiv_C]
  simp only [smul_eq_mul, mul_zero, add_zero]
  ring

private lemma euler3_mul (i : Fin 3) (u v : MvPolynomial (Fin 3) ℤ) :
    euler3Fn i (u * v) = euler3Fn i u * v + u * euler3Fn i v := by
  unfold euler3Fn
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

private noncomputable def euler3Op (i : Fin 3) : EulerOp (MvPolynomial (Fin 3) ℤ) where
  fn := euler3Fn i
  map_zero := euler3_zero i
  map_add := euler3_add i
  map_smul_int := euler3_smul_int i
  map_mul := euler3_mul i

private lemma euler3_X (i j : Fin 3) :
    euler3Fn i (MvPolynomial.X j : MvPolynomial (Fin 3) ℤ) =
      if i = j then MvPolynomial.X j else 0 := by
  unfold euler3Fn
  rw [MvPolynomial.pderiv_X]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

private lemma euler3_int (i : Fin 3) (c : ℤ) :
    euler3Fn i (c : MvPolynomial (Fin 3) ℤ) = 0 := by
  unfold euler3Fn
  have hc : (c : MvPolynomial (Fin 3) ℤ) = MvPolynomial.C c := by simp
  rw [hc, MvPolynomial.pderiv_C, mul_zero]

private lemma euler3_pow (i : Fin 3) (f : MvPolynomial (Fin 3) ℤ) :
    ∀ k : ℕ, euler3Fn i (f ^ (k + 1)) = ((k + 1 : ℤ) : MvPolynomial (Fin 3) ℤ) * f ^ k * euler3Fn i f
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, euler3_mul, euler3_pow i f k]
    push_cast
    ring

private noncomputable def M3_0 : PolyModel Int (MvPolynomial (Fin 3) ℤ) := intModel _
private noncomputable def M3_1 : PolyModel P1 (MvPolynomial (Fin 3) ℤ) :=
  liftModel M3_0 (MvPolynomial.X 2)
private noncomputable def M3_2 : PolyModel P2 (MvPolynomial (Fin 3) ℤ) :=
  liftModel M3_1 (MvPolynomial.X 1)
private noncomputable def M3 : PolyModel P3 (MvPolynomial (Fin 3) ℤ) :=
  liftModel M3_2 (MvPolynomial.X 0)

private lemma M3_e0 (p : P3) : M3.eval (e3_0 p) = euler3Fn 0 (M3.eval p) := by
  apply listEval_pEuler M3_2 (MvPolynomial.X 0) (euler3Op 0) (by simp [euler3Op, euler3_X])
  intro a
  apply EulerOp.map_listEval_const _ _ (euler3Op 0) (by simp [euler3Op, euler3_X])
  intro b
  apply EulerOp.map_listEval_const _ _ (euler3Op 0) (by simp [euler3Op, euler3_X])
  intro c
  exact euler3_int 0 c

private lemma M3_e1 (p : P3) : M3.eval (e3_1 p) = euler3Fn 1 (M3.eval p) := by
  apply listEval_map M3_2 (MvPolynomial.X 0) (euler3Op 1) pEuler (by simp [euler3Op, euler3_X])
  intro a
  apply listEval_pEuler M3_1 (MvPolynomial.X 1) (euler3Op 1) (by simp [euler3Op, euler3_X])
  intro b
  apply EulerOp.map_listEval_const _ _ (euler3Op 1) (by simp [euler3Op, euler3_X])
  intro c
  exact euler3_int 1 c

private lemma M3_e2 (p : P3) : M3.eval (e3_2 p) = euler3Fn 2 (M3.eval p) := by
  apply listEval_map M3_2 (MvPolynomial.X 0) (euler3Op 2) _ (by simp [euler3Op, euler3_X])
  intro a
  apply listEval_map M3_1 (MvPolynomial.X 1) (euler3Op 2) pEuler (by simp [euler3Op, euler3_X])
  intro b
  apply listEval_pEuler M3_0 (MvPolynomial.X 2) (euler3Op 2) (by simp [euler3Op, euler3_X])
  intro c
  exact euler3_int 2 c

private def p1_3 : P3 := [[[1, 1], [1]], [[1]]]
private def p2_3 : P3 := [[[-1, 1], [1]], [[1]]]
private def p3_3 : P3 := [[[-1, -1], [1]], [[1]]]
private def p4_3 : P3 := [[[1, -1], [-1]], [[1]]]
private def P_3 : P3 := RingOps.mul (RingOps.mul p1_3 p2_3) (RingOps.mul p3_3 p4_3)
private def P2_3 : P3 := RingOps.mul P_3 P_3
private def P3_3 : P3 := RingOps.mul P_3 P2_3
private def xyz_3 : P3 := [[], [[], [0, 1]]]
private def xyzP2_3 : P3 := RingOps.mul xyz_3 P2_3
private def xyz2P_3 : P3 := RingOps.mul (RingOps.mul xyz_3 xyz_3) P_3

private def U0 : P3 := [[[3392,-52086,-75564,-25270,-10368,0,6912,0,-1728],[8542,44870,31616,-7200,18248,20736,-6912,-6912],[96912,-46600,6912,35752,13952,-27648,-6912],[-117486,67640,24416,-35208,-58008,6912],[17280,0,-55168,-23448,17280],[-6912,-34560,34560,6912],[-6912,27648,-6912],[6912,-6912],[-1728]],[[0,-40896,87376,-122688,-87376],[-3448,59806,-153360,31488,-9792,6336,10368],[-36444,82256,38016,4600,-14784,39744],[-119160,30008,-25264,-26360,87456],[105584,-111368,95232,22224],[-67392,124416,-69120],[44928,-44928],[-11664]],[[-8960,52086,-61056,-49024,-153984,49024,20736],[1954,39664,-22400,-83968,87104,53440],[-60896,93072,0,-1472,77760],[8160,-37632,-44736,73184],[21232,32352,30496],[46176,-38448],[-27648]],[[0,40896,-87376,-19456,0,-58368],[13928,39640,95648,39744,-56592],[-28592,-20488,-38016,43136],[17760,-51200,58304],[-4352],[-12624]],[[8320,0,55424,49024,22656],[-14080,8448,-8448,14336],[-8720,-8640,-6912],[29472,-14416],[5760]],[[0,0,0,19456],[-13248,-2880,-13824],[18432,-18432],[1936]],[[-3328,0,-3328],[3584,-3584],[3456]],[[],[2768]],[[576]]]
private def V0 : P3 := [[[-43798,32747,82476,5931],[43798,87422,-104704,20232,4976],[43798,-185489,171744,-37536,22672],[-43798,65320,-34112,14080,-15632],[0,0,7040,-15632]],[[0,-20448,-43688,20448,43688],[71428,-22716,139536,-63432,1152,2304],[-18684,-135936,-99416,59224,-1056,-1728],[-93208,89880,78416,-34864,5824],[42624,9976,-26688,5392],[0,-10944],[-2592,2592],[432]],[[45590,-32747,-6912,0,-95744,0,6912],[-41926,-99920,27648,-69216,40832,-7584],[-49440,126512,20736,480,-45824],[-26432,20160,-103680,21888],[51792,-74304,62208],[-17888,25616],[3456]],[[0,20448,-43688,9728,0,-87552],[-33368,8056,68000,101888,-92432],[51232,-35464,-23616,-41472],[-18080,-1856,24640],[64,-4416],[-400]],[[-2048,0,48512,98048,51200],[13312,3072,-3072,2464],[-18544,15392,-13408],[44768,-29712],[-23040]],[[0,0,0,29184],[],[2784,-2784],[-19632]],[[256,0,256],[512,-512]],[[],[16]]]
private def W0 : P3 := [[[38678,38678,-38678,-38678],[-23529,-163338,-92505,47304],[-103824,37904,132656,-39088,7040],[88675,-840,-15056,-1552,-15632],[0,0,7040,-15632]],[[0,81792,0,-81792],[-27078,-28450,-95120,-14664,2592,0,-864],[-9426,-99536,75440,42616,-16032,-5184],[47536,115168,21704,-46792,6256],[-10168,-17288,-17592,11440],[-864,0,864]],[[-38678,65494,78592,0,-88832],[227,86096,-108600,-41568,13504,-16352],[6912,38016,0,-38016,-6912],[28256,-83520,-60808,61056],[-10416,0,46176],[7728,7728]],[[0,0,-174752,38912,0,-38912],[2912,14304,44416,79424,2816],[41000,-58504,-35488,67456],[-41632,2240,115392],[-2112,-8832]],[[0,0,0,98048,38912],[0,0,0,15264],[-1808,0,37568],[17296,10576]],[[],[864,0,-864]]]
private def U1 : P3 := [[[2880,-53407,-39582,11521,-10368,0,6912,0,-1728],[-17701,36756,-3167,26568,23136,20736,-6912,-6912],[80616,-123971,112008,11760,2520,-27648,-6912],[-74435,128072,-8664,-32128,-30104,6912],[17280,0,-55168,4456,17280],[-6912,-34560,34560,6912],[-6912,27648,-6912],[6912,-6912],[-1728]],[[0,-64416,81752,-193248,-81752],[-4676,23372,-100804,-16720,-11232,13824,11232],[7930,76568,1624,12448,30320,44928],[-129196,46528,-17032,50288,32528],[79880,-91112,91080,-23632],[-56160,120960,-56160],[44928,-44928],[-11232]],[[-7808,53407,-44704,-48064,-105696,48064,17280],[29605,30352,-4008,-3200,28080,49984],[-48528,33656,-42424,-61200,97920],[-9680,-10384,-68520,162800],[47800,-40176,91536],[19920,-19920],[-25920]],[[0,64416,-81752,-15872,0,-47616],[14084,53592,33744,32816,-4896],[-46216,-48248,-51648,91408],[61328,-44096,110336],[-7872,17024],[-10272]],[[7552,0,39968,48064,18816],[-15104,6400,-6400,12224],[-12424,-8336,6544],[36336,-34096],[-3072]],[[0,0,0,15872],[-12128,-4608,-12128],[15872,-15872],[-7968]],[[-3200,0,-3200],[3200,-3200],[3392]],[[],[2720]],[[576]]]
private def V1 : P3 := [[[-25551,33266,-11523,-70340],[25551,9568,-171083,95276,-7288],[25551,-129054,187744,-45840,-5672],[-25551,86220,-44128,3424,5576],[0,0,3520,5576]],[[0,-42432,-62720,-39360,62720],[42210,123262,103844,14024],[12570,-112640,-89624,14112,17056],[-83244,62544,21408,784,-5792],[28464,5760,-5352,-5792]],[[25551,18820,-39616,24512,-81152,-24512],[14857,46876,53256,-90832,-63264,1856],[-51728,9432,-6192,-99040,16672],[-41216,55712,-172616,104272],[77288,-100432,121024],[-25776,25776]],[[0,83328,-62720,-6656,0,-56832],[-23820,40264,114064,59488,-66048],[-13824,-58128,-77968,-2272],[15504,6784,66752],[11840,-2688],[-1536]],[[0,0,82080,71616,18432],[0,0,0,17088],[-26104,21008,-4896],[51056,-48816],[-26752]],[[0,0,0,38400],[],[],[-25216]]]
private def W1 : P3 := [[[20943,20943,-20943,-20943],[44686,-86552,-49498,81740],[-65629,12813,154520,-36840,-96],[0,62916,-47992,9000,5576],[0,0,3520,5576]],[[0,128832,0,-128832],[11556,-53236,-101096,-33096],[-136928,-92920,6128,14088,4792],[20352,128576,14720,-6128,-5792],[0,0,0,-5792]],[[-20943,85871,49728,0,-58944],[-44320,34292,-7688,1392,-8656],[-67424,110272,-19800,-50592,22752],[111968,-139616,-92776,114064],[-24704,0,97104]],[[0,0,-163504,31744,0,-31744],[0,57536,7264,62512,15360],[40288,-121760,-38344,118416],[-13248,0,121344],[11392,6912]],[[0,0,0,96128,31744],[0,0,0,33664],[0,0,35696],[4480]]]
private def U2 : P3 := [[[592,-13682,-900,12078,-2592,0,1728,0,-432],[-11370,15264,-26822,39368,10072,5184,-1728,-1728],[15824,-49866,93144,-8360,4808,-6912,-1728],[-7206,57312,-10008,-7288,4752,1728],[4320,0,-15552,13392,4320],[-1728,-8640,8640,1728],[-1728,6912,-1728],[1728,-1728],[-432]],[[0,-21984,19032,-65952,-19032],[-2716,-10944,-2132,-31104,-2592,5184,2592],[12740,35416,-4032,-640,16824,10368],[-34252,10568,-712,11800,-11136],[16536,-16968,15712,-24096],[-12960,25920,-12960],[10368,-10368],[-2592]],[[-1664,13682,-7088,-11776,-14352,11776,3456],[13994,-15968,12312,-768,-1152,10368],[-12192,-13912,-2800,-9296,31568],[-5520,784,-16648,55056],[17936,-18208,35104],[480,-480],[-5184]],[[0,21984,-19032,-3072,0,-9216],[4892,12672,4672,10368,7776],[-19080,-17800,-11288,34816],[22944,-8640,29488],[-2176,5504],[-2400]],[[1696,0,6128,11776,3744],[-3392,1472,-1472,7488],[-4464,-4000,-4464],[10592,-10592],[-2528]],[[0,0,0,3072],[-2848,-1728,-2848],[3712,-3712],[-2848]],[[-768,0,-768],[768,-768],[832]],[[],[672]],[[144]]]
private def V2 : P3 := [[[-1826,12880,222,-14484],[1826,-8204,-50498,42580,-4888],[1826,-31456,50936,-13536,-8504],[-1826,26780,-13536,-1808,6696],[0,0,0,6696]],[[0,-21984,-19032,-65952,19032],[4488,43268,-13636,3504],[9412,-29168,-16800,3448,11256],[-19412,10280,10144,3392,-12048],[5512,1256,-2512,-12048]],[[1826,14484,-9776,11776,-10896,-11776],[19830,39724,29560,-26208,-29696],[-13424,-17400,-4024,-26496,21136],[-16176,11760,-44792,43424],[25072,-28128,42240],[-7904,7904]],[[0,65952,-19032,-3072,0,-9216],[564,20736,20160,6144,-9216],[-20376,-24664,-21592,11776],[10208,2752,16752],[4736,-1408],[-1088]],[[0,0,13968,11776],[0,0,0,9216],[-9360,3360,-9360],[14304,-14304],[-7168]],[[0,0,0,9216],[],[],[-6080]]]
private def W2 : P3 := [[[802,802,-802,-802],[14924,-29044,-14924,29044],[-15726,5798,44096,-8648,-1808],[0,31668,-20232,4888,6696],[0,0,0,6696]],[[0,43968,0,-43968],[2424,18432,-2424,-18432],[-18952,-25096,-4064,936,5904],[0,22128,18424,-1960,-12048],[0,0,-2512,-12048]],[[-802,26562,5216,0,-7264],[4104,-1612,20528,3584,-3584],[-29824,-8336,1256,-7920,16992],[25216,-35264,-13632,39280],[0,0,34336]],[[0,0,-38064,6144,0,-6144],[0,0,0,13824,8192],[0,-32576,-8432,41472],[10624,0,23712],[3328,3328]],[[0,0,0,23552,6144],[0,0,0,15360]]]

private def opA (u v w : P3) : P3 :=
  let a0 := RingOps.mul (pSub (e3_0 P_3) P_3) u
  let a1 := RingOps.mul (pSub (e3_1 P_3) P_3) v
  let a2 := RingOps.mul (pSub (e3_2 P_3) P_3) w
  RingOps.add a0 (RingOps.add a1 a2)

private def opB (u v w : P3) : P3 :=
  let b0 := pSub (e3_0 u) (RingOps.smul 2 u)
  let b1 := pSub (e3_1 v) (RingOps.smul 2 v)
  let b2 := pSub (e3_2 w) (RingOps.smul 2 w)
  RingOps.mul P_3 (RingOps.add b0 (RingOps.add b1 b2))

private def L0_3 : P3 :=
  RingOps.add (RingOps.smul 8 P3_3)
    (RingOps.add (RingOps.smul (-84) xyzP2_3) (RingOps.smul 16 xyz2P_3))
private def L1_3 : P3 :=
  RingOps.add (RingOps.smul 12 P3_3)
    (RingOps.add (RingOps.smul (-164) xyzP2_3) (RingOps.smul 48 xyz2P_3))
private def L2_3 : P3 :=
  RingOps.add (RingOps.smul 6 P3_3)
    (RingOps.add (RingOps.smul (-108) xyzP2_3) (RingOps.smul 48 xyz2P_3))
private def L3_3 : P3 :=
  RingOps.add P3_3
    (RingOps.add (RingOps.smul (-24) xyzP2_3) (RingOps.smul 16 xyz2P_3))

private lemma check_P0 :
    RingOps.isZero (pSub (RingOps.smul 432 L0_3) (opB U0 V0 W0)) = true := by decide
private lemma check_P1 :
    RingOps.isZero (pSub (RingOps.smul 432 L1_3) (RingOps.add (opA U0 V0 W0) (opB U1 V1 W1))) =
      true := by decide
private lemma check_P2 :
    RingOps.isZero (pSub (RingOps.smul 432 L2_3) (RingOps.add (opA U1 V1 W1) (opB U2 V2 W2))) =
      true := by decide
private lemma check_P3 :
    RingOps.isZero (pSub (RingOps.smul 432 L3_3) (opA U2 V2 W2)) = true := by decide

private lemma M3_P : M3.eval P_3 = P := by
  unfold P_3
  simp only [M3.eval_mul]
  simp only [M3, M3_2, M3_1, M3_0, liftModel, intModel, listEval, p1_3, p2_3, p3_3, p4_3, P]
  push_cast
  ring

private lemma M3_xyz :
    M3.eval xyz_3 = MvPolynomial.X (0 : Fin 3) * MvPolynomial.X 1 * MvPolynomial.X 2 := by
  simp only [M3, M3_2, M3_1, M3_0, liftModel, intModel, listEval, xyz_3]
  push_cast
  ring

private lemma coeff_xyz_mul (n : ℕ) (f : MvPolynomial (Fin 3) ℤ) :
    MvPolynomial.coeff (diag3 (n + 1)) (M3.eval xyz_3 * f) =
      MvPolynomial.coeff (diag3 n) f := by
  have hxyz : M3.eval xyz_3 = MvPolynomial.monomial (diag3 1) (1 : ℤ) := by
    rw [M3_xyz]
    have hX : ∀ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) ℤ) =
        MvPolynomial.monomial (Finsupp.single i 1) 1 := fun _ => rfl
    rw [hX 0, hX 1, hX 2, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul]
    simp only [mul_one]
    refine congrArg (fun d => MvPolynomial.monomial d (1 : ℤ)) ?_
    ext i
    fin_cases i <;> simp [diag3_apply]
  have hadd : diag3 (n + 1) = diag3 1 + diag3 n := by
    ext i
    simp [diag3_apply]
    omega
  rw [hxyz, hadd, MvPolynomial.coeff_monomial_mul, one_mul]

private lemma P_aperyRec (n : ℕ) (hn : 1 ≤ n) :
    aperyRec (fun m => ((MvPolynomial.coeff (diag3 m) (P ^ m) : ℤ) : ℚ)) n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h0 : (432 : MvPolynomial (Fin 3) ℤ) * M3.eval L0_3 = M3.eval (opB U0 V0 W0) := by
    have h := M3.eval_isZero _ check_P0
    rw [M3.eval_sub, M3.eval_smul] at h
    exact sub_eq_zero.mp h
  have h1 : (432 : MvPolynomial (Fin 3) ℤ) * M3.eval L1_3 =
      M3.eval (opA U0 V0 W0) + M3.eval (opB U1 V1 W1) := by
    have h := M3.eval_isZero _ check_P1
    rw [M3.eval_sub, M3.eval_smul, M3.eval_add] at h
    exact sub_eq_zero.mp h
  have h2 : (432 : MvPolynomial (Fin 3) ℤ) * M3.eval L2_3 =
      M3.eval (opA U1 V1 W1) + M3.eval (opB U2 V2 W2) := by
    have h := M3.eval_isZero _ check_P2
    rw [M3.eval_sub, M3.eval_smul, M3.eval_add] at h
    exact sub_eq_zero.mp h
  have h3 : (432 : MvPolynomial (Fin 3) ℤ) * M3.eval L3_3 = M3.eval (opA U2 V2 W2) := by
    have h := M3.eval_isZero _ check_P3
    rw [M3.eval_sub, M3.eval_smul] at h
    exact sub_eq_zero.mp h
  let nZ : MvPolynomial (Fin 3) ℤ := ((m + 1 : ℤ) : MvPolynomial (Fin 3) ℤ)
  let U : MvPolynomial (Fin 3) ℤ := M3.eval U0 + nZ * M3.eval U1 + nZ ^ 2 * M3.eval U2
  let V : MvPolynomial (Fin 3) ℤ := M3.eval V0 + nZ * M3.eval V1 + nZ ^ 2 * M3.eval V2
  let W : MvPolynomial (Fin 3) ℤ := M3.eval W0 + nZ * M3.eval W1 + nZ ^ 2 * M3.eval W2
  have hopA : ∀ u v w : P3,
      M3.eval (opA u v w) =
        (euler3Fn 0 P - P) * M3.eval u +
        (euler3Fn 1 P - P) * M3.eval v +
        (euler3Fn 2 P - P) * M3.eval w := by
    intro u v w
    unfold opA
    simp only [M3.eval_add, M3.eval_mul, M3.eval_sub, M3_e0, M3_e1, M3_e2, M3_P]
    ring
  have hopB : ∀ u v w : P3,
      M3.eval (opB u v w) =
        P * ((euler3Fn 0 (M3.eval u) - 2 * M3.eval u) +
             (euler3Fn 1 (M3.eval v) - 2 * M3.eval v) +
             (euler3Fn 2 (M3.eval w) - 2 * M3.eval w)) := by
    intro u v w
    unfold opB
    simp only [M3.eval_add, M3.eval_mul, M3.eval_sub, M3.eval_smul, M3_e0, M3_e1, M3_e2, M3_P]
    push_cast
    ring
  have hcombine :
      (432 : MvPolynomial (Fin 3) ℤ) *
        (P * ((nZ + 2) ^ 3 * P ^ 2 -
          4 * (2 * nZ + 3) * (3 * nZ ^ 2 + 9 * nZ + 7) * M3.eval xyz_3 * P +
          16 * (nZ + 1) ^ 3 * M3.eval xyz_3 ^ 2)) =
      nZ * ((euler3Fn 0 P - P) * U + (euler3Fn 1 P - P) * V + (euler3Fn 2 P - P) * W) +
      P * ((euler3Fn 0 U - 2 * U) + (euler3Fn 1 V - 2 * V) + (euler3Fn 2 W - 2 * W)) := by
    have hL : P * ((nZ + 2) ^ 3 * P ^ 2 -
        4 * (2 * nZ + 3) * (3 * nZ ^ 2 + 9 * nZ + 7) * M3.eval xyz_3 * P +
        16 * (nZ + 1) ^ 3 * M3.eval xyz_3 ^ 2) =
        M3.eval L0_3 + nZ * M3.eval L1_3 + nZ ^ 2 * M3.eval L2_3 + nZ ^ 3 * M3.eval L3_3 := by
      unfold L0_3 L1_3 L2_3 L3_3
      unfold P3_3 xyzP2_3 xyz2P_3
      unfold P2_3
      simp only [M3.eval_add, M3.eval_mul, M3.eval_smul, M3_P]
      push_cast
      ring
    have heU : euler3Fn 0 U =
        euler3Fn 0 (M3.eval U0) + nZ * euler3Fn 0 (M3.eval U1) + nZ ^ 2 * euler3Fn 0 (M3.eval U2) := by
      dsimp only [U, nZ]
      have hsq : ((m + 1 : ℤ) : MvPolynomial (Fin 3) ℤ) ^ 2 =
          (((m + 1 : ℤ) ^ 2 : ℤ) : MvPolynomial (Fin 3) ℤ) := by push_cast; rfl
      rw [euler3_add, euler3_add, euler3_smul_int, hsq, euler3_smul_int]
    have heV : euler3Fn 1 V =
        euler3Fn 1 (M3.eval V0) + nZ * euler3Fn 1 (M3.eval V1) + nZ ^ 2 * euler3Fn 1 (M3.eval V2) := by
      dsimp only [V, nZ]
      have hsq : ((m + 1 : ℤ) : MvPolynomial (Fin 3) ℤ) ^ 2 =
          (((m + 1 : ℤ) ^ 2 : ℤ) : MvPolynomial (Fin 3) ℤ) := by push_cast; rfl
      rw [euler3_add, euler3_add, euler3_smul_int, hsq, euler3_smul_int]
    have heW : euler3Fn 2 W =
        euler3Fn 2 (M3.eval W0) + nZ * euler3Fn 2 (M3.eval W1) + nZ ^ 2 * euler3Fn 2 (M3.eval W2) := by
      dsimp only [W, nZ]
      have hsq : ((m + 1 : ℤ) : MvPolynomial (Fin 3) ℤ) ^ 2 =
          (((m + 1 : ℤ) ^ 2 : ℤ) : MvPolynomial (Fin 3) ℤ) := by push_cast; rfl
      rw [euler3_add, euler3_add, euler3_smul_int, hsq, euler3_smul_int]
    rw [hL, heU, heV, heW]
    have hsum : (432 : MvPolynomial (Fin 3) ℤ) *
        (M3.eval L0_3 + nZ * M3.eval L1_3 + nZ ^ 2 * M3.eval L2_3 + nZ ^ 3 * M3.eval L3_3) =
        (432 : MvPolynomial (Fin 3) ℤ) * M3.eval L0_3 +
        nZ * ((432 : MvPolynomial (Fin 3) ℤ) * M3.eval L1_3) +
        nZ ^ 2 * ((432 : MvPolynomial (Fin 3) ℤ) * M3.eval L2_3) +
        nZ ^ 3 * ((432 : MvPolynomial (Fin 3) ℤ) * M3.eval L3_3) := by ring
    rw [hsum, h0, h1, h2, h3, hopA, hopA, hopA, hopB, hopB, hopB]
    dsimp only [U, V, W]
    ring
  have hmulPm := congrArg (fun x => P ^ m * x) hcombine
  have hdiv_term : ∀ (i : Fin 3) (A : MvPolynomial (Fin 3) ℤ),
      euler3Fn i (P ^ (m + 1) * A) - (nZ + 2) * (P ^ (m + 1) * A) =
      P ^ m * (nZ * ((euler3Fn i P - P) * A) + P * (euler3Fn i A - 2 * A)) := by
    intro i A
    rw [euler3_mul, euler3_pow i P m]
    dsimp only [nZ]
    ring
  have hfull :
      (432 : MvPolynomial (Fin 3) ℤ) *
        ((nZ + 2) ^ 3 * P ^ (m + 3) -
          4 * (2 * nZ + 3) * (3 * nZ ^ 2 + 9 * nZ + 7) * (M3.eval xyz_3 * P ^ (m + 2)) +
          16 * (nZ + 1) ^ 3 * (M3.eval xyz_3 * (M3.eval xyz_3 * P ^ (m + 1)))) =
      (euler3Fn 0 (P ^ (m + 1) * U) - (nZ + 2) * (P ^ (m + 1) * U)) +
      (euler3Fn 1 (P ^ (m + 1) * V) - (nZ + 2) * (P ^ (m + 1) * V)) +
      (euler3Fn 2 (P ^ (m + 1) * W) - (nZ + 2) * (P ^ (m + 1) * W)) := by
    rw [hdiv_term 0 U, hdiv_term 1 V, hdiv_term 2 W]
    calc
      (432 : MvPolynomial (Fin 3) ℤ) *
          ((nZ + 2) ^ 3 * P ^ (m + 3) -
            4 * (2 * nZ + 3) * (3 * nZ ^ 2 + 9 * nZ + 7) * (M3.eval xyz_3 * P ^ (m + 2)) +
            16 * (nZ + 1) ^ 3 * (M3.eval xyz_3 * (M3.eval xyz_3 * P ^ (m + 1))))
        = P ^ m * ((432 : MvPolynomial (Fin 3) ℤ) *
            (P * ((nZ + 2) ^ 3 * P ^ 2 -
              4 * (2 * nZ + 3) * (3 * nZ ^ 2 + 9 * nZ + 7) * M3.eval xyz_3 * P +
              16 * (nZ + 1) ^ 3 * M3.eval xyz_3 ^ 2))) := by ring
      _ = P ^ m * (nZ * ((euler3Fn 0 P - P) * U + (euler3Fn 1 P - P) * V +
            (euler3Fn 2 P - P) * W) +
          P * ((euler3Fn 0 U - 2 * U) + (euler3Fn 1 V - 2 * V) + (euler3Fn 2 W - 2 * W))) := hmulPm
      _ = P ^ m * (nZ * ((euler3Fn 0 P - P) * U) + P * (euler3Fn 0 U - 2 * U)) +
          P ^ m * (nZ * ((euler3Fn 1 P - P) * V) + P * (euler3Fn 1 V - 2 * V)) +
          P ^ m * (nZ * ((euler3Fn 2 P - P) * W) + P * (euler3Fn 2 W - 2 * W)) := by ring
  have hc := congrArg (MvPolynomial.coeff (diag3 (m + 3))) hfull
  have hC : ∀ (c : ℤ) (H : MvPolynomial (Fin 3) ℤ),
      MvPolynomial.coeff (diag3 (m + 3)) ((c : MvPolynomial (Fin 3) ℤ) * H) =
        c * MvPolynomial.coeff (diag3 (m + 3)) H := by
    intro c H
    have hcc : (c : MvPolynomial (Fin 3) ℤ) = MvPolynomial.C c := by simp
    rw [hcc, MvPolynomial.coeff_C_mul]
  have hkill : ∀ (i : Fin 3) (A : MvPolynomial (Fin 3) ℤ),
      MvPolynomial.coeff (diag3 (m + 3)) (euler3Fn i A - (nZ + 2) * A) = 0 := by
    intro i A
    have hn2 : nZ + 2 = (((m + 3 : ℤ)) : MvPolynomial (Fin 3) ℤ) := by
      dsimp only [nZ]; push_cast; ring
    rw [MvPolynomial.coeff_sub _, coeff_euler3, diag3_apply, hn2, hC]
    push_cast
    ring
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, hkill, hkill, hkill, add_zero, add_zero] at hc
  have h432 : (432 : MvPolynomial (Fin 3) ℤ) = ((432 : ℤ) : MvPolynomial (Fin 3) ℤ) := by
    norm_cast
  have hc1 : (nZ + 2) ^ 3 = ((((m + 1 : ℤ) + 2) ^ 3 : ℤ) : MvPolynomial (Fin 3) ℤ) := by
    dsimp only [nZ]; push_cast; ring
  have hc2 : 4 * (2 * nZ + 3) * (3 * nZ ^ 2 + 9 * nZ + 7) =
      (((4 * (2 * (m + 1 : ℤ) + 3) * (3 * (m + 1 : ℤ) ^ 2 + 9 * (m + 1 : ℤ) + 7)) : ℤ) :
        MvPolynomial (Fin 3) ℤ) := by
    dsimp only [nZ]; push_cast; ring
  have hc3 : 16 * (nZ + 1) ^ 3 = (((16 * ((m + 1 : ℤ) + 1) ^ 3) : ℤ) : MvPolynomial (Fin 3) ℤ) := by
    dsimp only [nZ]; push_cast; ring
  rw [h432, hC, MvPolynomial.coeff_add, MvPolynomial.coeff_sub _, hc1, hc2, hc3, hC, hC, hC] at hc
  rw [coeff_xyz_mul (m + 2), coeff_xyz_mul (m + 2), coeff_xyz_mul (m + 1)] at hc
  have hcZ : (((m + 1 : ℤ) + 2) ^ 3) * MvPolynomial.coeff (diag3 (m + 3)) (P ^ (m + 3)) -
      4 * (2 * (m + 1 : ℤ) + 3) * (3 * (m + 1 : ℤ) ^ 2 + 9 * (m + 1 : ℤ) + 7) *
        MvPolynomial.coeff (diag3 (m + 2)) (P ^ (m + 2)) +
      16 * (((m + 1 : ℤ) + 1) ^ 3) * MvPolynomial.coeff (diag3 (m + 1)) (P ^ (m + 1)) = 0 := by
    omega
  have hcQ : ((((m + 1 : ℤ) + 2) ^ 3 * MvPolynomial.coeff (diag3 (m + 3)) (P ^ (m + 3)) -
      4 * (2 * (m + 1 : ℤ) + 3) * (3 * (m + 1 : ℤ) ^ 2 + 9 * (m + 1 : ℤ) + 7) *
        MvPolynomial.coeff (diag3 (m + 2)) (P ^ (m + 2)) +
      16 * ((m + 1 : ℤ) + 1) ^ 3 * MvPolynomial.coeff (diag3 (m + 1)) (P ^ (m + 1)) : ℤ) : ℚ) = 0 := by
    exact_mod_cast hcZ
  unfold aperyRec
  push_cast at hcQ ⊢
  linarith

-- Base cases for Part 3: p 0 = 1, p 1 = 4, p 2 = 40
private lemma coeff_listEval_mvp {α : Type} [RingOps α] (M : PolyModel α (MvPolynomial (Fin 3) ℤ))
    (i : Fin 3) (hfree : ∀ a α, MvPolynomial.coeff α (M.eval a) ≠ 0 → α i = 0) :
    ∀ (p : List α) (α : Fin 3 →₀ ℕ),
      MvPolynomial.coeff α (listEval M.eval (MvPolynomial.X i) p) =
        MvPolynomial.coeff (dropCoord i α) (M.eval (pCoeff (α i) p))
  | [], α => by simp [listEval, pCoeff, M.eval_zero]
  | a :: p, α => by
    simp only [listEval, MvPolynomial.coeff_add, MvPolynomial.coeff_X_mul']
    cases hαi : α i with
    | zero =>
      have hnot : i ∉ α.support := Finsupp.notMem_support_iff.mpr hαi
      have hdrop : dropCoord i α = α := by
        ext j
        rw [dropCoord_apply]
        split_ifs with h
        · subst h; exact hαi.symm
        · rfl
      rw [if_neg hnot, add_zero, hdrop]
      rfl
    | succ k =>
      have hmem : i ∈ α.support := Finsupp.mem_support_iff.mpr (by omega)
      have ha0 : MvPolynomial.coeff α (M.eval a) = 0 := by
        by_contra hne
        have := hfree a α hne
        omega
      rw [ha0, zero_add, if_pos hmem]
      simp only [pCoeff]
      rw [coeff_listEval_mvp M i hfree p (α - Finsupp.single i 1)]
      have hk : ((α - Finsupp.single i 1 : Fin 3 →₀ ℕ) i) = k := by
        simp [Finsupp.tsub_apply, hαi]
      rw [hk]
      refine congrArg (fun d => MvPolynomial.coeff d (M.eval (pCoeff k p))) ?_
      ext j
      rw [dropCoord_apply, dropCoord_apply]
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hj]

private lemma coeff_M3_eval (p : P3) (α : Fin 3 →₀ ℕ) :
    MvPolynomial.coeff α (M3.eval p) = pCoeff (α 2) (pCoeff (α 1) (pCoeff (α 0) p)) := by
  have hC0 : ∀ (a : Int), M3_0.eval a = MvPolynomial.C a := fun _ => by simp [M3_0, intModel]
  have hf2 : ∀ (a : Int) (β : Fin 3 →₀ ℕ),
      MvPolynomial.coeff β (M3_0.eval a) ≠ 0 → β 2 = 0 := by
    intro a β h
    rw [hC0, MvPolynomial.coeff_C] at h
    by_cases hβ : 0 = β
    · rw [← hβ]; simp
    · rw [if_neg hβ] at h; exact absurd rfl h
  have hf1 : ∀ (a : P1) (β : Fin 3 →₀ ℕ),
      MvPolynomial.coeff β (M3_1.eval a) ≠ 0 → β 1 = 0 := by
    intro a β h
    change MvPolynomial.coeff β (listEval M3_0.eval (MvPolynomial.X 2) a) ≠ 0 at h
    rw [coeff_listEval_mvp M3_0 2 hf2 a β, hC0, MvPolynomial.coeff_C] at h
    by_cases hβ : 0 = dropCoord 2 β
    · have h1 := congrArg (fun f : Fin 3 →₀ ℕ => f 1) hβ.symm
      simpa [dropCoord_apply] using h1
    · rw [if_neg hβ] at h; exact absurd rfl h
  have hf0 : ∀ (a : P2) (β : Fin 3 →₀ ℕ),
      MvPolynomial.coeff β (M3_2.eval a) ≠ 0 → β 0 = 0 := by
    intro a β h
    change MvPolynomial.coeff β (listEval M3_1.eval (MvPolynomial.X 1) a) ≠ 0 at h
    rw [coeff_listEval_mvp M3_1 1 hf1 a β] at h
    change MvPolynomial.coeff _ (listEval M3_0.eval (MvPolynomial.X 2) _) ≠ 0 at h
    rw [coeff_listEval_mvp M3_0 2 hf2 _ _, hC0, MvPolynomial.coeff_C] at h
    by_cases hβ : 0 = dropCoord 2 (dropCoord 1 β)
    · have h0 := congrArg (fun f : Fin 3 →₀ ℕ => f 0) hβ.symm
      simpa [dropCoord_apply] using h0
    · rw [if_neg hβ] at h; exact absurd rfl h
  change MvPolynomial.coeff α (listEval M3_2.eval (MvPolynomial.X 0) p) = _
  rw [coeff_listEval_mvp M3_2 0 hf0 p α]
  change MvPolynomial.coeff _ (listEval M3_1.eval (MvPolynomial.X 1) _) = _
  rw [coeff_listEval_mvp M3_1 1 hf1 _ _]
  change MvPolynomial.coeff _ (listEval M3_0.eval (MvPolynomial.X 2) _) = _
  rw [coeff_listEval_mvp M3_0 2 hf2 _ _]
  have h1 : dropCoord 0 α 1 = α 1 := by simp [dropCoord_apply]
  have h2 : dropCoord 1 (dropCoord 0 α) 2 = α 2 := by simp [dropCoord_apply]
  rw [h1, h2]
  have hzero : dropCoord 2 (dropCoord 1 (dropCoord 0 α)) = 0 := by
    ext i
    fin_cases i <;> simp [dropCoord_apply]
  rw [hzero, hC0, MvPolynomial.coeff_C, if_pos rfl]

private lemma P_0 : MvPolynomial.coeff (diag3 0) (P ^ 0) = 1 := by
  rw [pow_zero, diag3_zero, MvPolynomial.coeff_one, if_pos rfl]

private lemma P_1 : MvPolynomial.coeff (diag3 1) (P ^ 1) = 4 := by
  rw [pow_one, ← M3_P, coeff_M3_eval]
  simp only [diag3_apply]
  decide

private lemma P_2 : MvPolynomial.coeff (diag3 2) (P ^ 2) = 40 := by
  have hP2 : P ^ 2 = M3.eval P2_3 := by
    unfold P2_3
    rw [M3.eval_mul, M3_P, sq]
  rw [hP2, coeff_M3_eval]
  simp only [diag3_apply]
  decide

private lemma part3 :
    ∀ n : ℕ, MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => n) (P ^ n) =
      (a n : ℤ) := by
  intro n
  have hQ : ((MvPolynomial.coeff (diag3 n) (P ^ n) : ℤ) : ℚ) = (a n : ℚ) :=
    aperyRec_unique_012
      (fun m => ((MvPolynomial.coeff (diag3 m) (P ^ m) : ℤ) : ℚ))
      (fun m => (a m : ℚ))
      P_aperyRec (fun m _ => a_aperyRec m)
      (by rw [P_0, a_0]; norm_num)
      (by rw [P_1, a_1]; norm_num)
      (by rw [P_2, a_2]; norm_num) n
  exact_mod_cast hQ

end OMA.P_oeis_a290575

theorem OMA.solution : type_of% @OMA.S_oeis_a290575.main :=
  ⟨OMA.P_oeis_a290575.part1, OMA.P_oeis_a290575.part2, OMA.P_oeis_a290575.part3⟩
