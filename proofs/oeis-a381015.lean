import OMAStatements.S_oeis_a381015

-- Problem: A381015: a(n) = n + (number of trailing 0's of n).
-- Upstream: formal-conjectures statements/oeis-a381015.lean:0 (declaration OMA.S_oeis_a381015.main)
-- Credit: @HyperRamzey (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_oeis_a381015

def D (a h : ℕ) : ℕ := tower a (h + 1) - tower a h

/-! ## Tower basics -/

lemma tower_lt_succ {a : ℕ} (ha : 2 ≤ a) (h : ℕ) : tower a h < tower a (h + 1) := by
  show tower a h < a ^ tower a h
  have h1 : tower a h < 2 ^ tower a h := Nat.lt_two_pow_self
  have h2 : 2 ^ tower a h ≤ a ^ tower a h := Nat.pow_le_pow_left ha _
  omega

lemma tower_odd {a : ℕ} (ha : Odd a) : ∀ h, Odd (tower a h)
  | 0 => by simp [tower]
  | h + 1 => by
      show Odd (a ^ tower a h)
      exact ha.pow

lemma odd_of_not_two_dvd {a : ℕ} (ha : ¬ 2 ∣ a) : Odd a := by
  rcases Nat.even_or_odd a with h | h
  · exact absurd (even_iff_two_dvd.mp h) ha
  · exact h

/-! ## The difference recurrence -/

lemma D_succ {a : ℕ} (ha : 2 ≤ a) (k : ℕ) :
    D a (k + 1) = a ^ tower a k * (a ^ D a k - 1) := by
  have hle : tower a k ≤ tower a (k + 1) := (tower_lt_succ ha k).le
  show a ^ tower a (k + 1) - a ^ tower a k
      = a ^ tower a k * (a ^ (tower a (k + 1) - tower a k) - 1)
  conv_lhs => rw [← Nat.add_sub_cancel' hle, Nat.pow_add]
  conv_rhs => rw [Nat.mul_sub_left_distrib, mul_one]

lemma D_pos {a : ℕ} (ha : 2 ≤ a) (k : ℕ) : 0 < D a k := by
  have := tower_lt_succ ha k
  simp only [D]
  omega

lemma D_ne_zero {a : ℕ} (ha : 2 ≤ a) (k : ℕ) : D a k ≠ 0 := (D_pos ha k).ne'

lemma pow_D_sub_one_ne_zero {a : ℕ} (ha : 2 ≤ a) (k : ℕ) : a ^ D a k - 1 ≠ 0 := by
  have h2 : 2 ≤ a ^ D a k := by
    calc 2 ≤ a := ha
      _ = a ^ 1 := by rw [pow_one]
      _ ≤ a ^ D a k := Nat.pow_le_pow_right (by omega) (D_pos ha k)
  omega

/-! ## LTE in factorization / padicValNat form -/

lemma fact5_pow_sub_one {x m : ℕ} (hx1 : 1 < x) (hxy : 5 ∣ x - 1) (hx : ¬ 5 ∣ x)
    (hm : m ≠ 0) :
    (x ^ m - 1).factorization 5 = (x - 1).factorization 5 + m.factorization 5 := by
  have hp : Nat.Prime 5 := by norm_num
  have : Fact (Nat.Prime 5) := ⟨hp⟩
  have h := padicValNat.pow_sub_pow (p := 5) (by norm_num : Odd 5) (y := 1) hx1 hxy hx hm
  have key : ∀ n : ℕ, n.factorization 5 = padicValNat 5 n := fun n => Nat.factorization_def n hp
  simpa only [key, one_pow] using h

lemma fact2_pow_sub_one {x m : ℕ} (hx1 : 1 < x) (hx : ¬ 2 ∣ x) (hm : m ≠ 0) (hme : Even m) :
    (x ^ m - 1).factorization 2 + 1 =
      (x + 1).factorization 2 + (x - 1).factorization 2 + m.factorization 2 := by
  have hp : Nat.Prime 2 := by norm_num
  have : Fact (Nat.Prime 2) := ⟨hp⟩
  have h := padicValNat.pow_two_sub_one (x := x) (n := m) hx1 hx hm hme
  have key : ∀ n : ℕ, n.factorization 2 = padicValNat 2 n := fun n => Nat.factorization_def n hp
  simpa only [key, one_pow] using h

lemma geom_sum_mod_two {x : ℕ} (hx : Odd x) (n : ℕ) :
    (∑ i ∈ Finset.range n, x ^ i) % 2 = n % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h1 : x ^ n % 2 = 1 := Nat.odd_iff.mp hx.pow
      have h2 : (n + 1) % 2 = (n % 2 + 1) % 2 := by
        rw [Nat.add_mod]
      rw [Finset.sum_range_succ, Nat.add_mod, ih, h1, h2]

lemma fact2_pow_sub_one_odd {x n : ℕ} (hx1 : 1 < x) (hx : Odd x) (hn : Odd n) :
    (x ^ n - 1).factorization 2 = (x - 1).factorization 2 := by
  have hp : Nat.Prime 2 := by norm_num
  have : Fact (Nat.Prime 2) := ⟨hp⟩
  have hn0 : n ≠ 0 := (Odd.pos hn).ne'
  have hSodd : Odd (∑ i ∈ Finset.range n, x ^ i) := by
    rw [Nat.odd_iff, geom_sum_mod_two hx n, Nat.odd_iff.mp hn]
  have hSne : (∑ i ∈ Finset.range n, x ^ i) ≠ 0 := by
    have hmem : 0 ∈ Finset.range n := Finset.mem_range.mpr (Nat.pos_of_ne_zero hn0)
    have hle : x ^ 0 ≤ ∑ i ∈ Finset.range n, x ^ i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le _) hmem
    have h1 : (1 : ℕ) ≤ ∑ i ∈ Finset.range n, x ^ i := by simpa using hle
    omega
  have hxne : x - 1 ≠ 0 := by omega
  have hgeom : (∑ i ∈ Finset.range n, x ^ i) * (x - 1) = x ^ n - 1 :=
    geom_sum_mul_of_one_le (by omega) n
  have hS0 : (∑ i ∈ Finset.range n, x ^ i).factorization 2 = 0 := by
    have key : ∀ m : ℕ, m.factorization 2 = padicValNat 2 m := fun m => Nat.factorization_def m hp
    simp only [key, padicValNat.eq_zero_of_not_dvd hSodd.not_two_dvd_nat]
  rw [← hgeom, Nat.factorization_mul hSne hxne, Finsupp.add_apply, hS0, Nat.zero_add]

/-! ## Valuation recurrences for D -/

lemma padicValNat_two_D {a : ℕ} (ha : 2 ≤ a) (h2 : ¬ 2 ∣ a) (c2 : ℕ)
    (hc2 : c2 + 1 = padicValNat 2 (a + 1) + padicValNat 2 (a - 1)) :
    ∀ h, padicValNat 2 (D a h) = padicValNat 2 (a - 1) + h * c2 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have ha1 : 1 < a := ha
  have hodd : Odd a := odd_of_not_two_dvd h2
  intro h
  induction h with
  | zero =>
      have h0 : D a 0 = a - 1 := by simp [D, tower]
      rw [h0, Nat.zero_mul, Nat.add_zero]
  | succ k ih =>
      have hd : D a k ≠ 0 := D_ne_zero ha k
      have hde : Even (D a k) :=
        Nat.Odd.sub_odd (m := tower a (k + 1)) (n := tower a k)
          (tower_odd hodd (k + 1)) (tower_odd hodd k)
      have hpow : a ^ tower a k ≠ 0 := (Nat.pow_pos (by omega : 0 < a)).ne'
      have hA : a ^ D a k - 1 ≠ 0 := pow_D_sub_one_ne_zero ha k
      have hmul : padicValNat 2 (a ^ tower a k * (a ^ D a k - 1)) =
          padicValNat 2 (a ^ tower a k) + padicValNat 2 (a ^ D a k - 1) :=
        padicValNat.mul hpow hA
      have hT0 : padicValNat 2 (a ^ tower a k) = 0 := by
        rw [padicValNat.pow, padicValNat.eq_zero_of_not_dvd h2, mul_zero]
      have hAe : padicValNat 2 (a ^ D a k - 1) = c2 + padicValNat 2 (D a k) := by
        have h := padicValNat.pow_two_sub_one (x := a) (n := D a k) ha1 h2 hd hde
        omega
      rw [D_succ ha k, hmul, hT0, Nat.zero_add, hAe, ih]
      ring

lemma padicValNat_five_D {a : ℕ} (ha : 2 ≤ a) (h5d : 5 ∣ a - 1) (h5 : ¬ 5 ∣ a) :
    ∀ h, padicValNat 5 (D a h) = padicValNat 5 (a - 1) * (h + 1) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have ha1 : 1 < a := ha
  intro h
  induction h with
  | zero =>
      have h0 : D a 0 = a - 1 := by simp [D, tower]
      rw [h0, Nat.zero_add, mul_one]
  | succ k ih =>
      have hd : D a k ≠ 0 := D_ne_zero ha k
      have hpow : a ^ tower a k ≠ 0 := (Nat.pow_pos (by omega : 0 < a)).ne'
      have hA : a ^ D a k - 1 ≠ 0 := pow_D_sub_one_ne_zero ha k
      have hmul : padicValNat 5 (a ^ tower a k * (a ^ D a k - 1)) =
          padicValNat 5 (a ^ tower a k) + padicValNat 5 (a ^ D a k - 1) :=
        padicValNat.mul hpow hA
      have hT0 : padicValNat 5 (a ^ tower a k) = 0 := by
        rw [padicValNat.pow, padicValNat.eq_zero_of_not_dvd h5, mul_zero]
      have hAe : padicValNat 5 (a ^ D a k - 1) =
          padicValNat 5 (a - 1) + padicValNat 5 (D a k) := by
        have h := padicValNat.pow_sub_pow (p := 5) (by norm_num : Odd 5) (y := 1) ha1 h5d h5 hd
        simpa using h
      rw [D_succ ha k, hmul, hT0, Nat.zero_add, hAe, ih]
      ring

/-! ## Arithmetic constants for A = 10^n + 1 -/

lemma dvd_ten_pow_two {n : ℕ} (hn : n ≠ 0) : 2 ∣ 10 ^ n :=
  dvd_pow (by norm_num : 2 ∣ 10) hn

lemma dvd_ten_pow_five {n : ℕ} (hn : n ≠ 0) : 5 ∣ 10 ^ n :=
  dvd_pow (by norm_num : 5 ∣ 10) hn

lemma not_two_dvd_ten_pow_add_one {n : ℕ} (hn : n ≠ 0) : ¬ 2 ∣ 10 ^ n + 1 :=
  (((even_iff_two_dvd.mpr (dvd_ten_pow_two hn)).add_odd odd_one)).not_two_dvd_nat

lemma not_five_dvd_ten_pow_add_one {n : ℕ} (hn : n ≠ 0) : ¬ 5 ∣ 10 ^ n + 1 := by
  have h0 : 10 ^ n % 5 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_ten_pow_five hn)
  intro h
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h0] at h
  norm_num at h

lemma five_dvd_ten_pow_add_one_sub_one {n : ℕ} (hn : n ≠ 0) : 5 ∣ 10 ^ n + 1 - 1 := by
  rw [Nat.add_sub_cancel]
  exact dvd_ten_pow_five hn

lemma one_lt_ten_pow_add_one (n : ℕ) : 1 < 10 ^ n + 1 := by
  have h : 0 < 10 ^ n := Nat.pow_pos (by norm_num)
  omega

lemma padicValNat_two_ten : padicValNat 2 10 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h : (10 : ℕ) = 2 * 5 := rfl
  rw [h, padicValNat.mul (by norm_num) (by norm_num), padicValNat_self,
    padicValNat_primes (by norm_num : (2 : ℕ) ≠ 5), add_zero]

lemma padicValNat_five_ten : padicValNat 5 10 = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have h : (10 : ℕ) = 5 * 2 := rfl
  rw [h, padicValNat.mul (by norm_num) (by norm_num), padicValNat_self,
    padicValNat_primes (by norm_num : (5 : ℕ) ≠ 2), add_zero]

lemma padicValNat_two_ten_pow (n : ℕ) : padicValNat 2 (10 ^ n) = n := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  rw [padicValNat.pow, padicValNat_two_ten, mul_one]

lemma padicValNat_five_ten_pow (n : ℕ) : padicValNat 5 (10 ^ n) = n := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [padicValNat.pow, padicValNat_five_ten, mul_one]

lemma padicValNat_two_A_sub_one (n : ℕ) : padicValNat 2 (10 ^ n + 1 - 1) = n := by
  rw [Nat.add_sub_cancel, padicValNat_two_ten_pow]

lemma padicValNat_five_A_sub_one (n : ℕ) : padicValNat 5 (10 ^ n + 1 - 1) = n := by
  rw [Nat.add_sub_cancel, padicValNat_five_ten_pow]

lemma four_dvd_ten_pow {n : ℕ} (hn : 2 ≤ n) : 4 ∣ 10 ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine ⟨25 * 10 ^ m, ?_⟩
  rw [pow_add]
  ring

lemma ten_pow_add_one_mod_four {n : ℕ} (hn : 2 ≤ n) : (10 ^ n + 1) % 4 = 1 := by
  have h0 : 10 ^ n % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp (four_dvd_ten_pow hn)
  rw [Nat.add_mod, h0]

lemma pow_mod_four_of_mod_one {A : ℕ} (hA : A % 4 = 1) (k : ℕ) : A ^ k % 4 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih, hA]

lemma padicValNat_two_eq_one_of_mod_four {m : ℕ} (hm : m % 4 = 2) : padicValNat 2 m = 1 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hne : m ≠ 0 := by
    intro h0
    rw [h0] at hm
    norm_num at hm
  have h2 : 2 ^ 1 ∣ m := by
    rw [pow_one, Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mod_of_dvd m (by norm_num : 2 ∣ 4), hm]
  have hnot4 : ¬ 2 ^ 2 ∣ m := by
    rw [show (2 : ℕ) ^ 2 = 4 by norm_num, Nat.dvd_iff_mod_eq_zero]
    omega
  have hle : 1 ≤ padicValNat 2 m :=
    (padicValNat_dvd_iff_le (p := 2) (n := 1) hne).mp (by simpa using h2)
  have hlt : ¬ 2 ≤ padicValNat 2 m := by
    intro hge
    exact hnot4 ((padicValNat_dvd_iff_le (p := 2) (n := 2) hne).mpr hge)
  omega

lemma ten_pow_add_two_mod_four {n : ℕ} (hn : 2 ≤ n) : (10 ^ n + 2) % 4 = 2 := by
  have h0 : 10 ^ n % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp (four_dvd_ten_pow hn)
  rw [Nat.add_mod, h0]

lemma ten_pow_add_one_pow_add_one_mod_four {n : ℕ} (hn : 2 ≤ n) :
    ((10 ^ n + 1) ^ n + 1) % 4 = 2 := by
  rw [Nat.add_mod, pow_mod_four_of_mod_one (ten_pow_add_one_mod_four hn) n]

lemma padicValNat_two_ten_pow_add_two {n : ℕ} (hn : 2 ≤ n) :
    padicValNat 2 (10 ^ n + 2) = 1 :=
  padicValNat_two_eq_one_of_mod_four (ten_pow_add_two_mod_four hn)

lemma padicValNat_two_pow_add_one {n : ℕ} (hn : 2 ≤ n) :
    padicValNat 2 ((10 ^ n + 1) ^ n + 1) = 1 :=
  padicValNat_two_eq_one_of_mod_four (ten_pow_add_one_pow_add_one_mod_four hn)

lemma padicValNat_two_A_pow_sub_one_even {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) :
    padicValNat 2 ((10 ^ n + 1) ^ n - 1) = n + padicValNat 2 n := by
  have hp : Nat.Prime 2 := by norm_num
  have : Fact (Nat.Prime 2) := ⟨hp⟩
  have hn0 : n ≠ 0 := by omega
  have h := fact2_pow_sub_one (x := 10 ^ n + 1) (m := n) (one_lt_ten_pow_add_one n)
    (not_two_dvd_ten_pow_add_one hn0) hn0 hn
  have key : ∀ m : ℕ, m.factorization 2 = padicValNat 2 m := fun m => Nat.factorization_def m hp
  rw [key, key, key, key] at h
  rw [show padicValNat 2 (10 ^ n + 1 + 1) = 1 from padicValNat_two_ten_pow_add_two hn2,
    padicValNat_two_A_sub_one] at h
  omega

lemma padicValNat_two_A_pow_sub_one_odd {n : ℕ} (hn : Odd n) :
    padicValNat 2 ((10 ^ n + 1) ^ n - 1) = n := by
  have hp : Nat.Prime 2 := by norm_num
  have : Fact (Nat.Prime 2) := ⟨hp⟩
  have hn0 : n ≠ 0 := (Odd.pos hn).ne'
  have hAodd : Odd (10 ^ n + 1) := (even_iff_two_dvd.mpr (dvd_ten_pow_two hn0)).add_odd odd_one
  have h := fact2_pow_sub_one_odd (x := 10 ^ n + 1) (n := n) (one_lt_ten_pow_add_one n) hAodd hn
  have key : ∀ m : ℕ, m.factorization 2 = padicValNat 2 m := fun m => Nat.factorization_def m hp
  rw [key, key] at h
  rw [padicValNat_two_A_sub_one] at h
  exact h

lemma padicValNat_five_A_pow_sub_one {n : ℕ} (hn : n ≠ 0) :
    padicValNat 5 ((10 ^ n + 1) ^ n - 1) = n + padicValNat 5 n := by
  have hp : Nat.Prime 5 := by norm_num
  have : Fact (Nat.Prime 5) := ⟨hp⟩
  have h := fact5_pow_sub_one (x := 10 ^ n + 1) (m := n) (one_lt_ten_pow_add_one n)
    (five_dvd_ten_pow_add_one_sub_one hn) (not_five_dvd_ten_pow_add_one hn) hn
  have key : ∀ m : ℕ, m.factorization 5 = padicValNat 5 m := fun m => Nat.factorization_def m hp
  rw [key, key, key] at h
  rw [padicValNat_five_A_sub_one] at h
  omega

/-! ## Closed form for agreeingDigits and constant speed -/

lemma factorization_eq_padicValNat_two (m : ℕ) : m.factorization 2 = padicValNat 2 m :=
  Nat.factorization_def m (by norm_num)

lemma factorization_eq_padicValNat_five (m : ℕ) : m.factorization 5 = padicValNat 5 m :=
  Nat.factorization_def m (by norm_num)

lemma min_mul_mul (A B c : ℕ) : min (A * c) (B * c) = min A B * c := by
  rcases le_total A B with h | h
  · rw [min_eq_left h, min_eq_left (Nat.mul_le_mul_right c h)]
  · rw [min_eq_right h, min_eq_right (Nat.mul_le_mul_right c h)]

lemma min_add_add (n A B : ℕ) : min (n + A) (n + B) = n + min A B := by
  rcases le_total A B with h | h
  · rw [min_eq_left h, min_eq_left (Nat.add_le_add_left h n)]
  · rw [min_eq_right h, min_eq_right (Nat.add_le_add_left h n)]

lemma padicValNat_two_twelve : padicValNat 2 12 = 2 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h : (12 : ℕ) = 2 * 6 := rfl
  have h6 : (6 : ℕ) = 2 * 3 := rfl
  rw [h, padicValNat.mul (by norm_num) (by norm_num), padicValNat_self, h6,
    padicValNat.mul (by norm_num) (by norm_num), padicValNat_self,
    padicValNat_primes (by norm_num : (2 : ℕ) ≠ 3), add_zero]

lemma agreeingDigits_closed (n : ℕ) (hn : 1 ≤ n) (h : ℕ) :
    agreeingDigits ((10 ^ n + 1) ^ n) h = (n + trailingZeros n) * (h + 1) := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · -- n = 1
    have htz : trailingZeros 1 = 0 := by
      have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
      have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
      rw [trailingZeros, factorization_eq_padicValNat_two,
        factorization_eq_padicValNat_five,
        padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 1),
        padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 5 ∣ 1)]
      rfl
    have ha11 : (10 ^ 1 + 1) ^ 1 = 11 := by norm_num
    rw [ha11, htz]
    have hv2 : padicValNat 2 (11 - 1) = 1 := by
      rw [show (11 : ℕ) - 1 = 10 from rfl, padicValNat_two_ten]
    have hv5 : padicValNat 5 (11 - 1) = 1 := by
      rw [show (11 : ℕ) - 1 = 10 from rfl, padicValNat_five_ten]
    have hc2 : 2 + 1 = padicValNat 2 (11 + 1) + padicValNat 2 (11 - 1) := by
      rw [hv2, show (11 : ℕ) + 1 = 12 from rfl, padicValNat_two_twelve]
    have hD2 : padicValNat 2 (D 11 h) = 1 + h * 2 := by
      rw [padicValNat_two_D (by norm_num : 2 ≤ 11) (by norm_num : ¬ 2 ∣ 11) 2 hc2 h, hv2]
    have hD5 : padicValNat 5 (D 11 h) = 1 * (h + 1) := by
      rw [padicValNat_five_D (by norm_num : 2 ≤ 11) (by norm_num : 5 ∣ 11 - 1)
        (by norm_num : ¬ 5 ∣ 11) h, hv5]
    have hkey : agreeingDigits 11 h = min (1 + h * 2) (1 * (h + 1)) := by
      show min ((D 11 h).factorization 2) ((D 11 h).factorization 5) = _
      rw [factorization_eq_padicValNat_two, factorization_eq_padicValNat_five, hD2, hD5]
    have hle : 1 * (h + 1) ≤ 1 + h * 2 := by
      rw [one_mul]
      omega
    rw [hkey, min_eq_right hle]
  · -- 2 ≤ n
    have hn0 : n ≠ 0 := by omega
    have hA2 : 2 ≤ 10 ^ n + 1 := by
      have h1 : 1 ≤ 10 ^ n := Nat.one_le_pow n 10 (by norm_num)
      omega
    have ha2 : 2 ≤ (10 ^ n + 1) ^ n := by
      calc 2 ≤ 10 ^ n + 1 := hA2
        _ = (10 ^ n + 1) ^ 1 := by rw [pow_one]
        _ ≤ (10 ^ n + 1) ^ n := Nat.pow_le_pow_right (by omega) hn
    have hoddA : Odd (10 ^ n + 1) :=
      (even_iff_two_dvd.mpr (dvd_ten_pow_two hn0)).add_odd odd_one
    have h2 : ¬ 2 ∣ (10 ^ n + 1) ^ n := (hoddA.pow).not_two_dvd_nat
    have h5d : 5 ∣ (10 ^ n + 1) ^ n - 1 := by
      have h5A : 5 ∣ 10 ^ n + 1 - 1 := by
        rw [Nat.add_sub_cancel]
        exact dvd_ten_pow_five hn0
      have hgeom : (∑ i ∈ Finset.range n, (10 ^ n + 1) ^ i) * (10 ^ n + 1 - 1) =
          (10 ^ n + 1) ^ n - 1 :=
        geom_sum_mul_of_one_le (by omega : 1 ≤ 10 ^ n + 1) n
      rw [← hgeom]
      exact dvd_mul_of_dvd_right h5A _
    have h5 : ¬ 5 ∣ (10 ^ n + 1) ^ n := by
      intro hdiv
      exact not_five_dvd_ten_pow_add_one hn0 ((by norm_num : Nat.Prime 5).dvd_of_dvd_pow hdiv)
    have hv5 : padicValNat 5 ((10 ^ n + 1) ^ n - 1) = n + padicValNat 5 n :=
      padicValNat_five_A_pow_sub_one hn0
    have hD5 : padicValNat 5 (D ((10 ^ n + 1) ^ n) h) =
        (n + padicValNat 5 n) * (h + 1) := by
      rw [padicValNat_five_D ha2 h5d h5 h, hv5]
    rcases Nat.even_or_odd n with hne | hno
    · -- n even
      have hn2' : 2 ≤ n := by
        obtain ⟨k, rfl⟩ := hne
        omega
      have hv2 : padicValNat 2 ((10 ^ n + 1) ^ n - 1) = n + padicValNat 2 n :=
        padicValNat_two_A_pow_sub_one_even hne hn2'
      have hc2 : (n + padicValNat 2 n) + 1 =
          padicValNat 2 ((10 ^ n + 1) ^ n + 1) +
            padicValNat 2 ((10 ^ n + 1) ^ n - 1) := by
        rw [hv2, padicValNat_two_pow_add_one hn2']
        omega
      have hD2 : padicValNat 2 (D ((10 ^ n + 1) ^ n) h) =
          (n + padicValNat 2 n) * (h + 1) := by
        rw [padicValNat_two_D ha2 h2 (n + padicValNat 2 n) hc2 h, hv2]
        ring
      have hkey : agreeingDigits ((10 ^ n + 1) ^ n) h =
          min ((n + padicValNat 2 n) * (h + 1)) ((n + padicValNat 5 n) * (h + 1)) := by
        show min ((D ((10 ^ n + 1) ^ n) h).factorization 2)
          ((D ((10 ^ n + 1) ^ n) h).factorization 5) = _
        rw [factorization_eq_padicValNat_two, factorization_eq_padicValNat_five, hD2, hD5]
      rw [hkey, min_mul_mul, min_add_add, trailingZeros, factorization_eq_padicValNat_two,
        factorization_eq_padicValNat_five]
    · -- n odd
      have hn3 : 2 ≤ n := by
        obtain ⟨k, hk⟩ := hno
        omega
      have hv2 : padicValNat 2 ((10 ^ n + 1) ^ n - 1) = n :=
        padicValNat_two_A_pow_sub_one_odd hno
      have hc2 : n + 1 = padicValNat 2 ((10 ^ n + 1) ^ n + 1) +
          padicValNat 2 ((10 ^ n + 1) ^ n - 1) := by
        rw [hv2, padicValNat_two_pow_add_one hn3]
        omega
      have hD2 : padicValNat 2 (D ((10 ^ n + 1) ^ n) h) = n * (h + 1) := by
        rw [padicValNat_two_D ha2 h2 n hc2 h, hv2]
        ring
      have htz : trailingZeros n = 0 := by
        have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
        have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
        rw [trailingZeros, factorization_eq_padicValNat_two,
          factorization_eq_padicValNat_five,
          padicValNat.eq_zero_of_not_dvd hno.not_two_dvd_nat, Nat.zero_min]
      have hkey : agreeingDigits ((10 ^ n + 1) ^ n) h =
          min (n * (h + 1)) ((n + padicValNat 5 n) * (h + 1)) := by
        show min ((D ((10 ^ n + 1) ^ n) h).factorization 2)
          ((D ((10 ^ n + 1) ^ n) h).factorization 5) = _
        rw [factorization_eq_padicValNat_two, factorization_eq_padicValNat_five, hD2, hD5]
      rw [hkey, htz, min_eq_left (Nat.mul_le_mul_right _ (Nat.le_add_right n _))]
      simp

lemma hasConstantSpeed_main (n : ℕ) (hn : 1 ≤ n) :
    HasConstantSpeed ((10 ^ n + 1) ^ n) (n + trailingZeros n) := by
  refine ⟨0, fun h _ => ?_⟩
  rw [agreeingDigits_closed n hn (h + 1), agreeingDigits_closed n hn h]
  ring

/-! ## 10^n + 1 is not a perfect power -/

lemma sq_mod_three (y : ℕ) : y ^ 2 % 3 = 0 ∨ y ^ 2 % 3 = 1 := by
  rw [show y ^ 2 % 3 = y % 3 * (y % 3) % 3 by rw [pow_two, Nat.mul_mod]]
  have hlt : y % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases h : y % 3 <;> norm_num

lemma ten_pow_mod_three (n : ℕ) : 10 ^ n % 3 = 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [pow_succ, Nat.mul_mod, ih]

lemma ten_pow_add_one_not_sq (n : ℕ) : ¬ ∃ y : ℕ, 10 ^ n + 1 = y ^ 2 := by
  rintro ⟨y, hy⟩
  have hA : (10 ^ n + 1) % 3 = 2 := by
    rw [Nat.add_mod, ten_pow_mod_three]
  have hy2 : y ^ 2 % 3 = 2 := by
    rw [← hy]
    exact hA
  rcases sq_mod_three y with h | h <;> omega

lemma pow_four_mod_five_of_not_five_dvd {y : ℕ} (hy : ¬ 5 ∣ y) : y ^ 4 % 5 = 1 := by
  rw [Nat.pow_mod]
  have hlt : y % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have hy0 : y % 5 ≠ 0 := fun h => hy (Nat.dvd_of_mod_eq_zero h)
  interval_cases h : y % 5
  · exact absurd rfl hy0
  all_goals norm_num

lemma five_dvd_sub_one_of_odd_pow {y p : ℕ} (hp : Odd p) (hy : 5 ∣ y ^ p - 1) :
    5 ∣ y - 1 := by
  have hp1 : p ≠ 0 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hp
    omega
  rcases Nat.eq_zero_or_pos y with rfl | hypos
  · exact dvd_zero 5
  have hy1 : 1 ≤ y ^ p := Nat.one_le_pow p y (by omega)
  have h1 : y ^ p ≡ 1 [MOD 5] := ((Nat.modEq_iff_dvd' hy1).mpr hy).symm
  have hy5 : ¬ 5 ∣ y := by
    intro h5y
    have hdiv : 5 ∣ y ^ p := dvd_pow h5y hp1
    have h0 : y ^ p % 5 = 0 := Nat.mod_eq_zero_of_dvd hdiv
    have h1raw : y ^ p % 5 = 1 % 5 := h1
    omega
  have h4 : y ^ 4 ≡ 1 [MOD 5] := by
    show y ^ 4 % 5 = 1 % 5
    rw [pow_four_mod_five_of_not_five_dvd hy5]
  have h2 : y ^ (p ^ 2) ≡ 1 [MOD 5] := by
    have h := Nat.ModEq.pow p h1
    rw [pow_two]
    simpa [pow_mul] using h
  obtain ⟨k, rfl⟩ := hp
  have hexp : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
  have hm : y ^ ((2 * k + 1) ^ 2) = (y ^ 4) ^ (k * (k + 1)) * y := by
    rw [hexp, pow_add, pow_one, ← pow_mul]
  have hA : (y ^ 4) ^ (k * (k + 1)) * y ≡ 1 [MOD 5] := by
    rw [← hm]
    exact h2
  have hB : (y ^ 4) ^ (k * (k + 1)) * y ≡ 1 * y [MOD 5] := by
    simpa using Nat.ModEq.mul (Nat.ModEq.pow (k * (k + 1)) h4) (Nat.ModEq.refl y)
  have hC : (1 : ℕ) * y ≡ y [MOD 5] := by rw [one_mul]
  have hone : (1 : ℕ) ≡ y [MOD 5] := (hA.symm.trans hB).trans hC
  exact (Nat.modEq_iff_dvd' (by omega : 1 ≤ y)).mp hone

lemma three_term_le_sum_range {y p : ℕ} (hp3 : 3 ≤ p) :
    (1 + y + y ^ 2) ≤ ∑ i ∈ Finset.range p, y ^ i := by
  have hsub : Finset.range 3 ⊆ Finset.range p := Finset.range_subset_range.mpr hp3
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => y ^ i) hsub
    (fun i _ _ => Nat.zero_le _)
  have h3 : ∑ i ∈ Finset.range 3, y ^ i = 1 + y + y ^ 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  omega

lemma ten_pow_add_one_not_odd_pow (n p : ℕ) (hn : 1 ≤ n) (hp : Nat.Prime p) (hpodd : Odd p) :
    ¬ ∃ y : ℕ, 10 ^ n + 1 = y ^ p := by
  rintro ⟨y, hy⟩
  have hp0 : p ≠ 0 := hp.ne_zero
  have hp3 : 3 ≤ p := by
    have hp2 : 2 ≤ p := hp.two_le
    rcases hp.eq_two_or_odd' with rfl | hodd
    · obtain ⟨k, hk⟩ := hpodd; omega
    · obtain ⟨k, hk⟩ := hodd; omega
  have hybig : 1 < y ^ p := by
    rw [← hy]
    exact one_lt_ten_pow_add_one n
  have hy2 : 2 ≤ y := by
    rcases Nat.lt_or_ge y 2 with h | h
    · have hle1 : y ≤ 1 := by omega
      have hle : y ^ p ≤ 1 := by
        calc y ^ p ≤ 1 ^ p := Nat.pow_le_pow_left hle1 p
          _ = 1 := one_pow p
      omega
    · exact h
  have hyodd : Odd y := by
    have hodd : Odd (y ^ p) := by
      rw [← hy]
      exact (even_iff_two_dvd.mpr (dvd_ten_pow_two (by omega))).add_odd odd_one
    exact (Nat.odd_pow_iff hp0).mp hodd
  have hy3 : 3 ≤ y := by obtain ⟨k, hk⟩ := hyodd; omega
  have h5dvd : 5 ∣ y - 1 := by
    refine five_dvd_sub_one_of_odd_pow hpodd ?_
    rw [← hy, Nat.add_sub_cancel]
    exact dvd_ten_pow_five (by omega)
  have h5y : ¬ 5 ∣ y := by
    intro h
    have h1 : 5 ∣ y ^ p := dvd_pow h hp0
    rw [← hy] at h1
    exact not_five_dvd_ten_pow_add_one (by omega) h1
  set Φ := ∑ i ∈ Finset.range p, y ^ i with hΦ
  have hgeom : Φ * (y - 1) = 10 ^ n := by
    rw [hΦ, geom_sum_mul_of_one_le (by omega : 1 ≤ y) p, ← hy, Nat.add_sub_cancel]
  have hΦodd : Odd Φ := by
    rw [Nat.odd_iff, hΦ, geom_sum_mod_two hyodd p]
    exact Nat.odd_iff.mp hpodd
  have hΦpos : 0 < Φ := by
    rcases Nat.eq_zero_or_pos Φ with h | h
    · rw [h, Nat.zero_mul] at hgeom
      have hp10 : 0 < 10 ^ n := Nat.pow_pos (by norm_num)
      omega
    · exact h
  have hΦne : Φ ≠ 0 := hΦpos.ne'
  have hyne : y - 1 ≠ 0 := by omega
  have hΦdvd : Φ ∣ 10 ^ n := ⟨y - 1, hgeom.symm⟩
  have hΦ5 : Φ ∣ 5 ^ n := by
    have h10 : (10 : ℕ) ^ n = 2 ^ n * 5 ^ n := by
      rw [← mul_pow]
      norm_num
    rw [h10] at hΦdvd
    have hcop : Nat.Coprime Φ (2 ^ n) :=
      Nat.Coprime.pow_right n (Nat.coprime_two_right.mpr hΦodd)
    exact hcop.dvd_of_dvd_mul_left hΦdvd
  obtain ⟨k, _, hk_eq⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 5)).mp hΦ5
  have hfac : (10 ^ n).factorization 5 = (y - 1).factorization 5 + Φ.factorization 5 := by
    rw [← hgeom, Nat.factorization_mul hΦne hyne, Finsupp.add_apply, Nat.add_comm]
  have hLTE : (10 ^ n).factorization 5 = (y - 1).factorization 5 + p.factorization 5 := by
    rw [← show y ^ p - 1 = 10 ^ n from by rw [← hy, Nat.add_sub_cancel]]
    exact fact5_pow_sub_one (by omega : 1 < y) h5dvd h5y hp0
  have hpc : p.factorization 5 = Φ.factorization 5 := by omega
  have hkfac : Φ.factorization 5 = k := by
    rw [hk_eq, Nat.factorization_pow_self (by norm_num : Nat.Prime 5)]
  have hk1 : k ≤ 1 := by
    have h1 : p.factorization 5 ≤ 1 := by
      rcases eq_or_ne p 5 with rfl | hp5
      · have h55 : (5 : ℕ).factorization 5 = 1 :=
          Nat.Prime.factorization_self (by norm_num : Nat.Prime 5)
        omega
      · have h5np : ¬ 5 ∣ p := fun h5p => hp5 ((hp.dvd_iff_eq (by norm_num)).mp h5p)
        have h0 : p.factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd h5np
        omega
    omega
  have hΦbig : 13 ≤ Φ := by
    have h1 : (1 + y + y ^ 2) ≤ Φ := by
      rw [hΦ]
      exact three_term_le_sum_range hp3
    have h9 : 9 ≤ y ^ 2 := by simpa using Nat.pow_le_pow_left hy3 2
    omega
  have hΦle : Φ ≤ 5 := by
    rw [hk_eq]
    calc 5 ^ k ≤ 5 ^ 1 := Nat.pow_le_pow_right (by norm_num) hk1
      _ = 5 := pow_one 5
  omega

lemma ten_pow_add_one_not_pp (n : ℕ) (hn : 1 ≤ n) :
    ¬ ∃ t e : ℕ, 2 ≤ e ∧ 10 ^ n + 1 = t ^ e := by
  rintro ⟨t, e, he2, hte⟩
  obtain ⟨p, hp, hpe⟩ := Nat.exists_prime_and_dvd (by omega : e ≠ 1)
  have hp0 : p ≠ 0 := hp.ne_zero
  have htp : 10 ^ n + 1 = (t ^ (e / p)) ^ p := by
    rw [← pow_mul, hte]
    congr 1
    exact (Nat.div_mul_cancel hpe).symm
  rcases hp.eq_two_or_odd' with h2 | hodd
  · subst h2
    exact ten_pow_add_one_not_sq n ⟨t ^ (e / 2), htp⟩
  · exact ten_pow_add_one_not_odd_pow n p hn hp hodd ⟨t ^ (e / p), htp⟩

/-! ## Assembly of the target theorem -/

lemma trailingZeros_eq_zero {n : ℕ} (h : ¬ 10 ∣ n) : trailingZeros n = 0 := by
  have h2 : ¬ 2 ∣ n ∨ ¬ 5 ∣ n := by
    by_contra hc
    push Not at hc
    exact h (by
      have h10 : (10 : ℕ) = 2 * 5 := rfl
      rw [h10]
      exact (by norm_num : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd hc.1 hc.2)
  rw [trailingZeros]
  rcases h2 with h2 | h5
  · rw [Nat.factorization_eq_zero_of_not_dvd h2]
    exact Nat.min_eq_left (Nat.zero_le _)
  · rw [Nat.factorization_eq_zero_of_not_dvd h5]
    exact Nat.min_eq_right (Nat.zero_le _)

lemma isGreatest_main (n : ℕ) (hn : 1 ≤ n) :
    IsGreatest {k : ℕ | ∃ m : ℕ, (10 ^ n + 1) ^ n = m ^ k} n := by
  have hmem : n ∈ {k : ℕ | ∃ m : ℕ, (10 ^ n + 1) ^ n = m ^ k} := ⟨10 ^ n + 1, rfl⟩
  refine ⟨hmem, ?_⟩
  intro k hk
  obtain ⟨m, hm⟩ := hk
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact Nat.zero_le n
  have hn0 : 0 < n := by omega
  obtain ⟨c, hA, _⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl (by omega : n ≠ 0)) hm
  have hg : 0 < Nat.gcd n k := by
    rcases Nat.eq_zero_or_pos (Nat.gcd n k) with h | h
    · rw [Nat.gcd_eq_zero_iff] at h
      omega
    · exact h
  have hle : 1 ≤ k / Nat.gcd n k := by
    apply Nat.div_pos
    · exact Nat.le_of_dvd hkpos (Nat.gcd_dvd_right n k)
    · exact hg
  have he1 : k / Nat.gcd n k = 1 := by
    rcases Nat.lt_or_ge 1 (k / Nat.gcd n k) with h | h
    · have h2 : 2 ≤ k / Nat.gcd n k := h
      exact absurd ⟨c, k / Nat.gcd n k, h2, hA⟩ (ten_pow_add_one_not_pp n hn)
    · omega
  have hgk : Nat.gcd n k = k := by
    have h := Nat.div_mul_cancel (Nat.gcd_dvd_right n k)
    rw [he1, one_mul] at h
    exact h
  exact Nat.le_of_dvd hn0 (hgk ▸ Nat.gcd_dvd_left n k)

lemma main_all (n : ℕ) (hn : 1 ≤ n) :
    HasConstantSpeed ((10 ^ n + 1) ^ n) (n + trailingZeros n) ∧
      (¬ 10 ∣ n → IsGreatest {k : ℕ | ∃ m : ℕ, (10 ^ n + 1) ^ n = m ^ k} n ∧
        HasConstantSpeed ((10 ^ n + 1) ^ n) n) := by
  refine ⟨hasConstantSpeed_main n hn, fun h10 => ⟨isGreatest_main n hn, ?_⟩⟩
  have htz : trailingZeros n = 0 := trailingZeros_eq_zero h10
  simpa [htz] using hasConstantSpeed_main n hn


end OMA.S_oeis_a381015

open OMA.S_oeis_a381015

theorem OMA.solution : type_of% @OMA.S_oeis_a381015.main := main_all
