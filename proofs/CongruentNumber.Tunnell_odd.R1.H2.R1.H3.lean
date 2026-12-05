import OMAReductions.R_CongruentNumber_Tunnell_odd_R1_H2_R1

/-!
Elementary 2-descent proof of hypothesis H3 of reduction
CongruentNumber.Tunnell_odd.R1.H2.R1:
for d in {1, 2, p prime with p = 3 (mod 8), 2*p with p prime and p = 5 (mod 8)},
every rational point P on E_d : y^2 = x^3 - d^2 * x satisfies 2 • P = 0.
-/

-- Step CongruentNumber.Tunnell_odd.R1.H2.R1.H3: hypothesis H3 of reduction CongruentNumber.Tunnell_odd.R1.H2.R1
-- Credit: @fourthleaf987

namespace CongruentNumberH3

private lemma sq_mod_four (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  have h : n % 4 < 4 := Nat.mod_lt n (by decide)
  rw [Nat.pow_mod]
  interval_cases (n % 4) <;> decide

private lemma even_sq_mod_four {n : ℕ} (hn : n % 2 = 0) : n ^ 2 % 4 = 0 := by
  have h : n % 4 < 4 := Nat.mod_lt n (by decide)
  have h2 : (n % 4) % 2 = 0 := by omega
  rw [Nat.pow_mod]
  interval_cases (n % 4) <;> omega

private lemma odd_sq_mod_four {n : ℕ} (hn : n % 2 = 1) : n ^ 2 % 4 = 1 := by
  have h : n % 4 < 4 := Nat.mod_lt n (by decide)
  have h2 : (n % 4) % 2 = 1 := by omega
  rw [Nat.pow_mod]
  interval_cases (n % 4) <;> omega

private lemma odd_sq_mod_eight {n : ℕ} (hn : n % 2 = 1) : n ^ 2 % 8 = 1 := by
  have h : n % 8 < 8 := Nat.mod_lt n (by decide)
  have h2 : (n % 8) % 2 = 1 := by omega
  rw [Nat.pow_mod]
  interval_cases (n % 8) <;> omega

private lemma sq_mod_eight (n : ℕ) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
  have h : n % 8 < 8 := Nat.mod_lt n (by decide)
  rw [Nat.pow_mod]
  interval_cases (n % 8) <;> decide

private lemma odd_fourth_mod_eight {n : ℕ} (hn : n % 2 = 1) : n ^ 4 % 8 = 1 := by
  have h : n % 8 < 8 := Nat.mod_lt n (by decide)
  have h2 : (n % 8) % 2 = 1 := by omega
  rw [Nat.pow_mod]
  interval_cases (n % 8) <;> omega

private lemma even_fourth_mod_eight {n : ℕ} (hn : n % 2 = 0) : n ^ 4 % 8 = 0 := by
  have h : n % 8 < 8 := Nat.mod_lt n (by decide)
  have h2 : (n % 8) % 2 = 0 := by omega
  rw [Nat.pow_mod]
  interval_cases (n % 8) <;> omega

private lemma half_sum_diff_identities {a b s t : ℕ}
    (ha : a % 2 = 1) (hb : b % 2 = 1) (hab : a < b)
    (hsum : a ^ 2 + b ^ 2 = 2 * s) (hdiff : b ^ 2 - a ^ 2 = 2 * t) :
    ((b + a) / 2) ^ 2 + ((b - a) / 2) ^ 2 = s ∧
    2 * (((b + a) / 2) * ((b - a) / 2)) = t := by
  have h1 : 2 * ((b + a) / 2) = b + a := by omega
  have h2 : 2 * ((b - a) / 2) = b - a := by omega
  have hle : a ≤ b := le_of_lt hab
  have hle2 : a ^ 2 ≤ b ^ 2 := by nlinarith only [hab]
  constructor
  · have h4 : 4 * (((b + a) / 2) ^ 2 + ((b - a) / 2) ^ 2) = 4 * s := by
      zify [hle] at h1 h2 ⊢
      have hz : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = 2 * (s : ℤ) := by exact_mod_cast hsum
      nlinarith only [h1, h2, hz]
    omega
  · have h4 : 4 * (2 * (((b + a) / 2) * ((b - a) / 2))) = 4 * t := by
      zify [hle] at h1 h2 ⊢
      have hz : (b : ℤ) ^ 2 - (a : ℤ) ^ 2 = 2 * (t : ℤ) := by
        zify [hle2] at hdiff
        exact hdiff
      nlinarith only [h1, h2, hz]
    omega

private lemma not_fourth_add_fourth_eq_prime_mul_sq {p a b k : ℕ}
    (hp8 : p % 8 = 5) (hcop : Nat.Coprime a b) : a ^ 4 + b ^ 4 ≠ p * k ^ 2 := by
  intro heq
  have hnotboth : ¬ (a % 2 = 0 ∧ b % 2 = 0) := by
    rintro ⟨ha, hb⟩
    have h2 : 2 ∣ Nat.gcd a b := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha) (Nat.dvd_of_mod_eq_zero hb)
    rw [hcop] at h2
    omega
  have hlhs : (a ^ 4 + b ^ 4) % 8 = 1 ∨ (a ^ 4 + b ^ 4) % 8 = 2 := by
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb
    · exact (hnotboth ⟨ha, hb⟩).elim
    · have := even_fourth_mod_eight ha
      have := odd_fourth_mod_eight hb
      omega
    · have := odd_fourth_mod_eight ha
      have := even_fourth_mod_eight hb
      omega
    · have := odd_fourth_mod_eight ha
      have := odd_fourth_mod_eight hb
      omega
  have hrhs : (p * k ^ 2) % 8 = 0 ∨ (p * k ^ 2) % 8 = 4 ∨ (p * k ^ 2) % 8 = 5 := by
    rw [Nat.mul_mod, hp8]
    rcases sq_mod_eight k with hk | hk | hk <;> rw [hk] <;> decide
  omega

private lemma dvd_of_dvd_sq_add_sq {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    {x y : ℕ} (h : p ∣ x ^ 2 + y ^ 2) : p ∣ x ∧ p ∣ y := by
  have : Fact p.Prime := ⟨hp⟩
  have hz : ((x : ZMod p) ^ 2 + (y : ZMod p) ^ 2) = 0 := by
    have := (ZMod.natCast_eq_zero_iff (x ^ 2 + y ^ 2) p).mpr h
    simpa [Nat.cast_add, Nat.cast_pow] using this
  have hy0 : (y : ZMod p) = 0 := by
    by_contra hy
    have hsq : ((x : ZMod p) / (y : ZMod p)) ^ 2 = -1 := by
      rw [div_pow]
      have hy2 : (y : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 hy
      rw [div_eq_iff hy2]
      linear_combination hz
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one hsq hp4
  have hx0 : (x : ZMod p) = 0 := by
    rw [hy0, zero_pow (by decide : 2 ≠ 0), add_zero] at hz
    exact sq_eq_zero_iff.mp hz
  exact ⟨(ZMod.natCast_eq_zero_iff x p).mp hx0, (ZMod.natCast_eq_zero_iff y p).mp hy0⟩

private lemma dvd_of_dvd_sq_sub_two_sq {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3 ∨ p % 8 = 5)
    {x y : ℤ} (h : (p : ℤ) ∣ x ^ 2 - 2 * y ^ 2) : (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hz : ((x : ZMod p) ^ 2 - 2 * (y : ZMod p) ^ 2) = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 2 - 2 * y ^ 2) p).mpr h
    simpa [Int.cast_sub, Int.cast_mul, Int.cast_pow] using this
  have hy0 : (y : ZMod p) = 0 := by
    by_contra hy
    have hsq : IsSquare (2 : ZMod p) := by
      refine ⟨(x : ZMod p) / (y : ZMod p), ?_⟩
      have hy2 : (y : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 hy
      rw [← sq, div_pow, eq_div_iff hy2]
      linear_combination -hz
    have hmod := (ZMod.exists_sq_eq_two_iff hp2).mp hsq
    omega
  have hx0 : (x : ZMod p) = 0 := by
    rw [hy0, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at hz
    exact sq_eq_zero_iff.mp hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx0,
    (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy0⟩

private lemma dvd_of_dvd_sq_add_two_sq {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 5)
    {x y : ℕ} (h : p ∣ x ^ 2 + 2 * y ^ 2) : p ∣ x ∧ p ∣ y := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hz : ((x : ZMod p) ^ 2 + 2 * (y : ZMod p) ^ 2) = 0 := by
    have := (ZMod.natCast_eq_zero_iff (x ^ 2 + 2 * y ^ 2) p).mpr h
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using this
  have hy0 : (y : ZMod p) = 0 := by
    by_contra hy
    have hsq : IsSquare (-2 : ZMod p) := by
      refine ⟨(x : ZMod p) / (y : ZMod p), ?_⟩
      have hy2 : (y : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 hy
      rw [← sq, div_pow, eq_div_iff hy2]
      linear_combination -hz
    have hmod := (ZMod.exists_sq_eq_neg_two_iff hp2).mp hsq
    omega
  have hx0 : (x : ZMod p) = 0 := by
    rw [hy0, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hz
    exact sq_eq_zero_iff.mp hz
  exact ⟨(ZMod.natCast_eq_zero_iff x p).mp hx0, (ZMod.natCast_eq_zero_iff y p).mp hy0⟩

private lemma exists_sqfree_mul_sq (n : ℕ) (hn : 0 < n) :
    ∃ c z : ℕ, Squarefree c ∧ 0 < c ∧ 0 < z ∧ n = c * z ^ 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsf : Squarefree n
    · exact ⟨n, 1, hsf, hn, by decide, by ring⟩
    · simp only [Squarefree, not_forall] at hsf
      obtain ⟨k, hkk, hku⟩ := hsf
      have hk0 : k ≠ 0 := by
        rintro rfl
        simp only [mul_zero, zero_dvd_iff] at hkk
        omega
      have hk1 : k ≠ 1 := fun h1 => hku (h1 ▸ isUnit_one)
      have hk2 : 2 ≤ k := by omega
      obtain ⟨m, hm⟩ := hkk
      have hm0 : 0 < m := by
        by_contra h
        have : m = 0 := by omega
        subst this
        simp at hm
        omega
      have hmn : m < n := by
        have hk4 : 4 ≤ k * k := by nlinarith only [hk2]
        rw [hm]
        nlinarith only [hk4, hm0]
      obtain ⟨c, z, hcsf, hc0, hz0, hmeq⟩ := ih m hmn hm0
      refine ⟨c, k * z, hcsf, hc0, by positivity, ?_⟩
      rw [hm, hmeq]
      ring

private lemma coprime_mul_eq_sq {x y s : ℕ} (hcop : Nat.Coprime x y) (h : x * y = s ^ 2) :
    ∃ a b : ℕ, x = a ^ 2 ∧ y = b ^ 2 := by
  by_cases hx : x = 0
  · subst hx
    simp only [Nat.coprime_zero_left] at hcop
    exact ⟨0, 1, by simp, by simp [hcop]⟩
  by_cases hy : y = 0
  · subst hy
    simp only [Nat.coprime_zero_right] at hcop
    exact ⟨1, 0, by simp [hcop], by simp⟩
  obtain ⟨cx, a, hcxsf, hcx0, ha0, rfl⟩ := exists_sqfree_mul_sq x (Nat.pos_of_ne_zero hx)
  obtain ⟨cy, b, hcysf, hcy0, hb0, rfl⟩ := exists_sqfree_mul_sq y (Nat.pos_of_ne_zero hy)
  have hcopc : Nat.Coprime cx cy :=
    hcop.of_dvd (dvd_mul_right cx _) (dvd_mul_right cy _)
  have hab_dvd : a * b ∣ s := by
    rw [← Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)]
    exact ⟨cx * cy, by linarith⟩
  obtain ⟨t, ht⟩ := hab_dvd
  have hct : cx * cy = t ^ 2 := by
    have hmul : (a * b) ^ 2 * (cx * cy) = (a * b) ^ 2 * t ^ 2 := by
      calc (a * b) ^ 2 * (cx * cy) = cx * a ^ 2 * (cy * b ^ 2) := by ring
        _ = s ^ 2 := h
        _ = (a * b * t) ^ 2 := by rw [ht]
        _ = (a * b) ^ 2 * t ^ 2 := by ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
  have hcx1 : cx = 1 := by
    by_contra h1
    obtain ⟨q, hq, hqcx⟩ : ∃ q, q.Prime ∧ q ∣ cx := ⟨cx.minFac, Nat.minFac_prime h1, Nat.minFac_dvd cx⟩
    have hqt : q ∣ t := hq.dvd_of_dvd_pow (hct ▸ dvd_mul_of_dvd_left hqcx cy)
    have hq2 : q * q ∣ cx * cy := by
      rw [hct, ← sq]
      exact pow_dvd_pow_of_dvd hqt 2
    obtain ⟨cx', hcx'⟩ := hqcx
    have hq_ndvd_cx' : ¬ q ∣ cx' := by
      intro hdiv
      have : q * q ∣ cx := by rw [hcx']; exact mul_dvd_mul_left q hdiv
      exact hq.ne_one (Nat.isUnit_iff.mp (hcxsf q this))
    have hq_ndvd_cy : ¬ q ∣ cy := by
      intro hdiv
      have hqd : q ∣ Nat.gcd cx cy := Nat.dvd_gcd (hcx' ▸ dvd_mul_right q cx') hdiv
      rw [hcopc] at hqd
      exact hq.not_dvd_one hqd
    have hqmul : q ∣ cx' * cy := by
      have : q * q ∣ q * (cx' * cy) := by
        have heq : q * (cx' * cy) = cx * cy := by rw [hcx']; ring
        rw [heq]; exact hq2
      exact (Nat.mul_dvd_mul_iff_left hq.pos).mp this
    rcases hq.dvd_mul.mp hqmul with h1' | h2'
    · exact hq_ndvd_cx' h1'
    · exact hq_ndvd_cy h2'
  have hcy1 : cy = 1 := by
    rw [hcx1, one_mul] at hct
    have hcy_sq : t * t ∣ cy := ⟨1, by rw [hct, sq, mul_one]⟩
    have ht_unit : IsUnit t := hcysf t hcy_sq
    rw [Nat.isUnit_iff] at ht_unit
    rw [hct, ht_unit]
    norm_num
  exact ⟨a, b, by simp [hcx1], by simp [hcy1]⟩

private lemma coprime_mul_eq_prime_mul_sq {p x y s : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime x y) (h : x * y = p * s ^ 2) :
    (∃ a b : ℕ, x = p * a ^ 2 ∧ y = b ^ 2) ∨ (∃ a b : ℕ, x = a ^ 2 ∧ y = p * b ^ 2) := by
  have hp_dvd : p ∣ x * y := ⟨s ^ 2, h⟩
  rcases hp.dvd_mul.mp hp_dvd with hpx | hpy
  · left
    obtain ⟨x', rfl⟩ := hpx
    have hmul : x' * y = s ^ 2 := by
      have : p * (x' * y) = p * s ^ 2 := by linarith
      exact Nat.eq_of_mul_eq_mul_left hp.pos this
    have hcop' : Nat.Coprime x' y := hcop.of_dvd_left (dvd_mul_left x' p)
    obtain ⟨a, b, rfl, rfl⟩ := coprime_mul_eq_sq hcop' hmul
    exact ⟨a, b, rfl, rfl⟩
  · right
    obtain ⟨y', rfl⟩ := hpy
    have hmul : x * y' = s ^ 2 := by
      have : p * (x * y') = p * s ^ 2 := by linarith
      exact Nat.eq_of_mul_eq_mul_left hp.pos this
    have hcop' : Nat.Coprime x y' := hcop.of_dvd_right (dvd_mul_left y' p)
    obtain ⟨a, b, rfl, rfl⟩ := coprime_mul_eq_sq hcop' hmul
    exact ⟨a, b, rfl, rfl⟩

private lemma coprime_mul_eq_two_prime_mul_sq {p x y s : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime x y) (h : x * y = 2 * p * s ^ 2) :
    (∃ a b : ℕ, x = 2 * p * a ^ 2 ∧ y = b ^ 2) ∨
    (∃ a b : ℕ, x = 2 * a ^ 2 ∧ y = p * b ^ 2) ∨
    (∃ a b : ℕ, x = p * a ^ 2 ∧ y = 2 * b ^ 2) ∨
    (∃ a b : ℕ, x = a ^ 2 ∧ y = 2 * p * b ^ 2) := by
  have h2_dvd : 2 ∣ x * y := ⟨p * s ^ 2, by linarith⟩
  rcases Nat.prime_two.dvd_mul.mp h2_dvd with h2x | h2y
  · obtain ⟨x', rfl⟩ := h2x
    have hmul : x' * y = p * s ^ 2 := by linarith
    have hcop' : Nat.Coprime x' y := hcop.of_dvd_left (dvd_mul_left x' 2)
    rcases coprime_mul_eq_prime_mul_sq hp hcop' hmul with ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩
    · left; exact ⟨a, b, by ring, rfl⟩
    · right; left; exact ⟨a, b, rfl, rfl⟩
  · obtain ⟨y', rfl⟩ := h2y
    have hmul : x * y' = p * s ^ 2 := by linarith
    have hcop' : Nat.Coprime x y' := hcop.of_dvd_right (dvd_mul_left y' 2)
    rcases coprime_mul_eq_prime_mul_sq hp hcop' hmul with ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩
    · right; right; left; exact ⟨a, b, rfl, rfl⟩
    · right; right; right; exact ⟨a, b, rfl, by ring⟩

private lemma pyth_nat_split {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x ^ 2 + y ^ 2 = z ^ 2) (hcop : Nat.Coprime x y) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ n < m ∧ Nat.Coprime m n ∧
      (m % 2 = 0 ∧ n % 2 = 1 ∨ m % 2 = 1 ∧ n % 2 = 0) ∧
      z = m ^ 2 + n ^ 2 ∧
      ((x = m ^ 2 - n ^ 2 ∧ y = 2 * m * n) ∨ (y = m ^ 2 - n ^ 2 ∧ x = 2 * m * n)) := by
  have hpyth : PythagoreanTriple (x : ℤ) (y : ℤ) (z : ℤ) := by
    unfold PythagoreanTriple
    have : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = (z : ℤ) ^ 2 := by exact_mod_cast h
    nlinarith only [this]
  have hcopz : Int.gcd (x : ℤ) (y : ℤ) = 1 := by
    simpa [Int.gcd] using hcop
  have hpar := hpyth.even_odd_of_coprime hcopz
  rcases hpar with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩
  · have hpyth' : PythagoreanTriple (y : ℤ) (x : ℤ) (z : ℤ) := hpyth.symm
    have hcopz' : Int.gcd (y : ℤ) (x : ℤ) = 1 := by rw [Int.gcd_comm]; exact hcopz
    obtain ⟨m, n, hy_eq, hx_eq, hz_eq, hmn_cop, hmn_par, hm0⟩ :=
      hpyth'.coprime_classification' hcopz' hy2 (by exact_mod_cast hz)
    have hn0 : 0 ≤ n := by
      by_contra hneg
      have hneg' : n < 0 := by omega
      have hpos : (0 : ℤ) < (x : ℤ) := by exact_mod_cast hx
      have : 2 * m * n ≤ 0 := by nlinarith only [hm0, hneg']
      omega
    lift m to ℕ using hm0
    lift n to ℕ using hn0
    have hcopmn : Nat.Coprime m n := by simpa [Int.gcd] using hmn_cop
    have hm_pos : 0 < m := by
      by_contra hm0'
      have : m = 0 := by omega
      subst this
      simp at hx_eq
      omega
    have hn_pos : 0 < n := by
      by_contra hn0'
      have : n = 0 := by omega
      subst this
      simp at hx_eq
      omega
    have hnm : n < m := by
      have : (0 : ℤ) < (m : ℤ) ^ 2 - (n : ℤ) ^ 2 := by
        rw [← hy_eq]; exact_mod_cast hy
      nlinarith only [this]
    have hpar_nat : m % 2 = 0 ∧ n % 2 = 1 ∨ m % 2 = 1 ∧ n % 2 = 0 := by
      rcases hmn_par with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨by omega, by omega⟩
      · right; exact ⟨by omega, by omega⟩
    have hz_nat : z = m ^ 2 + n ^ 2 := by exact_mod_cast hz_eq
    have hx_nat : x = 2 * m * n := by exact_mod_cast hx_eq
    have hy_nat : y = m ^ 2 - n ^ 2 := by
      have hle : n ^ 2 ≤ m ^ 2 := by nlinarith only [hnm]
      zify [hle]
      exact hy_eq
    exact ⟨m, n, hm_pos, hn_pos, hnm, hcopmn, hpar_nat, hz_nat, Or.inr ⟨hy_nat, hx_nat⟩⟩
  · obtain ⟨m, n, hx_eq, hy_eq, hz_eq, hmn_cop, hmn_par, hm0⟩ :=
      hpyth.coprime_classification' hcopz hx2 (by exact_mod_cast hz)
    have hn0 : 0 ≤ n := by
      by_contra hneg
      have hneg' : n < 0 := by omega
      have hpos : (0 : ℤ) < (y : ℤ) := by exact_mod_cast hy
      have : 2 * m * n ≤ 0 := by nlinarith only [hm0, hneg']
      omega
    lift m to ℕ using hm0
    lift n to ℕ using hn0
    have hcopmn : Nat.Coprime m n := by simpa [Int.gcd] using hmn_cop
    have hm_pos : 0 < m := by
      by_contra hm0'
      have : m = 0 := by omega
      subst this
      simp at hy_eq
      omega
    have hn_pos : 0 < n := by
      by_contra hn0'
      have : n = 0 := by omega
      subst this
      simp at hy_eq
      omega
    have hnm : n < m := by
      have : (0 : ℤ) < (m : ℤ) ^ 2 - (n : ℤ) ^ 2 := by
        rw [← hx_eq]; exact_mod_cast hx
      nlinarith only [this]
    have hpar_nat : m % 2 = 0 ∧ n % 2 = 1 ∨ m % 2 = 1 ∧ n % 2 = 0 := by
      rcases hmn_par with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨by omega, by omega⟩
      · right; exact ⟨by omega, by omega⟩
    have hz_nat : z = m ^ 2 + n ^ 2 := by exact_mod_cast hz_eq
    have hy_nat : y = 2 * m * n := by exact_mod_cast hy_eq
    have hx_nat : x = m ^ 2 - n ^ 2 := by
      have hle : n ^ 2 ≤ m ^ 2 := by nlinarith only [hnm]
      zify [hle]
      exact hx_eq
    exact ⟨m, n, hm_pos, hn_pos, hnm, hcopmn, hpar_nat, hz_nat, Or.inl ⟨hx_nat, hy_nat⟩⟩

private lemma prime_dvd_two_of_sqfree_mul_sq {a b c t : ℕ}
    (ha : Squarefree a) (hb : Squarefree b) (hc : Squarefree c)
    (h : a * b * c = t ^ 2) {q : ℕ} (hq : q.Prime) :
    (¬ q ∣ a ∧ ¬ q ∣ b ∧ ¬ q ∣ c) ∨
    (q ∣ a ∧ q ∣ b ∧ ¬ q ∣ c) ∨
    (q ∣ a ∧ ¬ q ∣ b ∧ q ∣ c) ∨
    (¬ q ∣ a ∧ q ∣ b ∧ q ∣ c) := by
  have hnot1 : ∀ {x y z : ℕ}, Squarefree x → x * y * z = t ^ 2 → q ∣ x → ¬ q ∣ y → ¬ q ∣ z → False := by
    intro x y z hx hxyz hqx hqy hqz
    have hqt : q ∣ t := hq.dvd_of_dvd_pow (hxyz ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hqx y) z)
    have hq2 : q * q ∣ x * y * z := by
      rw [hxyz, ← sq]
      exact pow_dvd_pow_of_dvd hqt 2
    obtain ⟨x', rfl⟩ := hqx
    have hqx' : ¬ q ∣ x' := fun hd => hq.ne_one (Nat.isUnit_iff.mp (hx q (mul_dvd_mul_left q hd)))
    have hq_mul : q ∣ x' * y * z := by
      have : q * q ∣ q * (x' * y * z) := by
        have heq : q * (x' * y * z) = q * x' * y * z := by ring
        rw [heq]; exact hq2
      exact (Nat.mul_dvd_mul_iff_left hq.pos).mp this
    rcases hq.dvd_mul.mp hq_mul with h1 | h3
    · rcases hq.dvd_mul.mp h1 with h1' | h2
      · exact hqx' h1'
      · exact hqy h2
    · exact hqz h3
  by_cases hqa : q ∣ a <;> by_cases hqb : q ∣ b <;> by_cases hqc : q ∣ c
  · exfalso
    obtain ⟨a', rfl⟩ := hqa
    obtain ⟨b', rfl⟩ := hqb
    obtain ⟨c', rfl⟩ := hqc
    have hqa' : ¬ q ∣ a' := fun hd => hq.ne_one (Nat.isUnit_iff.mp (ha q (mul_dvd_mul_left q hd)))
    have hqb' : ¬ q ∣ b' := fun hd => hq.ne_one (Nat.isUnit_iff.mp (hb q (mul_dvd_mul_left q hd)))
    have hqc' : ¬ q ∣ c' := fun hd => hq.ne_one (Nat.isUnit_iff.mp (hc q (mul_dvd_mul_left q hd)))
    have hqt : q ∣ t := hq.dvd_of_dvd_pow (by
      rw [← h]
      exact ⟨q * q * a' * b' * c', by ring⟩)
    obtain ⟨t', rfl⟩ := hqt
    have hmul : q * (a' * b' * c') = t' ^ 2 := by
      have : q ^ 2 * (q * (a' * b' * c')) = q ^ 2 * t' ^ 2 := by
        calc q ^ 2 * (q * (a' * b' * c')) = q * a' * (q * b') * (q * c') := by ring
          _ = (q * t') ^ 2 := h
          _ = q ^ 2 * t' ^ 2 := by ring
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos 2) this
    have hqt' : q ∣ t' := hq.dvd_of_dvd_pow ⟨a' * b' * c', hmul.symm⟩
    have hq2 : q * q ∣ q * (a' * b' * c') := by
      rw [hmul, ← sq]
      exact pow_dvd_pow_of_dvd hqt' 2
    have hq_abc : q ∣ a' * b' * c' := (Nat.mul_dvd_mul_iff_left hq.pos).mp hq2
    rcases hq.dvd_mul.mp hq_abc with h1 | h3
    · rcases hq.dvd_mul.mp h1 with h1' | h2
      · exact hqa' h1'
      · exact hqb' h2
    · exact hqc' h3
  · exact Or.inr (Or.inl ⟨hqa, hqb, hqc⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hqa, hqb, hqc⟩))
  · exact (hnot1 ha h hqa hqb hqc).elim
  · exact Or.inr (Or.inr (Or.inr ⟨hqa, hqb, hqc⟩))
  · exact (hnot1 hb (by linarith) hqb hqa hqc).elim
  · exact (hnot1 hc (by linarith) hqc hqa hqb).elim
  · exact Or.inl ⟨hqa, hqb, hqc⟩

private lemma sqfree_dvd_of_prime_dvd {n m : ℕ} (hn : Squarefree n) (hm : 0 < m)
    (h : ∀ q, q.Prime → q ∣ n → q ∣ m) : n ∣ m := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst hn1; exact one_dvd m
    · obtain ⟨q, hq, hqn⟩ : ∃ q, q.Prime ∧ q ∣ n := ⟨n.minFac, Nat.minFac_prime hn1, Nat.minFac_dvd n⟩
      obtain ⟨n', rfl⟩ := hqn
      have hqn' : ¬ q ∣ n' := fun hd => hq.ne_one (Nat.isUnit_iff.mp (hn q (mul_dvd_mul_left q hd)))
      have hsf' : Squarefree n' := hn.of_mul_right
      have hqm : q ∣ m := h q hq (dvd_mul_right q n')
      obtain ⟨m', rfl⟩ := hqm
      have hm'0 : 0 < m' := by
        by_contra h0
        have : m' = 0 := by omega
        subst this
        simp at hm
      have hn'lt : n' < q * n' := by
        have hq2 : 2 ≤ q := hq.two_le
        have hn'0 : 0 < n' := Nat.pos_of_ne_zero hsf'.ne_zero
        nlinarith only [hq2, hn'0]
      have h' : ∀ r, r.Prime → r ∣ n' → r ∣ m' := by
        intro r hr hrn'
        have hrm : r ∣ q * m' := h r hr (dvd_mul_of_dvd_right hrn' q)
        rcases hr.dvd_mul.mp hrm with hrq | hrm'
        · have heq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp hrq
          subst heq
          exact (hqn' hrn').elim
        · exact hrm'
      exact mul_dvd_mul_left q (ih n' hn'lt hsf' hm'0 h')

private lemma dvd_two_cases {c : ℕ} (hc : c ∣ 2) : c = 1 ∨ c = 2 := by
  have hle : c ≤ 2 := Nat.le_of_dvd (by decide) hc
  have hpos : 0 < c := Nat.pos_of_dvd_of_pos hc (by decide)
  interval_cases c <;> simp

private lemma dvd_two_prime_cases {p c : ℕ} (hp : p.Prime) (hc : c ∣ 2 * p) :
    c = 1 ∨ c = 2 ∨ c = p ∨ c = 2 * p := by
  by_cases h2 : 2 ∣ c
  · obtain ⟨c', rfl⟩ := h2
    have hc'p : c' ∣ p := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hc
    rcases hp.eq_one_or_self_of_dvd c' hc'p with hc1 | hcp
    · right; left; rw [hc1]
    · right; right; right; rw [hcp]
  · have hcop : Nat.Coprime c 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
    have hcp : c ∣ p := hcop.dvd_of_dvd_mul_left hc
    rcases hp.eq_one_or_self_of_dvd c hcp with hc1 | hcp'
    · left; exact hc1
    · right; right; left; exact hcp'

private lemma eq_of_dvd_two_prime {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hc : c ∣ 2 * p) :
    (¬ 2 ∣ c → ¬ p ∣ c → c = 1) ∧
    (2 ∣ c → ¬ p ∣ c → c = 2) ∧
    (¬ 2 ∣ c → p ∣ c → c = p) ∧
    (2 ∣ c → p ∣ c → c = 2 * p) := by
  have h2np : ¬ 2 ∣ p := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  have hpn2 : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  rcases dvd_two_prime_cases hp hc with rfl | rfl | rfl | rfl
  · exact ⟨fun _ _ => rfl, fun h _ => by omega, fun _ h => (hp.not_dvd_one h).elim, fun h _ => by omega⟩
  · exact ⟨fun h _ => (h dvd_rfl).elim, fun _ _ => rfl, fun h _ => (h dvd_rfl).elim, fun _ h => (hpn2 h).elim⟩
  · exact ⟨fun _ h => (h dvd_rfl).elim, fun h _ => (h2np h).elim, fun _ _ => rfl, fun h _ => (h2np h).elim⟩
  · exact ⟨fun h _ => (h (dvd_mul_right 2 p)).elim, fun _ h => (h (dvd_mul_left p 2)).elim,
      fun h _ => (h (dvd_mul_right 2 p)).elim, fun _ _ => rfl⟩

private lemma odd_dvd_two_prime {p c : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hc : c ∣ 2 * p) (h2 : ¬ 2 ∣ c) : c % 4 = 1 := by
  have hcp : c ∣ p := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm.dvd_of_dvd_mul_left hc
  rcases hp.eq_one_or_self_of_dvd c hcp with hc1 | hcp'
  · rw [hc1]
  · rw [hcp']; exact hp4

private lemma even_dvd_two_prime {p c : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hc : c ∣ 2 * p) (h2 : 2 ∣ c) : ∃ c', c = 2 * c' ∧ c' % 4 = 1 := by
  obtain ⟨c', rfl⟩ := h2
  have hc'p : c' ∣ p := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hc
  rcases hp.eq_one_or_self_of_dvd c' hc'p with hc1 | hcp'
  · exact ⟨1, by rw [hc1], rfl⟩
  · exact ⟨p, by rw [hcp'], hp4⟩

private def HasSol (d u : ℕ) : Prop :=
  ∃ w a : ℕ, 0 < w ∧ d * w ^ 2 < u ∧ u * (u - d * w ^ 2) * (u + d * w ^ 2) = a ^ 2

private lemma coprime_of_minimal_sol {d u w a : ℕ} (hd : 0 < d)
    (ih : ∀ u' < u, ¬ HasSol d u')
    (hw : 0 < w) (hdu : d * w ^ 2 < u)
    (heq : u * (u - d * w ^ 2) * (u + d * w ^ 2) = a ^ 2) :
    Nat.Coprime u w := by
  by_contra hncop
  have hg : Nat.gcd u w ≠ 1 := hncop
  obtain ⟨q, hq, hqg⟩ : ∃ q, q.Prime ∧ q ∣ Nat.gcd u w :=
    ⟨(Nat.gcd u w).minFac, Nat.minFac_prime hg, Nat.minFac_dvd _⟩
  have hqu : q ∣ u := dvd_trans hqg (Nat.gcd_dvd_left u w)
  have hqw : q ∣ w := dvd_trans hqg (Nat.gcd_dvd_right u w)
  obtain ⟨u1, rfl⟩ := hqu
  obtain ⟨w1, rfl⟩ := hqw
  have hw1 : 0 < w1 := by
    by_contra h0
    have : w1 = 0 := by omega
    subst this
    simp at hw
  have hdu1 : d * q * w1 ^ 2 < u1 := by
    have : q * (d * q * w1 ^ 2) < q * u1 := by
      calc q * (d * q * w1 ^ 2) = d * (q * w1) ^ 2 := by ring
        _ < q * u1 := hdu
    exact Nat.lt_of_mul_lt_mul_left this
  have hsub1 : q * u1 - d * (q * w1) ^ 2 = q * (u1 - d * q * w1 ^ 2) := by
    have : d * (q * w1) ^ 2 = q * (d * q * w1 ^ 2) := by ring
    rw [this, ← Nat.mul_sub_left_distrib]
  have hadd1 : q * u1 + d * (q * w1) ^ 2 = q * (u1 + d * q * w1 ^ 2) := by ring
  have heq1 : q ^ 3 * (u1 * (u1 - d * q * w1 ^ 2) * (u1 + d * q * w1 ^ 2)) = a ^ 2 := by
    rw [hsub1, hadd1] at heq
    linarith
  have hqa : q ∣ a := hq.dvd_of_dvd_pow (n := 2) ⟨q ^ 2 * (u1 * (u1 - d * q * w1 ^ 2) * (u1 + d * q * w1 ^ 2)), by linarith⟩
  obtain ⟨a1, rfl⟩ := hqa
  have heq2 : q * (u1 * (u1 - d * q * w1 ^ 2) * (u1 + d * q * w1 ^ 2)) = a1 ^ 2 := by
    have : q ^ 2 * (q * (u1 * (u1 - d * q * w1 ^ 2) * (u1 + d * q * w1 ^ 2))) = q ^ 2 * a1 ^ 2 := by
      calc q ^ 2 * (q * (u1 * (u1 - d * q * w1 ^ 2) * (u1 + d * q * w1 ^ 2)))
          = q ^ 3 * (u1 * (u1 - d * q * w1 ^ 2) * (u1 + d * q * w1 ^ 2)) := by ring
        _ = (q * a1) ^ 2 := heq1
        _ = q ^ 2 * a1 ^ 2 := by ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos 2) this
  have hqa1 : q ∣ a1 := hq.dvd_of_dvd_pow (n := 2) ⟨u1 * (u1 - d * q * w1 ^ 2) * (u1 + d * q * w1 ^ 2), heq2.symm⟩
  have hq_prod : q ∣ u1 * (u1 - d * q * w1 ^ 2) * (u1 + d * q * w1 ^ 2) := by
    have hq2 : q * q ∣ q * (u1 * (u1 - d * q * w1 ^ 2) * (u1 + d * q * w1 ^ 2)) := by
      rw [heq2, ← sq]
      exact pow_dvd_pow_of_dvd hqa1 2
    exact (Nat.mul_dvd_mul_iff_left hq.pos).mp hq2
  have hqu1 : q ∣ u1 := by
    rcases hq.dvd_mul.mp hq_prod with h1 | h3
    · rcases hq.dvd_mul.mp h1 with h1' | h2
      · exact h1'
      · have hsum : u1 - d * q * w1 ^ 2 + d * q * w1 ^ 2 = u1 := by omega
        rw [← hsum]
        exact dvd_add h2 ⟨d * w1 ^ 2, by ring⟩
    · have hdq : q ∣ d * q * w1 ^ 2 := ⟨d * w1 ^ 2, by ring⟩
      exact (Nat.dvd_add_left hdq).mp h3
  obtain ⟨u2, rfl⟩ := hqu1
  have hdu2 : d * w1 ^ 2 < u2 := by
    have : q * (d * w1 ^ 2) < q * u2 := by
      calc q * (d * w1 ^ 2) = d * q * w1 ^ 2 := by ring
        _ < q * u2 := hdu1
    exact Nat.lt_of_mul_lt_mul_left this
  have hsub2 : q * u2 - d * q * w1 ^ 2 = q * (u2 - d * w1 ^ 2) := by
    have : d * q * w1 ^ 2 = q * (d * w1 ^ 2) := by ring
    rw [this, ← Nat.mul_sub_left_distrib]
  have hadd2 : q * u2 + d * q * w1 ^ 2 = q * (u2 + d * w1 ^ 2) := by ring
  obtain ⟨a2, rfl⟩ := hqa1
  have heq3 : q ^ 2 * (u2 * (u2 - d * w1 ^ 2) * (u2 + d * w1 ^ 2)) = a2 ^ 2 := by
    rw [hsub2, hadd2] at heq2
    have : q ^ 2 * (q ^ 2 * (u2 * (u2 - d * w1 ^ 2) * (u2 + d * w1 ^ 2))) = q ^ 2 * a2 ^ 2 := by
      linarith
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos 2) this
  have hqa2 : q ∣ a2 := hq.dvd_of_dvd_pow (n := 2) ⟨q * (u2 * (u2 - d * w1 ^ 2) * (u2 + d * w1 ^ 2)), by linarith⟩
  obtain ⟨a3, rfl⟩ := hqa2
  have heq4 : u2 * (u2 - d * w1 ^ 2) * (u2 + d * w1 ^ 2) = a3 ^ 2 := by
    have : q ^ 2 * (u2 * (u2 - d * w1 ^ 2) * (u2 + d * w1 ^ 2)) = q ^ 2 * a3 ^ 2 := by
      calc q ^ 2 * (u2 * (u2 - d * w1 ^ 2) * (u2 + d * w1 ^ 2)) = (q * a3) ^ 2 := heq3
        _ = q ^ 2 * a3 ^ 2 := by ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos 2) this
  have hu2_lt : u2 < q * (q * u2) := by
    have hq2 : 2 ≤ q := hq.two_le
    have hu2_pos : 0 < u2 := by
      have : 0 < d * w1 ^ 2 := by positivity
      omega
    have hq4 : 4 ≤ q * q := by nlinarith only [hq2]
    nlinarith only [hq4, hu2_pos]
  exact ih u2 hu2_lt ⟨w1, a3, hw1, hdu2, heq4⟩

private lemma sol_factor_sqfree {d u w a : ℕ} (hd : 0 < d) (hw : 0 < w)
    (hdu : d * w ^ 2 < u) (hcop : Nat.Coprime u w)
    (heq : u * (u - d * w ^ 2) * (u + d * w ^ 2) = a ^ 2) :
    ∃ c0 c1 c2 z0 z1 z2 t : ℕ,
      Squarefree c0 ∧ Squarefree c1 ∧ Squarefree c2 ∧
      0 < c0 ∧ 0 < c1 ∧ 0 < c2 ∧ 0 < z0 ∧ 0 < z1 ∧ 0 < z2 ∧
      u = c0 * z0 ^ 2 ∧
      u - d * w ^ 2 = c1 * z1 ^ 2 ∧
      u + d * w ^ 2 = c2 * z2 ^ 2 ∧
      c0 * c1 * c2 = t ^ 2 ∧
      c0 ∣ d ∧ c1 ∣ 2 * d ∧ c2 ∣ 2 * d := by
  have hu0 : 0 < u := by
    have : 0 < d * w ^ 2 := by positivity
    omega
  have hsub0 : 0 < u - d * w ^ 2 := by omega
  have hadd0 : 0 < u + d * w ^ 2 := by omega
  obtain ⟨c0, z0, hsf0, hc0, hz0, hu_eq⟩ := exists_sqfree_mul_sq u hu0
  obtain ⟨c1, z1, hsf1, hc1, hz1, hsub_eq⟩ := exists_sqfree_mul_sq (u - d * w ^ 2) hsub0
  obtain ⟨c2, z2, hsf2, hc2, hz2, hadd_eq⟩ := exists_sqfree_mul_sq (u + d * w ^ 2) hadd0
  have hz_dvd : z0 * z1 * z2 ∣ a := by
    rw [← Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)]
    refine ⟨c0 * c1 * c2, ?_⟩
    rw [← heq, hsub_eq, hadd_eq, hu_eq]
    ring
  obtain ⟨t, ht⟩ := hz_dvd
  have hct : c0 * c1 * c2 = t ^ 2 := by
    have : (z0 * z1 * z2) ^ 2 * (c0 * c1 * c2) = (z0 * z1 * z2) ^ 2 * t ^ 2 := by
      calc (z0 * z1 * z2) ^ 2 * (c0 * c1 * c2)
          = c0 * z0 ^ 2 * (c1 * z1 ^ 2) * (c2 * z2 ^ 2) := by ring
        _ = u * (u - d * w ^ 2) * (u + d * w ^ 2) := by rw [← hu_eq, ← hsub_eq, ← hadd_eq]
        _ = a ^ 2 := heq
        _ = (z0 * z1 * z2 * t) ^ 2 := by rw [ht]
        _ = (z0 * z1 * z2) ^ 2 * t ^ 2 := by ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  have hq_u_sub : ∀ q, q.Prime → q ∣ u → q ∣ u - d * w ^ 2 → q ∣ d := by
    intro q hq hqu hqs
    have hqdw : q ∣ d * w ^ 2 := by
      have : u - d * w ^ 2 + d * w ^ 2 = u := by omega
      exact (Nat.dvd_add_right hqs).mp (this.symm ▸ hqu)
    have hqnw : ¬ q ∣ w := by
      intro hqw
      have hqd : q ∣ Nat.gcd u w := Nat.dvd_gcd hqu hqw
      rw [hcop] at hqd
      exact hq.not_dvd_one hqd
    rcases hq.dvd_mul.mp hqdw with hqd | hqw2
    · exact hqd
    · exact (hqnw (hq.dvd_of_dvd_pow hqw2)).elim
  have hq_u_add : ∀ q, q.Prime → q ∣ u → q ∣ u + d * w ^ 2 → q ∣ d := by
    intro q hq hqu hqa
    have hqdw : q ∣ d * w ^ 2 := (Nat.dvd_add_right hqu).mp hqa
    have hqnw : ¬ q ∣ w := by
      intro hqw
      have hqd : q ∣ Nat.gcd u w := Nat.dvd_gcd hqu hqw
      rw [hcop] at hqd
      exact hq.not_dvd_one hqd
    rcases hq.dvd_mul.mp hqdw with hqd | hqw2
    · exact hqd
    · exact (hqnw (hq.dvd_of_dvd_pow hqw2)).elim
  have hq_sub_add : ∀ q, q.Prime → q ∣ u - d * w ^ 2 → q ∣ u + d * w ^ 2 → q ∣ 2 * d := by
    intro q hq hqs hqa
    have hq2u : q ∣ 2 * u := by
      have : (u - d * w ^ 2) + (u + d * w ^ 2) = 2 * u := by omega
      rw [← this]
      exact dvd_add hqs hqa
    have hq2dw : q ∣ 2 * d * w ^ 2 := by
      have h2dw : 2 * d * w ^ 2 = 2 * (d * w ^ 2) := by ring
      have : (u - d * w ^ 2) + 2 * d * w ^ 2 = u + d * w ^ 2 := by omega
      exact (Nat.dvd_add_right hqs).mp (this.symm ▸ hqa)
    by_cases hqw : q ∣ w
    · rcases hq.dvd_mul.mp hq2u with hq2 | hqu
      · exact dvd_mul_of_dvd_left hq2 d
      · have hqd : q ∣ Nat.gcd u w := Nat.dvd_gcd hqu hqw
        rw [hcop] at hqd
        exact (hq.not_dvd_one hqd).elim
    · rcases hq.dvd_mul.mp hq2dw with hq2d | hqw2
      · exact hq2d
      · exact (hqw (hq.dvd_of_dvd_pow hqw2)).elim
  have hc0_dvd : c0 ∣ d := sqfree_dvd_of_prime_dvd hsf0 hd fun q hq hqc0 => by
    have hqu : q ∣ u := hu_eq ▸ dvd_mul_of_dvd_left hqc0 _
    rcases prime_dvd_two_of_sqfree_mul_sq hsf0 hsf1 hsf2 hct hq with
      ⟨hn, _, _⟩ | ⟨_, hqc1, _⟩ | ⟨_, _, hqc2⟩ | ⟨hn, _, _⟩
    · exact (hn hqc0).elim
    · exact hq_u_sub q hq hqu (hsub_eq ▸ dvd_mul_of_dvd_left hqc1 _)
    · exact hq_u_add q hq hqu (hadd_eq ▸ dvd_mul_of_dvd_left hqc2 _)
    · exact (hn hqc0).elim
  have hc1_dvd : c1 ∣ 2 * d := sqfree_dvd_of_prime_dvd hsf1 (by positivity) fun q hq hqc1 => by
    have hqs : q ∣ u - d * w ^ 2 := hsub_eq ▸ dvd_mul_of_dvd_left hqc1 _
    rcases prime_dvd_two_of_sqfree_mul_sq hsf0 hsf1 hsf2 hct hq with
      ⟨_, hn, _⟩ | ⟨hqc0, _, _⟩ | ⟨_, hn, _⟩ | ⟨_, _, hqc2⟩
    · exact (hn hqc1).elim
    · exact dvd_mul_of_dvd_right (hq_u_sub q hq (hu_eq ▸ dvd_mul_of_dvd_left hqc0 _) hqs) 2
    · exact (hn hqc1).elim
    · exact hq_sub_add q hq hqs (hadd_eq ▸ dvd_mul_of_dvd_left hqc2 _)
  have hc2_dvd : c2 ∣ 2 * d := sqfree_dvd_of_prime_dvd hsf2 (by positivity) fun q hq hqc2 => by
    have hqa : q ∣ u + d * w ^ 2 := hadd_eq ▸ dvd_mul_of_dvd_left hqc2 _
    rcases prime_dvd_two_of_sqfree_mul_sq hsf0 hsf1 hsf2 hct hq with
      ⟨_, _, hn⟩ | ⟨_, _, hn⟩ | ⟨hqc0, _, _⟩ | ⟨_, hqc1, _⟩
    · exact (hn hqc2).elim
    · exact (hn hqc2).elim
    · exact dvd_mul_of_dvd_right (hq_u_add q hq (hu_eq ▸ dvd_mul_of_dvd_left hqc0 _) hqa) 2
    · exact hq_sub_add q hq (hsub_eq ▸ dvd_mul_of_dvd_left hqc1 _) hqa
  exact ⟨c0, c1, c2, z0, z1, z2, t, hsf0, hsf1, hsf2, hc0, hc1, hc2, hz0, hz1, hz2,
    hu_eq, hsub_eq, hadd_eq, hct, hc0_dvd, hc1_dvd, hc2_dvd⟩

private lemma no_sol_one : ∀ u, ¬ HasSol 1 u := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    rintro ⟨w, a, hw, hdu, heq⟩
    have hcop := coprime_of_minimal_sol (by decide) ih hw hdu heq
    obtain ⟨c0, c1, c2, z0, z1, z2, t, _, _, _, _, _, _, hz0, hz1, hz2,
      hu_eq, hsub_eq, hadd_eq, hct, hc0_dvd, hc1_dvd, hc2_dvd⟩ :=
      sol_factor_sqfree (by decide) hw hdu hcop heq
    have hc0_eq : c0 = 1 := Nat.dvd_one.mp hc0_dvd
    subst hc0_eq
    simp only [one_mul] at hu_eq hsub_eq hadd_eq hct hdu
    have h1eq : z0 ^ 2 - w ^ 2 = c1 * z1 ^ 2 := hu_eq ▸ hsub_eq
    have h2eq : z0 ^ 2 + w ^ 2 = c2 * z2 ^ 2 := hu_eq ▸ hadd_eq
    rcases dvd_two_cases (by simpa using hc1_dvd) with rfl | rfl <;>
      rcases dvd_two_cases (by simpa using hc2_dvd) with rfl | rfl
    · -- (1, 1, 1)
      simp only [one_mul] at h1eq h2eq
      have h1add : z1 ^ 2 + w ^ 2 = z0 ^ 2 := by
        have : w ^ 2 < z0 ^ 2 := hu_eq ▸ hdu
        omega
      have hcop_zw : Nat.Coprime z0 w := (hu_eq ▸ hcop).of_dvd_left (dvd_pow_self z0 (by decide))
      have hw_even : w % 2 = 0 := by
        by_contra hwo
        have hw1 : w % 2 = 1 := by omega
        have := odd_sq_mod_four hw1
        rcases Nat.mod_two_eq_zero_or_one z0 with h0 | h1
        · have := even_sq_mod_four h0
          rcases sq_mod_four z1 with hz1m | hz1m <;> omega
        · have := odd_sq_mod_four h1
          rcases sq_mod_four z2 with hz2m | hz2m <;> omega
      obtain ⟨w1, rfl⟩ := Nat.dvd_of_mod_eq_zero hw_even
      have hw1_pos : 0 < w1 := by omega
      have hz0_odd : z0 % 2 = 1 := by
        by_contra h0
        have hz0e : z0 % 2 = 0 := by omega
        have h2 : 2 ∣ Nat.gcd z0 (2 * w1) :=
          Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hz0e) (dvd_mul_right 2 w1)
        rw [hcop_zw] at h2
        omega
      have h4w : (2 * w1) ^ 2 = 4 * w1 ^ 2 := by ring
      have hz1_odd : z1 % 2 = 1 := by
        have := odd_sq_mod_four hz0_odd
        rcases Nat.mod_two_eq_zero_or_one z1 with h0 | h1
        · have := even_sq_mod_four h0; omega
        · exact h1
      have hz2_odd : z2 % 2 = 1 := by
        have := odd_sq_mod_four hz0_odd
        rcases Nat.mod_two_eq_zero_or_one z2 with h0 | h1
        · have := even_sq_mod_four h0; omega
        · exact h1
      have hz1_lt_z2 : z1 < z2 := by
        have hsq : z1 ^ 2 < z2 ^ 2 := by
          have : 0 < (2 * w1) ^ 2 := by positivity
          omega
        nlinarith only [hsq]
      let X := (z2 + z1) / 2
      let Y := (z2 - z1) / 2
      have hX_pos : 0 < X := by omega
      have hY_pos : 0 < Y := by omega
      have hsum_z : z1 ^ 2 + z2 ^ 2 = 2 * z0 ^ 2 := by omega
      have hdiff_z : z2 ^ 2 - z1 ^ 2 = 2 * (2 * w1) ^ 2 := by omega
      obtain ⟨hXY_sq, hXY_mul2⟩ := half_sum_diff_identities hz1_odd hz2_odd hz1_lt_z2 hsum_z hdiff_z
      have hXY_mul : X * Y = 2 * w1 ^ 2 := by
        change 2 * (X * Y) = (2 * w1) ^ 2 at hXY_mul2
        linarith
      have hcop_XY : Nat.Coprime X Y := by
        by_contra hnc
        obtain ⟨q, hq, hqg⟩ : ∃ q, q.Prime ∧ q ∣ Nat.gcd X Y :=
          ⟨(Nat.gcd X Y).minFac, Nat.minFac_prime hnc, Nat.minFac_dvd _⟩
        have hqX : q ∣ X := dvd_trans hqg (Nat.gcd_dvd_left X Y)
        have hqY : q ∣ Y := dvd_trans hqg (Nat.gcd_dvd_right X Y)
        have hqz0 : q ∣ z0 := hq.dvd_of_dvd_pow (hXY_sq ▸ dvd_add (dvd_pow hqX (by decide)) (dvd_pow hqY (by decide)))
        have hq2 : q ≠ 2 := by
          rintro rfl
          have : 2 ∣ z0 := hqz0
          omega
        have hqw1 : q ∣ w1 := by
          have hqmul : q ∣ 2 * w1 ^ 2 := hXY_mul ▸ dvd_mul_of_dvd_left hqX Y
          rcases hq.dvd_mul.mp hqmul with hq2' | hqw1'
          · exact (hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2')).elim
          · exact hq.dvd_of_dvd_pow hqw1'
        have hqd : q ∣ Nat.gcd z0 (2 * w1) := Nat.dvd_gcd hqz0 (dvd_mul_of_dvd_right hqw1 2)
        rw [hcop_zw] at hqd
        exact hq.not_dvd_one hqd
      obtain ⟨m, n, hm0, hn0, hnm, hcop_mn, _, hz0_mn, hlegs⟩ :=
        pyth_nat_split hX_pos hY_pos hz0 hXY_sq hcop_XY
      have hprod : (m ^ 2 - n ^ 2) * (m * n) = w1 ^ 2 := by
        rcases hlegs with ⟨hXeq, hYeq⟩ | ⟨hYeq, hXeq⟩
        · have : 2 * ((m ^ 2 - n ^ 2) * (m * n)) = 2 * w1 ^ 2 := by
            calc 2 * ((m ^ 2 - n ^ 2) * (m * n)) = (m ^ 2 - n ^ 2) * (2 * m * n) := by ring
              _ = X * Y := by rw [← hXeq, ← hYeq]
              _ = 2 * w1 ^ 2 := hXY_mul
          omega
        · have : 2 * ((m ^ 2 - n ^ 2) * (m * n)) = 2 * w1 ^ 2 := by
            calc 2 * ((m ^ 2 - n ^ 2) * (m * n)) = (m ^ 2 - n ^ 2) * (2 * m * n) := by ring
              _ = Y * X := by rw [← hYeq, ← hXeq]
              _ = X * Y := by ring
              _ = 2 * w1 ^ 2 := hXY_mul
          omega
      have hcop_leg : Nat.Coprime (m ^ 2 - n ^ 2) (m * n) := by
        rcases hlegs with ⟨hXeq, hYeq⟩ | ⟨hYeq, hXeq⟩
        · rw [← hXeq]
          exact hcop_XY.of_dvd_right ⟨2, by linarith⟩
        · rw [← hYeq]
          exact hcop_XY.symm.of_dvd_right ⟨2, by linarith⟩
      obtain ⟨r, s, hr_eq, hs_eq⟩ := coprime_mul_eq_sq hcop_leg hprod
      obtain ⟨t1, t2, rfl, rfl⟩ := coprime_mul_eq_sq hcop_mn hs_eq
      have ht2_pos : 0 < t2 := by nlinarith only [hn0]
      have hnew_lt : t1 ^ 2 < u := by
        rw [hu_eq, hz0_mn]
        have : t1 ^ 2 < (t1 ^ 2) ^ 2 + (t2 ^ 2) ^ 2 := by nlinarith only [hm0, hn0]
        nlinarith only [this, hz0]
      have hnew_eq : t1 ^ 2 * (t1 ^ 2 - 1 * t2 ^ 2) * (t1 ^ 2 + 1 * t2 ^ 2) = (t1 * r) ^ 2 := by
        have hle : t2 ^ 2 ≤ t1 ^ 2 := le_of_lt hnm
        have hle2 : (t2 ^ 2) ^ 2 ≤ (t1 ^ 2) ^ 2 := by nlinarith only [hle]
        have hsub : (t1 ^ 2 - t2 ^ 2) * (t1 ^ 2 + t2 ^ 2) = (t1 ^ 2) ^ 2 - (t2 ^ 2) ^ 2 := by
          zify [hle, hle2]; ring
        simp only [one_mul]
        calc t1 ^ 2 * (t1 ^ 2 - t2 ^ 2) * (t1 ^ 2 + t2 ^ 2)
            = t1 ^ 2 * ((t1 ^ 2 - t2 ^ 2) * (t1 ^ 2 + t2 ^ 2)) := by ring
          _ = t1 ^ 2 * ((t1 ^ 2) ^ 2 - (t2 ^ 2) ^ 2) := by rw [hsub]
          _ = t1 ^ 2 * r ^ 2 := by rw [hr_eq]
          _ = (t1 * r) ^ 2 := by ring
      exact ih (t1 ^ 2) hnew_lt ⟨t2, t1 * r, ht2_pos, by omega, hnew_eq⟩
    · -- (1, 1, 2): 2 = t^2 impossible
      have h2t : 2 ∣ t := Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨1, by linarith⟩
      obtain ⟨k, rfl⟩ := h2t
      have : 4 * k ^ 2 = 2 := by linarith
      omega
    · -- (1, 2, 1): 2 = t^2 impossible
      have h2t : 2 ∣ t := Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨1, by linarith⟩
      obtain ⟨k, rfl⟩ := h2t
      have : 4 * k ^ 2 = 2 := by linarith
      omega
    · -- (1, 2, 2)
      have h1add : 2 * z1 ^ 2 + w ^ 2 = z0 ^ 2 := by
        have : w ^ 2 < z0 ^ 2 := hu_eq ▸ hdu
        omega
      have hz2_lt : z2 ^ 2 < u := by
        rw [hu_eq]
        have : w ^ 2 < z0 ^ 2 := hu_eq ▸ hdu
        omega
      have hadd : z2 ^ 2 + z1 ^ 2 = z0 ^ 2 := by omega
      have hsub : z2 ^ 2 - z1 ^ 2 = w ^ 2 := by omega
      have hlt : 1 * z1 ^ 2 < z2 ^ 2 := by
        have : 0 < w ^ 2 := by positivity
        omega
      have hnew_eq : z2 ^ 2 * (z2 ^ 2 - 1 * z1 ^ 2) * (z2 ^ 2 + 1 * z1 ^ 2) = (z2 * w * z0) ^ 2 := by
        simp only [one_mul]
        rw [hsub, hadd]
        ring
      exact ih (z2 ^ 2) hz2_lt ⟨z1, z2 * w * z0, hz1, hlt, hnew_eq⟩

private lemma no_sol_two : ∀ u, ¬ HasSol 2 u := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    rintro ⟨w, a, hw, hdu, heq⟩
    have hcop := coprime_of_minimal_sol (by decide) ih hw hdu heq
    obtain ⟨c0, c1, c2, z0, z1, z2, t, _, hsf1, hsf2, _, _, _, hz0, hz1, hz2,
      hu_eq, hsub_eq, hadd_eq, hct, hc0_dvd, hc1_dvd, hc2_dvd⟩ :=
      sol_factor_sqfree (by decide) hw hdu hcop heq
    have hc1_dvd2 : c1 ∣ 2 := sqfree_dvd_of_prime_dvd hsf1 (by decide) fun q hq hqc1 => by
      have : q ∣ 2 * 2 := dvd_trans hqc1 hc1_dvd
      rcases hq.dvd_mul.mp this with h | h <;> exact h
    have hc2_dvd2 : c2 ∣ 2 := sqfree_dvd_of_prime_dvd hsf2 (by decide) fun q hq hqc2 => by
      have : q ∣ 2 * 2 := dvd_trans hqc2 hc2_dvd
      rcases hq.dvd_mul.mp this with h | h <;> exact h
    have h1eq : c0 * z0 ^ 2 - 2 * w ^ 2 = c1 * z1 ^ 2 := hu_eq ▸ hsub_eq
    have h2eq : c0 * z0 ^ 2 + 2 * w ^ 2 = c2 * z2 ^ 2 := hu_eq ▸ hadd_eq
    have hcop_zw : Nat.Coprime z0 w :=
      (hu_eq ▸ hcop).of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self z0 (by decide)) c0)
    rcases dvd_two_cases hc0_dvd with rfl | rfl <;>
      rcases dvd_two_cases hc1_dvd2 with rfl | rfl <;>
      rcases dvd_two_cases hc2_dvd2 with rfl | rfl
    · -- (1, 1, 1)
      simp only [one_mul] at h1eq h2eq hu_eq
      have h1add : z1 ^ 2 + 2 * w ^ 2 = z0 ^ 2 := by
        have : 2 * w ^ 2 < z0 ^ 2 := hu_eq ▸ hdu
        omega
      have hz0_odd : z0 % 2 = 1 := by
        by_contra h0
        have hz0e : z0 % 2 = 0 := by omega
        have hw_odd : w % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one w with hw0 | hw1
          · have h2 : 2 ∣ Nat.gcd z0 w :=
              Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hz0e) (Nat.dvd_of_mod_eq_zero hw0)
            rw [hcop_zw] at h2; omega
          · exact hw1
        have := even_sq_mod_four hz0e
        have := odd_sq_mod_four hw_odd
        rcases sq_mod_four z1 with hz1m | hz1m <;> omega
      have hz1_odd : z1 % 2 = 1 := by
        have := odd_sq_mod_four hz0_odd
        rcases Nat.mod_two_eq_zero_or_one z1 with h0 | h1
        · have := even_sq_mod_four h0; omega
        · exact h1
      have hz2_odd : z2 % 2 = 1 := by
        have := odd_sq_mod_four hz0_odd
        rcases Nat.mod_two_eq_zero_or_one z2 with h0 | h1
        · have := even_sq_mod_four h0; omega
        · exact h1
      have hz1_lt : z1 < z2 := by
        have hsq : z1 ^ 2 < z2 ^ 2 := by
          have : 0 < w ^ 2 := by positivity
          omega
        nlinarith only [hsq]
      let X := (z2 + z1) / 2
      let Y := (z2 - z1) / 2
      have hsum_z : z1 ^ 2 + z2 ^ 2 = 2 * z0 ^ 2 := by omega
      have hdiff_z : z2 ^ 2 - z1 ^ 2 = 2 * (2 * w ^ 2) := by omega
      obtain ⟨hXY_sq, hXY_mul2⟩ := half_sum_diff_identities hz1_odd hz2_odd hz1_lt hsum_z hdiff_z
      have hXY_mul : X * Y = w ^ 2 := by
        change 2 * (X * Y) = 2 * w ^ 2 at hXY_mul2
        omega
      have hcop_XY : Nat.Coprime X Y := by
        by_contra hnc
        obtain ⟨q, hq, hqg⟩ : ∃ q, q.Prime ∧ q ∣ Nat.gcd X Y :=
          ⟨(Nat.gcd X Y).minFac, Nat.minFac_prime hnc, Nat.minFac_dvd _⟩
        have hqX : q ∣ X := dvd_trans hqg (Nat.gcd_dvd_left X Y)
        have hqY : q ∣ Y := dvd_trans hqg (Nat.gcd_dvd_right X Y)
        have hqz0 : q ∣ z0 := hq.dvd_of_dvd_pow (hXY_sq ▸ dvd_add (dvd_pow hqX (by decide)) (dvd_pow hqY (by decide)))
        have hqw : q ∣ w := hq.dvd_of_dvd_pow (hXY_mul ▸ dvd_mul_of_dvd_left hqX Y)
        have hqd : q ∣ Nat.gcd z0 w := Nat.dvd_gcd hqz0 hqw
        rw [hcop_zw] at hqd
        exact hq.not_dvd_one hqd
      obtain ⟨r, s, hr_eq, hs_eq⟩ := coprime_mul_eq_sq hcop_XY hXY_mul
      have hr0 : (r : ℤ) ≠ 0 := by
        have hpos : 0 < X := by omega
        have : 0 < r := by nlinarith only [hr_eq, hpos]
        omega
      have hs0 : (s : ℤ) ≠ 0 := by
        have hpos : 0 < Y := by omega
        have : 0 < s := by nlinarith only [hs_eq, hpos]
        omega
      exact not_fermat_42 (c := (z0 : ℤ)) hr0 hs0 (by
        have hnat : r ^ 4 + s ^ 4 = z0 ^ 2 := by
          calc r ^ 4 + s ^ 4 = (r ^ 2) ^ 2 + (s ^ 2) ^ 2 := by ring
            _ = X ^ 2 + Y ^ 2 := by rw [← hr_eq, ← hs_eq]
            _ = z0 ^ 2 := hXY_sq
        exact_mod_cast hnat)
    · -- (1, 1, 2): t^2 = 2
      have h2t : 2 ∣ t := Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨1, by linarith⟩
      obtain ⟨k, rfl⟩ := h2t
      have : 4 * k ^ 2 = 2 := by linarith
      omega
    · -- (1, 2, 1): t^2 = 2
      have h2t : 2 ∣ t := Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨1, by linarith⟩
      obtain ⟨k, rfl⟩ := h2t
      have : 4 * k ^ 2 = 2 := by linarith
      omega
    · -- (1, 2, 2)
      simp only [one_mul] at h1eq h2eq hu_eq
      have h1add : 2 * z1 ^ 2 + 2 * w ^ 2 = z0 ^ 2 := by
        have : 2 * w ^ 2 < z0 ^ 2 := hu_eq ▸ hdu
        omega
      have hz0_even : z0 % 2 = 0 := by
        have h2 : 2 ∣ z0 ^ 2 := ⟨z1 ^ 2 + w ^ 2, by omega⟩
        have := Nat.prime_two.dvd_of_dvd_pow h2
        omega
      have hw_odd : w % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one w with hw0 | hw1
        · have h2 : 2 ∣ Nat.gcd z0 w :=
            Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hz0_even) (Nat.dvd_of_mod_eq_zero hw0)
          rw [hcop_zw] at h2; omega
        · exact hw1
      have hsum : z1 ^ 2 + z2 ^ 2 = z0 ^ 2 := by omega
      have hz0m := even_sq_mod_four hz0_even
      have hwm := odd_sq_mod_four hw_odd
      have hz1_odd : z1 % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one z1 with h0 | h1
        · have := even_sq_mod_four h0; omega
        · exact h1
      have hz2_odd : z2 % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one z2 with h0 | h1
        · have := even_sq_mod_four h0
          have := odd_sq_mod_four hz1_odd
          omega
        · exact h1
      have := odd_sq_mod_four hz1_odd
      have := odd_sq_mod_four hz2_odd
      omega
    · -- (2, 1, 1): t^2 = 2
      have h2t : 2 ∣ t := Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨1, by linarith⟩
      obtain ⟨k, rfl⟩ := h2t
      have : 4 * k ^ 2 = 2 := by linarith
      omega
    · -- (2, 1, 2)
      simp only [one_mul] at h1eq h2eq
      have h1add : z1 ^ 2 + 2 * w ^ 2 = 2 * z0 ^ 2 := by
        have : 2 * w ^ 2 < 2 * z0 ^ 2 := hu_eq ▸ hdu
        omega
      have hw_odd : w % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one w with hw0 | hw1
        · have h2 : 2 ∣ Nat.gcd u w :=
            Nat.dvd_gcd (hu_eq ▸ dvd_mul_right 2 _) (Nat.dvd_of_mod_eq_zero hw0)
          rw [hcop] at h2; omega
        · exact hw1
      have hz1_even : z1 % 2 = 0 := by
        have h2 : 2 ∣ z1 ^ 2 := ⟨z0 ^ 2 - w ^ 2, by omega⟩
        have := Nat.prime_two.dvd_of_dvd_pow h2
        omega
      have hz1m := even_sq_mod_four hz1_even
      have hwm := odd_sq_mod_four hw_odd
      have hz0_odd : z0 % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one z0 with h0 | h1
        · have := even_sq_mod_four h0; omega
        · exact h1
      have hz0m := odd_sq_mod_four hz0_odd
      have hadd : z0 ^ 2 + w ^ 2 = z2 ^ 2 := by omega
      rcases sq_mod_four z2 with hz2m | hz2m <;> omega
    · -- (2, 2, 1)
      simp only [one_mul] at h1eq h2eq
      have h1add : 2 * z1 ^ 2 + 2 * w ^ 2 = 2 * z0 ^ 2 := by
        have : 2 * w ^ 2 < 2 * z0 ^ 2 := hu_eq ▸ hdu
        omega
      have hw_odd : w % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one w with hw0 | hw1
        · have h2 : 2 ∣ Nat.gcd u w :=
            Nat.dvd_gcd (hu_eq ▸ dvd_mul_right 2 _) (Nat.dvd_of_mod_eq_zero hw0)
          rw [hcop] at h2; omega
        · exact hw1
      have h2z2 : 2 ∣ z2 := Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨z0 ^ 2 + w ^ 2, by omega⟩
      obtain ⟨k, rfl⟩ := h2z2
      have hsub : z0 ^ 2 - w ^ 2 = z1 ^ 2 := by omega
      have hadd : w ^ 2 + z0 ^ 2 = 2 * k ^ 2 := by linarith
      have hz0_odd : z0 % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one z0 with h0 | h1
        · have := even_sq_mod_four h0
          have := odd_sq_mod_four hw_odd
          omega
        · exact h1
      have hw_lt_z0 : w < z0 := by
        have hsq : w ^ 2 < z0 ^ 2 := by
          have : 0 < z1 ^ 2 := by positivity
          omega
        nlinarith only [hsq]
      have h2z1 : 2 ∣ z1 := by
        have h1 : z0 ^ 2 % 4 = 1 := odd_sq_mod_four hz0_odd
        have h2 : w ^ 2 % 4 = 1 := odd_sq_mod_four hw_odd
        have h2d : 2 ∣ z1 ^ 2 := by omega
        exact Nat.prime_two.dvd_of_dvd_pow h2d
      obtain ⟨s, rfl⟩ := h2z1
      have hdiff_zw : z0 ^ 2 - w ^ 2 = 2 * (2 * s ^ 2) := by
        have : (2 * s) ^ 2 = 2 * (2 * s ^ 2) := by ring
        omega
      let X := (z0 + w) / 2
      let Y := (z0 - w) / 2
      obtain ⟨hXY_sq, hXY_mul2⟩ := half_sum_diff_identities hw_odd hz0_odd hw_lt_z0 hadd hdiff_zw
      have hXY_mul : X * Y = s ^ 2 := by
        change 2 * (X * Y) = 2 * s ^ 2 at hXY_mul2
        omega
      have hcop_XY : Nat.Coprime X Y := by
        by_contra hnc
        obtain ⟨q, hq, hqg⟩ : ∃ q, q.Prime ∧ q ∣ Nat.gcd X Y :=
          ⟨(Nat.gcd X Y).minFac, Nat.minFac_prime hnc, Nat.minFac_dvd _⟩
        have hqX : q ∣ X := dvd_trans hqg (Nat.gcd_dvd_left X Y)
        have hqY : q ∣ Y := dvd_trans hqg (Nat.gcd_dvd_right X Y)
        have hqz0 : q ∣ z0 := by
          have : X + Y = z0 := by omega
          rw [← this]; exact dvd_add hqX hqY
        have hqw : q ∣ w := by
          have : X - Y = w := by omega
          rw [← this]; exact Nat.dvd_sub hqX hqY
        have hqd : q ∣ Nat.gcd z0 w := Nat.dvd_gcd hqz0 hqw
        rw [hcop_zw] at hqd
        exact hq.not_dvd_one hqd
      obtain ⟨r, t1, hr_eq, ht1_eq⟩ := coprime_mul_eq_sq hcop_XY hXY_mul
      have hr0 : (r : ℤ) ≠ 0 := by
        have hpos : 0 < X := by omega
        have : 0 < r := by nlinarith only [hr_eq, hpos]
        omega
      have ht10 : (t1 : ℤ) ≠ 0 := by
        have hpos : 0 < Y := by omega
        have : 0 < t1 := by nlinarith only [ht1_eq, hpos]
        omega
      exact not_fermat_42 (c := (k : ℤ)) hr0 ht10 (by
        have hnat : r ^ 4 + t1 ^ 4 = k ^ 2 := by
          calc r ^ 4 + t1 ^ 4 = (r ^ 2) ^ 2 + (t1 ^ 2) ^ 2 := by ring
            _ = X ^ 2 + Y ^ 2 := by rw [← hr_eq, ← ht1_eq]
            _ = k ^ 2 := hXY_sq
        exact_mod_cast hnat)
    · -- (2, 2, 2): t^2 = 8
      have h2t : 2 ∣ t := Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨4, by linarith⟩
      obtain ⟨k, rfl⟩ := h2t
      have hk2 : 2 ∣ k := Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨1, by linarith⟩
      obtain ⟨j, rfl⟩ := hk2
      have : 16 * j ^ 2 = 8 := by linarith
      omega

private lemma case_p_111 {p z0 z1 z2 w : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (hz0 : 0 < z0) (hw : 0 < w) (hcop_zw : Nat.Coprime z0 w)
    (h1add : z1 ^ 2 + p * w ^ 2 = z0 ^ 2) (h2eq : z0 ^ 2 + p * w ^ 2 = z2 ^ 2)
    (ih : ∀ u' < z0 ^ 2, ¬ HasSol p u') : False := by
  have hw_even : w % 2 = 0 := by
    by_contra hwo
    have hw1 : w % 2 = 1 := by omega
    have hwm := odd_sq_mod_four hw1
    have hpm : (p * w ^ 2) % 4 = 3 := by rw [Nat.mul_mod, hp4, hwm]
    rcases Nat.mod_two_eq_zero_or_one z0 with h0 | h1
    · have := even_sq_mod_four h0
      rcases sq_mod_four z2 with hz2m | hz2m <;> omega
    · have := odd_sq_mod_four h1
      rcases sq_mod_four z1 with hz1m | hz1m <;> omega
  obtain ⟨w1, rfl⟩ := Nat.dvd_of_mod_eq_zero hw_even
  have hw1_pos : 0 < w1 := by omega
  have hz0_odd : z0 % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one z0 with h0 | h1
    · have h2 : 2 ∣ Nat.gcd z0 (2 * w1) :=
        Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (dvd_mul_right 2 w1)
      rw [hcop_zw] at h2; omega
    · exact h1
  have h4w : p * (2 * w1) ^ 2 = 4 * (p * w1 ^ 2) := by ring
  have hz1_odd : z1 % 2 = 1 := by
    have := odd_sq_mod_four hz0_odd
    rcases Nat.mod_two_eq_zero_or_one z1 with h0 | h1
    · have := even_sq_mod_four h0; omega
    · exact h1
  have hz2_odd : z2 % 2 = 1 := by
    have := odd_sq_mod_four hz0_odd
    rcases Nat.mod_two_eq_zero_or_one z2 with h0 | h1
    · have := even_sq_mod_four h0; omega
    · exact h1
  have hz1_lt : z1 < z2 := by
    have hsq : z1 ^ 2 < z2 ^ 2 := by
      have hp0 : 0 < p := hp.pos
      have : 0 < p * (2 * w1) ^ 2 := by positivity
      omega
    nlinarith only [hsq]
  let X := (z2 + z1) / 2
  let Y := (z2 - z1) / 2
  have hX_pos : 0 < X := by omega
  have hY_pos : 0 < Y := by omega
  have hsum_z : z1 ^ 2 + z2 ^ 2 = 2 * z0 ^ 2 := by omega
  have hdiff_z : z2 ^ 2 - z1 ^ 2 = 2 * (p * (2 * w1) ^ 2) := by omega
  obtain ⟨hXY_sq, hXY_mul2⟩ := half_sum_diff_identities hz1_odd hz2_odd hz1_lt hsum_z hdiff_z
  have hXY_mul : X * Y = 2 * p * w1 ^ 2 := by
    change 2 * (X * Y) = p * (2 * w1) ^ 2 at hXY_mul2
    linarith
  have hcop_XY : Nat.Coprime X Y := by
    by_contra hnc
    obtain ⟨q, hq, hqg⟩ : ∃ q, q.Prime ∧ q ∣ Nat.gcd X Y :=
      ⟨(Nat.gcd X Y).minFac, Nat.minFac_prime hnc, Nat.minFac_dvd _⟩
    have hqX : q ∣ X := dvd_trans hqg (Nat.gcd_dvd_left X Y)
    have hqY : q ∣ Y := dvd_trans hqg (Nat.gcd_dvd_right X Y)
    have hqz0 : q ∣ z0 := hq.dvd_of_dvd_pow (hXY_sq ▸ dvd_add (dvd_pow hqX (by decide)) (dvd_pow hqY (by decide)))
    have hq2 : q ≠ 2 := by
      rintro rfl
      have : 2 ∣ z0 := hqz0
      omega
    have hqw1 : q ∣ w1 := by
      have hq2_mul : q * q ∣ 2 * p * w1 ^ 2 := hXY_mul ▸ mul_dvd_mul hqX hqY
      by_cases hqp : q = p
      · subst hqp
        have : q ∣ 2 * w1 ^ 2 := by
          have : q * q ∣ q * (2 * w1 ^ 2) := by
            have heq' : q * (2 * w1 ^ 2) = 2 * q * w1 ^ 2 := by ring
            rw [heq']; exact hq2_mul
          exact (Nat.mul_dvd_mul_iff_left hq.pos).mp this
        rcases hq.dvd_mul.mp this with h2 | hw1'
        · exact (hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)).elim
        · exact hq.dvd_of_dvd_pow hw1'
      · have hq_mul : q ∣ 2 * p * w1 ^ 2 := dvd_trans (dvd_mul_right q q) hq2_mul
        rcases hq.dvd_mul.mp hq_mul with h2p | hw1'
        · rcases hq.dvd_mul.mp h2p with h2 | hp'
          · exact (hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)).elim
          · exact (hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp hp')).elim
        · exact hq.dvd_of_dvd_pow hw1'
    have hqd : q ∣ Nat.gcd z0 (2 * w1) := Nat.dvd_gcd hqz0 (dvd_mul_of_dvd_right hqw1 2)
    rw [hcop_zw] at hqd
    exact hq.not_dvd_one hqd
  obtain ⟨m, n, hm0, hn0, hnm, hcop_mn, hpar_mn, hz0_mn, hlegs⟩ :=
    pyth_nat_split hX_pos hY_pos hz0 hXY_sq hcop_XY
  have hprod : (m ^ 2 - n ^ 2) * (m * n) = p * w1 ^ 2 := by
    rcases hlegs with ⟨hXeq, hYeq⟩ | ⟨hYeq, hXeq⟩
    · have : 2 * ((m ^ 2 - n ^ 2) * (m * n)) = 2 * (p * w1 ^ 2) := by
        calc 2 * ((m ^ 2 - n ^ 2) * (m * n)) = (m ^ 2 - n ^ 2) * (2 * m * n) := by ring
          _ = X * Y := by rw [← hXeq, ← hYeq]
          _ = 2 * (p * w1 ^ 2) := by linarith
      omega
    · have : 2 * ((m ^ 2 - n ^ 2) * (m * n)) = 2 * (p * w1 ^ 2) := by
        calc 2 * ((m ^ 2 - n ^ 2) * (m * n)) = (m ^ 2 - n ^ 2) * (2 * m * n) := by ring
          _ = Y * X := by rw [← hYeq, ← hXeq]
          _ = 2 * (p * w1 ^ 2) := by linarith
      omega
  have hcop_leg : Nat.Coprime (m ^ 2 - n ^ 2) (m * n) := by
    rcases hlegs with ⟨hXeq, hYeq⟩ | ⟨hYeq, hXeq⟩
    · rw [← hXeq]; exact hcop_XY.of_dvd_right ⟨2, by linarith⟩
    · rw [← hYeq]; exact hcop_XY.symm.of_dvd_right ⟨2, by linarith⟩
  rcases coprime_mul_eq_prime_mul_sq hp hcop_leg hprod with
    ⟨r, s, hr_eq, hs_eq⟩ | ⟨r, s, hr_eq, hs_eq⟩
  · -- p | m^2 - n^2, m*n = s^2
    obtain ⟨a1, b1, rfl, rfl⟩ := coprime_mul_eq_sq hcop_mn hs_eq
    have ha1 : 0 < a1 := by nlinarith only [hm0]
    have hb1 : 0 < b1 := by nlinarith only [hn0]
    have hcop_ab : Nat.Coprime a1 b1 :=
      hcop_mn.of_dvd (dvd_pow_self a1 (by decide)) (dvd_pow_self b1 (by decide))
    have hfact : (a1 ^ 2 - b1 ^ 2) * (a1 ^ 2 + b1 ^ 2) = p * r ^ 2 := by
      have hle1 : b1 ^ 2 ≤ a1 ^ 2 := le_of_lt hnm
      have hle2 : (b1 ^ 2) ^ 2 ≤ (a1 ^ 2) ^ 2 := by nlinarith only [hle1]
      have : (a1 ^ 2 - b1 ^ 2) * (a1 ^ 2 + b1 ^ 2) = (a1 ^ 2) ^ 2 - (b1 ^ 2) ^ 2 := by
        zify [hle1, hle2]; ring
      rw [this, hr_eq]
    have hcop_pm : Nat.Coprime (a1 ^ 2 - b1 ^ 2) (a1 ^ 2 + b1 ^ 2) := by
      by_contra hnc
      obtain ⟨q, hq, hqg⟩ : ∃ q, q.Prime ∧ q ∣ Nat.gcd (a1 ^ 2 - b1 ^ 2) (a1 ^ 2 + b1 ^ 2) :=
        ⟨(Nat.gcd (a1 ^ 2 - b1 ^ 2) (a1 ^ 2 + b1 ^ 2)).minFac, Nat.minFac_prime hnc, Nat.minFac_dvd _⟩
      have hq1 : q ∣ a1 ^ 2 - b1 ^ 2 := dvd_trans hqg (Nat.gcd_dvd_left _ _)
      have hq2 : q ∣ a1 ^ 2 + b1 ^ 2 := dvd_trans hqg (Nat.gcd_dvd_right _ _)
      have hq_ne2 : q ≠ 2 := by
        rintro rfl
        have h2add : 2 ∣ a1 ^ 2 + b1 ^ 2 := hq2
        rcases hpar_mn with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have hq2a : q ∣ 2 * a1 ^ 2 := by
        have : (a1 ^ 2 - b1 ^ 2) + (a1 ^ 2 + b1 ^ 2) = 2 * a1 ^ 2 := by omega
        rw [← this]; exact dvd_add hq1 hq2
      have hq2b : q ∣ 2 * b1 ^ 2 := by
        have : (a1 ^ 2 - b1 ^ 2) + 2 * b1 ^ 2 = a1 ^ 2 + b1 ^ 2 := by omega
        exact (Nat.dvd_add_right hq1).mp (this.symm ▸ hq2)
      have hqa : q ∣ a1 := by
        rcases hq.dvd_mul.mp hq2a with h2 | ha2
        · exact (hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)).elim
        · exact hq.dvd_of_dvd_pow ha2
      have hqb : q ∣ b1 := by
        rcases hq.dvd_mul.mp hq2b with h2 | hb2
        · exact (hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)).elim
        · exact hq.dvd_of_dvd_pow hb2
      have hqd : q ∣ Nat.gcd a1 b1 := Nat.dvd_gcd hqa hqb
      rw [hcop_ab] at hqd
      exact hq.not_dvd_one hqd
    rcases coprime_mul_eq_prime_mul_sq hp hcop_pm hfact with
      ⟨k1, t1, hk1_eq, ht1_eq⟩ | ⟨k1, t1, hk1_eq, ht1_eq⟩
    · have hk1_pos : 0 < k1 := Nat.pos_of_ne_zero fun h0 => by
        have : 0 < a1 ^ 2 - b1 ^ 2 := by omega
        rw [h0] at hk1_eq
        simp at hk1_eq
        omega
      have hnew_lt : t1 ^ 2 < z0 ^ 2 := by
        rw [hz0_mn, ← ht1_eq]
        have hge2 : 2 ≤ a1 ^ 2 := by omega
        have : a1 ^ 2 + b1 ^ 2 < (a1 ^ 2) ^ 2 + (b1 ^ 2) ^ 2 := by nlinarith only [hge2, hn0]
        nlinarith only [this, hz0]
      have hnew_du : p * k1 ^ 2 < t1 ^ 2 := by
        rw [← hk1_eq, ← ht1_eq]
        omega
      have hnew_eq : t1 ^ 2 * (t1 ^ 2 - p * k1 ^ 2) * (t1 ^ 2 + p * k1 ^ 2) = (2 * a1 * b1 * t1) ^ 2 := by
        have hsub' : t1 ^ 2 - p * k1 ^ 2 = 2 * b1 ^ 2 := by omega
        have hadd' : t1 ^ 2 + p * k1 ^ 2 = 2 * a1 ^ 2 := by omega
        rw [hsub', hadd']
        ring
      exact ih (t1 ^ 2) hnew_lt ⟨k1, 2 * a1 * b1 * t1, hk1_pos, hnew_du, hnew_eq⟩
    · have hp_dvd_sum : p ∣ a1 ^ 2 + b1 ^ 2 := ⟨t1 ^ 2, ht1_eq⟩
      obtain ⟨hpa, hpb⟩ := dvd_of_dvd_sq_add_sq hp hp4 hp_dvd_sum
      have hpd : p ∣ Nat.gcd a1 b1 := Nat.dvd_gcd hpa hpb
      rw [hcop_ab] at hpd
      exact hp.not_dvd_one hpd
  · -- m^2 - n^2 = r^2, m*n = p*s^2
    have hle_mn2 : n ^ 2 < m ^ 2 := by nlinarith only [hnm]
    have hr_pos : 0 < r := by
      have : 0 < m ^ 2 - n ^ 2 := by omega
      nlinarith only [hr_eq, this]
    rcases coprime_mul_eq_prime_mul_sq hp hcop_mn hs_eq with
      ⟨a1, b1, rfl, rfl⟩ | ⟨a1, b1, rfl, rfl⟩
    · -- m = p * a1^2, n = b1^2
      have hadd : r ^ 2 + (b1 ^ 2) ^ 2 = (p * a1 ^ 2) ^ 2 := by omega
      rcases hpar_mn with ⟨hm_ev, hn_od⟩ | ⟨hm_od, hn_ev⟩
      · have := even_sq_mod_four hm_ev
        have := odd_sq_mod_four hn_od
        rcases sq_mod_four r with hrm | hrm <;> omega
      · have hcop_rb : Nat.Coprime r (b1 ^ 2) := by
          by_contra hnc
          obtain ⟨q, hq, hqg⟩ : ∃ q, q.Prime ∧ q ∣ Nat.gcd r (b1 ^ 2) :=
            ⟨(Nat.gcd r (b1 ^ 2)).minFac, Nat.minFac_prime hnc, Nat.minFac_dvd _⟩
          have hqr : q ∣ r := dvd_trans hqg (Nat.gcd_dvd_left _ _)
          have hqb : q ∣ b1 ^ 2 := dvd_trans hqg (Nat.gcd_dvd_right _ _)
          have hqm : q ∣ p * a1 ^ 2 :=
            hq.dvd_of_dvd_pow (hadd ▸ dvd_add (dvd_pow hqr (by decide)) (dvd_pow hqb (by decide)))
          have hqd : q ∣ Nat.gcd (p * a1 ^ 2) (b1 ^ 2) := Nat.dvd_gcd hqm hqb
          rw [hcop_mn] at hqd
          exact hq.not_dvd_one hqd
        obtain ⟨α, β, _, _, _, hcop_αβ, _, hsum_m, _⟩ :=
          pyth_nat_split hr_pos hn0 hm0 hadd hcop_rb
        have hp_sum : p ∣ α ^ 2 + β ^ 2 := ⟨a1 ^ 2, hsum_m.symm⟩
        obtain ⟨hpα, hpβ⟩ := dvd_of_dvd_sq_add_sq hp hp4 hp_sum
        have hpd : p ∣ Nat.gcd α β := Nat.dvd_gcd hpα hpβ
        rw [hcop_αβ] at hpd
        exact hp.not_dvd_one hpd
    · -- m = a1^2, n = p * b1^2
      have hb1_pos : 0 < b1 := Nat.pos_of_ne_zero fun h0 => by
        rw [h0] at hn0; simp at hn0
      have hnew_lt : a1 ^ 2 < z0 ^ 2 := by
        rw [hz0_mn]
        have : a1 ^ 2 < (a1 ^ 2) ^ 2 + (p * b1 ^ 2) ^ 2 := by nlinarith only [hm0, hn0]
        nlinarith only [this, hz0]
      have hnew_du : p * b1 ^ 2 < a1 ^ 2 := hnm
      have hnew_eq : a1 ^ 2 * (a1 ^ 2 - p * b1 ^ 2) * (a1 ^ 2 + p * b1 ^ 2) = (a1 * r) ^ 2 := by
        have hle1 : p * b1 ^ 2 ≤ a1 ^ 2 := le_of_lt hnm
        have hle2 : (p * b1 ^ 2) ^ 2 ≤ (a1 ^ 2) ^ 2 := le_of_lt hle_mn2
        have hfact : (a1 ^ 2 - p * b1 ^ 2) * (a1 ^ 2 + p * b1 ^ 2) = (a1 ^ 2) ^ 2 - (p * b1 ^ 2) ^ 2 := by
          zify [hle1, hle2]; ring
        calc a1 ^ 2 * (a1 ^ 2 - p * b1 ^ 2) * (a1 ^ 2 + p * b1 ^ 2)
            = a1 ^ 2 * ((a1 ^ 2 - p * b1 ^ 2) * (a1 ^ 2 + p * b1 ^ 2)) := by ring
          _ = a1 ^ 2 * ((a1 ^ 2) ^ 2 - (p * b1 ^ 2) ^ 2) := by rw [hfact]
          _ = a1 ^ 2 * r ^ 2 := by rw [hr_eq]
          _ = (a1 * r) ^ 2 := by ring
      exact ih (a1 ^ 2) hnew_lt ⟨b1, a1 * r, hb1_pos, hnew_du, hnew_eq⟩

private lemma case_p_p1p {p z0 z1 z2 w : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hz1 : 0 < z1) (hw : 0 < w)
    (h1eq : p * z0 ^ 2 - p * w ^ 2 = z1 ^ 2) (h2eq : p * z0 ^ 2 + p * w ^ 2 = p * z2 ^ 2)
    (ih : ∀ u' < p * z0 ^ 2, ¬ HasSol p u') : False := by
  have hpz1 : p ∣ z1 := hp.dvd_of_dvd_pow (n := 2) ⟨z0 ^ 2 - w ^ 2, by
    have : p * z0 ^ 2 - p * w ^ 2 = p * (z0 ^ 2 - w ^ 2) := (Nat.mul_sub_left_distrib p _ _).symm
    omega⟩
  obtain ⟨k, rfl⟩ := hpz1
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hz1
  have hsub : z0 ^ 2 - w ^ 2 = p * k ^ 2 := by
    have : p * (z0 ^ 2 - w ^ 2) = p * (p * k ^ 2) := by
      have : p * z0 ^ 2 - p * w ^ 2 = p * (z0 ^ 2 - w ^ 2) := (Nat.mul_sub_left_distrib p _ _).symm
      linarith
    exact Nat.eq_of_mul_eq_mul_left hp.pos this
  have hadd : z0 ^ 2 + w ^ 2 = z2 ^ 2 := by
    have : p * (z0 ^ 2 + w ^ 2) = p * z2 ^ 2 := by linarith
    exact Nat.eq_of_mul_eq_mul_left hp.pos this
  have hw_lt : w ^ 2 < z0 ^ 2 := by
    have hp0_pos : 0 < p := hp.pos
    have : 0 < p * k ^ 2 := by positivity
    omega
  have hw2 : 0 < w ^ 2 := by positivity
  have hnew_lt : z2 ^ 2 < p * z0 ^ 2 := by
    rw [← hadd]
    nlinarith only [hw_lt, hp3]
  have hnew_du : p * k ^ 2 < z2 ^ 2 := by omega
  have hnew_eq : z2 ^ 2 * (z2 ^ 2 - p * k ^ 2) * (z2 ^ 2 + p * k ^ 2) = (2 * z0 * w * z2) ^ 2 := by
    have hsub' : z2 ^ 2 - p * k ^ 2 = 2 * w ^ 2 := by omega
    have hadd' : z2 ^ 2 + p * k ^ 2 = 2 * z0 ^ 2 := by omega
    rw [hsub', hadd']
    ring
  exact ih (z2 ^ 2) hnew_lt ⟨k, 2 * z0 * w * z2, hk0, hnew_du, hnew_eq⟩

private lemma case_p_p22p {p z0 z1 z2 w : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : 3 ≤ p)
    (hz1 : 0 < z1) (hw : 0 < w)
    (h1eq : p * z0 ^ 2 - p * w ^ 2 = 2 * z1 ^ 2) (h2eq : p * z0 ^ 2 + p * w ^ 2 = 2 * p * z2 ^ 2)
    (ih : ∀ u' < p * z0 ^ 2, ¬ HasSol p u') : False := by
  have hpz1 : p ∣ z1 := by
    have hdiv : p ∣ 2 * z1 ^ 2 := ⟨z0 ^ 2 - w ^ 2, by
      have : p * z0 ^ 2 - p * w ^ 2 = p * (z0 ^ 2 - w ^ 2) := (Nat.mul_sub_left_distrib p _ _).symm
      omega⟩
    rcases hp.dvd_mul.mp hdiv with h2 | hz12
    · exact (hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)).elim
    · exact hp.dvd_of_dvd_pow hz12
  obtain ⟨k, rfl⟩ := hpz1
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hz1
  have hsub : z0 ^ 2 - w ^ 2 = 2 * p * k ^ 2 := by
    have : p * (z0 ^ 2 - w ^ 2) = p * (2 * p * k ^ 2) := by
      have : p * z0 ^ 2 - p * w ^ 2 = p * (z0 ^ 2 - w ^ 2) := (Nat.mul_sub_left_distrib p _ _).symm
      linarith
    exact Nat.eq_of_mul_eq_mul_left hp.pos this
  have hadd : z0 ^ 2 + w ^ 2 = 2 * z2 ^ 2 := by
    have : p * (z0 ^ 2 + w ^ 2) = p * (2 * z2 ^ 2) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hp.pos this
  have hw_lt : w ^ 2 < z0 ^ 2 := by
    have hp0_pos : 0 < p := hp.pos
    have : 0 < 2 * p * k ^ 2 := by positivity
    omega
  have hw2 : 0 < w ^ 2 := by positivity
  have hnew_lt : z2 ^ 2 < p * z0 ^ 2 := by nlinarith only [hadd, hw_lt, hp3]
  have h2pk : 2 * p * k ^ 2 = 2 * (p * k ^ 2) := by ring
  have hnew_du : p * k ^ 2 < z2 ^ 2 := by omega
  have hnew_eq : z2 ^ 2 * (z2 ^ 2 - p * k ^ 2) * (z2 ^ 2 + p * k ^ 2) = (z0 * w * z2) ^ 2 := by
    have hsub' : z2 ^ 2 - p * k ^ 2 = w ^ 2 := by omega
    have hadd' : z2 ^ 2 + p * k ^ 2 = z0 ^ 2 := by omega
    rw [hsub', hadd']
    ring
  exact ih (z2 ^ 2) hnew_lt ⟨k, z0 * w * z2, hk0, hnew_du, hnew_eq⟩

private lemma no_sol_prime_three_mod_eight {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3) :
    ∀ u, ¬ HasSol p u := by
  have hp2 : p ≠ 2 := by omega
  have hp4 : p % 4 = 3 := by omega
  have hp3 : 3 ≤ p := by omega
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    rintro ⟨w, a, hw, hdu, heq⟩
    have hcop := coprime_of_minimal_sol hp.pos ih hw hdu heq
    obtain ⟨c0, c1, c2, z0, z1, z2, t, hsf0, hsf1, hsf2, _, _, _, hz0, hz1, hz2,
      hu_eq, hsub_eq, hadd_eq, hct, hc0_dvd, hc1_dvd, hc2_dvd⟩ :=
      sol_factor_sqfree hp.pos hw hdu hcop heq
    have h1eq : c0 * z0 ^ 2 - p * w ^ 2 = c1 * z1 ^ 2 := hu_eq ▸ hsub_eq
    have h2eq : c0 * z0 ^ 2 + p * w ^ 2 = c2 * z2 ^ 2 := hu_eq ▸ hadd_eq
    have hcop_zw : Nat.Coprime z0 w :=
      (hu_eq ▸ hcop).of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self z0 (by decide)) c0)
    have h2nc0 : ¬ 2 ∣ c0 := by
      intro h2
      have h2p : 2 ∣ p := dvd_trans h2 hc0_dvd
      exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm
    have hc0_eq := eq_of_dvd_two_prime hp hp2 (dvd_mul_of_dvd_right hc0_dvd 2)
    have hc1_eq := eq_of_dvd_two_prime hp hp2 hc1_dvd
    have hc2_eq := eq_of_dvd_two_prime hp hp2 hc2_dvd
    have hpar2 := prime_dvd_two_of_sqfree_mul_sq hsf0 hsf1 hsf2 hct Nat.prime_two
    have hparp := prime_dvd_two_of_sqfree_mul_sq hsf0 hsf1 hsf2 hct hp
    rcases hpar2 with ⟨h20, h21, h22⟩ | ⟨h20, _, _⟩ | ⟨h20, _, _⟩ | ⟨h20, h21, h22⟩
    · -- 2 divides none of (c0, c1, c2)
      rcases hparp with ⟨hp0, hp1, hp2'⟩ | ⟨hp0, hp1, hp2'⟩ | ⟨hp0, hp1, hp2'⟩ | ⟨hp0, hp1, hp2'⟩
      · -- (1, 1, 1)
        obtain rfl : c0 = 1 := hc0_eq.1 h20 hp0
        obtain rfl : c1 = 1 := hc1_eq.1 h21 hp1
        obtain rfl : c2 = 1 := hc2_eq.1 h22 hp2'
        simp only [one_mul] at h1eq h2eq hu_eq
        have h1add : z1 ^ 2 + p * w ^ 2 = z0 ^ 2 := by
          have : p * w ^ 2 < z0 ^ 2 := hu_eq ▸ hdu
          omega
        exact case_p_111 hp hp4 hz0 hw hcop_zw h1add h2eq (hu_eq ▸ ih)
      · -- (p, p, 1)
        have hce0 : c0 = p := hc0_eq.2.2.1 h20 hp0; subst c0
        have hce1 : c1 = p := hc1_eq.2.2.1 h21 hp1; subst c1
        have hce2 : c2 = 1 := hc2_eq.1 h22 hp2'; subst c2
        simp only [one_mul] at h1eq h2eq
        have hpz2 : p ∣ z2 := hp.dvd_of_dvd_pow (n := 2) ⟨z0 ^ 2 + w ^ 2, by linarith⟩
        obtain ⟨k, rfl⟩ := hpz2
        have hsum : z0 ^ 2 + w ^ 2 = p * k ^ 2 := by
          have : p * (z0 ^ 2 + w ^ 2) = p * (p * k ^ 2) := by linarith
          exact Nat.eq_of_mul_eq_mul_left hp.pos this
        obtain ⟨_, hpw⟩ := dvd_of_dvd_sq_add_sq hp hp4 ⟨k ^ 2, hsum⟩
        have hpd : p ∣ Nat.gcd u w := Nat.dvd_gcd (hu_eq ▸ dvd_mul_right p _) hpw
        rw [hcop] at hpd
        exact hp.not_dvd_one hpd
      · -- (p, 1, p)
        have hce0 : c0 = p := hc0_eq.2.2.1 h20 hp0; subst c0
        have hce1 : c1 = 1 := hc1_eq.1 h21 hp1; subst c1
        have hce2 : c2 = p := hc2_eq.2.2.1 h22 hp2'; subst c2
        simp only [one_mul] at h1eq h2eq
        exact case_p_p1p hp hp3 hz1 hw h1eq h2eq (hu_eq ▸ ih)
      · -- (1, p, p)
        have hce0 : c0 = 1 := hc0_eq.1 h20 hp0; subst c0
        have hce1 : c1 = p := hc1_eq.2.2.1 h21 hp1; subst c1
        have hce2 : c2 = p := hc2_eq.2.2.1 h22 hp2'; subst c2
        simp only [one_mul] at h1eq h2eq hu_eq
        have h1add : p * z1 ^ 2 + p * w ^ 2 = z0 ^ 2 := by
          have : p * w ^ 2 < z0 ^ 2 := hu_eq ▸ hdu
          omega
        have hpz0 : p ∣ z0 := hp.dvd_of_dvd_pow (n := 2) ⟨z1 ^ 2 + w ^ 2, by linarith⟩
        obtain ⟨t1, rfl⟩ := hpz0
        have hsum : z1 ^ 2 + w ^ 2 = p * t1 ^ 2 := by
          have : p * (z1 ^ 2 + w ^ 2) = p * (p * t1 ^ 2) := by linarith
          exact Nat.eq_of_mul_eq_mul_left hp.pos this
        obtain ⟨_, hpw⟩ := dvd_of_dvd_sq_add_sq hp hp4 ⟨t1 ^ 2, hsum⟩
        have hpd : p ∣ Nat.gcd (p * t1) w := Nat.dvd_gcd (dvd_mul_right p t1) hpw
        rw [hcop_zw] at hpd
        exact hp.not_dvd_one hpd
    · exact (h2nc0 h20).elim
    · exact (h2nc0 h20).elim
    · -- 2 divides c1 and c2, not c0
      rcases hparp with ⟨hp0, hp1, hp2'⟩ | ⟨hp0, hp1, hp2'⟩ | ⟨hp0, hp1, hp2'⟩ | ⟨hp0, hp1, hp2'⟩
      · -- (1, 2, 2)
        obtain rfl : c0 = 1 := hc0_eq.1 h20 hp0
        obtain rfl : c1 = 2 := hc1_eq.2.1 h21 hp1
        obtain rfl : c2 = 2 := hc2_eq.2.1 h22 hp2'
        simp only [one_mul] at h1eq h2eq hu_eq
        have hdiv : (p : ℤ) ∣ (z0 : ℤ) ^ 2 - 2 * (z2 : ℤ) ^ 2 := by
          refine ⟨-((w : ℤ) ^ 2), ?_⟩
          have : (z0 : ℤ) ^ 2 + (p : ℤ) * (w : ℤ) ^ 2 = 2 * (z2 : ℤ) ^ 2 := by exact_mod_cast h2eq
          linarith
        obtain ⟨hpz0, hpz2⟩ := dvd_of_dvd_sq_sub_two_sq hp (Or.inl hp8) hdiv
        obtain ⟨z0', rfl⟩ := Int.natCast_dvd_natCast.mp hpz0
        obtain ⟨z2', rfl⟩ := Int.natCast_dvd_natCast.mp hpz2
        have hpw : p ∣ w := by
          have hpw2 : p ∣ w ^ 2 := by
            have h1' : p * (2 * z2' ^ 2) = p * z0' ^ 2 + w ^ 2 := by
              have : p * (p * (2 * z2' ^ 2)) = p * (p * z0' ^ 2 + w ^ 2) := by
                have h2' : (p * z0') ^ 2 + p * w ^ 2 = 2 * (p * z2') ^ 2 := h2eq
                linarith
              exact Nat.eq_of_mul_eq_mul_left hp.pos this
            have hle : z0' ^ 2 ≤ 2 * z2' ^ 2 := by
              have : p * z0' ^ 2 ≤ p * (2 * z2' ^ 2) := by omega
              exact Nat.le_of_mul_le_mul_left this hp.pos
            refine ⟨2 * z2' ^ 2 - z0' ^ 2, ?_⟩
            zify [hle] at h1' ⊢
            linarith
          exact hp.dvd_of_dvd_pow hpw2
        have hpd : p ∣ Nat.gcd (p * z0') w := Nat.dvd_gcd (dvd_mul_right p z0') hpw
        rw [hcop_zw] at hpd
        exact hp.not_dvd_one hpd
      · -- (p, 2*p, 2)
        have hce0 : c0 = p := hc0_eq.2.2.1 h20 hp0; subst c0
        have hce1 : c1 = 2 * p := hc1_eq.2.2.2 h21 hp1; subst c1
        have hce2 : c2 = 2 := hc2_eq.2.1 h22 hp2'; subst c2
        have hpz2 : p ∣ z2 := by
          have hdiv : p ∣ 2 * z2 ^ 2 := ⟨z0 ^ 2 + w ^ 2, by rw [mul_add]; exact h2eq.symm⟩
          rcases hp.dvd_mul.mp hdiv with h2 | hz22
          · exact (hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)).elim
          · exact hp.dvd_of_dvd_pow hz22
        obtain ⟨k, rfl⟩ := hpz2
        have hsum : z0 ^ 2 + w ^ 2 = 2 * p * k ^ 2 := by
          have : p * (z0 ^ 2 + w ^ 2) = p * (2 * p * k ^ 2) := by linarith
          exact Nat.eq_of_mul_eq_mul_left hp.pos this
        obtain ⟨_, hpw⟩ := dvd_of_dvd_sq_add_sq hp hp4 ⟨2 * k ^ 2, by rw [hsum]; ring⟩
        have hpd : p ∣ Nat.gcd u w := Nat.dvd_gcd (hu_eq ▸ dvd_mul_right p _) hpw
        rw [hcop] at hpd
        exact hp.not_dvd_one hpd
      · -- (p, 2, 2*p)
        have hce0 : c0 = p := hc0_eq.2.2.1 h20 hp0; subst c0
        have hce1 : c1 = 2 := hc1_eq.2.1 h21 hp1; subst c1
        have hce2 : c2 = 2 * p := hc2_eq.2.2.2 h22 hp2'; subst c2
        exact case_p_p22p hp hp2 hp3 hz1 hw h1eq h2eq (hu_eq ▸ ih)
      · -- (1, 2*p, 2*p)
        have hce0 : c0 = 1 := hc0_eq.1 h20 hp0; subst c0
        have hce1 : c1 = 2 * p := hc1_eq.2.2.2 h21 hp1; subst c1
        have hce2 : c2 = 2 * p := hc2_eq.2.2.2 h22 hp2'; subst c2
        simp only [one_mul] at h1eq h2eq hu_eq
        have h1add : 2 * p * z1 ^ 2 + p * w ^ 2 = z0 ^ 2 := by
          have : p * w ^ 2 < z0 ^ 2 := hu_eq ▸ hdu
          omega
        have hpz0 : p ∣ z0 := hp.dvd_of_dvd_pow (n := 2) ⟨2 * z1 ^ 2 + w ^ 2, by linarith⟩
        obtain ⟨t1, rfl⟩ := hpz0
        have hsum : p * t1 ^ 2 + w ^ 2 = 2 * z2 ^ 2 := by
          have : p * (p * t1 ^ 2 + w ^ 2) = p * (2 * z2 ^ 2) := by linarith
          exact Nat.eq_of_mul_eq_mul_left hp.pos this
        have hdiv : (p : ℤ) ∣ (w : ℤ) ^ 2 - 2 * (z2 : ℤ) ^ 2 := by
          refine ⟨-((t1 : ℤ) ^ 2), ?_⟩
          have : (p : ℤ) * (t1 : ℤ) ^ 2 + (w : ℤ) ^ 2 = 2 * (z2 : ℤ) ^ 2 := by exact_mod_cast hsum
          linarith
        obtain ⟨hpw, _⟩ := dvd_of_dvd_sq_sub_two_sq hp (Or.inl hp8) hdiv
        have hpd : p ∣ Nat.gcd (p * t1) w := Nat.dvd_gcd (dvd_mul_right p t1) (Int.natCast_dvd_natCast.mp hpw)
        rw [hcop_zw] at hpd
        exact hp.not_dvd_one hpd

private lemma mod4_group_4A {p c0 c1' c2' z0 z1 z2 w : ℕ}
    (hp4 : p % 4 = 1) (hc0 : c0 % 4 = 1) (hc1 : c1' % 4 = 1) (hc2 : c2' % 4 = 1)
    (hcop : Nat.Coprime (c0 * z0 ^ 2) w) (hdu : 2 * p * w ^ 2 < c0 * z0 ^ 2)
    (h1 : c0 * z0 ^ 2 - 2 * p * w ^ 2 = 2 * c1' * z1 ^ 2)
    (h2 : c0 * z0 ^ 2 + 2 * p * w ^ 2 = 2 * c2' * z2 ^ 2) : False := by
  have h1a : 2 * c1' * z1 ^ 2 = 2 * (c1' * z1 ^ 2) := by ring
  have h2a : 2 * c2' * z2 ^ 2 = 2 * (c2' * z2 ^ 2) := by ring
  have hpa : 2 * p * w ^ 2 = 2 * (p * w ^ 2) := by ring
  have hsub_eq : 2 * (c1' * z1 ^ 2) + 2 * (p * w ^ 2) = c0 * z0 ^ 2 := by omega
  have hz0_even : z0 % 2 = 0 := by
    have h2u : 2 ∣ c0 * z0 ^ 2 := ⟨c1' * z1 ^ 2 + p * w ^ 2, by omega⟩
    rcases Nat.prime_two.dvd_mul.mp h2u with h2c | h2z
    · omega
    · have := Nat.prime_two.dvd_of_dvd_pow h2z; omega
  have hw_odd : w % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one w with hw0 | hw1
    · have h2 : 2 ∣ Nat.gcd (c0 * z0 ^ 2) w :=
        Nat.dvd_gcd (dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mod_eq_zero hz0_even) (by decide)) c0)
          (Nat.dvd_of_mod_eq_zero hw0)
      rw [hcop] at h2; omega
    · exact hw1
  have hz0m := even_sq_mod_four hz0_even
  have hwm := odd_sq_mod_four hw_odd
  have h0m : (c0 * z0 ^ 2) % 4 = 0 := by rw [Nat.mul_mod, hz0m]; norm_num
  have hpm : (p * w ^ 2) % 4 = 1 := by rw [Nat.mul_mod, hp4, hwm]
  have hz1_odd : z1 % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one z1 with h0 | h1'
    · have hz1m := even_sq_mod_four h0
      have : (c1' * z1 ^ 2) % 4 = 0 := by rw [Nat.mul_mod, hz1m]; norm_num
      omega
    · exact h1'
  have hz2_odd : z2 % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one z2 with h0 | h1'
    · have hz2m := even_sq_mod_four h0
      have : (c2' * z2 ^ 2) % 4 = 0 := by rw [Nat.mul_mod, hz2m]; norm_num
      omega
    · exact h1'
  have hsum : c1' * z1 ^ 2 + c2' * z2 ^ 2 = c0 * z0 ^ 2 := by omega
  have h1m : (c1' * z1 ^ 2) % 4 = 1 := by rw [Nat.mul_mod, hc1, odd_sq_mod_four hz1_odd]
  have h2m : (c2' * z2 ^ 2) % 4 = 1 := by rw [Nat.mul_mod, hc2, odd_sq_mod_four hz2_odd]
  omega

private lemma mod4_group_4B {p c0' c1 c2' z0 z1 z2 w : ℕ}
    (hp4 : p % 4 = 1) (hc0 : c0' % 4 = 1) (hc1 : c1 % 4 = 1) (hc2 : c2' % 4 = 1)
    (hcop : Nat.Coprime (2 * c0' * z0 ^ 2) w) (hdu : 2 * p * w ^ 2 < 2 * c0' * z0 ^ 2)
    (h1 : 2 * c0' * z0 ^ 2 - 2 * p * w ^ 2 = c1 * z1 ^ 2)
    (h2 : 2 * c0' * z0 ^ 2 + 2 * p * w ^ 2 = 2 * c2' * z2 ^ 2) : False := by
  have h0a : 2 * c0' * z0 ^ 2 = 2 * (c0' * z0 ^ 2) := by ring
  have h2a : 2 * c2' * z2 ^ 2 = 2 * (c2' * z2 ^ 2) := by ring
  have hpa : 2 * p * w ^ 2 = 2 * (p * w ^ 2) := by ring
  have hsub_eq : c1 * z1 ^ 2 + 2 * (p * w ^ 2) = 2 * (c0' * z0 ^ 2) := by omega
  have hw_odd : w % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one w with hw0 | hw1
    · have h2d : 2 ∣ Nat.gcd (2 * c0' * z0 ^ 2) w :=
        Nat.dvd_gcd ⟨c0' * z0 ^ 2, by ring⟩ (Nat.dvd_of_mod_eq_zero hw0)
      rw [hcop] at h2d; omega
    · exact hw1
  have hz1_even : z1 % 2 = 0 := by
    have h2d : 2 ∣ c1 * z1 ^ 2 := ⟨c0' * z0 ^ 2 - p * w ^ 2, by omega⟩
    rcases Nat.prime_two.dvd_mul.mp h2d with h2c | h2z
    · omega
    · have := Nat.prime_two.dvd_of_dvd_pow h2z; omega
  have hz1m := even_sq_mod_four hz1_even
  have hwm := odd_sq_mod_four hw_odd
  have h1m : (c1 * z1 ^ 2) % 4 = 0 := by rw [Nat.mul_mod, hz1m]; norm_num
  have hpm : (p * w ^ 2) % 4 = 1 := by rw [Nat.mul_mod, hp4, hwm]
  have hz0_odd : z0 % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one z0 with h0 | h1'
    · have hz0m := even_sq_mod_four h0
      have : (c0' * z0 ^ 2) % 4 = 0 := by rw [Nat.mul_mod, hz0m]; norm_num
      omega
    · exact h1'
  have hadd : c0' * z0 ^ 2 + p * w ^ 2 = c2' * z2 ^ 2 := by omega
  have h0m : (c0' * z0 ^ 2) % 4 = 1 := by rw [Nat.mul_mod, hc0, odd_sq_mod_four hz0_odd]
  rcases sq_mod_four z2 with hz2m | hz2m
  · have : (c2' * z2 ^ 2) % 4 = 0 := by rw [Nat.mul_mod, hz2m]; norm_num
    omega
  · have : (c2' * z2 ^ 2) % 4 = 1 := by rw [Nat.mul_mod, hc2, hz2m]
    omega

private lemma case_2p_111 {p z0 z1 z2 w : ℕ} (hp : p.Prime) (hp8 : p % 8 = 5)
    (hz0 : 0 < z0) (hw : 0 < w) (hcop_zw : Nat.Coprime z0 w)
    (h1add : z1 ^ 2 + 2 * p * w ^ 2 = z0 ^ 2) (h2eq : z0 ^ 2 + 2 * p * w ^ 2 = z2 ^ 2)
    (ih : ∀ u' < z0 ^ 2, ¬ HasSol (2 * p) u') : False := by
  have hp2 : p ≠ 2 := by omega
  have hp4 : p % 4 = 1 := by omega
  have h2pw : 2 * p * w ^ 2 = 2 * (p * w ^ 2) := by ring
  have hz0_odd : z0 % 2 = 1 := by
    by_contra h0
    have hz0e : z0 % 2 = 0 := by omega
    have hw_odd : w % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one w with hw0 | hw1
      · have h2d : 2 ∣ Nat.gcd z0 w :=
          Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hz0e) (Nat.dvd_of_mod_eq_zero hw0)
        rw [hcop_zw] at h2d; omega
      · exact hw1
    have hz0m := even_sq_mod_four hz0e
    have hwm := odd_sq_mod_four hw_odd
    have hpm : (p * w ^ 2) % 4 = 1 := by rw [Nat.mul_mod, hp4, hwm]
    rcases sq_mod_four z1 with hz1m | hz1m <;> omega
  have hz1_odd : z1 % 2 = 1 := by
    have := odd_sq_mod_four hz0_odd
    rcases Nat.mod_two_eq_zero_or_one z1 with h0 | h1
    · have := even_sq_mod_four h0; omega
    · exact h1
  have hz2_odd : z2 % 2 = 1 := by
    have := odd_sq_mod_four hz0_odd
    rcases Nat.mod_two_eq_zero_or_one z2 with h0 | h1
    · have := even_sq_mod_four h0; omega
    · exact h1
  have hz1_lt : z1 < z2 := by
    have hsq : z1 ^ 2 < z2 ^ 2 := by
      have hp0_pos : 0 < p := hp.pos
      have : 0 < 2 * p * w ^ 2 := by positivity
      omega
    nlinarith only [hsq]
  let X := (z2 + z1) / 2
  let Y := (z2 - z1) / 2
  have hX_pos : 0 < X := by omega
  have hY_pos : 0 < Y := by omega
  have hsum_z : z1 ^ 2 + z2 ^ 2 = 2 * z0 ^ 2 := by omega
  have hdiff_z : z2 ^ 2 - z1 ^ 2 = 2 * (2 * p * w ^ 2) := by omega
  obtain ⟨hXY_sq, hXY_mul2⟩ := half_sum_diff_identities hz1_odd hz2_odd hz1_lt hsum_z hdiff_z
  have hXY_mul : X * Y = p * w ^ 2 := by
    change 2 * (X * Y) = 2 * p * w ^ 2 at hXY_mul2
    omega
  have hcop_XY : Nat.Coprime X Y := by
    by_contra hnc
    obtain ⟨q, hq, hqg⟩ : ∃ q, q.Prime ∧ q ∣ Nat.gcd X Y :=
      ⟨(Nat.gcd X Y).minFac, Nat.minFac_prime hnc, Nat.minFac_dvd _⟩
    have hqX : q ∣ X := dvd_trans hqg (Nat.gcd_dvd_left X Y)
    have hqY : q ∣ Y := dvd_trans hqg (Nat.gcd_dvd_right X Y)
    have hqz0 : q ∣ z0 := hq.dvd_of_dvd_pow (hXY_sq ▸ dvd_add (dvd_pow hqX (by decide)) (dvd_pow hqY (by decide)))
    have hqw : q ∣ w := by
      have hq2_mul : q * q ∣ p * w ^ 2 := hXY_mul ▸ mul_dvd_mul hqX hqY
      by_cases hqp : q = p
      · subst hqp
        have : q ∣ w ^ 2 := (Nat.mul_dvd_mul_iff_left hq.pos).mp hq2_mul
        exact hq.dvd_of_dvd_pow this
      · have hq_mul : q ∣ p * w ^ 2 := dvd_trans (dvd_mul_right q q) hq2_mul
        rcases hq.dvd_mul.mp hq_mul with hp' | hw'
        · exact (hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp hp')).elim
        · exact hq.dvd_of_dvd_pow hw'
    have hqd : q ∣ Nat.gcd z0 w := Nat.dvd_gcd hqz0 hqw
    rw [hcop_zw] at hqd
    exact hq.not_dvd_one hqd
  obtain ⟨m, n, hm0, hn0, hnm, hcop_mn, hpar_mn, hz0_mn, hlegs⟩ :=
    pyth_nat_split hX_pos hY_pos hz0 hXY_sq hcop_XY
  have h2w : 2 ∣ w := by
    have h2xy : 2 ∣ X * Y := by
      rcases hlegs with ⟨_, hYeq⟩ | ⟨_, hXeq⟩
      · exact ⟨X * (m * n), by rw [hYeq]; ring⟩
      · exact ⟨(m * n) * Y, by rw [hXeq]; ring⟩
    rw [hXY_mul] at h2xy
    rcases Nat.prime_two.dvd_mul.mp h2xy with h2p | h2w2
    · exact (hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm).elim
    · exact Nat.prime_two.dvd_of_dvd_pow h2w2
  obtain ⟨w1, rfl⟩ := h2w
  have hprod : (m ^ 2 - n ^ 2) * (m * n) = 2 * p * w1 ^ 2 := by
    rcases hlegs with ⟨hXeq, hYeq⟩ | ⟨hYeq, hXeq⟩
    · have : 2 * ((m ^ 2 - n ^ 2) * (m * n)) = 2 * (2 * p * w1 ^ 2) := by
        calc 2 * ((m ^ 2 - n ^ 2) * (m * n)) = (m ^ 2 - n ^ 2) * (2 * m * n) := by ring
          _ = X * Y := by rw [← hXeq, ← hYeq]
          _ = p * (2 * w1) ^ 2 := hXY_mul
          _ = 2 * (2 * p * w1 ^ 2) := by ring
      omega
    · have : 2 * ((m ^ 2 - n ^ 2) * (m * n)) = 2 * (2 * p * w1 ^ 2) := by
        calc 2 * ((m ^ 2 - n ^ 2) * (m * n)) = (m ^ 2 - n ^ 2) * (2 * m * n) := by ring
          _ = Y * X := by rw [← hYeq, ← hXeq]
          _ = p * (2 * w1) ^ 2 := by linarith
          _ = 2 * (2 * p * w1 ^ 2) := by ring
      omega
  have hcop_leg : Nat.Coprime (m ^ 2 - n ^ 2) (m * n) := by
    rcases hlegs with ⟨hXeq, hYeq⟩ | ⟨hYeq, hXeq⟩
    · rw [← hXeq]; exact hcop_XY.of_dvd_right ⟨2, by linarith⟩
    · rw [← hYeq]; exact hcop_XY.symm.of_dvd_right ⟨2, by linarith⟩
  have hle_mn2 : n ^ 2 < m ^ 2 := by nlinarith only [hnm]
  have hleg_odd : (m ^ 2 - n ^ 2) % 2 = 1 := by
    rcases hpar_mn with ⟨hm_ev, hn_od⟩ | ⟨hm_od, hn_ev⟩
    · have := even_sq_mod_four hm_ev
      have := odd_sq_mod_four hn_od
      omega
    · have := odd_sq_mod_four hm_od
      have := even_sq_mod_four hn_ev
      omega
  rcases coprime_mul_eq_two_prime_mul_sq hp hcop_leg hprod with
    ⟨r, s, hr_eq, _⟩ | ⟨r, s, hr_eq, _⟩ | ⟨r, s, hr_eq, hs_eq⟩ | ⟨r, s, hr_eq, hs_eq⟩
  · have : 2 * p * r ^ 2 = 2 * (p * r ^ 2) := by ring
    omega
  · omega
  · -- m^2 - n^2 = p * r^2, m * n = 2 * s^2
    rcases coprime_mul_eq_prime_mul_sq Nat.prime_two hcop_mn hs_eq with
      ⟨a1, b1, rfl, rfl⟩ | ⟨a1, b1, rfl, rfl⟩
    · -- m = 2 * a1^2, n = b1^2
      have hn_odd : (b1 ^ 2) % 2 = 1 := by
        rcases hpar_mn with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
      have hr_odd : r % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
        · have := even_sq_mod_four h0
          have : (p * r ^ 2) % 4 = 0 := by rw [Nat.mul_mod, this]; norm_num
          omega
        · exact h1
      have hsub : p * r ^ 2 + (b1 ^ 2) ^ 2 = (2 * a1 ^ 2) ^ 2 := by omega
      have hprm : (p * r ^ 2) % 4 = 1 := by rw [Nat.mul_mod, hp4, odd_sq_mod_four hr_odd]
      have hbm : ((b1 ^ 2) ^ 2) % 4 = 1 := odd_sq_mod_four hn_odd
      have ham : ((2 * a1 ^ 2) ^ 2) % 4 = 0 := by
        have : (2 * a1 ^ 2) ^ 2 = 4 * a1 ^ 4 := by ring
        omega
      omega
    · -- m = a1^2, n = 2 * b1^2
      have hcop_ab : Nat.Coprime a1 b1 :=
        hcop_mn.of_dvd (dvd_pow_self a1 (by decide))
          (dvd_mul_of_dvd_right (dvd_pow_self b1 (by decide)) 2)
      have hp_prod : (p : ℤ) ∣ ((a1 : ℤ) ^ 2 - 2 * (b1 : ℤ) ^ 2) * ((a1 : ℤ) ^ 2 + 2 * (b1 : ℤ) ^ 2) := by
        refine ⟨(r : ℤ) ^ 2, ?_⟩
        have hle : (2 * b1 ^ 2) ^ 2 ≤ (a1 ^ 2) ^ 2 := le_of_lt hle_mn2
        have h1' : (a1 : ℤ) ^ 4 - 4 * (b1 : ℤ) ^ 4 = (p : ℤ) * (r : ℤ) ^ 2 := by
          have : (a1 ^ 2) ^ 2 - (2 * b1 ^ 2) ^ 2 = p * r ^ 2 := hr_eq
          zify [hle] at this
          linarith
        linarith
      rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd hp_prod with hd1 | hd2
      · obtain ⟨hpa, hpb⟩ := dvd_of_dvd_sq_sub_two_sq hp (Or.inr hp8) hd1
        have hpd : p ∣ Nat.gcd a1 b1 :=
          Nat.dvd_gcd (Int.natCast_dvd_natCast.mp hpa) (Int.natCast_dvd_natCast.mp hpb)
        rw [hcop_ab] at hpd
        exact hp.not_dvd_one hpd
      · have hnat : p ∣ a1 ^ 2 + 2 * b1 ^ 2 :=
          Int.natCast_dvd_natCast.mp (by exact_mod_cast hd2)
        obtain ⟨hpa, hpb⟩ := dvd_of_dvd_sq_add_two_sq hp hp8 hnat
        have hpd : p ∣ Nat.gcd a1 b1 := Nat.dvd_gcd hpa hpb
        rw [hcop_ab] at hpd
        exact hp.not_dvd_one hpd
  · -- m^2 - n^2 = r^2, m * n = 2 * p * s^2
    have hr_pos : 0 < r := by
      have : 0 < m ^ 2 - n ^ 2 := by omega
      nlinarith only [hr_eq, this]
    rcases coprime_mul_eq_two_prime_mul_sq hp hcop_mn hs_eq with
      ⟨a1, b1, rfl, rfl⟩ | ⟨a1, b1, rfl, rfl⟩ | ⟨a1, b1, rfl, rfl⟩ | ⟨a1, b1, rfl, rfl⟩
    · -- m = 2*p*a1^2, n = b1^2
      have h2m : 2 * p * a1 ^ 2 = 2 * (p * a1 ^ 2) := by ring
      have hn_odd : (b1 ^ 2) % 2 = 1 := by
        rcases hpar_mn with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
      have hsub : r ^ 2 + (b1 ^ 2) ^ 2 = (2 * p * a1 ^ 2) ^ 2 := by omega
      have hnm4 := odd_sq_mod_four hn_odd
      have hmm4 : ((2 * p * a1 ^ 2) ^ 2) % 4 = 0 := by
        have : (2 * p * a1 ^ 2) ^ 2 = 4 * (p * a1 ^ 2) ^ 2 := by ring
        omega
      rcases sq_mod_four r with hrm | hrm <;> omega
    · -- m = 2*a1^2, n = p*b1^2
      have hn_odd : (p * b1 ^ 2) % 2 = 1 := by
        rcases hpar_mn with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
      have hsub : r ^ 2 + (p * b1 ^ 2) ^ 2 = (2 * a1 ^ 2) ^ 2 := by omega
      have hnm4 := odd_sq_mod_four hn_odd
      have hmm4 : ((2 * a1 ^ 2) ^ 2) % 4 = 0 := by
        have : (2 * a1 ^ 2) ^ 2 = 4 * a1 ^ 4 := by ring
        omega
      rcases sq_mod_four r with hrm | hrm <;> omega
    · -- m = p * a1^2, n = 2 * b1^2
      have hadd : r ^ 2 + (2 * b1 ^ 2) ^ 2 = (p * a1 ^ 2) ^ 2 := by omega
      have hcop_rn : Nat.Coprime r (2 * b1 ^ 2) := by
        by_contra hnc
        obtain ⟨q, hq, hqg⟩ : ∃ q, q.Prime ∧ q ∣ Nat.gcd r (2 * b1 ^ 2) :=
          ⟨(Nat.gcd r (2 * b1 ^ 2)).minFac, Nat.minFac_prime hnc, Nat.minFac_dvd _⟩
        have hqr : q ∣ r := dvd_trans hqg (Nat.gcd_dvd_left _ _)
        have hqn : q ∣ 2 * b1 ^ 2 := dvd_trans hqg (Nat.gcd_dvd_right _ _)
        have hqm : q ∣ p * a1 ^ 2 :=
          hq.dvd_of_dvd_pow (hadd ▸ dvd_add (dvd_pow hqr (by decide)) (dvd_pow hqn (by decide)))
        have hqd : q ∣ Nat.gcd (p * a1 ^ 2) (2 * b1 ^ 2) := Nat.dvd_gcd hqm hqn
        rw [hcop_mn] at hqd
        exact hq.not_dvd_one hqd
      obtain ⟨α, β, _, _, _, hcop_αβ, _, hsum_m, hlegs2⟩ :=
        pyth_nat_split hr_pos hn0 hm0 hadd hcop_rn
      have h2b_eq : 2 * b1 ^ 2 = 2 * α * β := by
        rcases hlegs2 with ⟨_, h2⟩ | ⟨_, hr2⟩
        · exact h2
        · exfalso
          have hr_odd : r % 2 = 1 := by
            rcases Nat.mod_two_eq_zero_or_one r with h0 | h1'
            · have := even_sq_mod_four h0; omega
            · exact h1'
          have : 2 * α * β = 2 * (α * β) := by ring
          omega
      have hαβ : α * β = b1 ^ 2 := by linarith
      obtain ⟨c, e, rfl, rfl⟩ := coprime_mul_eq_sq hcop_αβ hαβ
      have hcop_ce : Nat.Coprime c e :=
        hcop_αβ.of_dvd (dvd_pow_self c (by decide)) (dvd_pow_self e (by decide))
      exact not_fourth_add_fourth_eq_prime_mul_sq hp8 hcop_ce (by
        calc c ^ 4 + e ^ 4 = (c ^ 2) ^ 2 + (e ^ 2) ^ 2 := by ring
          _ = p * a1 ^ 2 := hsum_m.symm)
    · -- m = a1^2, n = 2 * p * b1^2
      have hb1_pos : 0 < b1 := Nat.pos_of_ne_zero fun h0 => by
        rw [h0] at hn0; simp at hn0
      have hnew_lt : a1 ^ 2 < z0 ^ 2 := by
        rw [hz0_mn]
        have : a1 ^ 2 < (a1 ^ 2) ^ 2 + (2 * p * b1 ^ 2) ^ 2 := by nlinarith only [hm0, hn0]
        nlinarith only [this, hz0]
      have hnew_du : 2 * p * b1 ^ 2 < a1 ^ 2 := hnm
      have hnew_eq : a1 ^ 2 * (a1 ^ 2 - 2 * p * b1 ^ 2) * (a1 ^ 2 + 2 * p * b1 ^ 2) = (a1 * r) ^ 2 := by
        have hle1 : 2 * p * b1 ^ 2 ≤ a1 ^ 2 := le_of_lt hnm
        have hle2 : (2 * p * b1 ^ 2) ^ 2 ≤ (a1 ^ 2) ^ 2 := le_of_lt hle_mn2
        have hfact : (a1 ^ 2 - 2 * p * b1 ^ 2) * (a1 ^ 2 + 2 * p * b1 ^ 2) =
            (a1 ^ 2) ^ 2 - (2 * p * b1 ^ 2) ^ 2 := by
          zify [hle1, hle2]; ring
        calc a1 ^ 2 * (a1 ^ 2 - 2 * p * b1 ^ 2) * (a1 ^ 2 + 2 * p * b1 ^ 2)
            = a1 ^ 2 * ((a1 ^ 2 - 2 * p * b1 ^ 2) * (a1 ^ 2 + 2 * p * b1 ^ 2)) := by ring
          _ = a1 ^ 2 * ((a1 ^ 2) ^ 2 - (2 * p * b1 ^ 2) ^ 2) := by rw [hfact]
          _ = a1 ^ 2 * r ^ 2 := by rw [hr_eq]
          _ = (a1 * r) ^ 2 := by ring
      exact ih (a1 ^ 2) hnew_lt ⟨b1, a1 * r, hb1_pos, hnew_du, hnew_eq⟩

private lemma case_2p_2p2p1 {p z0 z1 z2 w : ℕ} (hp : p.Prime) (hp8 : p % 8 = 5)
    (hz1 : 0 < z1) (hcop : Nat.Coprime (2 * p * z0 ^ 2) w) (hcop_zw : Nat.Coprime z0 w)
    (h1eq : 2 * p * z0 ^ 2 - 2 * p * w ^ 2 = 2 * p * z1 ^ 2)
    (h2eq : 2 * p * z0 ^ 2 + 2 * p * w ^ 2 = z2 ^ 2) : False := by
  have hp2 : p ≠ 2 := by omega
  have h2z2 : 2 ∣ z2 := Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨p * (z0 ^ 2 + w ^ 2), by linarith⟩
  have hpz2 : p ∣ z2 := hp.dvd_of_dvd_pow (n := 2) ⟨2 * (z0 ^ 2 + w ^ 2), by linarith⟩
  have h2pz2 : 2 * p ∣ z2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).mul_dvd_of_dvd_of_dvd h2z2 hpz2
  obtain ⟨k, rfl⟩ := h2pz2
  have hsub : z0 ^ 2 - w ^ 2 = z1 ^ 2 := by
    have : 2 * p * (z0 ^ 2 - w ^ 2) = 2 * p * z1 ^ 2 := by
      rw [Nat.mul_sub_left_distrib]; linarith
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide) hp.pos) this
  have hadd : w ^ 2 + z0 ^ 2 = 2 * (p * k ^ 2) := by
    have : 2 * p * (z0 ^ 2 + w ^ 2) = 2 * p * (2 * p * k ^ 2) := by linarith
    have := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide) hp.pos) this
    linarith
  have hw_odd : w % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one w with hw0 | hw1
    · have h2d : 2 ∣ Nat.gcd (2 * p * z0 ^ 2) w :=
        Nat.dvd_gcd ⟨p * z0 ^ 2, by ring⟩ (Nat.dvd_of_mod_eq_zero hw0)
      rw [hcop] at h2d; omega
    · exact hw1
  have hz0_odd : z0 % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one z0 with h0 | h1'
    · have := even_sq_mod_four h0
      have := odd_sq_mod_four hw_odd
      omega
    · exact h1'
  have hw_lt : w < z0 := by
    have hsq : w ^ 2 < z0 ^ 2 := by
      have : 0 < z1 ^ 2 := by positivity
      omega
    nlinarith only [hsq]
  have h2z1 : 2 ∣ z1 := by
    have := odd_sq_mod_four hz0_odd
    have := odd_sq_mod_four hw_odd
    have h2d : 2 ∣ z1 ^ 2 := by omega
    exact Nat.prime_two.dvd_of_dvd_pow h2d
  obtain ⟨s, rfl⟩ := h2z1
  have hdiff_zw : z0 ^ 2 - w ^ 2 = 2 * (2 * s ^ 2) := by
    have : (2 * s) ^ 2 = 2 * (2 * s ^ 2) := by ring
    omega
  let X := (z0 + w) / 2
  let Y := (z0 - w) / 2
  obtain ⟨hXY_sq, hXY_mul2⟩ := half_sum_diff_identities hw_odd hz0_odd hw_lt hadd hdiff_zw
  have hXY_mul : X * Y = s ^ 2 := by
    change 2 * (X * Y) = 2 * s ^ 2 at hXY_mul2
    omega
  have hcop_XY : Nat.Coprime X Y := by
    by_contra hnc
    obtain ⟨q, hq, hqg⟩ : ∃ q, q.Prime ∧ q ∣ Nat.gcd X Y :=
      ⟨(Nat.gcd X Y).minFac, Nat.minFac_prime hnc, Nat.minFac_dvd _⟩
    have hqX : q ∣ X := dvd_trans hqg (Nat.gcd_dvd_left X Y)
    have hqY : q ∣ Y := dvd_trans hqg (Nat.gcd_dvd_right X Y)
    have hqz0 : q ∣ z0 := by
      have : X + Y = z0 := by omega
      rw [← this]; exact dvd_add hqX hqY
    have hqw : q ∣ w := by
      have : X - Y = w := by omega
      rw [← this]; exact Nat.dvd_sub hqX hqY
    have hqd : q ∣ Nat.gcd z0 w := Nat.dvd_gcd hqz0 hqw
    rw [hcop_zw] at hqd
    exact hq.not_dvd_one hqd
  obtain ⟨a1, b1, ha1_eq, hb1_eq⟩ := coprime_mul_eq_sq hcop_XY hXY_mul
  have hcop_ab : Nat.Coprime a1 b1 :=
    (ha1_eq ▸ hb1_eq ▸ hcop_XY).of_dvd (dvd_pow_self a1 (by decide)) (dvd_pow_self b1 (by decide))
  exact not_fourth_add_fourth_eq_prime_mul_sq hp8 hcop_ab (by
    calc a1 ^ 4 + b1 ^ 4 = (a1 ^ 2) ^ 2 + (b1 ^ 2) ^ 2 := by ring
      _ = X ^ 2 + Y ^ 2 := by rw [← ha1_eq, ← hb1_eq]
      _ = p * k ^ 2 := hXY_sq)

private lemma case_2p_2p2p {p z0 z1 z2 w : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : 5 ≤ p)
    (hz1 : 0 < z1) (hw : 0 < w) (hcop : Nat.Coprime (2 * p * z0 ^ 2) w)
    (h1eq : 2 * p * z0 ^ 2 - 2 * p * w ^ 2 = 2 * z1 ^ 2)
    (h2eq : 2 * p * z0 ^ 2 + 2 * p * w ^ 2 = p * z2 ^ 2)
    (ih : ∀ u' < 2 * p * z0 ^ 2, ¬ HasSol (2 * p) u') : False := by
  have hpz1 : p ∣ z1 := by
    have hdiv : p ∣ 2 * z1 ^ 2 := ⟨2 * z0 ^ 2 - 2 * w ^ 2, by
      have : 2 * p * z0 ^ 2 - 2 * p * w ^ 2 = p * (2 * z0 ^ 2 - 2 * w ^ 2) := by
        have h1' : 2 * p * z0 ^ 2 = p * (2 * z0 ^ 2) := by ring
        have h2' : 2 * p * w ^ 2 = p * (2 * w ^ 2) := by ring
        rw [h1', h2', ← Nat.mul_sub_left_distrib]
      omega⟩
    rcases hp.dvd_mul.mp hdiv with h2 | hz12
    · exact (hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)).elim
    · exact hp.dvd_of_dvd_pow hz12
  obtain ⟨k1, rfl⟩ := hpz1
  have hk10 : 0 < k1 := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hz1
  have h2z2 : 2 ∣ z2 := Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨z0 ^ 2 + w ^ 2, by
    have : p * (2 * (z0 ^ 2 + w ^ 2)) = p * z2 ^ 2 := by linarith
    exact (Nat.eq_of_mul_eq_mul_left hp.pos this).symm⟩
  obtain ⟨t1, rfl⟩ := h2z2
  have hsub : z0 ^ 2 - w ^ 2 = p * k1 ^ 2 := by
    have : 2 * p * (z0 ^ 2 - w ^ 2) = 2 * p * (p * k1 ^ 2) := by
      rw [Nat.mul_sub_left_distrib]
      linarith
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide) hp.pos) this
  have hadd : z0 ^ 2 + w ^ 2 = 2 * t1 ^ 2 := by
    have : 2 * p * (z0 ^ 2 + w ^ 2) = 2 * p * (2 * t1 ^ 2) := by linarith
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide) hp.pos) this
  have hw_odd : w % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one w with hw0 | hw1
    · have h2d : 2 ∣ Nat.gcd (2 * p * z0 ^ 2) w :=
        Nat.dvd_gcd ⟨p * z0 ^ 2, by ring⟩ (Nat.dvd_of_mod_eq_zero hw0)
      rw [hcop] at h2d; omega
    · exact hw1
  have hz0_odd : z0 % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one z0 with h0 | h1'
    · have := even_sq_mod_four h0
      have := odd_sq_mod_four hw_odd
      omega
    · exact h1'
  have h2k1 : 2 ∣ k1 := by
    have hz08 := odd_sq_mod_eight hz0_odd
    have hw8 := odd_sq_mod_eight hw_odd
    have hle : w ^ 2 ≤ z0 ^ 2 := by
      have hp0_pos : 0 < p := hp.pos
      have : 0 < p * k1 ^ 2 := by positivity
      omega
    have h8 : 8 ∣ p * k1 ^ 2 := by omega
    have h2p : 2 ∣ p * k1 ^ 2 := dvd_trans (by decide : 2 ∣ 8) h8
    rcases Nat.prime_two.dvd_mul.mp h2p with h2' | hk2
    · exact (hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2').symm).elim
    · exact Nat.prime_two.dvd_of_dvd_pow hk2
  obtain ⟨k2, rfl⟩ := h2k1
  have hk20 : 0 < k2 := by omega
  have hsub4 : z0 ^ 2 - w ^ 2 = 2 * (2 * p * k2 ^ 2) := by
    have : p * (2 * k2) ^ 2 = 2 * (2 * p * k2 ^ 2) := by ring
    omega
  have hw_lt : w ^ 2 < z0 ^ 2 := by
    have hp0_pos : 0 < p := hp.pos
    have : 0 < 2 * (2 * p * k2 ^ 2) := by positivity
    omega
  have hw2 : 0 < w ^ 2 := by positivity
  have hnew_lt : t1 ^ 2 < 2 * p * z0 ^ 2 := by nlinarith only [hadd, hw_lt, hp5]
  have hnew_du : 2 * p * k2 ^ 2 < t1 ^ 2 := by omega
  have hnew_eq : t1 ^ 2 * (t1 ^ 2 - 2 * p * k2 ^ 2) * (t1 ^ 2 + 2 * p * k2 ^ 2) = (t1 * z0 * w) ^ 2 := by
    have hsub' : t1 ^ 2 - 2 * p * k2 ^ 2 = w ^ 2 := by omega
    have hadd' : t1 ^ 2 + 2 * p * k2 ^ 2 = z0 ^ 2 := by omega
    rw [hsub', hadd']
    ring
  exact ih (t1 ^ 2) hnew_lt ⟨k2, t1 * z0 * w, hk20, hnew_du, hnew_eq⟩

private lemma no_sol_two_prime_five_mod_eight {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 5) :
    ∀ u, ¬ HasSol (2 * p) u := by
  have hp2 : p ≠ 2 := by omega
  have hp4 : p % 4 = 1 := by omega
  have hp5 : 5 ≤ p := by omega
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    rintro ⟨w, a, hw, hdu, heq⟩
    have hcop := coprime_of_minimal_sol (Nat.mul_pos (by decide) hp.pos) ih hw hdu heq
    obtain ⟨c0, c1, c2, z0, z1, z2, t, hsf0, hsf1, hsf2, _, _, _, hz0, hz1, hz2,
      hu_eq, hsub_eq, hadd_eq, hct, hc0_dvd, hc1_dvd, hc2_dvd⟩ :=
      sol_factor_sqfree (Nat.mul_pos (by decide) hp.pos) hw hdu hcop heq
    have hc1_dvd' : c1 ∣ 2 * p := sqfree_dvd_of_prime_dvd hsf1 (Nat.mul_pos (by decide) hp.pos) fun q hq hqc1 => by
      have hdiv : q ∣ 2 * (2 * p) := dvd_trans hqc1 hc1_dvd
      rcases hq.dvd_mul.mp hdiv with h2 | h2p
      · exact dvd_mul_of_dvd_left h2 p
      · exact h2p
    have hc2_dvd' : c2 ∣ 2 * p := sqfree_dvd_of_prime_dvd hsf2 (Nat.mul_pos (by decide) hp.pos) fun q hq hqc2 => by
      have hdiv : q ∣ 2 * (2 * p) := dvd_trans hqc2 hc2_dvd
      rcases hq.dvd_mul.mp hdiv with h2 | h2p
      · exact dvd_mul_of_dvd_left h2 p
      · exact h2p
    have h1eq : c0 * z0 ^ 2 - 2 * p * w ^ 2 = c1 * z1 ^ 2 := hu_eq ▸ hsub_eq
    have h2eq : c0 * z0 ^ 2 + 2 * p * w ^ 2 = c2 * z2 ^ 2 := hu_eq ▸ hadd_eq
    have hcop_zw : Nat.Coprime z0 w :=
      (hu_eq ▸ hcop).of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self z0 (by decide)) c0)
    have hc0_eq := eq_of_dvd_two_prime hp hp2 hc0_dvd
    have hc1_eq := eq_of_dvd_two_prime hp hp2 hc1_dvd'
    have hc2_eq := eq_of_dvd_two_prime hp hp2 hc2_dvd'
    have hpar2 := prime_dvd_two_of_sqfree_mul_sq hsf0 hsf1 hsf2 hct Nat.prime_two
    have hparp := prime_dvd_two_of_sqfree_mul_sq hsf0 hsf1 hsf2 hct hp
    rcases hpar2 with ⟨h20, h21, h22⟩ | ⟨h20, h21, h22⟩ | ⟨h20, h21, h22⟩ | ⟨h20, h21, h22⟩
    · -- Group 4D: 2 divides none of (c0, c1, c2)
      rcases hparp with ⟨hp0, hp1, hp2'⟩ | ⟨hp0, hp1, hp2'⟩ | ⟨hp0, hp1, hp2'⟩ | ⟨hp0, hp1, hp2'⟩
      · -- (1, 1, 1)
        obtain rfl : c0 = 1 := hc0_eq.1 h20 hp0
        obtain rfl : c1 = 1 := hc1_eq.1 h21 hp1
        obtain rfl : c2 = 1 := hc2_eq.1 h22 hp2'
        simp only [one_mul] at h1eq h2eq hu_eq
        have h1add : z1 ^ 2 + 2 * p * w ^ 2 = z0 ^ 2 := by
          have : 2 * p * w ^ 2 < z0 ^ 2 := hu_eq ▸ hdu
          omega
        exact case_2p_111 hp hp8 hz0 hw hcop_zw h1add h2eq (hu_eq ▸ ih)
      · -- (p, p, 1)
        have hce0 : c0 = p := hc0_eq.2.2.1 h20 hp0; subst c0
        have hce1 : c1 = p := hc1_eq.2.2.1 h21 hp1; subst c1
        have hce2 : c2 = 1 := hc2_eq.1 h22 hp2'; subst c2
        simp only [one_mul] at h1eq h2eq
        have hpz2 : p ∣ z2 := hp.dvd_of_dvd_pow (n := 2) ⟨z0 ^ 2 + 2 * w ^ 2, by linarith⟩
        obtain ⟨k, rfl⟩ := hpz2
        have hsum : z0 ^ 2 + 2 * w ^ 2 = p * k ^ 2 := by
          have : p * (z0 ^ 2 + 2 * w ^ 2) = p * (p * k ^ 2) := by linarith
          exact Nat.eq_of_mul_eq_mul_left hp.pos this
        obtain ⟨_, hpw⟩ := dvd_of_dvd_sq_add_two_sq hp hp8 ⟨k ^ 2, hsum⟩
        have hpd : p ∣ Nat.gcd u w := Nat.dvd_gcd (hu_eq ▸ dvd_mul_right p _) hpw
        rw [hcop] at hpd
        exact hp.not_dvd_one hpd
      · -- (p, 1, p)
        have hce0 : c0 = p := hc0_eq.2.2.1 h20 hp0; subst c0
        have hce1 : c1 = 1 := hc1_eq.1 h21 hp1; subst c1
        have hce2 : c2 = p := hc2_eq.2.2.1 h22 hp2'; subst c2
        simp only [one_mul] at h1eq h2eq
        have hpz1 : p ∣ z1 := hp.dvd_of_dvd_pow (n := 2) ⟨z0 ^ 2 - 2 * w ^ 2, by
          have : p * z0 ^ 2 - 2 * p * w ^ 2 = p * (z0 ^ 2 - 2 * w ^ 2) := by
            have : 2 * p * w ^ 2 = p * (2 * w ^ 2) := by ring
            rw [this, ← Nat.mul_sub_left_distrib]
          omega⟩
        obtain ⟨k, rfl⟩ := hpz1
        have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hz1
        have hsub : z0 ^ 2 - 2 * w ^ 2 = p * k ^ 2 := by
          have : p * (z0 ^ 2 - 2 * w ^ 2) = p * (p * k ^ 2) := by
            have : p * z0 ^ 2 - 2 * p * w ^ 2 = p * (z0 ^ 2 - 2 * w ^ 2) := by
              have : 2 * p * w ^ 2 = p * (2 * w ^ 2) := by ring
              rw [this, ← Nat.mul_sub_left_distrib]
            linarith
          exact Nat.eq_of_mul_eq_mul_left hp.pos this
        have hdiv : (p : ℤ) ∣ (z0 : ℤ) ^ 2 - 2 * (w : ℤ) ^ 2 := by
          refine ⟨(k : ℤ) ^ 2, ?_⟩
          have hle : 2 * w ^ 2 ≤ z0 ^ 2 := by
            have hp0_pos : 0 < p := hp.pos
            have : 0 < p * k ^ 2 := by positivity
            omega
          zify [hle] at hsub
          exact hsub
        obtain ⟨_, hpw⟩ := dvd_of_dvd_sq_sub_two_sq hp (Or.inr hp8) hdiv
        have hpd : p ∣ Nat.gcd u w := Nat.dvd_gcd (hu_eq ▸ dvd_mul_right p _) (Int.natCast_dvd_natCast.mp hpw)
        rw [hcop] at hpd
        exact hp.not_dvd_one hpd
      · -- (1, p, p)
        have hce0 : c0 = 1 := hc0_eq.1 h20 hp0; subst c0
        have hce1 : c1 = p := hc1_eq.2.2.1 h21 hp1; subst c1
        have hce2 : c2 = p := hc2_eq.2.2.1 h22 hp2'; subst c2
        simp only [one_mul] at h1eq h2eq hu_eq
        have h1add : p * z1 ^ 2 + 2 * p * w ^ 2 = z0 ^ 2 := by
          have : 2 * p * w ^ 2 < z0 ^ 2 := hu_eq ▸ hdu
          omega
        have hpz0 : p ∣ z0 := hp.dvd_of_dvd_pow (n := 2) ⟨z1 ^ 2 + 2 * w ^ 2, by linarith⟩
        obtain ⟨t1, rfl⟩ := hpz0
        have hsum : z1 ^ 2 + 2 * w ^ 2 = p * t1 ^ 2 := by
          have : p * (z1 ^ 2 + 2 * w ^ 2) = p * (p * t1 ^ 2) := by linarith
          exact Nat.eq_of_mul_eq_mul_left hp.pos this
        obtain ⟨_, hpw⟩ := dvd_of_dvd_sq_add_two_sq hp hp8 ⟨t1 ^ 2, hsum⟩
        have hpd : p ∣ Nat.gcd (p * t1) w := Nat.dvd_gcd (dvd_mul_right p t1) hpw
        rw [hcop_zw] at hpd
        exact hp.not_dvd_one hpd
    · -- Group 4C: 2 divides c0 and c1, not c2
      rcases hparp with ⟨hp0, hp1, hp2'⟩ | ⟨hp0, hp1, hp2'⟩ | ⟨hp0, hp1, hp2'⟩ | ⟨hp0, hp1, hp2'⟩
      · -- (2, 2, 1)
        obtain rfl : c0 = 2 := hc0_eq.2.1 h20 hp0
        obtain rfl : c1 = 2 := hc1_eq.2.1 h21 hp1
        obtain rfl : c2 = 1 := hc2_eq.1 h22 hp2'
        simp only [one_mul] at h1eq h2eq
        have hdiv : (p : ℤ) ∣ (z2 : ℤ) ^ 2 - 2 * (z0 : ℤ) ^ 2 := by
          refine ⟨2 * (w : ℤ) ^ 2, ?_⟩
          have : 2 * (z0 : ℤ) ^ 2 + 2 * (p : ℤ) * (w : ℤ) ^ 2 = (z2 : ℤ) ^ 2 := by exact_mod_cast h2eq
          linarith
        obtain ⟨hpz2, hpz0⟩ := dvd_of_dvd_sq_sub_two_sq hp (Or.inr hp8) hdiv
        obtain ⟨z2', rfl⟩ := Int.natCast_dvd_natCast.mp hpz2
        obtain ⟨z0', rfl⟩ := Int.natCast_dvd_natCast.mp hpz0
        have hpw : p ∣ w := by
          have hpw2 : p ∣ 2 * w ^ 2 := by
            have h1' : p * (2 * z0' ^ 2) + 2 * w ^ 2 = p * z2' ^ 2 := by
              have : p * (p * (2 * z0' ^ 2) + 2 * w ^ 2) = p * (p * z2' ^ 2) := by
                have h2' : 2 * (p * z0') ^ 2 + 2 * p * w ^ 2 = (p * z2') ^ 2 := h2eq
                linarith
              exact Nat.eq_of_mul_eq_mul_left hp.pos this
            have hle : 2 * z0' ^ 2 ≤ z2' ^ 2 := by
              have : p * (2 * z0' ^ 2) ≤ p * z2' ^ 2 := by omega
              exact Nat.le_of_mul_le_mul_left this hp.pos
            refine ⟨z2' ^ 2 - 2 * z0' ^ 2, ?_⟩
            zify [hle] at h1' ⊢
            linarith
          rcases hp.dvd_mul.mp hpw2 with h2 | hw2
          · exact (hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)).elim
          · exact hp.dvd_of_dvd_pow hw2
        have hpd : p ∣ Nat.gcd (p * z0') w := Nat.dvd_gcd (dvd_mul_right p z0') hpw
        rw [hcop_zw] at hpd
        exact hp.not_dvd_one hpd
      · -- (2*p, 2*p, 1)
        have hce0 : c0 = 2 * p := hc0_eq.2.2.2 h20 hp0; subst c0
        have hce1 : c1 = 2 * p := hc1_eq.2.2.2 h21 hp1; subst c1
        have hce2 : c2 = 1 := hc2_eq.1 h22 hp2'; subst c2
        simp only [one_mul] at h1eq h2eq
        exact case_2p_2p2p1 hp hp8 hz1 (hu_eq ▸ hcop) hcop_zw h1eq h2eq
      · -- (2*p, 2, p)
        have hce0 : c0 = 2 * p := hc0_eq.2.2.2 h20 hp0; subst c0
        have hce1 : c1 = 2 := hc1_eq.2.1 h21 hp1; subst c1
        have hce2 : c2 = p := hc2_eq.2.2.1 h22 hp2'; subst c2
        exact case_2p_2p2p hp hp2 hp5 hz1 hw (hu_eq ▸ hcop) h1eq h2eq (hu_eq ▸ ih)
      · -- (2, 2*p, p)
        have hce0 : c0 = 2 := hc0_eq.2.1 h20 hp0; subst c0
        have hce1 : c1 = 2 * p := hc1_eq.2.2.2 h21 hp1; subst c1
        have hce2 : c2 = p := hc2_eq.2.2.1 h22 hp2'; subst c2
        have h1add : 2 * p * z1 ^ 2 + 2 * p * w ^ 2 = 2 * z0 ^ 2 := by
          have : 2 * p * w ^ 2 < 2 * z0 ^ 2 := hu_eq ▸ hdu
          omega
        have hpz0 : p ∣ z0 := by
          have hdiv : p ∣ 2 * z0 ^ 2 := ⟨2 * z1 ^ 2 + 2 * w ^ 2, by linarith⟩
          rcases hp.dvd_mul.mp hdiv with h2 | hz02
          · exact (hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)).elim
          · exact hp.dvd_of_dvd_pow hz02
        obtain ⟨t1, rfl⟩ := hpz0
        have hsum : 2 * p * t1 ^ 2 + 2 * w ^ 2 = z2 ^ 2 := by
          have : p * (2 * p * t1 ^ 2 + 2 * w ^ 2) = p * z2 ^ 2 := by linarith
          exact Nat.eq_of_mul_eq_mul_left hp.pos this
        have hdiv : (p : ℤ) ∣ (z2 : ℤ) ^ 2 - 2 * (w : ℤ) ^ 2 := by
          refine ⟨2 * (t1 : ℤ) ^ 2, ?_⟩
          have : 2 * (p : ℤ) * (t1 : ℤ) ^ 2 + 2 * (w : ℤ) ^ 2 = (z2 : ℤ) ^ 2 := by exact_mod_cast hsum
          linarith
        obtain ⟨_, hpw⟩ := dvd_of_dvd_sq_sub_two_sq hp (Or.inr hp8) hdiv
        have hpd : p ∣ Nat.gcd (p * t1) w := Nat.dvd_gcd (dvd_mul_right p t1) (Int.natCast_dvd_natCast.mp hpw)
        rw [hcop_zw] at hpd
        exact hp.not_dvd_one hpd
    · -- Group 4B: 2 divides c0 and c2, not c1 (kills all 4 p-cases at once)
      obtain ⟨c0', rfl, hc0m⟩ := even_dvd_two_prime hp hp4 hc0_dvd h20
      have hc1m := odd_dvd_two_prime hp hp4 hc1_dvd' h21
      obtain ⟨c2', rfl, hc2m⟩ := even_dvd_two_prime hp hp4 hc2_dvd' h22
      exact mod4_group_4B hp4 hc0m hc1m hc2m (hu_eq ▸ hcop) (hu_eq ▸ hdu) h1eq h2eq
    · -- Group 4A: 2 divides c1 and c2, not c0 (kills all 4 p-cases at once)
      have hc0m := odd_dvd_two_prime hp hp4 hc0_dvd h20
      obtain ⟨c1', rfl, hc1m⟩ := even_dvd_two_prime hp hp4 hc1_dvd' h21
      obtain ⟨c2', rfl, hc2m⟩ := even_dvd_two_prime hp hp4 hc2_dvd' h22
      exact mod4_group_4A hp4 hc0m hc1m hc2m (hu_eq ▸ hcop) (hu_eq ▸ hdu) h1eq h2eq

private lemma hasSol_of_rat_point {d : ℕ} (hd : 0 < d) {x y : ℚ}
    (hy : y ≠ 0) (heq : y ^ 2 = x ^ 3 - (d : ℚ) ^ 2 * x) :
    ∃ u, HasSol d u := by
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at heq
    exact hy heq
  have hpos : ∃ x' y' : ℚ, 0 < x' ∧ y' ≠ 0 ∧ y' ^ 2 = x' ^ 3 - (d : ℚ) ^ 2 * x' := by
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · refine ⟨-((d : ℚ) ^ 2) / x, (d : ℚ) ^ 2 * y / x ^ 2, ?_, ?_, ?_⟩
      · exact div_pos_of_neg_of_neg (neg_lt_zero.mpr (by positivity)) hlt
      · exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hdq) hy) (pow_ne_zero 2 hx0)
      · field_simp
        linear_combination heq
    · exact ⟨x, y, hgt, hy, heq⟩
  obtain ⟨x', y', hx', hy', heq'⟩ := hpos
  have hgt_d : (d : ℚ) < x' := by
    have hy2 : 0 < y' ^ 2 := sq_pos_of_ne_zero hy'
    have hfac : 0 < x' * (x' ^ 2 - (d : ℚ) ^ 2) := by linarith
    have hsq : (d : ℚ) ^ 2 < x' ^ 2 := by nlinarith only [hfac, hx']
    nlinarith only [hsq, hx']
  have hnum_pos : 0 < x'.num := Rat.num_pos.mpr hx'
  let u := x'.num.toNat
  let v := x'.den
  have hu_cast : (u : ℤ) = x'.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
  have hu_pos : 0 < u := by omega
  have hv_pos : 0 < v := x'.pos
  have hcop_uv : Nat.Coprime u v := by
    have hred := x'.reduced
    have : x'.num.natAbs = u := by omega
    rwa [this] at hred
  have hx'_eq : x' = (u : ℚ) / (v : ℚ) := by
    rw [← Rat.num_div_den x', ← hu_cast]
    simp [v]
  let yn := y'.num.natAbs
  let yd := y'.den
  have hyd_pos : 0 < yd := y'.pos
  have hcop_y : Nat.Coprime yn yd := y'.reduced
  have hy'_sq : y' ^ 2 = (yn : ℚ) ^ 2 / (yd : ℚ) ^ 2 := by
    have hy_eq : y' = (y'.num : ℚ) / (yd : ℚ) := (Rat.num_div_den y').symm
    rw [hy_eq, div_pow]
    congr 1
    have : (y'.num : ℚ) ^ 2 = (yn : ℚ) ^ 2 := by
      have : y'.num ^ 2 = ((yn : ℤ) ^ 2) := (Int.natAbs_sq y'.num).symm
      exact_mod_cast this
    exact this
  have hdv_lt : d * v < u := by
    rw [hx'_eq] at hgt_d
    have hvq : (0 : ℚ) < (v : ℚ) := by exact_mod_cast hv_pos
    have : (d : ℚ) * (v : ℚ) < (u : ℚ) := (lt_div_iff₀ hvq).mp hgt_d
    exact_mod_cast this
  have hclear_q : (yn : ℚ) ^ 2 * (v : ℚ) ^ 3 =
      (yd : ℚ) ^ 2 * ((u : ℚ) * ((u : ℚ) - (d : ℚ) * (v : ℚ)) * ((u : ℚ) + (d : ℚ) * (v : ℚ))) := by
    rw [hy'_sq, hx'_eq] at heq'
    have hvq : (v : ℚ) ≠ 0 := by exact_mod_cast hv_pos.ne'
    have hydq : (yd : ℚ) ≠ 0 := by exact_mod_cast hyd_pos.ne'
    field_simp at heq'
    linarith
  have hclear : yn ^ 2 * v ^ 3 = yd ^ 2 * (u * (u - d * v) * (u + d * v)) := by
    have hle : d * v ≤ u := le_of_lt hdv_lt
    have hq_nat : ((yn ^ 2 * v ^ 3 : ℕ) : ℚ) =
        ((yd ^ 2 * (u * (u - d * v) * (u + d * v)) : ℕ) : ℚ) := by
      push_cast [hle]
      exact hclear_q
    exact_mod_cast hq_nat
  have hcop_v_rhs : Nat.Coprime (v ^ 3) (u * (u - d * v) * (u + d * v)) := by
    refine Nat.Coprime.pow_left 3 ?_
    refine (hcop_uv.symm.mul_right ?_).mul_right ?_
    · by_contra hnc
      obtain ⟨q, hq, hqg⟩ : ∃ q, q.Prime ∧ q ∣ Nat.gcd v (u - d * v) :=
        ⟨(Nat.gcd v (u - d * v)).minFac, Nat.minFac_prime hnc, Nat.minFac_dvd _⟩
      have hqv : q ∣ v := dvd_trans hqg (Nat.gcd_dvd_left _ _)
      have hqs : q ∣ u - d * v := dvd_trans hqg (Nat.gcd_dvd_right _ _)
      have hqu : q ∣ u := by
        have : u - d * v + d * v = u := by omega
        rw [← this]; exact dvd_add hqs (dvd_mul_of_dvd_right hqv d)
      have hqd : q ∣ Nat.gcd u v := Nat.dvd_gcd hqu hqv
      rw [hcop_uv] at hqd
      exact hq.not_dvd_one hqd
    · by_contra hnc
      obtain ⟨q, hq, hqg⟩ : ∃ q, q.Prime ∧ q ∣ Nat.gcd v (u + d * v) :=
        ⟨(Nat.gcd v (u + d * v)).minFac, Nat.minFac_prime hnc, Nat.minFac_dvd _⟩
      have hqv : q ∣ v := dvd_trans hqg (Nat.gcd_dvd_left _ _)
      have hqa : q ∣ u + d * v := dvd_trans hqg (Nat.gcd_dvd_right _ _)
      have hqu : q ∣ u := (Nat.dvd_add_left (dvd_mul_of_dvd_right hqv d)).mp hqa
      have hqd : q ∣ Nat.gcd u v := Nat.dvd_gcd hqu hqv
      rw [hcop_uv] at hqd
      exact hq.not_dvd_one hqd
  have hcop_y2 : Nat.Coprime (yn ^ 2) (yd ^ 2) := (hcop_y.pow_left 2).pow_right 2
  have hv3_dvd : v ^ 3 ∣ yd ^ 2 :=
    hcop_v_rhs.dvd_of_dvd_mul_right ⟨yn ^ 2, by linarith⟩
  have hyd2_dvd : yd ^ 2 ∣ v ^ 3 :=
    hcop_y2.symm.dvd_of_dvd_mul_left ⟨u * (u - d * v) * (u + d * v), hclear⟩
  have hv3_eq : v ^ 3 = yd ^ 2 := Nat.dvd_antisymm hv3_dvd hyd2_dvd
  have hprod_eq : u * (u - d * v) * (u + d * v) = yn ^ 2 := by
    rw [← hv3_eq] at hclear
    exact (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < v ^ 3) (by linarith)).symm
  have hv_dvd_yd : v ∣ yd :=
    (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨v, by linarith⟩
  obtain ⟨w, hw_eq⟩ := hv_dvd_yd
  have hv_sq : v = w ^ 2 := by
    have : v ^ 2 * v = v ^ 2 * w ^ 2 := by
      calc v ^ 2 * v = v ^ 3 := by ring
        _ = yd ^ 2 := hv3_eq
        _ = (v * w) ^ 2 := by rw [hw_eq]
        _ = v ^ 2 * w ^ 2 := by ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  have hw_pos : 0 < w := by
    by_contra h0
    have : w = 0 := by omega
    subst this
    simp at hv_sq
    omega
  rw [hv_sq] at hdv_lt hprod_eq
  exact ⟨u, w, yn, hw_pos, hdv_lt, hprod_eq⟩

private lemma point_two_torsion {d : ℕ} (hd : 0 < d) (hno : ∀ u, ¬ HasSol d u)
    (P : (⟨0, 0, 0, -((d : ℚ) ^ 2), 0⟩ : WeierstrassCurve ℚ).toAffine.Point) :
    (2 : ℕ) • P = 0 := by
  rw [two_nsmul]
  rcases P with _ | ⟨x, y, h⟩
  · exact add_zero 0
  · by_cases hy : y = 0
    · apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
      simp [WeierstrassCurve.Affine.negY, hy]
    · exfalso
      have heq : y ^ 2 = x ^ 3 - (d : ℚ) ^ 2 * x := by
        have h1 := h.1
        rw [WeierstrassCurve.Affine.equation_iff] at h1
        simpa [sub_eq_add_neg] using h1
      obtain ⟨u, hsol⟩ := hasSol_of_rat_point hd hy heq
      exact hno u hsol

end CongruentNumberH3

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_odd_R1_H2_R1.H3 := by
  intro d hd P
  rcases hd with rfl | rfl | ⟨hp, hp8⟩ | ⟨p, hp, hp8, rfl⟩
  · exact CongruentNumberH3.point_two_torsion (by decide) CongruentNumberH3.no_sol_one P
  · exact CongruentNumberH3.point_two_torsion (by decide) CongruentNumberH3.no_sol_two P
  · exact CongruentNumberH3.point_two_torsion hp.pos
      (CongruentNumberH3.no_sol_prime_three_mod_eight hp hp8) P
  · exact CongruentNumberH3.point_two_torsion (Nat.mul_pos (by decide) hp.pos)
      (CongruentNumberH3.no_sol_two_prime_five_mod_eight hp hp8) P
