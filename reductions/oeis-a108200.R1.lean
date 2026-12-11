import OMAStatements.S_oeis_a108200
import Mathlib

-- Credit: @para1lel

namespace OMA.R_oeis_a108200_R1

private def oddPartner (p : ℕ) : ℕ := 2 * ((p + (5 * p ^ 2).sqrt) / 4) + 1

private def integerWitness (n p : ℕ) : Prop :=
  p.Prime ∧ 2 < p ∧ (oddPartner p).Prime ∧ p * oddPartner p ≡ 1 [MOD n] ∧
    p * oddPartner p ≤ n ^ (n / 2) * n

private theorem sqrt_bounds {p : ℕ} (hp : p ≠ 0) :
    ((5 * p ^ 2).sqrt : ℝ) < (p : ℝ) * Real.sqrt 5 ∧
    (p : ℝ) * Real.sqrt 5 < ((5 * p ^ 2).sqrt : ℝ) + 1 := by
  have he : Real.sqrt ((5 * p ^ 2 : ℕ) : ℝ) = (p : ℝ) * Real.sqrt 5 := by
    push_cast
    rw [mul_comm (5 : ℝ), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  have hl := Real.nat_sqrt_le_real_sqrt (a := 5 * p ^ 2)
  have hu := Real.real_sqrt_lt_nat_sqrt_succ (a := 5 * p ^ 2)
  rw [he] at hl hu
  have hi : Irrational (Real.sqrt 5) := by
    simpa using (show Nat.Prime 5 by decide).irrational_sqrt
  exact ⟨lt_of_le_of_ne hl ((hi.natCast_mul hp).ne_nat _).symm, hu⟩

/-- Every positive first factor has exactly one odd integer at golden distance less than one. -/
theorem odd_partner_iff {p q : ℕ} (hp : p ≠ 0) (hq : Odd q) :
    |(p : ℝ) * ((1 + Real.sqrt 5) / 2) - (q : ℝ)| < 1 ↔ q = oddPartner p := by
  obtain ⟨j, rfl⟩ := hq
  obtain ⟨hl, hu⟩ := sqrt_bounds hp
  rw [abs_lt]
  push_cast
  constructor
  · rintro ⟨hlo, hhi⟩
    have ha : (4 : ℝ) * j < p + ((5 * p ^ 2).sqrt : ℝ) + 1 := by linarith
    have hb : (p : ℝ) + ((5 * p ^ 2).sqrt : ℝ) < 4 * (j + 1) := by linarith
    have ha' : 4 * j < p + (5 * p ^ 2).sqrt + 1 := by exact_mod_cast ha
    have hb' : p + (5 * p ^ 2).sqrt < 4 * (j + 1) := by exact_mod_cast hb
    unfold oddPartner
    omega
  · intro he
    have ha : 4 * j ≤ p + (5 * p ^ 2).sqrt := by unfold oddPartner at he; omega
    have hb : p + (5 * p ^ 2).sqrt + 1 ≤ 4 * (j + 1) := by unfold oddPartner at he; omega
    have ha' : (4 : ℝ) * j ≤ p + ((5 * p ^ 2).sqrt : ℝ) := by exact_mod_cast ha
    have hb' : (p : ℝ) + ((5 * p ^ 2).sqrt : ℝ) + 1 ≤ 4 * (j + 1) := by exact_mod_cast hb
    constructor <;> linarith

private theorem partner_odd (p : ℕ) : Odd (oddPartner p) :=
  ⟨(p + (5 * p ^ 2).sqrt) / 4, rfl⟩

private theorem partner_gt {p q : ℕ} (hp : 2 ≤ p)
    (h : |(p : ℝ) * ((1 + Real.sqrt 5) / 2) - (q : ℝ)| < 1) : p < q := by
  have hs : 2 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hpc : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hm : 0 < (p : ℝ) * (Real.sqrt 5 - 2) := mul_pos (by linarith) (by linarith)
  have hr : (p : ℝ) < q := by nlinarith [(abs_lt.1 h).2]
  exact_mod_cast hr

private theorem even_prime_pair {q : ℕ} (hq : q.Prime)
    (hd : |(2 : ℝ) * ((1 + Real.sqrt 5) / 2) - (q : ℝ)| < 1) : q = 3 := by
  have hq₂ : 2 < q := partner_gt (p := 2) (by decide) (by simpa using hd)
  have hs : Real.sqrt 5 < 3 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have hq₅ : q < 5 := by
    have hc : (q : ℝ) < 5 := by linarith [(abs_lt.1 hd).1]
    exact_mod_cast hc
  rcases hq.eq_two_or_odd with h | h <;> omega

private theorem product_bound_iff {n k : ℕ} (hn : 0 < n) :
    k < n ^ (n / 2) ↔ k * n + 1 ≤ n ^ (n / 2) * n := by
  constructor
  · intro hk
    have hm := Nat.mul_lt_mul_of_pos_right hk hn
    omega
  · intro hk
    by_contra! h
    have hm := Nat.mul_le_mul_right n h
    omega

private theorem five_case : ∃ k : ℕ, 0 < k ∧ k < 5 ^ (5 / 2) ∧
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k * 5 + 1 = p * q ∧
      |(p : ℝ) * ((1 + Real.sqrt 5) / 2) - (q : ℝ)| < 1 := by
  refine ⟨1, by decide, by decide, 2, 3, by decide, by decide, by decide, ?_⟩
  apply (odd_partner_iff (p := 2) (q := 3) (by decide) ⟨1, rfl⟩).2
  unfold oddPartner
  decide +kernel

/-- Beyond the exceptional modulus five, the exact existence test uses one prime variable. -/
theorem witness_iff {n : ℕ} (hn : 5 < n) :
    (∃ k : ℕ, 0 < k ∧ k < n ^ (n / 2) ∧
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k * n + 1 = p * q ∧
        |(p : ℝ) * ((1 + Real.sqrt 5) / 2) - (q : ℝ)| < 1) ↔
    ∃ p : ℕ, integerWitness n p := by
  have hn₀ : 0 < n := by omega
  constructor
  · rintro ⟨k, hk, hb, p, q, hp, hq, he, hd⟩
    have hpq := partner_gt hp.two_le hd
    have hp2 : 2 < p := by
      by_contra! h
      have hp₂ : p = 2 := le_antisymm h hp.two_le
      subst p
      have hq₃ : q = 3 := even_prime_pair hq (by simpa using hd)
      subst q
      have hm := Nat.mul_le_mul_right n hk
      omega
    have hqo : Odd q := hq.eq_two_or_odd'.resolve_left (by omega)
    have hqp := (odd_partner_iff hp.ne_zero hqo).1 hd
    subst q
    have hm : p * oddPartner p ≡ 1 [MOD n] := by
      rw [← he]
      simp [Nat.ModEq, Nat.add_mod]
    exact ⟨p, hp, hp2, hq, hm, he ▸ (product_bound_iff hn₀).1 hb⟩
  · rintro ⟨p, hp, hp2, hq, hm, hb⟩
    have hprod : 1 < p * oddPartner p := by
      have h := Nat.mul_le_mul hp.two_le hq.two_le
      omega
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hprod.le).1 hm.symm
    have he : k * n + 1 = p * oddPartner p := by rw [Nat.mul_comm k n]; omega
    have hk₀ : 0 < k := by
      by_contra! h
      have hz : k = 0 := by omega
      subst k
      simp at he
      omega
    exact ⟨k, hk₀, (product_bound_iff hn₀).2 (he.symm ▸ hb), p, oddPartner p, hp, hq, he,
      (odd_partner_iff hp.ne_zero (partner_odd p)).2 rfl⟩

/-- Any successful prime search is bounded by the square root of the product bound. -/
theorem search_bound {n p : ℕ} (h : integerWitness n p) :
    p ≤ (n ^ (n / 2) * n).sqrt ∧ p.Coprime n ∧ (oddPartner p).Coprime n := by
  obtain ⟨hp, _, _, hm, hb⟩ := h
  have hlt := partner_gt hp.two_le ((odd_partner_iff hp.ne_zero (partner_odd p)).2 rfl)
  refine ⟨Nat.le_sqrt.2 ((Nat.mul_le_mul_left p hlt.le).trans hb),
    Nat.coprime_of_mul_modEq_one (oddPartner p) hm, Nat.coprime_of_mul_modEq_one p ?_⟩
  simpa [mul_comm] using hm

private def initialWitnesses : Fin 27 → ℕ :=
  ![11, 3, 79, 97, 23, 79, 19, 409, 3, 107, 79, 23, 97, 7, 103, 19, 79, 241, 79, 23,
    409, 97, 19, 1279, 107, 11, 971]

set_option maxRecDepth 2048 in
private theorem finite_cases {n : ℕ} (hn : 5 < n) (hb : n ≤ 32) : ∃ p, integerWitness n p := by
  have h : ∀ i : Fin 27, integerWitness (i.val + 6) (initialWitnesses i) := by
    unfold integerWitness oddPartner initialWitnesses
    decide +kernel
  let i : Fin 27 := ⟨n - 6, by omega⟩
  have he : i.val + 6 = n := by dsimp [i]; omega
  exact ⟨initialWitnesses i, he ▸ h i⟩

/-- The bounded integer prime test succeeds for every even modulus above 32. -/
def H1 : Prop := ∀ n : ℕ, 32 < n → Even n → ∃ p : ℕ,
  let q := 2 * ((p + (5 * p ^ 2).sqrt) / 4) + 1
  p.Prime ∧ 2 < p ∧ q.Prime ∧ p * q ≡ 1 [MOD n] ∧ p * q ≤ n ^ (n / 2) * n

/-- The bounded integer prime test succeeds for every odd modulus above 32. -/
def H2 : Prop := ∀ n : ℕ, 32 < n → Odd n → ∃ p : ℕ,
  let q := 2 * ((p + (5 * p ^ 2).sqrt) / 4) + 1
  p.Prime ∧ 2 < p ∧ q.Prime ∧ p * q ≡ 1 [MOD n] ∧ p * q ≤ n ^ (n / 2) * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a108200.main := by
  intro h1 h2 n hn
  by_cases h5 : n = 5
  · subst n
    exact five_case
  apply (witness_iff (by omega : 5 < n)).2
  by_cases hb : n ≤ 32
  · exact finite_cases (by omega) hb
  rcases Nat.even_or_odd n with hn' | hn'
  · exact h1 n (by omega) hn'
  · exact h2 n (by omega) hn'

/-- Together the two parity cases are equivalent to the original statement. -/
theorem residual_iff : (type_of% @OMA.S_oeis_a108200.main) ↔ H1 ∧ H2 := by
  constructor
  · intro h
    exact ⟨fun n hn _ => (witness_iff (by omega)).1 (h n (by omega)),
      fun n hn _ => (witness_iff (by omega)).1 (h n (by omega))⟩
  · rintro ⟨h1, h2⟩
    exact main h1 h2

end OMA.R_oeis_a108200_R1
