import OMAStatements.S_arxiv_1907_10868

namespace OMA.Aux1907_10868

def Bad (n : ℕ) : Prop := ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ Odd (padicValNat q n)

theorem Bad.ne_zero {n : ℕ} (h : Bad n) : n ≠ 0 := by
  rintro rfl
  obtain ⟨q, _, _, hodd⟩ := h
  simp at hodd

theorem Bad.mul_sq {n : ℕ} (h : Bad n) {d : ℕ} (hd : d ≠ 0) : Bad (n * d ^ 2) := by
  obtain ⟨q, hq, hq4, hodd⟩ := h
  haveI := Fact.mk hq
  refine ⟨q, hq, hq4, ?_⟩
  rw [padicValNat.mul (Bad.ne_zero ⟨q, hq, hq4, hodd⟩) (pow_ne_zero 2 hd), padicValNat.pow d 2]
  exact hodd.add_even (even_two_mul _)

theorem Bad.not_sq {n : ℕ} (h : Bad n) : ¬ ∃ a b : ℕ, n = a ^ 2 + b ^ 2 := by
  intro hab
  have hn := Bad.ne_zero h
  obtain ⟨q, hq, hq4, hodd⟩ := h
  have hpos : 0 < padicValNat q n := by
    rcases Nat.eq_zero_or_pos (padicValNat q n) with h0 | h0
    · rw [h0] at hodd; exact absurd hodd (by decide)
    · exact h0
  haveI := Fact.mk hq
  have hdvd : q ∣ n := dvd_of_one_le_padicValNat hpos
  have hmem : q ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hq, hdvd, hn⟩
  have := Nat.eq_sq_add_sq_iff.1 hab q hmem hq4
  exact (Nat.not_even_iff_odd.2 hodd) this

theorem Bad.not_rat {n : ℕ} (h : Bad n) : ¬ ∃ x y : ℚ, x ^ 2 + y ^ 2 = (n : ℚ) := by
  rintro ⟨x, y, hxy⟩
  set d : ℕ := x.den * y.den with hd
  have hd0 : d ≠ 0 := Nat.mul_ne_zero x.den_nz y.den_nz
  set A : ℤ := x.num * y.den
  set B : ℤ := y.num * x.den
  have hA : (A : ℚ) = x * d := by
    simp only [A, d, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ← Rat.mul_den_eq_num]
    ring
  have hB : (B : ℚ) = y * d := by
    simp only [B, d, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ← Rat.mul_den_eq_num]
    ring
  have hZ : A ^ 2 + B ^ 2 = (n : ℤ) * (d : ℤ) ^ 2 := by
    have : ((A ^ 2 + B ^ 2 : ℤ) : ℚ) = ((n * d ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [hA, hB]
      linear_combination (d : ℚ) ^ 2 * hxy
    exact_mod_cast this
  have hN : n * d ^ 2 = A.natAbs ^ 2 + B.natAbs ^ 2 := by
    have : ((n * d ^ 2 : ℕ) : ℤ) = ((A.natAbs ^ 2 + B.natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs, sq_abs, hZ]
    exact_mod_cast this
  exact (h.mul_sq hd0).not_sq ⟨_, _, hN⟩

theorem bad_of_mod4 {n : ℕ} (hn : n % 4 = 3) : Bad n := by
  by_contra hb
  have hall : ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (padicValNat q n) := by
    intro q hq hq4
    by_contra he
    exact hb ⟨q, Nat.prime_of_mem_primeFactors hq, hq4, Nat.not_even_iff_odd.1 he⟩
  obtain ⟨a, b, hab⟩ := Nat.eq_sq_add_sq_iff.2 hall
  have hA : a ^ 2 % 4 = (a % 4) ^ 2 % 4 := Nat.pow_mod a 2 4
  have hB : b ^ 2 % 4 = (b % 4) ^ 2 % 4 := Nat.pow_mod b 2 4
  generalize a ^ 2 = A2 at hA hab
  generalize b ^ 2 = B2 at hB hab
  have ha : a % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hb' : b % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases (a % 4) <;> interval_cases (b % 4) <;> norm_num at hA hB <;> omega

theorem Bad.mul_coprime {a b : ℕ} (h : Bad a) (hb : b ≠ 0) (hc : Nat.Coprime a b) :
    Bad (a * b) := by
  have ha := h.ne_zero
  obtain ⟨q, hq, hq4, hodd⟩ := h
  haveI := Fact.mk hq
  refine ⟨q, hq, hq4, ?_⟩
  have hpos : 0 < padicValNat q a := by
    rcases Nat.eq_zero_or_pos (padicValNat q a) with h0 | h0
    · rw [h0] at hodd; exact absurd hodd (by decide)
    · exact h0
  have hqa : q ∣ a := dvd_of_one_le_padicValNat hpos
  have hqb : ¬ q ∣ b := fun hqb => by
    have := Nat.Coprime.coprime_dvd_left hqa hc
    exact hq.one_lt.ne' (Nat.Coprime.eq_one_of_dvd this hqb)
  rw [padicValNat.mul ha hb, padicValNat.eq_zero_of_not_dvd hqb, add_zero]
  exact hodd

end OMA.Aux1907_10868

open OMA.S_arxiv_1907_10868 OMA.Aux1907_10868 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1907_10868.main := by
  have hodd : ∀ j, m j % 2 = 1 := by
    intro j
    cases j with
    | zero => simp [m]
    | succ j =>
      rw [m, Finset.prod_nat_mod]
      have : ∀ l : Fin (j + 1), (2 * m l ^ 4 + 1) % 2 = 1 := fun l => by omega
      simp [this]
  have hN4 : ∀ j, (2 * m j ^ 4 + 1) % 4 = 3 := by
    intro j
    have h1 : m j ^ 4 % 2 = 1 := by rw [Nat.pow_mod, hodd j]
    omega
  have hbad : ∀ j, Bad (2 * m j ^ 4 + 1) := fun j => bad_of_mod4 (hN4 j)
  have hcop : ∀ j k, k < j → Nat.Coprime (2 * m j ^ 4 + 1) (2 * m k ^ 4 + 1) := by
    intro j k hkj
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hdvd : (2 * m k ^ 4 + 1) ∣ m (j' + 1) := by
      rw [m]
      exact Finset.dvd_prod_of_mem (fun l : Fin (j' + 1) => 2 * m l ^ 4 + 1)
        (Finset.mem_univ (⟨k, by omega⟩ : Fin (j' + 1)))
    obtain ⟨t, ht⟩ := hdvd
    have e : 2 * m (j' + 1) ^ 4 + 1 = 1 + (2 * (2 * m k ^ 4 + 1) ^ 3 * t ^ 4) *
        (2 * m k ^ 4 + 1) := by rw [ht]; ring
    rw [e, Nat.coprime_add_mul_right_left]
    exact Nat.coprime_one_left _
  refine ⟨fun j ⟨x, y, _, hxy⟩ => (hbad j).not_rat ⟨x, y, hxy⟩, ?_⟩
  rintro j k hjk ⟨x, y, _, hxy⟩
  set Nj := 2 * m j ^ 4 + 1 with hNj
  set Nk := 2 * m k ^ 4 + 1 with hNk
  have hNk0 : (Nk : ℚ) ≠ 0 := by positivity
  have hprod : Bad (Nj * Nk) := by
    rcases lt_or_gt_of_ne hjk with h | h
    · rw [mul_comm]
      exact (hbad k).mul_coprime (by positivity) (hcop k j h)
    · exact (hbad j).mul_coprime (by positivity) (hcop j k h)
  apply hprod.not_rat
  refine ⟨x * Nk, y * Nk, ?_⟩
  have : (x * Nk) ^ 2 + (y * Nk) ^ 2 = (x ^ 2 + y ^ 2) * (Nk : ℚ) ^ 2 := by ring
  rw [this, hxy]
  push_cast
  field_simp
