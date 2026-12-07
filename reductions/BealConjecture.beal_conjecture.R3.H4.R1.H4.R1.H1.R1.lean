import OMAReductions.R_BealConjecture_beal_conjecture_R3_H4_R1_H4_R1

-- Credit: @Cylonyx

/-!
The ramified branch with one exponent equal to five has two different
constraints. For repeated exponent five, cancelling the factor five from
the quintic cofactor gives a congruence modulo the full sum of the bases.
For output exponent five, the two powered summands give a strict bound
on the product of their bases.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H4_R1_H1_R1

private theorem sum_dvd_pow_add_pow {u v p : ℕ} (hp : Odd p) :
    u + v ∣ u ^ p + v ^ p := by
  have hz : ((u + v : ℕ) : ℤ) ∣ (u : ℤ) ^ p - (-(v : ℤ)) ^ p := by
    simpa [Int.natCast_add, sub_neg_eq_add] using
      sub_dvd_pow_sub_pow (u : ℤ) (-(v : ℤ)) p
  rw [hp.neg_pow, sub_neg_eq_add] at hz
  exact_mod_cast hz

private theorem quintic_congruence {u v r t : ℕ} (hpos : 0 < u + v)
    (h5 : 5 ∣ u + v) (he : (u ^ 5 + v ^ 5) / (u + v) = 5 * t ^ r) :
    (u * v) ^ 2 ≡ t ^ r [MOD u + v] := by
  let L := u + v
  have hprod : u ^ 5 + v ^ 5 = L * (5 * t ^ r) := by
    rw [← he]
    exact (Nat.mul_div_cancel' (sum_dvd_pow_add_pow (by decide))).symm
  have hpol : L * (5 * t ^ r + 5 * (u * v) * L ^ 2) =
      L * (L ^ 4 + 5 * (u * v) ^ 2) := by
    rw [Nat.mul_add, ← hprod]
    dsimp [L]
    ring
  have hpol' : (5 : ℤ) * (t : ℤ) ^ r + 5 * ((u : ℤ) * v) * (L : ℤ) ^ 2 =
      (L : ℤ) ^ 4 + 5 * ((u : ℤ) * v) ^ 2 := by
    exact_mod_cast Nat.eq_of_mul_eq_mul_left hpos hpol
  obtain ⟨j, hj⟩ := h5
  have hj' : (L : ℤ) = 5 * (j : ℤ) := by exact_mod_cast hj
  apply Nat.modEq_iff_dvd.mpr
  have hdiv : (L : ℤ) ∣ (t : ℤ) ^ r - ((u : ℤ) * v) ^ 2 := by
    refine ⟨(j : ℤ) * (L : ℤ) ^ 2 - (u : ℤ) * v * L, ?_⟩
    apply mul_left_cancel₀ (a := (5 : ℤ)) (by decide)
    linear_combination hpol' + (L : ℤ) ^ 3 * hj'
  exact_mod_cast hdiv

private theorem bound_with_fifth_power {u v C p : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hC : 0 < C) (hp : 7 ≤ p)
    (he : u ^ p + v ^ p = C ^ 5) : (u * v) ^ 2 < C ^ 3 := by
  have hu' : u ^ p < C ^ 5 := by have := pow_pos hv p; omega
  have hv' : v ^ p < C ^ 5 := by have := pow_pos hu p; omega
  have hprod : (u * v) ^ p < C ^ 10 := by
    rw [mul_pow, show (10 : ℕ) = 5 + 5 by decide, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hu' hv'
  apply (Nat.pow_lt_pow_iff_left (by omega : p ≠ 0)).mp
  calc
    ((u * v) ^ 2) ^ p = ((u * v) ^ p) ^ 2 := pow_right_comm _ _ _
    _ < (C ^ 10) ^ 2 := Nat.pow_lt_pow_left hprod (by decide)
    _ = C ^ 20 := (pow_mul _ _ _).symm
    _ ≤ C ^ (3 * p) := Nat.pow_le_pow_right hC (by omega)
    _ = (C ^ 3) ^ p := pow_mul _ _ _

/-- The repeated exponent is five, with the divided cofactor congruence. -/
def H1 : Prop :=
  ∀ u v r s t : ℕ, 0 < u → 0 < v → u.Coprime v →
    r.Prime → 5 ≤ r → r ≠ 5 →
    5 ∣ u + v → 5 ∣ s → 5 ^ (r - 1) ∣ u + v → (u + v) * 5 = s ^ r →
    5 ≤ s → ¬ 5 ∣ t → 11 ≤ t → t % 10 = 1 → t % 2 = 1 →
    u.Coprime s → v.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 10 ∣ q - 1) →
    5 ^ 5 * t ^ r < (s ^ 4) ^ r → t < s ^ 4 →
    (s ^ 4) ^ r ≤ 2 ^ 4 * 5 ^ 5 * t ^ r →
    ((u % 2 = 1 ∧ v % 2 = 1 ∧ 2 ∣ s ∧ 2 ^ r ∣ u + v ∧ 32 ∣ u + v) ∨
      (u % 2 ≠ v % 2 ∧ s % 2 = 1)) →
    (u * v) ^ 2 ≡ t ^ r [MOD u + v] →
    (u ^ 5 + v ^ 5) / (u + v) ≠ 5 * t ^ r

/-- The output exponent is five, with a strict product bound. -/
def H2 : Prop :=
  ∀ u v p s t : ℕ, 0 < u → 0 < v → u.Coprime v → p.Prime → 7 ≤ p →
    p ∣ u + v → p ∣ s → p ^ 4 ∣ u + v → (u + v) * p = s ^ 5 →
    p ≤ s → ¬ p ∣ t → 2 * p + 1 ≤ t → t % (2 * p) = 1 → t % 2 = 1 →
    u.Coprime s → v.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    p ^ p * t ^ 5 < (s ^ (p - 1)) ^ 5 → t < s ^ (p - 1) →
    (s ^ (p - 1)) ^ 5 ≤ 2 ^ (p - 1) * p ^ p * t ^ 5 →
    ((u % 2 = 1 ∧ v % 2 = 1 ∧ 2 ∣ s ∧ 2 ^ 5 ∣ u + v ∧ 32 ∣ u + v) ∨
      (u % 2 ≠ v % 2 ∧ s % 2 = 1)) →
    (u * v) ^ 2 < (s * t) ^ 3 →
    (u ^ p + v ^ p) / (u + v) ≠ p * t ^ 5

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H4_R1.H1 := by
  intro h1 h2 u v p r s t hu hv huv hp hp5 hr hr5 hne hf hsum hsp hdp hlin hs htp ht htmod hto
    hus hvs hst hts hlower htlt hupper hpar he
  rcases hf with h | h
  · subst p
    exact h1 u v r s t hu hv huv hr hr5 hne hsum hsp hdp hlin hs htp ht htmod hto hus hvs hst
      hts hlower htlt hupper hpar (quintic_congruence (by omega) hsum he) he
  · subst r
    have hod := hp.odd_of_ne_two (by omega)
    have hp7 : 7 ≤ p := by
      have := Nat.odd_iff.mp hod
      omega
    have hprod : u ^ p + v ^ p = (s * t) ^ 5 := by
      calc
        u ^ p + v ^ p = (u + v) * (p * t ^ 5) := by
          rw [← he]
          exact (Nat.mul_div_cancel' (sum_dvd_pow_add_pow hod)).symm
        _ = (s * t) ^ 5 := by rw [← mul_assoc, hlin, mul_pow]
    have hbound := bound_with_fifth_power hu hv (Nat.mul_pos (by omega) (by omega)) hp7 hprod
    exact h2 u v p s t hu hv huv hp hp7 hsum hsp hdp hlin hs htp ht htmod hto hus hvs hst
      hts hlower htlt hupper hpar hbound he

end OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H4_R1_H1_R1
