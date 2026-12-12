import OMAStatements.S_mse_698138
import Mathlib

-- Every factor of a number prime to 6 is ≡ ±1 (mod 6). So 6k + 1 is composite exactly when
-- 6k + 1 = (6a + 1)(6b + 1) or (6a - 1)(6b - 1), i.e. k = 6ab + a + b or 6ab - a - b, and
-- 6k - 1 is composite exactly when 6k - 1 = (6a + 1)(6b - 1), i.e. k = 6ab + a - b or 6ab - a + b
-- (a, b ≥ 1). Primes in ℤ are read through the absolute value.

namespace OMA.Proof_mse_698138

open OMA.S_mse_698138

theorem split (n : ℕ) (hn : 2 ≤ n) (hnp : ¬ n.Prime) : ∃ d e : ℕ, 2 ≤ d ∧ 2 ≤ e ∧ d * e = n := by
  refine ⟨n.minFac, n / n.minFac, ?_, ?_, Nat.mul_div_cancel' (Nat.minFac_dvd n)⟩
  · exact (Nat.minFac_prime (by omega)).two_le
  · have hlt : n.minFac < n := (Nat.not_prime_iff_minFac_lt hn).1 hnp
    have hpos : 0 < n.minFac := Nat.minFac_pos n
    rw [Nat.le_div_iff_mul_le hpos]
    have := Nat.minFac_le_div (by omega : 0 < n) hnp
    have hsq : n.minFac * n.minFac ≤ n := by
      calc n.minFac * n.minFac ≤ n.minFac * (n / n.minFac) := Nat.mul_le_mul_left _ this
        _ = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    nlinarith [(Nat.minFac_prime (by omega : n ≠ 1)).two_le]

/-- Residues of a factorisation `d * e` with `d, e ≥ 2` of a number `6 K + c`. -/
theorem residues (d e K c : ℕ) (hc : c < 6) (h : d * e = 6 * K + c) :
    (d % 6) * (e % 6) % 6 = c := by
  rw [← Nat.mul_mod, h]; omega

theorem int_prime_iff (m : ℕ) : Prime (m : ℤ) ↔ m.Prime := by
  rw [Int.prime_iff_natAbs_prime]; simp

theorem plus (K : ℕ) (hK : 1 ≤ K) (h : ¬ (6 * K + 1).Prime) :
    ∃ A B : ℕ, 1 ≤ A ∧ 1 ≤ B ∧
      ((K : ℤ) = 6 * A * B + A + B ∨ (K : ℤ) = 6 * A * B - A - B) := by
  obtain ⟨d, e, hd, he, hde⟩ := split (6 * K + 1) (by omega) h
  have hr := residues d e K 1 (by norm_num) hde
  have dd := Nat.div_add_mod d 6
  have ed := Nat.div_add_mod e 6
  have r6 := Nat.mod_lt d (by norm_num : 6 > 0)
  have s6 := Nat.mod_lt e (by norm_num : 6 > 0)
  have hde' : ((d : ℤ)) * e = 6 * K + 1 := by exact_mod_cast hde
  generalize d % 6 = r at hr dd r6
  generalize e % 6 = t at hr ed s6
  generalize hA0 : d / 6 = A0 at dd
  generalize hB0 : e / 6 = B0 at ed
  interval_cases r <;> interval_cases t <;> simp at hr
  · refine ⟨A0, B0, by omega, by omega, Or.inl ?_⟩
    have e1 : (d : ℤ) = 6 * (A0 : ℕ) + 1 := by exact_mod_cast dd.symm
    have e2 : (e : ℤ) = 6 * (B0 : ℕ) + 1 := by exact_mod_cast ed.symm
    rw [e1, e2] at hde'; ring_nf at hde'; linarith
  · refine ⟨A0 + 1, B0 + 1, by omega, by omega, Or.inr ?_⟩
    have e1 : (d : ℤ) = 6 * (A0 : ℕ) + 5 := by exact_mod_cast dd.symm
    have e2 : (e : ℤ) = 6 * (B0 : ℕ) + 5 := by exact_mod_cast ed.symm
    rw [e1, e2] at hde'
    apply (mul_right_inj' (show (6 : ℤ) ≠ 0 by norm_num)).1
    push_cast
    first | linear_combination hde' | linear_combination -hde'

theorem minus (K : ℕ) (hK : 1 ≤ K) (h : ¬ (6 * (K - 1) + 5).Prime) :
    ∃ A B : ℕ, 1 ≤ A ∧ 1 ≤ B ∧
      ((K : ℤ) = 6 * A * B + A - B ∨ (K : ℤ) = 6 * A * B - A + B) := by
  obtain ⟨d, e, hd, he, hde⟩ := split (6 * (K - 1) + 5) (by omega) h
  have hr := residues d e (K - 1) 5 (by norm_num) hde
  have dd := Nat.div_add_mod d 6
  have ed := Nat.div_add_mod e 6
  have r6 := Nat.mod_lt d (by norm_num : 6 > 0)
  have s6 := Nat.mod_lt e (by norm_num : 6 > 0)
  have hde' : ((d : ℤ)) * e = 6 * K - 1 := by
    have : ((d * e : ℕ) : ℤ) = ((6 * (K - 1) + 5 : ℕ) : ℤ) := by rw [hde]
    push_cast [Nat.cast_sub hK] at this; linarith
  generalize d % 6 = r at hr dd r6
  generalize e % 6 = t at hr ed s6
  generalize hA0 : d / 6 = A0 at dd
  generalize hB0 : e / 6 = B0 at ed
  interval_cases r <;> interval_cases t <;> simp at hr
  · refine ⟨A0, B0 + 1, by omega, by omega, Or.inr ?_⟩
    have e1 : (d : ℤ) = 6 * (A0 : ℕ) + 1 := by exact_mod_cast dd.symm
    have e2 : (e : ℤ) = 6 * (B0 : ℕ) + 5 := by exact_mod_cast ed.symm
    rw [e1, e2] at hde'
    apply (mul_right_inj' (show (6 : ℤ) ≠ 0 by norm_num)).1
    push_cast
    first | linear_combination hde' | linear_combination -hde'
  · refine ⟨A0 + 1, B0, by omega, by omega, Or.inl ?_⟩
    have e1 : (d : ℤ) = 6 * (A0 : ℕ) + 5 := by exact_mod_cast dd.symm
    have e2 : (e : ℤ) = 6 * (B0 : ℕ) + 1 := by exact_mod_cast ed.symm
    rw [e1, e2] at hde'
    apply (mul_right_inj' (show (6 : ℤ) ≠ 0 by norm_num)).1
    push_cast
    first | linear_combination hde' | linear_combination -hde'

theorem not_prime_of (n x y : ℕ) (hx : 2 ≤ x) (hy : 2 ≤ y) (h : n = x * y) : ¬ n.Prime := by
  rw [h, Nat.prime_mul_iff]; omega

theorem main_proof : ∀ (k : ℤ), 0 < k →
    ((Prime (6*k-1) ∧ Prime (6*k+1)) ↔ ¬ excluded k) := by
  intro k hk
  obtain ⟨K, rfl⟩ : ∃ K : ℕ, k = K := ⟨k.toNat, by omega⟩
  have hK : 1 ≤ K := by omega
  have e1 : (6 * (K : ℤ) + 1) = ((6 * K + 1 : ℕ) : ℤ) := by push_cast; ring
  have e2 : (6 * (K : ℤ) - 1) = ((6 * (K - 1) + 5 : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hK]; ring
  rw [e1, e2, int_prime_iff, int_prime_iff]
  constructor
  · rintro ⟨hm, hp⟩ ⟨a, b, ha, hb, h | h | h | h⟩
    · obtain ⟨A, rfl⟩ : ∃ A : ℕ, a = A := ⟨a.toNat, by omega⟩
      obtain ⟨B, rfl⟩ : ∃ B : ℕ, b = B := ⟨b.toNat, by omega⟩
      refine not_prime_of _ (6 * A + 1) (6 * B + 1) (by omega) (by omega) ?_ hp
      zify; rw [h]; ring
    · obtain ⟨A, rfl⟩ : ∃ A : ℕ, a = A := ⟨a.toNat, by omega⟩
      obtain ⟨B, rfl⟩ : ∃ B : ℕ, b = B := ⟨b.toNat, by omega⟩
      refine not_prime_of _ (6 * (A - 1) + 5) (6 * (B - 1) + 5) (by omega) (by omega) ?_ hp
      have hA : 1 ≤ A := by omega
      have hB : 1 ≤ B := by omega
      zify [hA, hB]; rw [h]; ring
    · obtain ⟨A, rfl⟩ : ∃ A : ℕ, a = A := ⟨a.toNat, by omega⟩
      obtain ⟨B, rfl⟩ : ∃ B : ℕ, b = B := ⟨b.toNat, by omega⟩
      refine not_prime_of _ (6 * (A - 1) + 5) (6 * B + 1) (by omega) (by omega) ?_ hm
      have hA : 1 ≤ A := by omega
      zify [hA, hK]; rw [h]; ring
    · obtain ⟨A, rfl⟩ : ∃ A : ℕ, a = A := ⟨a.toNat, by omega⟩
      obtain ⟨B, rfl⟩ : ∃ B : ℕ, b = B := ⟨b.toNat, by omega⟩
      refine not_prime_of _ (6 * A + 1) (6 * (B - 1) + 5) (by omega) (by omega) ?_ hm
      have hB : 1 ≤ B := by omega
      zify [hB, hK]; rw [h]; ring
  · intro hne
    constructor
    · by_contra hm
      obtain ⟨A, B, hA, hB, h | h⟩ := minus K hK hm
      · exact hne ⟨A, B, by omega, by omega, Or.inr (Or.inr (Or.inl h))⟩
      · exact hne ⟨A, B, by omega, by omega, Or.inr (Or.inr (Or.inr h))⟩
    · by_contra hp
      obtain ⟨A, B, hA, hB, h | h⟩ := plus K hK hp
      · exact hne ⟨A, B, by omega, by omega, Or.inl h⟩
      · exact hne ⟨A, B, by omega, by omega, Or.inr (Or.inl h)⟩

end OMA.Proof_mse_698138

open OMA.Proof_mse_698138 in
theorem OMA.solution : type_of% @OMA.S_mse_698138.main := main_proof
