import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1
import Mathlib

/-!
# Off-diagonal unramified cyclotomic step: 2k | l - 1, r=4 mod-8 closure, and signature split

Reduction BealConjecture.beal_conjecture.R3.H3.R1.H1.R1.H3.R1 of step
BealConjecture.beal_conjecture.R3.H3.R1.H1.R1.H3.

For any coprime positive solution (a ^ k + b ^ k) / (a + b) = t ^ r with a + b = s ^ r,
not k | a + b, r != k, k odd prime (k != 7), r = 4 or r odd prime:
- H1 proves unconditionally:
  * 2 <= s, s.Coprime t, not k | s, Odd t.
  * Every prime l | t satisfies 2 * k | l - 1, hence 2 * k + 1 <= t, t % (2 * k) = 1,
    and t ^ r % (2 * k) = 1.
  * Taylor congruence: (s ^ r : Z) | t ^ r - k * a ^ (k - 1).
  * Quartic mod-8 closure: when r = 4 and 2 | s, k % 8 = 1 (eliminating all even-s
    quartic solutions for 3/4 of all primes, including k = 3, 5, 11, 13, 19, 23, ...).
  * Odd-r 2-adic/mod-8 obstruction: when Odd r and 2 | s, 2 ^ r | a + b and t % 8 = k % 8.
- H2 isolates k = 3 (signature (3, 3, r) with r = 4 or r >= 5 prime) with all obstructions.
- H3 isolates k >= 5 with r in {3, 4} (Darmon-Merel signatures (k, k, 3) and (k, k, 4)).
- H4 isolates distinct primes k, r >= 5 (k != 7, r != k) with all proven obstructions.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H3_R1

/-- Unconditional cyclotomic prime-divisor congruence, Taylor congruence, r = 4 mod-8
closure (r = 4 -> 2 | s -> k % 8 = 1), and odd-r mod-8 obstructions. -/
def H1 : Prop :=
  ∀ a b k r s t : ℕ, 0 < a → 0 < b → a.Coprime b → k.Prime → Odd k →
    (r = 4 ∨ (r.Prime ∧ Odd r)) → ¬ k ∣ a + b → a + b = s ^ r → 2 ≤ t →
    (a ^ k + b ^ k) / (a + b) = t ^ r →
    2 ≤ s ∧ 2 * k + 1 ≤ t ∧ t % (2 * k) = 1 ∧ t ^ r % (2 * k) = 1 ∧
    Odd t ∧ s.Coprime t ∧ ¬ k ∣ s ∧
    (∀ l : ℕ, l.Prime → l ∣ t → 2 * k ∣ l - 1) ∧
    ((s ^ r : ℕ) : ℤ) ∣ (t : ℤ) ^ r - (k : ℤ) * (a : ℤ) ^ (k - 1) ∧
    (r = 4 → 2 ∣ s → k % 8 = 1) ∧
    (Odd r → 2 ∣ s → 2 ^ r ∣ a + b ∧ t % 8 = k % 8)

/-- Cubic off-diagonal branch k = 3 (signature (3, 3, r), r = 4 or r >= 5 prime). -/
def H2 : Prop :=
  ∀ a b r s t : ℕ, 0 < a → 0 < b → a.Coprime b →
    (r = 4 ∨ (r.Prime ∧ 5 ≤ r)) → ¬ 3 ∣ a + b → a + b = s ^ r →
    2 ≤ s → 7 ≤ t → t % 6 = 1 → t ^ r % 6 = 1 → Odd t → s.Coprime t → ¬ 3 ∣ s →
    (∀ l : ℕ, l.Prime → l ∣ t → 6 ∣ l - 1) →
    ((s ^ r : ℕ) : ℤ) ∣ (t : ℤ) ^ r - 3 * (a : ℤ) ^ 2 →
    (r = 4 → Odd s) →
    (Odd r → 2 ∣ s → 2 ^ r ∣ a + b ∧ t % 8 = 3) →
    (a ^ 3 + b ^ 3) / (a + b) ≠ t ^ r

/-- Darmon-Merel off-diagonal branch k >= 5 (k != 7) with r in {3, 4}. -/
def H3 : Prop :=
  ∀ a b k r s t : ℕ, 0 < a → 0 < b → a.Coprime b → k.Prime → 5 ≤ k → k ≠ 7 →
    (r = 3 ∨ r = 4) → ¬ k ∣ a + b → a + b = s ^ r →
    2 ≤ s → 2 * k + 1 ≤ t → t % (2 * k) = 1 → t ^ r % (2 * k) = 1 →
    Odd t → s.Coprime t → ¬ k ∣ s →
    (∀ l : ℕ, l.Prime → l ∣ t → 2 * k ∣ l - 1) →
    ((s ^ r : ℕ) : ℤ) ∣ (t : ℤ) ^ r - (k : ℤ) * (a : ℤ) ^ (k - 1) →
    (r = 4 → 2 ∣ s → k % 8 = 1) →
    (r = 3 → 2 ∣ s → 8 ∣ a + b ∧ t % 8 = k % 8) →
    (a ^ k + b ^ k) / (a + b) ≠ t ^ r

/-- Distinct primes k, r >= 5 (k != 7, r != k) carrying all proven obstructions. -/
def H4 : Prop :=
  ∀ a b k r s t : ℕ, 0 < a → 0 < b → a.Coprime b → k.Prime → 5 ≤ k → k ≠ 7 →
    r.Prime → 5 ≤ r → r ≠ k → ¬ k ∣ a + b → a + b = s ^ r →
    2 ≤ s → 2 * k + 1 ≤ t → t % (2 * k) = 1 → t ^ r % (2 * k) = 1 →
    Odd t → s.Coprime t → ¬ k ∣ s →
    (∀ l : ℕ, l.Prime → l ∣ t → 2 * k ∣ l - 1) →
    ((s ^ r : ℕ) : ℤ) ∣ (t : ℤ) ^ r - (k : ℤ) * (a : ℤ) ^ (k - 1) →
    (2 ∣ s → 2 ^ r ∣ a + b ∧ t % 8 = k % 8) →
    (a ^ k + b ^ k) / (a + b) ≠ t ^ r

theorem main : H1 → H2 → H3 → H4 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 a b k r s t ha hb hab hk hko hk7 hr hkn hs hrk ht2 heq
  obtain ⟨hs2, htge, htmod, htrmod, htodd, hst, hnks, hl2k, htay, hr4, h2s⟩ :=
    h1 a b k r s t ha hb hab hk hko hr hkn hs ht2 heq
  by_cases hk3 : k = 3
  · subst hk3
    have hr' : r = 4 ∨ (r.Prime ∧ 5 ≤ r) := by
      rcases hr with rfl | ⟨hrp, hro⟩
      · exact Or.inl rfl
      · right; refine ⟨hrp, ?_⟩
        obtain ⟨m, hm⟩ := hro; have := hrp.two_le; omega
    have hr4s : r = 4 → Odd s := fun h4 => by
      by_contra hns
      have h2s' := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hns)
      have := hr4 h4 h2s'
      omega
    exact h2 a b r s t ha hb hab hr' hkn hs hs2 htge htmod htrmod htodd hst hnks hl2k htay hr4s h2s heq
  · have hk5 : 5 ≤ k := by obtain ⟨m, hm⟩ := hko; have := hk.two_le; omega
    rcases hr with rfl | ⟨hrp, hro⟩
    · exact h3 a b k 4 s t ha hb hab hk hk5 hk7 (Or.inr rfl) hkn hs hs2 htge htmod htrmod
        htodd hst hnks hl2k htay hr4 (fun h => by omega) heq
    · by_cases hr3 : r = 3
      · subst hr3
        exact h3 a b k 3 s t ha hb hab hk hk5 hk7 (Or.inl rfl) hkn hs hs2 htge htmod htrmod
          htodd hst hnks hl2k htay (fun h => by omega) (fun _ h2s' => h2s ⟨1, rfl⟩ h2s') heq
      · have hr5 : 5 ≤ r := by obtain ⟨m, hm⟩ := hro; have := hrp.two_le; omega
        exact h4 a b k r s t ha hb hab hk hk5 hk7 hrp hr5 hrk hkn hs hs2 htge htmod htrmod
          htodd hst hnks hl2k htay (h2s hro) heq

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H3_R1
