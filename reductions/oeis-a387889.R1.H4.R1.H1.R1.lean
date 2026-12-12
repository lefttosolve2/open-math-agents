import OMAReductions.R_oeis_a387889_R1_H4_R1
import Mathlib

-- Reduction oeis-a387889.R1.H4.R1.H1.R1
-- Credit: @neurofoo
-- Source: https://oeis.org/A387889

/-!
# A six-unit gap forces a sparse rational approximation

Extract prime exponents and put the larger one first, writing p = kq + r.
The candidates have relatively prime bases. In the square case the base of
the odd power is 7 or 19 modulo 24, according to the sign of the gap.

Put D = a^k and let u be the positive qth root of a^r. The fraction b/D
has small linear error. Any different c/d with no greater linear error must
satisfy 6(d+D) ≥ b^(q-1)+(Du)^(q-1). This follows from the integer determinant,
using both end terms of the divided difference. For q ≥ 3 and b ≥ 13,
this rules out even competing denominators up to b^(q-1)/12.
-/

namespace OMA.R_oeis_a387889_R1_H4_R1_H1_R1

open OMA.S_oeis_a387889

lemma prime_power_form {n : ℕ} (hn : PerfectPower n) :
    ∃ a p : ℕ, 2 ≤ a ∧ p.Prime ∧ n = a ^ p := by
  obtain ⟨b, e, hb, he, h⟩ := hn
  have hp := Nat.minFac_prime (show e ≠ 1 by omega)
  obtain ⟨k, hk⟩ := Nat.minFac_dvd e
  have hk1 : 1 ≤ k := by
    by_contra! h0
    have : k = 0 := by omega
    rw [this, mul_zero] at hk
    omega
  refine ⟨b ^ k, e.minFac, ?_, hp, ?_⟩
  · exact hb.trans (by simpa using Nat.pow_le_pow_right (show 0 < b by omega) hk1)
  · rw [← pow_mul, mul_comm k, ← hk, h]

set_option maxHeartbeats 500000 in
lemma wide {a b q : ℕ} (hq : 2 ≤ q) (ha : 121 < a ^ q)
    (h : a ^ q + 6 = b ^ q) : False := by
  have hab : a + 1 ≤ b := by
    by_contra! hn
    have := Nat.pow_le_pow_left (show b ≤ a by omega) q
    omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hq
  have hpow : a ^ (2 + j) = a * a ^ (1 + j) := by
    rw [pow_add _ 2 j, pow_add _ 1 j, pow_one, pow_two, mul_assoc]
  have hpos : 0 < a := by
    by_contra! hz
    have : a = 0 := by omega
    rw [hpow, this, zero_mul] at ha
    omega
  have hlarge : 6 < a ^ (1 + j) := by
    by_contra! hs
    have hle : a ≤ a ^ (1 + j) := by
      simpa using Nat.pow_le_pow_right hpos (show 1 ≤ 1 + j by omega)
    rw [hpow] at ha
    have := Nat.mul_le_mul (hle.trans hs) hs
    omega
  have hle := Nat.mul_le_mul hab (Nat.pow_le_pow_left (show a ≤ b by omega) (1 + j))
  have hb : b ^ (2 + j) = b * b ^ (1 + j) := by
    rw [pow_add _ 2 j, pow_add _ 1 j, pow_one, pow_two, mul_assoc]
  rw [hpow, hb] at h
  rw [add_mul, one_mul] at hle
  omega

lemma coprime_bases {a b p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (h : a ^ p + 6 = b ^ q ∨ b ^ q + 6 = a ^ p) : a.Coprime b := by
  let g := Nat.gcd a b
  have ha : g ^ 2 ∣ a ^ p := by
    refine dvd_trans ?_ (Nat.pow_dvd_pow a hp)
    rw [pow_two, pow_two]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_left a b)
  have hb : g ^ 2 ∣ b ^ q := by
    refine dvd_trans ?_ (Nat.pow_dvd_pow b hq)
    rw [pow_two, pow_two]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_right a b)
  have hd : g ^ 2 ∣ 6 := by
    rcases h with h | h
    · rw [← h] at hb
      exact (Nat.dvd_add_right ha).mp hb
    · rw [← h] at ha
      exact (Nat.dvd_add_right hb).mp ha
  have hl := Nat.le_of_dvd (by decide : 0 < 6) hd
  have hlt : g < 3 := by
    by_contra! hn
    have := Nat.pow_le_pow_left hn 2
    omega
  change g = 1
  rcases (show g = 0 ∨ g = 1 ∨ g = 2 by omega) with hg | hg | hg
  · rw [hg] at hd
    norm_num at hd
  · exact hg
  · rw [hg] at hd
    norm_num at hd

set_option maxHeartbeats 500000 in
lemma unit_square {a b p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hc : a.Coprime b) (h : a ^ p + 6 = b ^ q ∨ b ^ q + 6 = a ^ p) :
    a ^ 2 ≡ 1 [MOD 24] := by
  have ht (t : ℕ) (ht : t.Prime) (ht6 : t ∣ 6) : ¬ t ∣ a := by
    intro ha
    have hpa : t ∣ a ^ p := ha.trans (by simpa using Nat.pow_dvd_pow a (show 1 ≤ p from hp))
    have hpb : t ∣ b ^ q := by
      rcases h with h | h
      · rw [← h]
        exact dvd_add hpa ht6
      · rw [← h] at hpa
        exact (Nat.dvd_add_left ht6).mp hpa
    have hg := Nat.dvd_gcd ha (ht.dvd_of_dvd_pow hpb)
    rw [hc.gcd_eq_one] at hg
    exact ht.ne_one (Nat.eq_one_of_dvd_one hg)
  have h2 := ht 2 Nat.prime_two (by decide)
  have h3 := ht 3 Nat.prime_three (by decide)
  have small : ∀ i : Fin 24, ¬ 2 ∣ i.val → ¬ 3 ∣ i.val → i.val ^ 2 % 24 = 1 := by decide
  have hs : (a % 24) ^ 2 % 24 = 1 := by
    apply small ⟨a % 24, Nat.mod_lt _ (by decide)⟩
    · change ¬ 2 ∣ a % 24
      omega
    · change ¬ 3 ∣ a % 24
      omega
  change a ^ 2 % 24 = 1 % 24
  have hm : a ≡ a % 24 [MOD 24] := by
    change a % 24 = a % 24 % 24
    rw [Nat.mod_mod]
  exact (hm.pow 2).trans (show (a % 24) ^ 2 ≡ 1 [MOD 24] from hs)

lemma divided {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) (j : ℕ) :
    (x - y) * (x ^ (j+1) + y ^ (j+1)) ≤ x ^ (j+1+1) - y ^ (j+1+1) := by
  have w := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h j)
    (mul_nonneg (hy.trans h) hy)
  simp only [pow_succ]
  linarith only [w]

lemma root_error {x y : ℝ} {q : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hq : 2 ≤ q)
    (h : |x ^ q - y ^ q| = 6) :
    |x - y| * (x ^ (q-1) + y ^ (q-1)) ≤ 6 := by
  let j := q - 2
  have hj : q = j + 1 + 1 := by dsimp [j]; omega
  have hk : q - 1 = j + 1 := by dsimp [j]; omega
  rw [hk, ← h, hj]
  rcases le_total y x with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (divided hy hle j).trans (le_abs_self _)
  · rw [abs_sub_comm x y, add_comm (x^(j+1)) (y^(j+1)), abs_sub_comm (x ^ (j+1+1)) (y ^ (j+1+1)),
      abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (divided hx hle j).trans (le_abs_self _)

set_option maxHeartbeats 500000 in
lemma determinant {b c d D : ℕ} (hne : d * b ≠ c * D) (u : ℝ)
    (hc : |(c : ℝ) - d * u| ≤ |(b : ℝ) - D * u|) :
    1 ≤ ((d : ℝ) + D) * |(b : ℝ) - D * u| := by
  have one : (1 : ℝ) ≤ |(d : ℝ) * b - c * (D : ℝ)| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have w : (d : ℝ) * b + 1 ≤ c * (D : ℝ) := by
        exact_mod_cast (show d * b + 1 ≤ c * D by omega)
      rw [abs_sub_comm]
      exact le_trans (by linarith only [w] : (1 : ℝ) ≤ c * (D : ℝ) - d * (b : ℝ))
        (le_abs_self _)
    · have w : (c : ℝ) * D + 1 ≤ d * (b : ℝ) := by
        exact_mod_cast (show c * D + 1 ≤ d * b by omega)
      exact le_trans (by linarith only [w] : (1 : ℝ) ≤ d * (b : ℝ) - c * (D : ℝ))
        (le_abs_self _)
  calc
    (1 : ℝ) ≤ |(d : ℝ) * b - c * (D : ℝ)| := one
    _ = |(d : ℝ) * (b - D * u) + (D : ℝ) * (d * u - c)| := by
      congr 1
      ring
    _ ≤ |(d : ℝ) * (b - D * u)| + |(D : ℝ) * (d * u - c)| := abs_add_le _ _
    _ ≤ ((d : ℝ) + D) * |(b : ℝ) - D * u| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d), abs_of_nonneg (Nat.cast_nonneg D), abs_sub_comm (d * u) (c : ℝ), add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg D))

set_option maxHeartbeats 500000 in
lemma separation {a b p q : ℕ} (hq : 2 ≤ q)
    (h : a ^ p + 6 = b ^ q ∨ b ^ q + 6 = a ^ p)
    (u : ℝ) (hu : 0 ≤ u) (huq : u ^ q = (a : ℝ) ^ (p % q))
    (c d : ℕ) (hne : d * b ≠ c * a ^ (p / q))
    (hc : |(c : ℝ) - d * u| ≤ |(b : ℝ) - (a ^ (p / q) : ℕ) * u|) :
    (b : ℝ) ^ (q-1) + ((a ^ (p / q) : ℕ) * u) ^ (q-1) ≤
      6 * ((d : ℝ) + (a ^ (p / q) : ℕ)) := by
  let D : ℕ := a ^ (p / q)
  let v := (D : ℝ) * u
  have hv : v ^ q = (a : ℝ) ^ p := by
    dsimp [v, D]
    rw [mul_pow, Nat.cast_pow, huq, ← pow_mul, ← pow_add, mul_comm (p / q), Nat.div_add_mod]
  have hw : |(b : ℝ) ^ q - v ^ q| = 6 := by
    rw [hv]
    rcases h with h | h
    · have he : (a : ℝ) ^ p + 6 = (b : ℝ) ^ q := by exact_mod_cast h
      rw [← he, add_sub_cancel_left, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
    · have he : (b : ℝ) ^ q + 6 = (a : ℝ) ^ p := by exact_mod_cast h
      rw [abs_sub_comm, ← he, add_sub_cancel_left, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
  have he := root_error (Nat.cast_nonneg b) (mul_nonneg (Nat.cast_nonneg D) hu) hq hw
  have hd := determinant hne u hc
  let L := (b : ℝ) ^ (q-1) + v ^ (q-1)
  have hL : 0 ≤ L := by dsimp [L, v]; positivity
  calc
    L = 1 * L := (one_mul _).symm
    _ ≤ (((d : ℝ) + D) * |(b : ℝ) - v|) * L := mul_le_mul_of_nonneg_right hd hL
    _ = (|(b : ℝ) - v| * L) * ((d : ℝ) + D) := by ring
    _ ≤ 6 * ((d : ℝ) + D) := mul_le_mul_of_nonneg_right he (by positivity)

lemma odd_residue {a p : ℕ} (ha : a ^ 2 ≡ 1 [MOD 24]) (hp : Odd p) :
    a ^ p ≡ a [MOD 24] := by
  obtain ⟨k, hk⟩ := hp
  rw [hk, pow_succ, pow_mul]
  simpa using (ha.pow k).mul (Nat.ModEq.refl a)

def H1 : Prop :=
  ∀ a b p : ℕ, 2 ≤ a → 2 < p → p.Prime → a.Coprime b →
    121 < a ^ p → 121 < b ^ 2 → a ^ (p / 2) < b →
    ((a % 24 = 19 ∧ a ^ p + 6 = b ^ 2) ∨ (a % 24 = 7 ∧ b ^ 2 + 6 = a ^ p)) →
    (∀ u : ℝ, 0 ≤ u → u ^ 2 = (a : ℝ) →
      ∀ c d : ℕ, d * b ≠ c * a ^ (p / 2) →
        |(c : ℝ) - d * u| ≤ |(b : ℝ) - (a ^ (p / 2) : ℕ) * u| →
        (b : ℝ) + (a ^ (p / 2) : ℕ) * u ≤ 6 * ((d : ℝ) + (a ^ (p / 2) : ℕ))) →
    False

def H2 : Prop :=
  ∀ a b p q : ℕ, 2 ≤ a → 3 ≤ q → q < p → p.Prime → q.Prime → a.Coprime b →
    121 < a ^ p → 121 < b ^ q → 0 < p % q → a ^ (p / q) < b →
    ((a + 6 ≡ b [MOD 24] ∧ a ^ p + 6 = b ^ q) ∨
      (b + 6 ≡ a [MOD 24] ∧ b ^ q + 6 = a ^ p)) →
    (∀ u : ℝ, 0 ≤ u → u ^ q = (a : ℝ) ^ (p % q) →
      ∀ c d : ℕ, d * b ≠ c * a ^ (p / q) →
        |(c : ℝ) - d * u| ≤ |(b : ℝ) - (a ^ (p / q) : ℕ) * u| →
        (b : ℝ) ^ (q-1) + ((a ^ (p / q) : ℕ) * u) ^ (q-1) ≤
          6 * ((d : ℝ) + (a ^ (p / q) : ℕ))) →
    False

set_option maxHeartbeats 500000 in
lemma ordered (h1 : H1) (h2 : H2) {a b p q : ℕ} (ha : 2 ≤ a)
    (hp : p.Prime) (hq : q.Prime) (hlt : q < p)
    (hx : 121 < a ^ p) (hy : 121 < b ^ q)
    (h : a ^ p + 6 = b ^ q ∨ b ^ q + 6 = a ^ p) : False := by
  have hc := coprime_bases hp.two_le hq.two_le h
  have ha2 := unit_square hp.pos hq.pos hc h
  have hb2 := unit_square hq.pos hp.pos hc.symm h.symm
  have hq2 := hq.two_le
  have hr : 0 < p % q := by
    by_contra! he
    have hd : q ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    rcases (Nat.dvd_prime hp).mp hd with h' | h' <;> omega
  have hD : a ^ (p / q) < b := by
    by_contra! he
    have hle := Nat.pow_le_pow_left he q
    have hr' : 2 ≤ a ^ (p % q) :=
      ha.trans (by simpa using Nat.pow_le_pow_right (show 0 < a by omega) hr)
    have hm := Nat.mul_le_mul hle hr'
    rw [← pow_mul, ← pow_add, mul_comm (p / q), Nat.div_add_mod] at hm
    omega
  have hpa := odd_residue ha2 (hp.odd_of_ne_two (by omega))
  by_cases hq' : q = 2
  · subst q
    refine h1 a b p ha hlt hp hc hx hy hD ?_ ?_
    · rcases h with h | h
      · refine Or.inl ⟨?_, h⟩
        have he : a + 6 ≡ 1 [MOD 24] := by
          apply (hpa.symm.add (Nat.ModEq.refl 6)).trans
          rw [h]
          exact hb2
        have hs := he.add (Nat.ModEq.refl 18)
        rw [add_assoc] at hs
        change (a + 24) % 24 = 19 % 24 at hs
        rw [Nat.add_mod_right] at hs
        exact hs
      · refine Or.inr ⟨?_, h⟩
        have he : a ≡ 1 + 6 [MOD 24] := by
          apply hpa.symm.trans
          rw [← h]
          exact hb2.add (Nat.ModEq.refl 6)
        exact he
    · intro u hu hu2 c d hne he
      have hu' : u ^ 2 = (a : ℝ) ^ (p % 2) := by
        rw [show p % 2 = 1 by omega, pow_one, hu2]
      simpa using separation hq2 h u hu hu' c d hne he
  · have hpb := odd_residue hb2 (hq.odd_of_ne_two hq')
    refine h2 a b p q ha (by omega) hlt hp hq hc hx hy hr hD ?_ (separation hq2 h)
    rcases h with h | h
    · left
      refine ⟨?_, h⟩
      apply (hpa.symm.add (Nat.ModEq.refl 6)).trans
      rw [h]
      exact hpb
    · right
      refine ⟨?_, h⟩
      apply (hpb.symm.add (Nat.ModEq.refl 6)).trans
      rw [h]
      exact hpa

theorem main : H1 → H2 → OMA.R_oeis_a387889_R1_H4_R1.H1 := by
  intro h1 h2 s hs hg _
  obtain ⟨_, _, _, hleft, hright, _⟩ := hg
  obtain ⟨a, p, ha, hp, he⟩ := prime_power_form hleft
  obtain ⟨b, q, hb, hq, hf⟩ := prime_power_form hright
  have hx : 121 < a ^ p := by omega
  have hy : 121 < b ^ q := by omega
  have h : a ^ p + 6 = b ^ q := by omega
  rcases lt_trichotomy p q with hlt | hlt | hlt
  · exact ordered h1 h2 hb hq hp hlt hy hx (.inr h)
  · subst q
    exact wide hp.two_le hx h
  · exact ordered h1 h2 ha hp hq hlt hx hy (.inl h)

end OMA.R_oeis_a387889_R1_H4_R1_H1_R1
