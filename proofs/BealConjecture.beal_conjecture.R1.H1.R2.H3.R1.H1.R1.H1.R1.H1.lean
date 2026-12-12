import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H1_R1_H1_R1
import Mathlib

/-!
# A quadratic norm and odd-index Lucas squares

Put X = a^10. Substituting 3v² = 4b - X turns the unit quartic into
X² - 5bX + 5b² = 1. Descent places X in the sequence 1, 4, 11, 29, ....
These are the odd-index Lucas numbers. In fact for any nonzero integer
r, the equation r⁴ - 5br² + 5b² = 1 forces r² = 1 or r² = 4.

For the square obstruction, use Cohn's method as in oeis-a236539.R1.H1
(see the two credits below). Here we work just with the two-step
recurrence. Doubling a shift sends its trace T to T² - 2, starting at
3, so every modulus in the argument is 3 modulo 4.
-/

namespace UnitQuartic

def pair : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => (4 * (pair n).1 - 5 * (pair n).2, (pair n).1 - (pair n).2)

def term (n : ℕ) : ℤ := (pair n).1

theorem descend (x b : ℤ) (hx : 0 < x) (hsmall : 2 * b ≤ x)
    (h : x ^ 2 - 5 * b * x + 5 * b ^ 2 = 1) : ∃ n, pair n = (x, b) := by
  by_cases h1 : x = 1
  · subst x
    have hb : b = 0 := by nlinarith [show b ≤ 0 by omega, sq_nonneg b]
    exact ⟨0, by rw [hb]; rfl⟩
  have hb : 0 < b := by
    by_contra! hle
    nlinarith [show 2 ≤ x by omega, mul_nonpos_of_nonpos_of_nonneg hle hx.le, sq_nonneg b]
  have hlo : 3 * b < x := by
    by_contra! hle
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hsmall), sq_nonneg b]
  have hhi : x ≤ 4 * b := by
    by_contra! hgt
    nlinarith [mul_pos (sub_pos.mpr hgt) (show 0 < x - b by omega), show 1 ≤ b by omega]
  obtain ⟨n, hn⟩ := descend (5 * b - x) (4 * b - x) (by omega) (by omega)
    (by linear_combination h)
  refine ⟨n + 1, ?_⟩
  rw [pair, hn]
  exact Prod.ext (by dsimp; ring) (by dsimp; ring)
termination_by x.toNat
decreasing_by omega

theorem in_sequence (x b : ℤ) (hx : 0 < x)
    (h : x ^ 2 - 5 * b * x + 5 * b ^ 2 = 1) : ∃ n, term n = x := by
  by_cases hb : 2 * b ≤ x
  · obtain ⟨n, hn⟩ := descend x b hx hb h
    exact ⟨n, congrArg Prod.fst hn⟩
  · obtain ⟨n, hn⟩ := descend x (x-b) hx (by omega) (by linear_combination h)
    exact ⟨n, congrArg Prod.fst hn⟩

theorem recurrence (n : ℕ) : term (n+2) + term n = 3 * term (n+1) := by
  simp only [term, pair]
  ring

/-- At every power-of-two step there is a trace 3 modulo 4. -/
theorem stride (k : ℕ) : ∃ M : ℕ, M % 4 = 3 ∧ ∀ n : ℕ,
    term (n + 2^k + 2^k) + term n = (M : ℤ) * term (n + 2^k) := by
  induction k with
  | zero =>
    refine ⟨3, by decide, fun n => ?_⟩
    simpa only [pow_zero, Nat.cast_ofNat, Nat.add_assoc, one_add_one_eq_two] using recurrence n
  | succ k ih =>
    obtain ⟨M, hm, step⟩ := ih
    have h2 : 2 ≤ M^2 := by nlinarith [show 3 ≤ M by omega]
    refine ⟨M^2 - 2, ?_, ?_⟩
    · have h : M^2 % 4 = 1 := by rw [sq, Nat.mul_mod, hm]
      omega
    · intro n
      simp only [pow_succ 2 k, Nat.mul_two, ← Nat.add_assoc, Nat.cast_sub h2,
        Nat.cast_pow, Nat.cast_ofNat]
      linear_combination step n + (M : ℤ) * step (n + 2^k) + step (n + 2^k + 2^k)

/-- Every odd multiple of an antiperiod is still an antiperiod. -/
theorem odd_shift (M s : ℕ) (step : ∀ n, (M : ℤ) ∣ term (n + s) + term n)
    (n j : ℕ) : (M : ℤ) ∣ term (n + s * (2*j+1)) + term n := by
  induction j with
  | zero => simpa using step n
  | succ j ih =>
    let k := n + s * (2*j+1)
    rw [show n + s * (2*(j+1)+1) = k+s+s by dsimp [k]; ring]
    have hh := dvd_add (dvd_sub (step (k+s)) (step k)) ih
    change (M : ℤ) ∣ term (k+s+s) + term (k+s) - (term (k+s) + term k) +
      (term k + term n) at hh
    rwa [show ∀ a b c d : ℤ, a+b-(b+c)+(c+d) = a+d by intros; ring] at hh

theorem obstacle (n d : ℕ) (hd : 0 < d) :
    ∃ M : ℕ, M % 4 = 3 ∧ (M : ℤ) ∣ term (n + 2*d) + term n := by
  obtain ⟨k, r, hr, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' 2 (by decide)
  obtain ⟨j, rfl⟩ := Nat.odd_iff.mpr (show r % 2 = 1 by omega)
  obtain ⟨M, hm, hs⟩ := stride k
  refine ⟨M, hm, ?_⟩
  rw [show 2 * (2^k * (2*j+1)) = (2^k + 2^k) * (2*j+1) by ring]
  apply odd_shift
  intro i
  rw [← Nat.add_assoc, hs]
  exact dvd_mul_right _ _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/proofs/oeis-a236539.R1.H1.lean#L137-L153 (via LTS Wiki)
theorem prime_three_factor : ∀ a : ℕ, a % 4 = 3 →
    ∃ p, p.Prime ∧ p % 4 = 3 ∧ p ∣ a := by
  apply Nat.recOnMul
  · norm_num
  · norm_num
  · exact fun p hp h => ⟨p, hp, h, dvd_rfl⟩
  · intro a b ha hb hh
    have h : a % 4 = 3 ∨ b % 4 = 3 := by
      rw [Nat.mul_mod] at hh
      have aa := Nat.mod_lt a (by decide : 0 < 4)
      have bb := Nat.mod_lt b (by decide : 0 < 4)
      interval_cases a % 4 <;> interval_cases b % 4 <;> norm_num at *
    rcases h with h | h
    · obtain ⟨p, hp, he, hd⟩ := ha h
      exact ⟨p, hp, he, dvd_mul_of_dvd_left hd _⟩
    · obtain ⟨p, hp, he, hd⟩ := hb h
      exact ⟨p, hp, he, dvd_mul_of_dvd_right hd _⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/proofs/oeis-a236539.R1.H1.lean#L155-L171 (via LTS Wiki)
theorem final_contra (M : ℕ) (hM : M % 4 = 3) (x : ℤ) (u : ℕ) (hu : Nat.Coprime u M)
    (h : (M : ℤ) ∣ x ^ 2 + (u : ℤ) ^ 2) : False := by
  obtain ⟨p, hp, hp4, hpM⟩ := prime_three_factor M hM
  have : Fact p.Prime := ⟨hp⟩
  have hpu : ¬ p ∣ u := by
    intro hd
    have hc : Nat.Coprime p u := (Nat.Coprime.coprime_dvd_right hpM hu).symm
    exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc hd)
  have h0 : ((x ^ 2 + (u : ℤ) ^ 2 : ℤ) : ZMod p) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (Int.natCast_dvd_natCast.mpr hpM).trans h
  push_cast at h0
  have hu0 : (u : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hpu
  have hxy : (x : ZMod p) ^ 2 = -(u : ZMod p) ^ 2 := by linear_combination h0
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hu0 hxy hp4

theorem square_entry (x : ℤ) (n : ℕ) (h : term n = x^2) :
    x^2 = 1 ∨ x^2 = 4 := by
  by_cases small : n < 2
  · rw [← h]
    interval_cases n <;> decide
  obtain ⟨M, hm, hdiv⟩ := obstacle (n % 2) (n / 2) (by omega)
  rw [show n % 2 + 2 * (n / 2) = n by omega, h] at hdiv
  exfalso
  rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with r | r
  · rw [r, show term 0 = ((1 : ℕ) : ℤ)^2 by decide] at hdiv
    exact final_contra M hm x 1 (Nat.coprime_one_left _) hdiv
  · rw [r, show term 1 = ((2 : ℕ) : ℤ)^2 by decide] at hdiv
    have hc : Nat.Coprime 2 M := (Nat.prime_two.coprime_iff_not_dvd).2 (by omega)
    exact final_contra M hm x 2 hc hdiv

theorem norm_square {x b : ℤ} (h : x^4 - 5*b*x^2 + 5*b^2 = 1) :
    x^2 = 1 ∨ x^2 = 4 := by
  have hx : x ≠ 0 := by
    intro he
    rw [he] at h
    norm_num at h
    omega
  obtain ⟨n, hn⟩ := in_sequence (x^2) b (sq_pos_of_ne_zero hx) (by linear_combination h)
  exact square_entry x n hn

theorem beal_unit {a b v : ℤ} (ha : 2 ≤ a) (he : 4*b = a^10 + 3*v^2) :
    b^2 - 9*b*v^2 + 9*v^4 ≠ 1 := by
  intro h
  have hq : (a^5)^4 - 5*b*(a^5)^2 + 5*b^2 = 1 := by
    linear_combination h + (b - a^10 + 3*v^2) * he
  have big : 4 < (a^5)^2 := by
    have hu : (2 : ℤ)^5 ≤ a^5 := pow_le_pow_left₀ (by decide) ha _
    nlinarith
  rcases norm_square hq with h1 | h4 <;> omega

end UnitQuartic

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H1_R1_H1_R1.H1 := by
  intro a b t u v ha
  intros
  exact UnitQuartic.beal_unit (a := (a : ℤ)) (by omega) (by assumption)
