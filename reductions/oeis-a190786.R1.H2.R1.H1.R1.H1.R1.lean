import OMAReductions.R_oeis_a190786_R1_H2_R1_H1_R1

/-!
The exact quotient for the larger prime leaves a finite search for each
exponent. Check every odd candidate for the three smallest permitted
exponents. Modulo eight, any remaining pair must have opposite residues
modulo four.
-/

namespace OMA.R_oeis_a190786_R1_H2_R1_H1_R1_H1_R1

private def quotient (K p : ℕ) : ℕ :=
  (K - 1) * (p ^ 2 + p + 1) / (p ^ 2 - (K - 1) * (p + 1)) + 1

private abbrev Equation (K p q : ℕ) : Prop :=
  (K - 1) * (p ^ 2 + p + 1) * (q ^ 2 + q + 1) = K * p ^ 2 * q ^ 2 + 3

private def passes (K p : ℕ) : Bool :=
  let q := quotient K p
  decide (q ≤ p ∨ ¬ Equation K p q)

private def scan (K : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, p => passes K p && scan K f (p + 2)

private theorem scan_sound {K f lo p : ℕ} (h : scan K f lo = true)
    (hl : lo ≤ p) (hu : p < lo + 2 * f) (ho : p % 2 = lo % 2) :
    passes K p = true := by
  induction f generalizing lo with
  | zero => omega
  | succ f ih =>
    have hc : passes K lo = true ∧ scan K f (lo + 2) = true := Bool.and_eq_true_iff.mp h
    by_cases he : p = lo
    · simpa only [he] using hc.1
    · exact ih hc.2 (by omega) (by omega) (by omega)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem checked2 (b : ℕ) (hb : b < 1) : scan 27 256 (29 + 512 * b) = true := by
  interval_cases b
  decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 8000000 in
private theorem checked6 (b : ℕ) (hb : b < 5) : scan 2187 256 (2189 + 512 * b) = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 20000000 in
private theorem checked8a (b : ℕ) (hb : b < 13) : scan 19683 256 (19685 + 512 * b) = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 20000000 in
private theorem checked8b (b : ℕ) (hl : 13 ≤ b) (hb : b < 26) :
    scan 19683 256 (19685 + 512 * b) = true := by
  interval_cases b <;> decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 20000000 in
private theorem checked8c (b : ℕ) (hl : 26 ≤ b) (hb : b < 39) :
    scan 19683 256 (19685 + 512 * b) = true := by
  interval_cases b <;> decide +kernel

private theorem finite {K B p q : ℕ} (hK : K % 2 = 1) (hB : K ≤ 512 * B)
    (hc : ∀ b < B, scan K 256 (K + 2 + 512 * b) = true)
    (hl : K < p) (hu : p < 2 * K) (hp : p % 2 = 1)
    (hpq : p < q) (hq : q = quotient K p) : ¬ Equation K p q := by
  let b := (p - (K + 2)) / 512
  have hb : b < B := by dsimp [b]; omega
  have hscan := scan_sound (hc b hb) (p := p) (by dsimp [b]; omega)
    (by dsimp [b]; omega) (by omega)
  have hpass : quotient K p ≤ p ∨ ¬ Equation K p (quotient K p) := of_decide_eq_true hscan
  rw [← hq] at hpass
  exact hpass.resolve_left (by omega)

private theorem low_exponent {e p q : ℕ} (he : 2 ≤ e) (heven : Even e) (hcut : e ≤ 8)
    (hx : ¬ (5 ∣ e + 1 ∨ 11 ∣ e + 1 ∨ 23 ∣ e + 1 ∨ 29 ∣ e + 1))
    (hl : 3 ^ (e + 1) < p) (hu : p < 2 * 3 ^ (e + 1)) (ho : p % 2 = 1)
    (hpq : p < q) (hq : q = quotient (3 ^ (e + 1)) p) :
    ¬ Equation (3 ^ (e + 1)) p q := by
  have hcases : e = 2 ∨ e = 6 ∨ e = 8 := by
    obtain ⟨k, hk⟩ := heven
    interval_cases e <;> omega
  rcases hcases with rfl | rfl | rfl
  · exact finite (by decide : 27 % 2 = 1) (by decide) checked2 hl hu ho hpq hq
  · exact finite (by decide : 2187 % 2 = 1) (by decide) checked6 hl hu ho hpq hq
  · refine finite (by decide : 19683 % 2 = 1) (by decide : 19683 ≤ 512 * 39) ?_ hl hu ho hpq hq
    intro b hb
    by_cases ha : b < 13
    · exact checked8a b ha
    by_cases hb' : b < 26
    · exact checked8b b (by omega) hb'
    exact checked8c b (by omega) hb

private theorem residue {a b : ℕ} (ha : a < 8) (hb : b < 8)
    (ha' : a % 2 = 1) (hb' : b % 2 = 1)
    (h : (3 - 1 : ZMod 8) * ((a : ZMod 8) ^ 2 + a + 1) * ((b : ZMod 8) ^ 2 + b + 1) =
      3 * (a : ZMod 8) ^ 2 * (b : ZMod 8) ^ 2 + 3) : (a + b) % 4 = 0 := by
  revert ha' hb' h
  interval_cases a <;> interval_cases b <;> decide +kernel

private theorem opposite_mod_four {e p q : ℕ} (he : Even e)
    (hp : p % 2 = 1) (hq : q % 2 = 1) (h : Equation (3 ^ (e + 1)) p q) :
    (p + q) % 4 = 0 := by
  let K : ℕ := 3 ^ (e + 1)
  have hKpos : 0 < K := pow_pos (by decide) _
  have hK : (K : ZMod 8) = 3 := by
    obtain ⟨k, hk⟩ := he
    dsimp [K]
    have hs : (3 : ZMod 8) ^ (2 : ℕ) = 1 := by decide
    rw [Nat.cast_pow, hk, ← two_mul, pow_add, pow_mul]
    change ((3 : ZMod 8) ^ 2) ^ k * 3 ^ (1 : ℕ) = 3
    rw [hs, one_pow, one_mul, pow_one]
  have hz := congrArg (fun n : ℕ => (n : ZMod 8)) h
  change (((K - 1) * (p ^ 2 + p + 1) * (q ^ 2 + q + 1) : ℕ) : ZMod 8) =
    ((K * p ^ 2 * q ^ 2 + 3 : ℕ) : ZMod 8) at hz
  push_cast [Nat.cast_sub (by omega : 1 ≤ K)] at hz
  rw [hK] at hz
  have hpz : (p : ZMod 8) = ((p % 8 : ℕ) : ZMod 8) := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod]
  have hqz : (q : ZMod 8) = ((q % 8 : ℕ) : ZMod 8) := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod]
  rw [hpz, hqz] at hz
  have hr := residue (Nat.mod_lt p (by decide)) (Nat.mod_lt q (by decide)) (by omega) (by omega) hz
  omega

/-- Larger exponents with the smaller free prime congruent to one modulo four. -/
def H1 : Prop := ∀ e p q : ℕ, 8 < e → Even e →
  ¬ (5 ∣ e + 1 ∨ 11 ∣ e + 1 ∨ 23 ∣ e + 1 ∨ 29 ∣ e + 1) →
  p.Prime → q.Prime → p < q →
  let K := 3 ^ (e + 1)
  K < p → p < 2 * K → q = ((K - 1) * (p ^ 2 + p + 1)) / (p ^ 2 - (K - 1) * (p + 1)) + 1 →
  p % 4 = 1 → q % 4 = 3 →
  (K - 1) * (p ^ 2 + p + 1) * (q ^ 2 + q + 1) ≠ K * p ^ 2 * q ^ 2 + 3

/-- Larger exponents with the smaller free prime congruent to three modulo four. -/
def H2 : Prop := ∀ e p q : ℕ, 8 < e → Even e →
  ¬ (5 ∣ e + 1 ∨ 11 ∣ e + 1 ∨ 23 ∣ e + 1 ∨ 29 ∣ e + 1) →
  p.Prime → q.Prime → p < q →
  let K := 3 ^ (e + 1)
  K < p → p < 2 * K → q = ((K - 1) * (p ^ 2 + p + 1)) / (p ^ 2 - (K - 1) * (p + 1)) + 1 →
  p % 4 = 3 → q % 4 = 1 →
  (K - 1) * (p ^ 2 + p + 1) * (q ^ 2 + q + 1) ≠ K * p ^ 2 * q ^ 2 + 3

theorem main : H1 → H2 → OMA.R_oeis_a190786_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2
  simp only [OMA.R_oeis_a190786_R1_H2_R1_H1_R1.H1]
  intro e p q he hev hx hp hq hpq hl hu hquo heq
  have hK : 3 ≤ (3 : ℕ) ^ (e + 1) := by
    calc
      3 = 3 ^ (1 : ℕ) := by norm_num
      _ ≤ 3 ^ (e + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpo : p % 2 = 1 := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    omega
  have hqo : q % 2 = 1 := by
    obtain ⟨a, ha⟩ := hq.odd_of_ne_two (by omega)
    omega
  by_cases hsmall : e ≤ 8
  · exact low_exponent he hev hsmall hx hl hu hpo hpq hquo heq
  · have hsum := opposite_mod_four hev hpo hqo heq
    by_cases hpa : p % 4 = 1
    · exact h1 e p q (by omega) hev hx hp hq hpq hl hu hquo hpa (by omega) heq
    · exact h2 e p q (by omega) hev hx hp hq hpq hl hu hquo (by omega) (by omega) heq

end OMA.R_oeis_a190786_R1_H2_R1_H1_R1_H1_R1
