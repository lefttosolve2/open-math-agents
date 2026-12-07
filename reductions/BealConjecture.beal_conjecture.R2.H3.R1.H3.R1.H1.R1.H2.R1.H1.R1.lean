import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1_H2_R1

-- Credit: @Cylonyx

/-!
# The cubic summand with a power-of-two output

The short-height range reduces to a finite check. At larger heights, the
output is a square or twice a square and exceeds the square of the radical.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1

open UniqueFactorizationMonoid

private theorem radical_power_lt {a b p q k u v m n : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v) (hm : 0 < m)
    (hup : u ≤ p) (hvq : v ≤ q)
    (hcoeff : (u * v + k * (v + u)) * m ≤ k * n * (u * v))
    (heq : a ^ p + b ^ q = 2 ^ k) :
    radical (2 * a * b) ^ m < (2 ^ k) ^ n := by
  have hau : a ^ u < 2 ^ k := by
    have hle := Nat.pow_le_pow_right ha hup
    have hpos := pow_pos hb q
    omega
  have hbv : b ^ v < 2 ^ k := by
    have hle := Nat.pow_le_pow_right hb hvq
    have hpos := pow_pos ha p
    omega
  let R := radical (2 * a * b)
  have hR : R ≤ 2 * a * b :=
    Nat.le_of_dvd (by positivity) (radical_dvd_self)
  have hprod : R ^ (u * v) < 2 ^ (u * v + k * (v + u)) := by
    calc
      R ^ (u * v) ≤ (2 * a * b) ^ (u * v) := Nat.pow_le_pow_left hR _
      _ = 2 ^ (u * v) * ((a ^ u) ^ v * (b ^ v) ^ u) := by
        rw [mul_pow, mul_pow, pow_mul a u v, ← pow_mul b v u, Nat.mul_comm v u]
        ring
      _ < 2 ^ (u * v) * ((2 ^ k) ^ v * (2 ^ k) ^ u) := by
        exact Nat.mul_lt_mul_of_pos_left
          (Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_left hau hv.ne')
            (Nat.pow_lt_pow_left hbv hu.ne')) (by positivity)
      _ = 2 ^ (u * v + k * (v + u)) := by rw [← pow_add, ← pow_mul, ← pow_add]
  have hraised : (R ^ m) ^ (u * v) < ((2 ^ k) ^ n) ^ (u * v) := by
    calc
      (R ^ m) ^ (u * v) = (R ^ (u * v)) ^ m := pow_right_comm _ _ _
      _ < (2 ^ (u * v + k * (v + u))) ^ m := Nat.pow_lt_pow_left hprod hm.ne'
      _ = 2 ^ ((u * v + k * (v + u)) * m) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (k * n * (u * v)) := Nat.pow_le_pow_right (by decide) hcoeff
      _ = ((2 ^ k) ^ n) ^ (u * v) := by simp only [← pow_mul]
  exact (Nat.pow_lt_pow_iff_left (Nat.mul_ne_zero hu.ne' hv.ne')).mp hraised

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem short_table :
    ∀ a : Fin 160,
      let x := (2 * a.val + 3) ^ 3 + 3 ^ 11
      let y := (2 * a.val + 3) ^ 3 + 3 ^ 13
      x ≠ 2 ^ x.log2 ∧ y ≠ 2 ^ y.log2 := by decide

private theorem no_short_output {a b q k : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b)
    (hao : a % 2 = 1) (hbo : b % 2 = 1) (hq : q.Prime) (hq11 : 11 ≤ q)
    (hk : k < 26) : a ^ 3 + b ^ q ≠ 2 ^ k := by
  intro heq
  have ha3 : a ^ 3 < 2 ^ k := by
    have := pow_pos (by omega : 0 < b) q
    omega
  have hbq : b ^ q < 2 ^ k := by
    have := pow_pos (by omega : 0 < a) 3
    omega
  have hheight : (2 : ℕ) ^ k ≤ 2 ^ 25 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have ha323 : a < 323 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 3
    omega
  have hb5 : b < 5 := by
    by_contra! h
    have h1 := Nat.pow_le_pow_left h 11
    have h2 := Nat.pow_le_pow_right (by omega : 0 < b) hq11
    omega
  have hb3 : b = 3 := by omega
  have hq16 : q < 16 := by
    by_contra! h
    have h1 := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) h
    have h2 := Nat.pow_le_pow_left hb q
    omega
  have hqs : q = 11 ∨ q = 13 := by
    interval_cases q <;> first | decide | norm_num at hq
  let u : Fin 160 := ⟨(a - 3) / 2, by omega⟩
  have hu : 2 * u.val + 3 = a := by dsimp [u]; omega
  obtain ⟨h11, h13⟩ := short_table u
  rw [hu] at h11 h13
  rcases hqs with rfl | rfl
  · rw [hb3] at heq
    rw [heq, Nat.log2_two_pow] at h11
    exact h11 rfl
  · rw [hb3] at heq
    rw [heq, Nat.log2_two_pow] at h13
    exact h13 rfl

/-- The remaining even exponent makes the output a square. -/
def H1 : Prop :=
  ∀ a b q m : ℕ, 3 ≤ a → 3 ≤ b → a % 2 = 1 → b % 2 = 1 →
    Nat.gcd a b = 1 → a % 8 + b % 8 = 8 → q.Prime → 11 ≤ q → 13 ≤ m →
    (a + b) % 3 = 1 →
    (a ^ 3 + b ^ q) % 16 = 0 → a ^ 3 % 16 + b ^ q % 16 = 16 →
    262144 ∣ a ^ 3 + b ^ q → radical (2 * a * b) ^ 2 < (2 ^ m) ^ 2 →
    a ^ 3 + b ^ q ≠ (2 ^ m) ^ 2

/-- The remaining odd exponent makes the output twice a square. -/
def H2 : Prop :=
  ∀ a b q m : ℕ, 3 ≤ a → 3 ≤ b → a % 2 = 1 → b % 2 = 1 →
    Nat.gcd a b = 1 → a % 8 + b % 8 = 8 → q.Prime → 11 ≤ q → 13 ≤ m →
    (a + b) % 3 = 2 →
    (a ^ 3 + b ^ q) % 16 = 0 → a ^ 3 % 16 + b ^ q % 16 = 16 →
    262144 ∣ a ^ 3 + b ^ q → radical (2 * a * b) ^ 2 < 2 * (2 ^ m) ^ 2 →
    a ^ 3 + b ^ q ≠ 2 * (2 ^ m) ^ 2

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 a b q k ha hb hao hbo hab h8 hq hq11 hk h3 h16 hres hd heq
  by_cases hshort : k < 26
  · exact no_short_output ha hb hao hbo hq hq11 hshort heq
  have hrad : radical (2 * a * b) ^ 2 < 2 ^ k := by
    simpa using radical_power_lt (u := 3) (v := 11) (m := 2) (n := 1)
      (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
      hq11 (by omega) heq
  rcases h3 with ⟨hpar, hmod⟩ | ⟨hpar, hmod⟩
  · have hpow : (2 : ℕ) ^ k = (2 ^ (k / 2)) ^ 2 := by
      rw [← pow_mul]
      congr 1
      omega
    rw [hpow] at heq hrad
    exact h1 a b q (k / 2) ha hb hao hbo hab h8 hq hq11 (by omega)
      hmod h16 hres hd hrad heq
  · have hpow : (2 : ℕ) ^ k = 2 * (2 ^ (k / 2)) ^ 2 := by
      rw [← pow_mul, ← pow_succ']
      congr 1
      omega
    rw [hpow] at heq hrad
    exact h2 a b q (k / 2) ha hb hao hbo hab h8 hq hq11 (by omega)
      hmod h16 hres hd hrad heq

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
