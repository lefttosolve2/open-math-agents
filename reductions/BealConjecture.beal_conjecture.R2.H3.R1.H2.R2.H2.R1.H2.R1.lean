import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H2_R1

-- Credit: @Cylonyx

/-!
The local fifth-power descent applies to the difference of the odd base
from the even power-of-two base. Away from five, the difference and its
cofactor are cubes. At five, the cofactor has one copy of five and the
difference is 25 times a cube.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H2_R1_H2_R1

private theorem cube_factor {x y a : ℕ} (hc : x.Coprime y) (he : x * y = a ^ 3) :
    ∃ s, x = s ^ 3 := by
  refine exists_eq_pow_of_mul_eq_pow ?_ he
  rw [Nat.isUnit_iff, gcd_eq_nat_gcd]
  exact hc

private theorem cube_factors {x y a : ℕ} (ha : 0 < a) (hc : x.Coprime y)
    (he : x * y = a ^ 3) :
    ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ x = s ^ 3 ∧ y = t ^ 3 ∧ a = s * t := by
  obtain ⟨s, hs⟩ := cube_factor hc he
  obtain ⟨t, ht⟩ := cube_factor hc.symm (by rwa [mul_comm])
  have ha' : a = s * t := by
    apply Nat.pow_left_injective (by decide : 3 ≠ 0)
    change a ^ 3 = (s * t) ^ 3
    rw [mul_pow, ← hs, ← ht, he]
  have hpos : 0 < s * t := ha' ▸ ha
  exact ⟨s, t, Nat.pos_of_mul_pos_right hpos, Nat.pos_of_mul_pos_left hpos, hs, ht, ha'⟩

private theorem difference_descent {a b x : ℕ} (ha : 0 < a) (hle : b < x)
    (hxb : x.Coprime b) (he : a ^ 3 + b ^ 5 = x ^ 5) :
    (∃ s t : ℕ, 0 < s ∧ 0 < t ∧ ¬ 5 ∣ s ∧ x = b + s ^ 3 ∧ a = s * t ∧
      5 * b ^ 4 + s ^ 3 * (10 * b ^ 3 + 10 * b ^ 2 * s ^ 3 +
        5 * b * (s ^ 3) ^ 2 + (s ^ 3) ^ 3) = t ^ 3) ∨
    (∃ s t : ℕ, 0 < s ∧ 0 < t ∧ ¬ 5 ∣ t ∧ x = b + 25 * s ^ 3 ∧ a = 5 * s * t ∧
      let d := 25 * s ^ 3
      5 * b ^ 4 + d * (10 * b ^ 3 + 10 * b ^ 2 * d + 5 * b * d ^ 2 + d ^ 3) = 5 * t ^ 3) := by
  let d := x - b
  let R := 10 * b ^ 3 + 10 * b ^ 2 * d + 5 * b * d ^ 2 + d ^ 3
  let Q := 5 * b ^ 4 + d * R
  have hx : x = b + d := by dsimp [d]; omega
  have hdb : d.Coprime b := by
    rw [hx, add_comm, Nat.coprime_add_self_left] at hxb
    exact hxb
  have hexpand : x ^ 5 = b ^ 5 + d * Q := by
    rw [hx]
    dsimp only [Q,R]
    ring
  have hprod : d * Q = a ^ 3 := by omega
  by_cases h5 : 5 ∣ d
  · obtain ⟨j, hj⟩ := h5
    let W := 2 * b ^ 3 + 2 * b ^ 2 * d + b * d ^ 2 + 25 * j ^ 3
    let T := b ^ 4 + j * R
    have hR : R = 5 * W := by
      dsimp only [R,W]
      rw [hj]
      ring
    have hQ : Q = 5 * T := by
      dsimp only [Q,T]
      rw [hj]
      ring
    have h5T : Nat.Coprime 5 T := by
      have h5b := hdb.coprime_dvd_left (show 5 ∣ d from ⟨j,hj⟩)
      dsimp only [T]
      rw [hR, ← mul_assoc, mul_comm j 5, mul_assoc, Nat.coprime_add_mul_left_right]
      exact h5b.pow_right 4
    have hjT : j.Coprime T := by
      dsimp only [T]
      rw [Nat.coprime_add_mul_left_right]
      exact (hdb.coprime_dvd_left (show j ∣ d from ⟨5, by rw [hj, mul_comm]⟩)).pow_right 4
    have hdT : d.Coprime T := by rw [hj]; exact h5T.mul_left hjT
    have hprod' : (5 * d) * T = a ^ 3 := by
      calc
        (5 * d) * T = d * (5 * T) := by ring
        _ = a ^ 3 := by rwa [← hQ]
    obtain ⟨n, t, hn, ht, hnc, htc, hat⟩ := cube_factors ha (h5T.mul_left hdT) hprod'
    have h5n : 5 ∣ n := (by decide : Nat.Prime 5).dvd_of_dvd_pow ⟨d, hnc.symm⟩
    obtain ⟨s, hns⟩ := h5n
    have hd : d = 25 * s ^ 3 := by
      rw [hns, mul_pow] at hnc
      omega
    have h5t : ¬ 5 ∣ t := by
      intro h
      have hT : 5 ∣ T := by
        rw [htc]
        exact dvd_pow h (by decide : 3 ≠ 0)
      exact (by decide : ¬ Nat.Coprime 5 5) (h5T.coprime_dvd_right hT)
    right
    refine ⟨s, t, by omega, ht, h5t, by rwa [hd] at hx, by rwa [hns] at hat, ?_⟩
    have heq : Q = 5 * t ^ 3 := hQ.trans (congrArg (5 * ·) htc)
    dsimp only [Q,R] at heq
    rwa [hd] at heq
  · have hdQ : d.Coprime Q := by
      dsimp only [Q]
      rw [Nat.coprime_add_mul_left_right]
      exact ((by
        rw [Nat.coprime_comm]
        exact (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5) : d.Coprime 5).mul_right
        (hdb.pow_right 4)
    obtain ⟨s, t, hs, ht, hsd, htQ, hat⟩ := cube_factors ha hdQ hprod
    have h5s : ¬ 5 ∣ s := by
      intro h
      apply h5
      rw [hsd]
      exact dvd_pow h (by decide : 3 ≠ 0)
    left
    refine ⟨s,t,hs,ht,h5s,by rwa [hsd] at hx,hat,?_⟩
    dsimp only [Q,R] at htQ
    rwa [hsd] at htQ

/-- With the linear factor prime to five, both factors must be cubes. -/
def H1 : Prop :=
  ∀ b k s t : ℕ, 1 < b → b % 2 = 1 → 0 < s → 0 < t → ¬ 5 ∣ s →
    5 ≤ k → k % 2 = 1 → ¬ 3 ∣ k → 2 ^ k = b + s ^ 3 →
    1 < s * t → (s * t) % 2 = 1 → (s * t).Coprime b →
    (s * t + b) % 3 = 2 → (s * t) % 8 + b % 8 = 8 →
    ((s * t) ^ 3 + b ^ 5) % 512 = 0 →
    5 * b ^ 4 + s ^ 3 * (10 * b ^ 3 + 10 * b ^ 2 * s ^ 3 +
      5 * b * (s ^ 3) ^ 2 + (s ^ 3) ^ 3) ≠ t ^ 3

/-- With the linear factor divisible by five, it is 25 times a cube. -/
def H2 : Prop :=
  ∀ b k s t : ℕ, 1 < b → b % 2 = 1 → 0 < s → 0 < t → ¬ 5 ∣ t →
    5 ≤ k → k % 2 = 1 → ¬ 3 ∣ k → 2 ^ k = b + 25 * s ^ 3 →
    1 < 5 * s * t → (5 * s * t) % 2 = 1 → (5 * s * t).Coprime b →
    (5 * s * t + b) % 3 = 2 → (5 * s * t) % 8 + b % 8 = 8 →
    ((5 * s * t) ^ 3 + b ^ 5) % 512 = 0 →
    let d := 25 * s ^ 3
    5 * b ^ 4 + d * (10 * b ^ 3 + 10 * b ^ 2 * d + 5 * b * d ^ 2 + d ^ 3) ≠ 5 * t ^ 3

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 a b k ha hb hao hbo hab hk hko h3 hsum h8 h512 he
  have hlt : b < 2 ^ k := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 5 ≠ 0)).mp
    have := pow_pos (by omega : 0 < a) 3
    omega
  have hco : (2 ^ k).Coprime b := ((Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hbo)).pow_left k)
  rcases difference_descent (by omega) hlt hco he with
    ⟨s,t,hs,ht,h5,hk',ha',hQ⟩ | ⟨s,t,hs,ht,h5,hk',ha',hQ⟩
  · subst a
    exact h1 b k s t hb hbo hs ht h5 hk hko h3 hk' ha hao hab hsum h8 h512 hQ
  · subst a
    exact h2 b k s t hb hbo hs ht h5 hk hko h3 hk' ha hao hab hsum h8 h512 hQ

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H2_R1_H2_R1
