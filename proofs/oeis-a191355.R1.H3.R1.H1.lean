import OMAReductions.R_oeis_a191355_R1_H3_R1
import Mathlib.Tactic.IntervalCases

namespace A191355Prefix96

open OMA.S_oeis_a191355 OMA.R_oeis_a191355_R1_H3_R1

private def rev4 (n : ℕ) : ℕ :=
  1000 * (n % 10) + 100 * (n / 10 % 10) + 10 * (n / 100 % 10) + n / 1000 % 10

private theorem rev4_mod (n : ℕ) : rev4 (n % 10000) = rev4 n := by
  unfold rev4
  omega

private theorem split4 (n : ℕ) :
    n % 10000 = 1000 * (n / 1000 % 10) + 100 * (n / 100 % 10) +
      10 * (n / 10 % 10) + n % 10 := by
  have e0 := Nat.div_add_mod n 10
  have e1 := Nat.div_add_mod (n / 10) 10
  have e2 := Nat.div_add_mod (n / 100) 10
  have e3 := Nat.div_add_mod (n / 1000) 10
  have e4 := Nat.div_add_mod n 10000
  norm_num [Nat.div_div_eq_div_mul] at e1 e2 e3
  omega

private theorem digit_sym {n d : ℕ} (hn : n ≠ 0) (hd : d = (Nat.digits 10 n).length)
    (hp : IsPal n) (i : ℕ) (hi : i < d) :
    n / 10 ^ i % 10 = n / 10 ^ (d - 1 - i) % 10 := by
  subst d
  exact (digit_get hn hi).symm.trans
    ((pal_sym hn hp hi).trans (digit_get hn (by omega)))

private theorem pal_four {n d : ℕ} (hn : n ≠ 0) (hd : d = (Nat.digits 10 n).length)
    (hp : IsPal n) (h4 : 4 ≤ d) :
    n / 10 ^ (d - 4) = rev4 n ∧ n % 10000 = rev4 (n / 10 ^ (d - 4)) := by
  let p := n / 10 ^ (d - 4)
  have hscale : 10 ^ d = 10 ^ (d - 4) * 10000 := by
    calc
      10 ^ d = 10 ^ ((d - 4) + 4) := by congr 1; omega
      _ = _ := by rw [pow_add]; norm_num
  have hp0 : p < 10000 := Nat.div_lt_of_lt_mul (by
    rw [← hscale]
    exact (pow_bounds hn hd).2)
  have hdigit (i : ℕ) (hi : i < 4) :
      p / 10 ^ i % 10 = n / 10 ^ (3 - i) % 10 := by
    have hs := digit_sym hn hd hp (d - 4 + i) (by omega)
    rw [show d - 1 - (d - 4 + i) = 3 - i by omega] at hs
    dsimp only [p]
    rwa [Nat.div_div_eq_div_mul, ← pow_add]
  have h0 : p % 10 = n / 1000 % 10 := by simpa using hdigit 0 (by decide)
  have h1 : p / 10 % 10 = n / 100 % 10 := by simpa using hdigit 1 (by decide)
  have h2 : p / 100 % 10 = n / 10 % 10 := by simpa using hdigit 2 (by decide)
  have h3 : p / 1000 % 10 = n % 10 := by simpa using hdigit 3 (by decide)
  have psplit := split4 p
  rw [Nat.mod_eq_of_lt hp0] at psplit
  change p = rev4 n ∧ n % 10000 = rev4 p
  unfold rev4
  constructor
  · rw [psplit, h0, h1, h2, h3]
  · rw [split4 n, h0, h1, h2, h3]

private theorem mul_interval (n r : ℕ) (hr : 0 < r) :
    (n / r) * r ≤ n ∧ n < (n / r + 1) * r := by
  exact ⟨Nat.div_mul_le_self n r, (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self _)⟩

private theorem disjoint4 : ∀ t : Fin 40,
    let p : ℕ := 9650 + t.val
    let R := rev4 ((rev4 p) ^ 3 % 10000)
    (p + 1) ^ 3 ≤ R * 10 ^ 8 ∨ (R + 1) * 10 ^ 8 ≤ p ^ 3 := by
  decide

private theorem noCube : OMA.R_oeis_a191355_R1_H3_R1.H1 := by
  intro k hk10 hk9 hkpal hp3 hcPal
  let d := (Nat.digits 10 k).length
  have hd : d = (Nat.digits 10 k).length := rfl
  have hk0 : k ≠ 0 := by omega
  change (k / 10 ^ (d - 3) = 965 ∨ k / 10 ^ (d - 3) = 966 ∨
    k / 10 ^ (d - 3) = 967 ∨ k / 10 ^ (d - 3) = 968) at hp3
  have h4 : 4 ≤ d := by
    by_contra! h
    have he : d - 3 = 0 := by omega
    simp only [he, pow_zero, Nat.div_one] at hp3
    omega
  let b : ℕ := 10 ^ (d - 4)
  let p : ℕ := k / b
  have hb : 0 < b := pow_pos (by decide) _
  have hpdiv : p / 10 = k / 10 ^ (d - 3) := by
    have he : d - 3 = (d - 4) + 1 := by omega
    dsimp only [p, b]
    rw [Nat.div_div_eq_div_mul, he, pow_succ]
  have hpmin : 9650 ≤ p := by omega
  have hpmax : p < 9690 := by omega
  have hbound : p ^ 3 * b ^ 3 ≤ k ^ 3 ∧ k ^ 3 < (p + 1) ^ 3 * b ^ 3 := by
    have hi := mul_interval k b hb
    exact ⟨by simpa only [mul_pow] using Nat.pow_le_pow_left hi.1 3,
      by simpa only [mul_pow] using Nat.pow_lt_pow_left hi.2 (by decide : 3 ≠ 0)⟩
  have hfactor (i e : ℕ) (he : e = i + 3 * (d - 4)) :
      10 ^ e = 10 ^ i * b ^ 3 := by
    dsimp only [b]
    rw [he, pow_add, ← pow_mul, Nat.mul_comm 3]
  have hlo : 10 ^ (3 * d - 1) ≤ k ^ 3 := by
    have hsc := hfactor 11 (3 * d - 1) (by omega)
    rw [hsc]
    have hpow : 10 ^ 11 ≤ p ^ 3 :=
      (by decide : 10 ^ 11 ≤ (9650 : ℕ) ^ 3).trans (Nat.pow_le_pow_left hpmin 3)
    exact (Nat.mul_le_mul_right _ hpow).trans hbound.1
  have hhi : k ^ 3 < 10 ^ (3 * d) := by
    have hkhi := (pow_bounds hk0 hd).2
    have h := Nat.pow_lt_pow_left hkhi (by decide : 3 ≠ 0)
    rwa [← pow_mul, Nat.mul_comm d] at h
  have hc0 : k ^ 3 ≠ 0 := pow_ne_zero 3 hk0
  have hlen : 3 * d = (Nat.digits 10 (k ^ 3)).length := by
    have hl := (Nat.lt_digits_length_iff (by decide : 1 < 10) (k ^ 3)).2 hlo
    have hu := (Nat.digits_length_le_iff (by decide : 1 < 10) (k ^ 3)).2 hhi
    omega
  let R : ℕ := k ^ 3 / 10 ^ (3 * d - 4)
  have hkrev : k % 10000 = rev4 p := (pal_four hk0 hd hkpal h4).2
  have hRev : R = rev4 ((rev4 p) ^ 3 % 10000) := by
    calc
      R = rev4 (k ^ 3) := (pal_four hc0 hlen hcPal (by omega)).1
      _ = rev4 ((k ^ 3) % 10000) := (rev4_mod _).symm
      _ = _ := by rw [← hkrev, Nat.pow_mod]
  have hbscale := hfactor 8 (3 * d - 4) (by omega)
  have hcInterval := mul_interval (k ^ 3) (10 ^ (3 * d - 4)) (by positivity)
  change R * 10 ^ (3 * d - 4) ≤ k ^ 3 ∧ k ^ 3 < (R + 1) * 10 ^ (3 * d - 4) at hcInterval
  simp only [hbscale, ← Nat.mul_assoc] at hcInterval
  let t : Fin 40 := ⟨p - 9650, by omega⟩
  have he : 9650 + t.val = p := by dsimp [t]; omega
  have hdis := disjoint4 t
  dsimp only at hdis
  rw [he, ← hRev] at hdis
  rcases hdis with hd | hd
  · exact (not_le_of_gt hbound.2) ((Nat.mul_le_mul_right (b ^ 3) hd).trans hcInterval.1)
  · exact (not_le_of_gt hcInterval.2) ((Nat.mul_le_mul_right (b ^ 3) hd).trans hbound.1)

end A191355Prefix96

theorem OMA.solution : OMA.R_oeis_a191355_R1_H3_R1.H1 := A191355Prefix96.noCube
