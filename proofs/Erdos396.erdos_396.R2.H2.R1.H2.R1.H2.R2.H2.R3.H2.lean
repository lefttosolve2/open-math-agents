import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R3
import Mathlib

private lemma mod_pow_succ_eq {n p r : ℕ} (hp : 0 < p) :
    n % p ^ (r + 1) = ((n / p ^ r) % p) * p ^ r + n % p ^ r := by
  let q := n / p ^ r
  have hpr : 0 < p ^ r := pow_pos hp r
  have hlt1 : n % p ^ r < p ^ r := Nat.mod_lt n hpr
  have hlt2 : q % p < p := Nat.mod_lt q hp
  have hlow_lt : (q % p) * p ^ r + n % p ^ r < p ^ (r + 1) := by
    calc
      (q % p) * p ^ r + n % p ^ r < (q % p) * p ^ r + p ^ r := Nat.add_lt_add_left hlt1 _
      _ = (q % p + 1) * p ^ r := by ring
      _ ≤ p * p ^ r := Nat.mul_le_mul_right _ hlt2
      _ = p ^ (r + 1) := by rw [pow_succ']
  have hdecomp : n = ((q % p) * p ^ r + n % p ^ r) + p ^ (r + 1) * (q / p) := by
    have hn1 := (Nat.div_add_mod n (p ^ r)).symm
    have hq1 := (Nat.div_add_mod q p).symm
    calc
      n = p ^ r * q + n % p ^ r := hn1
      _ = p ^ r * (p * (q / p) + q % p) + n % p ^ r := by rw [← hq1]
      _ = ((q % p) * p ^ r + n % p ^ r) + (p * p ^ r) * (q / p) := by ring
      _ = ((q % p) * p ^ r + n % p ^ r) + p ^ (r + 1) * (q / p) := by rw [pow_succ']
  conv_lhs => rw [hdecomp]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow_lt]

private lemma no_carry_of_small_digits {n p : ℕ} (hp : 0 < p) :
    ∀ j : ℕ, (∀ r < j, 2 * ((n / p ^ r) % p) < p) → 2 * (n % p ^ j) < p ^ j
  | 0, _ => by simp [Nat.mod_one]
  | j + 1, hsmall => by
      have ih := no_carry_of_small_digits hp j (fun r hr => hsmall r (Nat.lt_succ_of_lt hr))
      have hj := hsmall j (Nat.lt_succ_self j)
      have hm := mod_pow_succ_eq (n := n) (r := j) hp
      have hpj : 1 ≤ p ^ j := Nat.one_le_pow j p hp
      have hmul : (2 * ((n / p ^ j) % p)) * p ^ j ≤ (p - 1) * p ^ j :=
        Nat.mul_le_mul_right (p ^ j) (by omega)
      have hps : (p - 1) * p ^ j + p ^ j = p ^ (j + 1) := by
        calc
          (p - 1) * p ^ j + p ^ j = ((p - 1) + 1) * p ^ j := by ring
          _ = p * p ^ j := by rw [Nat.sub_add_cancel hp]
          _ = p ^ (j + 1) := (pow_succ' p j).symm
      rw [hm]
      nlinarith

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R3.H2 := by
  intro p n hp ⟨j, _hj1, hcarry⟩
  by_contra hnone
  have hsmall : ∀ r < j, 2 * ((n / p ^ r) % p) < p := by
    intro r _hr
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp only [pow_zero, Nat.div_one]
      by_contra hge
      exact hnone (Or.inl (by omega))
    · by_contra hge
      exact hnone (Or.inr ⟨r, hrpos, by omega⟩)
  have hlt := no_carry_of_small_digits (n := n) hp.pos j hsmall
  omega
