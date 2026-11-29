import OMAReductions.R_Erdos396_erdos_396_R8_H2_R1

namespace OMA.R_Erdos396_erdos_396_R8_H2_R1_H3_R1

-- At modulus q, doubling carries if 2 * (n % q) ≥ q, and subtracting
-- the window length borrows if n % q is smaller than the length modulo q.
-- Levels where both occur cancel. The excess carries must pay for the
-- complete periods of length q in the window as well as unmatched borrows.
def H1 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧ ∀ p : ℕ, p.Prime → p ∣ Nat.descFactorial n (k + 1) →
    let levels := Finset.Icc 1 (2 * n)
    let q := fun a : ℕ => p ^ a
    let C := levels.filter fun a => q a ≤ 2 * (n % q a)
    let B := levels.filter fun a => n % q a < (k + 1) % q a
    (∑ a ∈ levels, (k + 1) / q a) + (B \ C).card ≤ (C \ B).card

-- Telescoping the quotients of n and 2*n counts the doubling carries.
def H2 : Prop :=
  ∀ n p : ℕ, p.Prime →
    let C := (Finset.Icc 1 (2 * n)).filter fun a => p ^ a ≤ 2 * (n % p ^ a)
    (p.digits (2 * n)).sum + (p - 1) * C.card = 2 * (p.digits n).sum

-- The quotient difference at one level is the number of complete periods
-- plus one precisely when subtraction borrows at that level.
def H3 : Prop :=
  ∀ n t p : ℕ, t ≤ n → p.Prime →
    let levels := Finset.Icc 1 (2 * n)
    let B := levels.filter fun a => n % p ^ a < t % p ^ a
    (p - 1) * t + (p.digits (n - t)).sum =
      (p.digits n).sum + (p - 1) * ((∑ a ∈ levels, t / p ^ a) + B.card)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R8_H2_R1.H3 := by
  intro windows double subtract k
  obtain ⟨n, hkn, hn⟩ := windows k
  refine ⟨n, hkn, ?_⟩
  intro p hp hd
  let levels := Finset.Icc 1 (2 * n)
  let C := levels.filter fun a => p ^ a ≤ 2 * (n % p ^ a)
  let B := levels.filter fun a => n % p ^ a < (k + 1) % p ^ a
  let s := ∑ a ∈ levels, (k + 1) / p ^ a
  have hw : s + (B \ C).card ≤ (C \ B).card := hn p hp hd
  have hb := Finset.card_sdiff_add_card_inter B C
  have hc := Finset.card_sdiff_add_card_inter C B
  rw [Finset.inter_comm C B] at hc
  have budget : s + B.card ≤ C.card := by omega
  have hmul := Nat.mul_le_mul_left (p - 1) budget
  have hdouble : (p.digits (2 * n)).sum + (p - 1) * C.card = _ := double n p hp
  have hsub : (p - 1) * (k + 1) + (p.digits (n - (k + 1))).sum =
      (p.digits n).sum + (p - 1) * (s + B.card) := subtract n (k + 1) p hkn hp
  omega

end OMA.R_Erdos396_erdos_396_R8_H2_R1_H3_R1
