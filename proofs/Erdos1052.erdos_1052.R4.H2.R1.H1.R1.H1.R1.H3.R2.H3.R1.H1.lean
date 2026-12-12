import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H3_R2_H3_R1

-- Credit: @NathanNT
namespace FifthLayer

-- This is the fifth cyclotomic polynomial evaluated at -x.
private def layer (x : ℕ) : ℕ := (x - 1) * x * (x ^ 2 + 1) + 1

private lemma identity (x : ℕ) (hx : 2 ≤ x) :
    (x + 1) * layer x = x ^ 5 + 1 := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ x by omega)
  unfold layer
  rw [Nat.add_sub_cancel_left]
  ring

private lemma reduce (x d : ℕ) (hx : 2 ≤ x) (h : d ∣ layer x) :
    ((x : ZMod d) - 1) * x * ((x : ZMod d) ^ 2 + 1) + 1 = 0 := by
  rw [← ZMod.natCast_eq_zero_iff] at h
  unfold layer at h
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (show 1 ≤ x by omega),
    Nat.cast_one] using h

-- A prime other than five occurs because the layer exceeds five, and
-- checking all residues modulo 25 rules out a second factor of five.
private lemma other_prime (x : ℕ) (hx : 2 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ p ∣ layer x ∧ p ≠ 5 := by
  have large : 5 < layer x := by
    have le : 1 * 2 * (2 ^ 2 + 1) + 1 ≤ layer x := by
      exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul (by omega) hx)
        (Nat.add_le_add_right (Nat.pow_le_pow_left hx 2) 1)) 1
    omega
  by_cases h : 5 ∣ layer x
  · obtain ⟨m, hm⟩ := h
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    refine ⟨p, hp, hd.trans (by rw [hm]; exact dvd_mul_left _ _), ?_⟩
    rintro rfl
    have no : ∀ a : ZMod 25, (a - 1) * a * (a ^ 2 + 1) + 1 ≠ 0 := by decide
    apply no x
    apply reduce x 25 hx
    rw [hm]
    exact mul_dvd_mul (dvd_refl 5) hd
  · obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show layer x ≠ 1 by omega)
    exact ⟨p, hp, hd, fun e => h (e ▸ hd)⟩

private lemma step (b k : ℕ) (hb : 2 ≤ b) :
    ∃ p : ℕ, p.Prime ∧ p ∣ 1 + b ^ (5 ^ (k + 1)) ∧ 5 ^ (k + 1) ∣ p - 1 := by
  let x := b ^ (5 ^ k)
  have hx : 2 ≤ x := hb.trans (Nat.le_self_pow (by positivity) b)
  obtain ⟨p, hp, hd, h5⟩ := other_prime x hx
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have target : p ∣ 1 + b ^ (5 ^ (k + 1)) := by
    rw [pow_succ 5, pow_mul, add_comm, ← identity x hx]
    exact hd.trans (dvd_mul_left _ _)
  refine ⟨p, hp, target, ?_⟩
  have odd5 : Odd (5 : ℕ) := by decide
  have full : (-(b : ZMod p)) ^ (5 ^ (k + 1)) = 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_pow] at target
    rw [(odd5.pow).neg_pow]
    exact (eq_neg_of_add_eq_zero_left target).symm
  have prev : (-(b : ZMod p)) ^ (5 ^ k) ≠ 1 := by
    intro he
    rw [(odd5.pow).neg_pow] at he
    have eq : (x : ZMod p) = -1 := by
      rw [show x = b ^ (5 ^ k) from rfl, Nat.cast_pow]
      rw [← he, neg_neg]
    have h := reduce x p hx hd
    rw [eq] at h
    have hp5 : p ∣ 5 := by
      rw [← ZMod.natCast_eq_zero_iff]
      norm_num at h ⊢
      exact h
    exact h5 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hp5)
  have ne : -(b : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by positivity)] at full
    exact zero_ne_one full
  rw [← orderOf_eq_prime_pow prev full]
  exact ZMod.orderOf_dvd_card_sub_one ne

end FifthLayer

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H3_R2_H3_R1.H1 := by
  intro q e k hq he hk hd
  obtain _ | k := k
  · omega
  obtain ⟨m, rfl⟩ := hd
  have hm : m ≠ 0 := by rintro rfl; simp at he
  rw [mul_comm, pow_mul]
  exact FifthLayer.step _ k (hq.two_le.trans (Nat.le_self_pow hm q))
