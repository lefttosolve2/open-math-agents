import OMAStatements.S_oeis_a298206

open OMA.S_oeis_a298206
open Polynomial

namespace A298206Proof

lemma prime_dvd_index {q n : ℕ} (hq : q.Prime) (h : q ∣ 18 * 2 ^ n) :
    q = 2 ∨ q = 3 := by
  rcases hq.dvd_mul.mp h with h | h
  · have hh : q ∣ 2 * (3 * 3) := h
    rcases hq.dvd_mul.mp hh with h | h
    · exact Or.inl ((Nat.prime_two.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one)
    · have h' := (hq.dvd_mul.mp h).elim id id
      exact Or.inr ((Nat.prime_three.eq_one_or_self_of_dvd q h').resolve_left hq.ne_one)
  · exact Or.inl ((Nat.prime_two.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow h)).resolve_left hq.ne_one)

lemma proper_divisor {a d : ℕ} (hd : 0 < d)
    (hp : ∀ q : ℕ, q.Prime → q ∣ 6 * d → q = 2 ∨ q = 3) :
    (a ∣ 6 * d ∧ a ≠ 6 * d) ↔ a ∣ 3 * d ∨ a ∣ 2 * d := by
  constructor
  · rintro ⟨⟨k, hk⟩, ha⟩
    have hk1 : k ≠ 1 := by
      rintro rfl
      exact ha (by simpa using hk.symm)
    have hkd := Nat.minFac_dvd k
    have hkn : k.minFac ∣ 6 * d := by
      rw [hk]
      exact dvd_mul_of_dvd_right hkd a
    rcases hp _ (Nat.minFac_prime hk1) hkn with h | h
    · rw [h] at hkd
      obtain ⟨m, hm⟩ := hkd
      left
      use m
      rw [hm] at hk
      nlinarith only [hk]
    · rw [h] at hkd
      obtain ⟨m, hm⟩ := hkd
      right
      use m
      rw [hm] at hk
      nlinarith only [hk]
  · have hA : 3 * d ∣ 6 * d := ⟨2, by ring⟩
    have hB : 2 * d ∣ 6 * d := ⟨3, by ring⟩
    rintro (ha | ha)
    · exact ⟨ha.trans hA, by have := Nat.le_of_dvd (by omega : 0 < 3 * d) ha; omega⟩
    · exact ⟨ha.trans hB, by have := Nat.le_of_dvd (by omega : 0 < 2 * d) ha; omega⟩

lemma xpow_sub_one_ne_zero {k : ℕ} (hk : 0 < k) :
    (X : Polynomial ℤ) ^ k - 1 ≠ 0 := by
  intro h
  have hh := congrArg (fun P : Polynomial ℤ => P.coeff k) h
  simp [coeff_sub, coeff_X_pow, coeff_one, Nat.ne_of_gt hk] at hh

lemma cyclo_aux {d : ℕ} (hd : 0 < d)
    (hp : ∀ q : ℕ, q.Prime → q ∣ 6 * d → q = 2 ∨ q = 3) :
    cyclotomic (6 * d) ℤ = X ^ (2 * d) - X ^ d + 1 := by
  have hN : 0 < 6 * d := by omega
  have hA : 0 < 3 * d := by omega
  have hB : 0 < 2 * d := by omega
  have hout : (6 * d).divisors = insert (6 * d) ((3 * d).divisors ∪ (2 * d).divisors) := by
    ext a
    simp only [Finset.mem_insert, Finset.mem_union, Nat.mem_divisors]
    simp [ne_of_gt hN, ne_of_gt hA, ne_of_gt hB, ← proper_divisor hd hp]
    by_cases h : a = 6 * d
    · simp [h]
    · simp [h]
  have hnot : 6 * d ∉ (3 * d).divisors ∪ (2 * d).divisors := by
    simp [Nat.mem_divisors, ← proper_divisor hd hp, ne_of_gt hA, ne_of_gt hB]
  have hinter : (3 * d).divisors ∩ (2 * d).divisors = d.divisors := by
    ext a
    simp [Nat.mem_divisors, ne_of_gt hA, ne_of_gt hB, ne_of_gt hd,
      ← Nat.dvd_gcd_iff, Nat.gcd_mul_right]
  have hh := prod_cyclotomic_eq_X_pow_sub_one hN ℤ
  rw [hout, Finset.prod_insert hnot] at hh
  have hu := Finset.prod_union_inter (f := fun i => cyclotomic i ℤ)
    (s₁ := (3 * d).divisors) (s₂ := (2 * d).divisors)
  rw [hinter, prod_cyclotomic_eq_X_pow_sub_one hd,
    prod_cyclotomic_eq_X_pow_sub_one hA, prod_cyclotomic_eq_X_pow_sub_one hB] at hu
  have he : cyclotomic (6 * d) ℤ * ((X ^ (3 * d) - 1) * (X ^ (2 * d) - 1)) =
      (X ^ (6 * d) - 1) * (X ^ d - 1) := by
    rw [← hu, ← mul_assoc, hh]
  apply mul_right_cancel₀ (mul_ne_zero (xpow_sub_one_ne_zero hA) (xpow_sub_one_ne_zero hB))
  rw [he]
  rw [Nat.mul_comm 6 d, Nat.mul_comm 3 d, Nat.mul_comm 2 d]
  simp only [pow_mul]
  ring

lemma cyclo (n : ℕ) :
    cyclotomic (18 * 2 ^ n) ℤ = X ^ (6 * 2 ^ n) - X ^ (3 * 2 ^ n) + 1 := by
  have he : 6 * (3 * 2 ^ n) = 18 * 2 ^ n := by ring
  have he' : 2 * (3 * 2 ^ n) = 6 * 2 ^ n := by ring
  have h := cyclo_aux (d := 3 * 2 ^ n) (by positivity) (by
    intro q hq h
    rw [he] at h
    exact prime_dvd_index hq h)
  simpa only [he, he'] using h

lemma prime_order (n b q : ℕ) (hn : 0 < n) (hb : 2 ≤ b) (hq : q.Prime)
    (hqv : q ∣ value n b) :
    orderOf (b : ZMod q) = 18 * 2 ^ n ∧ 18 * 2 ^ n ∣ q - 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  let x : ZMod q := b
  let d := 3 * 2 ^ n
  have hd : 0 < d := by dsimp [d]; positivity
  have hN : 6 * d = 18 * 2 ^ n := by dsimp [d]; ring
  have hexp : 6 * 2 ^ n = d * 2 := by dsimp [d]; ring
  have hle : b ^ d ≤ b ^ (d * 2) := by
    gcongr <;> omega
  have heval : (x ^ d) ^ 2 - x ^ d + 1 = 0 := by
    have hc := (ZMod.natCast_eq_zero_iff (value n b) q).2 hqv
    unfold value at hc
    rw [hexp, Nat.cast_add, Nat.cast_sub hle, Nat.cast_one, Nat.cast_pow, Nat.cast_pow,
      pow_mul] at hc
    exact hc
  have hx : x ≠ 0 := by
    intro hz
    simp [hz, Nat.ne_of_gt hd] at heval
  have hF := ZMod.pow_card_sub_one_eq_one hx
  have hFdiv : orderOf x ∣ q - 1 := orderOf_dvd_iff_pow_eq_one.mpr hF
  have hq23 : ¬ (q = 2 ∨ q = 3) := by
    intro hs
    have hh : q - 1 ∣ 2 := by
      rcases hs with rfl | rfl <;> decide
    have hx2 : x ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp (hFdiv.trans hh)
    have hde : 2 ∣ d := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      use 3 * 2 ^ m
      dsimp [d]
      rw [hm, pow_succ]
      ring
    obtain ⟨m, hm⟩ := hde
    have hxd : x ^ d = 1 := by rw [hm, pow_mul, hx2, one_pow]
    simp [hxd] at heval
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro hz
    have hh := (ZMod.natCast_eq_zero_iff 2 q).1 hz
    exact hq23 (Or.inl ((Nat.prime_two.eq_one_or_self_of_dvd q hh).resolve_left hq.ne_one))
  have hthree : (3 : ZMod q) ≠ 0 := by
    intro hz
    have hh := (ZMod.natCast_eq_zero_iff 3 q).1 hz
    exact hq23 (Or.inr ((Nat.prime_three.eq_one_or_self_of_dvd q hh).resolve_left hq.ne_one))
  have hneg : x ^ (3 * d) = -1 := by
    rw [Nat.mul_comm 3 d, pow_mul]
    linear_combination (x ^ d + 1) * heval
  have hpow : x ^ (6 * d) = 1 := by
    rw [show 6 * d = (3 * d) * 2 by omega, pow_mul, hneg]
    ring
  have hord : orderOf x ∣ 6 * d := orderOf_dvd_iff_pow_eq_one.mpr hpow
  have heq : orderOf x = 6 * d := by
    by_contra hne
    have hp : ∀ p : ℕ, p.Prime → p ∣ 6 * d → p = 2 ∨ p = 3 := by
      intro p hp h
      rw [hN] at h
      exact prime_dvd_index hp h
    rcases (proper_divisor hd hp).mp ⟨hord, hne⟩ with h | h
    · have hpos : x ^ (3 * d) = 1 := orderOf_dvd_iff_pow_eq_one.mp h
      apply htwo
      linear_combination hneg - hpos
    · have hpos : (x ^ d) ^ 2 = 1 := by
        rw [← pow_mul, Nat.mul_comm d 2]
        exact orderOf_dvd_iff_pow_eq_one.mp h
      have hy : x ^ d = 2 := by linear_combination hpos - heval
      apply hthree
      calc
        (3 : ZMod q) = (2 : ZMod q) ^ 2 - 1 := by ring
        _ = 0 := by rw [← hy, hpos, sub_self]
  rw [hN] at heq
  exact ⟨heq, heq ▸ hFdiv⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma is_term : IsTerm 1 3 := by
  refine ⟨by decide, ?_, ?_⟩
  · change Nat.Prime 530713
    norm_num
  · intro c hc hp
    by_contra h
    have he : c = 2 := by omega
    subst c
    change Nat.Prime 4033 at hp
    norm_num at hp

end A298206Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a298206.main := by
  exact ⟨A298206Proof.cyclo, A298206Proof.prime_order, A298206Proof.is_term⟩
