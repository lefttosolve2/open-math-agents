import OMAReductions.R_OeisA259667_conjecture_2_R2
import Mathlib

namespace OeisA259667C2R2H1

private def M : ℕ := 3 ^ 22

private def powMod4 : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
    let half := powMod4 ((n + 1) / 2)
    let sq := (half * half) % M
    if (n + 1) % 2 == 0 then sq else (4 * sq) % M
termination_by n => n

private lemma powMod4_spec (n : ℕ) : powMod4 n = 4 ^ n % M := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [powMod4, M]
    | n + 1 =>
      unfold powMod4
      have hsub := ih ((n + 1) / 2) (by omega)
      rw [hsub]
      dsimp only
      have hsq : (4 ^ ((n + 1) / 2) % M * (4 ^ ((n + 1) / 2) % M)) % M = 4 ^ (2 * ((n + 1) / 2)) % M := by
        rw [← Nat.mul_mod, ← pow_add, show (n + 1) / 2 + (n + 1) / 2 = 2 * ((n + 1) / 2) by omega]
      split_ifs with hev
      · simp only [beq_iff_eq] at hev
        rw [hsq, show 2 * ((n + 1) / 2) = n + 1 by omega]
      · simp only [beq_iff_eq] at hev
        rw [hsq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
            ← pow_succ', show 2 * ((n + 1) / 2) + 1 = n + 1 by omega]

private def hasTwo : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, x =>
    if x == 0 then false
    else if x % 3 == 2 then true
    else hasTwo fuel (x / 3)

private lemma hasTwo_spec : ∀ fuel x, hasTwo fuel x = true → 2 ∈ Nat.digits 3 x
  | 0, _, h => by simp [hasTwo] at h
  | fuel + 1, x, h => by
    unfold hasTwo at h
    by_cases hx0 : x = 0
    · subst hx0; simp at h
    · have hx0f : (x == 0) = false := beq_false_of_ne hx0
      simp only [hx0f, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hm2 : x % 3 = 2
      · rw [Nat.digits_def' (by omega) (by omega), hm2]
        exact List.mem_cons_self
      · have hm2f : (x % 3 == 2) = false := beq_false_of_ne hm2
        simp only [hm2f, Bool.false_eq_true, ↓reduceIte] at h
        rw [Nat.digits_def' (by omega) (by omega)]
        exact List.mem_cons_of_mem _ (hasTwo_spec fuel (x / 3) h)

private def checkRange : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | x, j, len + 1 =>
    (j == 0 || j == 1 || j == 4 || hasTwo 22 x) && checkRange ((4 * x) % M) (j + 1) len

private lemma checkRange_spec : ∀ len j x, x = 4 ^ j % M → checkRange x j len = true →
    ∀ k, j ≤ k → k < j + len → k ≠ 0 → k ≠ 1 → k ≠ 4 → hasTwo 22 (4 ^ k % M) = true
  | 0, _, _, _, _, _, h1, h2, _, _, _ => by omega
  | len + 1, j, x, hx, h, k, h1, h2, hk0, hk1, hk4 => by
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases hkj : k = j
    · subst hkj
      have h0 : (k == 0) = false := beq_false_of_ne hk0
      have h1f : (k == 1) = false := beq_false_of_ne hk1
      have h4f : (k == 4) = false := beq_false_of_ne hk4
      have hc := h.1
      simp only [h0, h1f, h4f, Bool.false_or] at hc
      rwa [← hx]
    · have hnext : (4 * x) % M = 4 ^ (j + 1) % M := by
        rw [hx, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ']
      exact checkRange_spec len (j + 1) ((4 * x) % M) hnext h.2 k (by omega) (by omega) hk0 hk1 hk4

private lemma c0 : checkRange (powMod4 0) 0 1650 = true := by decide +kernel
private lemma c1 : checkRange (powMod4 1650) 1650 1650 = true := by decide +kernel
private lemma c2 : checkRange (powMod4 3300) 3300 1650 = true := by decide +kernel
private lemma c3 : checkRange (powMod4 4950) 4950 1611 = true := by decide +kernel

end OeisA259667C2R2H1

open OeisA259667C2R2H1 in
theorem OMA.solution : OMA.R_OeisA259667_conjecture_2_R2.H1 := by
  intro j hj h0 h1 h4
  apply hasTwo_spec 22
  by_cases ha : j < 1650
  · exact checkRange_spec 1650 0 _ (powMod4_spec 0) c0 j (by omega) ha h0 h1 h4
  · by_cases hb : j < 3300
    · exact checkRange_spec 1650 1650 _ (powMod4_spec 1650) c1 j (by omega) hb h0 h1 h4
    · by_cases hc : j < 4950
      · exact checkRange_spec 1650 3300 _ (powMod4_spec 3300) c2 j (by omega) hc h0 h1 h4
      · exact checkRange_spec 1611 4950 _ (powMod4_spec 4950) c3 j (by omega) (by omega) h0 h1 h4
