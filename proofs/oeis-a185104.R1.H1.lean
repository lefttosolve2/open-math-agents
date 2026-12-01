import OMAReductions.R_oeis_a185104_R1
import Mathlib.NumberTheory.LucasPrimality

-- Lucas primality certificate for the repunit R19 = 1111111111111111111:
-- R19 - 1 = 2 * 3^2 * 5 * 7 * 11 * 13 * 19 * 37 * 52579 * 333667, witness 3.

namespace OMA

/-- Modular exponentiation by repeated squaring, with fuel. -/
def a185104pmod (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
      if e = 0 then 1 % m else
        if e % 2 = 0 then a185104pmod b m fuel (e / 2) * a185104pmod b m fuel (e / 2) % m
        else a185104pmod b m fuel (e / 2) * a185104pmod b m fuel (e / 2) % m * b % m

theorem a185104pmod_eq (b m : ℕ) : ∀ fuel e, e < 2 ^ fuel → a185104pmod b m fuel e = b ^ e % m
  | 0, e, he => by
      have : e = 0 := by simpa using he
      subst this
      simp [a185104pmod]
  | fuel + 1, e, he => by
      have ih := a185104pmod_eq b m fuel (e / 2) (by rw [pow_succ] at he; omega)
      unfold a185104pmod
      split_ifs with h0 h2
      · subst h0
        simp
      · rw [ih, ← Nat.mul_mod, ← pow_add]
        congr 2
        omega
      · rw [ih, ← Nat.mul_mod, ← pow_add, Nat.mod_mul_mod, ← pow_succ]
        congr 2
        omega

theorem a185104mem {q : ℕ} (hq : q.Prime) :
    ∀ L : List ℕ, (∀ r ∈ L, r.Prime) → q ∣ L.prod → q ∈ L
  | [], _, h => by
      simp at h
      exact absurd h hq.ne_one
  | r :: L, hL, h => by
      rw [List.prod_cons] at h
      rcases (Nat.Prime.dvd_mul hq).1 h with h1 | h1
      · have := (Nat.prime_dvd_prime_iff_eq hq (hL r (by simp))).1 h1
        simp [this]
      · exact List.mem_cons_of_mem _
          (a185104mem hq L (fun s hs => hL s (by simp [hs])) h1)

theorem a185104lucas (p a fuel : ℕ) (hp : 1 < p) (hfuel : p - 1 < 2 ^ fuel)
    (ha : a185104pmod a p fuel (p - 1) = 1)
    (hd : ∀ q : ℕ, q.Prime → q ∣ p - 1 → a185104pmod a p fuel ((p - 1) / q) ≠ 1) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [a185104pmod_eq _ _ _ _ hfuel] at ha
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, ha, Nat.cast_one]
  · intro q hq hqd h
    apply hd q hq hqd
    have hle : (p - 1) / q < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
    rw [a185104pmod_eq _ _ _ _ hle]
    have h' : ((a ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [Nat.cast_pow, Nat.cast_one]
      exact h
    rw [ZMod.natCast_eq_natCast_iff'] at h'
    rw [h', Nat.one_mod_eq_one.2 (by omega)]

end OMA

theorem OMA.solution : OMA.R_oeis_a185104_R1.H1 := by
  have hR : OMA.S_oeis_a185104.repunit 19 = 1111111111111111111 := by
    norm_num [OMA.S_oeis_a185104.repunit]
  rw [OMA.R_oeis_a185104_R1.H1, hR]
  apply OMA.a185104lucas 1111111111111111111 3 64 (by norm_num) (by norm_num)
    (by decide +kernel)
  intro q hq hqd
  have hL : (1111111111111111111 - 1 : ℕ) =
      [2, 3, 3, 5, 7, 11, 13, 19, 37, 52579, 333667].prod := by norm_num
  rw [hL] at hqd
  have hmem := OMA.a185104mem hq _ (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num) hqd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel
