import OMAStatements.S_oeis_a262375

/-
Disproof at n = 25: 4 * 25! - 1 = 61651424911 * 1006381284177809 with both factors prime
(Lucas certificates with witness 3), so term 25 = 61651424911 exceeds every earlier term
(each earlier term is at most 4 * 11! - 1 = 159667199), while value 25 is not prime.
-/

namespace OMA.A262375Proof

open OMA.S_oeis_a262375

/-- Modular exponentiation by repeated squaring, with fuel. -/
def pm : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then pm f (a * a % m) (e / 2) m
    else a * pm f (a * a % m) (e / 2) m % m

theorem pm_eq : ∀ f a e m, e < 2 ^ f → pm f a e m = a ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro a e m h
    have h0 : e = 0 := by simpa using h
    subst h0
    simp [pm]
  | succ f ih =>
    intro a e m h
    have he : e / 2 < 2 ^ f := by
      rw [pow_succ] at h
      omega
    by_cases h0 : e = 0
    · subst h0
      simp [pm]
    · have key : pm f (a * a % m) (e / 2) m = a ^ (2 * (e / 2)) % m := by
        rw [ih _ _ _ he, ← Nat.pow_mod, pow_mul, sq]
      simp only [pm, h0, if_false]
      by_cases h2 : e % 2 = 0
      · rw [if_pos h2, key, show 2 * (e / 2) = e by omega]
      · rw [if_neg h2, key, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ',
          show 2 * (e / 2) + 1 = e by omega]

theorem zpow_eq (p a e : ℕ) : ((a : ZMod p) ^ e = 1) ↔ (a ^ e % p = 1 % p) := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']

theorem eq_of_pm (p a e : ℕ) (he : e < 2 ^ 64) (h : pm 64 a e p = 1 % p) :
    (a : ZMod p) ^ e = 1 := by
  rw [zpow_eq, ← pm_eq 64 a e p he]
  exact h

theorem ne_of_pm (p a e : ℕ) (he : e < 2 ^ 64) (h : pm 64 a e p ≠ 1 % p) :
    (a : ZMod p) ^ e ≠ 1 := by
  rw [Ne, zpow_eq, ← pm_eq 64 a e p he]
  exact h

theorem mem_of_dvd_prod (r : ℕ) (hr : r.Prime) :
    ∀ l : List ℕ, (∀ x ∈ l, x.Prime) → r ∣ l.prod → r ∈ l := by
  intro l
  induction l with
  | nil =>
    intro _ h
    simp only [List.prod_nil, Nat.dvd_one] at h
    exact absurd h hr.one_lt.ne'
  | cons x xs ih =>
    intro hl h
    rw [List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hr).mp h with h1 | h1
    · have := (Nat.prime_dvd_prime_iff_eq hr (hl x (by simp))).mp h1
      simp [this]
    · have := ih (fun y hy => hl y (by simp [hy])) h1
      simp [this]

theorem prime_p : Nat.Prime 61651424911 := by
  apply lucas_primality 61651424911 ((3 : ℕ) : ZMod 61651424911)
  · exact eq_of_pm _ _ _ (by norm_num) (by decide)
  · intro r hr hd
    have hl : r ∈ [2, 3, 5, 9181, 223837] := by
      apply mem_of_dvd_prod r hr
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num
      · simpa using hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl
    all_goals exact ne_of_pm _ _ _ (by norm_num) (by decide)

theorem prime_q : Nat.Prime 1006381284177809 := by
  apply lucas_primality 1006381284177809 ((3 : ℕ) : ZMod 1006381284177809)
  · exact eq_of_pm _ _ _ (by norm_num) (by decide)
  · intro r hr hd
    have hl : r ∈ [2, 2, 2, 2, 7, 11, 47, 157, 8219, 13469] := by
      apply mem_of_dvd_prod r hr
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      · simpa using hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ne_of_pm _ _ _ (by norm_num) (by decide)

theorem value25 : value 25 = 61651424911 * 1006381284177809 := by
  norm_num [value]

theorem term25 : 61651424911 ≤ term 25 := by
  unfold term
  rw [value25]
  have hne : 61651424911 * 1006381284177809 ≠ 1 := by norm_num
  have hm := Nat.minFac_prime hne
  have hd := Nat.minFac_dvd (61651424911 * 1006381284177809)
  rcases (Nat.Prime.dvd_mul hm).mp hd with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hm prime_p).mp h]
  · rw [(Nat.prime_dvd_prime_iff_eq hm prime_q).mp h]
    norm_num

theorem tk (k m : ℕ) (hm : 2 ≤ m) (hd : m ∣ value k) (hb : m ≤ 159667199) :
    term k ≤ 159667199 :=
  le_trans (Nat.minFac_le_of_dvd hm hd) hb

theorem earlier : ∀ k < 25, term k ≤ 159667199 := by
  intro k hk
  interval_cases k
  · exact tk 0 3 (by norm_num) (by norm_num [value]) (by norm_num)
  · exact tk 1 3 (by norm_num) (by norm_num [value]) (by norm_num)
  · exact tk 2 7 (by norm_num) (by norm_num [value]) (by norm_num)
  · exact tk 3 23 (by norm_num) (by norm_num [value]) (by norm_num)
  · exact tk 4 5 (by norm_num) (by norm_num [value]) (by norm_num)
  · exact tk 5 479 (by norm_num) (by norm_num [value]) (by norm_num)
  · exact tk 6 2879 (by norm_num) (by norm_num [value]) (by norm_num)
  · exact tk 7 19 (by norm_num) (by norm_num [value]) (by norm_num)
  · exact tk 8 17 (by norm_num) (by norm_num [value]) (by norm_num)
  · exact tk 9 569 (by norm_num) (by norm_num [value]) (by norm_num)
  · exact tk 10 14515199 (by norm_num) (by norm_num [value]) (by norm_num)
  · exact tk 11 159667199 (by norm_num) (by norm_num [value]) (by norm_num)
  · exact tk 12 73 (by norm_num) (by norm_num [value]) (by norm_num)
  · exact tk 13 47 (by norm_num) (by norm_num [value]) (by norm_num)
  · exact tk 14 61 (by norm_num) (by norm_num [value]) (by norm_num)
  · exact tk 15 4993 (by norm_num) (by norm_num [value]) (by norm_num)
  · exact tk 16 43 (by norm_num) (by norm_num [value]) (by norm_num)
  · exact tk 17 455999 (by norm_num) (by norm_num [value]) (by norm_num)
  · exact tk 18 409 (by norm_num) (by norm_num [value]) (by norm_num)
  · exact tk 19 1562713 (by norm_num) (by norm_num [value]) (by norm_num)
  · exact tk 20 1249 (by norm_num) (by norm_num [value]) (by norm_num)
  · exact tk 21 59 (by norm_num) (by norm_num [value]) (by norm_num)
  · exact tk 22 50207 (by norm_num) (by norm_num [value]) (by norm_num)
  · exact tk 23 29 (by norm_num) (by norm_num [value]) (by norm_num)
  · exact tk 24 71 (by norm_num) (by norm_num [value]) (by norm_num)

theorem not_prime25 : ¬ (value 25).Prime := by
  rw [value25]
  intro h
  rcases Nat.prime_mul_iff.mp h with ⟨_, h1⟩ | ⟨_, h1⟩ <;> norm_num at h1

end OMA.A262375Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a262375.main) := by
  intro h
  have hrec : ∀ k < 25, OMA.S_oeis_a262375.term k ≤ OMA.S_oeis_a262375.term 25 := by
    intro k hk
    have h1 := OMA.A262375Proof.earlier k hk
    have h2 := OMA.A262375Proof.term25
    omega
  exact OMA.A262375Proof.not_prime25 ((h 25).mp hrec)
