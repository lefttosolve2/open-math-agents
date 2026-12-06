import OMAStatements.S_oeis_a321855
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

-- Reduction oeis-a321855.R1 of A321855: Number of permutations f of {1,...,n} such that prime(k)*prime(f(k)) - 2 is prime for every k = 1,...,n.
-- Credit: @samuelmichelich
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a321855_R1

open OMA.S_oeis_a321855

private lemma prime0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
private lemma prime1 : Nat.nth Nat.Prime 1 = 3 := Nat.nth_prime_one_eq_three
private lemma prime2 : Nat.nth Nat.Prime 2 = 5 := Nat.nth_prime_two_eq_five
private lemma prime3 : Nat.nth Nat.Prime 3 = 7 := Nat.nth_prime_three_eq_seven
private lemma prime4 : Nat.nth Nat.Prime 4 = 11 := Nat.nth_prime_four_eq_eleven

private lemma prime5 : Nat.nth Nat.Prime 5 = 13 :=
  Nat.nth_count (by decide : Nat.Prime 13)

private lemma prime6 : Nat.nth Nat.Prime 6 = 17 :=
  Nat.nth_count (by decide : Nat.Prime 17)

private lemma prime7 : Nat.nth Nat.Prime 7 = 19 :=
  Nat.nth_count (by decide : Nat.Prime 19)

private lemma prime8 : Nat.nth Nat.Prime 8 = 23 :=
  Nat.nth_count (by decide : Nat.Prime 23)

private lemma both_of_exchange {n : ℕ} (f : Equiv.Perm (Fin n)) (hf : Good f)
    {i j : Fin n} (hne : i ≠ j)
    (hij : (Nat.nth Nat.Prime i * Nat.nth Nat.Prime (f j) - 2).Prime)
    (hji : (Nat.nth Nat.Prime j * Nat.nth Nat.Prime (f i) - 2).Prime) :
    (∃ e : Equiv.Perm (Fin n), Equiv.Perm.sign e = 1 ∧ Good e) ∧
      (∃ o : Equiv.Perm (Fin n), Equiv.Perm.sign o = -1 ∧ Good o) := by
  let g := f * Equiv.swap i j
  have hg : Good g := by
    intro k
    change (Nat.nth Nat.Prime k * Nat.nth Nat.Prime (f (Equiv.swap i j k)) - 2).Prime
    by_cases hi : k = i
    · subst k
      simpa using hij
    by_cases hj : k = j
    · subst k
      simpa using hji
    simpa only [Equiv.swap_apply_of_ne_of_ne hi hj] using hf k
  have hs : Equiv.Perm.sign g = -Equiv.Perm.sign f := by
    simp only [g, map_mul, Equiv.Perm.sign_swap hne, mul_neg, mul_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign f) with he | ho
  · exact ⟨⟨f, he, hf⟩, ⟨g, by simpa [he] using hs, hg⟩⟩
  · exact ⟨⟨g, by simpa [ho] using hs, hg⟩, ⟨f, ho, hf⟩⟩

private lemma good_on_first_three {n : ℕ} (i : Fin n) (hi : i.val < 3) :
    (Nat.nth Nat.Prime i * Nat.nth Nat.Prime i - 2).Prime := by
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases h with h | h | h
  · rw [h, prime0]; decide
  · rw [h, prime1]; decide
  · rw [h, prime2]; decide

private lemma wide_prefix {n : ℕ} (hn : 10 ≤ n)
    (h1 : ∃ f : Equiv.Perm {i : Fin n // 3 ≤ i.val ∧ Nat.nth Nat.Prime i % 3 = 1},
      ∀ i, (Nat.nth Nat.Prime i.val * Nat.nth Nat.Prime (f i).val - 2).Prime)
    (h2 : ∃ f : Equiv.Perm {i : Fin n // 3 ≤ i.val ∧ Nat.nth Nat.Prime i % 3 = 2},
      ∀ i, (Nat.nth Nat.Prime i.val * Nat.nth Nat.Prime (f i).val - 2).Prime) :
    (∃ e : Equiv.Perm (Fin n), Equiv.Perm.sign e = 1 ∧ Good e) ∧
      (∃ o : Equiv.Perm (Fin n), Equiv.Perm.sign o = -1 ∧ Good o) := by
  classical
  obtain ⟨f1, hf1⟩ := h1
  obtain ⟨f2, hf2⟩ := h2
  let C (r : ℕ) (i : Fin n) := 3 ≤ i.val ∧ Nat.nth Nat.Prime i % 3 = r
  let f : Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype f1 * Equiv.Perm.ofSubtype f2
  have on1 (i : Fin n) (hi : C 1 i) : f i = (f1 ⟨i, hi⟩).val := by
    have hn2 : ¬ C 2 i := by
      obtain ⟨_, h⟩ := hi
      rw [show C 2 i = (3 ≤ i.val ∧ Nat.nth Nat.Prime i % 3 = 2) from rfl, h]
      simp
    change Equiv.Perm.ofSubtype f1 (Equiv.Perm.ofSubtype f2 i) = _
    rw [Equiv.Perm.ofSubtype_apply_of_not_mem f2 hn2, Equiv.Perm.ofSubtype_apply_of_mem f1 hi]
  have on2 (i : Fin n) (hi : C 2 i) : f i = (f2 ⟨i, hi⟩).val := by
    have hn1 : ¬ C 1 (f2 ⟨i, hi⟩).val := by
      obtain ⟨_, h⟩ := (f2 ⟨i, hi⟩).property
      rw [show C 1 (f2 ⟨i, hi⟩).val = (_ ∧ _) from rfl, h]
      simp
    change Equiv.Perm.ofSubtype f1 (Equiv.Perm.ofSubtype f2 i) = _
    rw [Equiv.Perm.ofSubtype_apply_of_mem f2 hi, Equiv.Perm.ofSubtype_apply_of_not_mem f1 hn1]
  have fixed (i : Fin n) (hi : i.val < 3) : f i = i := by
    have hout (r : ℕ) : ¬ C r i := fun h => (not_le_of_gt hi) h.1
    change Equiv.Perm.ofSubtype f1 (Equiv.Perm.ofSubtype f2 i) = i
    rw [Equiv.Perm.ofSubtype_apply_of_not_mem f2 (hout 2),
      Equiv.Perm.ofSubtype_apply_of_not_mem f1 (hout 1)]
  have hf : Good f := by
    intro i
    by_cases hi : i.val < 3
    · rw [fixed i hi]
      exact good_on_first_three i hi
    have hgt : 3 < Nat.nth Nat.Prime i := by
      rw [← prime1]
      exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega : 1 < i.val)
    have hmod : Nat.nth Nat.Prime i % 3 ≠ 0 := by
      intro hz
      have hdvd := Nat.dvd_iff_mod_eq_zero.mpr hz
      exact hgt.ne ((Nat.dvd_prime_two_le (Nat.prime_nth_prime i) (by decide)).mp hdvd)
    have hor : Nat.nth Nat.Prime i % 3 = 1 ∨ Nat.nth Nat.Prime i % 3 = 2 := by omega
    rcases hor with h | h
    · have hc : C 1 i := ⟨by omega, h⟩
      rw [on1 i hc]
      exact hf1 ⟨i, hc⟩
    · have hc : C 2 i := ⟨by omega, h⟩
      rw [on2 i hc]
      exact hf2 ⟨i, hc⟩
  let i : Fin n := ⟨1, by omega⟩
  let j : Fin n := ⟨2, by omega⟩
  apply both_of_exchange f hf (i := i) (j := j)
  · intro he
    have h := congrArg Fin.val he
    norm_num [i, j] at h
  · rw [fixed j (by change (2 : ℕ) < 3; decide)]
    change (Nat.nth Nat.Prime 1 * Nat.nth Nat.Prime 2 - 2).Prime
    rw [prime1, prime2]
    decide
  · rw [fixed i (by change (1 : ℕ) < 3; decide)]
    change (Nat.nth Nat.Prime 2 * Nat.nth Nat.Prime 1 - 2).Prime
    rw [prime1, prime2]
    decide

private lemma small_prefix {n : ℕ} (hlo : 2 < n) (hhi : n < 10) :
    (∃ e : Equiv.Perm (Fin n), Equiv.Perm.sign e = 1 ∧ Good e) ∧
      (∃ o : Equiv.Perm (Fin n), Equiv.Perm.sign o = -1 ∧ Good o) := by
  interval_cases n
  · let f : Equiv.Perm (Fin 3) := 1
    apply both_of_exchange f (i := 1) (j := 2)
    · intro k
      fin_cases k <;> norm_num [f, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff,
        prime0, prime1, prime2, prime3, prime4, prime5, prime6, prime7, prime8]
    · decide
    · norm_num [f, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff,
        prime0, prime1, prime2, prime3, prime4, prime5, prime6, prime7, prime8]
    · norm_num [f, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff,
        prime0, prime1, prime2, prime3, prime4, prime5, prime6, prime7, prime8]
  · let f : Equiv.Perm (Fin 4) := 1
    apply both_of_exchange f (i := 1) (j := 2)
    · intro k
      fin_cases k <;> norm_num [f, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff,
        prime0, prime1, prime2, prime3, prime4, prime5, prime6, prime7, prime8]
    · decide
    · norm_num [f, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff,
        prime0, prime1, prime2, prime3, prime4, prime5, prime6, prime7, prime8]
    · norm_num [f, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff,
        prime0, prime1, prime2, prime3, prime4, prime5, prime6, prime7, prime8]
  · let f : Equiv.Perm (Fin 5) := Equiv.swap 2 4
    apply both_of_exchange f (i := 1) (j := 2)
    · intro k
      fin_cases k <;> norm_num [f, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff,
        prime0, prime1, prime2, prime3, prime4, prime5, prime6, prime7, prime8]
    · decide
    · norm_num [f, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff,
        prime0, prime1, prime2, prime3, prime4, prime5, prime6, prime7, prime8]
    · norm_num [f, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff,
        prime0, prime1, prime2, prime3, prime4, prime5, prime6, prime7, prime8]
  · let f : Equiv.Perm (Fin 6) := Equiv.swap 2 4
    apply both_of_exchange f (i := 3) (j := 5)
    · intro k
      fin_cases k <;> norm_num [f, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff,
        prime0, prime1, prime2, prime3, prime4, prime5, prime6, prime7, prime8]
    · decide
    · norm_num [f, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff,
        prime0, prime1, prime2, prime3, prime4, prime5, prime6, prime7, prime8]
    · norm_num [f, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff,
        prime0, prime1, prime2, prime3, prime4, prime5, prime6, prime7, prime8]
  · let f : Equiv.Perm (Fin 7) := Equiv.swap 1 4 * Equiv.swap 2 6
    apply both_of_exchange f (i := 3) (j := 5)
    · intro k
      fin_cases k <;> norm_num [f, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff,
        prime0, prime1, prime2, prime3, prime4, prime5, prime6, prime7, prime8]
    · decide
    · norm_num [f, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff,
        prime0, prime1, prime2, prime3, prime4, prime5, prime6, prime7, prime8]
    · norm_num [f, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff,
        prime0, prime1, prime2, prime3, prime4, prime5, prime6, prime7, prime8]
  · let f : Equiv.Perm (Fin 8) := Equiv.swap 1 4 * Equiv.swap 2 6
    apply both_of_exchange f (i := 3) (j := 5)
    · intro k
      fin_cases k <;> norm_num [f, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff,
        prime0, prime1, prime2, prime3, prime4, prime5, prime6, prime7, prime8]
    · decide
    · norm_num [f, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff,
        prime0, prime1, prime2, prime3, prime4, prime5, prime6, prime7, prime8]
    · norm_num [f, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff,
        prime0, prime1, prime2, prime3, prime4, prime5, prime6, prime7, prime8]
  · let f : Equiv.Perm (Fin 9) := Equiv.swap 2 4 * Equiv.swap 6 8
    apply both_of_exchange f (i := 4) (j := 6)
    · intro k
      fin_cases k <;> norm_num [f, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff,
        prime0, prime1, prime2, prime3, prime4, prime5, prime6, prime7, prime8]
    · decide
    · norm_num [f, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff,
        prime0, prime1, prime2, prime3, prime4, prime5, prime6, prime7, prime8]
    · norm_num [f, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff,
        prime0, prime1, prime2, prime3, prime4, prime5, prime6, prime7, prime8]

/-- Match the primes from 7 onward that are 1 modulo 3 within their own class. -/
def H1 : Prop :=
  ∀ n : ℕ, 10 ≤ n →
    ∃ f : Equiv.Perm {i : Fin n // 3 ≤ i.val ∧ Nat.nth Nat.Prime i % 3 = 1},
      ∀ i, (Nat.nth Nat.Prime i.val * Nat.nth Nat.Prime (f i).val - 2).Prime

/-- Match the primes from 7 onward that are 2 modulo 3 within their own class. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ≤ n →
    ∃ f : Equiv.Perm {i : Fin n // 3 ≤ i.val ∧ Nat.nth Nat.Prime i % 3 = 2},
      ∀ i, (Nat.nth Nat.Prime i.val * Nat.nth Nat.Prime (f i).val - 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a321855.main := by
  intro h1 h2
  have both (n : ℕ) (hn : 2 < n) :
      (∃ e : Equiv.Perm (Fin n), Equiv.Perm.sign e = 1 ∧ Good e) ∧
        (∃ o : Equiv.Perm (Fin n), Equiv.Perm.sign o = -1 ∧ Good o) := by
    by_cases h : 10 ≤ n
    · exact wide_prefix h (h1 n h) (h2 n h)
    · exact small_prefix hn (by omega)
  have even (n : ℕ) (hn : 0 < n) : ∃ e : Equiv.Perm (Fin n), Equiv.Perm.sign e = 1 ∧ Good e := by
    by_cases h : 2 < n
    · exact (both n h).1
    · refine ⟨1, by simp, fun i => ?_⟩
      simpa using good_on_first_three i (i.isLt.trans_le (by omega))
  exact ⟨fun n hn => by obtain ⟨f, _, hf⟩ := even n hn; exact ⟨f, hf⟩,
    even, fun n hn => (both n hn).2⟩

end OMA.R_oeis_a321855_R1
