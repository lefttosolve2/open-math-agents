import OMAReductions.R_oeis_a285797_R1
import Mathlib

/-!
A prime is a product of one distinct prime, and a product of three distinct primes is squarefree
with three prime factors. For each n from 58 to 300 a decomposition n = a + b is tabulated with b
prime and a either prime or one of a few such triple products; primality is certified by trial
division.
-/

namespace A285797Bounded

open OMA.S_oeis_a285797

private def trial (n d : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => (n % d != 0) && trial n (d + 1) len

private theorem trial_spec (n d len : ℕ) :
    trial n d len = true ↔ ∀ k : ℕ, d ≤ k → k < d + len → ¬ k ∣ n := by
  induction len generalizing d with
  | zero => simp only [trial, add_zero, true_iff]; omega
  | succ len ih =>
    simp only [trial, Bool.and_eq_true, bne_iff_ne, ih, Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨h, hs⟩ k lo hi
      by_cases eq : k = d
      · simpa [eq] using h
      · exact hs k (by omega) (by omega)
    · intro h
      exact ⟨h d (by omega) (by omega), fun k lo hi => h k (by omega) (by omega)⟩

private def sieve (n : ℕ) : Bool :=
  decide (2 ≤ n) && trial n 2 (n.sqrt - 1)

private theorem sieve_spec (n : ℕ) : sieve n = true ↔ n.Prime := by
  simp only [sieve, Bool.and_eq_true, decide_eq_true_eq, trial_spec]
  constructor
  · rintro ⟨hn, h⟩
    by_contra notPrime
    have fac := Nat.minFac_prime (show n ≠ 1 by omega)
    have hs := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) notPrime)
    exact h n.minFac fac.two_le (by omega) (Nat.minFac_dvd n)
  · intro hp
    refine ⟨hp.two_le, fun k lo hi => ?_⟩
    have sk := Nat.sqrt_lt_self hp.one_lt
    have : k < n := by omega
    exact (Nat.prime_def_lt'.mp hp).2 k lo this


private theorem prime_ok {p : ℕ} (hp : p.Prime) : IsOddDistinctPrimeProduct p := by
  refine ⟨hp.prime.squarefree, ?_⟩
  rw [hp.primeFactors, Finset.card_singleton]
  exact odd_one

private theorem three_ok {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : IsOddDistinctPrimeProduct (p * q * r) := by
  have c1 : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have c2 : Nat.Coprime (p * q) r :=
    Nat.Coprime.mul_left ((Nat.coprime_primes hp hr).mpr hpr) ((Nat.coprime_primes hq hr).mpr hqr)
  refine ⟨(Nat.squarefree_mul c2).mpr ⟨(Nat.squarefree_mul c1).mpr
    ⟨hp.prime.squarefree, hq.prime.squarefree⟩, hr.prime.squarefree⟩, ?_⟩
  rw [Nat.primeFactors_mul (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero,
    Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors,
    hr.primeFactors]
  have h3 : ({p} ∪ {q} ∪ {r} : Finset ℕ).card = 3 := by
    refine Finset.card_eq_three.mpr ⟨p, q, r, hpq, hpr, hqr, ?_⟩
    ext x
    simp [or_assoc]
  rw [h3]
  decide

private def T3 : List ℕ := [30, 42, 66, 70, 78, 110, 130, 154]

private theorem T3_spec : ∀ a ∈ T3, IsOddDistinctPrimeProduct a := by
  intro a ha
  simp only [T3, List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact three_ok (p := 2) (q := 3) (r := 5) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact three_ok (p := 2) (q := 3) (r := 7) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact three_ok (p := 2) (q := 3) (r := 11) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact three_ok (p := 2) (q := 5) (r := 7) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact three_ok (p := 2) (q := 3) (r := 13) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact three_ok (p := 2) (q := 5) (r := 11) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact three_ok (p := 2) (q := 5) (r := 13) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact three_ok (p := 2) (q := 7) (r := 11) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)

private def good (n : ℕ) (w : ℕ × ℕ) : Bool :=
  (sieve w.1 || decide (w.1 ∈ T3)) && (sieve w.2 || decide (w.2 ∈ T3)) && decide (n = w.1 + w.2)

private def chk : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, w :: t => good n w && chk (n + 1) t

private theorem chk_spec (n : ℕ) (l : List (ℕ × ℕ)) (h : chk n l = true) (i : ℕ)
    (hi : i < l.length) : ∃ w : ℕ × ℕ, good (n + i) w = true := by
  induction l generalizing n i with
  | nil => simp at hi
  | cons a t ih =>
    simp only [chk, Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨a, h.1⟩
    | succ j =>
      have := ih (n + 1) h.2 j (by simpa using hi)
      rwa [show n + 1 + j = n + (j + 1) by omega] at this

private def tbl : List (ℕ × ℕ) := [
  (5, 53), (30, 29), (7, 53), (2, 59), (3, 59), (2, 61), (3, 61), (42, 23), (5, 61), (30, 37),
  (7, 61), (2, 67), (3, 67), (30, 41), (5, 67), (2, 71), (3, 71), (2, 73), (3, 73), (30, 47),
  (5, 73), (42, 37), (7, 73), (2, 79), (3, 79), (30, 53), (5, 79), (2, 83), (3, 83), (70, 17),
  (5, 83), (30, 59), (7, 83), (2, 89), (3, 89), (70, 23), (5, 89), (42, 53), (7, 89), (30, 67),
  (19, 79), (2, 97), (3, 97), (30, 71), (5, 97), (2, 101), (3, 101), (2, 103), (3, 103), (66, 41),
  (5, 103), (2, 107), (3, 107), (2, 109), (3, 109), (30, 83), (5, 109), (2, 113), (3, 113),
  (70, 47), (5, 113), (30, 89), (7, 113), (42, 79), (13, 109), (70, 53), (11, 113), (42, 83),
  (13, 113), (30, 97), (19, 109), (2, 127), (3, 127), (30, 101), (5, 127), (2, 131), (3, 131),
  (130, 5), (5, 131), (30, 107), (7, 131), (2, 137), (3, 137), (2, 139), (3, 139), (30, 113),
  (5, 139), (42, 103), (7, 139), (110, 37), (11, 137), (42, 107), (11, 139), (2, 149), (3, 149),
  (2, 151), (3, 151), (42, 113), (5, 151), (30, 127), (7, 151), (2, 157), (3, 157), (30, 131),
  (5, 157), (66, 97), (7, 157), (2, 163), (3, 163), (30, 137), (5, 163), (2, 167), (3, 167),
  (70, 101), (5, 167), (42, 131), (7, 167), (2, 173), (3, 173), (70, 107), (5, 173), (30, 149),
  (7, 173), (2, 179), (3, 179), (2, 181), (3, 181), (78, 107), (5, 181), (30, 157), (7, 181),
  (110, 79), (11, 179), (42, 149), (11, 181), (2, 191), (3, 191), (2, 193), (3, 193), (30, 167),
  (5, 193), (2, 197), (3, 197), (2, 199), (3, 199), (30, 173), (5, 199), (42, 163), (7, 199),
  (70, 137), (11, 197), (30, 179), (11, 199), (30, 181), (13, 199), (2, 211), (3, 211), (42, 173),
  (5, 211), (66, 151), (7, 211), (70, 149), (23, 197), (30, 191), (11, 211), (30, 193), (13, 211),
  (2, 223), (3, 223), (30, 197), (5, 223), (2, 227), (3, 227), (2, 229), (3, 229), (42, 191),
  (5, 229), (2, 233), (3, 233), (70, 167), (5, 233), (42, 197), (7, 233), (2, 239), (3, 239),
  (2, 241), (3, 241), (66, 179), (5, 241), (66, 181), (7, 241), (70, 179), (11, 239), (70, 181),
  (11, 241), (2, 251), (3, 251), (154, 101), (5, 251), (30, 227), (7, 251), (2, 257), (3, 257),
  (70, 191), (5, 257), (30, 233), (7, 257), (2, 263), (3, 263), (70, 197), (5, 263), (30, 239),
  (7, 263), (2, 269), (3, 269), (2, 271), (3, 271), (42, 233), (5, 271), (66, 211), (7, 271),
  (2, 277), (3, 277), (30, 251), (5, 277), (2, 281), (3, 281), (2, 283), (3, 283), (30, 257),
  (5, 283), (66, 223), (7, 283), (110, 181), (11, 281), (30, 263), (11, 283), (2, 293), (3, 293),
  (70, 227), (5, 293), (30, 269), (7, 293)]

private theorem tbl_len : tbl.length = 243 := by decide +kernel

private theorem tbl_ok : chk 58 tbl = true := by decide +kernel

end A285797Bounded

open A285797Bounded OMA.S_oeis_a285797 in
theorem OMA.solution : OMA.R_oeis_a285797_R1.H1 := by
  intro n hi lo
  obtain ⟨w, hg⟩ := chk_spec 58 tbl tbl_ok (n - 58) (by rw [tbl_len]; omega)
  rw [show 58 + (n - 58) = n by omega] at hg
  simp only [good, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨ha, hb⟩, he⟩ := hg
  have key : ∀ x : ℕ, sieve x = true ∨ x ∈ T3 → IsOddDistinctPrimeProduct x := by
    intro x hx
    rcases hx with hx | hx
    · exact prime_ok ((sieve_spec _).mp hx)
    · exact T3_spec _ hx
  exact ⟨w.1, w.2, key _ ha, key _ hb, he⟩
