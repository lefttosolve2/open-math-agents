import OMAReductions.R_oeis_a240713_R1

namespace OMA.A240713Aux

/-- Trial division from `d` on, with fuel. -/
def ptest (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, d => n < d * d || (n % d != 0 && ptest n k (d + 1))

/-- A kernel-friendly primality test. -/
def primeB (n : ℕ) : Bool := 2 ≤ n && ptest n n 2

theorem ptest_spec (n : ℕ) : ∀ k d, ptest n k d = true → ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n
  | 0, d, h => by simp [ptest] at h
  | k + 1, d, h => by
    intro m hdm hmm hdiv
    simp only [ptest, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
      · exact h1 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ptest_spec n k (d + 1) h2 m hlt hmm hdiv

theorem primeB_spec (n : ℕ) (h : primeB n = true) : n.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h.1, fun m hm hms hdiv => ptest_spec n n 2 h.2 m hm ?_ hdiv⟩
  exact Nat.le_sqrt.mp hms

/-- First primes of the two decompositions. -/
def WA : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 7, 5, 7, 0, 5, 5, 7, 11, 5, 7, 5, 5, 7, 5, 7, 13, 5, 7, 19, 5, 7, 0, 11, 5, 7, 5, 5, 7, 11, 5, 7, 5, 7, 13, 5, 7, 19, 11, 13, 31, 5, 5, 7, 5, 5, 7, 5, 7, 13, 11, 13, 19, 17, 19, 31, 23, 29, 31, 5, 5, 7, 11, 11, 0, 5, 5, 7, 11, 5, 7, 17, 5, 7, 59, 11, 13, 5, 7, 19, 5, 7, 31, 11, 13, 31, 5, 5, 7, 5, 5, 7, 11, 11, 13, 17, 5, 7, 23, 11, 31, 47, 5, 7, 41, 5, 7, 5, 7, 13, 5, 5, 7, 11, 11, 31, 5, 7, 19, 5, 7, 37, 5, 7, 31, 5, 7, 67, 11, 5, 7, 5, 5, 7, 11, 11, 13, 5, 7, 19, 11, 23, 31, 17, 19, 31, 47, 5, 7, 5, 7, 13, 11, 13, 103, 17, 23, 61, 23, 5, 7, 83, 11, 13, 59, 5, 7, 5, 7, 139, 5, 7, 19, 11, 13, 37, 17, 5, 7, 23, 5, 7, 29, 11, 13, 5, 7, 19, 11, 13, 31, 5, 7, 31, 11, 5, 7, 17, 11, 139, 107, 5, 7, 29, 11, 61, 5, 5, 7, 11, 5, 7, 5, 7, 13, 5, 7, 0, 11, 13, 31, 5, 5, 7, 5, 7, 13, 11, 13, 61, 5, 7, 67, 11, 31, 31, 5, 7, 37, 11, 5, 7, 5, 7, 73, 5, 7, 19, 11, 13, 61, 5, 7, 31, 11, 31, 73, 17, 19, 103, 41, 37, 127, 29, 5, 7, 47, 11, 13, 41, 17, 67, 5, 7, 139, 5, 7, 31, 11, 5, 7, 17, 11, 13, 23, 17, 97, 5, 7]

def WB : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 11, 13, 11, 13, 0, 11, 17, 19, 17, 11, 13, 17, 11, 13, 11, 13, 19, 11, 13, 31, 11, 13, 0, 17, 11, 13, 17, 11, 13, 23, 11, 13, 17, 19, 19, 11, 13, 31, 17, 19, 37, 17, 11, 13, 11, 11, 13, 11, 13, 19, 17, 19, 31, 23, 31, 37, 29, 41, 37, 11, 17, 19, 17, 23, 0, 17, 17, 19, 23, 11, 13, 29, 11, 13, 71, 17, 19, 11, 13, 31, 11, 13, 37, 17, 19, 37, 17, 17, 19, 11, 11, 13, 17, 17, 19, 23, 17, 19, 29, 23, 43, 53, 17, 19, 53, 11, 13, 11, 13, 19, 11, 17, 19, 17, 23, 43, 17, 19, 31, 11, 13, 43, 11, 13, 43, 11, 13, 79, 17, 11, 13, 17, 11, 13, 23, 17, 19, 17, 19, 31, 23, 29, 37, 29, 31, 37, 53, 11, 13, 11, 13, 19, 17, 19, 109, 23, 29, 67, 29, 11, 13, 89, 17, 19, 71, 17, 19, 11, 13, 151, 11, 13, 31, 17, 19, 43, 23, 11, 13, 29, 11, 13, 41, 17, 19, 11, 13, 31, 17, 19, 37, 17, 19, 37, 23, 17, 19, 29, 23, 151, 113, 17, 19, 41, 23, 67, 17, 17, 19, 23, 11, 13, 17, 19, 19, 11, 13, 0, 17, 19, 43, 17, 11, 13, 11, 13, 19, 17, 19, 73, 17, 19, 79, 23, 43, 37, 17, 19, 43, 23, 17, 19, 17, 19, 79, 11, 13, 31, 17, 19, 67, 17, 19, 43, 23, 43, 79, 29, 31, 109, 53, 43, 139, 41, 11, 13, 53, 17, 19, 53, 23, 79, 11, 13, 151, 11, 13, 37, 17, 11, 13, 23, 17, 19, 29, 23, 109, 11, 13]

def okG (m p : ℕ) : Bool := p ≤ m - p && p ≤ m && primeB p && primeB (m - p)

def okD (p q : ℕ) : Bool := p + 6 == q || q + 6 == p || p + 12 == q || q + 12 == p

def okN (n : ℕ) : Bool :=
  n == 0 || [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 34, 76, 229].contains n ||
    (okG (2 * n) (WA.getD n 0) && okG (2 * n) (WB.getD n 0) && okD (WA.getD n 0) (WB.getD n 0))

set_option maxRecDepth 100000 in
theorem okAll : ∀ n < 301, okN n = true := by
  decide +kernel

theorem okG_spec (m p : ℕ) (h : okG m p = true) :
    OMA.S_oeis_a240713.IsGoldbachPair m p (m - p) := by
  simp only [okG, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨primeB_spec _ h3, primeB_spec _ h4, h1, by omega⟩

end OMA.A240713Aux

open OMA.A240713Aux in
theorem OMA.solution : OMA.R_oeis_a240713_R1.H1 := by
  intro n hn hex h300
  have h := okAll n (by omega)
  have hn0 : (n == 0) = false := by simp; omega
  have hc : [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 34, 76, 229].contains n = false := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hex
    simp only [List.contains_eq_any_beq, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    omega
  simp only [okN, hn0, hc, Bool.false_or, Bool.and_eq_true] at h
  obtain ⟨⟨hA, hB⟩, hD⟩ := h
  generalize WA.getD n 0 = p at hA hD
  generalize WB.getD n 0 = q at hB hD
  refine ⟨p, 2 * n - p, q, 2 * n - q, okG_spec _ _ hA, okG_spec _ _ hB, ?_⟩
  simp only [okD, Bool.or_eq_true, beq_iff_eq] at hD
  rcases hD with ((h | h) | h) | h
  · left; rw [abs_eq (by norm_num)]; right; push_cast [← h]; ring
  · left; rw [abs_eq (by norm_num)]; left; push_cast [← h]; ring
  · right; rw [abs_eq (by norm_num)]; right; push_cast [← h]; ring
  · right; rw [abs_eq (by norm_num)]; left; push_cast [← h]; ring
