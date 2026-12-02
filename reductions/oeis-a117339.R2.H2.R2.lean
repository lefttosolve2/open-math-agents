import OMAReductions.R_oeis_a117339_R2

/-!
For seeds with an odd coordinate, it is enough to bound the adjacent sums
at the 7-smooth checkpoints. The logarithmic return bound limits the number
of intervening updates, and each update at most doubles the largest current
term. A repeated pair then yields a repeated tail. Two even seeds instead
stabilize at a power of two in a logarithmic number of updates.
-/

namespace OMA.R_oeis_a117339_R2_H2_R2

open OMA.S_oeis_a117339 OMA.R_oeis_a117339_R2

private theorem reduce_pos {s : ℕ} (hs : 2 ≤ s) : 0 < reduceSum s := by
  by_cases hp : s.Prime
  · simpa [reduceSum, hp] using (by omega : 0 < s)
  · have hne : s.primeFactorsList ≠ [] := by
      intro h
      rcases (Nat.primeFactorsList_eq_nil s).1 h with h | h <;> omega
    have hmem := List.getLast_mem hne
    rw [reduceSum, if_neg hp, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
    exact Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactorsList hmem))
      (Nat.prime_of_mem_primeFactorsList hmem).pos

private theorem term_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (i : ℕ) : 0 < term a b i := by
  induction i using Nat.twoStepInduction with
  | zero => exact ha
  | one => exact hb
  | more i h₀ h₁ =>
    show 0 < reduceSum (term a b i + term a b (i + 1))
    exact reduce_pos (by omega)

private theorem reduce_le (s : ℕ) : reduceSum s ≤ s := by
  unfold reduceSum
  split
  · exact le_rfl
  · exact Nat.div_le_self _ _

private theorem growth_bound {a b j M : ℕ} (h : max (term a b j) (term a b (j + 1)) ≤ M)
    (k : ℕ) : max (term a b (j + k)) (term a b (j + k + 1)) ≤ 2 ^ k * M := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have ha := le_trans (le_max_left (term a b (j + k)) (term a b (j + k + 1))) ih
    have hb := le_trans (le_max_right (term a b (j + k)) (term a b (j + k + 1))) ih
    have hc : term a b (j + k + 2) ≤ term a b (j + k) + term a b (j + k + 1) := reduce_le _
    change max (term a b (j + k + 1)) (term a b (j + k + 2)) ≤ 2 ^ (k + 1) * M
    rw [show 2 ^ (k + 1) * M = 2 ^ k * M + 2 ^ k * M by rw [pow_succ]; ring, max_le_iff]
    omega

private theorem periodic_of_bounded (a b B : ℕ) (h : ∀ n, term a b n ≤ B) :
    ∃ s d : ℕ, 0 < d ∧ ∀ n ≥ s, term a b (n + d) = term a b n := by
  let state (i : ℕ) : Fin (B + 1) × Fin (B + 1) :=
    (⟨term a b i, Nat.lt_succ_of_le (h i)⟩, ⟨term a b (i + 1), Nat.lt_succ_of_le (h (i + 1))⟩)
  have conclude (i j : ℕ) (hij : i < j) (heq : state i = state j) :
      ∃ s d : ℕ, 0 < d ∧ ∀ n ≥ s, term a b (n + d) = term a b n := by
    have h₀ : term a b i = term a b j := congrArg (fun p => p.1.val) heq
    have h₁ : term a b (i + 1) = term a b (j + 1) := congrArg (fun p => p.2.val) heq
    refine ⟨i, j - i, by omega, ?_⟩
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = i + k := ⟨n - i, by omega⟩
    calc
      term a b (i + k + (j - i)) = term a b (j + k) := by congr 1; omega
      _ = term (term a b j) (term a b (j + 1)) k := (shift a b j k).symm
      _ = term (term a b i) (term a b (i + 1)) k := by rw [h₀, h₁]
      _ = term a b (i + k) := shift a b i k
  obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite state
  rcases lt_or_gt_of_ne hne with hij | hij
  · exact conclude i j hij heq
  · exact conclude j i hij heq.symm

def H1 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → (∀ p ∈ (a + b).primeFactorsList, p ≤ 7) →
  (a % 2 ≠ 0 ∨ b % 2 ≠ 0) →
  ∃ M : ℕ, ∀ i : ℕ, (∀ p ∈ (term a b i + term a b (i + 1)).primeFactorsList, p ≤ 7) →
    term a b i + term a b (i + 1) ≤ M

def H2 : Prop := ∀ a b : ℕ, 0 < a → 0 < b →
  ∃ i < 36 * (Nat.log 2 (3 * max a b) + 1) + 2,
    ∀ p ∈ (term a b i + term a b (i + 1)).primeFactorsList, p ≤ 7

def H3 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → a % 2 = 0 → b % 2 = 0 →
  ∃ i ≤ 12 * (Nat.log 2 (max a b) + 1), ∃ e : ℕ,
    0 < e ∧ ∀ n ≥ i, term a b n = 2 ^ e

theorem main : H1 → H2 → H3 → OMA.R_oeis_a117339_R2.H2 := by
  intro checkpoints returnBound evenStable a b ha hb hStart
  by_cases hEven : a % 2 = 0 ∧ b % 2 = 0
  · obtain ⟨i, _, _, _, hTail⟩ := evenStable a b ha hb hEven.1 hEven.2
    exact ⟨i, 1, by decide, fun n hn => (hTail (n + 1) (by omega)).trans (hTail n hn).symm⟩
  have hOdd : a % 2 ≠ 0 ∨ b % 2 ≠ 0 := by omega
  classical
  obtain ⟨M, hM⟩ := checkpoints a b ha hb hStart hOdd
  let L := 36 * (Nat.log 2 (3 * M) + 1) + 2
  apply periodic_of_bounded a b (2 ^ L * M)
  intro n
  let f := term a b
  let good (i : ℕ) : Prop := ∀ p ∈ (f i + f (i + 1)).primeFactorsList, p ≤ 7
  let visits := (Finset.range (n + 1)).filter good
  have h0 : good 0 := hStart
  have hne : visits.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0⟩⟩
  let j := visits.max' hne
  have hj : j ∈ visits := Finset.max'_mem _ _
  obtain ⟨hjN, hjGood⟩ := Finset.mem_filter.mp hj
  have hjle : j ≤ n := by have := Finset.mem_range.mp hjN; omega
  have hsum : f j + f (j + 1) ≤ M := hM j hjGood
  have hpair : max (f j) (f (j + 1)) ≤ M := by rw [max_le_iff]; omega
  have hlarge : f (j + 2) ≤ f j + f (j + 1) := reduce_le _
  have hnextPair : max (f (j + 1)) (f (j + 2)) ≤ M := by rw [max_le_iff]; omega
  have hlog : Nat.log 2 (3 * max (f (j + 1)) (f (j + 2))) ≤ Nat.log 2 (3 * M) :=
    Nat.log_mono_right (by omega)
  obtain ⟨i, hi, hgood⟩ :=
    returnBound _ _ (term_pos ha hb (j + 1)) (term_pos ha hb (j + 2))
  change i < 36 * (Nat.log 2 (3 * max (f (j + 1)) (f (j + 2))) + 1) + 2 at hi
  have hiL : i < L := by dsimp [L]; omega
  have hnextGood : good (j + 1 + i) := by
    simpa only [good, f, shift, Nat.add_assoc] using hgood
  have hnLt : n < j + 1 + i := by
    by_contra! hn
    have hm : j + 1 + i ∈ visits := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hnextGood⟩
    have hle : j + 1 + i ≤ j := visits.le_max' _ hm
    omega
  have hg := growth_bound (a := a) (b := b) hpair (n - j)
  rw [Nat.add_sub_of_le hjle] at hg
  have hpow : 2 ^ (n - j) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
  exact (le_trans (le_max_left _ _) hg).trans (Nat.mul_le_mul_right _ hpow)

end OMA.R_oeis_a117339_R2_H2_R2
