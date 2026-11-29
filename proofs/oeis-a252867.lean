import OMAStatements.S_oeis_a252867
import Mathlib

/-!
A252867 is a permutation of the nonnegative integers.

The main lemma shows that every bit occurs arbitrarily late. Otherwise, after the
last occurrence of bit p, a sufficiently high bit j in a term supplies the unused
candidate (2^p OR 2^j) two steps later. For any sufficiently large power-of-two
bound containing two consecutive terms, these candidates keep every subsequent
term below the same bound. Injectivity contradicts this bounded tail.

Every singleton bit must consequently occur as a term. If an arbitrary positive
integer m were missing, greediness would force all sufficiently late terms to
intersect m. A sufficiently large singleton bit gives the final contradiction.

Source: https://oeis.org/A252867. The intersection-propagation step is analogous
to step (vi) of Applegate et al., The Yellowstone Permutation (2015),
https://neilsloane.com/doc/Yellow.pdf; the binary bounded-tail lemma is proved here.
-/

namespace OMA.P_oeis_a252867

open OMA.S_oeis_a252867

lemma and_ne_zero_of_bits {x y p : ℕ} (hx : x.testBit p = true)
    (hy : y.testBit p = true) : x &&& y ≠ 0 := by
  intro h
  have := congrArg (fun n : ℕ => n.testBit p) h
  simp [Nat.testBit_and, hx, hy] at this

lemma and_zero_of_bits {x y : ℕ}
    (h : ∀ p, x.testBit p = true → y.testBit p = false) : x &&& y = 0 := by
  apply Nat.eq_of_testBit_eq
  intro p
  cases hx : x.testBit p <;> simp [Nat.testBit_and, hx, h p]

lemma bit_false_of_and_zero {x y p : ℕ} (h : x &&& y = 0)
    (hx : x.testBit p = true) : y.testBit p = false := by
  cases hy : y.testBit p
  · rfl
  · exact False.elim (and_ne_zero_of_bits hx hy h)

variable (f : ℕ → ℕ)

lemma injective (hf : IsA252867 f) : Function.Injective f := by
  have distinct : ∀ i j, i < j → f i ≠ f j := by
    intro i j hlt hij
    by_cases hj : j ≤ 2
    · rw [hf.1 i (by omega), hf.1 j hj] at hij
      omega
    · exact (hf.2 j (by omega)).1.1 i hlt hij
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (distinct i j h hij)
  · exact h
  · exact False.elim (distinct j i h hij.symm)

lemma eventually_large (hf : IsA252867 f) (B : ℕ) : ∃ N, ∀ n ≥ N, B < f n := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    ((injective f hf).nat_tendsto_atTop.eventually (Filter.eventually_ge_atTop (B + 1)))
  exact ⟨N, fun n hn => by have := hN n hn; omega⟩

lemma adjacent_disjoint (hf : IsA252867 f) (n : ℕ) (hn : 2 ≤ n) : f n &&& f (n + 1) = 0 := by
  have h := (hf.2 (n + 1) (by omega)).1.2.2
  simpa only [Nat.add_sub_cancel, Nat.land_comm] using h

lemma choose_le (hf : IsA252867 f) (n m : ℕ) (hn : 2 ≤ n)
    (hu : ∀ i < n + 2, f i ≠ m)
    (hm : m &&& f n ≠ 0) (hp : m &&& f (n + 1) = 0) : f (n + 2) ≤ m := by
  apply (hf.2 (n + 2) (by omega)).2
  simpa only [Set.mem_ofPred_eq, Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega] using
    (show (∀ i < n + 2, f i ≠ m) ∧ m &&& f n ≠ 0 ∧ m &&& f (n + 1) = 0 from ⟨hu, hm, hp⟩)

lemma recurring_bit (hf : IsA252867 f) (p N : ℕ) : ∃ n ≥ N, (f n).testBit p = true := by
  by_contra h
  push Not at h
  have hnone : ∀ n ≥ N, (f n).testBit p = false := by
    intro n hn
    cases he : (f n).testBit p
    · rfl
    · exact False.elim (h n hn he)
  let K := (Finset.range N).sup f + p + 1
  have hearly : ∀ i < N, f i < 2 ^ K := by
    intro i hi
    have hle : f i ≤ (Finset.range N).sup f := Finset.le_sup (Finset.mem_range.mpr hi)
    have hK : K < 2 ^ K := Nat.lt_two_pow_self
    dsimp [K] at *
    omega
  obtain ⟨T₀, hT₀⟩ := eventually_large f hf (2 ^ K)
  let T := max (max T₀ N) 3
  have hTN : N ≤ T := le_trans (le_max_right _ _) (le_max_left _ _)
  have hT3 : 3 ≤ T := le_max_right _ _
  have hlarge : ∀ n ≥ T, 2 ^ K < f n := by
    intro n hn
    exact hT₀ n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
  let E := max (2 ^ p) (max (f T) (f (T + 1))) + 1
  let B := 2 ^ E
  have hpB : 2 ^ p < B := by
    calc
      2 ^ p < E := Nat.lt_succ_of_le (le_max_left _ _)
      _ < B := Nat.lt_two_pow_self
  have hB0 : f T < B := by
    calc
      f T < E := Nat.lt_succ_of_le (le_trans (le_max_left _ _) (le_max_right _ _))
      _ < B := Nat.lt_two_pow_self
  have hB1 : f (T + 1) < B := by
    calc
      f (T + 1) < E := Nat.lt_succ_of_le (le_trans (le_max_right _ _) (le_max_right _ _))
      _ < B := Nat.lt_two_pow_self
  have hstep : ∀ t ≥ T, f t < B → f (t + 2) < B := by
    intro t ht hbound
    obtain ⟨j, hjK, hj⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow (hlarge t ht).le
    let c := 2 ^ p ||| 2 ^ j
    have hc_p : c.testBit p = true := by simp [c, Nat.testBit_or]
    have hc_j : c.testBit j = true := by simp [c, Nat.testBit_or]
    have hc_large : 2 ^ K ≤ c :=
      le_trans (Nat.pow_le_pow_right (by decide) hjK)
        (le_trans (Nat.ge_two_pow_of_testBit hc_j) le_rfl)
    have hu : ∀ i < t + 2, f i ≠ c := by
      intro i _ he
      by_cases hi : i < N
      · have := hearly i hi
        omega
      · have := hnone i (by omega)
        rw [he, hc_p] at this
        contradiction
    have hinter : c &&& f t ≠ 0 := and_ne_zero_of_bits hc_j hj
    have hdis : c &&& f (t + 1) = 0 := by
      apply and_zero_of_bits
      intro q hq
      have hq' : q = p ∨ q = j := by
        have he : p = q ∨ j = q := by
          simpa only [c, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
            decide_eq_true_eq] using hq
        exact he.imp Eq.symm Eq.symm
      rcases hq' with rfl | rfl
      · exact hnone (t + 1) (by omega)
      · exact bit_false_of_and_zero (adjacent_disjoint f hf t (by omega)) hj
    have hcB : c < B := Nat.or_lt_two_pow hpB
      (lt_of_le_of_lt (Nat.ge_two_pow_of_testBit hj) hbound)
    exact lt_of_le_of_lt (choose_le f hf t c (by omega) hu hinter hdis) hcB
  have hbounded : ∀ k : ℕ, f (T + k) < B ∧ f (T + k + 1) < B := by
    intro k
    induction k with
    | zero => simpa using And.intro hB0 hB1
    | succ k ih =>
      constructor
      · simpa [Nat.add_assoc] using ih.2
      · simpa [Nat.add_assoc] using hstep (T + k) (by omega) ih.1
  obtain ⟨U, hU⟩ := eventually_large f hf B
  have hupper := (hbounded (max T U - T)).1
  have hlower := hU (max T U) (le_max_right _ _)
  have he : T + (max T U - T) = max T U := by omega
  rw [he] at hupper
  omega

lemma singleton_occurs (hf : IsA252867 f) (p : ℕ) : ∃ n, f n = 2 ^ p := by
  by_contra h
  push Not at h
  obtain ⟨T, hT⟩ := eventually_large f hf (2 ^ p)
  obtain ⟨n, hn, hbit⟩ := recurring_bit f hf p (max T 3)
  have hu : ∀ i < n + 2, f i ≠ 2 ^ p := fun i _ => h i
  have hinter : 2 ^ p &&& f n ≠ 0 := and_ne_zero_of_bits (by simp) hbit
  have hdis : 2 ^ p &&& f (n + 1) = 0 := by
    apply and_zero_of_bits
    intro j hj
    have he : j = p := by simpa [Nat.testBit_two_pow, eq_comm] using hj
    subst j
    exact bit_false_of_and_zero (adjacent_disjoint f hf n (by omega)) hbit
  have := choose_le f hf n (2 ^ p) (by omega) hu hinter hdis
  have := hT (n + 2) (by omega)
  omega

lemma surjective (hf : IsA252867 f) : Function.Surjective f := by
  intro m
  by_cases hm : m = 0
  · exact ⟨0, by simpa [hm] using hf.1 0 (by omega)⟩
  by_contra hmiss
  push Not at hmiss
  obtain ⟨T, hT⟩ := eventually_large f hf m
  obtain ⟨p, hp, _⟩ := Nat.exists_most_significant_bit hm
  obtain ⟨n, hn, hbit⟩ := recurring_bit f hf p (max T 3)
  have hstart : m &&& f n ≠ 0 := and_ne_zero_of_bits hp hbit
  have hprop : ∀ k : ℕ, m &&& f (n + k) ≠ 0 := by
    intro k
    induction k with
    | zero => simpa using hstart
    | succ k ih =>
      intro hzero
      have hle := choose_le f hf (n + k) m (by omega)
        (fun i _ => hmiss i) ih (by simpa [Nat.add_assoc] using hzero)
      have := hT (n + k + 2) (by omega)
      omega
  let q := (Finset.range n).sup f + m + 1
  have hq : m < 2 ^ q := by
    have := Nat.lt_two_pow_self (n := q)
    dsimp [q] at *
    omega
  obtain ⟨i, hi⟩ := singleton_occurs f hf q
  have hin : n ≤ i := by
    by_contra hni
    have hle : f i ≤ (Finset.range n).sup f := Finset.le_sup (Finset.mem_range.mpr (by omega))
    have := Nat.lt_two_pow_self (n := q)
    dsimp [q] at *
    omega
  have hnot : m &&& f i ≠ 0 := by
    have he : n + (i - n) = i := by omega
    simpa only [he] using hprop (i - n)
  apply hnot
  rw [hi, Nat.and_two_pow, Nat.testBit_lt_two_pow hq]
  simp

end OMA.P_oeis_a252867

theorem OMA.solution : type_of% @OMA.S_oeis_a252867.main := by
  intro f hf
  exact ⟨OMA.P_oeis_a252867.injective f hf, OMA.P_oeis_a252867.surjective f hf⟩
