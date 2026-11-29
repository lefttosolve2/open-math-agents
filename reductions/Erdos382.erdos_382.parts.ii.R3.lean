import FormalConjectures.ErdosProblems.«382»

-- Credit: @perturbedmuffin

/-!
For a fixed width k, sample integers n in the upper half of [1,y²].
Let A consist of the n for which all k positive shifts of n² are y-smooth.
The polynomial smooth-value prediction in equation (1.4) of Greg Martin's
An asymptotic formula for the number of smooth values of a polynomial
(arXiv:math/9909180)
predicts positive density for A. On adjoining the factor n, the predicted
density is multiplied by the Dickman value ρ(2) = 1 − log 2 < 1/2.
The required range is outside that paper's conditional theorem.
The first hypothesis needs smooth blocks in arbitrarily high dyadic ranges.
For fixed k this follows from the simultaneous binomial smoothness result of
Balog and Wooley, Lemma 2.2 of On strings of consecutive integers with no
large prime factors (J. Austral. Math. Soc. Ser. A 64 (1998), 266–276),
with a_j = 1, b_j = j², k_j = 4 for j = 1 through max(k,2). The identity
n⁴ − j² = (n² − j)(n² + j) transfers simultaneous smoothness to n²+j for
n large. Their bounds give arbitrarily large n with every prime factor of
these shifts at most n^(1/2). For y the least integer with n ≤ y², one has
(y−1)² < n ≤ y² and hence y²/2 + 2 ≤ n ≤ y² once y is sufficiently large.
See https://www.math.purdue.edu/~twooley/publ/1998%20consec.pdf .
The second hypothesis asks only that
at most half of A have a y-smooth n. A surviving n supplies the repeated
largest prime of the interval through the square at its left endpoint.
-/

namespace OMA.R_Erdos382_erdos_382_parts_ii_R3

def H1 : Prop :=
  ∀ k Y : ℕ, ∃ y ≥ Y,
    0 < ((Finset.Icc (y ^ 2 / 2 + 2) (y ^ 2)).filter (fun n =>
      ∀ j ∈ Finset.Icc 1 k, (n ^ 2 + j).maxPrimeFac ≤ y)).card

def H2 : Prop :=
  ∀ k : ℕ, ∃ Y : ℕ, ∀ y ≥ Y,
    let A := (Finset.Icc (y ^ 2 / 2 + 2) (y ^ 2)).filter (fun n =>
      ∀ j ∈ Finset.Icc 1 k, (n ^ 2 + j).maxPrimeFac ≤ y)
    2 * (A.filter (fun n => n.maxPrimeFac ≤ y)).card ≤ A.card

lemma repeated_at_square (k y n : ℕ) (hn : 2 ≤ n) (hp : y < n.maxPrimeFac)
    (hs : ∀ j ∈ Finset.Icc 1 k, (n ^ 2 + j).maxPrimeFac ≤ y) :
    Erdos382.LargestPrimeRepeated (n ^ 2) (n ^ 2 + k) := by
  let I := Finset.Icc (n ^ 2) (n ^ 2 + k)
  let P := ∏ m ∈ I, m
  have hn2 : 1 < n ^ 2 := by nlinarith
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m hm => by
    have := (Finset.mem_Icc.mp hm).1
    omega
  have hsq : n ^ 2 ∣ P := Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hP : 1 < P := lt_of_lt_of_le hn2 (Nat.le_of_dvd (Nat.pos_of_ne_zero hP0) hsq)
  have hq := Nat.prime_maxPrimeFac_of_one_lt P hP
  have hqle : P.maxPrimeFac ≤ n.maxPrimeFac := by
    obtain ⟨m, hm, hqm⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp
      (show P.maxPrimeFac ∣ ∏ m ∈ I, m from Nat.maxPrimeFac_dvd)
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
    by_cases he : m = n ^ 2
    · rw [he] at hqm
      exact Nat.le_maxPrimeFac (by omega) hq (hq.dvd_of_dvd_pow hqm)
    · have hj := hs (m - n ^ 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [Nat.add_sub_of_le hlo] at hj
      exact (Nat.le_maxPrimeFac (by omega) hq hqm).trans (hj.trans hp.le)
  have hpp := Nat.prime_maxPrimeFac_of_one_lt n (by omega)
  have hd : n.maxPrimeFac ^ 2 ∣ P := (pow_dvd_pow_of_dvd Nat.maxPrimeFac_dvd 2).trans hsq
  have he : P.maxPrimeFac = n.maxPrimeFac := Nat.maxPrimeFac_eq_of_dvd_of_le
    P _ (Nat.pos_of_ne_zero hP0) hpp ((dvd_pow_self _ two_ne_zero).trans hd) hqle
  refine ⟨by omega, by omega, by omega, ?_⟩
  change P.maxPrimeFac ^ 2 ∣ P
  rwa [he]

theorem main : H1 → H2 → type_of% @Erdos382.erdos_382.parts.ii := by
  intro h1 h2 k
  obtain ⟨Y, h₂⟩ := h2 k
  obtain ⟨y, hy, hpos⟩ := h1 k Y
  let A := (Finset.Icc (y ^ 2 / 2 + 2) (y ^ 2)).filter (fun n =>
    ∀ j ∈ Finset.Icc 1 k, (n ^ 2 + j).maxPrimeFac ≤ y)
  change 0 < A.card at hpos
  have hhi : 2 * (A.filter (fun n => n.maxPrimeFac ≤ y)).card ≤ A.card := h₂ y hy
  obtain ⟨n, hn, hns⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega :
    (A.filter (fun n => n.maxPrimeFac ≤ y)).card < A.card)
  have hp : y < n.maxPrimeFac := lt_of_not_ge fun h => hns (Finset.mem_filter.mpr ⟨hn, h⟩)
  obtain ⟨hi, hs⟩ := Finset.mem_filter.mp hn
  have hnlo := (Finset.mem_Icc.mp hi).1
  exact ⟨n ^ 2, n ^ 2 + k, repeated_at_square k y n (by omega) hp hs, by omega⟩

end OMA.R_Erdos382_erdos_382_parts_ii_R3
