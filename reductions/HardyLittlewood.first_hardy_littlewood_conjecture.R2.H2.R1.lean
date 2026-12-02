import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2

-- Credit: @Oceanswave

/-!
# Strictly Monotone Half-Shift Normalization for the First Hardy–Littlewood Correlation

`HardyLittlewood.first_hardy_littlewood_conjecture.R2.H2` asks for the von Mangoldt correlation
asymptotic for every injective tuple `m : Fin (k + 2) → ℕ` with `m 0 = 0`, `∀ i ≠ 0, Even (m i)`,
and admissibility modulo every odd prime `q ≥ 3`.

Sorting `m` into strictly increasing order and factoring out `2` writes `m` (up to permutation)
as `2 * h i` for a strictly monotone tuple `h : Fin (k + 2) → ℕ` with `h 0 = 0`. Since
multiplication by `2` is a bijection on `ZMod q` for every odd prime `q ≥ 3`, both admissibility
and the residue count `HardyLittlewood.Nat.numResidues q` are invariant under halving, and
permuting the factors leaves `∏ i, Λ (n + m i)` unchanged:
* `H1`: **Sorted Half-Shift Normalization & Odd-Prime Residue Invariance**: every injective even
  tuple `m : Fin (k + 2) → ℕ` with `m 0 = 0` admits a strictly monotone `h : Fin (k + 2) → ℕ`
  with `h 0 = 0` preserving `∏ i, Λ (n + 2 * h i) = ∏ i, Λ (n + m i)`, `Nat.numResidues q h`,
  and surjectivity modulo every odd prime `q ≥ 3`.
* `H2`: **Strictly Monotone Half-Shift Hardy–Littlewood Correlation**: the von Mangoldt
  correlation asymptotic restricted to strictly monotone tuples `h` with `h 0 = 0` and shifts
  `2 * h i`.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R1

/-- Sorted half-shift normalization: any injective even tuple `m : Fin (k + 2) → ℕ` with `m 0 = 0`
can be reordered and halved into a strictly monotone `h : Fin (k + 2) → ℕ` with `h 0 = 0`,
preserving every von Mangoldt product `∏ i, Λ (n + 2 * h i)` as well as residue counts and
admissibility at all odd primes `q ≥ 3`. -/
def H1 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    ∃ h : Fin (k + 2) → ℕ, StrictMono h ∧ h 0 = 0 ∧
      (∀ n : ℕ, ∏ i : Fin (k + 2), ArithmeticFunction.vonMangoldt (n + 2 * h i) =
        ∏ i : Fin (k + 2), ArithmeticFunction.vonMangoldt (n + m i)) ∧
      ∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q},
        HardyLittlewood.Nat.numResidues q h = HardyLittlewood.Nat.numResidues q m ∧
          (Function.Surjective (fun i => (h i : ZMod q)) ↔
            Function.Surjective (fun i => (m i : ZMod q)))

/-- Hardy–Littlewood von Mangoldt correlation conjecture for strictly monotone half-shifts
`h : Fin (k + 2) → ℕ` with `h 0 = 0`. -/
def H2 : Prop :=
  ∀ {k : ℕ} (h : Fin (k + 2) → ℕ), StrictMono h → h 0 = 0 →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (h i : ZMod q))) →
    Filter.Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.Ioc 0 N, ∏ i : Fin (k + 2), ArithmeticFunction.vonMangoldt (n + 2 * h i)) /
        (N : ℝ))
      Filter.atTop (nhds (2 ^ (k + 1) * ∏' (q : {q : ℕ // q.Prime ∧ 3 ≤ q}),
        (1 - (HardyLittlewood.Nat.numResidues q h : ℝ) / q) / (1 - 1 / q) ^ (k + 2)))

theorem main : H1 → H2 →
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2.H2 := by
  intro h1 h2 k m hm0 heven hinj hadm
  obtain ⟨h, hmono, h0, hprod, hres⟩ := h1 m hm0 heven hinj
  have hadm' : ∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q},
      ¬ Function.Surjective (fun i => (h i : ZMod q)) :=
    fun q hs => hadm q ((hres q).2.mp hs)
  have ht := h2 h hmono h0 hadm'
  have hfun : (fun N : ℕ =>
      (∑ n ∈ Finset.Ioc 0 N, ∏ i : Fin (k + 2), ArithmeticFunction.vonMangoldt (n + 2 * h i)) /
        (N : ℝ)) =
      (fun N : ℕ =>
        (∑ n ∈ Finset.Ioc 0 N, ∏ i : Fin (k + 2), ArithmeticFunction.vonMangoldt (n + m i)) /
          (N : ℝ)) := by
    funext N
    congr 1
    exact Finset.sum_congr rfl fun n _ => hprod n
  have hterm : (fun q : {q : ℕ // q.Prime ∧ 3 ≤ q} =>
      (1 - (HardyLittlewood.Nat.numResidues q h : ℝ) / q) / (1 - 1 / q) ^ (k + 2)) =
      (fun q : {q : ℕ // q.Prime ∧ 3 ≤ q} =>
        (1 - (HardyLittlewood.Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ (k + 2)) := by
    funext q
    rw [(hres q).1]
  rw [hfun, hterm] at ht
  exact ht

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R1
