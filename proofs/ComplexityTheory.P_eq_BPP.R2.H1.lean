import OMAReductions.R_ComplexityTheory_P_eq_BPP_R2

-- Proof of ComplexityTheory.P_eq_BPP.R2.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `ComplexityTheory.P_eq_BPP.R2.H1`

Proves:
1. Exact equivalence between the rational `BPP` threshold `(2 : ℚ) / 3 ≤ c / 2 ^ m` and the
   pure-`ℕ` inequality `2 * 2 ^ m ≤ 3 * c`.
2. Uniqueness of the `2/3`-majority bit: using `#{true} + #{false} = 2 ^ m` and `2/3 + 2/3 > 1`,
   `2 * 2 ^ m ≤ 3 * #{r | R(x, r) = L x}` uniquely determines `L x = true ↔ 2 * 2 ^ m ≤ 3 * #{r | R(x, r) = true}`.
-/

namespace OMA.P_ComplexityTheory_P_eq_BPP_R2_H1

open ComplexityTheory Finset

lemma rat_two_thirds_iff (c m : ℕ) :
    ((2 : ℚ) / 3 ≤ (c : ℚ) / (2 : ℚ) ^ m) ↔ 2 * 2 ^ m ≤ 3 * c := by
  have hpos : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 3) hpos]
  norm_cast
  omega

lemma card_true_add_card_false (m : ℕ) (R : (List Bool × List Bool) → Bool) (x : List Bool) :
    (Finset.univ.filter fun r : Fin m → Bool => R (x, List.ofFn r) = true).card +
    (Finset.univ.filter fun r : Fin m → Bool => R (x, List.ofFn r) = false).card = 2 ^ m := by
  have hdisj : Disjoint
      (Finset.univ.filter fun r : Fin m → Bool => R (x, List.ofFn r) = true)
      (Finset.univ.filter fun r : Fin m → Bool => R (x, List.ofFn r) = false) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    have ht := (Finset.mem_filter.mp h1).2
    have hf := (Finset.mem_filter.mp h2).2
    rw [ht] at hf
    exact absurd hf (by decide)
  have hunion :
      (Finset.univ.filter fun r : Fin m → Bool => R (x, List.ofFn r) = true) ∪
      (Finset.univ.filter fun r : Fin m → Bool => R (x, List.ofFn r) = false) =
      (Finset.univ : Finset (Fin m → Bool)) := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases R (x, List.ofFn r) <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

lemma majority_bit_unique (L : DecisionProblem) (m : ℕ)
    (R : (List Bool × List Bool) → Bool) (x : List Bool)
    (h : 2 * 2 ^ m ≤
      3 * (Finset.univ.filter fun r : Fin m → Bool => R (x, List.ofFn r) = L x).card) :
    L x = true ↔
      2 * 2 ^ m ≤
        3 * (Finset.univ.filter fun r : Fin m → Bool => R (x, List.ofFn r) = true).card := by
  cases hLx : L x with
  | true =>
    rw [hLx] at h
    exact ⟨fun _ => h, fun _ => rfl⟩
  | false =>
    rw [hLx] at h
    have hsum := card_true_add_card_false m R x
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    constructor
    · intro hf; exact absurd hf (by decide)
    · intro htrue; omega

end OMA.P_ComplexityTheory_P_eq_BPP_R2_H1

theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R2.H1 :=
  ⟨fun L p R x => OMA.P_ComplexityTheory_P_eq_BPP_R2_H1.rat_two_thirds_iff _ _,
   OMA.P_ComplexityTheory_P_eq_BPP_R2_H1.majority_bit_unique⟩
