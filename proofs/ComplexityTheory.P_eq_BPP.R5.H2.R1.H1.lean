import OMAReductions.R_ComplexityTheory_P_eq_BPP_R5_H2_R1

-- Step ComplexityTheory.P_eq_BPP.R5.H2.R1.H1: hypothesis H1 of reduction ComplexityTheory.P_eq_BPP.R5.H2.R1
-- Credit: @Sy-Zhang

/-!
# Adleman's union bound

If a randomized verifier `R` errs on each input `x` for at most a `2 ^ (-(|x| + 2))`
fraction of its random strings, then at every length `n` at least three quarters of the
random strings are correct on all `2 ^ n` inputs of that length at once.

For one input `y` of length `n` the wrong strings number at most `2 ^ p(n) / 2 ^ (n + 2)`.
A string that fails on some input lies in the union of these `2 ^ n` sets, so the failing
strings number at most `2 ^ n * 2 ^ p(n) / 2 ^ (n + 2) = 2 ^ p(n) / 4`.
-/

namespace OMA.AdlemanUnionBound

/-- If `g` of `M` strings are right, `b` are wrong and `(A - 1) * M ≤ A * g`, then
`A * b ≤ M`. -/
lemma wrong_le (A M g b : ℕ) (hA : 1 ≤ A) (hgb : g + b = M) (h : (A - 1) * M ≤ A * g) :
    A * b ≤ M := by
  obtain ⟨A', rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h
  subst hgb
  nlinarith [h]

/-- The promise at one input `x` of length `n` bounds the strings that are wrong on `x`. -/
lemma wrong_count (L : List Bool → Bool) (p : Polynomial ℕ)
    (R : (List Bool × List Bool) → Bool) (x : List Bool) (n : ℕ) (hx : x.length = n)
    (h : (2 ^ (x.length + 2) - 1) * 2 ^ p.eval x.length ≤
      2 ^ (x.length + 2) *
        (Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
          R (x, List.ofFn r) = L x).card) :
    2 ^ (n + 2) *
        (Finset.univ.filter fun r : Fin (p.eval n) → Bool =>
          ¬ R (x, List.ofFn r) = L x).card ≤
      2 ^ p.eval n := by
  subst hx
  refine wrong_le _ _ _ _ Nat.one_le_two_pow ?_ h
  rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

end OMA.AdlemanUnionBound

theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R5_H2_R1.H1 := by
  intro L p R hprom n
  -- the strings wrong on one input `y`
  have hwrong : ∀ y : Fin n → Bool,
      2 ^ (n + 2) *
          (Finset.univ.filter fun r : Fin (p.eval n) → Bool =>
            ¬ R (List.ofFn y, List.ofFn r) = L (List.ofFn y)).card ≤
        2 ^ p.eval n :=
    fun y => OMA.AdlemanUnionBound.wrong_count L p R (List.ofFn y) n List.length_ofFn (hprom _)
  -- a string that fails somewhere is wrong on some input
  have hsub : (Finset.univ.filter fun r : Fin (p.eval n) → Bool =>
        ¬ ∀ y : Fin n → Bool, R (List.ofFn y, List.ofFn r) = L (List.ofFn y)) ⊆
      Finset.univ.biUnion fun y : Fin n → Bool =>
        Finset.univ.filter fun r : Fin (p.eval n) → Bool =>
          ¬ R (List.ofFn y, List.ofFn r) = L (List.ofFn y) := by
    intro r hr
    rw [Finset.mem_filter, not_forall] at hr
    obtain ⟨y, hy⟩ := hr.2
    exact Finset.mem_biUnion.2 ⟨y, Finset.mem_univ y, Finset.mem_filter.2 ⟨Finset.mem_univ r, hy⟩⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  -- the union bound
  have hsum : 2 ^ (n + 2) *
        (∑ y : Fin n → Bool,
          (Finset.univ.filter fun r : Fin (p.eval n) → Bool =>
            ¬ R (List.ofFn y, List.ofFn r) = L (List.ofFn y)).card) ≤
      2 ^ n * 2 ^ p.eval n := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun y _ => hwrong y).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, smul_eq_mul]
  have hfail : 4 *
        (Finset.univ.filter fun r : Fin (p.eval n) → Bool =>
          ¬ ∀ y : Fin n → Bool, R (List.ofFn y, List.ofFn r) = L (List.ofFn y)).card ≤
      2 ^ p.eval n := by
    have h := (Nat.mul_le_mul_left (2 ^ (n + 2)) hcard).trans hsum
    rw [pow_add, mul_assoc] at h
    exact Nat.le_of_mul_le_mul_left h (Nat.two_pow_pos n)
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (p.eval n) → Bool)))
    (fun r => ∀ y : Fin n → Bool, R (List.ofFn y, List.ofFn r) = L (List.ofFn y))
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hsplit
  omega
