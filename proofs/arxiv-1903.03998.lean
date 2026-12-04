import OMAStatements.S_arxiv_1903_03998
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-1903.03998`: Non-strict outer corner recursion for LLT polynomials

For each coloring `c : Fin n → Fin m`, we compare the corresponding summands in
`llt (insert e ordinary) strict x (q + 1)` and
`llt ordinary strict x (q + 1) + q * llt ordinary (insert e strict) x (q + 1)`.

1. If some edge in `strict` fails `c e'.1 < c e'.2`, all three summands vanish.
2. If every edge in `strict` holds and `c e.1 < c e.2`, then `e ∉ ordinary` raises the
   filtered cardinality by `1`, multiplying the weight by `q + 1 = 1 + q`, which splits
   into the two summands on the right-hand side.
3. If every edge in `strict` holds and `¬ c e.1 < c e.2`, then inserting `e` does not
   change the filtered ordinary edge set, while `insert e strict` fails on `c`, so the
   second summand on the right-hand side vanishes.
-/

namespace OMA.S_arxiv_1903_03998.ProofAux

open OMA.S_arxiv_1903_03998 (llt)

private lemma main_proof : ∀ (n m : ℕ) (R : Type) [CommSemiring R]
    (ordinary strict : Finset (Fin n × Fin n)) (e : Fin n × Fin n),
    e ∉ ordinary → ∀ (x : Fin m → R) (q : R),
      llt (insert e ordinary) strict x (q + 1) =
        llt ordinary strict x (q + 1) + q * llt ordinary (insert e strict) x (q + 1) := by
  intro n m R _ ordinary strict e he x q
  unfold llt
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hs : ∀ e' ∈ strict, c e'.1 < c e'.2
  · by_cases hce : c e.1 < c e.2
    · have hs' : ∀ e' ∈ insert e strict, c e'.1 < c e'.2 :=
        (Finset.forall_mem_insert e strict (fun e' => c e'.1 < c e'.2)).2 ⟨hce, hs⟩
      have hnotmem : e ∉ ordinary.filter (fun e' => c e'.1 < c e'.2) :=
        fun h => he (Finset.mem_filter.1 h).1
      simp only [if_pos hs, if_pos hs', Finset.filter_insert, if_pos hce,
        Finset.card_insert_of_notMem hnotmem, pow_succ]
      ring
    · have hs' : ¬ ∀ e' ∈ insert e strict, c e'.1 < c e'.2 :=
        fun h => hce (h e (Finset.mem_insert_self e strict))
      simp only [if_pos hs, if_neg hs', Finset.filter_insert, if_neg hce, mul_zero, add_zero]
  · have hs' : ¬ ∀ e' ∈ insert e strict, c e'.1 < c e'.2 :=
      fun h => hs fun e' he' => h e' (Finset.mem_insert_of_mem he')
    simp only [if_neg hs, if_neg hs', mul_zero, add_zero]

end OMA.S_arxiv_1903_03998.ProofAux

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_03998.main :=
  OMA.S_arxiv_1903_03998.ProofAux.main_proof
