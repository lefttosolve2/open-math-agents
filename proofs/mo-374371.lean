import OMAStatements.S_mo_374371
import Mathlib.Tactic
import Mathlib.RingTheory.Polynomial.Vieta


namespace D8Orthant
open scoped BigOperators
open Finset Polynomial

lemma full (n : ℕ) (x : Fin n → ℝ) :
    (∀ j : ℕ, 1 ≤ j → j ≤ n → 0 ≤ (Finset.univ.val.map x).esymm j) ↔ ∀ i, 0 ≤ x i := by
  classical
  constructor
  · intro h i
    by_contra hi
    have hx : x i < 0 := lt_of_not_ge hi
    let t := -x i
    have ht : 0 < t := neg_pos.mpr hx
    let s : Multiset ℝ := Finset.univ.val.map x
    have hcard : s.card = n := by simp [s]
    have he : (∏ j : Fin n, (t + x j)) =
        ∑ j ∈ Finset.range (n+1), s.esymm j*t^(n-j) := by
      have hh := congrArg (fun P : ℝ[X] => P.eval t) (Multiset.prod_X_add_C_eq_sum_esymm s)
      simp only [Polynomial.eval_multiset_prod, Polynomial.eval_finsetSum,
        Multiset.map_map, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow] at hh
      simpa only [s, Multiset.map_map, Function.comp_def, Finset.prod_map_val,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        Multiset.card_map, ← Finset.card_def, Finset.card_univ, Fintype.card_fin] using hh
    have h0 : s.esymm 0 = 1 := by simp [Multiset.esymm]
    have he0 (j : ℕ) (hj : j ∈ range (n+1)) : 0 ≤ s.esymm j := by
      by_cases hz : j = 0
      · simpa [hz, h0] using (show (0 : ℝ) ≤ 1 by norm_num)
      · exact h j (by omega) (by simpa using Nat.le_of_lt_succ (mem_range.mp hj))
    have hp : 0 < ∑ j ∈ range (n+1), s.esymm j*t^(n-j) := by
      apply Finset.sum_pos'
      · intro j hj
        exact mul_nonneg (he0 j hj) (pow_nonneg ht.le _)
      · exact ⟨0, by simp, by simpa [h0] using pow_pos ht n⟩
    have hz : (∏ j : Fin n, (t+x j)) = 0 := by
      apply Finset.prod_eq_zero (mem_univ i)
      dsimp [t]
      ring
    rw [← he,hz] at hp
    exact lt_irrefl _ hp
  · intro h j hj hjn
    rw [Finset.esymm_map_val]
    apply Finset.sum_nonneg
    intro s hs
    exact Finset.prod_nonneg fun i hi => h i

end D8Orthant

theorem OMA.solution : type_of% @OMA.S_mo_374371.main := by
  exact D8Orthant.full
