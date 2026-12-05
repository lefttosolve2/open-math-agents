import OMAStatements.S_mo_480102

namespace OMA.P_mo_480102

open OMA.S_mo_480102 Finset
open scoped BigOperators

theorem solution : type_of% @OMA.S_mo_480102.main := by
  intro k N M c X label upper w hc hup
  dsimp only
  let x : (Fin k → Fin N) → ℝ := fun a => ∏ i, ((a i).val + 1 : ℝ)
  let U : (Fin k → Fin N) → ℝ := fun a => ∏ i, upper (label (a i))
  let W : (Fin k → Fin N) → ℝ := fun a => ∏ i, w i (a i)
  -- Rewrite approx as a sum over a : Fin k → Fin N
  have happrox : (∑ b : Fin k → Fin M,
      if (∏ i, upper (b i)) ≤ X then
        ∏ i, ∑ a : Fin N, if label a = b i then w i a else 0
      else 0) =
      ∑ a : Fin k → Fin N, if U a ≤ X then W a else 0 := by
    have hprod_sum : ∀ b : Fin k → Fin M,
        (∏ i, ∑ a : Fin N, if label a = b i then w i a else 0) =
        ∑ a : Fin k → Fin N, if (fun i => label (a i)) = b then W a else 0 := by
      intro b
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : (fun i => label (a i)) = b
      · rw [if_pos h]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hi : label (a i) = b i := congrFun h i
        rw [if_pos hi]
      · rw [if_neg h]
        have hex : ∃ i, label (a i) ≠ b i := by
          by_contra hall
          push Not at hall
          exact h (funext hall)
        obtain ⟨i, hi⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    have hstep1 : (∑ b : Fin k → Fin M,
        if (∏ i, upper (b i)) ≤ X then
          ∏ i, ∑ a : Fin N, if label a = b i then w i a else 0
        else 0) =
        ∑ b : Fin k → Fin M, ∑ a : Fin k → Fin N,
          if (fun i => label (a i)) = b then (if (∏ i, upper (b i)) ≤ X then W a else 0) else 0 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hprod_sum b]
      by_cases hX : (∏ i, upper (b i)) ≤ X
      · simp [hX]
      · simp [hX]
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_ite_eq Finset.univ (fun i => label (a i))]
    simp [U]
  change |(∑ a : Fin k → Fin N, if x a ≤ X then W a else 0) - _| ≤
    ∑ a : Fin k → Fin N, if X < c ^ k * x a ∧ x a ≤ X then |W a| else 0
  rw [happrox, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun a _ => ?_
  have hbounds : x a ≤ U a ∧ U a ≤ c ^ k * x a := by
    have h1 : x a ≤ U a := by
      refine Finset.prod_le_prod (fun i _ => by positivity) fun i _ => (hup (a i)).1
    have h2 : U a ≤ c ^ k * x a := by
      have hcprod : c ^ k * x a = ∏ i : Fin k, (c * ((a i).val + 1 : ℝ)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hcprod]
      refine Finset.prod_le_prod (fun i _ => le_trans (by positivity) (hup (a i)).1) fun i _ => (hup (a i)).2
    exact ⟨h1, h2⟩
  by_cases hx : x a ≤ X
  · by_cases hU : U a ≤ X
    · simp only [if_pos hx, if_pos hU, sub_self, abs_zero]
      split_ifs
      · exact abs_nonneg _
      · exact le_rfl
    · have hgt : X < c ^ k * x a := lt_of_lt_of_le (lt_of_not_ge hU) hbounds.2
      simp only [if_pos hx, if_neg hU, sub_zero, if_pos (And.intro hgt hx)]
      exact le_rfl
  · have hnotU : ¬ U a ≤ X := fun h => hx (hbounds.1.trans h)
    simp only [if_neg hx, if_neg hnotU, sub_self, abs_zero]
    split_ifs
    · exact abs_nonneg _
    · exact le_rfl

end OMA.P_mo_480102

theorem OMA.solution : type_of% @OMA.S_mo_480102.main :=
  OMA.P_mo_480102.solution
