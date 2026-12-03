import OMAStatements.S_mo_368806

namespace OMA.X_mo_368806
open Finset OMA.S_mo_368806

theorem X_main :
    ∀ {A : Type} [Fintype A] [DecidableEq A] (p : A → ℝ),
      (∀ a, 0 ≤ p a) → (∑ a, p a) = 1 →
      ∀ (n l : ℕ) (w : Fin l → A),
        (∑ x ∈ univ.filter (fun x : Fin n → A =>
          ∃ k ∈ starts n l, ∀ j : Fin n, ∀ i : Fin l, k + (i : ℕ) = j → x j = w i),
          ∏ j, p (x j)) =
        ∑ S ∈ (starts n l).powerset.filter (·.Nonempty),
          (-1 : ℝ) ^ (S.card + 1) * ∏ j : Fin n, ∑ a ∈ allowed w S j, p a := by
  classical
  intro A _ _ p _ _ n l w
  set E : ℕ → Set (Fin n → A) :=
    fun k => {x | ∀ j : Fin n, ∀ i : Fin l, k + (i : ℕ) = j → x j = w i} with hE
  set f : (Fin n → A) → ℝ := fun x => ∏ j, p (x j) with hf
  have h1 : (∑ x ∈ univ.filter (fun x : Fin n → A =>
          ∃ k ∈ starts n l, ∀ j : Fin n, ∀ i : Fin l, k + (i : ℕ) = j → x j = w i),
          ∏ j, p (x j)) = ∑ x, Set.indicator (⋃ k ∈ starts n l, E k) f x := by
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    simp only [Set.indicator_apply, Set.mem_iUnion, exists_prop, hE, Set.mem_setOf_eq, hf]
  rw [h1]
  simp_rw [Finset.indicator_biUnion_eq_sum_powerset]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [← smul_sum, zsmul_eq_mul]
  push_cast
  congr 1
  rw [prod_univ_sum]
  rw [← sum_filter_add_sum_filter_not univ (fun x => x ∈ ⋂ k ∈ S, E k)]
  have h2 : ∑ x ∈ univ.filter (fun x => ¬ x ∈ ⋂ k ∈ S, E k),
      Set.indicator (⋂ k ∈ S, E k) f x = 0 := by
    apply sum_eq_zero
    intro x hx
    rw [mem_filter] at hx
    exact Set.indicator_of_notMem hx.2 _
  rw [h2, add_zero]
  have h3 : univ.filter (fun x => x ∈ ⋂ k ∈ S, E k) =
      Fintype.piFinset (fun j : Fin n => allowed w S j) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, allowed, Set.mem_iInter,
      hE, Set.mem_setOf_eq]
    constructor
    · intro h j k hk i hi; exact h k hk j i hi
    · intro h k hk j i hi; exact h j k hk i hi
  rw [h3]
  refine sum_congr rfl fun x hx => ?_
  rw [Set.indicator_of_mem]
  rw [← h3, mem_filter] at hx
  exact hx.2

end OMA.X_mo_368806

theorem OMA.solution : type_of% @OMA.S_mo_368806.main := OMA.X_mo_368806.X_main
