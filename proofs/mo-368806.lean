import OMAStatements.S_mo_368806
open OMA.S_mo_368806
open Finset
namespace OMAAux_S_mo_368806

theorem main_aux :
    ∀ {A : Type} [Fintype A] [DecidableEq A] (p : A → ℝ),
      (∀ a, 0 ≤ p a) → (∑ a, p a) = 1 →
      ∀ (n l : ℕ) (w : Fin l → A),
        (∑ x ∈ univ.filter (fun x : Fin n → A =>
          ∃ k ∈ starts n l, ∀ j : Fin n, ∀ i : Fin l, k + (i : ℕ) = j → x j = w i),
          ∏ j, p (x j)) =
        ∑ S ∈ (starts n l).powerset.filter (·.Nonempty),
          (-1 : ℝ) ^ (S.card + 1) * ∏ j : Fin n, ∑ a ∈ allowed w S j, p a  := by
  intro A _ _ p _ hp n l w
  classical
  let E : ℕ → Finset (Fin n → A) := fun k =>
    Finset.univ.filter fun x => ∀ j : Fin n, ∀ i : Fin l, k + (i : ℕ) = j → x j = w i
  have U : Finset.univ.filter (fun x : Fin n → A =>
      ∃ k ∈ OMA.S_mo_368806.starts n l, ∀ j : Fin n, ∀ i : Fin l, k + (i : ℕ) = j → x j = w i) =
      (OMA.S_mo_368806.starts n l).biUnion E := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, E]
  have ie := Finset.inclusion_exclusion_sum_biUnion (OMA.S_mo_368806.starts n l) E (fun x => ∏ j, p (x j))
  rw [U, ie]
  rw [Finset.sum_subtype ((OMA.S_mo_368806.starts n l).powerset.filter (·.Nonempty))
    (p := fun t => t ∈ (OMA.S_mo_368806.starts n l).powerset.filter (·.Nonempty)) (fun _ => Iff.rfl)
    (fun S => (-1 : ℝ) ^ (S.card + 1) * ∏ j : Fin n, ∑ a ∈ OMA.S_mo_368806.allowed w S j, p a)]
  refine Finset.sum_congr rfl fun S _ => ?_
  have inter : S.1.inf' (Finset.mem_filter.mp S.2).2 E =
      Fintype.piFinset (fun j => OMA.S_mo_368806.allowed w S.1 j) := by
    ext x
    rw [Finset.mem_inf', Fintype.mem_piFinset]
    simp only [E, OMA.S_mo_368806.allowed, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h j k hk i e
      exact h k hk j i e
    · intro h k hk j i e
      exact h j k hk i e
  rw [inter, ← Finset.prod_univ_sum, zsmul_eq_mul]
  push_cast
  rfl
end OMAAux_S_mo_368806

theorem OMA.solution : type_of% @OMA.S_mo_368806.main := by exact @OMAAux_S_mo_368806.main_aux
