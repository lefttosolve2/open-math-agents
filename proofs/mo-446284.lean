import OMAStatements.S_mo_446284
import Mathlib

namespace OMA.P_mo_446284
open OMA.S_mo_446284

theorem fund_sol (E : LinearRecurrence ℤ) (i : Fin E.order) : E.IsSolution (fundamental E i) :=
  E.is_sol_mkSol _

theorem fund_init (E : LinearRecurrence ℤ) (i j : Fin E.order) :
    fundamental E i j = if j = i then 1 else 0 := by
  unfold fundamental
  rw [E.mkSol_eq_init]
  simp [Pi.single_apply]

theorem combo_sol (E : LinearRecurrence ℤ) (c : Fin E.order → ℤ) :
    E.IsSolution (fun n => ∑ i, c i * fundamental E i n) := by
  intro n
  simp only
  rw [Finset.sum_congr rfl (fun i _ => by rw [fund_sol E i n])]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem combo_init (E : LinearRecurrence ℤ) (c : Fin E.order → ℤ) (j : Fin E.order) :
    ∑ i, c i * fundamental E i j = c j := by
  simp [fund_init]

theorem represent (E : LinearRecurrence ℤ) (u : ℕ → ℤ) (hu : E.IsSolution u) :
    ∀ n, u n = ∑ i : Fin E.order, u i * fundamental E i n := by
  have h1 := E.eq_mk_of_is_sol_of_eq_init' (init := fun j => u j) hu (fun j => rfl)
  have h2 := E.eq_mk_of_is_sol_of_eq_init' (init := fun j => u j)
    (combo_sol E (fun j => u j)) (fun j => combo_init E (fun j => u j) j)
  intro n
  have := congrFun h1 n
  have h2n := congrFun h2 n
  rw [this, ← h2n]

end OMA.P_mo_446284

open OMA.S_mo_446284 OMA.P_mo_446284 in
theorem OMA.solution : type_of% @OMA.S_mo_446284.main := by
  intro E
  refine ⟨fund_sol E, fun u hu => ⟨⟨fun i => u i, represent E u hu, ?_⟩, ?_⟩⟩
  · intro c hc
    funext j
    have := hc j
    rw [combo_init] at this
    exact this.symm
  · intro m n
    have hv : E.IsSolution (fun k => u (m + k)) := by
      intro k
      simp only
      rw [← add_assoc, hu (m + k)]
      apply Finset.sum_congr rfl
      intro i _
      rw [add_assoc]
    exact represent E _ hv n
