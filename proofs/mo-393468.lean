import OMAStatements.S_mo_393468

open Finset
open scoped BigOperators NNRat

theorem OMA.solution : type_of% @OMA.S_mo_393468.main := by
  intro K _ _ d A Q p hp hn
  classical
  have hcard : ((Fintype.piFinset A).filter
      (fun x => ∀ q ∈ Q, MvPolynomial.eval x q = 0)).card ≤
      ((Fintype.piFinset A).filter (fun x => MvPolynomial.eval x p = 0)).card :=
    card_le_card fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2 p hp⟩
  exact (div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)).trans
    (MvPolynomial.schwartz_zippel_sup_sum hn A)
