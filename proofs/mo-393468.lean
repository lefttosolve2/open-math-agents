import OMAStatements.S_mo_393468
open OMA.S_mo_393468
open Finset
open scoped BigOperators NNRat
namespace OMAAux_S_mo_393468

theorem main_aux :
    ∀ {K : Type*} [Field K] [DecidableEq K] {d : ℕ}
      (A : Fin d → Finset K) (Q : Finset (MvPolynomial (Fin d) K))
      (p : MvPolynomial (Fin d) K), p ∈ Q → p ≠ 0 →
        ((Fintype.piFinset A).filter (fun x => ∀ q ∈ Q, MvPolynomial.eval x q = 0)).card /
          (∏ i, ((A i).card : ℚ≥0)) ≤
        p.support.sup (fun m => ∑ i, (m i : ℚ≥0) / (A i).card)  := by
  intro K _ _ d A Q p hp h0
  refine le_trans ?_ (MvPolynomial.schwartz_zippel_sup_sum h0 A)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Finset.card_le_card (fun x hx => by
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2 p hp⟩)
end OMAAux_S_mo_393468

theorem OMA.solution : type_of% @OMA.S_mo_393468.main := by exact @OMAAux_S_mo_393468.main_aux
