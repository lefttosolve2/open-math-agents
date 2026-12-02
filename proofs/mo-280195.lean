import OMAStatements.S_mo_280195
import Mathlib

-- Lagrange interpolation: a degree n polynomial is recovered from its values at n+1 distinct nodes.

open Polynomial

namespace OMA.P_mo_280195

theorem main : ∀ (n : ℕ), 0 < n → ∀ (k t : ℝ) (d : Fin (n + 1) → ℝ), Function.Injective d →
    (k + t) ^ n = ∑ i, (k + d i) ^ n * ∏ j ∈ Finset.univ.erase i, (t - d j) / (d i - d j) := by
  intro n hn k t d hd
  have hinj : Set.InjOn d (Finset.univ : Finset (Fin (n + 1))) := fun x _ y _ h => hd h
  set P : Polynomial ℝ := (C k + X) ^ n with hP
  have hdeg : P.degree < ((Finset.univ : Finset (Fin (n + 1))).card : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin, hP]
    compute_degree
    change (n : WithBot ℕ) < ((n + 1 : ℕ) : WithBot ℕ)
    exact_mod_cast Nat.lt_succ_self n
  have hPI : P = Lagrange.interpolate (Finset.univ : Finset (Fin (n+1))) d
      (fun i => (k + d i) ^ n) :=
    Lagrange.eq_interpolate_of_eval_eq _ hinj hdeg (fun i _ => by simp [hP])
  have hev : P.eval t = (k + t) ^ n := by simp [hP]
  rw [← hev, hPI, Lagrange.interpolate_apply]
  simp only [eval_finsetSum, eval_mul, eval_C, Lagrange.basis,
    Lagrange.basisDivisor, eval_prod, eval_sub, eval_X, div_eq_inv_mul]

end OMA.P_mo_280195

theorem OMA.solution : type_of% @OMA.S_mo_280195.main := OMA.P_mo_280195.main
