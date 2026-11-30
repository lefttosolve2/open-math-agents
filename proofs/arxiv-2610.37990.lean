import OMAStatements.S_arxiv_2610_37990
import Mathlib

/-!
arxiv-2610.37990: relative periods and symmetry drift (arXiv 2610.37990, Proposition 2,
F. J. Muñoz and J. C. Nuño).

(1) By induction on `k`: `f^[T (k+1)] x = f^[T k] (f^[T] x) = f^[T k] (h x) = h (f^[T k] x)`,
using that `f^[T k]` commutes with `h`.
(2) Write the minimal period of `f` at `x` as `T * q`. By (1), `h^[k] x = x` iff
`f^[T k] x = x` iff `T * q ∣ T * k` iff `q ∣ k`. Hence the minimal period of `h` at `x`
and `q` divide each other (this also covers `q = 0`).

AI-assisted (Claude). Credit @timlantin.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_37990.main := by
  intro X f h x T hT hfh hTx hdvd
  have h1 : ∀ k : ℕ, f^[T * k] x = h^[k] x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hc : f^[T * k] (h x) = h (f^[T * k] x) := (hfh.iterate_left (T * k)) x
      rw [Nat.mul_succ, Function.iterate_add_apply, hTx, hc, ih,
        Function.iterate_succ_apply']
  refine ⟨h1, ?_⟩
  obtain ⟨q, hq⟩ := hdvd
  have key : ∀ k : ℕ, Function.IsPeriodicPt h k x ↔ q ∣ k := by
    intro k
    have e : Function.IsPeriodicPt h k x ↔ Function.IsPeriodicPt f (T * k) x := by
      show (h^[k] x = x) ↔ (f^[T * k] x = x)
      rw [h1 k]
    rw [e, Function.isPeriodicPt_iff_minimalPeriod_dvd, hq]
    exact Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hT)
  have hqe : q = Function.minimalPeriod h x :=
    Nat.dvd_antisymm ((key _).mp (Function.isPeriodicPt_minimalPeriod h x))
      ((key q).mpr dvd_rfl).minimalPeriod_dvd
  rw [hq, ← hqe]
