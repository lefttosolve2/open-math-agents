import OMAStatements.S_mo_25242
import Mathlib

/-!
The statement is false: there is no uniform bound `M`. Given `r` and `M`, take the `M + 1`
distinct points `a i = r / (i + 2)` in the disc of radius `r`, and the entire perturbation
`H p = (∏ i, (p.1 - a i) - p.1, 0)`. Then `(p.1, 0) + H p = (∏ i, (p.1 - a i), 0)`, whose
zero set in the bidisc is exactly the union of the `M + 1` slices `p.1 = a i`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_25242.main) := by
  rintro ⟨r, hr, M, h⟩
  let f : Fin (M + 1) → ℂ := fun i => ((r / ((i : ℕ) + 2) : ℝ) : ℂ)
  have hpos : ∀ i : Fin (M + 1), (0 : ℝ) < ((i : ℕ) : ℝ) + 2 := fun i => by positivity
  have ha_inj : Function.Injective f := by
    intro i j hij
    have h1 : r / (((i : ℕ) : ℝ) + 2) = r / (((j : ℕ) : ℝ) + 2) := Complex.ofReal_injective hij
    rw [div_eq_div_iff (hpos i).ne' (hpos j).ne'] at h1
    have h2 : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by
      have := mul_left_cancel₀ hr.ne' h1
      linarith
    exact Fin.ext (Nat.cast_injective h2)
  let a : Fin (M + 1) ↪ ℂ := ⟨f, ha_inj⟩
  have ha_norm : ∀ i, ‖a i‖ < r := by
    intro i
    show ‖((r / (((i : ℕ) : ℝ) + 2) : ℝ) : ℂ)‖ < r
    have h0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hr.le (hpos i).le)]
    exact div_lt_self hr (by linarith)
  have key := h (fun p => (∏ i, (p.1 - a i) - p.1, 0)) (fun p => ((Finset.univ.analyticAt_fun_prod
      fun i _ => analyticAt_fst.sub analyticAt_const).sub analyticAt_fst).prod analyticAt_const) (M + 1) a
    ha_norm ?_
  · omega
  ext p
  simp only [OMA.S_mo_25242.zeros, OMA.S_mo_25242.slice, Set.mem_ofPred_eq, Set.mem_iUnion,
    Prod.mk_add_mk, add_sub_cancel, add_zero, Prod.mk_eq_zero, and_true,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]
  constructor
  · rintro ⟨-, h2, i, hi⟩
    exact ⟨i, hi, h2⟩
  · rintro ⟨i, hi, h2⟩
    refine ⟨?_, h2, i, hi⟩
    rw [hi]
    exact ha_norm i
