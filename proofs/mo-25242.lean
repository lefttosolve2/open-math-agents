import OMAStatements.S_mo_25242
import Mathlib

open OMA.S_mo_25242

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_25242.main) := by
  rintro ⟨r, hr, M, hM⟩
  let c : ℂ := (r : ℂ) / ((M + 1 : ℕ) : ℂ)
  have hden : ((M + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
  have hc : c ≠ 0 := div_ne_zero (by exact_mod_cast hr.ne') hden
  let a : Fin (M + 1) ↪ ℂ := ⟨fun i => (i.val : ℂ) * c, by
    intro i j hij
    apply Fin.ext
    exact_mod_cast (mul_right_cancel₀ hc hij)⟩
  have ha (i : Fin (M + 1)) : ‖a i‖ < r := by
    change ‖(i.val : ℂ) * ((r : ℂ) / ((M + 1 : ℕ) : ℂ))‖ < r
    rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_natCast]
    have hi : (i.val : ℝ) < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast i.isLt
    calc
      _ < ((M + 1 : ℕ) : ℝ) * (r / ((M + 1 : ℕ) : ℝ)) := mul_lt_mul_of_pos_right hi (by positivity)
      _ = r := by field_simp
  let H : ℂ × ℂ → ℂ × ℂ := fun p => ((∏ i : Fin (M + 1), (p.1 - a i)) - p.1, 0)
  have hH (p : ℂ × ℂ) : AnalyticAt ℂ H p := by
    have hf (i : Fin (M + 1)) : AnalyticAt ℂ (fun q : ℂ × ℂ => q.1 - a i) p :=
      analyticAt_fst.sub analyticAt_const
    have hp : AnalyticAt ℂ (fun q : ℂ × ℂ => ∏ i : Fin (M + 1), (q.1 - a i)) p := by
      have eqn : (fun q : ℂ × ℂ => ∏ i, (q.1 - a i)) = ∏ i, (fun q : ℂ × ℂ => q.1 - a i) := by funext q; simp
      rw [eqn]
      exact Finset.univ.analyticAt_prod (fun i _ => hf i)
    exact (hp.sub analyticAt_fst).prod analyticAt_const
  have hz : zeros (fun p => (p.1, 0) + H p) r = ⋃ i, slice r (a i) := by
    ext p
    simp only [zeros, slice, Set.mem_ofPred_eq, Set.mem_iUnion]
    have e : (p.1, (0 : ℂ)) + H p = (∏ i : Fin (M + 1), (p.1 - a i), 0) := by
      ext <;> simp [H, add_sub_cancel]
    rw [e]
    simp only [Prod.mk_eq_zero, and_true, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]
    constructor
    · rintro ⟨_, hw, i, hi⟩
      exact ⟨i, hi, hw⟩
    · rintro ⟨i, hi, hw⟩
      exact ⟨hi ▸ ha i, hw, i, hi⟩
  have := hM H hH (M+1) a ha hz
  omega
