import OMAStatements.S_mo_358031

namespace D8ExpOrientation
open scoped ContDiff
open OMA.S_mo_358031
abbrev Vec := Fin 1 → ℝ

def v : Vec := fun _ => 1

lemma exp_pos (M : Matrix (Fin 1) (Fin 1) ℝ) : 0 < (NormedSpace.exp M) 0 0 := by
  have hd : M=Matrix.diagonal (fun i => M i i) := by
    ext i j;fin_cases i;fin_cases j;rfl
  rw [hd,Matrix.exp_diagonal]
  simpa only [Matrix.diagonal_apply_eq,Pi.coe_exp,← Real.exp_eq_exp_ℝ] using
    Real.exp_pos (M 0 0)

lemma matrixType_nonneg (f : Vec → Vec) (hf : MatrixType f) : 0 ≤ f v 0 := by
  obtain ⟨n,a,b,_,hf⟩ := hf
  rw [hf v]
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_one,v] using
    (exp_pos (∑ i,b i v • a i)).le

lemma whole : ¬ (∀ (d : ℕ) (φ ψ : (Fin d → ℝ) → (Fin d → ℝ)),
    ContDiff ℝ ∞ φ → ContDiff ℝ ∞ ψ → Function.LeftInverse ψ φ →
    Function.RightInverse ψ φ → φ 0=0 →
    ∀ K : Set (Fin d → ℝ),IsCompact K → ∀ (k : ℕ) (ε : ℝ),0 < ε →
      ∃ f : (Fin d → ℝ) → (Fin d → ℝ),ContDiff ℝ ∞ f ∧ MatrixType f ∧
        ∀ x ∈ K,∀ j ≤ k,‖iteratedFDeriv ℝ j f x-iteratedFDeriv ℝ j φ x‖ < ε) := by
  intro h
  have hneg : ContDiff ℝ ∞ (fun x : Vec => -x) := contDiff_id.neg
  have hinv : Function.LeftInverse (fun x : Vec => -x) (fun x => -x) := fun x => neg_neg x
  obtain ⟨f,_,hf,ha⟩ := h 1 (fun x => -x) (fun x => -x) hneg hneg hinv hinv
    (by simp) {v} isCompact_singleton 0 1 (by norm_num)
  have hz := ha v (Set.mem_singleton v) 0 le_rfl
  have he : ‖f v-(-v)‖ < 1 := by
    simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,← map_sub,
      LinearIsometryEquiv.norm_map] using hz
  have hc := lt_of_le_of_lt (norm_le_pi_norm (f v-(-v)) (0 : Fin 1)) he
  have hc' : |f v 0+1| < 1 := by
    simpa [v,Real.norm_eq_abs] using hc
  have hp := matrixType_nonneg f hf
  have habs := le_abs_self (f v 0+1)
  linarith

end D8ExpOrientation

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358031.main) := D8ExpOrientation.whole
