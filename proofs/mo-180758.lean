import OMAStatements.S_mo_180758
import Mathlib

-- Problem: positivity of x† M x on the moment curve (MathOverflow 180758)
-- (1) n = 2: Form M (c • x) = |c|² Form M x, and (z, z²) = z • (1, z); every vector with nonzero
-- first entry is a multiple of some (1, w); the remaining cases follow by continuity, since
-- {w ≠ 0} is dense in ℂ. (2) n = 3: M = [[0,0,-1],[0,2,0],[-1,0,0]] has form 4 (Im z)² |z|² on
-- (z, z², z³), but form -2 at (1, 0, 1).

namespace OMA.P180758

open OMA.S_mo_180758

theorem form_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (x : Fin n → ℂ) :
    Form M (c • x) = Complex.normSq c * Form M x := by
  unfold Form
  rw [Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct, smul_smul]
  rw [smul_eq_mul, show c * star c = (Complex.normSq c : ℂ) from
    Complex.mul_conj c, Complex.re_ofReal_mul]

theorem form2_cont (M : Matrix (Fin 2) (Fin 2) ℂ) (f : ℂ → Fin 2 → ℂ) (hf : Continuous f) :
    Continuous fun w => Form M (f w) := by
  unfold Form
  apply Complex.continuous_re.comp
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have h0 : Continuous fun w => f w 0 := (continuous_apply 0).comp hf
  have h1 : Continuous fun w => f w 1 := (continuous_apply 1).comp hf
  fun_prop

theorem dense_ext (F : ℂ → ℝ) (hF : Continuous F) (h : ∀ w, w ≠ 0 → 0 ≤ F w) : 0 ≤ F 0 := by
  have hc : IsClosed {w : ℂ | 0 ≤ F w} := isClosed_le continuous_const hF
  have hsub : ({0}ᶜ : Set ℂ) ⊆ {w : ℂ | 0 ≤ F w} := fun w hw => h w hw
  have := hc.closure_subset_iff.2 hsub
  rw [(dense_compl_singleton (0 : ℂ)).closure_eq] at this
  exact this (Set.mem_univ 0)

def M3 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, -1; 0, 2, 0; -1, 0, 0]

end OMA.P180758

open OMA.S_mo_180758 OMA.P180758 in
theorem OMA.solution : type_of% @OMA.S_mo_180758.main := by
  refine ⟨fun M _ => ⟨fun hc => ?_, fun ha z => ha _⟩, ⟨M3, ?_, ?_, ?_⟩⟩
  · -- g w = Form M ![1, w] is nonnegative everywhere
    have hg' : ∀ w : ℂ, w ≠ 0 → 0 ≤ Form M ![1, w] := by
      intro w hw
      have h := hc w
      have e : (fun i : Fin 2 => w ^ ((i : ℕ) + 1)) = w • ![1, w] := by
        funext i; fin_cases i <;> simp [pow_succ]
      rw [e, form_smul] at h
      have hpos : 0 < Complex.normSq w := Complex.normSq_pos.2 hw
      exact nonneg_of_mul_nonneg_right (by linarith) hpos
    have hg : ∀ w : ℂ, 0 ≤ Form M ![1, w] := by
      intro w
      by_cases hw : w = 0
      · subst hw
        exact dense_ext (fun w => Form M ![1, w])
          (form2_cont M _ (by fun_prop)) hg'
      · exact hg' w hw
    have hnz : ∀ u v : ℂ, u ≠ 0 → 0 ≤ Form M ![u, v] := by
      intro u v hu
      have e : (![u, v] : Fin 2 → ℂ) = u • ![1, v / u] := by
        funext i; fin_cases i <;> simp [mul_div_cancel₀ v hu]
      rw [e, form_smul]
      exact mul_nonneg (Complex.normSq_nonneg u) (hg _)
    intro x
    have ex : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
    rw [ex]
    by_cases h0 : x 0 = 0
    · rw [h0]
      exact dense_ext (fun u => Form M ![u, x 1]) (form2_cont M _ (by fun_prop))
        (fun u hu => hnz u (x 1) hu)
    · exact hnz _ _ h0
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [M3, Matrix.conjTranspose_apply]
  · intro z
    obtain ⟨a, b⟩ := z
    simp only [Form, M3, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    simp [Matrix.vecHead, Matrix.vecTail, pow_succ, Complex.mul_re, Complex.mul_im]
    nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg (sq_nonneg b) (sq_nonneg a),
      mul_nonneg (sq_nonneg b) (sq_nonneg b)]
  · intro h
    have := h ![1, 0, 1]
    simp [Form, M3, dotProduct, Matrix.mulVec, Fin.sum_univ_succ] at this
    norm_num at this
