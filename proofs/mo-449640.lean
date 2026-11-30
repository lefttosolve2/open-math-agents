import OMAStatements.S_mo_449640
import Mathlib

open Matrix Set OMA.S_mo_449640

private lemma det_ent {n : ℕ} {F : ℂ → Matrix (Fin n) (Fin n) ℂ} (hF : entireEntries F) :
    Differentiable ℂ (fun z => (F z).det) := by
  simp_rw [Matrix.det_apply']
  exact Differentiable.fun_sum fun σ _ =>
    (differentiable_const _).mul (Differentiable.fun_finsetProd fun i _ => hF (σ i) i)

private lemma unb {H : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (i j : Fin 2) (a : ℝ) (ha : 0 < a)
    (hH : ∀ z, H z i j = Complex.exp (a * z)) : ¬ boundedEntries H := by
  rintro ⟨C, hC⟩
  have hd : Differentiable ℂ (fun z : ℂ => Complex.exp (a * z)) := by fun_prop
  have hb : Bornology.IsBounded (range fun z : ℂ => Complex.exp (a * z)) :=
    isBounded_iff_forall_norm_le.2 ⟨C, by rintro _ ⟨z, rfl⟩; simpa [hH] using hC z i j⟩
  have hn := congrArg norm (hd.apply_eq_apply_of_bounded hb 1 0)
  simp [Complex.norm_exp] at hn
  exact ha.ne' hn

theorem OMA.solution : type_of% @OMA.S_mo_449640.main := by
  refine ⟨fun n F G hF hG ⟨C, hC⟩ => ?_, ?_⟩
  · have hd : Differentiable ℂ (fun z => (F z * G z).det) := by
      simp only [det_mul]; exact (det_ent hF).mul (det_ent hG)
    let K : Set (Matrix (Fin n) (Fin n) ℂ) := {M | ∀ i j, M i j ∈ Metric.closedBall 0 C}
    have hK : IsCompact K := isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_closedBall _ _
    have hc : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ => M.det) := by simp_rw [Matrix.det_apply']; fun_prop
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 (hK.image hc).isBounded
    have hb : Bornology.IsBounded (range fun z => (F z * G z).det) := isBounded_iff_forall_norm_le.2 ⟨B, by
      rintro _ ⟨z, rfl⟩
      simpa [det_mul, det_conjTranspose, norm_mul] using hB _ ⟨F z * (G z)ᴴ, fun i j => by simp [Metric.mem_closedBall, dist_zero_right, hC z i j], rfl⟩⟩
    exact ⟨_, fun z => hd.apply_eq_apply_of_bounded hb z 0⟩
  · let F (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.exp z, 0; 0, Complex.exp (-z)]
    let G (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.exp z; Complex.exp (-z), 0]
    refine ⟨F, G, fun i j => by fin_cases i <;> fin_cases j <;> (simp [F]; fun_prop),
      fun i j => by fin_cases i <;> fin_cases j <;> (simp [G]; fun_prop),
      ⟨1, fun z i j => by fin_cases i <;> fin_cases j <;> simp [F, G, mul_apply, Fin.sum_univ_two, conjTranspose_apply, Complex.norm_exp, ← Real.exp_add]⟩,
      fun z => by simp [F, G, det_fin_two, Complex.exp_ne_zero],
      unb 0 0 1 one_pos (by simp [F]),
      unb 0 1 1 one_pos (by simp [G]),
      unb 0 1 2 two_pos fun z => by simp [F, G, mul_apply, Fin.sum_univ_two, two_mul, Complex.exp_add]⟩
