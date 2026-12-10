import OMAStatements.S_mo_258767
import Mathlib

open OMA.S_mo_258767
open MvPolynomial

private noncomputable def v : Space 2 := EuclideanSpace.single 0 1
private theorem unit_v : ‖v‖ = 1 := by simp [v, PiLp.norm_single]

private noncomputable def g : MvPolynomial (Fin 2) ℂ :=
  X 1 + X 0 ^ 2

private theorem gconst : g.coeff 0 = 0 := by
  norm_num [g, coeff_X, coeff_X_pow, Finsupp.single_eq_zero]

private theorem gorder : orderAtZero g = 1 := by
  unfold orderAtZero
  have hmem : 1 ∈ {k | ∃ m ∈ g.support, Finsupp.degree m = k} := by
    refine ⟨Finsupp.single (1 : Fin 2) 1, mem_support_iff.mpr ?_, by simp⟩
    have hne : (Finsupp.single (0 : Fin 2) (2 : ℕ)) ≠ Finsupp.single 1 1 := by
      intro h
      have he := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
      simp at he
    norm_num [g, coeff_X, coeff_X_pow, hne, Ne.symm hne]
  refine le_antisymm (Nat.sInf_le hmem) ?_
  · apply le_csInf ⟨1, hmem⟩
    rintro _ ⟨m, hm, rfl⟩
    have hne : m ≠ 0 := by
      rintro rfl
      exact (mem_support_iff.mp hm) gconst
    exact Nat.pos_of_ne_zero (fun hz => hne ((Finsupp.degree_eq_zero_iff m).mp hz))

private theorem restriction {r : ℝ} (z : Disk ℂ r) :
    eval (fun i => (point unit_v z).val i) g = z.val ^ 2 := by
  simp [g, point, v, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply]

private theorem square_circle (t : ℝ) : circle t ^ 2 = circle (2 * t) := by
  unfold circle
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258767.main) := by
  intro h
  have hnorm (z : Disk (Space 2) 1) :
      ‖((Homeomorph.refl (Disk (Space 2) 1)) z).val‖ = ‖z.val‖ := rfl
  have hzero (z : Disk ℂ 1) :
      eval (fun i => (point unit_v z).val i) g = 0 ∨
      eval (fun i => ((Homeomorph.refl (Disk (Space 2) 1))
        (point unit_v z)).val i) g = 0 → z.val = 0 := by
    change (_ = 0 ∨ eval (fun i => (point unit_v z).val i) g = 0) → _
    rw [restriction, or_self, pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)]
    exact id
  have hlift (t : ℝ) :
      phase (eval (fun i => ((Homeomorph.refl (Disk (Space 2) 1))
        (point unit_v (onBoundary zero_lt_one t))).val i) g) = circle (2 * t) := by
    change phase (eval (fun i => (point unit_v (onBoundary zero_lt_one t)).val i) g) = _
    rw [restriction]
    have he : (onBoundary zero_lt_one t).val = circle t := by simp [onBoundary]
    rw [he]
    have hn : ‖circle t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    rw [phase, norm_pow, hn]
    simpa using square_circle t
  have hx := h 2 1 zero_lt_one v unit_v (Homeomorph.refl _) g hnorm gconst hzero
    (fun t => 2 * t) (by fun_prop) (fun t _ => hlift t) 2 (by norm_num)
  norm_num [gorder] at hx
