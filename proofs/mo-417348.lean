import OMAStatements.S_mo_417348
open OMA.S_mo_417348
open MeasureTheory
namespace OMAAux_S_mo_417348
open MeasureTheory
theorem main_aux : ¬ (∀ (k : Space → Space → ℝ) (v : Space → Space), (∀ x t, 0 < k x t) →
      ∃ F : (Space → ℝ) → (Space → ℝ), ∀ f : Space → ℝ,
        ContDiff ℝ ⊤ f → (∀ x, 0 < f x) →
        (∀ x, Integrable (fun t => k x t * f (x - t))) →
        (∀ x, Integrable (fun t => k x t * direction v f (x - t))) →
        F (transform k f) = transform k (direction v f)) := by
  intro h
  let φ : Space → ℝ := fun y => ∏ i : Fin 3, Real.exp (-(y i)^2)
  let k : Space → Space → ℝ := fun x t => φ (x - t)
  let v : Space → Space := fun _ => Pi.single 0 1
  have hφpos : ∀ y, 0 < φ y := fun y => Finset.prod_pos (fun i _ => Real.exp_pos _)
  obtain ⟨F, hF⟩ := h k v (fun x t => hφpos _)
  have hφint : Integrable φ := by
    refine Integrable.fintype_prod (fun _ : Fin 3 => (?_ : Integrable (fun s : ℝ => Real.exp (-s^2))))
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  let ψ : Space → ℝ := fun y => φ y * Real.exp (y 0)
  have hψint : Integrable ψ := by
    have : ψ = fun y : Space => ∏ i : Fin 3, Real.exp (-(y i)^2 + (if i = 0 then y i else 0)) := by
      funext y
      simp only [ψ, φ, Fin.prod_univ_three, Real.exp_add]
      simp
      ring
    rw [this]
    refine Integrable.fintype_prod
      (f := fun (i : Fin 3) (s : ℝ) => Real.exp (-s^2 + (if i = 0 then s else 0))) (fun i => ?_)
    have hg : Integrable (fun s : ℝ => Real.exp (1/2) * Real.exp (-(1/2) * s^2)) :=
      (integrable_exp_neg_mul_sq (b := 1/2) (by norm_num)).const_mul _
    refine Integrable.mono' hg (by split_ifs <;> fun_prop) (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    apply Real.exp_le_exp.2
    split_ifs
    · nlinarith [sq_nonneg (s-1)]
    · nlinarith [sq_nonneg s]
  set A := ∫ y, φ y with hA
  set Bc := ∫ y, ψ y with hB
  have hpos : ∀ g : Space → ℝ, Integrable g → (∀ y, 0 < g y) → 0 < ∫ y, g y := by
    intro g hg hg0
    rw [integral_pos_iff_support_of_nonneg (fun y => (hg0 y).le) hg]
    have : Function.support g = Set.univ := by
      ext y; simp [(hg0 y).ne']
    rw [this]
    exact isOpen_univ.measure_pos volume Set.univ_nonempty
  have hA0 : 0 < A := hpos φ hφint hφpos
  have hB0 : 0 < Bc := hpos ψ hψint (fun y => mul_pos (hφpos y) (Real.exp_pos _))
  let c := A / Bc
  have hc : 0 < c := div_pos hA0 hB0
  let f1 : Space → ℝ := fun _ => 1
  let f2 : Space → ℝ := fun y => c * Real.exp (y 0)
  have shift : ∀ g : Space → ℝ, ∀ x : Space,
      (fun t => k x t * g (x - t)) = fun t => (fun y => φ y * g y) (x - t) := fun g x => rfl
  have tr : ∀ g : Space → ℝ, ∀ x, transform k g x = ∫ y, φ y * g y := by
    intro g x
    unfold transform
    rw [shift]
    exact integral_sub_left_eq_self (fun y => φ y * g y) volume x
  have ig : ∀ g : Space → ℝ, Integrable (fun y => φ y * g y) → ∀ x,
      Integrable (fun t => k x t * g (x - t)) := by
    intro g hg x
    rw [shift]
    exact hg.comp_sub_left x
  have d1 : direction v f1 = fun _ => 0 := by
    funext x
    simp [direction, f1]
  have d2 : direction v f2 = f2 := by
    funext x
    unfold direction
    have e : (fun s : ℝ => f2 (x + s • v x)) = fun s => c * Real.exp (x 0 + s) := by
      funext s
      simp [f2, v]
    rw [e]
    have : HasDerivAt (fun s : ℝ => c * Real.exp (x 0 + s)) (c * Real.exp (x 0)) 0 := by
      simpa using (((hasDerivAt_id (0:ℝ)).const_add (x 0)).exp).const_mul c
    exact this.deriv
  have i1 : Integrable (fun y => φ y * f1 y) := by
    simpa [f1] using hφint
  have i2 : Integrable (fun y => φ y * f2 y) := by
    have : (fun y => φ y * f2 y) = fun y => c * ψ y := by
      funext y; simp only [f2, ψ]; ring
    rw [this]
    exact hψint.const_mul c
  have v2 : ∫ y, φ y * f2 y = A := by
    have : (fun y => φ y * f2 y) = fun y => c * ψ y := by
      funext y; simp only [f2, ψ]; ring
    rw [this, integral_const_mul, ← hB]
    exact div_mul_cancel₀ A hB0.ne'
  have v1 : ∫ y, φ y * f1 y = A := by
    simp [f1, hA]
  have e1 := hF f1 contDiff_const (fun _ => one_pos) (ig f1 i1) (by
    intro x
    rw [d1]
    simp)
  have hf2 : ContDiff ℝ ⊤ f2 := by
    exact contDiff_const.mul (contDiff_apply ℝ ℝ (0 : Fin 3)).exp
  have e2 := hF f2 hf2 (fun x => mul_pos hc (Real.exp_pos _)) (ig f2 i2) (by
    rw [d2]
    exact ig f2 i2)
  have t1 : transform k f1 = fun _ => A := funext fun x => (tr f1 x).trans v1
  have t2 : transform k f2 = fun _ => A := funext fun x => (tr f2 x).trans v2
  rw [d1, t1] at e1
  rw [d2, t2] at e2
  have := congrFun (e1.symm.trans e2) 0
  simp [transform] at this
  exact hA0.ne this
end OMAAux_S_mo_417348

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417348.main) := by exact @OMAAux_S_mo_417348.main_aux
