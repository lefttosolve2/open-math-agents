import OMAStatements.S_mo_492040

open OMA.S_mo_492040

namespace OMA.Mo492040

def objective (x : ℝ) : ℝ := (x - 2)^2

def constraint (x : ℝ) : ℝ := -(x^2 * ((x - 3)^2 + 1))

lemma constraint_zero (x : ℝ) : constraint x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    by_contra hn
    have hp : 0 < x^2 := sq_pos_of_ne_zero hn
    have hq : 0 < (x - 3)^2 + 1 := by positivity
    have hr := mul_pos hp hq
    unfold constraint at hx
    linarith
  · rintro rfl
    norm_num [constraint]

lemma loss_derivative (w x : ℝ) :
    HasDerivAt (loss objective constraint w)
      (-w * -(2 * x * ((x - 3)^2 + 1) + x^2 * (2 * (x - 3))) -
        2 * (x - 2)) x := by
  have h₂ : HasDerivAt (fun y : ℝ => y - 2) 1 x :=
    (hasDerivAt_id x).sub_const 2
  have h₃ : HasDerivAt (fun y : ℝ => y - 3) 1 x :=
    (hasDerivAt_id x).sub_const 3
  have hf : HasDerivAt objective (2 * (x - 2)) x := by
    change HasDerivAt ((fun y : ℝ => y - 2)^2) (2 * (x - 2)) x
    simpa using h₂.pow 2
  have hg₁ : HasDerivAt (fun y : ℝ => y^2) (2 * x) x := by
    change HasDerivAt ((id : ℝ → ℝ)^2) (2 * x) x
    simpa using (hasDerivAt_id x).pow 2
  have hg₂ : HasDerivAt (fun y : ℝ => (y - 3)^2 + 1) (2 * (x - 3)) x := by
    simpa using (h₃.pow 2).add_const 1
  have hg : HasDerivAt constraint
      (-(2 * x * ((x - 3)^2 + 1) + x^2 * (2 * (x - 3)))) x := by
    change HasDerivAt (-((fun y : ℝ => y^2) * fun y : ℝ => (y - 3)^2 + 1)) _ x
    simpa [add_comm] using (hg₁.mul hg₂).neg
  exact (hg.const_mul (-w)).sub hf

end OMA.Mo492040

open OMA.Mo492040

theorem OMA.solution : type_of% @OMA.S_mo_492040.main := by
  refine ⟨objective, constraint, 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold objective
    fun_prop
  · unfold constraint
    fun_prop
  · intro x
    exact sq_nonneg (x - 2)
  · intro x
    unfold constraint
    have h : 0 ≤ x^2 * ((x - 3)^2 + 1) := by positivity
    linarith
  · refine ⟨0, (constraint_zero 0).2 rfl, ?_⟩
    intro y hy
    rw [(constraint_zero y).1 hy]
  · intro w hw z hz hmin
    have heq := (constraint_zero z).1 hz
    subst z
    have hz' := hmin.deriv_eq_zero
    have hd := (loss_derivative w 0).deriv
    norm_num at hd
    linarith
  · intro w η x hw hη hstart hstep
    have hx : ∀ k, x k = 2 := by
      intro k
      induction k with
      | zero => exact hstart
      | succ k ih =>
        rw [hstep k, ih]
        have hd := (loss_derivative (w k) 2).deriv
        norm_num at hd
        rw [hd]
        ring
    rintro ⟨z, hz, ht⟩
    have hconst : x = fun _ => 2 := funext hx
    rw [hconst] at ht
    have htwo : Filter.Tendsto (fun _ : ℕ => (2 : ℝ)) Filter.atTop (nhds 2) :=
      tendsto_const_nhds
    have heq : z = 2 := tendsto_nhds_unique ht htwo
    have hzero := (constraint_zero z).1 hz
    linarith
