import OMAStatements.S_mo_311890
import Mathlib

namespace OMA.P311890

lemma hQ (x : ℝ) : HasDerivAt OMA.S_mo_311890.Q (-Real.sinh x / Real.cosh x ^ 2) x := by
  have := (Real.hasDerivAt_cosh x).inv (Real.cosh_pos x).ne'
  exact this

lemma dQ : deriv OMA.S_mo_311890.Q = fun x => -Real.sinh x / (Real.cosh x * Real.cosh x) := by
  funext x; rw [(hQ x).deriv, sq]

lemma hQ2 (x : ℝ) : HasDerivAt (fun x => -Real.sinh x / (Real.cosh x * Real.cosh x))
    ((-Real.cosh x * (Real.cosh x * Real.cosh x) -
      (-Real.sinh x) * (Real.sinh x * Real.cosh x + Real.cosh x * Real.sinh x)) /
      (Real.cosh x * Real.cosh x) ^ 2) x := by
  have h1 : HasDerivAt (fun x => -Real.sinh x) (-Real.cosh x) x := (Real.hasDerivAt_sinh x).neg
  have h2 : HasDerivAt (fun y => Real.cosh y * Real.cosh y)
      (Real.sinh x * Real.cosh x + Real.cosh x * Real.sinh x) x :=
    (Real.hasDerivAt_cosh x).mul (Real.hasDerivAt_cosh x)
  exact h1.div h2 (mul_ne_zero (Real.cosh_pos x).ne' (Real.cosh_pos x).ne')

end OMA.P311890

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_311890.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : OMA.S_mo_311890.Q = fun x => (Real.cosh x)⁻¹ := rfl
    rw [this]
    exact Real.contDiff_cosh.inv (fun x => (Real.cosh_pos x).ne')
  · intro x
    rw [OMA.P311890.dQ, (OMA.P311890.hQ2 x).deriv]
    have hc := (Real.cosh_pos x).ne'
    have hs : Real.sinh x ^ 2 = Real.cosh x ^ 2 - 1 := by
      have := Real.cosh_sq_sub_sinh_sq x; linarith
    simp only [OMA.S_mo_311890.Q]
    field_simp
    ring_nf
    rw [hs]; ring
  · rw [OMA.P311890.dQ]; simp
  · intro x; exact inv_pos.mpr (Real.cosh_pos x)
  · have : OMA.S_mo_311890.Q = fun x => (Real.cosh x)⁻¹ := rfl
    rw [this]
    apply Tendsto.inv_tendsto_atTop
    apply tendsto_atTop_mono (f := fun x => Real.exp x / 2)
    · intro x
      rw [Real.cosh_eq]
      have := Real.exp_pos (-x)
      linarith
    · exact Real.tendsto_exp_atTop.atTop_div_const (by norm_num)
