import OMAStatements.S_mo_359383
open OMA.S_mo_359383
namespace OMAAux_S_mo_359383

theorem main_aux : ∀ Ω : Set Space, IsOpen Ω → Bornology.IsBounded Ω →
    0 < MeasureTheory.volume Ω → MeasureTheory.volume Ω < ⊤ →
    ¬ (∀ u : Space → ℝ, ContDiff ℝ ⊤ u → 0 ≤ energy Ω u)  := by
  intro Ω _ _ h0 htop h
  have hu : ContDiff ℝ ⊤ (fun x : Space => x 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).contDiff
  have h1 := h _ hu
  have e : energy Ω (fun x => x 0) = -(MeasureTheory.volume Ω).toReal := by
    unfold energy
    have key : ∀ x : Space, -(coordDeriv (fun x => x 0) 0 x)^2
        + ∑ i : Fin 3, (coordDeriv (fun x => x 0) i.succ x)^2 = -1 := by
      intro x
      have a : coordDeriv (fun x : Space => x 0) 0 x = 1 := by simp [coordDeriv]
      have b : ∀ i : Fin 3, coordDeriv (fun x : Space => x 0) i.succ x = 0 := by
        intro i
        simp [coordDeriv, Function.update_of_ne (Fin.succ_ne_zero i).symm]
      simp [a, b]
    simp only [key]
    simp [MeasureTheory.measureReal_def]
  have pos : 0 < (MeasureTheory.volume Ω).toReal := ENNReal.toReal_pos h0.ne' htop.ne
  linarith
end OMAAux_S_mo_359383

theorem OMA.solution : type_of% @OMA.S_mo_359383.main := by exact @OMAAux_S_mo_359383.main_aux
