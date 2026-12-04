import OMAStatements.S_mo_194392

namespace OMA.P_mo_194392

open OMA.S_mo_194392 MeasureTheory

theorem solution : type_of% @OMA.S_mo_194392.main := by
  intro X Y L P hX hY hP hPL
  have h1d : ∀ f : ℝ → ℝ, Continuous f →
      (∫ s in (0 : ℝ)..L, (f s - center f 0 L) ^ 2) =
        (∫ s in (0 : ℝ)..P, (f s - center f 0 P) ^ 2) +
        (∫ s in P..L, (f s - center f P L) ^ 2) +
        P * (L - P) / L * (center f 0 P - center f P L) ^ 2 := by
    intro f hf
    have hexpand : ∀ a b : ℝ, a ≠ b →
        (∫ s in a..b, (f s - center f a b) ^ 2) =
          (∫ s in a..b, f s ^ 2) - (∫ s in a..b, f s) ^ 2 / (b - a) := by
      intro a b hab
      have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
      have hf2 : IntervalIntegrable (fun s => f s ^ 2) volume a b :=
        (hf.pow 2).intervalIntegrable a b
      have hf1 : IntervalIntegrable f volume a b := hf.intervalIntegrable a b
      have hc : IntervalIntegrable (fun _ : ℝ => center f a b ^ 2) volume a b :=
        intervalIntegrable_const
      have hsub : (∫ s in a..b, (f s - center f a b) ^ 2) =
          ∫ s in a..b, ((f s ^ 2 - (2 * center f a b) * f s) + center f a b ^ 2) := by
        refine intervalIntegral.integral_congr fun s _ => by ring
      rw [hsub, intervalIntegral.integral_add (hf2.sub (hf1.const_mul _)) hc,
        intervalIntegral.integral_sub hf2 (hf1.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      unfold center
      field_simp [hba]
      ring
    have hL0 : (0 : ℝ) ≠ L := by linarith
    have hP0 : (0 : ℝ) ≠ P := by linarith
    have hPLne : P ≠ L := by linarith
    rw [hexpand 0 L hL0, hexpand 0 P hP0, hexpand P L hPLne]
    have hI : (∫ s in (0 : ℝ)..L, f s) = (∫ s in (0 : ℝ)..P, f s) + (∫ s in P..L, f s) :=
      (intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 P)
        (hf.intervalIntegrable P L)).symm
    have hJ : (∫ s in (0 : ℝ)..L, f s ^ 2) =
        (∫ s in (0 : ℝ)..P, f s ^ 2) + (∫ s in P..L, f s ^ 2) :=
      (intervalIntegral.integral_add_adjacent_intervals ((hf.pow 2).intervalIntegrable 0 P)
        ((hf.pow 2).intervalIntegrable P L)).symm
    unfold center
    rw [hI, hJ]
    have hPne : P ≠ 0 := hP.ne'
    have hLne : L ≠ 0 := by linarith
    have hLPne : L - P ≠ 0 := by linarith
    field_simp [hPne, hLne, hLPne]
    ring
  have hsplit_in : ∀ a b : ℝ,
      inertia X Y a b =
        (∫ s in a..b, (X s - center X a b) ^ 2) + (∫ s in a..b, (Y s - center Y a b) ^ 2) := by
    intro a b
    unfold inertia
    exact intervalIntegral.integral_add
      (((hX.sub continuous_const).pow 2).intervalIntegrable a b)
      (((hY.sub continuous_const).pow 2).intervalIntegrable a b)
  rw [hsplit_in 0 L, hsplit_in 0 P, hsplit_in P L, h1d X hX, h1d Y hY]
  ring

end OMA.P_mo_194392

theorem OMA.solution : type_of% @OMA.S_mo_194392.main :=
  OMA.P_mo_194392.solution
