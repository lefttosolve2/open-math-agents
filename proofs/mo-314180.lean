import OMAStatements.S_mo_314180
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_314180.main := by
  rintro ⟨f, hf, hagree⟩
  let a (n : ℕ) : ℝ := (n : ℝ) + 1
  have ha : Tendsto a atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp [a]; linarith)
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hs : Tendsto (fun n => (a n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ha
  have he : ∀ n, a n ≤ f ((a n)⁻¹) := by
    intro n
    have h := hagree ((n : ℤ) + 1) 1 (by omega) isCoprime_one_right
    have h' : f ((a n)⁻¹) = Real.sqrt ((a n)^2 + 1) := by
      simpa [a, one_div] using h
    rw [h']
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    linarith
  have hf' : Tendsto (fun n => f ((a n)⁻¹)) atTop (𝓝 (f 0)) :=
    hf.continuousAt.tendsto.comp hs
  have htop : Tendsto (fun n => f ((a n)⁻¹)) atTop atTop :=
    tendsto_atTop_mono he ha
  exact not_tendsto_atTop_of_tendsto_nhds hf' htop
