import OMAStatements.S_mo_394331
import Mathlib
open Set Metric MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394331.main) := by
  intro H
  let E := EuclideanSpace ℝ (Fin 1)
  let a : E := EuclideanSpace.single 0 1
  have ha : ‖a‖ = 1 := (EuclideanSpace.norm_single (0 : Fin 1) (1 : ℝ)).trans norm_one
  let Ω : Set E := {0}ᶜ
  let U := ball a 1
  have hsub : U ⊆ Ω := by
    intro x hx h0
    change x = 0 at h0
    subst x
    change dist 0 a < 1 at hx
    simpa [dist_zero_left, ha] using hx
  have hz : volume Ωᶜ = 0 := by simp [Ω]
  obtain ⟨d, hd⟩ := H 1 1 (by norm_num) Ω U 0 isClosed_singleton.isOpen_compl isOpen_ball (nonempty_ball.mpr (by norm_num)) hsub (fun x hx => by
    unfold IntegrableOn
    rw [Measure.restrict_zero_set hz]
    simp) (fun x hx => setIntegral_measure_zero _ hz)
  have hf : frontier Ω = {0} := by
    rw [show Ω = ({0} : Set E)ᶜ from rfl, frontier_compl, frontier, isClosed_singleton.closure_eq, interior_singleton]
    simp
  have hu : frontier U = sphere a 1 := frontier_ball a one_ne_zero
  have h1 := hd 0 (by rw [hu, mem_sphere, dist_zero_left, ha])
  have h2 := hd (a+a) (by rw [hu, mem_sphere, dist_eq_norm]; simpa using ha)
  rw [hf, infDist_singleton, dist_self] at h1
  rw [hf, infDist_singleton, dist_zero_right, ← h1, norm_eq_zero] at h2
  have hh : a = 0 := by simpa using (show (2:ℝ) • a = 0 by simpa [two_smul] using h2)
  simp [hh] at ha