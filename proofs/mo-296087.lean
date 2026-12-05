import OMAStatements.S_mo_296087

namespace OMA.P_mo_296087

open OMA.S_mo_296087
open MeasureTheory

theorem solution : type_of% @OMA.S_mo_296087.main := by
  intro n hn Ω _ μ _ w p hint hsum heq
  let i0 : Fin n := ⟨0, hn⟩
  set c : ℝ := ∫ ω, w i0 ω ∂μ
  have hwi : ∀ i : Fin n, (∫ ω, w i ω ∂μ) = c := fun i => heq i i0
  have hnc : (n : ℝ) * c = 1 := by
    have h1 : (∑ i : Fin n, ∫ ω, w i ω ∂μ) = ∫ ω, ∑ i : Fin n, w i ω ∂μ :=
      (integral_finset_sum Finset.univ fun i _ => hint i).symm
    have h2 : (∫ ω, ∑ i : Fin n, w i ω ∂μ) = 1 := by
      rw [integral_congr_ae hsum, integral_const]
      simp [Measure.real]
    rw [h2] at h1
    simp_rw [hwi] at h1
    simpa [Finset.sum_const, nsmul_eq_mul] using h1
  have hc : c = 1 / (n : ℝ) := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hn0]
    linarith
  have hpint : ∀ i : Fin n, Integrable (fun ω => p i * w i ω) μ := fun i => (hint i).const_mul (p i)
  rw [integral_finset_sum Finset.univ fun i _ => hpint i]
  simp_rw [integral_const_mul, hwi, hc, ← Finset.sum_mul]
  ring

end OMA.P_mo_296087

theorem OMA.solution : type_of% @OMA.S_mo_296087.main :=
  OMA.P_mo_296087.solution
