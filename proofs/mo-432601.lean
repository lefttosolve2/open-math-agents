import OMAStatements.S_mo_432601
import Mathlib

open scoped Topology
open Asymptotics Filter

theorem OMA.solution : type_of% @OMA.S_mo_432601.main := by
  intro n k
  let m : ℕ := k + 1
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ‖x‖ ^ 2
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x => q x ^ m
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x => - (q x ^ m)
  have hmpos : 0 < m := by
    dsimp [m]
    omega
  have hmk : k < 2 * m := by
    dsimp [m]
    omega
  have hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q := by
    change ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ 2)
    exact contDiff_norm_sq ℝ
  have hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := by
    dsimp [f]
    exact hq.pow m
  have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := by
    dsimp [g]
    exact (hq.pow m).neg
  refine ⟨f, g, hf, hg, ?_, ?_, ?_⟩
  · have hdiff : (fun x : EuclideanSpace ℝ (Fin n) => f x - g x)
        = fun x => 2 * ‖x‖ ^ (2 * m) := by
      funext x
      dsimp [f, g, q]
      rw [pow_mul]
      ring
    have hlittle : (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (2 * m))
        =o[𝓝 0] (fun x => ‖x‖ ^ k) := by
      have hd : 0 < 2 * m - k := Nat.sub_pos_of_lt hmk
      have hcont : ContinuousAt
          (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (2 * m - k)) 0 :=
        continuous_norm.continuousAt.pow _
      have hlim : Tendsto
          (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (2 * m - k))
          (𝓝 0) (𝓝 0) := by
        simpa [Nat.ne_of_gt hd] using hcont.tendsto
      rw [isLittleO_iff]
      intro c hc
      have hev : ∀ᶠ x : EuclideanSpace ℝ (Fin n) in 𝓝 0,
          ‖x‖ ^ (2 * m - k) < c := by
        exact hlim.eventually (Iio_mem_nhds hc)
      filter_upwards [hev] with x hx
      simp only [Real.norm_eq_abs, abs_pow, abs_norm]
      calc
        ‖x‖ ^ (2 * m) = ‖x‖ ^ k * ‖x‖ ^ (2 * m - k) := by
          rw [← pow_add, show k + (2 * m - k) = 2 * m by omega]
        _ ≤ ‖x‖ ^ k * c :=
          mul_le_mul_of_nonneg_left hx.le (pow_nonneg (norm_nonneg x) _)
        _ = c * ‖x‖ ^ k := mul_comm _ _
    rw [hdiff]
    simpa using hlittle.const_mul_left 2
  · intro x hx
    have hqpos : 0 < q x := by
      dsimp [q]
      exact pow_pos (norm_pos_iff.mpr hx) 2
    have hf0 : f 0 = 0 := by
      dsimp [f, q]
      simp [hmpos.ne']
    rw [hf0]
    dsimp [f]
    exact pow_pos hqpos m
  · intro x hx
    have hqpos : 0 < q x := by
      dsimp [q]
      exact pow_pos (norm_pos_iff.mpr hx) 2
    have hg0 : g 0 = 0 := by
      dsimp [g, q]
      simp [hmpos.ne']
    rw [hg0]
    dsimp [g]
    have hpow : 0 < q x ^ m := pow_pos hqpos m
    linarith
