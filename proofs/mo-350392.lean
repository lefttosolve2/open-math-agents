import OMAStatements.S_mo_350392
import Mathlib

/-!
E is complete since it is isometric to l2 through the Hilbert basis. For an orthonormal family,
a series of c n • b n converges iff the squared norms of c n are summable; with
c n = eig n ^ α * inner (b n) u this gives the first test, and for eig n = (π (n + 1)) ^ 2 the
weights eig n ^ (2 α) are π ^ (4 α) times (n + 1) ^ (4 α).
-/

theorem OMA.solution : type_of% @OMA.S_mo_350392.main := by
  intro 𝕜 E _ _ _ b eig h α _ _ u
  have hcomp : CompleteSpace E := b.repr.toIsometryEquiv.completeSpace
  have key := b.orthonormal.orthogonalFamily.summable_iff_norm_sq_summable
    (fun n => ((eig n ^ α : ℝ) : 𝕜) * inner 𝕜 (b n) u)
  simp only [LinearIsometry.toSpanSingleton_apply] at key
  have h2 : (Summable (fun n : ℕ => ((eig n ^ α : ℝ) : 𝕜) • (inner 𝕜 (b n) u • b n)) ↔
      Summable (fun n : ℕ => eig n ^ (2 * α) * ‖inner 𝕜 (b n) u‖ ^ 2)) := by
    have e1 : (fun n : ℕ => ((eig n ^ α : ℝ) : 𝕜) • (inner 𝕜 (b n) u • b n)) =
        fun n => (((eig n ^ α : ℝ) : 𝕜) * inner 𝕜 (b n) u) • b n := by
      funext n
      rw [smul_smul]
    have e2 : (fun n : ℕ => eig n ^ (2 * α) * ‖inner 𝕜 (b n) u‖ ^ 2) =
        fun n => ‖((eig n ^ α : ℝ) : 𝕜) * inner 𝕜 (b n) u‖ ^ 2 := by
      funext n
      have hp : eig n ^ (2 * α) = (eig n ^ α) ^ 2 := by
        rw [mul_comm, Real.rpow_mul (h n)]
        exact Real.rpow_two _
      rw [norm_mul, mul_pow, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (h n) α), hp]
    rw [e1, e2]
    exact key
  have h3 : (∀ n, eig n = (Real.pi * (n + 1 : ℝ)) ^ 2) →
      (Summable (fun n : ℕ => eig n ^ (2 * α) * ‖inner 𝕜 (b n) u‖ ^ 2) ↔
        Summable (fun n : ℕ => (n + 1 : ℝ) ^ (4 * α) * ‖inner 𝕜 (b n) u‖ ^ 2)) := by
    intro heig
    have e : (fun n : ℕ => eig n ^ (2 * α) * ‖inner 𝕜 (b n) u‖ ^ 2) =
        fun n : ℕ => Real.pi ^ (4 * α) * ((n + 1 : ℝ) ^ (4 * α) * ‖inner 𝕜 (b n) u‖ ^ 2) := by
      funext n
      rw [heig n, ← Real.rpow_two (Real.pi * (n + 1 : ℝ)), ← Real.rpow_mul (by positivity),
        show (2 : ℝ) * (2 * α) = 4 * α by ring, Real.mul_rpow Real.pi_pos.le (by positivity),
        mul_assoc]
    rw [e]
    exact summable_mul_left_iff (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  exact ⟨h2, fun heig => h2.trans (h3 heig)⟩
