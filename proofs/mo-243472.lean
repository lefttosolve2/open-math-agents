import OMAStatements.S_mo_243472
open OMA.S_mo_243472
open Filter Asymptotics
namespace OMAAux_S_mo_243472
open Filter
theorem main_aux : ¬ (∀ (n m : ℕ) (A P : Mat n m) (U : Mat n n) (D : Mat n m) (V : Mat m m),
  IsSVD A U D V → ∃ (u : ℝ → Mat n n) (d : ℝ → Mat n m) (v : ℝ → Mat m m),
  u 0 = U ∧ d 0 = D ∧ v 0 = V ∧ (∀ᶠ t in nhds 0, IsSVD (A + t • P) (u t) (d t) (v t)) ∧
  (∀ i j, TaylorTwo (fun t => u t i j)) ∧ (∀ i j, TaylorTwo (fun t => d t i j)) ∧
  (∀ i j, TaylorTwo (fun t => v t i j))) := by
  intro h
  have h0 : IsSVD (0 : Mat 1 1) 1 0 1 := by
    refine ⟨by simp, by simp, by simp, by simp, by simp⟩
  obtain ⟨u, d, v, -, hd0, -, hev, -, hd, -⟩ := h 1 1 0 1 1 0 1 h0
  obtain ⟨a, b, ha, -⟩ := hd 0 0
  have habs : (fun t => d t 0 0) =ᶠ[nhds 0] fun t => |t| := by
    filter_upwards [hev] with t ht
    obtain ⟨hu, hv, -, hnn, he⟩ := ht
    have hu' : u t 0 0 * u t 0 0 = 1 := by
      have := congrFun (congrFun hu 0) 0
      simpa [Matrix.mul_apply] using this
    have hv' : v t 0 0 * v t 0 0 = 1 := by
      have := congrFun (congrFun hv 0) 0
      simpa [Matrix.mul_apply] using this
    have he' : t = u t 0 0 * d t 0 0 * v t 0 0 := by
      have := congrFun (congrFun he 0) 0
      simpa [Matrix.mul_apply] using this
    have hsq : t^2 = (d t 0 0)^2 := by
      calc t^2 = (u t 0 0 * d t 0 0 * v t 0 0)^2 := by rw [← he']
        _ = (u t 0 0 * u t 0 0) * (d t 0 0)^2 * (v t 0 0 * v t 0 0) := by ring
        _ = (d t 0 0)^2 := by rw [hu', hv', one_mul, mul_one]
    have := (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq
    rw [this, abs_of_nonneg (hnn 0 0)]
  exact not_differentiableAt_abs_zero (ha.congr_of_eventuallyEq habs.symm).differentiableAt
end OMAAux_S_mo_243472

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243472.main) := by exact @OMAAux_S_mo_243472.main_aux
