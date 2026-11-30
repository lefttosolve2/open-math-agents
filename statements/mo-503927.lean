import Mathlib

namespace OMA.S_mo_503927

theorem main :
    ∀ (T C : ℝ), 0 ≤ T → 0 < C →
    ∀ f : ℕ → ℕ → ℝ → ℝ,
      (∀ N n : ℕ, 1 ≤ n → n ≤ N →
        ContinuousOn (f N n) (Set.Icc 0 T) ∧
        Set.MapsTo (f N n) (Set.Icc 0 T) (Set.Icc 0 2) ∧ f N n 0 = 0) →
      (∀ N n : ℕ, 1 ≤ n → n < N → ∀ t ∈ Set.Icc 0 T,
        f N n t ≤ C * n * (∫ u in 0..t, (f N (n + 1) u + f N n u)) +
          C * (n : ℝ)^2 / Real.sqrt (N - n : ℕ) * t) →
      ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Set.Icc 0 T,
        Filter.Tendsto (fun N => f N n t) Filter.atTop (nhds 0) := by sorry

end OMA.S_mo_503927
