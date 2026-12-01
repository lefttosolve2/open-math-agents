import OMAStatements.S_mo_244449

-- Problem: Conditions for convergence to non-isolated fixed points
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_244449.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Filter OMA.S_mo_244449
open scoped Topology

namespace MO244449

def field (p : Space) : Space := (p.2.2.1, -p.2.1, 0, 0)
def energy (p : Space) : ℝ := p.2.1 ^ 2
def fixed (a : ℝ) : Space := (a, 0, 0, 0)
noncomputable def x (t : ℝ) : Space := (t, Real.exp (-t), 1, 0)
def y (t : ℝ) : Space := (t, 0, 1, 0)

theorem fixed_field (a : ℝ) : field (fixed a) = 0 := by
  simp [field, fixed, Prod.ext_iff]

theorem fixed_near (a ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℝ, b ≠ a ∧ dist (fixed b) (fixed a) < ε := by
  refine ⟨a + ε / 2, by linarith, ?_⟩
  have hd : a + ε / 2 - a = ε / 2 := by ring
  calc
    dist (fixed (a + ε / 2)) (fixed a) = dist (a + ε / 2) a := by
      change max (dist (a + ε / 2) a) (dist ((0, 0, 0) : ℝ × ℝ × ℝ) (0, 0, 0)) =
        dist (a + ε / 2) a
      rw [dist_self, max_eq_left dist_nonneg]
    _ = ε / 2 := by rw [Real.dist_eq, hd, abs_of_pos (half_pos hε)]
    _ < ε := half_lt_self hε

theorem energy_nonneg (p : Space) : 0 ≤ energy p := sq_nonneg _

theorem energy_step (p : Space) (h : ℝ) (h₀ : 0 ≤ h) (h₁ : h ≤ 1) :
    energy (p + h • field p) ≤ energy p := by
  change (p.2.1 + h * (-p.2.1)) ^ 2 ≤ p.2.1 ^ 2
  have hdiff : 0 ≤ h * (2 - h) * p.2.1 ^ 2 :=
    mul_nonneg (mul_nonneg h₀ (by linarith)) (sq_nonneg _)
  nlinarith only [hdiff]

theorem orbit_x_deriv (t : ℝ) : HasDerivAt x (field (x t)) t := by
  have he : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-t)) t := by
    simpa using ((hasDerivAt_id t).neg.exp)
  have hc := (hasDerivAt_const t (1 : ℝ)).prodMk (hasDerivAt_const t (0 : ℝ))
  exact (hasDerivAt_id t).prodMk (he.prodMk hc)

theorem orbit_y_deriv (t : ℝ) : HasDerivAt y (field (y t)) t := by
  have hc := (hasDerivAt_const t (1 : ℝ)).prodMk (hasDerivAt_const t (0 : ℝ))
  change HasDerivAt (fun z : ℝ => (z, (0 : ℝ), (1 : ℝ), (0 : ℝ)))
    ((1 : ℝ), -(0 : ℝ), (0 : ℝ), (0 : ℝ)) t
  rw [neg_zero]
  exact (hasDerivAt_id t).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk hc)

theorem energy_y (t : ℝ) : energy (y t) = 0 := by simp [energy, y]

theorem energy_x_pos (t : ℝ) : 0 < energy (x t) :=
  pow_pos (Real.exp_pos _) _

theorem orbit_distance_limit :
    Tendsto (fun t : ℝ => dist (x t) (y t)) atTop (𝓝 0) := by
  have hd (t : ℝ) : dist (x t) (y t) = Real.exp (-t) := by
    simp [x, y, Prod.dist_eq, abs_of_pos (Real.exp_pos _),
      max_eq_left (Real.exp_pos _).le, max_eq_right (Real.exp_pos _).le]
  simpa only [hd] using Real.tendsto_exp_neg_atTop_nhds_zero

theorem orbit_x_no_limit : ¬ ∃ p : Space, Tendsto x atTop (𝓝 p) := by
  rintro ⟨p, hp⟩
  have ht : Tendsto (fun t : ℝ => t) atTop (𝓝 p.1) :=
    (continuous_fst.tendsto p).comp hp
  have hlt : ∀ᶠ t : ℝ in atTop, t < p.1 + 1 :=
    (tendsto_order.1 ht).2 _ (by linarith)
  obtain ⟨t, h₁, h₂⟩ := (hlt.and (eventually_ge_atTop (p.1 + 1))).exists
  exact (not_lt_of_ge h₂) h₁

theorem orbit_y_moves : ∃ s t : ℝ, y s ≠ y t := by
  refine ⟨0, 1, fun h => ?_⟩
  exact zero_ne_one (congrArg Prod.fst h : (0 : ℝ) = 1)

end MO244449

open MO244449 in
theorem OMA.solution : type_of% @OMA.S_mo_244449.main := by
  exact ⟨field, energy, x, y, fixed, fixed_field, fixed_near, energy_nonneg,
    energy_step, orbit_x_deriv, orbit_y_deriv, energy_y, energy_x_pos,
    orbit_distance_limit, orbit_x_no_limit, orbit_y_moves⟩
