import OMAStatements.S_mo_85904
open OMA.S_mo_85904
open scoped BigOperators
namespace OMAAux_S_mo_85904

theorem main_aux : ¬ (∀ (atZero : ℝ), 0 ≤ atZero → atZero ≤ 1 →
      ∀ (f : ℝ × ℝ × ℝ → ℝ) (g : ℝ → ℝ),
        (∃ K, LipschitzWith K f) → (∃ K, LipschitzWith K g) →
        ∀ t₀ y₀ v₀ : ℝ, ∃ (s : Set ℝ) (y : ℝ → ℝ),
          IsOpen s ∧ t₀ ∈ s ∧ y t₀ = y₀ ∧ deriv y t₀ = v₀ ∧
            classicalSolution f g y atZero s) := by
  intro h
  obtain ⟨s, y, hs, h0, hy0, _, hsol⟩ := h 1 zero_le_one le_rfl (fun _ => -1) (fun x => x)
    ⟨0, LipschitzWith.const _⟩ ⟨1, LipschitzWith.id⟩ 0 0 0
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hs 0 h0
  have hd : ∀ t ∈ Metric.ball (0:ℝ) r, HasDerivWithinAt (deriv y)
      ((-1) * heaviside 1 (y t)) (Metric.ball 0 r) t :=
    fun t ht => (hsol t (hball ht)).2.hasDerivWithinAt
  have vals : ∀ x : ℝ, heaviside 1 x = 0 ∧ x < 0 ∨ heaviside 1 x = 1 ∧ 0 ≤ x := by
    intro x
    unfold heaviside
    rcases lt_trichotomy x 0 with hx | hx | hx
    · left; simp [hx]
    · right; simp [hx]
    · right; simp [hx, not_lt.mpr hx.le, hx.le]
  have at0 : heaviside 1 (y 0) = 1 := by
    rw [hy0]; simp [heaviside]
  have all : ∀ t ∈ Metric.ball (0:ℝ) r, heaviside 1 (y t) = 1 := by
    intro t ht
    rcases vals (y t) with ⟨h1, _⟩ | ⟨h1, _⟩
    swap
    · exact h1
    exfalso
    have conv := (convex_ball (0:ℝ) r).ordConnected
    have img := (conv.image_hasDerivWithinAt hd).out
      (Set.mem_image_of_mem _ (Metric.mem_ball_self hr)) (Set.mem_image_of_mem _ ht)
    rw [at0, h1] at img
    have hm : (-(1/2) : ℝ) ∈ Set.Icc ((-1:ℝ) * 1) ((-1) * 0) := by
      constructor <;> norm_num
    obtain ⟨u, _, hu⟩ := img hm
    change (-1) * heaviside 1 (y u) = -(1/2) at hu
    rcases vals (y u) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h2] at hu <;> norm_num at hu
  have nonneg : ∀ t ∈ Metric.ball (0:ℝ) r, 0 ≤ y t := by
    intro t ht
    rcases vals (y t) with ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [all t ht] at h1; exact absurd h1 one_ne_zero
    · exact h2
  have hmin : IsLocalMin y 0 := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with t ht
    rw [hy0]; exact nonneg t ht
  have dz : ∀ t ∈ Metric.ball (0:ℝ) r, HasDerivAt (deriv y) (-1) t := by
    intro t ht
    have := (hsol t (hball ht)).2
    rw [all t ht, mul_one] at this
    exact this
  have anti : StrictAntiOn (deriv y) (Metric.ball 0 r) := by
    refine strictAntiOn_of_deriv_neg (convex_ball _ _)
      (fun t ht => (dz t ht).continuousAt.continuousWithinAt) (fun t ht => ?_)
    rw [Metric.isOpen_ball.interior_eq] at ht
    rw [(dz t ht).deriv]; norm_num
  have d0 : deriv y 0 = 0 := hmin.deriv_eq_zero
  have h2 : r/2 ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith
  have yneg : StrictAntiOn y (Set.Icc 0 (r/2)) := by
    have sub : Set.Icc 0 (r/2) ⊆ Metric.ball (0:ℝ) r := by
      intro t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      linarith [ht.2]
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t ht => (hsol t (hball (sub ht))).1.continuousAt.continuousWithinAt) (fun t ht => ?_)
    rw [interior_Icc] at ht
    have := anti (Metric.mem_ball_self hr) (sub ⟨ht.1.le, ht.2.le⟩) ht.1
    rwa [d0] at this
  have := yneg ⟨le_rfl, (half_pos hr).le⟩ ⟨(half_pos hr).le, le_rfl⟩ (half_pos hr)
  rw [hy0] at this
  exact absurd (nonneg _ h2) (not_le.mpr this)
end OMAAux_S_mo_85904

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_85904.main) := by exact @OMAAux_S_mo_85904.main_aux
