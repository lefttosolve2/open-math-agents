import OMAStatements.S_mo_292048
import Mathlib

/-!
Proof of mo-292048. With `c = -2/ε` and `γ = (ε - 4a²)/2`, the function
`G = exp (c y) * (y - x² + 2 a x + γ)` satisfies `G' = 4 a exp (c y) (x - a)²` along solutions
(a Dulac function made into a Lyapunov-type identity). Then `a * G` is monotone and `T`-periodic,
hence constant on `[t, t + T]`, so its derivative `4 a² exp (c y) (x - a)²` vanishes at every `t`.
-/

namespace OMA.P_mo_292048

theorem key (a ε : ℝ) (ha : a ≠ 0) (hε : ε ≠ 0) (x y : ℝ → ℝ) (T : ℝ) (hT : 0 < T)
    (hx : ∀ t, HasDerivAt x (y t - x t ^ 2) t)
    (hy : ∀ t, HasDerivAt y (ε * (a - x t)) t)
    (hper : ∀ t, x (t + T) = x t ∧ y (t + T) = y t) (t : ℝ) : x t = a := by
  set c : ℝ := -2 / ε with hc
  set γ : ℝ := (ε - 4 * a ^ 2) / 2 with hγ
  set F : ℝ → ℝ := fun s => a * (Real.exp (c * y s) * (y s - x s ^ 2 + 2 * a * x s + γ))
    with hF
  set F' : ℝ → ℝ := fun s => 4 * a ^ 2 * Real.exp (c * y s) * (x s - a) ^ 2 with hF'
  have hd : ∀ s, HasDerivAt F (F' s) s := by
    intro s
    have h1 : HasDerivAt (fun s => Real.exp (c * y s))
        (Real.exp (c * y s) * (c * (ε * (a - x s)))) s :=
      HasDerivAt.exp (HasDerivAt.const_mul c (hy s))
    have h2 : HasDerivAt (fun s => y s - x s ^ 2 + 2 * a * x s + γ)
        (ε * (a - x s) - 2 * x s * (y s - x s ^ 2) + 2 * a * (y s - x s ^ 2)) s := by
      have hx2 : HasDerivAt (fun s => x s ^ 2) (2 * x s * (y s - x s ^ 2)) s := by
        have h := HasDerivAt.mul (hx s) (hx s)
        have e : (fun s => x s ^ 2) = x * x := by
          funext s; simp [pow_two]
        rw [e]
        exact h.congr_deriv (by ring)
      exact HasDerivAt.add_const γ (HasDerivAt.add (HasDerivAt.sub (hy s) hx2)
        (HasDerivAt.const_mul (2 * a) (hx s)))
    have h3 := HasDerivAt.const_mul a (HasDerivAt.mul h1 h2)
    refine h3.congr_deriv ?_
    simp only [hF', hc, hγ]
    field_simp
    ring
  have hmono : Monotone F := by
    apply monotone_of_deriv_nonneg (fun s => (hd s).differentiableAt)
    intro s
    rw [(hd s).deriv]
    simp only [hF']
    positivity
  have hFper : F (t + T) = F t := by
    simp only [hF, (hper t).1, (hper t).2]
  -- F is constant on [t, t + T]
  have hconst : ∀ s ∈ Set.Icc t (t + T), F s = F t := by
    intro s hs
    exact le_antisymm (hFper ▸ hmono hs.2) (hmono hs.1)
  have hw : HasDerivWithinAt F 0 (Set.Icc t (t + T)) t := by
    apply (hasDerivWithinAt_const t (Set.Icc t (t + T)) (F t)).congr
    · intro s hs; exact hconst s hs
    · exact hconst t ⟨le_rfl, by linarith⟩
  have huniq : F' t = 0 :=
    UniqueDiffWithinAt.eq_deriv _ ?_ (HasDerivAt.hasDerivWithinAt (hd t)) hw
  · simp only [hF'] at huniq
    have he : 0 < Real.exp (c * y t) := Real.exp_pos _
    have : (x t - a) ^ 2 = 0 := by
      have h4 : 4 * a ^ 2 * Real.exp (c * y t) ≠ 0 := by positivity
      exact (mul_eq_zero.1 huniq).resolve_left h4
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    linarith
  · exact uniqueDiffOn_Icc (by linarith) t ⟨le_rfl, by linarith⟩

end OMA.P_mo_292048

open OMA.P_mo_292048 in
theorem OMA.solution : type_of% @OMA.S_mo_292048.main := by
  intro a ε ha hε x y T hT hx hy hper t
  have hxa : ∀ s, x s = a := key a ε ha hε x y T hT hx hy hper
  refine ⟨hxa t, ?_⟩
  have h0 : HasDerivAt x 0 t := by
    have : x = fun _ => a := funext hxa
    rw [this]; exact hasDerivAt_const t a
  have := (hx t).unique h0
  rw [hxa t] at this
  linarith
