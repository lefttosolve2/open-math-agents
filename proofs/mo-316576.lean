import OMAStatements.S_mo_316576

/-! Proof for AndrewG179's proposed statement in PR #169322.
Source: https://mathoverflow.net/questions/316576
Proof credit: @thomasharvey94 -/

open OMA.S_mo_316576 Matrix Finset Filter Topology

private theorem gram (t : ℝ) :
    (Rx t).transpose * Rx t = 1 ∧ (Rx t).det = 1 ∧
    (Ry t).transpose * Ry t = 1 ∧ (Ry t).det = 1 := by
  have h := Real.sin_sq_add_cos_sq t
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Rx, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith
  · simp [Rx, Matrix.det_fin_three]; nlinarith
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ry, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith
  · simp [Ry, Matrix.det_fin_three]; nlinarith

private theorem pair_zero (a b u v : ℝ) (hb : b ≠ 0)
    (h₁ : a*u-b*v = 0) (h₂ : b*u+a*v = 0) : u=0 ∧ v=0 := by
  have h : a^2+b^2 ≠ 0 := by positivity
  constructor
  · apply (mul_eq_zero.mp (show (a^2+b^2)*u=0 by linear_combination a*h₁ + b*h₂)).resolve_left h
  · apply (mul_eq_zero.mp (show (a^2+b^2)*v=0 by linear_combination a*h₂ - b*h₁)).resolve_left h

private theorem axes (t : ℝ) (ht : 0 < t) (hp : t < Real.pi) :
    (∀ v, (Rx t).mulVec v = v ↔ v 1 = 0 ∧ v 2 = 0) ∧
    (∀ v, (Ry t).mulVec v = v ↔ v 0 = 0 ∧ v 2 = 0) := by
  have hs := (Real.sin_pos_of_pos_of_lt_pi ht hp).ne'
  constructor
  · intro v; constructor
    · intro h
      have e := congrFun h 1
      have f := congrFun h 2
      simp [Rx, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at e f
      exact pair_zero (Real.cos t-1) (Real.sin t) _ _ hs (by linarith) (by linarith)
    · rintro ⟨a,b⟩; funext i; fin_cases i <;> simp [Rx, Matrix.mulVec, dotProduct, Fin.sum_univ_three,a,b]
  · intro v; constructor
    · intro h
      have e := congrFun h 0
      have f := congrFun h 2
      simp [Ry, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at e f
      exact pair_zero (Real.cos t-1) (-Real.sin t) _ _ (neg_ne_zero.mpr hs) (by linarith) (by linarith)
    · rintro ⟨a,b⟩; funext i; fin_cases i <;> simp [Ry, Matrix.mulVec, dotProduct, Fin.sum_univ_three,a,b]

private theorem near_identity {n : ℕ} (p : Fin n → Fin 3 → ℝ) (ε : ℝ) (hp : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝 0, (∀ i j, |Rx t i j - Ry t i j| < ε) ∧
    (∀ i : Fin n, (∑ j, ((Rx t).mulVec (p i) j - p i j)^2) < ε^2 ∧
                  (∑ j, ((Ry t).mulVec (p i) j - p i j)^2) < ε^2) := by
  have cx (i j : Fin 3) : Continuous (fun t => Rx t i j) := by
    fin_cases i <;> fin_cases j <;> simp [Rx] <;> fun_prop
  have cy (i j : Fin 3) : Continuous (fun t => Ry t i j) := by
    fin_cases i <;> fin_cases j <;> simp [Ry] <;> fun_prop
  have zx : Rx 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Rx]
  have zy : Ry 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Ry]
  apply Filter.Eventually.and
  · apply eventually_all.mpr; intro i; apply eventually_all.mpr; intro j
    exact ((cx i j).sub (cy i j)).abs.continuousAt.tendsto.eventually_lt_const (by simpa [zx,zy] using hp)
  · apply eventually_all.mpr; intro i
    have small (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (z : R 0 = 1)
        (c : ∀ j k, Continuous (fun t => R t j k)) :
        ∀ᶠ t in 𝓝 (0:ℝ), (∑ j, ((R t).mulVec (p i) j - p i j)^2) < ε^2 := by
      have hc : Continuous (fun t => ∑ j, ((R t).mulVec (p i) j - p i j)^2) := by
        simp only [Matrix.mulVec, dotProduct]
        fun_prop (disch := assumption)
      exact hc.continuousAt.tendsto.eventually_lt_const (by simpa [z] using sq_pos_of_pos hp)
    exact (small Rx zx cx).and (small Ry zy cy)

theorem OMA.solution : type_of% @OMA.S_mo_316576.main := by
  intro n p ε hε est hu
  have hclose := (near_identity p ε hε).filter_mono (nhdsWithin_le_nhds : 𝓝[>] 0 ≤ 𝓝 (0:ℝ))
  have hpi : ∀ᶠ t : ℝ in 𝓝[>] 0, t < Real.pi :=
    (tendsto_id.eventually_lt_const Real.pi_pos).filter_mono nhdsWithin_le_nhds
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hp,hm,hd⟩ := (Filter.Eventually.and he (Filter.Eventually.and hpi hclose)).exists
  obtain ⟨gx,dx,gy,dy⟩ := gram t
  exact ⟨t,ht,hp,gx,dx,gy,dy,(axes t ht hp).1,(axes t ht hp).2,hm,hd,by
    dsimp only
    specialize hu (fun i => (p i,p i)) t
    rw [Fin.sum_univ_three] at hu
    by_contra! hh
    nlinarith [sq_nonneg (est (fun i => (p i,p i)) t 2)]⟩
