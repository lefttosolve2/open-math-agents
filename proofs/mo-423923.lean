import OMAStatements.S_mo_423923

open OMA.S_mo_423923
open scoped ContDiff

lemma oma423923_bd_const (a : ℝ) : BD (fun _ : ℝ × ℝ => a) := by
  intro n
  cases n with
  | zero =>
      refine ⟨‖a‖, ?_⟩
      intro p
      simp
  | succ n =>
      refine ⟨0, ?_⟩
      intro p
      simp only [norm_le_zero_iff]
      apply ContinuousMultilinearMap.ext
      intro m
      rw [iteratedFDeriv_succ_apply_right]
      simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423923.main) := by
  intro h
  let b : ℝ × ℝ → ℝ := fun _ => 0
  let σ : ℝ × ℝ → ℝ := fun _ => 1
  let u : ℝ × ℝ → ℝ := fun p => p.2
  let v : ℝ × ℝ → ℝ := fun p => p.2 ^ 2 + p.1
  have hb : ContDiff ℝ ∞ b := contDiff_const
  have hσ : ContDiff ℝ ∞ σ := contDiff_const
  have hu : ContDiff ℝ ∞ u := contDiff_snd
  have hv : ContDiff ℝ ∞ v := (contDiff_snd.pow 2).add contDiff_fst
  have hvt (t x : ℝ) : dt v t x = 1 := by
    exact ((hasDerivAt_id t).const_add (x ^ 2)).deriv
  have hvx (t x : ℝ) : dx v t x = 2 * x := by
    change deriv (fun y : ℝ => y ^ 2 + t) x = 2 * x
    convert (((hasDerivAt_id x).pow 2).add_const t).deriv using 1 <;> simp <;> ring
  have hvxx (t x : ℝ) : dx (fun p => dx v p.1 p.2) t x = 2 := by
    change deriv (fun y : ℝ => dx v t y) x = 2
    simp only [hvx]
    simpa using ((hasDerivAt_id x).const_mul 2).deriv
  have hux (t x : ℝ) : dx (fun p => σ p ^ 2 * u p) t x = 1 := by
    simp [dx, σ, u]
  have hforward (t x : ℝ) :
      dt u t x + dx (fun p => b p * u p) t x -
        dx (fun p => dx (fun q => σ q ^ 2 * u q) p.1 p.2) t x / 2 = 0 := by
    simp only [hux]
    simp [dt, dx, u, b]
  have hbackward (t x : ℝ) :
      dt v t x - b (t, x) * dx v t x -
        σ (t, x) ^ 2 / 2 * dx (fun p => dx v p.1 p.2) t x = 0 := by
    rw [hvt, hvxx]
    norm_num [b, σ]
  have hgoal := h b σ u v (fun x => x) (fun x => x ^ 2)
    hb hσ (oma423923_bd_const 0) (oma423923_bd_const 1)
    ⟨1, by norm_num, fun _ => le_rfl⟩ hu hv
    (fun _ => rfl) (fun x => by simp [v]) (fun _ _ => rfl)
    (fun t x _ _ => hforward t x) (fun t x _ => hbackward t x)
    1 1 (by norm_num) (by norm_num)
  have htime : dt (fun p => u p * v p) 1 1 = 1 := by
    simpa [dt, u, v] using hvt 1 1
  have hdrift : dx (fun p => b p * u p * v p) 1 1 = 0 := by
    simp [dx, b]
  have hflux :
      dx (fun p => dx (fun q => σ q ^ 2 * u q) p.1 p.2 * v p / 2 -
        σ p ^ 2 * u p * dx v p.1 p.2 / 2) 1 1 = -1 := by
    simp only [hux, hvx]
    simp only [σ, u, v, one_pow, one_mul]
    have heq : (fun y : ℝ => (y ^ 2 + 1) / 2 - y * (2 * y) / 2) =
        fun y : ℝ => 1 / 2 - y ^ 2 / 2 := by
      funext y
      ring
    change deriv (fun y : ℝ => (y ^ 2 + 1) / 2 - y * (2 * y) / 2) 1 = -1
    rw [heq]
    have hd := ((hasDerivAt_const (1 : ℝ) (1 / 2 : ℝ)).sub
      (((hasDerivAt_id (1 : ℝ)).pow 2).div_const 2)).deriv
    norm_num [id] at hd
    exact hd
  rw [htime, hdrift, hflux] at hgoal
  norm_num at hgoal
