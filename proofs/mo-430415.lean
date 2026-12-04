import OMAStatements.S_mo_430415

open OMA.S_mo_430415
open scoped BigOperators ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430415.main) := by
  intro h
  let p : Space := WithLp.toLp 2 (fun _ : Fin 4 => (1 : ℝ))
  have hp : p ≠ 0 := by
    intro he
    have hc := congrArg (fun x : Space => x 0) he
    change (1 : ℝ) = 0 at hc
    exact one_ne_zero hc
  let d := dist p 0
  have hd : 0 < d := dist_pos.mpr hp
  let b₀ : ContDiffBump (0 : Space) := ⟨d / 4, d / 2, by linarith, by linarith⟩
  let b₁ : ContDiffBump p := ⟨d / 4, d / 2, by linarith, by linarith⟩
  have hb₀ : b₀ 0 = 1 :=
    b₀.one_of_mem_closedBall (Metric.mem_closedBall_self b₀.rIn_pos.le)
  have hb₁ : b₁ p = 1 :=
    b₁.one_of_mem_closedBall (Metric.mem_closedBall_self b₁.rIn_pos.le)
  have hb₀p : b₀ p = 0 := b₀.zero_of_le_dist (show d / 2 ≤ d by linarith)
  have hb₁zero : b₁ 0 = 0 := by
    apply b₁.zero_of_le_dist
    rw [dist_comm (0 : Space) p]
    change d / 2 ≤ d
    linarith
  let a (n : ℕ) (i : Fin n) : Space := if i.val = 0 then 0 else p
  let f (j : Fin 2) : Space → ℝ := if j.val = 0 then ⇑b₀ else ⇑b₁
  have hf (j : Fin 2) : Test (f j) := by
    unfold f
    split
    · exact ⟨b₀.contDiff, b₀.hasCompactSupport⟩
    · exact ⟨b₁.contDiff, b₁.hasCompactSupport⟩
  obtain ⟨Z, _, hZ⟩ := h a
  obtain ⟨hsmooth, hjet⟩ := hZ 2 f hf
  let v (i j : Fin 2) : ℝ := if i.val = j.val then 1 else 0
  let w (i : Fin 2) : Fin 2 → ℝ := if i.val = 0 then v 1 else v 0
  have hv := hjet 2 v
  have hw := hjet 2 w
  have hv₁ : iteratedFDeriv ℝ 2 (normalizedCylinder Z f) 0 v = 1 := by
    rw [hv]
    norm_num [Fin.prod_univ_two, Fin.sum_univ_two, a, f, v, hb₀, hb₁, hb₀p, hb₁zero]
  have hw₀ : iteratedFDeriv ℝ 2 (normalizedCylinder Z f) 0 w = 0 := by
    rw [hw]
    norm_num [Fin.prod_univ_two, Fin.sum_univ_two, a, f, v, w, hb₀, hb₁, hb₀p, hb₁zero]
  have hsymm : iteratedFDeriv ℝ 2 (normalizedCylinder Z f) 0 v =
      iteratedFDeriv ℝ 2 (normalizedCylinder Z f) 0 w := by
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    exact hsmooth.isSymmSndFDerivAt (by simp; decide) (v 0) (v 1)
  exact one_ne_zero (hv₁.symm.trans (hsymm.trans hw₀))
