import OMAStatements.S_mo_430415

open OMA.S_mo_430415
open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430415.main) := by
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne Space
  have hd : 0 < dist a b := dist_pos.mpr hab
  let fa : ContDiffBump a := ⟨dist a b / 4, dist a b / 2, by linarith, by linarith⟩
  let fb : ContDiffBump b := ⟨dist a b / 4, dist a b / 2, by linarith, by linarith⟩
  have haa : fa a = 1 := fa.one_of_mem_closedBall (Metric.mem_closedBall_self fa.rIn_pos.le)
  have hab0 : fa b = 0 := fa.zero_of_le_dist (by dsimp [fa]; rw [dist_comm b a]; linarith)
  have hba0 : fb a = 0 := fb.zero_of_le_dist (by dsimp [fb]; linarith)
  have hbb : fb b = 1 := fb.one_of_mem_closedBall (Metric.mem_closedBall_self fb.rIn_pos.le)
  obtain ⟨Z, _, hZ⟩ := h (fun _ i => if i.val = 0 then a else b)
  let f : Fin 2 → Space → ℝ := ![fa, fb]
  have hf : ∀ j, Test (f j) := by
    intro j
    fin_cases j
    · exact ⟨fa.contDiff, fa.hasCompactSupport⟩
    · exact ⟨fb.contDiff, fb.hasCompactSupport⟩
  obtain ⟨hs, hk⟩ := hZ 2 f hf
  let u : Fin 2 → ℝ := ![1, 0]
  let v : Fin 2 → ℝ := ![0, 1]
  have hs2 : ContDiffAt ℝ 2 (normalizedCylinder Z f) 0 := contDiffAt_infty.mp hs 2
  have hsym := (hs2.isSymmSndFDerivAt (by simp)).iteratedFDeriv_cons (v := u) (w := v)
  rw [hk 2 ![u, v], hk 2 ![v, u]] at hsym
  norm_num [Fin.prod_univ_two, Fin.sum_univ_two, u, v, f, haa, hab0, hba0, hbb] at hsym
