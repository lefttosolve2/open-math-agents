import OMAStatements.S_mo_430415

open OMA.S_mo_430415
open scoped ENat ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430415.main) := by
  intro h
  let q : Space := EuclideanSpace.single 0 1
  have hq : ‖q‖ = 1 := by simp [q]
  let a (n : ℕ) (i : Fin n) : Space := if i.val = 0 then 0 else q
  obtain ⟨Z, _, hZ⟩ := h a
  let b (c : Space) : ContDiffBump c := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  let f : Fin 2 → Space → ℝ := ![b 0, b q]
  have hf (i : Fin 2) : Test (f i) := by
    fin_cases i
    · exact ⟨(b 0).contDiff, (b 0).hasCompactSupport⟩
    · exact ⟨(b q).contDiff, (b q).hasCompactSupport⟩
  have h00 : b 0 0 = 1 := (b 0).one_of_mem_closedBall (by simp [b])
  have hqq : b q q = 1 := (b q).one_of_mem_closedBall (by simp [b])
  have h0q : b 0 q = 0 := (b 0).zero_of_le_dist (by norm_num [b, hq, dist_zero_right])
  have hq0 : b q 0 = 0 := (b q).zero_of_le_dist (by norm_num [b, hq, dist_zero_left])
  obtain ⟨hsmooth, hjets⟩ := hZ 2 f hf
  let v : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
  let w : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]
  let J := iteratedFDeriv ℝ 2 (normalizedCylinder Z f) 0
  have hv : J v = 1 := by
    simpa [J, v, f, a, h00, hqq, h0q, hq0, Fin.prod_univ_two, Fin.sum_univ_two]
      using hjets 2 v
  have hw : J w = 0 := by
    simpa [J, w, f, a, h00, hqq, h0q, hq0, Fin.prod_univ_two, Fin.sum_univ_two]
      using hjets 2 w
  have hsym : J.domDomCongr Fin.revPerm = J :=
    isSymmSndFDerivAt_iff_iteratedFDeriv.mp (hsmooth.isSymmSndFDerivAt (by simpa using (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))))
  have hswap : v ∘ Fin.revPerm = w := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  have heq := congrArg (fun K : (Fin 2 → ℝ) [×2]→L[ℝ] ℂ => K v) hsym
  change J (v ∘ Fin.revPerm) = J v at heq
  rw [hswap, hw, hv] at heq
  exact zero_ne_one heq
