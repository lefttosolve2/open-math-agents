import OMAStatements.S_mo_501784

namespace OMA.P_mo_501784

private noncomputable def pO : ℂ := ⟨0, 0⟩
private noncomputable def pA : ℂ := ⟨1, 0⟩
private noncomputable def pB : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩
private noncomputable def pC : ℂ := ⟨0, 1⟩
private noncomputable def pD : ℂ := ⟨-(Real.sqrt 3 / 2), 1 / 2⟩
private noncomputable def S0 : Finset ℂ := {pO, pA, pB, pC, pD}

private lemma sq_sqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma sqrt3_gt_one : (1 : ℝ) < Real.sqrt 3 := by
  have h : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  nlinarith [sq_sqrt3]

private lemma sqrt3_lt_two : Real.sqrt 3 < 2 := by
  have h : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  nlinarith [sq_sqrt3]

private lemma dist_eq_iff_normSq (x y u v : ℂ) :
    dist x y = dist u v ↔ Complex.normSq (x - y) = Complex.normSq (u - v) := by
  rw [dist_eq_norm, dist_eq_norm, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  constructor
  · intro h; rw [h]
  · intro h
    have h1 : 0 ≤ ‖x - y‖ := norm_nonneg _
    have h2 : 0 ≤ ‖u - v‖ := norm_nonneg _
    nlinarith

private lemma normSq_sub (x y : ℂ) :
    Complex.normSq (x - y) = (x.re - y.re) ^ 2 + (x.im - y.im) ^ 2 := by
  simp [Complex.normSq_apply]
  ring

private lemma normSq_sub_comm (x y : ℂ) :
    Complex.normSq (x - y) = Complex.normSq (y - x) := by
  rw [normSq_sub, normSq_sub]
  ring

private lemma normSq_sub_self (x : ℂ) : Complex.normSq (x - x) = 0 := by
  simp

private lemma ns_OA : Complex.normSq (pO - pA) = 1 := by
  rw [normSq_sub]; simp [pO, pA]

private lemma ns_OB : Complex.normSq (pO - pB) = 1 := by
  rw [normSq_sub]; simp [pO, pB]; nlinarith [sq_sqrt3]

private lemma ns_OC : Complex.normSq (pO - pC) = 1 := by
  rw [normSq_sub]; simp [pO, pC]

private lemma ns_OD : Complex.normSq (pO - pD) = 1 := by
  rw [normSq_sub]; simp [pO, pD]; nlinarith [sq_sqrt3]

private lemma ns_AB : Complex.normSq (pA - pB) = 1 := by
  rw [normSq_sub]; simp [pA, pB]; nlinarith [sq_sqrt3]

private lemma ns_AC : Complex.normSq (pA - pC) = 2 := by
  rw [normSq_sub]; simp [pA, pC]; norm_num

private lemma ns_AD : Complex.normSq (pA - pD) = 2 + Real.sqrt 3 := by
  rw [normSq_sub]; simp [pA, pD]; nlinarith [sq_sqrt3]

private lemma ns_BC : Complex.normSq (pB - pC) = 2 - Real.sqrt 3 := by
  rw [normSq_sub]; simp [pB, pC]; nlinarith [sq_sqrt3]

private lemma ns_BD : Complex.normSq (pB - pD) = 2 := by
  rw [normSq_sub]; simp [pB, pD]; nlinarith [sq_sqrt3]

private lemma ns_CD : Complex.normSq (pC - pD) = 1 := by
  rw [normSq_sub]; simp [pC, pD]; nlinarith [sq_sqrt3]

private lemma ns_AO : Complex.normSq (pA - pO) = 1 := by rw [normSq_sub_comm, ns_OA]
private lemma ns_BO : Complex.normSq (pB - pO) = 1 := by rw [normSq_sub_comm, ns_OB]
private lemma ns_CO : Complex.normSq (pC - pO) = 1 := by rw [normSq_sub_comm, ns_OC]
private lemma ns_DO : Complex.normSq (pD - pO) = 1 := by rw [normSq_sub_comm, ns_OD]
private lemma ns_BA : Complex.normSq (pB - pA) = 1 := by rw [normSq_sub_comm, ns_AB]
private lemma ns_CA : Complex.normSq (pC - pA) = 2 := by rw [normSq_sub_comm, ns_AC]
private lemma ns_DA : Complex.normSq (pD - pA) = 2 + Real.sqrt 3 := by rw [normSq_sub_comm, ns_AD]
private lemma ns_CB : Complex.normSq (pC - pB) = 2 - Real.sqrt 3 := by rw [normSq_sub_comm, ns_BC]
private lemma ns_DB : Complex.normSq (pD - pB) = 2 := by rw [normSq_sub_comm, ns_BD]
private lemma ns_DC : Complex.normSq (pD - pC) = 1 := by rw [normSq_sub_comm, ns_CD]

private lemma unique_equidist_symm {A B : ℂ}
    (h : ∃! C, C ∈ S0 ∧ dist C A = dist C B) :
    ∃! C, C ∈ S0 ∧ dist C B = dist C A := by
  rcases h with ⟨C, ⟨hC, heq⟩, huniq⟩
  exact ⟨C, ⟨hC, heq.symm⟩, fun D ⟨hD, hdeq⟩ => huniq D ⟨hD, hdeq.symm⟩⟩

private lemma check_pair (A B C0 : ℂ) (hC0 : C0 ∈ S0)
    (hEq : Complex.normSq (C0 - A) = Complex.normSq (C0 - B))
    (hO : C0 = pO ∨ Complex.normSq (pO - A) ≠ Complex.normSq (pO - B))
    (hA : C0 = pA ∨ Complex.normSq (pA - A) ≠ Complex.normSq (pA - B))
    (hB : C0 = pB ∨ Complex.normSq (pB - A) ≠ Complex.normSq (pB - B))
    (hC : C0 = pC ∨ Complex.normSq (pC - A) ≠ Complex.normSq (pC - B))
    (hD : C0 = pD ∨ Complex.normSq (pD - A) ≠ Complex.normSq (pD - B)) :
    ∃! C, C ∈ S0 ∧ dist C A = dist C B := by
  refine ⟨C0, ⟨hC0, (dist_eq_iff_normSq _ _ _ _).mpr hEq⟩, ?_⟩
  rintro X ⟨hX, hXeq⟩
  rw [dist_eq_iff_normSq] at hXeq
  simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hX
  rcases hX with rfl | rfl | rfl | rfl | rfl
  · exact (hO.resolve_right (not_not.mpr hXeq)).symm
  · exact (hA.resolve_right (not_not.mpr hXeq)).symm
  · exact (hB.resolve_right (not_not.mpr hXeq)).symm
  · exact (hC.resolve_right (not_not.mpr hXeq)).symm
  · exact (hD.resolve_right (not_not.mpr hXeq)).symm

private lemma pair_OA : ∃! C, C ∈ S0 ∧ dist C pO = dist C pA :=
  check_pair pO pA pB (by simp [S0]) (by rw [ns_BO, ns_BA])
    (Or.inr (by rw [normSq_sub_self, ns_OA]; norm_num))
    (Or.inr (by rw [ns_AO, normSq_sub_self]; norm_num))
    (Or.inl rfl)
    (Or.inr (by rw [ns_CO, ns_CA]; norm_num))
    (Or.inr (by rw [ns_DO, ns_DA]; linarith [sqrt3_gt_one]))

private lemma pair_OB : ∃! C, C ∈ S0 ∧ dist C pO = dist C pB :=
  check_pair pO pB pA (by simp [S0]) (by rw [ns_AO, ns_AB])
    (Or.inr (by rw [normSq_sub_self, ns_OB]; norm_num))
    (Or.inl rfl)
    (Or.inr (by rw [ns_BO, normSq_sub_self]; norm_num))
    (Or.inr (by rw [ns_CO, ns_CB]; linarith [sqrt3_gt_one]))
    (Or.inr (by rw [ns_DO, ns_DB]; norm_num))

private lemma pair_OC : ∃! C, C ∈ S0 ∧ dist C pO = dist C pC :=
  check_pair pO pC pD (by simp [S0]) (by rw [ns_DO, ns_DC])
    (Or.inr (by rw [normSq_sub_self, ns_OC]; norm_num))
    (Or.inr (by rw [ns_AO, ns_AC]; norm_num))
    (Or.inr (by rw [ns_BO, ns_BC]; linarith [sqrt3_gt_one]))
    (Or.inr (by rw [ns_CO, normSq_sub_self]; norm_num))
    (Or.inl rfl)

private lemma pair_OD : ∃! C, C ∈ S0 ∧ dist C pO = dist C pD :=
  check_pair pO pD pC (by simp [S0]) (by rw [ns_CO, ns_CD])
    (Or.inr (by rw [normSq_sub_self, ns_OD]; norm_num))
    (Or.inr (by rw [ns_AO, ns_AD]; linarith [sqrt3_gt_one]))
    (Or.inr (by rw [ns_BO, ns_BD]; norm_num))
    (Or.inl rfl)
    (Or.inr (by rw [ns_DO, normSq_sub_self]; norm_num))

private lemma pair_AB : ∃! C, C ∈ S0 ∧ dist C pA = dist C pB :=
  check_pair pA pB pO (by simp [S0]) (by rw [ns_OA, ns_OB])
    (Or.inl rfl)
    (Or.inr (by rw [normSq_sub_self, ns_AB]; norm_num))
    (Or.inr (by rw [ns_BA, normSq_sub_self]; norm_num))
    (Or.inr (by rw [ns_CA, ns_CB]; linarith [sqrt3_gt_one]))
    (Or.inr (by rw [ns_DA, ns_DB]; linarith [sqrt3_gt_one]))

private lemma pair_AC : ∃! C, C ∈ S0 ∧ dist C pA = dist C pC :=
  check_pair pA pC pO (by simp [S0]) (by rw [ns_OA, ns_OC])
    (Or.inl rfl)
    (Or.inr (by rw [normSq_sub_self, ns_AC]; norm_num))
    (Or.inr (by rw [ns_BA, ns_BC]; linarith [sqrt3_gt_one]))
    (Or.inr (by rw [ns_CA, normSq_sub_self]; norm_num))
    (Or.inr (by rw [ns_DA, ns_DC]; linarith [sqrt3_gt_one]))

private lemma pair_AD : ∃! C, C ∈ S0 ∧ dist C pA = dist C pD :=
  check_pair pA pD pO (by simp [S0]) (by rw [ns_OA, ns_OD])
    (Or.inl rfl)
    (Or.inr (by rw [normSq_sub_self, ns_AD]; linarith [sqrt3_gt_one]))
    (Or.inr (by rw [ns_BA, ns_BD]; norm_num))
    (Or.inr (by rw [ns_CA, ns_CD]; norm_num))
    (Or.inr (by rw [ns_DA, normSq_sub_self]; linarith [sqrt3_gt_one]))

private lemma pair_BC : ∃! C, C ∈ S0 ∧ dist C pB = dist C pC :=
  check_pair pB pC pO (by simp [S0]) (by rw [ns_OB, ns_OC])
    (Or.inl rfl)
    (Or.inr (by rw [ns_AB, ns_AC]; norm_num))
    (Or.inr (by rw [normSq_sub_self, ns_BC]; linarith [sqrt3_lt_two]))
    (Or.inr (by rw [ns_CB, normSq_sub_self]; linarith [sqrt3_lt_two]))
    (Or.inr (by rw [ns_DB, ns_DC]; norm_num))

private lemma pair_BD : ∃! C, C ∈ S0 ∧ dist C pB = dist C pD :=
  check_pair pB pD pO (by simp [S0]) (by rw [ns_OB, ns_OD])
    (Or.inl rfl)
    (Or.inr (by rw [ns_AB, ns_AD]; linarith [sqrt3_gt_one]))
    (Or.inr (by rw [normSq_sub_self, ns_BD]; norm_num))
    (Or.inr (by rw [ns_CB, ns_CD]; linarith [sqrt3_gt_one]))
    (Or.inr (by rw [ns_DB, normSq_sub_self]; norm_num))

private lemma pair_CD : ∃! C, C ∈ S0 ∧ dist C pC = dist C pD :=
  check_pair pC pD pO (by simp [S0]) (by rw [ns_OC, ns_OD])
    (Or.inl rfl)
    (Or.inr (by rw [ns_AC, ns_AD]; linarith [sqrt3_gt_one]))
    (Or.inr (by rw [ns_BC, ns_BD]; linarith [sqrt3_gt_one]))
    (Or.inr (by rw [normSq_sub_self, ns_CD]; norm_num))
    (Or.inr (by rw [ns_DC, normSq_sub_self]; norm_num))

private lemma S0_card_ge_three : 3 ≤ S0.card := by
  have hsub : ({pO, pA, pC} : Finset ℂ) ⊆ S0 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [S0]
  have hne1 : pO ≠ pA := by intro h; have := congrArg Complex.re h; simp [pO, pA] at this
  have hne2 : pO ≠ pC := by intro h; have := congrArg Complex.im h; simp [pO, pC] at this
  have hne3 : pA ≠ pC := by intro h; have := congrArg Complex.re h; simp [pA, pC] at this
  have hcard : ({pO, pA, pC} : Finset ℂ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne3]
    · simp [hne1, hne2]
  linarith [Finset.card_le_card hsub]

private lemma S0_equidist :
    ∀ A ∈ S0, ∀ B ∈ S0, A ≠ B → ∃! C, C ∈ S0 ∧ dist C A = dist C B := by
  intro A hA B hB hne
  simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hA hB
  rcases hA with rfl | rfl | rfl | rfl | rfl <;>
  rcases hB with rfl | rfl | rfl | rfl | rfl
  · exact (hne rfl).elim
  · exact pair_OA
  · exact pair_OB
  · exact pair_OC
  · exact pair_OD
  · exact unique_equidist_symm pair_OA
  · exact (hne rfl).elim
  · exact pair_AB
  · exact pair_AC
  · exact pair_AD
  · exact unique_equidist_symm pair_OB
  · exact unique_equidist_symm pair_AB
  · exact (hne rfl).elim
  · exact pair_BC
  · exact pair_BD
  · exact unique_equidist_symm pair_OC
  · exact unique_equidist_symm pair_AC
  · exact unique_equidist_symm pair_BC
  · exact (hne rfl).elim
  · exact pair_CD
  · exact unique_equidist_symm pair_OD
  · exact unique_equidist_symm pair_AD
  · exact unique_equidist_symm pair_BD
  · exact unique_equidist_symm pair_CD
  · exact (hne rfl).elim

end OMA.P_mo_501784

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_501784.main) := by
  intro hmain
  obtain ⟨_, c, r, hr, θ, hS0⟩ :=
    hmain OMA.P_mo_501784.S0 OMA.P_mo_501784.S0_card_ge_three OMA.P_mo_501784.S0_equidist
  have hcirc : ∀ z ∈ OMA.P_mo_501784.S0, Complex.normSq (z - c) = r ^ 2 := by
    intro z hz
    rw [hS0, Finset.mem_image] at hz
    rcases hz with ⟨k, _, rfl⟩
    rw [add_sub_cancel_left, Complex.normSq_eq_norm_sq, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hr.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
  have hO := hcirc OMA.P_mo_501784.pO (by simp [OMA.P_mo_501784.S0])
  have hA := hcirc OMA.P_mo_501784.pA (by simp [OMA.P_mo_501784.S0])
  have hC := hcirc OMA.P_mo_501784.pC (by simp [OMA.P_mo_501784.S0])
  have hB := hcirc OMA.P_mo_501784.pB (by simp [OMA.P_mo_501784.S0])
  rw [OMA.P_mo_501784.normSq_sub] at hO hA hC hB
  simp only [OMA.P_mo_501784.pO, OMA.P_mo_501784.pA, OMA.P_mo_501784.pC, OMA.P_mo_501784.pB] at hO hA hC hB
  nlinarith [OMA.P_mo_501784.sq_sqrt3, OMA.P_mo_501784.sqrt3_gt_one]
