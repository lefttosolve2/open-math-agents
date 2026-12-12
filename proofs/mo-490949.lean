import OMAStatements.S_mo_490949

open OMA.S_mo_490949

theorem OMA.solution : type_of% @OMA.S_mo_490949.main := by
  classical
  let p0 : Point := (0, 0)
  let p1 : Point := (1, 0)
  let p2 : Point := (0, 1)
  let V : Finset Point := {p0, p1, p2}
  refine ⟨convexHull ℝ (V : Set Point), convex_convexHull ℝ _, ?_, Or.inr ⟨V, rfl, ?_, ?_⟩⟩
  · let U : Set Point := {p : Point | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
    have hU_sub : U ⊆ convexHull ℝ (V : Set Point) := by
      intro p hp
      rcases hp with ⟨hp1, hp2, hp12⟩
      have hp0_mem : p0 ∈ convexHull ℝ (V : Set Point) := subset_convexHull ℝ _ (by simp [V])
      have hp1_mem : p1 ∈ convexHull ℝ (V : Set Point) := subset_convexHull ℝ _ (by simp [V])
      have hp2_mem : p2 ∈ convexHull ℝ (V : Set Point) := subset_convexHull ℝ _ (by simp [V])
      have hs_pos : 0 < p.1 + p.2 := by linarith
      let q : Point := (p.1 / (p.1 + p.2)) • p1 + (p.2 / (p.1 + p.2)) • p2
      have hq_mem : q ∈ convexHull ℝ (V : Set Point) := by
        apply (convex_convexHull ℝ _) hp1_mem hp2_mem
        · positivity
        · positivity
        · field_simp
      have hp_eq : (1 - (p.1 + p.2)) • p0 + (p.1 + p.2) • q = p := by
        ext <;> simp [p0, p1, p2, q] <;> field_simp
      rw [← hp_eq]
      apply (convex_convexHull ℝ _) hp0_mem hq_mem
      · linarith
      · linarith
      · ring
    exact ⟨(1 / 4, 1 / 4), mem_interior.mpr ⟨U, hU_sub, hU_open, by norm_num [U]⟩⟩
  · intro x hx hmem
    have hx' : x = p0 ∨ x = p1 ∨ x = p2 := by simpa [V] using hx
    rcases hx' with rfl | rfl | rfl
    · have hconv : Convex ℝ {y : Point | y.1 + y.2 = 1} := by
        intro u hu v hv a b ha hb hab
        simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] at hu hv ⊢
        nlinarith
      have hsub : (V : Set Point) \ {p0} ⊆ {y : Point | y.1 + y.2 = 1} := by
        intro y hy
        simp only [Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff, V, Finset.mem_insert,
          Finset.mem_singleton] at hy
        rcases hy with ⟨rfl | rfl | rfl, hne⟩
        · exact absurd rfl hne
        · norm_num [p1]
        · norm_num [p2]
      have h0 : p0.1 + p0.2 = 1 := convexHull_min hsub hconv hmem
      norm_num [p0] at h0
    · have hconv : Convex ℝ {y : Point | y.1 = 0} := by
        intro u hu v hv a b ha hb hab
        simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hu hv ⊢
        nlinarith
      have hsub : (V : Set Point) \ {p1} ⊆ {y : Point | y.1 = 0} := by
        intro y hy
        simp only [Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff, V, Finset.mem_insert,
          Finset.mem_singleton] at hy
        rcases hy with ⟨rfl | rfl | rfl, hne⟩
        · norm_num [p0]
        · exact absurd rfl hne
        · norm_num [p2]
      have h1 : p1.1 = 0 := convexHull_min hsub hconv hmem
      norm_num [p1] at h1
    · have hconv : Convex ℝ {y : Point | y.2 = 0} := by
        intro u hu v hv a b ha hb hab
        simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hu hv ⊢
        nlinarith
      have hsub : (V : Set Point) \ {p2} ⊆ {y : Point | y.2 = 0} := by
        intro y hy
        simp only [Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff, V, Finset.mem_insert,
          Finset.mem_singleton] at hy
        rcases hy with ⟨rfl | rfl | rfl, hne⟩
        · norm_num [p0]
        · norm_num [p1]
        · exact absurd rfl hne
      have h2 : p2.2 = 0 := convexHull_min hsub hconv hmem
      norm_num [p2] at h2
  · intro n hn1 hn2
    have hcard : V.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    omega
