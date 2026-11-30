import OMAStatements.S_mo_490949

namespace OMA.P_mo_490949

open OMA.S_mo_490949

private def p0 : Point := (0, 0)
private def p1 : Point := (1, 0)
private def p2 : Point := (0, 1)

private noncomputable def triV : Finset Point := {p0, p1, p2}

private lemma triV_card : triV.card = 3 := by
  have h01 : p0 ≠ p1 := by simp [p0, p1]
  have h02 : p0 ≠ p2 := by simp [p0, p2]
  have h12 : p1 ≠ p2 := by simp [p1, p2]
  simp [triV, h01, h02, h12]

private lemma mem_convexHull_triV (q : Point) (hq0 : 0 ≤ q.1) (hq1 : 0 ≤ q.2) (hqsum : q.1 + q.2 ≤ 1) :
    q ∈ convexHull ℝ (triV : Set Point) := by
  rw [Finset.convexHull_eq]
  let w : Point → ℝ := fun x =>
    if x = p0 then 1 - q.1 - q.2 else if x = p1 then q.1 else if x = p2 then q.2 else 0
  have h01 : p0 ≠ p1 := by simp [p0, p1]
  have h02 : p0 ≠ p2 := by simp [p0, p2]
  have h12 : p1 ≠ p2 := by simp [p1, p2]
  have hnot0 : p0 ∉ ({p1, p2} : Finset Point) := by simp [h01, h02]
  have hnot1 : p1 ∉ ({p2} : Finset Point) := by simp [h12]
  have hsum_w : ∑ x ∈ triV, w x = 1 := by
    change ∑ x ∈ insert p0 (insert p1 {p2}), w x = 1
    rw [Finset.sum_insert hnot0, Finset.sum_insert hnot1, Finset.sum_singleton]
    simp only [w, ↓reduceIte, h01.symm, h02.symm, h12.symm]
    ring
  refine ⟨w, ?_, hsum_w, ?_⟩
  · intro x hx
    simp only [triV, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · simp only [w, ↓reduceIte]; linarith
    · simp only [w, h01.symm, ↓reduceIte]; linarith
    · simp only [w, h02.symm, h12.symm, ↓reduceIte]; linarith
  · rw [Finset.centerMass, hsum_w, inv_one, one_smul]
    change ∑ x ∈ insert p0 (insert p1 {p2}), w x • x = q
    rw [Finset.sum_insert hnot0, Finset.sum_insert hnot1, Finset.sum_singleton]
    simp only [w, ↓reduceIte, h01.symm, h02.symm, h12.symm]
    ext <;> simp [p0, p1, p2]

private lemma interior_nonempty : (interior (convexHull ℝ (triV : Set Point))).Nonempty := by
  refine ⟨(1 / 4, 1 / 4), ?_⟩
  rw [mem_interior]
  refine ⟨{q : Point | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1}, ?_, ?_, ?_⟩
  · intro q ⟨h1, h2, h3⟩
    exact mem_convexHull_triV q h1.le h2.le h3.le
  · have ho1 : IsOpen {q : Point | (0 : ℝ) < q.1} := isOpen_lt continuous_const continuous_fst
    have ho2 : IsOpen {q : Point | (0 : ℝ) < q.2} := isOpen_lt continuous_const continuous_snd
    have ho3 : IsOpen {q : Point | q.1 + q.2 < (1 : ℝ)} :=
      isOpen_lt (continuous_fst.add continuous_snd) continuous_const
    exact ho1.inter (ho2.inter ho3)
  · norm_num

private lemma extreme_points :
    ∀ x ∈ triV, x ∉ convexHull ℝ ((triV : Set Point) \ {x}) := by
  have h01 : p0 ≠ p1 := by simp [p0, p1]
  have h02 : p0 ≠ p2 := by simp [p0, p2]
  have h12 : p1 ≠ p2 := by simp [p1, p2]
  intro x hx
  simp only [triV, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · have hsub : (triV : Set Point) \ {p0} ⊆ {q : Point | q.1 + q.2 = 1} := by
      intro q ⟨hq, hq0⟩
      simp only [triV, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · exact absurd rfl hq0
      · simp [p1]
      · simp [p2]
    have hconv : Convex ℝ {q : Point | q.1 + q.2 = 1} := by
      intro a ha b hb u v _ _ huv
      simp only [Set.mem_setOf_eq] at ha hb ⊢
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      nlinarith
    intro hmem
    have h := convexHull_min hsub hconv hmem
    simp [p0] at h
  · have hsub : (triV : Set Point) \ {p1} ⊆ {q : Point | q.1 = 0} := by
      intro q ⟨hq, hq1⟩
      simp only [triV, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · simp [p0]
      · exact absurd rfl hq1
      · simp [p2]
    have hconv : Convex ℝ {q : Point | q.1 = 0} := by
      intro a ha b hb u v _ _ _
      simp only [Set.mem_setOf_eq] at ha hb ⊢
      simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
      nlinarith
    intro hmem
    have h := convexHull_min hsub hconv hmem
    simp [p1] at h
  · have hsub : (triV : Set Point) \ {p2} ⊆ {q : Point | q.2 = 0} := by
      intro q ⟨hq, hq2⟩
      simp only [triV, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · simp [p0]
      · simp [p1]
      · exact absurd rfl hq2
    have hconv : Convex ℝ {q : Point | q.2 = 0} := by
      intro a ha b hb u v _ _ _
      simp only [Set.mem_setOf_eq] at ha hb ⊢
      simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      nlinarith
    intro hmem
    have h := convexHull_min hsub hconv hmem
    simp [p2] at h

end OMA.P_mo_490949

theorem OMA.solution : type_of% @OMA.S_mo_490949.main := by
  refine ⟨convexHull ℝ (OMA.P_mo_490949.triV : Set OMA.S_mo_490949.Point),
    convex_convexHull ℝ _, OMA.P_mo_490949.interior_nonempty, Or.inr ?_⟩
  refine ⟨OMA.P_mo_490949.triV, rfl, OMA.P_mo_490949.extreme_points, ?_⟩
  intro n h3 hlt
  rw [OMA.P_mo_490949.triV_card] at hlt
  omega
