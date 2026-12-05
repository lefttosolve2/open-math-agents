import OMAStatements.S_arxiv_2503_01665

open OMA.S_arxiv_2503_01665
open scoped BigOperators Matrix


private def triangles : Fin 24 → Face 10 2 :=
  ![
    ![0, 1, 2],
    ![0, 1, 3],
    ![0, 1, 4],
    ![0, 2, 3],
    ![0, 2, 4],
    ![0, 3, 4],
    ![1, 2, 3],
    ![1, 2, 4],
    ![1, 3, 4],
    ![5, 6, 7],
    ![5, 6, 8],
    ![5, 6, 9],
    ![5, 7, 8],
    ![5, 7, 9],
    ![5, 8, 9],
    ![6, 7, 8],
    ![6, 7, 9],
    ![6, 8, 9],
    ![0, 1, 5],
    ![0, 1, 6],
    ![0, 1, 7],
    ![0, 1, 8],
    ![0, 1, 9],
    ![0, 2, 5]
  ]

private def edges : Fin 24 → Fin 10 × Fin 10 :=
  ![
    (0, 1),
    (1, 3),
    (0, 4),
    (2, 3),
    (0, 2),
    (0, 3),
    (1, 2),
    (2, 4),
    (1, 4),
    (5, 6),
    (6, 8),
    (5, 9),
    (7, 8),
    (5, 7),
    (5, 8),
    (6, 7),
    (7, 9),
    (6, 9),
    (0, 5),
    (0, 6),
    (0, 7),
    (1, 8),
    (1, 9),
    (2, 5)
  ]

private def integerPoints : Fin 10 → Fin 3 → ℤ :=
  ![
    ![0, 0, 0],
    ![1, 0, 0],
    ![0, 1, 0],
    ![0, 0, 1],
    ![1, 1, 1],
    ![1, -1, -1],
    ![1, 0, -1],
    ![-1, 1, 0],
    ![0, 1, 0],
    ![0, 0, -1]
  ]

private def integerMotions : Fin 10 → Fin 3 → Fin 24 → ℤ :=
  ![
    ![
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 1, 0, -1, -1, 0, 1, 1, -1, 1, 0, 0, 0], 
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 1, 0, -1, -1, 1, 1, 1, -1, 0, 0, 0, 0], 
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0]],
    ![
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 1, 0, -1, -1, 0, 1, 1, -1, 1, 0, 0, 0], 
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 2, 0, -1, -2, 1, 2, 1, -1, 1, -1, 0, 0], 
      ![-1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -2, 0, -1, 0, 1, 1, 0, -1, -1, 1, -1, 0, 1, 0]],
    ![
      ![0, 0, 0, 0, 1, 0, -1, 0, 0, 1, 1, 0, 0, 0, -1, 0, 0, 0, 1, -1, 0, 1, 0, 0], 
      ![0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 2, 0, 1, 0, -1, -1, 1, 1, 1, -1, 0, 0, 0, 0], 
      ![0, 0, 0, 0, -1, 0, -1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 1, 0, 1]],
    ![
      ![2, -1, 0, 0, 0, 1, 0, 0, 0, 2, 4, 1, 2, -1, -2, -2, 1, 2, 3, -2, 3, 0, -1, 0], 
      ![0, 0, 0, -1, 2, 1, 1, 0, 0, 2, 3, 1, 1, -1, -1, -1, 2, 1, 3, -2, 1, -1, 0, -1], 
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0]],
    ![
      ![0, 0, 1, 0, 0, 0, 0, 0, -1, 2, 3, 1, 1, -1, -2, -1, 1, 1, 3, -2, 2, 1, -1, 0], 
      ![0, 0, 1, 0, 0, 0, 2, -1, 0, 2, 4, 1, 2, -1, -1, -2, 2, 2, 3, -2, 2, -2, 0, -1], 
      ![0, 0, -1, 0, 0, 0, -2, 1, 1, -2, -3, -1, -1, 1, 1, 1, -1, -1, -3, 2, -2, 1, 1, 1]],
    ![
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 1, -1, -2, 0, 2, 0, 0, 0, 0, 0, 0], 
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, 2, 1, -1, -2, 0, 2, 0, 0, 0, 0, 0, 0], 
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]],
    ![
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], 
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, -1, 2, 1, -1, -2, 0, 2, 0, 0, 0, 0, 0, 0], 
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -2, 1, -1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0]],
    ![
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], 
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, -1, 1, 1, 0, 0, 0, 0, 0, 0], 
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
  ]

private theorem bar_eval {n d : ℕ} (p w : Placement n d) (i j : Fin n) :
    barRow p i j w = ∑ c, (p i c - p j c) * (w i c - w j c) := by
  simp [barRow, coordinateRow]

private def integerPairing (i j : Fin 24) : ℤ :=
  ∑ c : Fin 3,
    (integerPoints (edges i).1 c - integerPoints (edges i).2 c) *
      (integerMotions (edges i).1 c j - integerMotions (edges i).2 c j)

/- The columns of integerMotions are a right inverse of the 24 matched edge rows. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem checkPairings : ∀ i j : Fin 24,
    integerPairing i j = if i = j then 1 else 0 := by decide

private theorem edgeMatching : matchedBasis (d := 3) triangles := by
  let p : Placement 10 3 := fun i c => (integerPoints i c : ℝ)
  let w (j : Fin 24) : Placement 10 3 := fun i c => (integerMotions i c j : ℝ)
  refine ⟨edges, p, ?_, ?_, ?_⟩
  · change ∀ i j : Fin 24, edges i = edges j → i = j
    decide
  · decide
  have hp (i j : Fin 24) :
      barRow p (edges i).1 (edges i).2 (w j) = if i = j then 1 else 0 := by
    rw [bar_eval]
    have h := congrArg (fun z : ℤ => (z : ℝ)) (checkPairings i j)
    by_cases he : i = j <;> simpa [integerPairing, p, w, he, Int.cast_sum] using h
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h := congrArg (fun row : Row 10 3 => row (w j)) hg
  simpa [LinearMap.sum_apply, hp, mul_ite] using h

private def axis (p : Placement 10 3) : Point 3 := p 1 - p 0

private def crossMatrix (a : Point 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -a 2, a 1; a 2, 0, -a 0; -a 1, a 0, 0]

private def slide (p : Placement 10 3) : Placement 10 3 :=
  fun i => if i.val < 5 then 0 else axis p

private noncomputable def spin (p : Placement 10 3) : Placement 10 3 :=
  fun i => if i.val < 5 then 0 else crossMatrix (axis p) *ᵥ (p i - p 0)

private theorem volume_zero_of_edges {p w : Placement 10 3} (f : Face 10 2)
    (h : ∀ i j, barRow p (f i) (f j) w = 0) :
    volumeRow p f w = 0 := by
  simp [volumeRow, h]

private theorem slider_internal {p : Placement 10 3} (f : Face 10 2)
    (h : (∀ i, (f i).val < 5) ∨ (∀ i, 5 ≤ (f i).val)) :
    volumeRow p f (slide p) = 0 := by
  apply volume_zero_of_edges
  intro i j
  rw [bar_eval]
  rcases h with h | h
  · simp [slide, h]
  · simp [slide, Nat.not_lt.mpr (h i), Nat.not_lt.mpr (h j)]

private theorem spinner_internal {p : Placement 10 3} (f : Face 10 2)
    (h : (∀ i, (f i).val < 5) ∨ (∀ i, 5 ≤ (f i).val)) :
    volumeRow p f (spin p) = 0 := by
  apply volume_zero_of_edges
  intro i j
  rw [bar_eval]
  rcases h with h | h
  · simp [spin, h]
  · simp [spin, Nat.not_lt.mpr (h i), Nat.not_lt.mpr (h j),
      crossMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring

private theorem slider_across (p : Placement 10 3) (j : Fin 10) (hj : 5 ≤ j.val) :
    volumeRow p ![0, 1, j] (slide p) = 0 := by
  have hj2 : (![0, 1, j] : Fin 3 → Fin 10) 2 = j := rfl
  norm_num [volumeRow, LinearMap.sum_apply, Matrix.adjugate_fin_two, gram,
    hj2, bar_eval, slide, axis, Nat.not_lt.mpr hj, Fin.sum_univ_succ]
  ring

private theorem spinner_across (p : Placement 10 3) (j : Fin 10) (hj : 5 ≤ j.val) :
    volumeRow p ![0, 1, j] (spin p) = 0 := by
  have hj2 : (![0, 1, j] : Fin 3 → Fin 10) 2 = j := rfl
  norm_num [volumeRow, LinearMap.sum_apply, Matrix.adjugate_fin_two, gram,
    hj2, bar_eval, spin, axis, crossMatrix, Matrix.mulVec, dotProduct,
    Nat.not_lt.mpr hj, Fin.sum_univ_succ]
  ring

private theorem triangleShapes : ∀ i : Fin 24, i ≠ 23 →
    (∀ u, (triangles i u).val < 5) ∨ (∀ u, 5 ≤ (triangles i u).val) ∨
      ∃ j : Fin 10, 5 ≤ j.val ∧ triangles i = ![0, 1, j] := by decide

private def firstBlock : Fin 4 ↪ Fin 10 :=
  ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (congrArg (fun j : Fin 10 => j.val) h)⟩

private def secondBlock : Fin 4 ↪ Fin 10 :=
  ⟨fun i => ⟨i.val + 5, by omega⟩, fun _ _ h =>
    Fin.ext (Nat.add_right_cancel (congrArg (fun j : Fin 10 => j.val) h))⟩

private theorem extraMotion (p : Placement 10 3) (hp : generalPosition p)
    (α β : ℝ) (hne : α ≠ 0 ∨ β ≠ 0) :
    ¬ isRigidMotion p (α • slide p + β • spin p) := by
  let w := α • slide p + β • spin p
  intro h
  obtain ⟨a, M, _, heq⟩ := h
  have hfront (i : Fin 4) : (firstBlock i).val < 5 := by
    change i.val < 5
    omega
  have hA := hp.2 firstBlock a M (fun i => by
    rw [← heq]
    simp [slide, spin, hfront i])
  obtain ⟨ha, hM⟩ := hA
  have hw (i : Fin 10) : w i = 0 := by simpa [w, ha, hM] using heq i
  let R := β • crossMatrix (axis p)
  let b := α • axis p - R *ᵥ p 0
  have hback (i : Fin 4) : ¬ (secondBlock i).val < 5 := by
    change ¬ i.val + 5 < 5
    omega
  have hB := hp.2 secondBlock b R (fun i => by
    rw [← hw (secondBlock i)]
    change b + R *ᵥ p (secondBlock i) = w (secondBlock i)
    simp only [b, R, w, Pi.add_apply, Pi.smul_apply, slide, spin, if_neg (hback i),
      Matrix.mulVec_sub, Matrix.smul_mulVec, smul_sub]
    abel)
  have haxis : axis p ≠ 0 := by
    intro hz
    exact (by decide : (1 : Fin 10) ≠ 0) (hp.1 (sub_eq_zero.mp hz))
  have hcross : crossMatrix (axis p) ≠ 0 := by
    intro hz
    apply haxis
    funext i
    fin_cases i
    · have h := congrFun (congrFun hz (2 : Fin 3)) (1 : Fin 3)
      simpa [crossMatrix] using h
    · have h := congrFun (congrFun hz (0 : Fin 3)) (2 : Fin 3)
      simpa [crossMatrix] using h
    · have h := congrFun (congrFun hz (1 : Fin 3)) (0 : Fin 3)
      simpa [crossMatrix] using h
  have hβ : β = 0 := (smul_eq_zero.mp hB.2).resolve_right hcross
  have hα : α = 0 := by
    have hv : α • axis p = 0 := by simpa [b, R, hβ] using hB.1
    exact (smul_eq_zero.mp hv).resolve_right haxis
  exact hne.elim (fun h => h hα) (fun h => h hβ)

private theorem notVolumeRigid : ¬ volumeRigid (d := 3) triangles := by
  rintro ⟨p, hp, hr⟩
  let f := volumeRow p (triangles 23)
  have choice : ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧
      α * f (slide p) + β * f (spin p) = 0 := by
    by_cases hz : f (spin p) = 0
    · exact ⟨0, 1, Or.inr one_ne_zero, by simp [hz]⟩
    · exact ⟨f (spin p), -f (slide p), Or.inl hz, by ring⟩
  obtain ⟨α, β, hne, hlast⟩ := choice
  apply extraMotion p hp α β hne
  apply hr
  intro i
  simp only [map_add, map_smul, smul_eq_mul]
  by_cases hi : i = 23
  · subst i
    exact hlast
  · rcases triangleShapes i hi with h | h | ⟨j, hj, hshape⟩
    · rw [slider_internal _ (Or.inl h), spinner_internal _ (Or.inl h)]
      ring
    · rw [slider_internal _ (Or.inr h), spinner_internal _ (Or.inr h)]
      ring
    · rw [hshape, slider_across _ _ hj, spinner_across _ _ hj]
      ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2503_01665.main) := by
  intro h
  have hf : ∀ i, StrictMono (triangles i) := by
    change ∀ (i : Fin 24) (j k : Fin 3), j < k → triangles i j < triangles i k
    decide
  have hi : Function.Injective triangles := by
    change ∀ i j : Fin 24, triangles i = triangles j → i = j
    decide
  exact notVolumeRigid ((h 10 3 2 24 triangles (by decide) (by decide) (by decide)
    (by decide) hf hi (by decide)).2 edgeMatching)
