import OMAStatements.S_mo_302657

namespace OMA.S_mo_302657

open Matrix

private noncomputable def rowFunctional {m : ℕ}
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (k : Fin (m + 1)) :
    (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ where
  toFun x := (B.updateRow k x).det
  map_add' x y := det_updateRow_add B k x y
  map_smul' a x := det_updateRow_smul B k a x

private lemma rowFunctional_apply {m : ℕ}
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (k : Fin (m + 1)) (x : Fin (m + 1) → ℝ) :
    rowFunctional B k x = (B.updateRow k x).det := rfl

private lemma sumRowFunctional_apply {m : ℕ}
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (k : Fin (m + 1)) :
    (∑ j, rowFunctional B j) (B k) = B.det := by
  classical
  rw [LinearMap.sum_apply, Finset.sum_eq_single k]
  · rw [rowFunctional_apply, updateRow_eq_self]
  · intro j _ hj
    rw [rowFunctional_apply]
    exact det_updateRow_eq_zero hj.symm
  · simp

private lemma positive_chart {m n : ℕ} (Z : Lifts m n) (hZ : Positive Z) :
    AdmitsChart Z := by
  classical
  obtain ⟨hn, hminor⟩ := hZ
  let first : Fin (m + 1) ↪o Fin n := Fin.castLEOrderEmb hn
  let B := Z.submatrix first id
  -- The last-row functional vanishes on the first m rows and is positive
  -- on the remaining rows. The sum of the row functionals is positive on the basis rows.
  let F := rowFunctional B (Fin.last m)
  let G := ∑ j, rowFunctional B j
  have hB : 0 < B.det := hminor first
  have hFirst (k : Fin (m + 1)) : G (Z (first k)) = B.det :=
    sumRowFunctional_apply B k
  have hsmall (i : Fin n) (hi : i.val < m) :
      F (Z i) = 0 ∧ 0 < G (Z i) := by
    let k : Fin (m + 1) := ⟨i.val, by omega⟩
    have hk : first k = i := Fin.ext rfl
    have hkl : k ≠ Fin.last m := by
      intro he
      have := congrArg Fin.val he
      simp [k] at this
      omega
    rw [← hk]
    refine ⟨?_, (hFirst k).symm ▸ hB⟩
    change (B.updateRow (Fin.last m) (B k)).det = 0
    exact det_updateRow_eq_zero hkl
  have hlarge (i : Fin n) (hi : m ≤ i.val) : 0 < F (Z i) := by
    let p : Fin (m + 1) → Fin n := Function.update first (Fin.last m) i
    have hp : StrictMono p := by
      intro j k hjk
      have hj : j ≠ Fin.last m := by
        intro h
        subst j
        exact (not_lt_of_ge (Fin.le_last k)) hjk
      by_cases hk : k = Fin.last m
      · subst k
        simp only [p, Function.update_of_ne hj, Function.update_self]
        change j.val < i.val
        have hjv : j.val < m := hjk
        omega
      · simpa only [p, Function.update_of_ne hj, Function.update_of_ne hk] using
          first.strictMono hjk
    let e := OrderEmbedding.ofStrictMono p hp
    have hmat : B.updateRow (Fin.last m) (Z i) = Z.submatrix e id := by
      ext j k
      by_cases hj : j = Fin.last m
      · subst j
        simp [B, e, p, Matrix.submatrix_apply]
      · simp [B, e, p, Matrix.submatrix_apply, hj]
    change 0 < (B.updateRow (Fin.last m) (Z i)).det
    rw [hmat]
    exact hminor e
  -- Choose a single coefficient large enough to make the combined functional
  -- positive on every row outside the vanishing set of F.
  let q : Fin n → ℝ := fun i => if i.val < m then 0 else |G (Z i)| / F (Z i)
  let C : ℝ := 1 + ∑ i, q i
  have hq (i : Fin n) : q i < C := by
    have hqn (j : Fin n) : 0 ≤ q j := by
      by_cases hj : j.val < m
      · simp [q, hj]
      · exact by
          simpa only [q, if_neg hj] using
            div_nonneg (abs_nonneg (G (Z j))) (hlarge j (by omega)).le
    have hle : q i ≤ ∑ j, q j :=
      Finset.single_le_sum (fun j _ => hqn j) (Finset.mem_univ i)
    dsimp [C]
    linarith
  refine ⟨G + C • F, fun i => ?_⟩
  change 0 < G (Z i) + C * F (Z i)
  by_cases hi : i.val < m
  · rw [(hsmall i hi).1, mul_zero, add_zero]
    exact (hsmall i hi).2
  · have hpos := hlarge i (by omega)
    have hbound := mul_lt_mul_of_pos_right (hq i) hpos
    have hdom : |G (Z i)| < C * F (Z i) := by
      simpa only [q, if_neg hi, div_mul_cancel₀ _ hpos.ne'] using hbound
    linarith [neg_abs_le (G (Z i))]

private def pyramid : Lifts 3 5 :=
  ![![1, 0, 0, 0], ![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 1, 1, 0], ![1, 0, 0, 1]]

private def exposure : Matrix (Fin 5) (Fin 4) ℝ :=
  ![![0, 1, 1, 1], ![1, -1, 1, 1], ![1, 1, -1, 1], ![2, -1, -1, 1], ![1, 0, 0, -1]]

private lemma exposure_same (i : Fin 5) : exposure i ⬝ᵥ pyramid i = 0 := by
  fin_cases i <;> norm_num [exposure, pyramid, dotProduct, Fin.sum_univ_succ]

private lemma exposure_other (i j : Fin 5) (h : i ≠ j) :
    0 < exposure i ⬝ᵥ pyramid j := by
  fin_cases i <;> fin_cases j <;> first
  | contradiction
  | norm_num [exposure, pyramid, dotProduct, Fin.sum_univ_succ]

private lemma pyramid_vertices : VertexLifts pyramid := by
  classical
  intro i c hc hci heq
  have hsum : (∑ j, c j * (exposure i ⬝ᵥ pyramid j)) = 0 := by
    calc
      _ = exposure i ⬝ᵥ (∑ j, c j • pyramid j) := by
        rw [dotProduct_sum]
        simp [dotProduct_smul]
      _ = 0 := by rw [heq, exposure_same]
  have hterm (j : Fin 5) : 0 ≤ c j * (exposure i ⬝ᵥ pyramid j) := by
    by_cases hj : i = j
    · subst j
      simp [hci]
    · exact mul_nonneg (hc j) (exposure_other i j hj).le
  have hcz (j : Fin 5) : c j = 0 := by
    by_cases h : i = j
    · simpa [← h] using hci
    · have hh := Finset.single_le_sum (fun k _ => hterm k) (Finset.mem_univ j)
      rw [hsum] at hh
      exact le_antisymm (nonpos_of_mul_nonpos_left hh (exposure_other i j h)) (hc j)
  have hzero : pyramid i 0 = 0 := by
    have hp : pyramid i = 0 := heq.symm.trans (by simp [hcz])
    exact congrFun hp 0
  fin_cases i <;> norm_num [pyramid] at hzero

private lemma pyramid_chart : AdmitsChart pyramid := by
  refine ⟨LinearMap.proj (0 : Fin 4), fun i => ?_⟩
  change 0 < pyramid i 0
  fin_cases i <;> norm_num [pyramid]

private lemma pyramid_full : ∃ e : Fin 4 ↪o Fin 5, (pyramid.submatrix e id).det ≠ 0 := by
  let rows : Fin 4 → Fin 5 := ![0, 1, 2, 4]
  have hrows : StrictMono rows := by
    change ∀ i j : Fin 4, i < j → rows i < rows j
    decide
  let e := OrderEmbedding.ofStrictMono rows hrows
  let A : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 0, 0, 0; 1, 1, 0, 0; 1, 0, 1, 0; 1, 0, 0, 1]
  have he : pyramid.submatrix e id = A := by
    ext i j
    change pyramid (rows i) j = A i j
    fin_cases i <;> fin_cases j <;> rfl
  have hA : A.IsLowerTriangular := by
    intro i j hij
    change i.val < j.val at hij
    fin_cases i <;> fin_cases j <;>
      (try norm_num at hij) <;> norm_num [A]
  refine ⟨e, ?_⟩
  rw [he, det_of_isLowerTriangular A hA]
  norm_num [A, Fin.prod_univ_succ]

private lemma pyramid_not_cyclic : ¬ Cyclic pyramid := by
  intro h
  obtain ⟨_, order, scale, _, _, hminor⟩ := h
  let e := Fin.succAboveOrderEmb (order.symm (4 : Fin 5))
  have hz (i : Fin 4) : order (e i) ≠ (4 : Fin 5) := by
    intro he
    have he' := order.injective (he.trans (order.apply_symm_apply 4).symm)
    exact Fin.succAbove_ne _ _ he'
  let Z : Lifts 3 5 := fun i => scale i • pyramid (order i)
  have hdet : (Z.submatrix e id).det = 0 := by
    refine det_eq_zero_of_column_eq_zero (3 : Fin 4) (fun i => ?_)
    change scale (e i) * pyramid (order (e i)) 3 = 0
    apply mul_eq_zero.mpr
    right
    have hi := hz i
    generalize order (e i) = j at hi ⊢
    fin_cases j <;> first
    | contradiction
    | rfl
  exact (ne_of_gt (hminor e)) hdet

end OMA.S_mo_302657

theorem OMA.solution : type_of% @OMA.S_mo_302657.main := by
  open OMA.S_mo_302657 in
  refine ⟨positive_chart, ?_, ⟨pyramid, ⟨pyramid_vertices, pyramid_chart⟩,
    pyramid_full, pyramid_not_cyclic⟩⟩
  intro m n Z h
  obtain ⟨hv, order, scale, hs, hp⟩ := h
  obtain ⟨f, hf⟩ := positive_chart _ hp
  refine ⟨hv, f, fun i => ?_⟩
  have hi := hf (order.symm i)
  change 0 < f (scale (order.symm i) • Z (order (order.symm i))) at hi
  rw [order.apply_symm_apply, map_smul] at hi
  exact pos_of_mul_pos_right hi (hs _).le
