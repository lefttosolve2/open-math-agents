import OMAStatements.S_mo_302657

open OMA.S_mo_302657

namespace OMA.P_mo_302657

noncomputable def replace {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (j : Fin (m + 1)) : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ :=
  Matrix.detRowAlternating.toMultilinearMap.toLinearMap A j

lemma replace_apply {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (j : Fin (m + 1)) (v : Fin (m + 1) → ℝ) :
    replace A j v = (A.updateRow j v).det := rfl

lemma chart {m n : ℕ} (Z : Lifts m n) (h : Positive Z) : AdmitsChart Z := by
  classical
  let e : Fin (m + 1) ↪o Fin n := Fin.castLEOrderEmb h.1
  let A := Z.submatrix e id
  have hA : 0 < A.det := h.2 e
  let f := replace A (Fin.last m)
  let g := ∑ j, replace A j
  have hg (j : Fin (m + 1)) : g (A j) = A.det := by
    dsimp only [g]
    rw [LinearMap.sum_apply, Finset.sum_eq_single j]
    · rw [replace_apply, Matrix.updateRow_eq_self]
    · intro k _ hkj
      rw [replace_apply, Matrix.det_updateRow_eq_zero hkj.symm]
    · simp
  have hf (i : Fin n) (hi : m ≤ i.val) : 0 < f (Z i) := by
    let p : Fin (m + 1) → Fin n := fun j => if j = Fin.last m then i else e j
    have hp : StrictMono p := by
      intro a b hab
      have ha : a ≠ Fin.last m := by
        intro ha
        subst a
        exact (not_lt_of_ge (Fin.le_last b)) hab
      by_cases hb : b = Fin.last m
      · simp only [p, if_neg ha, if_pos hb]
        change a.val < i.val
        have hab' : a.val < m := by simpa [hb, Fin.lt_def] using hab
        omega
      · simpa only [p, if_neg ha, if_neg hb] using e.strictMono hab
    let q := OrderEmbedding.ofStrictMono p hp
    change 0 < replace A (Fin.last m) (Z i)
    rw [replace_apply]
    have hmat : A.updateRow (Fin.last m) (Z i) = Z.submatrix q id := by
      ext r c
      by_cases hr : r = Fin.last m <;>
        simp [A, Matrix.submatrix_apply, q, p, hr]
    rw [hmat]
    exact h.2 q
  let b (i : Fin n) := |g (Z i) / f (Z i)|
  let t := 1 + ∑ i, b i
  refine ⟨t • f + g, fun i => ?_⟩
  change 0 < t * f (Z i) + g (Z i)
  by_cases hi : m ≤ i.val
  · have hfi := hf i hi
    have hsum : b i ≤ ∑ k, b k :=
      Finset.single_le_sum (fun k _ => abs_nonneg _) (Finset.mem_univ i)
    have ht : b i < t := by dsimp [t]; linarith
    have hh : -g (Z i) / f (Z i) < t := by
      rw [neg_div]
      exact lt_of_le_of_lt (neg_le_abs _) ht
    have hh' := (div_lt_iff₀ hfi).mp hh
    linarith
  · let j : Fin (m + 1) := ⟨i.val, by omega⟩
    have hj : j ≠ Fin.last m := by
      intro hj
      have hv := congrArg Fin.val hj
      change i.val = m at hv
      omega
    change 0 < t * f (A j) + g (A j)
    have hz : f (A j) = 0 := by
      rw [replace_apply, Matrix.det_updateRow_eq_zero hj]
    simpa [hz, hg] using hA

def pyramid : Lifts 3 5 :=
  fun i j => if i.val < 4 then (if i.val = j.val then 1 else 0) else
    if j.val < 2 then 1 else if j.val = 2 then -1 else 0

lemma pyramid_vertices : VertexLifts pyramid := by
  intro i c hc hci h
  have hcoord (k : Fin 4) := congrFun h k
  have h0 := hcoord 0
  have h1 := hcoord 1
  have h2 := hcoord 2
  have h3 := hcoord 3
  simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ, pyramid] at h0 h1 h2 h3
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  have hc3 := hc 3
  have hc4 := hc 4
  fin_cases i
  all_goals
    first
    | change c 0 = 0 at hci
    | change c 1 = 0 at hci
    | change c 2 = 0 at hci
    | change c 3 = 0 at hci
    | change c 4 = 0 at hci
    norm_num [pyramid] at h0 h1 h2 h3
    linarith

lemma pyramid_chart : AdmitsChart pyramid := by
  refine ⟨∑ j : Fin 4, LinearMap.proj j, ?_⟩
  intro i
  fin_cases i <;> norm_num [LinearMap.sum_apply, Fin.sum_univ_succ, pyramid]

lemma pyramid_full : ∃ e : Fin 4 ↪o Fin 5, (pyramid.submatrix e id).det ≠ 0 := by
  let e : Fin 4 ↪o Fin 5 := Fin.castSuccOrderEmb
  have h : pyramid.submatrix e id = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [e, pyramid, Matrix.one_apply]
  exact ⟨e, by rw [h, Matrix.det_one]; exact one_ne_zero⟩

lemma pyramid_not_cyclic : ¬ Cyclic pyramid := by
  rintro ⟨_, order, scale, _, hp⟩
  let p := order.symm (3 : Fin 5)
  let e := p.succAboveOrderEmb
  have hz := Matrix.det_eq_zero_of_column_eq_zero (A :=
    Matrix.submatrix (fun i => scale i • pyramid (order i) : Lifts 3 5) e id) (3 : Fin 4) (by
    intro i
    have hn : order (e i) ≠ 3 := by
      intro hh
      have h' : e i = p := by simpa [p] using congrArg order.symm hh
      exact (Fin.succAbove_ne p i) h'
    have hz : pyramid (order (e i)) 3 = 0 := by
      generalize order (e i) = k at hn ⊢
      fin_cases k <;> first | exact (hn rfl).elim | norm_num [pyramid]
    change scale (e i) * pyramid (order (e i)) 3 = 0
    rw [hz, mul_zero])
  exact (ne_of_gt (hp.2 e)) hz

end OMA.P_mo_302657

open OMA.P_mo_302657

theorem OMA.solution : type_of% @OMA.S_mo_302657.main := by
  refine ⟨fun Z => chart Z, ?_, ⟨pyramid, ⟨pyramid_vertices, pyramid_chart⟩,
    pyramid_full, pyramid_not_cyclic⟩⟩
  intro m n Z h
  obtain ⟨hv, order, scale, hs, hp⟩ := h
  obtain ⟨f, hf⟩ := chart _ hp
  refine ⟨hv, f, fun i => ?_⟩
  have hi := hf (order.symm i)
  change 0 < f (scale (order.symm i) • Z (order (order.symm i))) at hi
  rw [order.apply_symm_apply, map_smul, smul_eq_mul] at hi
  exact pos_of_mul_pos_right hi (le_of_lt (hs _))
