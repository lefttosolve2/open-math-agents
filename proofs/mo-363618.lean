import OMAStatements.S_mo_363618

/-!
# Disproof of mo-363618

We disprove the claim that the oriented graph (positive-entry pattern) and rank of a
skew-symmetric real matrix determine whether it has a strictly positive kernel vector.

Consider the 5x5 skew-symmetric matrix `M w` whose positive entries form the directed
5-cycle `0 -> 1 -> 2 -> 3 -> 4 -> 0` of weight 1 together with the chord `0 -> 2` of
weight `w > 0`. For every `w`, the kernel of `M w` is spanned by `![1, 1 - w, 1, 1, 1]`,
so `M w` always has rank 4. Taking `A = M (1 / 2)` and `B = M 2` gives two strongly
connected skew-symmetric matrices with identical positive-entry patterns and rank 4,
where `A` has a strictly positive kernel vector `![1, 1 / 2, 1, 1, 1]` while every
kernel vector of `B` satisfies `x 1 = -x 0`.
-/

namespace OMA.S_mo_363618

private def M (w : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  ![![ 0,  1,  w,  0, -1],
    ![-1,  0,  1,  0,  0],
    ![-w, -1,  0,  1,  0],
    ![ 0,  0, -1,  0,  1],
    ![ 1,  0,  0, -1,  0]]

private def v (w : ℝ) : Fin 5 → ℝ :=
  ![1, 1 - w, 1, 1, 1]

private lemma M_transpose (w : ℝ) : (M w).transpose = -M w := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply]
  fin_cases i <;> fin_cases j <;> simp [M]

private lemma M_mulVec_v (w : ℝ) : (M w).mulVec (v w) = 0 := by
  ext i
  fin_cases i <;> (simp [M, v, Matrix.mulVec, dotProduct, Fin.sum_univ_five]; try ring)

private lemma M_mulVec_eq_zero_iff (w : ℝ) (x : Fin 5 → ℝ) :
    (M w).mulVec x = 0 ↔ x = x 0 • v w := by
  constructor
  · intro hx
    have h1 : (M w).mulVec x 1 = 0 := congr_fun hx 1
    have h2 : (M w).mulVec x 2 = 0 := congr_fun hx 2
    have h3 : (M w).mulVec x 3 = 0 := congr_fun hx 3
    have h4 : (M w).mulVec x 4 = 0 := congr_fun hx 4
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_five] at h1 h2 h3 h4
    ext i
    fin_cases i <;> simp [v] <;> linarith
  · intro hx
    rw [hx, Matrix.mulVec_smul, M_mulVec_v, smul_zero]

private lemma M_ker (w : ℝ) :
    LinearMap.ker (M w).mulVecLin = Submodule.span ℝ {v w} := by
  ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
  constructor
  · intro hx
    exact ⟨x 0, ((M_mulVec_eq_zero_iff w x).mp hx).symm⟩
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, M_mulVec_v, smul_zero]

private lemma M_rank (w : ℝ) : (M w).rank = 4 := by
  have hne : v w ≠ 0 := by
    intro h
    have h0 : v w 0 = 0 := congr_fun h 0
    simp [v] at h0
  have hker : Module.finrank ℝ (LinearMap.ker (M w).mulVecLin) = 1 := by
    rw [M_ker, finrank_span_singleton hne]
  have hrn := LinearMap.finrank_range_add_finrank_ker (M w).mulVecLin
  rw [Module.finrank_fin_fun, hker] at hrn
  change Module.finrank ℝ (LinearMap.range (M w).mulVecLin) = 4
  omega

private lemma M_strongly_connected :
    ∀ i j : Fin 5, Relation.ReflTransGen (fun s t => 0 < M (1 / 2) s t) i j := by
  have h01 : 0 < M (1 / 2) 0 1 := by show (0 : ℝ) < 1; norm_num
  have h12 : 0 < M (1 / 2) 1 2 := by show (0 : ℝ) < 1; norm_num
  have h23 : 0 < M (1 / 2) 2 3 := by show (0 : ℝ) < 1; norm_num
  have h34 : 0 < M (1 / 2) 3 4 := by show (0 : ℝ) < 1; norm_num
  have h40 : 0 < M (1 / 2) 4 0 := by show (0 : ℝ) < 1; norm_num
  have hfrom : ∀ j : Fin 5, Relation.ReflTransGen (fun s t => 0 < M (1 / 2) s t) 0 j := by
    intro j
    fin_cases j
    · exact .refl
    · exact .head h01 .refl
    · exact .head h01 (.head h12 .refl)
    · exact .head h01 (.head h12 (.head h23 .refl))
    · exact .head h01 (.head h12 (.head h23 (.head h34 .refl)))
  have hto : ∀ i : Fin 5, Relation.ReflTransGen (fun s t => 0 < M (1 / 2) s t) i 0 := by
    intro i
    fin_cases i
    · exact .refl
    · exact .head h12 (.head h23 (.head h34 (.single h40)))
    · exact .head h23 (.head h34 (.single h40))
    · exact .head h34 (.single h40)
    · exact .single h40
  exact fun i j => (hto i).trans (hfrom j)

private lemma M_same_pos :
    ∀ i j : Fin 5, 0 < M (1 / 2) i j ↔ 0 < M 2 i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [M]

end OMA.S_mo_363618

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363618.main) := by
  intro h
  have hiff := h 5 (by decide) (OMA.S_mo_363618.M (1 / 2)) (OMA.S_mo_363618.M 2)
    (OMA.S_mo_363618.M_transpose (1 / 2)) (OMA.S_mo_363618.M_transpose 2)
    OMA.S_mo_363618.M_strongly_connected OMA.S_mo_363618.M_same_pos
    (by rw [OMA.S_mo_363618.M_rank, OMA.S_mo_363618.M_rank])
  have hposA : OMA.S_mo_363618.positiveKernel (OMA.S_mo_363618.M (1 / 2)) := by
    refine ⟨OMA.S_mo_363618.v (1 / 2), ?_, OMA.S_mo_363618.M_mulVec_v (1 / 2)⟩
    intro i
    fin_cases i <;> norm_num [OMA.S_mo_363618.v]
  obtain ⟨x, hxpos, hxker⟩ := hiff.mp hposA
  have hx := (OMA.S_mo_363618.M_mulVec_eq_zero_iff 2 x).mp hxker
  have hx1 : x 1 = -x 0 := by
    have := congr_fun hx 1
    simp [OMA.S_mo_363618.v] at this
    linarith
  linarith [hxpos 0, hxpos 1]
