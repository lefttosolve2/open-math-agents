import OMAStatements.S_mo_201867
open OMA.S_mo_201867
open Matrix
namespace OMAAux_S_mo_201867
open Matrix
theorem main_aux :
    ∀ (n k : ℕ), k < n → ∀ D : Matrix (Fin n) (Fin k) ℝ,
      ∃ (T : Matrix (Fin n) (Fin k) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ),
        Toeplitz T ∧ Orthogonal Q ∧
        (∀ i j, |T i j| ≤
          (∑ a, ∑ b, (D a b)^2) + (∑ a, ∑ b, |D a b|) + 1) ∧
        (∀ i j, |Q i j| ≤ 1) ∧
        ∀ U V, Toeplitz U → Orthogonal V → loss D T Q ≤ loss D U V  := by
  intro n k _ D
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∑ a, ∑ b, (D a b)^2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = N + (∑ a, ∑ b, |D a b|) + 1 := ⟨_, rfl⟩
  have N0 : 0 ≤ N := hN ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have S0 : 0 ≤ ∑ a, ∑ b, |D a b| := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have M0 : 0 ≤ M := by rw [hM]; linarith
  have Qb : ∀ V : Matrix (Fin k) (Fin k) ℝ, OMA.S_mo_201867.Orthogonal V → ∀ i j, |V i j| ≤ 1 := by
    intro V hV i j
    have := congrFun (congrFun hV j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    have h1 : V i j * V i j ≤ 1 := by
      rw [← this]
      exact Finset.single_le_sum (f := fun l => V.transpose j l * V l j) (fun l _ => mul_self_nonneg _) (Finset.mem_univ i)
    rw [← abs_le_one_iff_mul_self_le_one] at h1
    exact h1
  have zeroLoss : ∀ V : Matrix (Fin k) (Fin k) ℝ, OMA.S_mo_201867.Orthogonal V → OMA.S_mo_201867.loss D 0 V = N := by
    intro V hV
    have hV' : V * V.transpose = 1 := mul_eq_one_comm.mp hV
    have tr : ∀ A : Matrix (Fin n) (Fin k) ℝ, ∑ i, ∑ j, (A i j)^2 = (A * A.transpose).trace := by
      intro A
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
    have : OMA.S_mo_201867.loss D 0 V = ∑ i, ∑ j, ((D * V) i j)^2 := by
      unfold OMA.S_mo_201867.loss
      simp only [Matrix.zero_apply, zero_sub, neg_sq]
    rw [this, tr, hN, tr, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V, hV', Matrix.one_mul]
  let K : Set (Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ) :=
    {p | OMA.S_mo_201867.Toeplitz p.1 ∧ OMA.S_mo_201867.Orthogonal p.2 ∧ (∀ i j, |p.1 i j| ≤ M) ∧ ∀ i j, |p.2 i j| ≤ 1}
  have ent1 : ∀ i j, Continuous fun p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ => p.1 i j :=
    fun i j => (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
  have ent2 : ∀ i j, Continuous fun p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ => p.2 i j :=
    fun i j => (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
  have closed : IsClosed K := by
    have e : K = (⋂ i, ⋂ j, ⋂ i', ⋂ j', ⋂ _ : (i.val : ℤ) - j.val = (i'.val : ℤ) - j'.val, {p | p.1 i j = p.1 i' j'}) ∩
        {p | p.2.transpose * p.2 = 1} ∩ (⋂ i, ⋂ j, {p | |p.1 i j| ≤ M}) ∩ (⋂ i, ⋂ j, {p | |p.2 i j| ≤ 1}) := by
      ext p
      simp only [K, OMA.S_mo_201867.Toeplitz, OMA.S_mo_201867.Orthogonal, Set.mem_setOf_eq, Set.mem_inter_iff,
        Set.mem_iInter, and_assoc]
    rw [e]
    refine ((IsClosed.inter ?_ ?_).inter ?_).inter ?_
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun i' => isClosed_iInter fun j' =>
        isClosed_iInter fun _ => isClosed_eq (ent1 _ _) (ent1 _ _)
    · exact isClosed_eq ((continuous_snd.matrix_transpose).matrix_mul continuous_snd) continuous_const
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (ent1 i j).abs continuous_const
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (ent2 i j).abs continuous_const
  have compact : IsCompact K := by
    have box : IsCompact ((Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin k => Set.Icc (-M) M) ×ˢ
        (Set.univ.pi fun _ : Fin k => Set.univ.pi fun _ : Fin k => Set.Icc (-1 : ℝ) 1)) :=
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
        (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
    refine box.of_isClosed_subset closed fun p hp => ?_
    exact ⟨fun i _ j _ => abs_le.mp (hp.2.2.1 i j), fun i _ j _ => abs_le.mp (hp.2.2.2 i j)⟩
  have one_orth : OMA.S_mo_201867.Orthogonal (1 : Matrix (Fin k) (Fin k) ℝ) := by
    unfold OMA.S_mo_201867.Orthogonal
    rw [Matrix.transpose_one, Matrix.one_mul]
  have base : ((0 : Matrix (Fin n) (Fin k) ℝ), (1 : Matrix (Fin k) (Fin k) ℝ)) ∈ K :=
    ⟨fun _ _ _ _ _ => rfl, one_orth, fun _ _ => by simpa using M0, Qb 1 one_orth⟩
  have cont : Continuous fun p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ => OMA.S_mo_201867.loss D p.1 p.2 := by
    unfold OMA.S_mo_201867.loss
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ((ent1 i j).sub ?_).pow 2
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun l _ => continuous_const.mul (ent2 l j)
  obtain ⟨p, hp, hmin⟩ := compact.exists_isMinOn ⟨_, base⟩ cont.continuousOn
  refine ⟨p.1, p.2, hp.1, hp.2.1, ?_, hp.2.2.2, fun U V hU hV => ?_⟩
  · intro i j
    rw [← hN, ← hM]
    exact hp.2.2.1 i j
  · have le_base : OMA.S_mo_201867.loss D p.1 p.2 ≤ N := (hmin base).trans (le_of_eq (zeroLoss 1 one_orth))
    rcases le_total (OMA.S_mo_201867.loss D U V) N with h | h
    swap
    · exact le_base.trans h
    have mem : (U, V) ∈ K := by
      refine ⟨hU, hV, fun i j => ?_, Qb V hV⟩
      have sq1 : (U i j - (D * V) i j)^2 ≤ N := by
        refine le_trans ?_ h
        unfold OMA.S_mo_201867.loss
        refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, (U i j - (D * V) i j)^2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
        exact Finset.single_le_sum (f := fun j => (U i j - (D * V) i j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have d1 : |U i j - (D * V) i j| ≤ N + 1 := by
        refine abs_le_of_sq_le_sq ?_ (by linarith)
        nlinarith
      have d2 : |(D * V) i j| ≤ ∑ a, ∑ b, |D a b| := by
        rw [Matrix.mul_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine le_trans (Finset.sum_le_sum fun l _ => ?_)
          (Finset.single_le_sum (f := fun a => ∑ b, |D a b|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Qb V hV l j)
      have := abs_add_le (U i j - (D * V) i j) ((D * V) i j)
      rw [sub_add_cancel] at this
      rw [hM]
      linarith
    have fin := (isMinOn_iff.mp hmin) (U, V) mem
    exact fin
end OMAAux_S_mo_201867

theorem OMA.solution : type_of% @OMA.S_mo_201867.main := by exact @OMAAux_S_mo_201867.main_aux
