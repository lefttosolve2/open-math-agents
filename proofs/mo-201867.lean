import OMAStatements.S_mo_201867

/-!
Proof of `OMA.S_mo_201867.main`:
Restrict `(U, V)` to the compact box where `U` is Toeplitz with `|U i j| ≤ B := ∑ D² + ∑ |D| + 1`
and `V` is orthogonal (forcing `|V i j| ≤ 1`). This box is nonempty (witnessed by `(0, 1)`)
and compact in the entrywise product topology, so the continuous function `loss D` attains its
minimum at some `(T, Q)`. For any other `(U, V)` with `Toeplitz U` and `Orthogonal V`, either
`loss D 0 1 < loss D U V` (in which case `(0, 1)` beats `(U, V)`), or `loss D U V ≤ loss D 0 1`,
which implies `|U i j - (D * V) i j| ≤ ∑ D² + 1` and `|(D * V) i j| ≤ ∑ |D|`, so `(U, V)` lies
in the compact box as well.
-/

namespace OMA.Proof_mo_201867

open Matrix

private lemma abs_le_sq_add_one {x s : ℝ} (hs : 0 ≤ s) (h : x ^ 2 ≤ s) : |x| ≤ s + 1 := by
  rcases le_or_gt |x| 1 with hx | hx
  · linarith
  · have hx2 : |x| ≤ |x| ^ 2 := by nlinarith
    rw [sq_abs] at hx2
    linarith

private lemma orthogonal_abs_le_one {k : ℕ} {V : Matrix (Fin k) (Fin k) ℝ}
    (hV : OMA.S_mo_201867.Orthogonal V) (i j : Fin k) : |V i j| ≤ 1 := by
  have hjj : (Vᵀ * V) j j = (1 : Matrix (Fin k) (Fin k) ℝ) j j := congrFun (congrFun hV j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hjj
  have hsq : V i j ^ 2 ≤ (1 : ℝ) ^ 2 := by
    have hterm : V i j * V i j ≤ ∑ a : Fin k, Vᵀ j a * V a j := by
      have hi : V i j * V i j = Vᵀ j i * V i j := rfl
      rw [hi]
      exact Finset.single_le_sum (f := fun a : Fin k => Vᵀ j a * V a j) (fun a _ => by
        show 0 ≤ V a j * V a j
        exact mul_self_nonneg (V a j)) (Finset.mem_univ i)
    rw [sq, one_pow]
    linarith
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by norm_num))

private lemma matrix_abs_mul_le {n k : ℕ} (D : Matrix (Fin n) (Fin k) ℝ)
    {V : Matrix (Fin k) (Fin k) ℝ} (hV : ∀ a b, |V a b| ≤ 1) (i : Fin n) (j : Fin k) :
    |(D * V) i j| ≤ ∑ a : Fin n, ∑ b : Fin k, |D a b| := by
  rw [Matrix.mul_apply]
  calc
    |∑ b : Fin k, D i b * V b j| ≤ ∑ b : Fin k, |D i b * V b j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ b : Fin k, |D i b| * |V b j| := by simp only [abs_mul]
    _ ≤ ∑ b : Fin k, |D i b| * 1 := by
        refine Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (hV b j) (abs_nonneg _)
    _ = ∑ b : Fin k, |D i b| := by simp only [mul_one]
    _ ≤ ∑ a : Fin n, ∑ b : Fin k, |D a b| :=
        Finset.single_le_sum (f := fun a : Fin n => ∑ b : Fin k, |D a b|)
          (fun a _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

private lemma continuous_entry {α β : Type*} [Fintype α] [Fintype β] (i : α) (j : β) :
    Continuous (fun M : Matrix α β ℝ => M i j) :=
  (continuous_apply j).comp (continuous_apply i)

private lemma isCompact_matrix_box {α β : Type*} [Fintype α] [Fintype β] (B : ℝ) :
    IsCompact {M : Matrix α β ℝ | ∀ i j, |M i j| ≤ B} := by
  let K : Set (α → β → ℝ) := Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-B) B
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hcont : Continuous (fun f : α → β → ℝ => (Matrix.of f : Matrix α β ℝ)) :=
    continuous_pi fun i => continuous_pi fun j => (continuous_apply j).comp (continuous_apply i)
  have heq : {M : Matrix α β ℝ | ∀ i j, |M i j| ≤ B} = Matrix.of '' K := by
    ext M
    constructor
    · intro hM
      refine ⟨M, fun i _ j _ => abs_le.mp (hM i j), rfl⟩
    · rintro ⟨g, hg, rfl⟩ i j
      exact abs_le.mpr (hg i (Set.mem_univ i) j (Set.mem_univ j))
  rw [heq]
  exact hK.image hcont

private lemma solve_with_bounds {n k : ℕ} (D : Matrix (Fin n) (Fin k) ℝ)
    (S2 S1 B : ℝ) (hS2_eq : S2 = ∑ a : Fin n, ∑ b : Fin k, (D a b) ^ 2)
    (hS1_eq : S1 = ∑ a : Fin n, ∑ b : Fin k, |D a b|) (hB_eq : B = S2 + S1 + 1)
    (hS2_nn : 0 ≤ S2) (hB_nn : 0 ≤ B) :
    ∃ (T : Matrix (Fin n) (Fin k) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ),
      OMA.S_mo_201867.Toeplitz T ∧ OMA.S_mo_201867.Orthogonal Q ∧
      (∀ i j, |T i j| ≤ B) ∧ (∀ i j, |Q i j| ≤ 1) ∧
      ∀ U V, OMA.S_mo_201867.Toeplitz U → OMA.S_mo_201867.Orthogonal V →
        OMA.S_mo_201867.loss D T Q ≤ OMA.S_mo_201867.loss D U V := by
  let S : Set (Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ) :=
    {p | OMA.S_mo_201867.Toeplitz p.1 ∧ OMA.S_mo_201867.Orthogonal p.2 ∧
      (∀ i j, |p.1 i j| ≤ B) ∧ (∀ i j, |p.2 i j| ≤ 1)}
  have h01_mem : ((0 : Matrix (Fin n) (Fin k) ℝ), (1 : Matrix (Fin k) (Fin k) ℝ)) ∈ S := by
    refine ⟨fun _ _ _ _ _ => rfl, ?_, fun _ _ => by simpa using hB_nn, fun i j => ?_⟩
    · change (1 : Matrix (Fin k) (Fin k) ℝ)ᵀ * 1 = 1
      simp
    · change |(1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤ 1
      rw [Matrix.one_apply]
      split_ifs <;> norm_num
  have hS_ne : S.Nonempty := ⟨(0, 1), h01_mem⟩
  have hBox_compact :
      IsCompact ({U : Matrix (Fin n) (Fin k) ℝ | ∀ i j, |U i j| ≤ B} ×ˢ
        {V : Matrix (Fin k) (Fin k) ℝ | ∀ i j, |V i j| ≤ 1}) :=
    (isCompact_matrix_box B).prod (isCompact_matrix_box 1)
  have hToep_closed : IsClosed {U : Matrix (Fin n) (Fin k) ℝ | OMA.S_mo_201867.Toeplitz U} := by
    have heq : {U : Matrix (Fin n) (Fin k) ℝ | OMA.S_mo_201867.Toeplitz U} =
        ⋂ (i : Fin n) (j : Fin k) (i' : Fin n) (j' : Fin k)
          (_ : (i.val : ℤ) - j.val = (i'.val : ℤ) - j'.val),
          {U : Matrix (Fin n) (Fin k) ℝ | U i j = U i' j'} := by
      ext U
      change OMA.S_mo_201867.Toeplitz U ↔ _
      simp only [OMA.S_mo_201867.Toeplitz, Set.mem_iInter]
      rfl
    rw [heq]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_iInter fun i' => isClosed_iInter fun j' => isClosed_iInter fun _ =>
        isClosed_eq (continuous_entry i j) (continuous_entry i' j')
  have hOrth_closed : IsClosed {V : Matrix (Fin k) (Fin k) ℝ | OMA.S_mo_201867.Orthogonal V} := by
    have heq : {V : Matrix (Fin k) (Fin k) ℝ | OMA.S_mo_201867.Orthogonal V} =
        ⋂ (j₁ : Fin k) (j₂ : Fin k),
          {V : Matrix (Fin k) (Fin k) ℝ |
            ∑ a : Fin k, V a j₁ * V a j₂ = (1 : Matrix (Fin k) (Fin k) ℝ) j₁ j₂} := by
      ext V
      change OMA.S_mo_201867.Orthogonal V ↔ _
      rw [Set.mem_iInter]
      constructor
      · intro h j₁
        rw [Set.mem_iInter]
        intro j₂
        have hjj := congrFun (congrFun h j₁) j₂
        simpa [Matrix.mul_apply] using hjj
      · intro h
        ext j₁ j₂
        have hjj := Set.mem_iInter.mp (h j₁) j₂
        simpa [Matrix.mul_apply] using hjj
    rw [heq]
    refine isClosed_iInter fun j₁ => isClosed_iInter fun j₂ => ?_
    refine isClosed_eq (continuous_finsetSum _ fun a _ =>
      (continuous_entry a j₁).mul (continuous_entry a j₂)) continuous_const
  have hS_eq : S =
      ({U : Matrix (Fin n) (Fin k) ℝ | ∀ i j, |U i j| ≤ B} ×ˢ
        {V : Matrix (Fin k) (Fin k) ℝ | ∀ i j, |V i j| ≤ 1}) ∩
      ({p | OMA.S_mo_201867.Toeplitz p.1} ∩ {p | OMA.S_mo_201867.Orthogonal p.2}) := by
    ext ⟨U, V⟩
    change (OMA.S_mo_201867.Toeplitz U ∧ OMA.S_mo_201867.Orthogonal V ∧
        (∀ i j, |U i j| ≤ B) ∧ (∀ i j, |V i j| ≤ 1)) ↔
      ((∀ i j, |U i j| ≤ B) ∧ (∀ i j, |V i j| ≤ 1)) ∧
        (OMA.S_mo_201867.Toeplitz U ∧ OMA.S_mo_201867.Orthogonal V)
    tauto
  have hS_compact : IsCompact S := by
    rw [hS_eq]
    exact hBox_compact.inter_right ((hToep_closed.preimage continuous_fst).inter
      (hOrth_closed.preimage continuous_snd))
  have hloss_cont :
      Continuous (fun p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ =>
        OMA.S_mo_201867.loss D p.1 p.2) := by
    unfold OMA.S_mo_201867.loss
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    refine Continuous.pow ?_ 2
    refine ((continuous_entry i j).comp continuous_fst).sub ?_
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun b _ =>
      continuous_const.mul ((continuous_entry b j).comp continuous_snd)
  obtain ⟨⟨T, Q⟩, hTQ_mem, hTQ_min⟩ :=
    hS_compact.exists_isMinOn hS_ne hloss_cont.continuousOn
  have hmin : ∀ p ∈ S, OMA.S_mo_201867.loss D T Q ≤ OMA.S_mo_201867.loss D p.1 p.2 := by
    simpa only [IsMinOn, IsMinFilter, Filter.eventually_principal] using hTQ_min
  rcases hTQ_mem with ⟨hT_toep, hQ_orth, hT_bnd, hQ_bnd⟩
  refine ⟨T, Q, hT_toep, hQ_orth, hT_bnd, hQ_bnd, ?_⟩
  intro U V hU_toep hV_orth
  have hloss_01 : OMA.S_mo_201867.loss D 0 1 = S2 := by
    simp [OMA.S_mo_201867.loss, hS2_eq]
  by_cases hcmp : OMA.S_mo_201867.loss D U V ≤ S2
  · have hV_bnd : ∀ i j, |V i j| ≤ 1 := orthogonal_abs_le_one hV_orth
    have hU_bnd : ∀ i j, |U i j| ≤ B := by
      intro i j
      have hterm_le : (U i j - (D * V) i j) ^ 2 ≤ OMA.S_mo_201867.loss D U V := by
        unfold OMA.S_mo_201867.loss
        have hi : ∑ b : Fin k, (U i b - (D * V) i b) ^ 2 ≤
            ∑ a : Fin n, ∑ b : Fin k, (U a b - (D * V) a b) ^ 2 :=
          Finset.single_le_sum (f := fun a : Fin n => ∑ b : Fin k, (U a b - (D * V) a b) ^ 2)
            (fun a _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        have hj : (U i j - (D * V) i j) ^ 2 ≤ ∑ b : Fin k, (U i b - (D * V) i b) ^ 2 :=
          Finset.single_le_sum (f := fun b : Fin k => (U i b - (D * V) i b) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        exact hj.trans hi
      have hdiff_le : |U i j - (D * V) i j| ≤ S2 + 1 :=
        abs_le_sq_add_one hS2_nn (hterm_le.trans hcmp)
      have hDV_le : |(D * V) i j| ≤ S1 := by
        rw [hS1_eq]
        exact matrix_abs_mul_le D hV_bnd i j
      have htri : |U i j| ≤ |U i j - (D * V) i j| + |(D * V) i j| := by
        have : U i j = (U i j - (D * V) i j) + (D * V) i j := (sub_add_cancel _ _).symm
        conv_lhs => rw [this]
        exact abs_add_le _ _
      linarith only [htri, hdiff_le, hDV_le, hB_eq]
    have hUV_mem : (U, V) ∈ S := ⟨hU_toep, hV_orth, hU_bnd, hV_bnd⟩
    exact hmin (U, V) hUV_mem
  · have hlt : OMA.S_mo_201867.loss D 0 1 < OMA.S_mo_201867.loss D U V := by
      rw [hloss_01]
      exact lt_of_not_ge hcmp
    exact (hmin (0, 1) h01_mem).trans hlt.le

end OMA.Proof_mo_201867

theorem OMA.solution : type_of% @OMA.S_mo_201867.main := by
  intro n k _ D
  exact OMA.Proof_mo_201867.solve_with_bounds D _ _ _ rfl rfl rfl
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity)
