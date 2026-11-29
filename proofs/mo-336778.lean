import OMAStatements.S_mo_336778

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_336778.main := by
  intro V _ _ G _
  dsimp only
  refine ⟨?_, fun _ => G.lapMatrix_mulVec_eq_zero_iff_forall_reachable, ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]
    exact G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix.symm
  · intro v e h
    rw [← G.lapMatrix_toLinearMap₂' ℝ v, Matrix.toLinearMap₂'_apply', h, dotProduct_smul]
    rfl
  · intro A v e
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_smul, one_smul]
    exact sub_right_inj.symm

  · intro W hSym hn
    intro v
    let Lw := diagonal (fun i => ∑ j, W i j) - W
    have row (i : V) : (Lw *ᵥ v) i = ∑ j, W i j * (v i - v j) := by
      change (((diagonal (fun i => ∑ j, W i j) : Matrix V V ℝ) - W) *ᵥ v) i = _
      rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal, Matrix.mulVec_apply]
      simp only [dotProduct, Matrix.row, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
    let q := ∑ i : V, ∑ j : V, v i * (W i j * (v i - v j))
    let q' := ∑ i : V, ∑ j : V, v j * (W i j * (v j - v i))
    have hq : v ⬝ᵥ Lw *ᵥ v = q := by
      simp only [dotProduct, row, Finset.mul_sum, q]
    have hswap : q = q' := by
      unfold q q'
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hs : W j i = W i j := congrFun (congrFun hSym.eq i) j
      rw [hs]
    have henergy : v ⬝ᵥ Lw *ᵥ v =
        (∑ i : V, ∑ j : V, W i j * (v i - v j) ^ 2) / 2 := by
      rw [hq, eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
      calc
        q * 2 = q + q' := by rw [← hswap]; ring
        _ = _ := by
          unfold q q'
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
    refine ⟨henergy, ?_⟩
    constructor
    · intro hz i j hp
      have ht : (∑ i : V, ∑ j : V, W i j * (v i - v j) ^ 2) = 0 := by
        rw [hz, dotProduct_zero, eq_comm, div_eq_zero_iff] at henergy
        exact henergy.resolve_right (by norm_num)
      have hinner (i : V) : 0 ≤ ∑ j : V, W i j * (v i - v j) ^ 2 :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hn i j) (sq_nonneg _)
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hinner i).mp ht i (Finset.mem_univ _)
      have hij := (Finset.sum_eq_zero_iff_of_nonneg
        fun j _ => mul_nonneg (hn i j) (sq_nonneg (v i - v j))).mp hi j (Finset.mem_univ _)
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hij).resolve_left hp.ne'))
    · intro h
      funext i
      rw [row, Pi.zero_apply]
      apply Finset.sum_eq_zero
      intro j _
      by_cases h₀ : W i j = 0
      · simp [h₀]
      · have hp : 0 < W i j := lt_of_le_of_ne (hn i j) (fun hz => h₀ hz.symm)
        simp [h i j hp]
