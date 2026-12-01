import OMAStatements.S_mo_200668
open scoped BigOperators Pointwise
private lemma signs {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : ι → E) (s : Finset ι) :
    ∃ f : ι → ℝ, (∀ i, |f i| ≤ 1) ∧
      (∑ i ∈ s, ‖v i‖ ^ 2) ≤ ‖∑ i ∈ s, f i • v i‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨f, hf, he⟩ := ih
    let x := ∑ j ∈ s, f j • v j
    have hp := parallelogram_law_with_norm ℝ x (v i)
    have hchoose : ‖x‖ ^ 2 + ‖v i‖ ^ 2 ≤ ‖x + v i‖ ^ 2 ∨
        ‖x‖ ^ 2 + ‖v i‖ ^ 2 ≤ ‖x - v i‖ ^ 2 := by by_contra! h; linarith [h.1, h.2]
    have upd (a : ℝ) : (∑ j ∈ insert i s, Function.update f i a j • v j) = a • v i + x := by
      rw [Finset.sum_insert hi]
      simp only [Function.update_self]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
    rcases hchoose with h | h
    · refine ⟨Function.update f i 1, ?_, ?_⟩
      · intro j; by_cases hj : j = i
        · subst j; simp
        · simpa [Function.update_of_ne hj] using hf j
      · rw [upd, one_smul, add_comm, Finset.sum_insert hi]
        dsimp [x] at h ⊢
        linarith
    · refine ⟨Function.update f i (-1), ?_, ?_⟩
      · intro j; by_cases hj : j = i
        · subst j; simp
        · simpa [Function.update_of_ne hj] using hf j
      · rw [upd, neg_one_smul, add_comm, ← sub_eq_add_neg, Finset.sum_insert hi]
        dsimp [x] at h ⊢
        linarith

theorem OMA.solution : type_of% @OMA.S_mo_200668.main := by
  classical
  intro n
  let V := EuclideanSpace ℝ (Fin n)
  let e := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let C : Set (Fin n → ℝ) := Set.Icc (fun _ => -1) (fun _ => 1)
  let K : Set V := e '' C
  have memK (x : V) : x ∈ K ↔ ∀ i, |x.ofLp i| ≤ 1 := by
    constructor
    · rintro ⟨y, hy, rfl⟩ i
      exact abs_le.mpr ⟨hy.1 i, hy.2 i⟩
    · intro hx
      refine ⟨x.ofLp, ⟨?_, ?_⟩, ?_⟩
      · intro i; exact (abs_le.mp (hx i)).1
      · intro i; exact (abs_le.mp (hx i)).2
      · exact WithLp.toLp_ofLp _ x
  have ballK : Metric.closedBall (0 : V) 1 ⊆ K := by
    intro x hx
    apply (memK x).2
    intro i
    exact (PiLp.norm_apply_le x i).trans (by simpa using hx)
  refine ⟨K, (convex_Icc _ _).linear_image e.toLinearMap, ?_, ?_, ?_, ?_⟩
  · intro x hx
    apply (memK _).2
    simpa using (memK x).1 hx
  · exact isCompact_Icc.image e.toContinuousLinearEquiv.continuous
  · refine ⟨0, ?_⟩
    apply interior_mono (Set.Subset.trans Metric.ball_subset_closedBall ballK)
    rw [Metric.isOpen_ball.interior_eq]
    exact Metric.mem_ball_self (by norm_num)
  · intro S T c hc hST hTS
    let A : V ≃ₗ[ℝ] V := T.trans S.symm
    have hin : ∀ y : V, ‖y‖ ≤ 1 → A.symm y ∈ K := by
      intro y hy
      obtain ⟨x, hx, he⟩ := hST ⟨y, by simpa using hy, rfl⟩
      have : A x = y := by simpa [A] using congrArg S.symm he
      simpa [← this] using hx
    have hout : ∀ x ∈ K, ‖A x‖ ≤ c := by
      intro x hx
      obtain ⟨z, hz, he⟩ := hTS ⟨x, hx, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hz
      have hAx : A x = c • y := by
        apply S.injective
        simpa [A] using he.symm
      rw [hAx, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
      have : ‖y‖ ≤ 1 := by simpa using hy
      nlinarith
    let b : Fin n → V := fun i => EuclideanSpace.single i 1
    have coord (a : ℝ) (i : Fin n) : (a • b i).ofLp i = a := by
      dsimp [b, V]
      simp [EuclideanSpace.single]
    have hb (i : Fin n) : 1 ≤ ‖A (b i)‖ := by
      have hne : A (b i) ≠ 0 := by
        intro h
        have : b i = 0 := A.injective (by simpa using h)
        have := congrArg (fun x : V => x.ofLp i) this
        simp [b, EuclideanSpace.single] at this
      have hn : 0 < ‖A (b i)‖ := norm_pos_iff.mpr hne
      have hy : ‖(‖A (b i)‖)⁻¹ • A (b i)‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)]
        exact le_of_eq (inv_mul_cancel₀ (ne_of_gt hn))
      have hh := (memK _).1 (hin _ hy) i
      rw [map_smul, A.symm_apply_apply, coord, abs_of_pos (inv_pos.mpr hn)] at hh
      exact (inv_le_one₀ hn).mp hh
    obtain ⟨f, hf, hsum⟩ := signs (fun i => A (b i)) Finset.univ
    let x : V := ∑ i, f i • b i
    have hx : x ∈ K := by
      apply (memK x).2
      intro i
      dsimp [x, b, V]
      simpa [WithLp.ofLp_sum, WithLp.ofLp_smul, EuclideanSpace.single, Pi.single_apply, Finset.sum_apply] using hf i
    have he : (n : ℝ) ≤ ∑ i, ‖A (b i)‖ ^ 2 := by
      calc
        (n : ℝ) = ∑ i : Fin n, (1 : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum (fun i _ => by have := hb i; nlinarith)
    have hxnorm := hout x hx
    have hmap : (∑ i, f i • A (b i)) = A x := by simp [x]
    simp only [hmap] at hsum
    exact (Real.sqrt_le_iff).2 ⟨hc, by nlinarith [norm_nonneg (A x)]⟩
