import OMAStatements.S_mo_186191

open MeasureTheory ProbabilityTheory Filter

theorem OMA.solution : type_of% @OMA.S_mo_186191.main := by
  classical
  intro Ω _ μ _ X Z s hs hZ
  let Y (i : ℕ) (w : Ω) := Z w * X i w
  let B (a : s) : Ω → ℝ := ({a.val} : Set Ω).indicator (fun _ => 1)
  have hB (a : s) : MemLp (B a) 2 μ :=
    MemLp.indicator (hs a a.property) (memLp_const 1)
  have expand (i : ℕ) : Y i =ᵐ[μ] fun w => ∑ a : s, Y i a * B a w := by
    filter_upwards [hZ] with w hw
    by_cases h : w ∈ s
    · let a : s := ⟨w, h⟩
      rw [Finset.sum_eq_single a]
      · simp [a, B]
      · intro b _ hb
        have hn : w ≠ (b : Ω) := fun he => hb (Subtype.ext he.symm)
        simp [B, Set.indicator_of_notMem, hn]
      · simp
    · have hz : Z w = 0 := not_not.mp fun hn => h (hw hn)
      have hn (a : s) : w ≠ (a : Ω) := by
        rintro rfl
        exact h a.property
      simp [Y, hz, B, Set.indicator_of_notMem, hn]
  have hY (i : ℕ) : MemLp (Y i) 2 μ :=
    (memLp_finsetSum Finset.univ (fun a _ => (hB a).const_mul (Y i a))).ae_eq
      (expand i).symm
  refine ⟨hY, ?_⟩
  intro m
  let U : Matrix (Fin m) s ℝ := fun i a => Y i a
  let V : Matrix s (Fin m) ℝ := fun a j => covariance (B a) (Y j) μ
  have eqn : (Matrix.of fun i j : Fin m => covariance (Y i) (Y j) μ) = U * V := by
    ext i j
    change covariance (Y i) (Y j) μ = ∑ a : s, Y i a * covariance (B a) (Y j) μ
    calc
      _ = covariance (fun w => ∑ a : s, Y i a * B a w) (Y j) μ := by
        unfold covariance
        rw [integral_congr_ae (expand i)]
        apply integral_congr_ae
        filter_upwards [expand i] with w hw
        rw [hw]
      _ = _ := by
        rw [covariance_fun_sum_left (fun a => (hB a).const_mul (Y i a)) (hY j)]
        simp_rw [covariance_const_mul_left]
  change (Matrix.of fun i j : Fin m => covariance (Y i) (Y j) μ).rank ≤ s.card
  rw [eqn]
  simpa using (Matrix.rank_mul_le_left U V).trans U.rank_le_card_width
