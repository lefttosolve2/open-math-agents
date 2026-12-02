import OMAStatements.S_mo_84076
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_84076.main := by
  intro n
  have hset : {x : Fin n → ℝ | ∑ i, (x i ^ 2 - x i) ^ 2 = 0} =
      Set.range (fun f : Fin n → Bool => fun i => if f i then (1:ℝ) else 0) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · intro h
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i ^ 2 - x i))).1 h
      refine ⟨fun i => decide (x i = 1), ?_⟩
      funext i
      have hi := h2 i (Finset.mem_univ i)
      have : x i * (x i - 1) = 0 := by nlinarith [pow_eq_zero_iff (n := 2) (a := x i ^ 2 - x i) two_ne_zero |>.1 hi]
      rcases mul_eq_zero.1 this with h0 | h1
      · simp [h0]
      · have : x i = 1 := by linarith
        simp [this]
    · rintro ⟨f, rfl⟩
      apply Finset.sum_eq_zero
      intro i _
      dsimp only
      split_ifs <;> norm_num
  rw [hset, Set.ncard_range_of_injective]
  · simp
  · intro f g hfg
    funext i
    have := congrFun hfg i
    cases hf : f i <;> cases hg : g i <;> simp_all
