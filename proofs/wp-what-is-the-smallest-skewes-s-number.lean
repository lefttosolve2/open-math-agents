import OMAStatements.S_wp_what_is_the_smallest_skewes_s_number

-- Credit: @pankajarm (maha2)

theorem OMA.solution : type_of% @OMA.S_wp_what_is_the_smallest_skewes_s_number.main := by
  have h2 : (Nat.primeCounting 2 : ℝ) > OMA.S_wp_what_is_the_smallest_skewes_s_number.li (2 : ℝ) := by
    have hli : OMA.S_wp_what_is_the_smallest_skewes_s_number.li (2 : ℝ) = 0 := by
      unfold OMA.S_wp_what_is_the_smallest_skewes_s_number.li
      exact intervalIntegral.integral_same
    have hpi : Nat.primeCounting 2 = 1 := by decide
    rw [hli, hpi]
    norm_num
  have hne : (setOf (fun x : ℕ =>
      (Nat.primeCounting x : ℝ) > OMA.S_wp_what_is_the_smallest_skewes_s_number.li (x : ℝ))).Nonempty :=
    ⟨2, h2⟩
  refine ⟨fun y hy => ?_, Nat.sInf_mem hne⟩
  exact le_of_not_gt (Nat.notMem_of_lt_sInf hy)
