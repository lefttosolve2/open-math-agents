import OMAStatements.S_mo_61999

open OMA.S_mo_61999

theorem OMA.solution : type_of% @OMA.S_mo_61999.main := by
  intro n T f x S
  refine ⟨fun k => ?_, fun a b ha hb hab hT hf => ?_⟩
  · induction k with
    | zero => simp
    | succ k ih =>
      have h1 : S^[k+1] x = T (S^[k] x) + f (S^[k] x) := Function.iterate_succ_apply' S k x
      have h2 : T (S^[k] x) = T ((T ^ k) x + ∑ i ∈ Finset.range k,
          (T ^ (k-1-i)) (f (S^[i] x))) := by rw [← ih]
      rw [h1, h2, Finset.sum_range_succ, map_add, map_sum]
      have e1 : T ((T ^ k) x) = (T ^ (k+1)) x := by
        rw [pow_succ', Module.End.mul_apply]
      rw [e1, add_assoc]
      congr 1
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        rw [← Module.End.mul_apply, ← pow_succ']
        congr 3
        omega
      · simp
  · have hS : ∀ y, ‖S y‖ ≤ (a+b) * ‖y‖ := fun y => by
      calc ‖T y + f y‖ ≤ ‖T y‖ + ‖f y‖ := norm_add_le _ _
        _ ≤ a*‖y‖ + b*‖y‖ := add_le_add (hT y) (hf y)
        _ = (a+b) * ‖y‖ := by ring
    have hk : ∀ k : ℕ, ‖S^[k] x‖ ≤ (a+b)^k * ‖x‖ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', pow_succ]
        calc ‖S (S^[k] x)‖ ≤ (a+b) * ‖S^[k] x‖ := hS _
          _ ≤ (a+b) * ((a+b)^k * ‖x‖) := by gcongr
          _ = (a+b)^k * (a+b) * ‖x‖ := by ring
    have hlim : Filter.Tendsto (fun k : ℕ => (a+b)^k * ‖x‖) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) hab).mul_const ‖x‖
    exact squeeze_zero_norm hk hlim
