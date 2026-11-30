import A24TraceStates

namespace Erdos1052.Fifth73.Search.Evidence
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem closed5947 : runUniform 16 state5947 []=true := by
  apply combine_pruned state5947 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5946 : runUniform 17 state5946 []=true := by
  apply combine_pruned state5946 15 [(241, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,by simp⟩
    · change runUniform 16 (takeOrdered state5946 241 2) []=true
      rw [show takeOrdered state5946 241 2=state5947 from rfl]
      exact closed5947

theorem closed5244 : runUniform 17 state5244 []=true := by
  apply combine_pruned state5244 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed4715 : runUniform 16 state4715 []=true := by
  apply combine_pruned state4715 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed4536 : runUniform 16 state4536 []=true := by
  apply combine_pruned state4536 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed3254 : runUniform 17 state3254 []=true := by
  apply combine_pruned state3254 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2606 : runUniform 17 state2606 []=true := by
  apply combine_pruned state2606 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2601 : runUniform 17 state2601 []=true := by
  apply combine_pruned state2601 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2594 : runUniform 17 state2594 []=true := by
  apply combine_pruned state2594 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2585 : runUniform 17 state2585 []=true := by
  apply combine_pruned state2585 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2572 : runUniform 17 state2572 []=true := by
  apply combine_pruned state2572 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2546 : runUniform 16 state2546 []=true := by
  apply combine_pruned state2546 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2536 : runUniform 17 state2536 []=true := by
  apply combine_pruned state2536 15 [(401, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,by simp⟩
    · change runUniform 16 (takeOrdered state2536 401 2) []=true
      rw [show takeOrdered state2536 401 2=state2546 from rfl]
      exact closed2546

theorem closed2535 : runUniform 18 state2535 []=true := by
  apply combine_pruned state2535 16 [(109, 2),(149, 2),(181, 2),(229, 2),(233, 2),(241, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,by simp⟩
    · change runUniform 17 (takeOrdered state2535 109 2) []=true
      rw [show takeOrdered state2535 109 2=state2536 from rfl]
      exact closed2536
    · change runUniform 17 (takeOrdered state2535 149 2) []=true
      rw [show takeOrdered state2535 149 2=state2572 from rfl]
      exact closed2572
    · change runUniform 17 (takeOrdered state2535 181 2) []=true
      rw [show takeOrdered state2535 181 2=state2585 from rfl]
      exact closed2585
    · change runUniform 17 (takeOrdered state2535 229 2) []=true
      rw [show takeOrdered state2535 229 2=state2594 from rfl]
      exact closed2594
    · change runUniform 17 (takeOrdered state2535 233 2) []=true
      rw [show takeOrdered state2535 233 2=state2601 from rfl]
      exact closed2601
    · change runUniform 17 (takeOrdered state2535 241 2) []=true
      rw [show takeOrdered state2535 241 2=state2606 from rfl]
      exact closed2606

theorem closed2525 : runUniform 18 state2525 []=true := by
  apply combine_pruned state2525 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2482 : runUniform 17 state2482 []=true := by
  apply combine_pruned state2482 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2453 : runUniform 17 state2453 []=true := by
  apply combine_pruned state2453 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2446 : runUniform 18 state2446 []=true := by
  apply combine_pruned state2446 16 [(401, 2),(421, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,?_ ,by simp⟩
    · change runUniform 17 (takeOrdered state2446 401 2) []=true
      rw [show takeOrdered state2446 401 2=state2453 from rfl]
      exact closed2453
    · change runUniform 17 (takeOrdered state2446 421 2) []=true
      rw [show takeOrdered state2446 421 2=state2482 from rfl]
      exact closed2482

theorem closed2445 : runUniform 19 state2445 [101]=true := by
  apply combine_small state2445 18 101 []
  · decide +kernel
  · intro _
    rw [show takeSmall state2445 101 2=state2446 from rfl]
    exact closed2446
  · intro _
    rw [show takeSmall state2445 101 4=state2525 from rfl]
    exact closed2525
  · rw [show skipSmall state2445 101=state2535 from rfl]
    exact closed2535

theorem closed2436 : runUniform 17 state2436 []=true := by
  apply combine_pruned state2436 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2429 : runUniform 17 state2429 []=true := by
  apply combine_pruned state2429 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2421 : runUniform 17 state2421 []=true := by
  apply combine_pruned state2421 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2398 : runUniform 17 state2398 []=true := by
  apply combine_pruned state2398 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2397 : runUniform 18 state2397 []=true := by
  apply combine_pruned state2397 16 [(109, 2),(181, 2),(229, 2),(233, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,?_ ,?_ ,?_ ,by simp⟩
    · change runUniform 17 (takeOrdered state2397 109 2) []=true
      rw [show takeOrdered state2397 109 2=state2398 from rfl]
      exact closed2398
    · change runUniform 17 (takeOrdered state2397 181 2) []=true
      rw [show takeOrdered state2397 181 2=state2421 from rfl]
      exact closed2421
    · change runUniform 17 (takeOrdered state2397 229 2) []=true
      rw [show takeOrdered state2397 229 2=state2429 from rfl]
      exact closed2429
    · change runUniform 17 (takeOrdered state2397 233 2) []=true
      rw [show takeOrdered state2397 233 2=state2436 from rfl]
      exact closed2436

theorem closed2367 : runUniform 18 state2367 []=true := by
  apply combine_pruned state2367 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2366 : runUniform 19 state2366 [101]=true := by
  apply combine_small state2366 18 101 []
  · decide +kernel
  · intro _
    rw [show takeSmall state2366 101 2=state2367 from rfl]
    exact closed2367
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state2366 101=state2397 from rfl]
    exact closed2397

theorem closed2365 : runUniform 20 state2365 [97,101]=true := by
  apply combine_small state2365 19 97 [101]
  · decide +kernel
  · simp [show testSmall state2365 97 2=false by decide +kernel]
  · intro _
    rw [show takeSmall state2365 97 4=state2366 from rfl]
    exact closed2366
  · rw [show skipSmall state2365 97=state2445 from rfl]
    exact closed2445

end Erdos1052.Fifth73.Search.Evidence
