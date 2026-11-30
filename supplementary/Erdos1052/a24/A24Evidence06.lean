import A24TraceStates

namespace Erdos1052.Fifth73.Search.Evidence
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem closed5537 : runUniform 15 state5537 []=true := by
  apply combine_pruned state5537 13 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5531 : runUniform 16 state5531 []=true := by
  apply combine_pruned state5531 14 [(401, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,by simp⟩
    · change runUniform 15 (takeOrdered state5531 401 2) []=true
      rw [show takeOrdered state5531 401 2=state5537 from rfl]
      exact closed5537

theorem closed3551 : runUniform 16 state3551 []=true := by
  apply combine_pruned state3551 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed3077 : runUniform 17 state3077 []=true := by
  apply combine_pruned state3077 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed1493 : runUniform 17 state1493 []=true := by
  apply combine_pruned state1493 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed1425 : runUniform 17 state1425 []=true := by
  apply combine_pruned state1425 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed627 : runUniform 17 state627 []=true := by
  apply combine_pruned state627 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed621 : runUniform 17 state621 []=true := by
  apply combine_pruned state621 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed613 : runUniform 17 state613 []=true := by
  apply combine_pruned state613 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed601 : runUniform 17 state601 []=true := by
  apply combine_pruned state601 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed585 : runUniform 17 state585 []=true := by
  apply combine_pruned state585 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed540 : runUniform 16 state540 []=true := by
  apply combine_pruned state540 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed531 : runUniform 17 state531 []=true := by
  apply combine_pruned state531 15 [(401, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,by simp⟩
    · change runUniform 16 (takeOrdered state531 401 2) []=true
      rw [show takeOrdered state531 401 2=state540 from rfl]
      exact closed540

theorem closed530 : runUniform 18 state530 []=true := by
  apply combine_pruned state530 16 [(109, 2),(149, 2),(181, 2),(229, 2),(233, 2),(241, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,by simp⟩
    · change runUniform 17 (takeOrdered state530 109 2) []=true
      rw [show takeOrdered state530 109 2=state531 from rfl]
      exact closed531
    · change runUniform 17 (takeOrdered state530 149 2) []=true
      rw [show takeOrdered state530 149 2=state585 from rfl]
      exact closed585
    · change runUniform 17 (takeOrdered state530 181 2) []=true
      rw [show takeOrdered state530 181 2=state601 from rfl]
      exact closed601
    · change runUniform 17 (takeOrdered state530 229 2) []=true
      rw [show takeOrdered state530 229 2=state613 from rfl]
      exact closed613
    · change runUniform 17 (takeOrdered state530 233 2) []=true
      rw [show takeOrdered state530 233 2=state621 from rfl]
      exact closed621
    · change runUniform 17 (takeOrdered state530 241 2) []=true
      rw [show takeOrdered state530 241 2=state627 from rfl]
      exact closed627

theorem closed519 : runUniform 18 state519 []=true := by
  apply combine_pruned state519 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed464 : runUniform 17 state464 []=true := by
  apply combine_pruned state464 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed442 : runUniform 18 state442 []=true := by
  apply combine_pruned state442 16 [(941, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,by simp⟩
    · change runUniform 17 (takeOrdered state442 941 2) []=true
      rw [show takeOrdered state442 941 2=state464 from rfl]
      exact closed464

theorem closed441 : runUniform 19 state441 [101]=true := by
  apply combine_small state441 18 101 []
  · decide +kernel
  · intro _
    rw [show takeSmall state441 101 2=state442 from rfl]
    exact closed442
  · intro _
    rw [show takeSmall state441 101 4=state519 from rfl]
    exact closed519
  · rw [show skipSmall state441 101=state530 from rfl]
    exact closed530

end Erdos1052.Fifth73.Search.Evidence
