import A24TraceStates

namespace Erdos1052.Fifth73.Search.Evidence
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem closed5912 : runUniform 16 state5912 []=true := by
  apply combine_pruned state5912 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5904 : runUniform 16 state5904 []=true := by
  apply combine_pruned state5904 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5894 : runUniform 16 state5894 []=true := by
  apply combine_pruned state5894 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5885 : runUniform 16 state5885 []=true := by
  apply combine_pruned state5885 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5873 : runUniform 16 state5873 []=true := by
  apply combine_pruned state5873 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5872 : runUniform 17 state5872 []=true := by
  apply combine_pruned state5872 15 [(229, 2),(233, 2),(241, 2),(269, 2),(281, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,by simp⟩
    · change runUniform 16 (takeOrdered state5872 229 2) []=true
      rw [show takeOrdered state5872 229 2=state5873 from rfl]
      exact closed5873
    · change runUniform 16 (takeOrdered state5872 233 2) []=true
      rw [show takeOrdered state5872 233 2=state5885 from rfl]
      exact closed5885
    · change runUniform 16 (takeOrdered state5872 241 2) []=true
      rw [show takeOrdered state5872 241 2=state5894 from rfl]
      exact closed5894
    · change runUniform 16 (takeOrdered state5872 269 2) []=true
      rw [show takeOrdered state5872 269 2=state5904 from rfl]
      exact closed5904
    · change runUniform 16 (takeOrdered state5872 281 2) []=true
      rw [show takeOrdered state5872 281 2=state5912 from rfl]
      exact closed5912

theorem closed4192 : runUniform 16 state4192 []=true := by
  apply combine_pruned state4192 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed4190 : runUniform 17 state4190 []=true := by
  apply combine_pruned state4190 15 [(401, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,by simp⟩
    · change runUniform 16 (takeOrdered state4190 401 2) []=true
      rw [show takeOrdered state4190 401 2=state4192 from rfl]
      exact closed4192

theorem closed4054 : runUniform 16 state4054 []=true := by
  apply combine_pruned state4054 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed4037 : runUniform 17 state4037 []=true := by
  apply combine_pruned state4037 15 [(941, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,by simp⟩
    · change runUniform 16 (takeOrdered state4037 941 2) []=true
      rw [show takeOrdered state4037 941 2=state4054 from rfl]
      exact closed4054

theorem closed3234 : runUniform 17 state3234 []=true := by
  apply combine_pruned state3234 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed3184 : runUniform 17 state3184 []=true := by
  apply combine_pruned state3184 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed1975 : runUniform 16 state1975 []=true := by
  apply combine_pruned state1975 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed1966 : runUniform 16 state1966 []=true := by
  apply combine_pruned state1966 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed1955 : runUniform 16 state1955 []=true := by
  apply combine_pruned state1955 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed1954 : runUniform 17 state1954 []=true := by
  apply combine_pruned state1954 15 [(229, 2),(233, 2),(241, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,?_ ,?_ ,by simp⟩
    · change runUniform 16 (takeOrdered state1954 229 2) []=true
      rw [show takeOrdered state1954 229 2=state1955 from rfl]
      exact closed1955
    · change runUniform 16 (takeOrdered state1954 233 2) []=true
      rw [show takeOrdered state1954 233 2=state1966 from rfl]
      exact closed1966
    · change runUniform 16 (takeOrdered state1954 241 2) []=true
      rw [show takeOrdered state1954 241 2=state1975 from rfl]
      exact closed1975

theorem closed1917 : runUniform 16 state1917 []=true := by
  apply combine_pruned state1917 14 []
  · decide +kernel
  · decide +kernel
  · simp

end Erdos1052.Fifth73.Search.Evidence
