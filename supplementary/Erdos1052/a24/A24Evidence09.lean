import A24TraceStates

namespace Erdos1052.Fifth73.Search.Evidence
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem closed5938 : runUniform 16 state5938 []=true := by
  apply combine_pruned state5938 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5931 : runUniform 16 state5931 []=true := by
  apply combine_pruned state5931 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5924 : runUniform 16 state5924 []=true := by
  apply combine_pruned state5924 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5923 : runUniform 17 state5923 []=true := by
  apply combine_pruned state5923 15 [(233, 2),(241, 2),(269, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,?_ ,?_ ,by simp⟩
    · change runUniform 16 (takeOrdered state5923 233 2) []=true
      rw [show takeOrdered state5923 233 2=state5924 from rfl]
      exact closed5924
    · change runUniform 16 (takeOrdered state5923 241 2) []=true
      rw [show takeOrdered state5923 241 2=state5931 from rfl]
      exact closed5931
    · change runUniform 16 (takeOrdered state5923 269 2) []=true
      rw [show takeOrdered state5923 269 2=state5938 from rfl]
      exact closed5938

theorem closed4445 : runUniform 16 state4445 []=true := by
  apply combine_pruned state4445 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed3758 : runUniform 16 state3758 []=true := by
  apply combine_pruned state3758 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed3654 : runUniform 17 state3654 []=true := by
  apply combine_pruned state3654 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed3296 : runUniform 17 state3296 []=true := by
  apply combine_pruned state3296 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed1990 : runUniform 16 state1990 []=true := by
  apply combine_pruned state1990 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed1989 : runUniform 17 state1989 []=true := by
  apply combine_pruned state1989 15 [(233, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,by simp⟩
    · change runUniform 16 (takeOrdered state1989 233 2) []=true
      rw [show takeOrdered state1989 233 2=state1990 from rfl]
      exact closed1990

theorem closed1325 : runUniform 16 state1325 []=true := by
  apply combine_pruned state1325 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed1323 : runUniform 17 state1323 []=true := by
  apply combine_pruned state1323 15 [(421, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,by simp⟩
    · change runUniform 16 (takeOrdered state1323 421 2) []=true
      rw [show takeOrdered state1323 421 2=state1325 from rfl]
      exact closed1325

theorem closed755 : runUniform 18 state755 []=true := by
  apply combine_pruned state755 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed752 : runUniform 19 state752 [101]=true := by
  apply combine_small state752 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state752 101=state755 from rfl]
    exact closed755

theorem closed742 : runUniform 18 state742 []=true := by
  apply combine_pruned state742 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed739 : runUniform 19 state739 [101]=true := by
  apply combine_small state739 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state739 101=state742 from rfl]
    exact closed742

theorem closed738 : runUniform 20 state738 [97,101]=true := by
  apply combine_small state738 19 97 [101]
  · decide +kernel
  · simp [show testSmall state738 97 2=false by decide +kernel]
  · intro _
    rw [show takeSmall state738 97 4=state739 from rfl]
    exact closed739
  · rw [show skipSmall state738 97=state752 from rfl]
    exact closed752

theorem closed735 : runUniform 21 state735 [89,97,101]=true := by
  apply combine_small state735 20 89 [97,101]
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state735 89=state738 from rfl]
    exact closed738

theorem closed732 : runUniform 22 state732 [61,89,97,101]=true := by
  apply combine_small state732 21 61 [89,97,101]
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state732 61=state735 from rfl]
    exact closed735

end Erdos1052.Fifth73.Search.Evidence
