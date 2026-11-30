import A24TraceStates

namespace Erdos1052.Fifth73.Search.Evidence
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem closed5957 : runUniform 16 state5957 []=true := by
  apply combine_pruned state5957 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5956 : runUniform 17 state5956 []=true := by
  apply combine_pruned state5956 15 [(269, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,by simp⟩
    · change runUniform 16 (takeOrdered state5956 269 2) []=true
      rw [show takeOrdered state5956 269 2=state5957 from rfl]
      exact closed5957

theorem closed5169 : runUniform 17 state5169 []=true := by
  apply combine_pruned state5169 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed3503 : runUniform 16 state3503 []=true := by
  apply combine_pruned state3503 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2943 : runUniform 17 state2943 []=true := by
  apply combine_pruned state2943 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed1903 : runUniform 16 state1903 []=true := by
  apply combine_pruned state1903 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed1249 : runUniform 17 state1249 []=true := by
  apply combine_pruned state1249 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed958 : runUniform 17 state958 []=true := by
  apply combine_pruned state958 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed935 : runUniform 17 state935 []=true := by
  apply combine_pruned state935 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed934 : runUniform 18 state934 []=true := by
  apply combine_pruned state934 16 [(109, 2),(181, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,?_ ,by simp⟩
    · change runUniform 17 (takeOrdered state934 109 2) []=true
      rw [show takeOrdered state934 109 2=state935 from rfl]
      exact closed935
    · change runUniform 17 (takeOrdered state934 181 2) []=true
      rw [show takeOrdered state934 181 2=state958 from rfl]
      exact closed958

theorem closed924 : runUniform 18 state924 []=true := by
  apply combine_pruned state924 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed896 : runUniform 18 state896 []=true := by
  apply combine_pruned state896 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed895 : runUniform 19 state895 [101]=true := by
  apply combine_small state895 18 101 []
  · decide +kernel
  · intro _
    rw [show takeSmall state895 101 2=state896 from rfl]
    exact closed896
  · intro _
    rw [show takeSmall state895 101 4=state924 from rfl]
    exact closed924
  · rw [show skipSmall state895 101=state934 from rfl]
    exact closed934

theorem closed885 : runUniform 18 state885 []=true := by
  apply combine_pruned state885 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed882 : runUniform 19 state882 [101]=true := by
  apply combine_small state882 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state882 101=state885 from rfl]
    exact closed885

theorem closed881 : runUniform 20 state881 [97,101]=true := by
  apply combine_small state881 19 97 [101]
  · decide +kernel
  · simp [show testSmall state881 97 2=false by decide +kernel]
  · intro _
    rw [show takeSmall state881 97 4=state882 from rfl]
    exact closed882
  · rw [show skipSmall state881 97=state895 from rfl]
    exact closed895

theorem closed870 : runUniform 17 state870 []=true := by
  apply combine_pruned state870 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed861 : runUniform 17 state861 []=true := by
  apply combine_pruned state861 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed838 : runUniform 17 state838 []=true := by
  apply combine_pruned state838 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed837 : runUniform 18 state837 []=true := by
  apply combine_pruned state837 16 [(109, 2),(181, 2),(233, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,?_ ,?_ ,by simp⟩
    · change runUniform 17 (takeOrdered state837 109 2) []=true
      rw [show takeOrdered state837 109 2=state838 from rfl]
      exact closed838
    · change runUniform 17 (takeOrdered state837 181 2) []=true
      rw [show takeOrdered state837 181 2=state861 from rfl]
      exact closed861
    · change runUniform 17 (takeOrdered state837 233 2) []=true
      rw [show takeOrdered state837 233 2=state870 from rfl]
      exact closed870

theorem closed827 : runUniform 18 state827 []=true := by
  apply combine_pruned state827 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed799 : runUniform 18 state799 []=true := by
  apply combine_pruned state799 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed798 : runUniform 19 state798 [101]=true := by
  apply combine_small state798 18 101 []
  · decide +kernel
  · intro _
    rw [show takeSmall state798 101 2=state799 from rfl]
    exact closed799
  · intro _
    rw [show takeSmall state798 101 4=state827 from rfl]
    exact closed827
  · rw [show skipSmall state798 101=state837 from rfl]
    exact closed837

theorem closed788 : runUniform 18 state788 []=true := by
  apply combine_pruned state788 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed785 : runUniform 19 state785 [101]=true := by
  apply combine_small state785 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state785 101=state788 from rfl]
    exact closed788

theorem closed784 : runUniform 20 state784 [97,101]=true := by
  apply combine_small state784 19 97 [101]
  · decide +kernel
  · simp [show testSmall state784 97 2=false by decide +kernel]
  · intro _
    rw [show takeSmall state784 97 4=state785 from rfl]
    exact closed785
  · rw [show skipSmall state784 97=state798 from rfl]
    exact closed798

theorem closed774 : runUniform 18 state774 []=true := by
  apply combine_pruned state774 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed771 : runUniform 19 state771 [101]=true := by
  apply combine_small state771 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state771 101=state774 from rfl]
    exact closed774

theorem closed769 : runUniform 20 state769 [97,101]=true := by
  apply combine_small state769 19 97 [101]
  · decide +kernel
  · simp [show testSmall state769 97 2=false by decide +kernel]
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state769 97=state771 from rfl]
    exact closed771

theorem closed767 : runUniform 21 state767 [89,97,101]=true := by
  apply combine_small state767 20 89 [97,101]
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    rw [show takeSmall state767 89 4=state769 from rfl]
    exact closed769
  · rw [show skipSmall state767 89=state784 from rfl]
    exact closed784

end Erdos1052.Fifth73.Search.Evidence
