import A24TraceStates

namespace Erdos1052.Fifth73.Search.Evidence
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem closed5209 : runUniform 17 state5209 []=true := by
  apply combine_pruned state5209 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5146 : runUniform 17 state5146 []=true := by
  apply combine_pruned state5146 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5086 : runUniform 16 state5086 []=true := by
  apply combine_pruned state5086 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5066 : runUniform 16 state5066 []=true := by
  apply combine_pruned state5066 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5040 : runUniform 16 state5040 []=true := by
  apply combine_pruned state5040 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5009 : runUniform 16 state5009 []=true := by
  apply combine_pruned state5009 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed4972 : runUniform 16 state4972 []=true := by
  apply combine_pruned state4972 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed4934 : runUniform 16 state4934 []=true := by
  apply combine_pruned state4934 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed4899 : runUniform 16 state4899 []=true := by
  apply combine_pruned state4899 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed4898 : runUniform 17 state4898 []=true := by
  apply combine_pruned state4898 15 [(433, 2),(449, 2),(461, 2),(521, 2),(569, 2),(617, 2),(641, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,by simp⟩
    · change runUniform 16 (takeOrdered state4898 433 2) []=true
      rw [show takeOrdered state4898 433 2=state4899 from rfl]
      exact closed4899
    · change runUniform 16 (takeOrdered state4898 449 2) []=true
      rw [show takeOrdered state4898 449 2=state4934 from rfl]
      exact closed4934
    · change runUniform 16 (takeOrdered state4898 461 2) []=true
      rw [show takeOrdered state4898 461 2=state4972 from rfl]
      exact closed4972
    · change runUniform 16 (takeOrdered state4898 521 2) []=true
      rw [show takeOrdered state4898 521 2=state5009 from rfl]
      exact closed5009
    · change runUniform 16 (takeOrdered state4898 569 2) []=true
      rw [show takeOrdered state4898 569 2=state5040 from rfl]
      exact closed5040
    · change runUniform 16 (takeOrdered state4898 617 2) []=true
      rw [show takeOrdered state4898 617 2=state5066 from rfl]
      exact closed5066
    · change runUniform 16 (takeOrdered state4898 641 2) []=true
      rw [show takeOrdered state4898 641 2=state5086 from rfl]
      exact closed5086

theorem closed3327 : runUniform 18 state3327 []=true := by
  apply combine_pruned state3327 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2996 : runUniform 17 state2996 []=true := by
  apply combine_pruned state2996 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2001 : runUniform 17 state2001 []=true := by
  apply combine_pruned state2001 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed262 : runUniform 18 state262 []=true := by
  apply combine_pruned state262 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed259 : runUniform 19 state259 [101]=true := by
  apply combine_small state259 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state259 101=state262 from rfl]
    exact closed262

theorem closed249 : runUniform 18 state249 []=true := by
  apply combine_pruned state249 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed246 : runUniform 19 state246 [101]=true := by
  apply combine_small state246 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state246 101=state249 from rfl]
    exact closed249

theorem closed245 : runUniform 20 state245 [97,101]=true := by
  apply combine_small state245 19 97 [101]
  · decide +kernel
  · simp [show testSmall state245 97 2=false by decide +kernel]
  · intro _
    rw [show takeSmall state245 97 4=state246 from rfl]
    exact closed246
  · rw [show skipSmall state245 97=state259 from rfl]
    exact closed259

theorem closed242 : runUniform 21 state242 [89,97,101]=true := by
  apply combine_small state242 20 89 [97,101]
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state242 89=state245 from rfl]
    exact closed245

theorem closed239 : runUniform 22 state239 [61,89,97,101]=true := by
  apply combine_small state239 21 61 [89,97,101]
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state239 61=state242 from rfl]
    exact closed242

end Erdos1052.Fifth73.Search.Evidence
