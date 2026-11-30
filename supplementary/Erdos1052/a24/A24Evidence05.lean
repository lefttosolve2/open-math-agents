import A24TraceStates

namespace Erdos1052.Fifth73.Search.Evidence
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem closed6000 : runUniform 18 state6000 []=true := by
  apply combine_pruned state6000 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5997 : runUniform 19 state5997 [101]=true := by
  apply combine_small state5997 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state5997 101=state6000 from rfl]
    exact closed6000

theorem closed5995 : runUniform 20 state5995 [97,101]=true := by
  apply combine_small state5995 19 97 [101]
  · decide +kernel
  · simp [show testSmall state5995 97 2=false by decide +kernel]
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state5995 97=state5997 from rfl]
    exact closed5997

theorem closed5992 : runUniform 21 state5992 [89,97,101]=true := by
  apply combine_small state5992 20 89 [97,101]
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state5992 89=state5995 from rfl]
    exact closed5995

theorem closed5988 : runUniform 18 state5988 []=true := by
  apply combine_pruned state5988 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5983 : runUniform 18 state5983 []=true := by
  apply combine_pruned state5983 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5982 : runUniform 19 state5982 [101]=true := by
  apply combine_small state5982 18 101 []
  · decide +kernel
  · intro _
    rw [show takeSmall state5982 101 2=state5983 from rfl]
    exact closed5983
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state5982 101=state5988 from rfl]
    exact closed5988

theorem closed5980 : runUniform 20 state5980 [97,101]=true := by
  apply combine_small state5980 19 97 [101]
  · decide +kernel
  · simp [show testSmall state5980 97 2=false by decide +kernel]
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state5980 97=state5982 from rfl]
    exact closed5982

theorem closed5977 : runUniform 21 state5977 [89,97,101]=true := by
  apply combine_small state5977 20 89 [97,101]
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state5977 89=state5980 from rfl]
    exact closed5980

theorem closed5976 : runUniform 22 state5976 [61,89,97,101]=true := by
  apply combine_small state5976 21 61 [89,97,101]
  · decide +kernel
  · intro _
    rw [show takeSmall state5976 61 2=state5977 from rfl]
    exact closed5977
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state5976 61=state5992 from rfl]
    exact closed5992

theorem closed5974 : runUniform 23 state5974 [53,61,89,97,101]=true := by
  apply combine_small state5974 22 53 [61,89,97,101]
  · decide +kernel
  · simp [show testSmall state5974 53 2=false by decide +kernel]
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state5974 53=state5976 from rfl]
    exact closed5976

theorem closed5780 : runUniform 16 state5780 []=true := by
  apply combine_pruned state5780 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed4744 : runUniform 16 state4744 []=true := by
  apply combine_pruned state4744 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed4614 : runUniform 16 state4614 []=true := by
  apply combine_pruned state4614 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2355 : runUniform 18 state2355 []=true := by
  apply combine_pruned state2355 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2352 : runUniform 19 state2352 [101]=true := by
  apply combine_small state2352 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state2352 101=state2355 from rfl]
    exact closed2355

theorem closed2350 : runUniform 20 state2350 [97,101]=true := by
  apply combine_small state2350 19 97 [101]
  · decide +kernel
  · simp [show testSmall state2350 97 2=false by decide +kernel]
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state2350 97=state2352 from rfl]
    exact closed2352

theorem closed1602 : runUniform 16 state1602 []=true := by
  apply combine_pruned state1602 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed1144 : runUniform 17 state1144 []=true := by
  apply combine_pruned state1144 15 []
  · decide +kernel
  · decide +kernel
  · simp

end Erdos1052.Fifth73.Search.Evidence
