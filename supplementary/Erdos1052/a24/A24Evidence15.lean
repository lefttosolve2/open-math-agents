import A24TraceStates

namespace Erdos1052.Fifth73.Search.Evidence
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem closed5261 : runUniform 17 state5261 []=true := by
  apply combine_pruned state5261 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed3448 : runUniform 16 state3448 []=true := by
  apply combine_pruned state3448 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed3339 : runUniform 16 state3339 []=true := by
  apply combine_pruned state3339 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed3275 : runUniform 17 state3275 []=true := by
  apply combine_pruned state3275 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed3042 : runUniform 17 state3042 []=true := by
  apply combine_pruned state3042 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2716 : runUniform 17 state2716 []=true := by
  apply combine_pruned state2716 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2711 : runUniform 17 state2711 []=true := by
  apply combine_pruned state2711 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2704 : runUniform 17 state2704 []=true := by
  apply combine_pruned state2704 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2695 : runUniform 17 state2695 []=true := by
  apply combine_pruned state2695 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2671 : runUniform 17 state2671 []=true := by
  apply combine_pruned state2671 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2670 : runUniform 18 state2670 []=true := by
  apply combine_pruned state2670 16 [(109, 2),(181, 2),(229, 2),(233, 2),(241, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,by simp⟩
    · change runUniform 17 (takeOrdered state2670 109 2) []=true
      rw [show takeOrdered state2670 109 2=state2671 from rfl]
      exact closed2671
    · change runUniform 17 (takeOrdered state2670 181 2) []=true
      rw [show takeOrdered state2670 181 2=state2695 from rfl]
      exact closed2695
    · change runUniform 17 (takeOrdered state2670 229 2) []=true
      rw [show takeOrdered state2670 229 2=state2704 from rfl]
      exact closed2704
    · change runUniform 17 (takeOrdered state2670 233 2) []=true
      rw [show takeOrdered state2670 233 2=state2711 from rfl]
      exact closed2711
    · change runUniform 17 (takeOrdered state2670 241 2) []=true
      rw [show takeOrdered state2670 241 2=state2716 from rfl]
      exact closed2716

theorem closed2660 : runUniform 18 state2660 []=true := by
  apply combine_pruned state2660 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2631 : runUniform 18 state2631 []=true := by
  apply combine_pruned state2631 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2630 : runUniform 19 state2630 [101]=true := by
  apply combine_small state2630 18 101 []
  · decide +kernel
  · intro _
    rw [show takeSmall state2630 101 2=state2631 from rfl]
    exact closed2631
  · intro _
    rw [show takeSmall state2630 101 4=state2660 from rfl]
    exact closed2660
  · rw [show skipSmall state2630 101=state2670 from rfl]
    exact closed2670

theorem closed2620 : runUniform 18 state2620 []=true := by
  apply combine_pruned state2620 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2617 : runUniform 19 state2617 [101]=true := by
  apply combine_small state2617 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state2617 101=state2620 from rfl]
    exact closed2620

theorem closed2616 : runUniform 20 state2616 [97,101]=true := by
  apply combine_small state2616 19 97 [101]
  · decide +kernel
  · simp [show testSmall state2616 97 2=false by decide +kernel]
  · intro _
    rw [show takeSmall state2616 97 4=state2617 from rfl]
    exact closed2617
  · rw [show skipSmall state2616 97=state2630 from rfl]
    exact closed2630

theorem closed1200 : runUniform 17 state1200 []=true := by
  apply combine_pruned state1200 15 []
  · decide +kernel
  · decide +kernel
  · simp

end Erdos1052.Fifth73.Search.Evidence
