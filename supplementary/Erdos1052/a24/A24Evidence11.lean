import A24TraceStates

namespace Erdos1052.Fifth73.Search.Evidence
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem closed5969 : runUniform 17 state5969 []=true := by
  apply combine_pruned state5969 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5716 : runUniform 15 state5716 []=true := by
  apply combine_pruned state5716 13 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5697 : runUniform 15 state5697 []=true := by
  apply combine_pruned state5697 13 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5696 : runUniform 16 state5696 []=true := by
  apply combine_pruned state5696 14 [(409, 2),(433, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,?_ ,by simp⟩
    · change runUniform 15 (takeOrdered state5696 409 2) []=true
      rw [show takeOrdered state5696 409 2=state5697 from rfl]
      exact closed5697
    · change runUniform 15 (takeOrdered state5696 433 2) []=true
      rw [show takeOrdered state5696 433 2=state5716 from rfl]
      exact closed5716

theorem closed5124 : runUniform 17 state5124 []=true := by
  apply combine_pruned state5124 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed4685 : runUniform 16 state4685 []=true := by
  apply combine_pruned state4685 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed4358 : runUniform 16 state4358 []=true := by
  apply combine_pruned state4358 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed4301 : runUniform 16 state4301 []=true := by
  apply combine_pruned state4301 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed4299 : runUniform 17 state4299 []=true := by
  apply combine_pruned state4299 15 [(401, 2),(421, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,?_ ,by simp⟩
    · change runUniform 16 (takeOrdered state4299 401 2) []=true
      rw [show takeOrdered state4299 401 2=state4301 from rfl]
      exact closed4301
    · change runUniform 16 (takeOrdered state4299 421 2) []=true
      rw [show takeOrdered state4299 421 2=state4358 from rfl]
      exact closed4358

theorem closed3638 : runUniform 16 state3638 []=true := by
  apply combine_pruned state3638 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed3637 : runUniform 17 state3637 []=true := by
  apply combine_pruned state3637 15 [(233, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,by simp⟩
    · change runUniform 16 (takeOrdered state3637 233 2) []=true
      rw [show takeOrdered state3637 233 2=state3638 from rfl]
      exact closed3638

theorem closed3532 : runUniform 16 state3532 []=true := by
  apply combine_pruned state3532 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2111 : runUniform 18 state2111 []=true := by
  apply combine_pruned state2111 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2107 : runUniform 18 state2107 []=true := by
  apply combine_pruned state2107 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2106 : runUniform 19 state2106 [101]=true := by
  apply combine_small state2106 18 101 []
  · decide +kernel
  · intro _
    rw [show takeSmall state2106 101 2=state2107 from rfl]
    exact closed2107
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state2106 101=state2111 from rfl]
    exact closed2111

theorem closed2104 : runUniform 20 state2104 [97,101]=true := by
  apply combine_small state2104 19 97 [101]
  · decide +kernel
  · simp [show testSmall state2104 97 2=false by decide +kernel]
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state2104 97=state2106 from rfl]
    exact closed2106

theorem closed2100 : runUniform 18 state2100 []=true := by
  apply combine_pruned state2100 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2096 : runUniform 18 state2096 []=true := by
  apply combine_pruned state2096 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2095 : runUniform 19 state2095 [101]=true := by
  apply combine_small state2095 18 101 []
  · decide +kernel
  · intro _
    rw [show takeSmall state2095 101 2=state2096 from rfl]
    exact closed2096
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state2095 101=state2100 from rfl]
    exact closed2100

theorem closed2092 : runUniform 18 state2092 []=true := by
  apply combine_pruned state2092 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2089 : runUniform 19 state2089 [101]=true := by
  apply combine_small state2089 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state2089 101=state2092 from rfl]
    exact closed2092

theorem closed2088 : runUniform 20 state2088 [97,101]=true := by
  apply combine_small state2088 19 97 [101]
  · decide +kernel
  · simp [show testSmall state2088 97 2=false by decide +kernel]
  · intro _
    rw [show takeSmall state2088 97 4=state2089 from rfl]
    exact closed2089
  · rw [show skipSmall state2088 97=state2095 from rfl]
    exact closed2095

theorem closed2087 : runUniform 21 state2087 [89,97,101]=true := by
  apply combine_small state2087 20 89 [97,101]
  · decide +kernel
  · intro _
    rw [show takeSmall state2087 89 2=state2088 from rfl]
    exact closed2088
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state2087 89=state2104 from rfl]
    exact closed2104

theorem closed2083 : runUniform 21 state2083 [89,97,101]=true := by
  apply combine_small state2083 20 89 [97,101]
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · apply earlyClose_sound
    decide +kernel

theorem closed2079 : runUniform 17 state2079 []=true := by
  apply combine_pruned state2079 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2078 : runUniform 18 state2078 []=true := by
  apply combine_pruned state2078 16 [(109, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,by simp⟩
    · change runUniform 17 (takeOrdered state2078 109 2) []=true
      rw [show takeOrdered state2078 109 2=state2079 from rfl]
      exact closed2079

theorem closed2075 : runUniform 18 state2075 []=true := by
  apply combine_pruned state2075 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2071 : runUniform 18 state2071 []=true := by
  apply combine_pruned state2071 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2070 : runUniform 19 state2070 [101]=true := by
  apply combine_small state2070 18 101 []
  · decide +kernel
  · intro _
    rw [show takeSmall state2070 101 2=state2071 from rfl]
    exact closed2071
  · intro _
    rw [show takeSmall state2070 101 4=state2075 from rfl]
    exact closed2075
  · rw [show skipSmall state2070 101=state2078 from rfl]
    exact closed2078

theorem closed2067 : runUniform 18 state2067 []=true := by
  apply combine_pruned state2067 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2064 : runUniform 19 state2064 [101]=true := by
  apply combine_small state2064 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state2064 101=state2067 from rfl]
    exact closed2067

theorem closed2063 : runUniform 20 state2063 [97,101]=true := by
  apply combine_small state2063 19 97 [101]
  · decide +kernel
  · simp [show testSmall state2063 97 2=false by decide +kernel]
  · intro _
    rw [show takeSmall state2063 97 4=state2064 from rfl]
    exact closed2064
  · rw [show skipSmall state2063 97=state2070 from rfl]
    exact closed2070

theorem closed2060 : runUniform 18 state2060 []=true := by
  apply combine_pruned state2060 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2057 : runUniform 19 state2057 [101]=true := by
  apply combine_small state2057 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state2057 101=state2060 from rfl]
    exact closed2060

theorem closed2055 : runUniform 20 state2055 [97,101]=true := by
  apply combine_small state2055 19 97 [101]
  · decide +kernel
  · simp [show testSmall state2055 97 2=false by decide +kernel]
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state2055 97=state2057 from rfl]
    exact closed2057

theorem closed2051 : runUniform 18 state2051 []=true := by
  apply combine_pruned state2051 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2048 : runUniform 19 state2048 [101]=true := by
  apply combine_small state2048 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state2048 101=state2051 from rfl]
    exact closed2051

theorem closed2044 : runUniform 18 state2044 []=true := by
  apply combine_pruned state2044 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2041 : runUniform 19 state2041 [101]=true := by
  apply combine_small state2041 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state2041 101=state2044 from rfl]
    exact closed2044

theorem closed2040 : runUniform 20 state2040 [97,101]=true := by
  apply combine_small state2040 19 97 [101]
  · decide +kernel
  · simp [show testSmall state2040 97 2=false by decide +kernel]
  · intro _
    rw [show takeSmall state2040 97 4=state2041 from rfl]
    exact closed2041
  · rw [show skipSmall state2040 97=state2048 from rfl]
    exact closed2048

theorem closed2039 : runUniform 21 state2039 [89,97,101]=true := by
  apply combine_small state2039 20 89 [97,101]
  · decide +kernel
  · intro _
    rw [show takeSmall state2039 89 2=state2040 from rfl]
    exact closed2040
  · intro _
    rw [show takeSmall state2039 89 4=state2055 from rfl]
    exact closed2055
  · rw [show skipSmall state2039 89=state2063 from rfl]
    exact closed2063

theorem closed2038 : runUniform 22 state2038 [61,89,97,101]=true := by
  apply combine_small state2038 21 61 [89,97,101]
  · decide +kernel
  · intro _
    rw [show takeSmall state2038 61 2=state2039 from rfl]
    exact closed2039
  · intro _
    rw [show takeSmall state2038 61 4=state2083 from rfl]
    exact closed2083
  · rw [show skipSmall state2038 61=state2087 from rfl]
    exact closed2087

theorem closed2034 : runUniform 21 state2034 [89,97,101]=true := by
  apply combine_small state2034 20 89 [97,101]
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · apply earlyClose_sound
    decide +kernel

theorem closed2029 : runUniform 21 state2029 [89,97,101]=true := by
  apply combine_small state2029 20 89 [97,101]
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · apply earlyClose_sound
    decide +kernel

theorem closed2028 : runUniform 22 state2028 [61,89,97,101]=true := by
  apply combine_small state2028 21 61 [89,97,101]
  · decide +kernel
  · intro _
    rw [show takeSmall state2028 61 2=state2029 from rfl]
    exact closed2029
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state2028 61=state2034 from rfl]
    exact closed2034

theorem closed2027 : runUniform 23 state2027 [53,61,89,97,101]=true := by
  apply combine_small state2027 22 53 [61,89,97,101]
  · decide +kernel
  · simp [show testSmall state2027 53 2=false by decide +kernel]
  · intro _
    rw [show takeSmall state2027 53 4=state2028 from rfl]
    exact closed2028
  · rw [show skipSmall state2027 53=state2038 from rfl]
    exact closed2038

end Erdos1052.Fifth73.Search.Evidence
