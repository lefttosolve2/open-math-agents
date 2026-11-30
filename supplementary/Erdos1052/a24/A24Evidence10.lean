import A24TraceStates

namespace Erdos1052.Fifth73.Search.Evidence
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem closed6149 : runUniform 17 state6149 []=true := by
  apply combine_pruned state6149 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed6148 : runUniform 18 state6148 []=true := by
  apply combine_pruned state6148 16 [(109, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,by simp⟩
    · change runUniform 17 (takeOrdered state6148 109 2) []=true
      rw [show takeOrdered state6148 109 2=state6149 from rfl]
      exact closed6149

theorem closed6146 : runUniform 18 state6146 []=true := by
  apply combine_pruned state6146 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed6143 : runUniform 17 state6143 []=true := by
  apply combine_pruned state6143 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed6142 : runUniform 18 state6142 []=true := by
  apply combine_pruned state6142 16 [(109, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,by simp⟩
    · change runUniform 17 (takeOrdered state6142 109 2) []=true
      rw [show takeOrdered state6142 109 2=state6143 from rfl]
      exact closed6143

theorem closed6141 : runUniform 19 state6141 [101]=true := by
  apply combine_small state6141 18 101 []
  · decide +kernel
  · intro _
    rw [show takeSmall state6141 101 2=state6142 from rfl]
    exact closed6142
  · intro _
    rw [show takeSmall state6141 101 4=state6146 from rfl]
    exact closed6146
  · rw [show skipSmall state6141 101=state6148 from rfl]
    exact closed6148

theorem closed6139 : runUniform 18 state6139 []=true := by
  apply combine_pruned state6139 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed6135 : runUniform 18 state6135 []=true := by
  apply combine_pruned state6135 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed6134 : runUniform 19 state6134 [101]=true := by
  apply combine_small state6134 18 101 []
  · decide +kernel
  · intro _
    rw [show takeSmall state6134 101 2=state6135 from rfl]
    exact closed6135
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state6134 101=state6139 from rfl]
    exact closed6139

theorem closed6133 : runUniform 20 state6133 [97,101]=true := by
  apply combine_small state6133 19 97 [101]
  · decide +kernel
  · simp [show testSmall state6133 97 2=false by decide +kernel]
  · intro _
    rw [show takeSmall state6133 97 4=state6134 from rfl]
    exact closed6134
  · rw [show skipSmall state6133 97=state6141 from rfl]
    exact closed6141

theorem closed6131 : runUniform 18 state6131 []=true := by
  apply combine_pruned state6131 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed6128 : runUniform 19 state6128 [101]=true := by
  apply combine_small state6128 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state6128 101=state6131 from rfl]
    exact closed6131

theorem closed6126 : runUniform 20 state6126 [97,101]=true := by
  apply combine_small state6126 19 97 [101]
  · decide +kernel
  · simp [show testSmall state6126 97 2=false by decide +kernel]
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state6126 97=state6128 from rfl]
    exact closed6128

theorem closed6123 : runUniform 17 state6123 []=true := by
  apply combine_pruned state6123 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed6122 : runUniform 18 state6122 []=true := by
  apply combine_pruned state6122 16 [(109, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,by simp⟩
    · change runUniform 17 (takeOrdered state6122 109 2) []=true
      rw [show takeOrdered state6122 109 2=state6123 from rfl]
      exact closed6123

theorem closed6119 : runUniform 18 state6119 []=true := by
  apply combine_pruned state6119 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed6116 : runUniform 18 state6116 []=true := by
  apply combine_pruned state6116 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed6115 : runUniform 19 state6115 [101]=true := by
  apply combine_small state6115 18 101 []
  · decide +kernel
  · intro _
    rw [show takeSmall state6115 101 2=state6116 from rfl]
    exact closed6116
  · intro _
    rw [show takeSmall state6115 101 4=state6119 from rfl]
    exact closed6119
  · rw [show skipSmall state6115 101=state6122 from rfl]
    exact closed6122

theorem closed6112 : runUniform 18 state6112 []=true := by
  apply combine_pruned state6112 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed6108 : runUniform 18 state6108 []=true := by
  apply combine_pruned state6108 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed6107 : runUniform 19 state6107 [101]=true := by
  apply combine_small state6107 18 101 []
  · decide +kernel
  · intro _
    rw [show takeSmall state6107 101 2=state6108 from rfl]
    exact closed6108
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state6107 101=state6112 from rfl]
    exact closed6112

theorem closed6106 : runUniform 20 state6106 [97,101]=true := by
  apply combine_small state6106 19 97 [101]
  · decide +kernel
  · simp [show testSmall state6106 97 2=false by decide +kernel]
  · intro _
    rw [show takeSmall state6106 97 4=state6107 from rfl]
    exact closed6107
  · rw [show skipSmall state6106 97=state6115 from rfl]
    exact closed6115

theorem closed6105 : runUniform 21 state6105 [89,97,101]=true := by
  apply combine_small state6105 20 89 [97,101]
  · decide +kernel
  · intro _
    rw [show takeSmall state6105 89 2=state6106 from rfl]
    exact closed6106
  · intro _
    rw [show takeSmall state6105 89 4=state6126 from rfl]
    exact closed6126
  · rw [show skipSmall state6105 89=state6133 from rfl]
    exact closed6133

theorem closed6103 : runUniform 18 state6103 []=true := by
  apply combine_pruned state6103 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed6099 : runUniform 18 state6099 []=true := by
  apply combine_pruned state6099 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed6098 : runUniform 19 state6098 [101]=true := by
  apply combine_small state6098 18 101 []
  · decide +kernel
  · intro _
    rw [show takeSmall state6098 101 2=state6099 from rfl]
    exact closed6099
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state6098 101=state6103 from rfl]
    exact closed6103

theorem closed6096 : runUniform 20 state6096 [97,101]=true := by
  apply combine_small state6096 19 97 [101]
  · decide +kernel
  · simp [show testSmall state6096 97 2=false by decide +kernel]
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state6096 97=state6098 from rfl]
    exact closed6098

theorem closed6092 : runUniform 18 state6092 []=true := by
  apply combine_pruned state6092 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed6089 : runUniform 19 state6089 [101]=true := by
  apply combine_small state6089 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state6089 101=state6092 from rfl]
    exact closed6092

theorem closed6087 : runUniform 20 state6087 [97,101]=true := by
  apply combine_small state6087 19 97 [101]
  · decide +kernel
  · simp [show testSmall state6087 97 2=false by decide +kernel]
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state6087 97=state6089 from rfl]
    exact closed6089

theorem closed6086 : runUniform 21 state6086 [89,97,101]=true := by
  apply combine_small state6086 20 89 [97,101]
  · decide +kernel
  · intro _
    rw [show takeSmall state6086 89 2=state6087 from rfl]
    exact closed6087
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state6086 89=state6096 from rfl]
    exact closed6096

theorem closed6081 : runUniform 17 state6081 []=true := by
  apply combine_pruned state6081 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed6080 : runUniform 18 state6080 []=true := by
  apply combine_pruned state6080 16 [(109, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,by simp⟩
    · change runUniform 17 (takeOrdered state6080 109 2) []=true
      rw [show takeOrdered state6080 109 2=state6081 from rfl]
      exact closed6081

theorem closed6077 : runUniform 18 state6077 []=true := by
  apply combine_pruned state6077 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed6072 : runUniform 17 state6072 []=true := by
  apply combine_pruned state6072 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed6071 : runUniform 18 state6071 []=true := by
  apply combine_pruned state6071 16 [(109, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,by simp⟩
    · change runUniform 17 (takeOrdered state6071 109 2) []=true
      rw [show takeOrdered state6071 109 2=state6072 from rfl]
      exact closed6072

theorem closed6070 : runUniform 19 state6070 [101]=true := by
  apply combine_small state6070 18 101 []
  · decide +kernel
  · intro _
    rw [show takeSmall state6070 101 2=state6071 from rfl]
    exact closed6071
  · intro _
    rw [show takeSmall state6070 101 4=state6077 from rfl]
    exact closed6077
  · rw [show skipSmall state6070 101=state6080 from rfl]
    exact closed6080

theorem closed6066 : runUniform 17 state6066 []=true := by
  apply combine_pruned state6066 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed6065 : runUniform 18 state6065 []=true := by
  apply combine_pruned state6065 16 [(109, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,by simp⟩
    · change runUniform 17 (takeOrdered state6065 109 2) []=true
      rw [show takeOrdered state6065 109 2=state6066 from rfl]
      exact closed6066

theorem closed6060 : runUniform 18 state6060 []=true := by
  apply combine_pruned state6060 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed6059 : runUniform 19 state6059 [101]=true := by
  apply combine_small state6059 18 101 []
  · decide +kernel
  · intro _
    rw [show takeSmall state6059 101 2=state6060 from rfl]
    exact closed6060
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state6059 101=state6065 from rfl]
    exact closed6065

theorem closed6058 : runUniform 20 state6058 [97,101]=true := by
  apply combine_small state6058 19 97 [101]
  · decide +kernel
  · simp [show testSmall state6058 97 2=false by decide +kernel]
  · intro _
    rw [show takeSmall state6058 97 4=state6059 from rfl]
    exact closed6059
  · rw [show skipSmall state6058 97=state6070 from rfl]
    exact closed6070

theorem closed6055 : runUniform 18 state6055 []=true := by
  apply combine_pruned state6055 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed6052 : runUniform 19 state6052 [101]=true := by
  apply combine_small state6052 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state6052 101=state6055 from rfl]
    exact closed6055

theorem closed6050 : runUniform 20 state6050 [97,101]=true := by
  apply combine_small state6050 19 97 [101]
  · decide +kernel
  · simp [show testSmall state6050 97 2=false by decide +kernel]
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state6050 97=state6052 from rfl]
    exact closed6052

theorem closed6046 : runUniform 18 state6046 []=true := by
  apply combine_pruned state6046 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed6043 : runUniform 19 state6043 [101]=true := by
  apply combine_small state6043 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state6043 101=state6046 from rfl]
    exact closed6046

theorem closed6039 : runUniform 18 state6039 []=true := by
  apply combine_pruned state6039 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed6036 : runUniform 19 state6036 [101]=true := by
  apply combine_small state6036 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state6036 101=state6039 from rfl]
    exact closed6039

theorem closed6035 : runUniform 20 state6035 [97,101]=true := by
  apply combine_small state6035 19 97 [101]
  · decide +kernel
  · simp [show testSmall state6035 97 2=false by decide +kernel]
  · intro _
    rw [show takeSmall state6035 97 4=state6036 from rfl]
    exact closed6036
  · rw [show skipSmall state6035 97=state6043 from rfl]
    exact closed6043

theorem closed6034 : runUniform 21 state6034 [89,97,101]=true := by
  apply combine_small state6034 20 89 [97,101]
  · decide +kernel
  · intro _
    rw [show takeSmall state6034 89 2=state6035 from rfl]
    exact closed6035
  · intro _
    rw [show takeSmall state6034 89 4=state6050 from rfl]
    exact closed6050
  · rw [show skipSmall state6034 89=state6058 from rfl]
    exact closed6058

theorem closed6033 : runUniform 22 state6033 [61,89,97,101]=true := by
  apply combine_small state6033 21 61 [89,97,101]
  · decide +kernel
  · intro _
    rw [show takeSmall state6033 61 2=state6034 from rfl]
    exact closed6034
  · intro _
    rw [show takeSmall state6033 61 4=state6086 from rfl]
    exact closed6086
  · rw [show skipSmall state6033 61=state6105 from rfl]
    exact closed6105

theorem closed6031 : runUniform 18 state6031 []=true := by
  apply combine_pruned state6031 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed6028 : runUniform 19 state6028 [101]=true := by
  apply combine_small state6028 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state6028 101=state6031 from rfl]
    exact closed6031

theorem closed6026 : runUniform 20 state6026 [97,101]=true := by
  apply combine_small state6026 19 97 [101]
  · decide +kernel
  · simp [show testSmall state6026 97 2=false by decide +kernel]
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state6026 97=state6028 from rfl]
    exact closed6028

theorem closed6022 : runUniform 18 state6022 []=true := by
  apply combine_pruned state6022 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed6019 : runUniform 19 state6019 [101]=true := by
  apply combine_small state6019 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state6019 101=state6022 from rfl]
    exact closed6022

theorem closed6017 : runUniform 20 state6017 [97,101]=true := by
  apply combine_small state6017 19 97 [101]
  · decide +kernel
  · simp [show testSmall state6017 97 2=false by decide +kernel]
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state6017 97=state6019 from rfl]
    exact closed6019

theorem closed6016 : runUniform 21 state6016 [89,97,101]=true := by
  apply combine_small state6016 20 89 [97,101]
  · decide +kernel
  · intro _
    rw [show takeSmall state6016 89 2=state6017 from rfl]
    exact closed6017
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state6016 89=state6026 from rfl]
    exact closed6026

theorem closed6012 : runUniform 18 state6012 []=true := by
  apply combine_pruned state6012 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed6009 : runUniform 19 state6009 [101]=true := by
  apply combine_small state6009 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state6009 101=state6012 from rfl]
    exact closed6012

theorem closed6007 : runUniform 20 state6007 [97,101]=true := by
  apply combine_small state6007 19 97 [101]
  · decide +kernel
  · simp [show testSmall state6007 97 2=false by decide +kernel]
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state6007 97=state6009 from rfl]
    exact closed6009

theorem closed6004 : runUniform 21 state6004 [89,97,101]=true := by
  apply combine_small state6004 20 89 [97,101]
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state6004 89=state6007 from rfl]
    exact closed6007

theorem closed6003 : runUniform 22 state6003 [61,89,97,101]=true := by
  apply combine_small state6003 21 61 [89,97,101]
  · decide +kernel
  · intro _
    rw [show takeSmall state6003 61 2=state6004 from rfl]
    exact closed6004
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state6003 61=state6016 from rfl]
    exact closed6016

theorem closed6002 : runUniform 23 state6002 [53,61,89,97,101]=true := by
  apply combine_small state6002 22 53 [61,89,97,101]
  · decide +kernel
  · simp [show testSmall state6002 53 2=false by decide +kernel]
  · intro _
    rw [show takeSmall state6002 53 4=state6003 from rfl]
    exact closed6003
  · rw [show skipSmall state6002 53=state6033 from rfl]
    exact closed6033

theorem closed5965 : runUniform 17 state5965 []=true := by
  apply combine_pruned state5965 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5855 : runUniform 16 state5855 []=true := by
  apply combine_pruned state5855 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5844 : runUniform 16 state5844 []=true := by
  apply combine_pruned state5844 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5832 : runUniform 16 state5832 []=true := by
  apply combine_pruned state5832 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5817 : runUniform 16 state5817 []=true := by
  apply combine_pruned state5817 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5798 : runUniform 16 state5798 []=true := by
  apply combine_pruned state5798 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5797 : runUniform 17 state5797 []=true := by
  apply combine_pruned state5797 15 [(181, 2),(229, 2),(241, 2),(269, 2),(281, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,by simp⟩
    · change runUniform 16 (takeOrdered state5797 181 2) []=true
      rw [show takeOrdered state5797 181 2=state5798 from rfl]
      exact closed5798
    · change runUniform 16 (takeOrdered state5797 229 2) []=true
      rw [show takeOrdered state5797 229 2=state5817 from rfl]
      exact closed5817
    · change runUniform 16 (takeOrdered state5797 241 2) []=true
      rw [show takeOrdered state5797 241 2=state5832 from rfl]
      exact closed5832
    · change runUniform 16 (takeOrdered state5797 269 2) []=true
      rw [show takeOrdered state5797 269 2=state5844 from rfl]
      exact closed5844
    · change runUniform 16 (takeOrdered state5797 281 2) []=true
      rw [show takeOrdered state5797 281 2=state5855 from rfl]
      exact closed5855

theorem closed4765 : runUniform 16 state4765 []=true := by
  apply combine_pruned state4765 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed4653 : runUniform 16 state4653 []=true := by
  apply combine_pruned state4653 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed4141 : runUniform 17 state4141 []=true := by
  apply combine_pruned state4141 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2023 : runUniform 21 state2023 [89,97,101]=true := by
  apply combine_small state2023 20 89 [97,101]
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · apply earlyClose_sound
    decide +kernel

theorem closed2018 : runUniform 21 state2018 [89,97,101]=true := by
  apply combine_small state2018 20 89 [97,101]
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · apply earlyClose_sound
    decide +kernel

theorem closed2017 : runUniform 22 state2017 [61,89,97,101]=true := by
  apply combine_small state2017 21 61 [89,97,101]
  · decide +kernel
  · intro _
    rw [show takeSmall state2017 61 2=state2018 from rfl]
    exact closed2018
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state2017 61=state2023 from rfl]
    exact closed2023

theorem closed2015 : runUniform 23 state2015 [53,61,89,97,101]=true := by
  apply combine_small state2015 22 53 [61,89,97,101]
  · decide +kernel
  · simp [show testSmall state2015 53 2=false by decide +kernel]
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state2015 53=state2017 from rfl]
    exact closed2017

theorem closed1884 : runUniform 16 state1884 []=true := by
  apply combine_pruned state1884 14 []
  · decide +kernel
  · decide +kernel
  · simp

end Erdos1052.Fifth73.Search.Evidence
