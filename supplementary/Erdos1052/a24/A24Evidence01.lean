import A24TraceStates

namespace Erdos1052.Fifth73.Search.Evidence
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem closed5758 : runUniform 16 state5758 []=true := by
  apply combine_pruned state5758 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed4574 : runUniform 16 state4574 []=true := by
  apply combine_pruned state4574 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2006 : runUniform 17 state2006 []=true := by
  apply combine_pruned state2006 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed1800 : runUniform 16 state1800 []=true := by
  apply combine_pruned state1800 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed313 : runUniform 18 state313 []=true := by
  apply combine_pruned state313 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed310 : runUniform 19 state310 [101]=true := by
  apply combine_small state310 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state310 101=state313 from rfl]
    exact closed313

theorem closed308 : runUniform 20 state308 [97,101]=true := by
  apply combine_small state308 19 97 [101]
  · decide +kernel
  · simp [show testSmall state308 97 2=false by decide +kernel]
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state308 97=state310 from rfl]
    exact closed310

theorem closed295 : runUniform 18 state295 []=true := by
  apply combine_pruned state295 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed292 : runUniform 19 state292 [101]=true := by
  apply combine_small state292 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state292 101=state295 from rfl]
    exact closed295

theorem closed282 : runUniform 18 state282 []=true := by
  apply combine_pruned state282 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed279 : runUniform 19 state279 [101]=true := by
  apply combine_small state279 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state279 101=state282 from rfl]
    exact closed282

theorem closed278 : runUniform 20 state278 [97,101]=true := by
  apply combine_small state278 19 97 [101]
  · decide +kernel
  · simp [show testSmall state278 97 2=false by decide +kernel]
  · intro _
    rw [show takeSmall state278 97 4=state279 from rfl]
    exact closed279
  · rw [show skipSmall state278 97=state292 from rfl]
    exact closed292

theorem closed275 : runUniform 21 state275 [89,97,101]=true := by
  apply combine_small state275 20 89 [97,101]
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state275 89=state278 from rfl]
    exact closed278

theorem closed232 : runUniform 18 state232 []=true := by
  apply combine_pruned state232 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed229 : runUniform 19 state229 [101]=true := by
  apply combine_small state229 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state229 101=state232 from rfl]
    exact closed232

theorem closed227 : runUniform 20 state227 [97,101]=true := by
  apply combine_small state227 19 97 [101]
  · decide +kernel
  · simp [show testSmall state227 97 2=false by decide +kernel]
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state227 97=state229 from rfl]
    exact closed229

theorem closed226 : runUniform 21 state226 [89,97,101]=true := by
  apply combine_small state226 20 89 [97,101]
  · decide +kernel
  · intro _
    rw [show takeSmall state226 89 2=state227 from rfl]
    exact closed227
  · intro _
    apply earlyClose_sound
    decide +kernel
  · apply earlyClose_sound
    decide +kernel

theorem closed222 : runUniform 18 state222 []=true := by
  apply combine_pruned state222 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed219 : runUniform 19 state219 [101]=true := by
  apply combine_small state219 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state219 101=state222 from rfl]
    exact closed222

theorem closed217 : runUniform 20 state217 [97,101]=true := by
  apply combine_small state217 19 97 [101]
  · decide +kernel
  · simp [show testSmall state217 97 2=false by decide +kernel]
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state217 97=state219 from rfl]
    exact closed219

theorem closed212 : runUniform 18 state212 []=true := by
  apply combine_pruned state212 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed209 : runUniform 19 state209 [101]=true := by
  apply combine_small state209 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state209 101=state212 from rfl]
    exact closed212

theorem closed205 : runUniform 18 state205 []=true := by
  apply combine_pruned state205 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed202 : runUniform 19 state202 [101]=true := by
  apply combine_small state202 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state202 101=state205 from rfl]
    exact closed205

theorem closed201 : runUniform 20 state201 [97,101]=true := by
  apply combine_small state201 19 97 [101]
  · decide +kernel
  · simp [show testSmall state201 97 2=false by decide +kernel]
  · intro _
    rw [show takeSmall state201 97 4=state202 from rfl]
    exact closed202
  · rw [show skipSmall state201 97=state209 from rfl]
    exact closed209

theorem closed200 : runUniform 21 state200 [89,97,101]=true := by
  apply combine_small state200 20 89 [97,101]
  · decide +kernel
  · intro _
    rw [show takeSmall state200 89 2=state201 from rfl]
    exact closed201
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state200 89=state217 from rfl]
    exact closed217

theorem closed199 : runUniform 22 state199 [61,89,97,101]=true := by
  apply combine_small state199 21 61 [89,97,101]
  · decide +kernel
  · intro _
    rw [show takeSmall state199 61 2=state200 from rfl]
    exact closed200
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state199 61=state226 from rfl]
    exact closed226

theorem closed195 : runUniform 22 state195 [61,89,97,101]=true := by
  apply combine_small state195 21 61 [89,97,101]
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · apply earlyClose_sound
    decide +kernel

theorem closed194 : runUniform 23 state194 [53,61,89,97,101]=true := by
  apply combine_small state194 22 53 [61,89,97,101]
  · decide +kernel
  · simp [show testSmall state194 53 2=false by decide +kernel]
  · intro _
    rw [show takeSmall state194 53 4=state195 from rfl]
    exact closed195
  · rw [show skipSmall state194 53=state199 from rfl]
    exact closed199

theorem closed176 : runUniform 17 state176 []=true := by
  apply combine_pruned state176 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed161 : runUniform 17 state161 []=true := by
  apply combine_pruned state161 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed134 : runUniform 17 state134 []=true := by
  apply combine_pruned state134 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed133 : runUniform 18 state133 []=true := by
  apply combine_pruned state133 16 [(109, 2),(149, 2),(181, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,?_ ,?_ ,by simp⟩
    · change runUniform 17 (takeOrdered state133 109 2) []=true
      rw [show takeOrdered state133 109 2=state134 from rfl]
      exact closed134
    · change runUniform 17 (takeOrdered state133 149 2) []=true
      rw [show takeOrdered state133 149 2=state161 from rfl]
      exact closed161
    · change runUniform 17 (takeOrdered state133 181 2) []=true
      rw [show takeOrdered state133 181 2=state176 from rfl]
      exact closed176

theorem closed123 : runUniform 18 state123 []=true := by
  apply combine_pruned state123 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed77 : runUniform 18 state77 []=true := by
  apply combine_pruned state77 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed76 : runUniform 19 state76 [101]=true := by
  apply combine_small state76 18 101 []
  · decide +kernel
  · intro _
    rw [show takeSmall state76 101 2=state77 from rfl]
    exact closed77
  · intro _
    rw [show takeSmall state76 101 4=state123 from rfl]
    exact closed123
  · rw [show skipSmall state76 101=state133 from rfl]
    exact closed133

theorem closed66 : runUniform 18 state66 []=true := by
  apply combine_pruned state66 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed63 : runUniform 19 state63 [101]=true := by
  apply combine_small state63 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state63 101=state66 from rfl]
    exact closed66

theorem closed62 : runUniform 20 state62 [97,101]=true := by
  apply combine_small state62 19 97 [101]
  · decide +kernel
  · simp [show testSmall state62 97 2=false by decide +kernel]
  · intro _
    rw [show takeSmall state62 97 4=state63 from rfl]
    exact closed63
  · rw [show skipSmall state62 97=state76 from rfl]
    exact closed76

theorem closed52 : runUniform 18 state52 []=true := by
  apply combine_pruned state52 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed49 : runUniform 19 state49 [101]=true := by
  apply combine_small state49 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state49 101=state52 from rfl]
    exact closed52

theorem closed47 : runUniform 20 state47 [97,101]=true := by
  apply combine_small state47 19 97 [101]
  · decide +kernel
  · simp [show testSmall state47 97 2=false by decide +kernel]
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state47 97=state49 from rfl]
    exact closed49

theorem closed45 : runUniform 21 state45 [89,97,101]=true := by
  apply combine_small state45 20 89 [97,101]
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    rw [show takeSmall state45 89 4=state47 from rfl]
    exact closed47
  · rw [show skipSmall state45 89=state62 from rfl]
    exact closed62

theorem closed35 : runUniform 18 state35 []=true := by
  apply combine_pruned state35 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed32 : runUniform 19 state32 [101]=true := by
  apply combine_small state32 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state32 101=state35 from rfl]
    exact closed35

theorem closed30 : runUniform 20 state30 [97,101]=true := by
  apply combine_small state30 19 97 [101]
  · decide +kernel
  · simp [show testSmall state30 97 2=false by decide +kernel]
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state30 97=state32 from rfl]
    exact closed32

theorem closed27 : runUniform 21 state27 [89,97,101]=true := by
  apply combine_small state27 20 89 [97,101]
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state27 89=state30 from rfl]
    exact closed30

theorem closed25 : runUniform 22 state25 [61,89,97,101]=true := by
  apply combine_small state25 21 61 [89,97,101]
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    rw [show takeSmall state25 61 4=state27 from rfl]
    exact closed27
  · rw [show skipSmall state25 61=state45 from rfl]
    exact closed45

theorem closed15 : runUniform 18 state15 []=true := by
  apply combine_pruned state15 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed12 : runUniform 19 state12 [101]=true := by
  apply combine_small state12 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state12 101=state15 from rfl]
    exact closed15

theorem closed10 : runUniform 20 state10 [97,101]=true := by
  apply combine_small state10 19 97 [101]
  · decide +kernel
  · simp [show testSmall state10 97 2=false by decide +kernel]
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state10 97=state12 from rfl]
    exact closed12

theorem closed7 : runUniform 21 state7 [89,97,101]=true := by
  apply combine_small state7 20 89 [97,101]
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state7 89=state10 from rfl]
    exact closed10

theorem closed4 : runUniform 22 state4 [61,89,97,101]=true := by
  apply combine_small state4 21 61 [89,97,101]
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state4 61=state7 from rfl]
    exact closed7

theorem closed3 : runUniform 23 state3 [53,61,89,97,101]=true := by
  apply combine_small state3 22 53 [61,89,97,101]
  · decide +kernel
  · simp [show testSmall state3 53 2=false by decide +kernel]
  · intro _
    rw [show takeSmall state3 53 4=state4 from rfl]
    exact closed4
  · rw [show skipSmall state3 53=state25 from rfl]
    exact closed25

theorem closed2 : runUniform 24 state2 [41,53,61,89,97,101]=true := by
  apply combine_small state2 23 41 [53,61,89,97,101]
  · decide +kernel
  · intro _
    rw [show takeSmall state2 41 2=state3 from rfl]
    exact closed3
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state2 41=state194 from rfl]
    exact closed194

end Erdos1052.Fifth73.Search.Evidence
