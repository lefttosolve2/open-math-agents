import A24Evidence00
import A24Evidence01
import A24Evidence02
import A24Evidence03
import A24Evidence04
import A24Evidence05
import A24Evidence06
import A24Evidence07
import A24Evidence08
import A24Evidence09
import A24Evidence10
import A24Evidence11
import A24Evidence12
import A24Evidence13
import A24Evidence14
import A24Evidence15

namespace Erdos1052.Fifth73.Search.Evidence
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem closed5335 : runUniform 17 state5335 []=true := by
  apply combine_pruned state5335 15 [(181, 2),(233, 2),(241, 2),(269, 2),(349, 2),(401, 2),(409, 2),(433, 2),(449, 2),(461, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,by simp⟩
    · change runUniform 16 (takeOrdered state5335 181 2) []=true
      rw [show takeOrdered state5335 181 2=state5336 from rfl]
      exact closed5336
    · change runUniform 16 (takeOrdered state5335 233 2) []=true
      rw [show takeOrdered state5335 233 2=state5505 from rfl]
      exact closed5505
    · change runUniform 16 (takeOrdered state5335 241 2) []=true
      rw [show takeOrdered state5335 241 2=state5531 from rfl]
      exact closed5531
    · change runUniform 16 (takeOrdered state5335 269 2) []=true
      rw [show takeOrdered state5335 269 2=state5599 from rfl]
      exact closed5599
    · change runUniform 16 (takeOrdered state5335 349 2) []=true
      rw [show takeOrdered state5335 349 2=state5655 from rfl]
      exact closed5655
    · change runUniform 16 (takeOrdered state5335 401 2) []=true
      rw [show takeOrdered state5335 401 2=state5696 from rfl]
      exact closed5696
    · change runUniform 16 (takeOrdered state5335 409 2) []=true
      rw [show takeOrdered state5335 409 2=state5742 from rfl]
      exact closed5742
    · change runUniform 16 (takeOrdered state5335 433 2) []=true
      rw [show takeOrdered state5335 433 2=state5758 from rfl]
      exact closed5758
    · change runUniform 16 (takeOrdered state5335 449 2) []=true
      rw [show takeOrdered state5335 449 2=state5769 from rfl]
      exact closed5769
    · change runUniform 16 (takeOrdered state5335 461 2) []=true
      rw [show takeOrdered state5335 461 2=state5780 from rfl]
      exact closed5780

theorem closed5334 : runUniform 18 state5334 []=true := by
  apply combine_pruned state5334 16 [(109, 2),(149, 2),(181, 2),(229, 2),(233, 2),(241, 2),(269, 2),(281, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,by simp⟩
    · change runUniform 17 (takeOrdered state5334 109 2) []=true
      rw [show takeOrdered state5334 109 2=state5335 from rfl]
      exact closed5335
    · change runUniform 17 (takeOrdered state5334 149 2) []=true
      rw [show takeOrdered state5334 149 2=state5797 from rfl]
      exact closed5797
    · change runUniform 17 (takeOrdered state5334 181 2) []=true
      rw [show takeOrdered state5334 181 2=state5872 from rfl]
      exact closed5872
    · change runUniform 17 (takeOrdered state5334 229 2) []=true
      rw [show takeOrdered state5334 229 2=state5923 from rfl]
      exact closed5923
    · change runUniform 17 (takeOrdered state5334 233 2) []=true
      rw [show takeOrdered state5334 233 2=state5946 from rfl]
      exact closed5946
    · change runUniform 17 (takeOrdered state5334 241 2) []=true
      rw [show takeOrdered state5334 241 2=state5956 from rfl]
      exact closed5956
    · change runUniform 17 (takeOrdered state5334 269 2) []=true
      rw [show takeOrdered state5334 269 2=state5965 from rfl]
      exact closed5965
    · change runUniform 17 (takeOrdered state5334 281 2) []=true
      rw [show takeOrdered state5334 281 2=state5969 from rfl]
      exact closed5969

theorem closed4444 : runUniform 17 state4444 []=true := by
  apply combine_pruned state4444 15 [(409, 2),(421, 2),(433, 2),(449, 2),(461, 2),(521, 2),(541, 2),(569, 2),(617, 2),(641, 2),(661, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,by simp⟩
    · change runUniform 16 (takeOrdered state4444 409 2) []=true
      rw [show takeOrdered state4444 409 2=state4445 from rfl]
      exact closed4445
    · change runUniform 16 (takeOrdered state4444 421 2) []=true
      rw [show takeOrdered state4444 421 2=state4491 from rfl]
      exact closed4491
    · change runUniform 16 (takeOrdered state4444 433 2) []=true
      rw [show takeOrdered state4444 433 2=state4536 from rfl]
      exact closed4536
    · change runUniform 16 (takeOrdered state4444 449 2) []=true
      rw [show takeOrdered state4444 449 2=state4574 from rfl]
      exact closed4574
    · change runUniform 16 (takeOrdered state4444 461 2) []=true
      rw [show takeOrdered state4444 461 2=state4614 from rfl]
      exact closed4614
    · change runUniform 16 (takeOrdered state4444 521 2) []=true
      rw [show takeOrdered state4444 521 2=state4653 from rfl]
      exact closed4653
    · change runUniform 16 (takeOrdered state4444 541 2) []=true
      rw [show takeOrdered state4444 541 2=state4685 from rfl]
      exact closed4685
    · change runUniform 16 (takeOrdered state4444 569 2) []=true
      rw [show takeOrdered state4444 569 2=state4715 from rfl]
      exact closed4715
    · change runUniform 16 (takeOrdered state4444 617 2) []=true
      rw [show takeOrdered state4444 617 2=state4744 from rfl]
      exact closed4744
    · change runUniform 16 (takeOrdered state4444 641 2) []=true
      rw [show takeOrdered state4444 641 2=state4765 from rfl]
      exact closed4765
    · change runUniform 16 (takeOrdered state4444 661 2) []=true
      rw [show takeOrdered state4444 661 2=state4787 from rfl]
      exact closed4787

theorem closed3664 : runUniform 17 state3664 []=true := by
  apply combine_pruned state3664 15 [(5101, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,by simp⟩
    · change runUniform 16 (takeOrdered state3664 5101 2) []=true
      rw [show takeOrdered state3664 5101 2=state3758 from rfl]
      exact closed3758

theorem closed3663 : runUniform 18 state3663 []=true := by
  apply combine_pruned state3663 16 [(241, 2),(269, 2),(281, 2),(317, 2),(349, 2),(401, 2),(409, 2),(421, 2),(433, 2),(449, 2),(461, 2),(509, 2),(521, 2),(541, 2),(569, 2),(617, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,by simp⟩
    · change runUniform 17 (takeOrdered state3663 241 2) []=true
      rw [show takeOrdered state3663 241 2=state3664 from rfl]
      exact closed3664
    · change runUniform 17 (takeOrdered state3663 269 2) []=true
      rw [show takeOrdered state3663 269 2=state4037 from rfl]
      exact closed4037
    · change runUniform 17 (takeOrdered state3663 281 2) []=true
      rw [show takeOrdered state3663 281 2=state4141 from rfl]
      exact closed4141
    · change runUniform 17 (takeOrdered state3663 317 2) []=true
      rw [show takeOrdered state3663 317 2=state4190 from rfl]
      exact closed4190
    · change runUniform 17 (takeOrdered state3663 349 2) []=true
      rw [show takeOrdered state3663 349 2=state4299 from rfl]
      exact closed4299
    · change runUniform 17 (takeOrdered state3663 401 2) []=true
      rw [show takeOrdered state3663 401 2=state4444 from rfl]
      exact closed4444
    · change runUniform 17 (takeOrdered state3663 409 2) []=true
      rw [show takeOrdered state3663 409 2=state4825 from rfl]
      exact closed4825
    · change runUniform 17 (takeOrdered state3663 421 2) []=true
      rw [show takeOrdered state3663 421 2=state4898 from rfl]
      exact closed4898
    · change runUniform 17 (takeOrdered state3663 433 2) []=true
      rw [show takeOrdered state3663 433 2=state5124 from rfl]
      exact closed5124
    · change runUniform 17 (takeOrdered state3663 449 2) []=true
      rw [show takeOrdered state3663 449 2=state5146 from rfl]
      exact closed5146
    · change runUniform 17 (takeOrdered state3663 461 2) []=true
      rw [show takeOrdered state3663 461 2=state5169 from rfl]
      exact closed5169
    · change runUniform 17 (takeOrdered state3663 509 2) []=true
      rw [show takeOrdered state3663 509 2=state5190 from rfl]
      exact closed5190
    · change runUniform 17 (takeOrdered state3663 521 2) []=true
      rw [show takeOrdered state3663 521 2=state5209 from rfl]
      exact closed5209
    · change runUniform 17 (takeOrdered state3663 541 2) []=true
      rw [show takeOrdered state3663 541 2=state5227 from rfl]
      exact closed5227
    · change runUniform 17 (takeOrdered state3663 569 2) []=true
      rw [show takeOrdered state3663 569 2=state5244 from rfl]
      exact closed5244
    · change runUniform 17 (takeOrdered state3663 617 2) []=true
      rw [show takeOrdered state3663 617 2=state5261 from rfl]
      exact closed5261

theorem closed3662 : runUniform 19 state3662 [101]=true := by
  apply combine_small state3662 18 101 []
  · decide +kernel
  · intro _
    rw [show takeSmall state3662 101 2=state3663 from rfl]
    exact closed3663
  · intro _
    rw [show takeSmall state3662 101 4=state5284 from rfl]
    exact closed5284
  · rw [show skipSmall state3662 101=state5334 from rfl]
    exact closed5334

theorem closed3338 : runUniform 17 state3338 []=true := by
  apply combine_pruned state3338 15 [(181, 2),(233, 2),(241, 2),(269, 2),(349, 2),(401, 2),(409, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,by simp⟩
    · change runUniform 16 (takeOrdered state3338 181 2) []=true
      rw [show takeOrdered state3338 181 2=state3339 from rfl]
      exact closed3339
    · change runUniform 16 (takeOrdered state3338 233 2) []=true
      rw [show takeOrdered state3338 233 2=state3448 from rfl]
      exact closed3448
    · change runUniform 16 (takeOrdered state3338 241 2) []=true
      rw [show takeOrdered state3338 241 2=state3474 from rfl]
      exact closed3474
    · change runUniform 16 (takeOrdered state3338 269 2) []=true
      rw [show takeOrdered state3338 269 2=state3503 from rfl]
      exact closed3503
    · change runUniform 16 (takeOrdered state3338 349 2) []=true
      rw [show takeOrdered state3338 349 2=state3532 from rfl]
      exact closed3532
    · change runUniform 16 (takeOrdered state3338 401 2) []=true
      rw [show takeOrdered state3338 401 2=state3551 from rfl]
      exact closed3551
    · change runUniform 16 (takeOrdered state3338 409 2) []=true
      rw [show takeOrdered state3338 409 2=state3565 from rfl]
      exact closed3565

theorem closed3337 : runUniform 18 state3337 []=true := by
  apply combine_pruned state3337 16 [(109, 2),(149, 2),(181, 2),(229, 2),(233, 2),(241, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,by simp⟩
    · change runUniform 17 (takeOrdered state3337 109 2) []=true
      rw [show takeOrdered state3337 109 2=state3338 from rfl]
      exact closed3338
    · change runUniform 17 (takeOrdered state3337 149 2) []=true
      rw [show takeOrdered state3337 149 2=state3589 from rfl]
      exact closed3589
    · change runUniform 17 (takeOrdered state3337 181 2) []=true
      rw [show takeOrdered state3337 181 2=state3602 from rfl]
      exact closed3602
    · change runUniform 17 (takeOrdered state3337 229 2) []=true
      rw [show takeOrdered state3337 229 2=state3637 from rfl]
      exact closed3637
    · change runUniform 17 (takeOrdered state3337 233 2) []=true
      rw [show takeOrdered state3337 233 2=state3649 from rfl]
      exact closed3649
    · change runUniform 17 (takeOrdered state3337 241 2) []=true
      rw [show takeOrdered state3337 241 2=state3654 from rfl]
      exact closed3654

theorem closed2726 : runUniform 18 state2726 []=true := by
  apply combine_pruned state2726 16 [(241, 2),(269, 2),(281, 2),(317, 2),(349, 2),(401, 2),(409, 2),(421, 2),(433, 2),(449, 2),(461, 2),(521, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,by simp⟩
    · change runUniform 17 (takeOrdered state2726 241 2) []=true
      rw [show takeOrdered state2726 241 2=state2727 from rfl]
      exact closed2727
    · change runUniform 17 (takeOrdered state2726 269 2) []=true
      rw [show takeOrdered state2726 269 2=state2943 from rfl]
      exact closed2943
    · change runUniform 17 (takeOrdered state2726 281 2) []=true
      rw [show takeOrdered state2726 281 2=state2996 from rfl]
      exact closed2996
    · change runUniform 17 (takeOrdered state2726 317 2) []=true
      rw [show takeOrdered state2726 317 2=state3042 from rfl]
      exact closed3042
    · change runUniform 17 (takeOrdered state2726 349 2) []=true
      rw [show takeOrdered state2726 349 2=state3077 from rfl]
      exact closed3077
    · change runUniform 17 (takeOrdered state2726 401 2) []=true
      rw [show takeOrdered state2726 401 2=state3114 from rfl]
      exact closed3114
    · change runUniform 17 (takeOrdered state2726 409 2) []=true
      rw [show takeOrdered state2726 409 2=state3184 from rfl]
      exact closed3184
    · change runUniform 17 (takeOrdered state2726 421 2) []=true
      rw [show takeOrdered state2726 421 2=state3210 from rfl]
      exact closed3210
    · change runUniform 17 (takeOrdered state2726 433 2) []=true
      rw [show takeOrdered state2726 433 2=state3234 from rfl]
      exact closed3234
    · change runUniform 17 (takeOrdered state2726 449 2) []=true
      rw [show takeOrdered state2726 449 2=state3254 from rfl]
      exact closed3254
    · change runUniform 17 (takeOrdered state2726 461 2) []=true
      rw [show takeOrdered state2726 461 2=state3275 from rfl]
      exact closed3275
    · change runUniform 17 (takeOrdered state2726 521 2) []=true
      rw [show takeOrdered state2726 521 2=state3296 from rfl]
      exact closed3296

theorem closed2725 : runUniform 19 state2725 [101]=true := by
  apply combine_small state2725 18 101 []
  · decide +kernel
  · intro _
    rw [show takeSmall state2725 101 2=state2726 from rfl]
    exact closed2726
  · intro _
    rw [show takeSmall state2725 101 4=state3327 from rfl]
    exact closed3327
  · rw [show skipSmall state2725 101=state3337 from rfl]
    exact closed3337

theorem closed2724 : runUniform 20 state2724 [97,101]=true := by
  apply combine_small state2724 19 97 [101]
  · decide +kernel
  · simp [show testSmall state2724 97 2=false by decide +kernel]
  · intro _
    rw [show takeSmall state2724 97 4=state2725 from rfl]
    exact closed2725
  · rw [show skipSmall state2724 97=state3662 from rfl]
    exact closed3662

theorem closed2614 : runUniform 21 state2614 [89,97,101]=true := by
  apply combine_small state2614 20 89 [97,101]
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    rw [show takeSmall state2614 89 4=state2616 from rfl]
    exact closed2616
  · rw [show skipSmall state2614 89=state2724 from rfl]
    exact closed2724

theorem closed2348 : runUniform 21 state2348 [89,97,101]=true := by
  apply combine_small state2348 20 89 [97,101]
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    rw [show takeSmall state2348 89 4=state2350 from rfl]
    exact closed2350
  · rw [show skipSmall state2348 89=state2365 from rfl]
    exact closed2365

theorem closed2346 : runUniform 22 state2346 [61,89,97,101]=true := by
  apply combine_small state2346 21 61 [89,97,101]
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    rw [show takeSmall state2346 61 4=state2348 from rfl]
    exact closed2348
  · rw [show skipSmall state2346 61=state2614 from rfl]
    exact closed2614

theorem closed2114 : runUniform 23 state2114 [53,61,89,97,101]=true := by
  apply combine_small state2114 22 53 [61,89,97,101]
  · decide +kernel
  · simp [show testSmall state2114 53 2=false by decide +kernel]
  · intro _
    rw [show takeSmall state2114 53 4=state2115 from rfl]
    exact closed2115
  · rw [show skipSmall state2114 53=state2346 from rfl]
    exact closed2346

theorem closed2113 : runUniform 24 state2113 [41,53,61,89,97,101]=true := by
  apply combine_small state2113 23 41 [53,61,89,97,101]
  · decide +kernel
  · intro _
    rw [show takeSmall state2113 41 2=state2114 from rfl]
    exact closed2114
  · intro _
    rw [show takeSmall state2113 41 4=state5974 from rfl]
    exact closed5974
  · rw [show skipSmall state2113 41=state6002 from rfl]
    exact closed6002

theorem closed1601 : runUniform 17 state1601 []=true := by
  apply combine_pruned state1601 15 [(181, 2),(233, 2),(241, 2),(269, 2),(349, 2),(401, 2),(409, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,by simp⟩
    · change runUniform 16 (takeOrdered state1601 181 2) []=true
      rw [show takeOrdered state1601 181 2=state1602 from rfl]
      exact closed1602
    · change runUniform 16 (takeOrdered state1601 233 2) []=true
      rw [show takeOrdered state1601 233 2=state1800 from rfl]
      exact closed1800
    · change runUniform 16 (takeOrdered state1601 241 2) []=true
      rw [show takeOrdered state1601 241 2=state1825 from rfl]
      exact closed1825
    · change runUniform 16 (takeOrdered state1601 269 2) []=true
      rw [show takeOrdered state1601 269 2=state1855 from rfl]
      exact closed1855
    · change runUniform 16 (takeOrdered state1601 349 2) []=true
      rw [show takeOrdered state1601 349 2=state1884 from rfl]
      exact closed1884
    · change runUniform 16 (takeOrdered state1601 401 2) []=true
      rw [show takeOrdered state1601 401 2=state1903 from rfl]
      exact closed1903
    · change runUniform 16 (takeOrdered state1601 409 2) []=true
      rw [show takeOrdered state1601 409 2=state1917 from rfl]
      exact closed1917

theorem closed1600 : runUniform 18 state1600 []=true := by
  apply combine_pruned state1600 16 [(109, 2),(149, 2),(181, 2),(229, 2),(233, 2),(241, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,by simp⟩
    · change runUniform 17 (takeOrdered state1600 109 2) []=true
      rw [show takeOrdered state1600 109 2=state1601 from rfl]
      exact closed1601
    · change runUniform 17 (takeOrdered state1600 149 2) []=true
      rw [show takeOrdered state1600 149 2=state1941 from rfl]
      exact closed1941
    · change runUniform 17 (takeOrdered state1600 181 2) []=true
      rw [show takeOrdered state1600 181 2=state1954 from rfl]
      exact closed1954
    · change runUniform 17 (takeOrdered state1600 229 2) []=true
      rw [show takeOrdered state1600 229 2=state1989 from rfl]
      exact closed1989
    · change runUniform 17 (takeOrdered state1600 233 2) []=true
      rw [show takeOrdered state1600 233 2=state2001 from rfl]
      exact closed2001
    · change runUniform 17 (takeOrdered state1600 241 2) []=true
      rw [show takeOrdered state1600 241 2=state2006 from rfl]
      exact closed2006

theorem closed1143 : runUniform 18 state1143 []=true := by
  apply combine_pruned state1143 16 [(269, 2),(281, 2),(317, 2),(349, 2),(401, 2),(409, 2),(421, 2),(433, 2),(449, 2),(461, 2),(521, 2),(541, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,by simp⟩
    · change runUniform 17 (takeOrdered state1143 269 2) []=true
      rw [show takeOrdered state1143 269 2=state1144 from rfl]
      exact closed1144
    · change runUniform 17 (takeOrdered state1143 281 2) []=true
      rw [show takeOrdered state1143 281 2=state1200 from rfl]
      exact closed1200
    · change runUniform 17 (takeOrdered state1143 317 2) []=true
      rw [show takeOrdered state1143 317 2=state1249 from rfl]
      exact closed1249
    · change runUniform 17 (takeOrdered state1143 349 2) []=true
      rw [show takeOrdered state1143 349 2=state1286 from rfl]
      exact closed1286
    · change runUniform 17 (takeOrdered state1143 401 2) []=true
      rw [show takeOrdered state1143 401 2=state1323 from rfl]
      exact closed1323
    · change runUniform 17 (takeOrdered state1143 409 2) []=true
      rw [show takeOrdered state1143 409 2=state1397 from rfl]
      exact closed1397
    · change runUniform 17 (takeOrdered state1143 421 2) []=true
      rw [show takeOrdered state1143 421 2=state1425 from rfl]
      exact closed1425
    · change runUniform 17 (takeOrdered state1143 433 2) []=true
      rw [show takeOrdered state1143 433 2=state1451 from rfl]
      exact closed1451
    · change runUniform 17 (takeOrdered state1143 449 2) []=true
      rw [show takeOrdered state1143 449 2=state1472 from rfl]
      exact closed1472
    · change runUniform 17 (takeOrdered state1143 461 2) []=true
      rw [show takeOrdered state1143 461 2=state1493 from rfl]
      exact closed1493
    · change runUniform 17 (takeOrdered state1143 521 2) []=true
      rw [show takeOrdered state1143 521 2=state1514 from rfl]
      exact closed1514
    · change runUniform 17 (takeOrdered state1143 541 2) []=true
      rw [show takeOrdered state1143 541 2=state1532 from rfl]
      exact closed1532

theorem closed1142 : runUniform 19 state1142 [101]=true := by
  apply combine_small state1142 18 101 []
  · decide +kernel
  · intro _
    rw [show takeSmall state1142 101 2=state1143 from rfl]
    exact closed1143
  · intro _
    rw [show takeSmall state1142 101 4=state1562 from rfl]
    exact closed1562
  · rw [show skipSmall state1142 101=state1600 from rfl]
    exact closed1600

theorem closed972 : runUniform 20 state972 [97,101]=true := by
  apply combine_small state972 19 97 [101]
  · decide +kernel
  · simp [show testSmall state972 97 2=false by decide +kernel]
  · intro _
    rw [show takeSmall state972 97 4=state973 from rfl]
    exact closed973
  · rw [show skipSmall state972 97=state1142 from rfl]
    exact closed1142

theorem closed879 : runUniform 21 state879 [89,97,101]=true := by
  apply combine_small state879 20 89 [97,101]
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    rw [show takeSmall state879 89 4=state881 from rfl]
    exact closed881
  · rw [show skipSmall state879 89=state972 from rfl]
    exact closed972

theorem closed765 : runUniform 22 state765 [61,89,97,101]=true := by
  apply combine_small state765 21 61 [89,97,101]
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    rw [show takeSmall state765 61 4=state767 from rfl]
    exact closed767
  · rw [show skipSmall state765 61=state879 from rfl]
    exact closed879

theorem closed731 : runUniform 23 state731 [53,61,89,97,101]=true := by
  apply combine_small state731 22 53 [61,89,97,101]
  · decide +kernel
  · simp [show testSmall state731 53 2=false by decide +kernel]
  · intro _
    rw [show takeSmall state731 53 4=state732 from rfl]
    exact closed732
  · rw [show skipSmall state731 53=state765 from rfl]
    exact closed765

theorem closed730 : runUniform 24 state730 [41,53,61,89,97,101]=true := by
  apply combine_small state730 23 41 [53,61,89,97,101]
  · decide +kernel
  · intro _
    rw [show takeSmall state730 41 2=state731 from rfl]
    exact closed731
  · intro _
    rw [show takeSmall state730 41 4=state2015 from rfl]
    exact closed2015
  · rw [show skipSmall state730 41=state2027 from rfl]
    exact closed2027

theorem closed729 : runUniform 25 state729 [37,41,53,61,89,97,101]=true := by
  apply combine_small state729 24 37 [41,53,61,89,97,101]
  · decide +kernel
  · simp [show testSmall state729 37 2=false by decide +kernel]
  · intro _
    rw [show takeSmall state729 37 4=state730 from rfl]
    exact closed730
  · rw [show skipSmall state729 37=state2113 from rfl]
    exact closed2113

theorem closed324 : runUniform 20 state324 [97,101]=true := by
  apply combine_small state324 19 97 [101]
  · decide +kernel
  · simp [show testSmall state324 97 2=false by decide +kernel]
  · intro _
    rw [show takeSmall state324 97 4=state325 from rfl]
    exact closed325
  · rw [show skipSmall state324 97=state441 from rfl]
    exact closed441

theorem closed306 : runUniform 21 state306 [89,97,101]=true := by
  apply combine_small state306 20 89 [97,101]
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    rw [show takeSmall state306 89 4=state308 from rfl]
    exact closed308
  · rw [show skipSmall state306 89=state324 from rfl]
    exact closed324

theorem closed273 : runUniform 22 state273 [61,89,97,101]=true := by
  apply combine_small state273 21 61 [89,97,101]
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    rw [show takeSmall state273 61 4=state275 from rfl]
    exact closed275
  · rw [show skipSmall state273 61=state306 from rfl]
    exact closed306

theorem closed238 : runUniform 23 state238 [53,61,89,97,101]=true := by
  apply combine_small state238 22 53 [61,89,97,101]
  · decide +kernel
  · simp [show testSmall state238 53 2=false by decide +kernel]
  · intro _
    rw [show takeSmall state238 53 4=state239 from rfl]
    exact closed239
  · rw [show skipSmall state238 53=state273 from rfl]
    exact closed273

theorem closed237 : runUniform 24 state237 [41,53,61,89,97,101]=true := by
  apply combine_small state237 23 41 [53,61,89,97,101]
  · decide +kernel
  · intro _
    rw [show takeSmall state237 41 2=state238 from rfl]
    exact closed238
  · intro _
    rw [show takeSmall state237 41 4=state636 from rfl]
    exact closed636
  · rw [show skipSmall state237 41=state642 from rfl]
    exact closed642

theorem closed1 : runUniform 25 state1 [37,41,53,61,89,97,101]=true := by
  apply combine_small state1 24 37 [41,53,61,89,97,101]
  · decide +kernel
  · simp [show testSmall state1 37 2=false by decide +kernel]
  · intro _
    rw [show takeSmall state1 37 4=state2 from rfl]
    exact closed2
  · rw [show skipSmall state1 37=state237 from rfl]
    exact closed237

theorem closed0 : runUniform 26 state0 [17,37,41,53,61,89,97,101]=true := by
  apply combine_small state0 25 17 [37,41,53,61,89,97,101]
  · decide +kernel
  · simp [show testSmall state0 17 2=false by decide +kernel]
  · intro _
    rw [show takeSmall state0 17 4=state1 from rfl]
    exact closed1
  · rw [show skipSmall state0 17=state729 from rfl]
    exact closed729

theorem complete : checkFast=true := closed0

end Erdos1052.Fifth73.Search.Evidence
