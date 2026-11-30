import A24TraceStates

namespace Erdos1052.Fifth73.Search.Evidence
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem closed5742 : runUniform 16 state5742 []=true := by
  apply combine_pruned state5742 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5604 : runUniform 15 state5604 []=true := by
  apply combine_pruned state5604 13 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5599 : runUniform 16 state5599 []=true := by
  apply combine_pruned state5599 14 [(401, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,by simp⟩
    · change runUniform 15 (takeOrdered state5599 401 2) []=true
      rw [show takeOrdered state5599 401 2=state5604 from rfl]
      exact closed5604

theorem closed4787 : runUniform 16 state4787 []=true := by
  apply combine_pruned state4787 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed1855 : runUniform 16 state1855 []=true := by
  apply combine_pruned state1855 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed1286 : runUniform 17 state1286 []=true := by
  apply combine_pruned state1286 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed727 : runUniform 18 state727 []=true := by
  apply combine_pruned state727 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed723 : runUniform 18 state723 []=true := by
  apply combine_pruned state723 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed722 : runUniform 19 state722 [101]=true := by
  apply combine_small state722 18 101 []
  · decide +kernel
  · intro _
    rw [show takeSmall state722 101 2=state723 from rfl]
    exact closed723
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state722 101=state727 from rfl]
    exact closed727

theorem closed718 : runUniform 19 state718 [101]=true := by
  apply combine_small state718 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · apply earlyClose_sound
    decide +kernel

theorem closed717 : runUniform 20 state717 [97,101]=true := by
  apply combine_small state717 19 97 [101]
  · decide +kernel
  · simp [show testSmall state717 97 2=false by decide +kernel]
  · intro _
    rw [show takeSmall state717 97 4=state718 from rfl]
    exact closed718
  · rw [show skipSmall state717 97=state722 from rfl]
    exact closed722

theorem closed713 : runUniform 18 state713 []=true := by
  apply combine_pruned state713 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed709 : runUniform 18 state709 []=true := by
  apply combine_pruned state709 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed708 : runUniform 19 state708 [101]=true := by
  apply combine_small state708 18 101 []
  · decide +kernel
  · intro _
    rw [show takeSmall state708 101 2=state709 from rfl]
    exact closed709
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state708 101=state713 from rfl]
    exact closed713

theorem closed705 : runUniform 18 state705 []=true := by
  apply combine_pruned state705 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed702 : runUniform 19 state702 [101]=true := by
  apply combine_small state702 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state702 101=state705 from rfl]
    exact closed705

theorem closed701 : runUniform 20 state701 [97,101]=true := by
  apply combine_small state701 19 97 [101]
  · decide +kernel
  · simp [show testSmall state701 97 2=false by decide +kernel]
  · intro _
    rw [show takeSmall state701 97 4=state702 from rfl]
    exact closed702
  · rw [show skipSmall state701 97=state708 from rfl]
    exact closed708

theorem closed700 : runUniform 21 state700 [89,97,101]=true := by
  apply combine_small state700 20 89 [97,101]
  · decide +kernel
  · intro _
    rw [show takeSmall state700 89 2=state701 from rfl]
    exact closed701
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state700 89=state717 from rfl]
    exact closed717

theorem closed696 : runUniform 21 state696 [89,97,101]=true := by
  apply combine_small state696 20 89 [97,101]
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · apply earlyClose_sound
    decide +kernel

theorem closed692 : runUniform 17 state692 []=true := by
  apply combine_pruned state692 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed691 : runUniform 18 state691 []=true := by
  apply combine_pruned state691 16 [(109, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,by simp⟩
    · change runUniform 17 (takeOrdered state691 109 2) []=true
      rw [show takeOrdered state691 109 2=state692 from rfl]
      exact closed692

theorem closed686 : runUniform 18 state686 []=true := by
  apply combine_pruned state686 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed685 : runUniform 19 state685 [101]=true := by
  apply combine_small state685 18 101 []
  · decide +kernel
  · intro _
    rw [show takeSmall state685 101 2=state686 from rfl]
    exact closed686
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state685 101=state691 from rfl]
    exact closed691

theorem closed682 : runUniform 18 state682 []=true := by
  apply combine_pruned state682 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed679 : runUniform 19 state679 [101]=true := by
  apply combine_small state679 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state679 101=state682 from rfl]
    exact closed682

theorem closed678 : runUniform 20 state678 [97,101]=true := by
  apply combine_small state678 19 97 [101]
  · decide +kernel
  · simp [show testSmall state678 97 2=false by decide +kernel]
  · intro _
    rw [show takeSmall state678 97 4=state679 from rfl]
    exact closed679
  · rw [show skipSmall state678 97=state685 from rfl]
    exact closed685

theorem closed673 : runUniform 18 state673 []=true := by
  apply combine_pruned state673 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed670 : runUniform 19 state670 [101]=true := by
  apply combine_small state670 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state670 101=state673 from rfl]
    exact closed673

theorem closed666 : runUniform 18 state666 []=true := by
  apply combine_pruned state666 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed663 : runUniform 19 state663 [101]=true := by
  apply combine_small state663 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state663 101=state666 from rfl]
    exact closed666

theorem closed662 : runUniform 20 state662 [97,101]=true := by
  apply combine_small state662 19 97 [101]
  · decide +kernel
  · simp [show testSmall state662 97 2=false by decide +kernel]
  · intro _
    rw [show takeSmall state662 97 4=state663 from rfl]
    exact closed663
  · rw [show skipSmall state662 97=state670 from rfl]
    exact closed670

theorem closed661 : runUniform 21 state661 [89,97,101]=true := by
  apply combine_small state661 20 89 [97,101]
  · decide +kernel
  · intro _
    rw [show takeSmall state661 89 2=state662 from rfl]
    exact closed662
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state661 89=state678 from rfl]
    exact closed678

theorem closed660 : runUniform 22 state660 [61,89,97,101]=true := by
  apply combine_small state660 21 61 [89,97,101]
  · decide +kernel
  · intro _
    rw [show takeSmall state660 61 2=state661 from rfl]
    exact closed661
  · intro _
    rw [show takeSmall state660 61 4=state696 from rfl]
    exact closed696
  · rw [show skipSmall state660 61=state700 from rfl]
    exact closed700

theorem closed656 : runUniform 21 state656 [89,97,101]=true := by
  apply combine_small state656 20 89 [97,101]
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · apply earlyClose_sound
    decide +kernel

theorem closed652 : runUniform 18 state652 []=true := by
  apply combine_pruned state652 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed649 : runUniform 19 state649 [101]=true := by
  apply combine_small state649 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state649 101=state652 from rfl]
    exact closed652

theorem closed647 : runUniform 20 state647 [97,101]=true := by
  apply combine_small state647 19 97 [101]
  · decide +kernel
  · simp [show testSmall state647 97 2=false by decide +kernel]
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state647 97=state649 from rfl]
    exact closed649

theorem closed644 : runUniform 21 state644 [89,97,101]=true := by
  apply combine_small state644 20 89 [97,101]
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state644 89=state647 from rfl]
    exact closed647

theorem closed643 : runUniform 22 state643 [61,89,97,101]=true := by
  apply combine_small state643 21 61 [89,97,101]
  · decide +kernel
  · intro _
    rw [show takeSmall state643 61 2=state644 from rfl]
    exact closed644
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state643 61=state656 from rfl]
    exact closed656

theorem closed642 : runUniform 23 state642 [53,61,89,97,101]=true := by
  apply combine_small state642 22 53 [61,89,97,101]
  · decide +kernel
  · simp [show testSmall state642 53 2=false by decide +kernel]
  · intro _
    rw [show takeSmall state642 53 4=state643 from rfl]
    exact closed643
  · rw [show skipSmall state642 53=state660 from rfl]
    exact closed660

theorem closed638 : runUniform 22 state638 [61,89,97,101]=true := by
  apply combine_small state638 21 61 [89,97,101]
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · apply earlyClose_sound
    decide +kernel

theorem closed636 : runUniform 23 state636 [53,61,89,97,101]=true := by
  apply combine_small state636 22 53 [61,89,97,101]
  · decide +kernel
  · simp [show testSmall state636 53 2=false by decide +kernel]
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state636 53=state638 from rfl]
    exact closed638

theorem closed428 : runUniform 17 state428 []=true := by
  apply combine_pruned state428 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed418 : runUniform 17 state418 []=true := by
  apply combine_pruned state418 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed403 : runUniform 17 state403 []=true := by
  apply combine_pruned state403 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed375 : runUniform 17 state375 []=true := by
  apply combine_pruned state375 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed374 : runUniform 18 state374 []=true := by
  apply combine_pruned state374 16 [(109, 2),(149, 2),(181, 2),(229, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,?_ ,?_ ,?_ ,by simp⟩
    · change runUniform 17 (takeOrdered state374 109 2) []=true
      rw [show takeOrdered state374 109 2=state375 from rfl]
      exact closed375
    · change runUniform 17 (takeOrdered state374 149 2) []=true
      rw [show takeOrdered state374 149 2=state403 from rfl]
      exact closed403
    · change runUniform 17 (takeOrdered state374 181 2) []=true
      rw [show takeOrdered state374 181 2=state418 from rfl]
      exact closed418
    · change runUniform 17 (takeOrdered state374 229 2) []=true
      rw [show takeOrdered state374 229 2=state428 from rfl]
      exact closed428

theorem closed326 : runUniform 18 state326 []=true := by
  apply combine_pruned state326 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed325 : runUniform 19 state325 [101]=true := by
  apply combine_small state325 18 101 []
  · decide +kernel
  · intro _
    rw [show takeSmall state325 101 2=state326 from rfl]
    exact closed326
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state325 101=state374 from rfl]
    exact closed374

end Erdos1052.Fifth73.Search.Evidence
