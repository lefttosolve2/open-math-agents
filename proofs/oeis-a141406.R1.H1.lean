import OMAReductions.R_oeis_a141406_R1

open OMA.S_oeis_a141406

def checkQ3600 : Bool :=
  (List.range 3599).all fun i => decide (S2 (i + 1) < S2 3600)

lemma q3600_of_check (h : checkQ3600 = true) : Q 3600 := by
  intro m hm1 hm
  have hi : m - 1 ∈ List.range 3599 := List.mem_range.mpr (by omega)
  have ht := List.all_eq_true.mp h _ hi
  have hmdec : decide (S2 (m - 1 + 1) < S2 3600) = true := ht
  have hs : S2 (m - 1 + 1) < S2 3600 := of_decide_eq_true hmdec
  have hm' : m - 1 + 1 = m := by omega
  rwa [hm'] at hs

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a141406_R1.H1 := by
  have hcheck : checkQ3600 = true := by
    decide +kernel
  have hnP : ¬ P 3600 := by
    intro h
    have hlt := h 3360 (by norm_num) (by norm_num)
    have hc : ¬ S1 3360 < S1 3600 := by
      decide +kernel
    exact hc hlt
  have hQ : Q 3600 := q3600_of_check hcheck
  unfold OMA.R_oeis_a141406_R1.H1
  constructor
  · norm_num
  · exact Or.inr ⟨hQ, hnP⟩
