import OMAReductions.R_Erdos853_erdos_853_parts_i_R1_H2_R1

/-! Erdős 853 (i): the finite range 37 <= k <= 53, explicit prime-gap witnesses. -/

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_Erdos853_erdos_853_parts_i_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos853_erdos_853_parts_i_R1_H2_R1.H1
  intro k h37 h53
  interval_cases k
  · refine ⟨404597, by norm_num, by norm_num, ?_⟩
    intro m h1 h2
    interval_cases m <;> norm_num
  · refine ⟨212701, by norm_num, by norm_num, ?_⟩
    intro m h1 h2
    interval_cases m <;> norm_num
  · refine ⟨188029, by norm_num, by norm_num, ?_⟩
    intro m h1 h2
    interval_cases m <;> norm_num
  · refine ⟨542603, by norm_num, by norm_num, ?_⟩
    intro m h1 h2
    interval_cases m <;> norm_num
  · refine ⟨265621, by norm_num, by norm_num, ?_⟩
    intro m h1 h2
    interval_cases m <;> norm_num
  · refine ⟨461717, by norm_num, by norm_num, ?_⟩
    intro m h1 h2
    interval_cases m <;> norm_num
  · refine ⟨155921, by norm_num, by norm_num, ?_⟩
    intro m h1 h2
    interval_cases m <;> norm_num
  · refine ⟨544279, by norm_num, by norm_num, ?_⟩
    intro m h1 h2
    interval_cases m <;> norm_num
  · refine ⟨404851, by norm_num, by norm_num, ?_⟩
    intro m h1 h2
    interval_cases m <;> norm_num
  · refine ⟨927869, by norm_num, by norm_num, ?_⟩
    intro m h1 h2
    interval_cases m <;> norm_num
  · refine ⟨1100977, by norm_num, by norm_num, ?_⟩
    intro m h1 h2
    interval_cases m <;> norm_num
  · refine ⟨360653, by norm_num, by norm_num, ?_⟩
    intro m h1 h2
    interval_cases m <;> norm_num
  · refine ⟨604073, by norm_num, by norm_num, ?_⟩
    intro m h1 h2
    interval_cases m <;> norm_num
  · refine ⟨396733, by norm_num, by norm_num, ?_⟩
    intro m h1 h2
    interval_cases m <;> norm_num
  · refine ⟨1444309, by norm_num, by norm_num, ?_⟩
    intro m h1 h2
    interval_cases m <;> norm_num
  · refine ⟨1388483, by norm_num, by norm_num, ?_⟩
    intro m h1 h2
    interval_cases m <;> norm_num
  · refine ⟨1098847, by norm_num, by norm_num, ?_⟩
    intro m h1 h2
    interval_cases m <;> norm_num
