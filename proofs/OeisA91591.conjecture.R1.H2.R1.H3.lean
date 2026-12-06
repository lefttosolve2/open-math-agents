import OMAReductions.R_OeisA91591_conjecture_R1_H2_R1

theorem OMA.solution : OMA.R_OeisA91591_conjecture_R1_H2_R1.H3 := by
  intro n hlo hhi
  by_cases _hm_401_450 : n ≤ 425
  ·
    by_cases _hm_401_425 : n ≤ 413
    ·
      have _hlo : 401 ≤ n := by omega
      have _hhi : n ≤ 413 := by omega
      interval_cases n
      · exact ⟨160877, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨161639, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨162527, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨163307, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨164147, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨164837, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨165701, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨166601, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨167309, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨168449, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨169007, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨169751, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨170759, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
    ·
      have _hlo : 414 ≤ n := by omega
      have _hhi : n ≤ 425 := by omega
      interval_cases n
      · exact ⟨171401, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨172421, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨173189, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨174017, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨174761, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨175631, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨176417, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨177431, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨178091, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨178931, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨179819, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨180749, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  ·
    by_cases _hm_426_450 : n ≤ 438
    ·
      have _hlo : 426 ≤ n := by omega
      have _hhi : n ≤ 438 := by omega
      interval_cases n
      · exact ⟨181499, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨182339, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨183299, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨184187, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨184901, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨185819, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨186647, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨187631, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨188831, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨189251, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨190367, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨191141, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨192191, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
    ·
      have _hlo : 439 ≤ n := by omega
      have _hhi : n ≤ 450 := by omega
      interval_cases n
      · exact ⟨192887, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨193601, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨194681, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨195539, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨196277, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨197159, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨198221, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨198941, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨199811, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨200867, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨201767, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨202637, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
