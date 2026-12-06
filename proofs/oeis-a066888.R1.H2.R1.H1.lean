import OMAReductions.R_oeis_a066888_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a066888_R1_H2_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact Finset.card_pos.mpr ⟨863, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨907, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨947, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨991, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨1039, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨1087, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨1129, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨1181, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨1229, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨1277, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨1327, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨1381, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨1433, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨1487, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨1543, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨1597, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨1657, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨1721, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨1777, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨1831, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨1901, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨1973, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨2017, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨2081, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨2153, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨2213, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨2281, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨2347, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨2417, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨2503, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨2557, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨2633, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨2707, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨2777, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨2851, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨2927, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨3011, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨3083, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨3163, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
  · exact Finset.card_pos.mpr ⟨3251, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by norm_num [OMA.S_oeis_a066888.T], by norm_num [OMA.S_oeis_a066888.T]⟩, by norm_num⟩⟩
