import OMAReductions.R_oeis_a066888_R1
import Mathlib.Tactic

set_option maxRecDepth 65536 in
theorem OMA.solution : OMA.R_oeis_a066888_R1.H1 := by
  intro n hhi hlo
  by_cases _hm_1_40 : n ≤ 20
  ·
    by_cases _hm_1_20 : n ≤ 10
    ·
      have _hlo : 1 ≤ n := by omega
      have _hhi : n ≤ 10 := by omega
      interval_cases n
      · exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨11, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨23, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨29, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨37, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨47, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨59, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
    ·
      have _hlo : 11 ≤ n := by omega
      have _hhi : n ≤ 20 := by omega
      interval_cases n
      · exact Finset.card_pos.mpr ⟨67, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨79, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨97, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨107, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨127, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨137, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨157, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨173, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨191, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨211, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
  ·
    by_cases _hm_21_40 : n ≤ 30
    ·
      have _hlo : 21 ≤ n := by omega
      have _hhi : n ≤ 30 := by omega
      interval_cases n
      · exact Finset.card_pos.mpr ⟨233, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨257, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨277, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨307, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨331, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨353, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨379, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨409, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨439, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨467, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
    ·
      have _hlo : 31 ≤ n := by omega
      have _hhi : n ≤ 40 := by omega
      interval_cases n
      · exact Finset.card_pos.mpr ⟨499, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨541, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨563, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨599, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨631, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨673, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨709, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨743, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨787, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
      · exact Finset.card_pos.mpr ⟨821, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by decide, by decide⟩, by norm_num⟩⟩
