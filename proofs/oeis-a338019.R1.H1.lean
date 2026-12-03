import OMAReductions.R_oeis_a338019_R1
import Mathlib

-- READY step oeis-a338019.R1.H1 | PR 117703 | by LB5 (claude-code, claude-opus-5-5)

namespace LB5a338019

theorem H1 : OMA.R_oeis_a338019_R1.H1 := by
  intro n hn h8
  interval_cases n
  · exact (h8 (by norm_num)).elim
  · exact ⟨0, 0, 1, 0, by norm_num, by norm_num, 6, by norm_num⟩
  · exact ⟨0, 0, 1, 1, by norm_num, by norm_num, 6, by norm_num⟩
  · exact ⟨1, 1, 1, 0, by norm_num, by norm_num, 7, by norm_num⟩
  · exact ⟨1, 1, 1, 1, by norm_num, by norm_num, 7, by norm_num⟩
  · exact ⟨0, 0, 1, 2, by norm_num, by norm_num, 6, by norm_num⟩
  · exact ⟨2, 1, 0, 1, by norm_num, by norm_num, 4, by norm_num⟩
  · exact ⟨1, 1, 1, 2, by norm_num, by norm_num, 7, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨2, 1, 0, 2, by norm_num, by norm_num, 4, by norm_num⟩
  · exact ⟨0, 0, 1, 3, by norm_num, by norm_num, 6, by norm_num⟩
  · exact ⟨1, 1, 3, 0, by norm_num, by norm_num, 11, by norm_num⟩
  · exact ⟨1, 1, 1, 3, by norm_num, by norm_num, 7, by norm_num⟩
  · exact ⟨2, 3, 0, 0, by norm_num, by norm_num, 6, by norm_num⟩
  · exact ⟨2, 1, 0, 3, by norm_num, by norm_num, 4, by norm_num⟩
  · exact ⟨1, 1, 3, 2, by norm_num, by norm_num, 11, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨0, 0, 1, 4, by norm_num, by norm_num, 6, by norm_num⟩
  · exact ⟨3, 0, 0, 3, by norm_num, by norm_num, 3, by norm_num⟩
  · exact ⟨1, 1, 1, 4, by norm_num, by norm_num, 7, by norm_num⟩
  · exact ⟨0, 0, 4, 2, by norm_num, by norm_num, 12, by norm_num⟩
  · exact ⟨2, 1, 0, 4, by norm_num, by norm_num, 4, by norm_num⟩
  · exact ⟨2, 3, 0, 3, by norm_num, by norm_num, 6, by norm_num⟩
  · exact ⟨2, 3, 3, 1, by norm_num, by norm_num, 12, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨0, 0, 4, 3, by norm_num, by norm_num, 12, by norm_num⟩
  · exact ⟨0, 0, 1, 5, by norm_num, by norm_num, 6, by norm_num⟩
  · exact ⟨1, 1, 3, 4, by norm_num, by norm_num, 11, by norm_num⟩
  · exact ⟨1, 1, 1, 5, by norm_num, by norm_num, 7, by norm_num⟩
  · exact ⟨2, 3, 0, 4, by norm_num, by norm_num, 6, by norm_num⟩
  · exact ⟨2, 1, 0, 5, by norm_num, by norm_num, 4, by norm_num⟩
  · exact ⟨2, 1, 5, 1, by norm_num, by norm_num, 14, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨3, 4, 2, 2, by norm_num, by norm_num, 11, by norm_num⟩
  · exact ⟨2, 1, 5, 2, by norm_num, by norm_num, 14, by norm_num⟩
  · exact ⟨5, 1, 0, 3, by norm_num, by norm_num, 5, by norm_num⟩
  · exact ⟨1, 1, 3, 5, by norm_num, by norm_num, 11, by norm_num⟩
  · exact ⟨0, 0, 1, 6, by norm_num, by norm_num, 6, by norm_num⟩
  · exact ⟨2, 3, 0, 5, by norm_num, by norm_num, 6, by norm_num⟩
  · exact ⟨1, 1, 1, 6, by norm_num, by norm_num, 7, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨0, 0, 4, 5, by norm_num, by norm_num, 12, by norm_num⟩
  · exact ⟨5, 1, 0, 4, by norm_num, by norm_num, 5, by norm_num⟩
  · exact ⟨5, 1, 4, 1, by norm_num, by norm_num, 13, by norm_num⟩
  · exact ⟨5, 3, 1, 3, by norm_num, by norm_num, 9, by norm_num⟩
  · exact ⟨3, 0, 0, 6, by norm_num, by norm_num, 3, by norm_num⟩
  · exact ⟨2, 1, 5, 4, by norm_num, by norm_num, 14, by norm_num⟩
  · exact ⟨1, 1, 3, 6, by norm_num, by norm_num, 11, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨2, 3, 0, 6, by norm_num, by norm_num, 6, by norm_num⟩
  · exact ⟨0, 0, 1, 7, by norm_num, by norm_num, 6, by norm_num⟩
  · exact ⟨5, 1, 0, 5, by norm_num, by norm_num, 5, by norm_num⟩
  · exact ⟨0, 0, 4, 6, by norm_num, by norm_num, 12, by norm_num⟩
  · exact ⟨0, 4, 6, 1, by norm_num, by norm_num, 16, by norm_num⟩
  · exact ⟨2, 1, 0, 7, by norm_num, by norm_num, 4, by norm_num⟩
  · exact ⟨2, 1, 5, 5, by norm_num, by norm_num, 14, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨4, 4, 4, 3, by norm_num, by norm_num, 14, by norm_num⟩
  · exact ⟨2, 3, 3, 6, by norm_num, by norm_num, 12, by norm_num⟩
  · exact ⟨5, 3, 5, 0, by norm_num, by norm_num, 15, by norm_num⟩
  · exact ⟨1, 1, 3, 7, by norm_num, by norm_num, 11, by norm_num⟩
  · exact ⟨0, 4, 6, 3, by norm_num, by norm_num, 16, by norm_num⟩
  · exact ⟨2, 3, 0, 7, by norm_num, by norm_num, 6, by norm_num⟩
  · exact ⟨5, 3, 5, 2, by norm_num, by norm_num, 15, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨0, 0, 1, 8, by norm_num, by norm_num, 6, by norm_num⟩
  · exact ⟨2, 1, 5, 6, by norm_num, by norm_num, 14, by norm_num⟩
  · exact ⟨1, 1, 1, 8, by norm_num, by norm_num, 7, by norm_num⟩
  · exact ⟨0, 4, 6, 4, by norm_num, by norm_num, 16, by norm_num⟩
  · exact ⟨2, 1, 0, 8, by norm_num, by norm_num, 4, by norm_num⟩
  · exact ⟨3, 0, 6, 5, by norm_num, by norm_num, 15, by norm_num⟩
  · exact ⟨2, 3, 3, 7, by norm_num, by norm_num, 12, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨3, 0, 0, 8, by norm_num, by norm_num, 3, by norm_num⟩
  · exact ⟨3, 4, 0, 7, by norm_num, by norm_num, 7, by norm_num⟩
  · exact ⟨1, 1, 3, 8, by norm_num, by norm_num, 11, by norm_num⟩
  · exact ⟨5, 7, 1, 1, by norm_num, by norm_num, 11, by norm_num⟩
  · exact ⟨0, 4, 6, 5, by norm_num, by norm_num, 16, by norm_num⟩
  · exact ⟨2, 3, 8, 1, by norm_num, by norm_num, 18, by norm_num⟩
  · exact ⟨2, 1, 5, 7, by norm_num, by norm_num, 14, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨0, 0, 9, 0, by norm_num, by norm_num, 18, by norm_num⟩
  · exact ⟨0, 0, 1, 9, by norm_num, by norm_num, 6, by norm_num⟩
  · exact ⟨7, 4, 3, 3, by norm_num, by norm_num, 13, by norm_num⟩
  · exact ⟨1, 1, 1, 9, by norm_num, by norm_num, 7, by norm_num⟩
  · exact ⟨0, 0, 9, 2, by norm_num, by norm_num, 18, by norm_num⟩
  · exact ⟨1, 7, 6, 0, by norm_num, by norm_num, 17, by norm_num⟩
  · exact ⟨1, 7, 6, 1, by norm_num, by norm_num, 17, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨3, 4, 0, 8, by norm_num, by norm_num, 7, by norm_num⟩
  · exact ⟨0, 0, 9, 3, by norm_num, by norm_num, 18, by norm_num⟩
  · exact ⟨5, 1, 4, 7, by norm_num, by norm_num, 13, by norm_num⟩
  · exact ⟨1, 1, 3, 9, by norm_num, by norm_num, 11, by norm_num⟩
  · exact ⟨2, 3, 8, 4, by norm_num, by norm_num, 18, by norm_num⟩
  · exact ⟨2, 1, 5, 8, by norm_num, by norm_num, 14, by norm_num⟩
  · exact ⟨1, 7, 6, 3, by norm_num, by norm_num, 17, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨0, 0, 4, 9, by norm_num, by norm_num, 12, by norm_num⟩
  · exact ⟨6, 7, 3, 2, by norm_num, by norm_num, 14, by norm_num⟩
  · exact ⟨5, 3, 1, 8, by norm_num, by norm_num, 9, by norm_num⟩
  · exact ⟨0, 10, 0, 0, by norm_num, by norm_num, 10, by norm_num⟩
  · exact ⟨0, 0, 1, 10, by norm_num, by norm_num, 6, by norm_num⟩
  · exact ⟨1, 7, 6, 4, by norm_num, by norm_num, 17, by norm_num⟩
  · exact ⟨1, 1, 1, 10, by norm_num, by norm_num, 7, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨2, 1, 0, 10, by norm_num, by norm_num, 4, by norm_num⟩
  · exact ⟨0, 0, 9, 5, by norm_num, by norm_num, 18, by norm_num⟩
  · exact ⟨5, 1, 0, 9, by norm_num, by norm_num, 5, by norm_num⟩
  · exact ⟨5, 3, 5, 7, by norm_num, by norm_num, 15, by norm_num⟩
  · exact ⟨0, 10, 0, 3, by norm_num, by norm_num, 10, by norm_num⟩
  · exact ⟨3, 4, 2, 9, by norm_num, by norm_num, 11, by norm_num⟩
  · exact ⟨1, 1, 3, 10, by norm_num, by norm_num, 11, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨2, 3, 0, 10, by norm_num, by norm_num, 6, by norm_num⟩
  · exact ⟨1, 7, 8, 0, by norm_num, by norm_num, 19, by norm_num⟩
  · exact ⟨1, 7, 8, 1, by norm_num, by norm_num, 19, by norm_num⟩
  · exact ⟨0, 0, 4, 10, by norm_num, by norm_num, 12, by norm_num⟩
  · exact ⟨0, 0, 9, 6, by norm_num, by norm_num, 18, by norm_num⟩
  · exact ⟨1, 7, 8, 2, by norm_num, by norm_num, 19, by norm_num⟩
  · exact ⟨6, 1, 1, 9, by norm_num, by norm_num, 8, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨7, 6, 0, 6, by norm_num, by norm_num, 9, by norm_num⟩
  · exact ⟨0, 0, 1, 11, by norm_num, by norm_num, 6, by norm_num⟩
  · exact ⟨1, 7, 8, 3, by norm_num, by norm_num, 19, by norm_num⟩
  · exact ⟨1, 1, 1, 11, by norm_num, by norm_num, 7, by norm_num⟩
  · exact ⟨0, 4, 10, 3, by norm_num, by norm_num, 20, by norm_num⟩
  · exact ⟨2, 1, 0, 11, by norm_num, by norm_num, 4, by norm_num⟩
  · exact ⟨2, 7, 5, 7, by norm_num, by norm_num, 16, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨3, 4, 2, 10, by norm_num, by norm_num, 11, by norm_num⟩
  · exact ⟨0, 0, 9, 7, by norm_num, by norm_num, 18, by norm_num⟩
  · exact ⟨9, 1, 7, 0, by norm_num, by norm_num, 17, by norm_num⟩
  · exact ⟨0, 4, 10, 4, by norm_num, by norm_num, 20, by norm_num⟩
  · exact ⟨0, 4, 6, 9, by norm_num, by norm_num, 16, by norm_num⟩
  · exact ⟨2, 3, 0, 11, by norm_num, by norm_num, 6, by norm_num⟩
  · exact ⟨1, 7, 6, 7, by norm_num, by norm_num, 17, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨0, 0, 4, 11, by norm_num, by norm_num, 12, by norm_num⟩
  · exact ⟨2, 7, 9, 2, by norm_num, by norm_num, 20, by norm_num⟩
  · exact ⟨1, 7, 8, 5, by norm_num, by norm_num, 19, by norm_num⟩
  · exact ⟨5, 3, 5, 9, by norm_num, by norm_num, 15, by norm_num⟩
  · exact ⟨0, 4, 10, 5, by norm_num, by norm_num, 20, by norm_num⟩
  · exact ⟨2, 7, 5, 8, by norm_num, by norm_num, 16, by norm_num⟩
  · exact ⟨2, 3, 3, 11, by norm_num, by norm_num, 12, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨0, 0, 1, 12, by norm_num, by norm_num, 6, by norm_num⟩
  · exact ⟨3, 4, 0, 11, by norm_num, by norm_num, 7, by norm_num⟩
  · exact ⟨1, 1, 1, 12, by norm_num, by norm_num, 7, by norm_num⟩
  · exact ⟨4, 4, 4, 10, by norm_num, by norm_num, 14, by norm_num⟩
  · exact ⟨0, 10, 0, 7, by norm_num, by norm_num, 10, by norm_num⟩
  · exact ⟨1, 7, 6, 8, by norm_num, by norm_num, 17, by norm_num⟩
  · exact ⟨2, 1, 5, 11, by norm_num, by norm_num, 14, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨3, 0, 0, 12, by norm_num, by norm_num, 3, by norm_num⟩
  · exact ⟨3, 0, 12, 1, by norm_num, by norm_num, 21, by norm_num⟩
  · exact ⟨1, 1, 3, 12, by norm_num, by norm_num, 11, by norm_num⟩
  · exact ⟨4, 6, 2, 10, by norm_num, by norm_num, 12, by norm_num⟩
  · exact ⟨2, 3, 0, 12, by norm_num, by norm_num, 6, by norm_num⟩
  · exact ⟨2, 3, 8, 9, by norm_num, by norm_num, 18, by norm_num⟩
  · exact ⟨2, 7, 5, 9, by norm_num, by norm_num, 16, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨8, 4, 0, 9, by norm_num, by norm_num, 8, by norm_num⟩
  · exact ⟨0, 0, 9, 9, by norm_num, by norm_num, 18, by norm_num⟩
  · exact ⟨1, 7, 8, 7, by norm_num, by norm_num, 19, by norm_num⟩
  · exact ⟨0, 10, 0, 8, by norm_num, by norm_num, 10, by norm_num⟩
  · exact ⟨0, 4, 10, 7, by norm_num, by norm_num, 20, by norm_num⟩
  · exact ⟨2, 3, 3, 12, by norm_num, by norm_num, 12, by norm_num⟩
  · exact ⟨1, 7, 6, 9, by norm_num, by norm_num, 17, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨3, 0, 12, 4, by norm_num, by norm_num, 21, by norm_num⟩
  · exact ⟨0, 0, 1, 13, by norm_num, by norm_num, 6, by norm_num⟩
  · exact ⟨1, 13, 1, 0, by norm_num, by norm_num, 13, by norm_num⟩
  · exact ⟨1, 1, 1, 13, by norm_num, by norm_num, 7, by norm_num⟩
  · exact ⟨0, 4, 6, 11, by norm_num, by norm_num, 16, by norm_num⟩
  · exact ⟨2, 1, 0, 13, by norm_num, by norm_num, 4, by norm_num⟩
  · exact ⟨1, 13, 1, 2, by norm_num, by norm_num, 13, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨2, 3, 8, 10, by norm_num, by norm_num, 18, by norm_num⟩
  · exact ⟨1, 7, 8, 8, by norm_num, by norm_num, 19, by norm_num⟩
  · exact ⟨5, 3, 1, 12, by norm_num, by norm_num, 9, by norm_num⟩
  · exact ⟨0, 4, 10, 8, by norm_num, by norm_num, 20, by norm_num⟩
  · exact ⟨0, 0, 9, 10, by norm_num, by norm_num, 18, by norm_num⟩
  · exact ⟨2, 3, 0, 13, by norm_num, by norm_num, 6, by norm_num⟩
  · exact ⟨2, 1, 13, 3, by norm_num, by norm_num, 22, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨0, 0, 4, 13, by norm_num, by norm_num, 12, by norm_num⟩
  · exact ⟨1, 7, 6, 10, by norm_num, by norm_num, 17, by norm_num⟩
  · exact ⟨1, 13, 1, 4, by norm_num, by norm_num, 13, by norm_num⟩
  · exact ⟨9, 1, 9, 5, by norm_num, by norm_num, 19, by norm_num⟩
  · exact ⟨3, 0, 6, 12, by norm_num, by norm_num, 15, by norm_num⟩
  · exact ⟨2, 1, 13, 4, by norm_num, by norm_num, 22, by norm_num⟩
  · exact ⟨2, 3, 3, 13, by norm_num, by norm_num, 12, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨8, 10, 2, 5, by norm_num, by norm_num, 14, by norm_num⟩
  · exact ⟨3, 4, 0, 13, by norm_num, by norm_num, 7, by norm_num⟩
  · exact ⟨1, 7, 8, 9, by norm_num, by norm_num, 19, by norm_num⟩
  · exact ⟨0, 4, 6, 12, by norm_num, by norm_num, 16, by norm_num⟩
  · exact ⟨0, 0, 1, 14, by norm_num, by norm_num, 6, by norm_num⟩
  · exact ⟨2, 3, 8, 11, by norm_num, by norm_num, 18, by norm_num⟩
  · exact ⟨1, 1, 1, 14, by norm_num, by norm_num, 7, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨2, 1, 0, 14, by norm_num, by norm_num, 4, by norm_num⟩
  · exact ⟨0, 0, 9, 11, by norm_num, by norm_num, 18, by norm_num⟩
  · exact ⟨5, 3, 5, 12, by norm_num, by norm_num, 15, by norm_num⟩
  · exact ⟨5, 3, 1, 13, by norm_num, by norm_num, 9, by norm_num⟩
  · exact ⟨3, 0, 0, 14, by norm_num, by norm_num, 3, by norm_num⟩
  · exact ⟨6, 7, 11, 0, by norm_num, by norm_num, 22, by norm_num⟩
  · exact ⟨1, 1, 3, 14, by norm_num, by norm_num, 11, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨2, 3, 0, 14, by norm_num, by norm_num, 6, by norm_num⟩
  · exact ⟨2, 1, 13, 6, by norm_num, by norm_num, 22, by norm_num⟩
  · exact ⟨5, 1, 4, 13, by norm_num, by norm_num, 13, by norm_num⟩
  · exact ⟨0, 0, 4, 14, by norm_num, by norm_num, 12, by norm_num⟩
  · exact ⟨4, 10, 4, 9, by norm_num, by norm_num, 16, by norm_num⟩
  · exact ⟨1, 7, 8, 10, by norm_num, by norm_num, 19, by norm_num⟩
  · exact ⟨2, 7, 9, 9, by norm_num, by norm_num, 20, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨3, 0, 12, 8, by norm_num, by norm_num, 21, by norm_num⟩
  · exact ⟨2, 3, 3, 14, by norm_num, by norm_num, 12, by norm_num⟩
  · exact ⟨5, 3, 11, 8, by norm_num, by norm_num, 21, by norm_num⟩
  · exact ⟨1, 13, 1, 7, by norm_num, by norm_num, 13, by norm_num⟩
  · exact ⟨0, 4, 6, 13, by norm_num, by norm_num, 16, by norm_num⟩
  · exact ⟨2, 7, 5, 12, by norm_num, by norm_num, 16, by norm_num⟩
  · exact ⟨2, 1, 13, 7, by norm_num, by norm_num, 22, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨0, 0, 9, 12, by norm_num, by norm_num, 18, by norm_num⟩
  · exact ⟨0, 0, 1, 15, by norm_num, by norm_num, 6, by norm_num⟩
  · exact ⟨9, 1, 9, 8, by norm_num, by norm_num, 19, by norm_num⟩
  · exact ⟨1, 1, 1, 15, by norm_num, by norm_num, 7, by norm_num⟩
  · exact ⟨4, 10, 8, 7, by norm_num, by norm_num, 20, by norm_num⟩
  · exact ⟨1, 7, 6, 12, by norm_num, by norm_num, 17, by norm_num⟩
  · exact ⟨1, 15, 2, 1, by norm_num, by norm_num, 15, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨8, 12, 0, 5, by norm_num, by norm_num, 12, by norm_num⟩
  · exact ⟨1, 15, 2, 2, by norm_num, by norm_num, 15, by norm_num⟩
  · exact ⟨1, 7, 8, 11, by norm_num, by norm_num, 19, by norm_num⟩
  · exact ⟨1, 1, 3, 15, by norm_num, by norm_num, 11, by norm_num⟩
  · exact ⟨0, 4, 10, 11, by norm_num, by norm_num, 20, by norm_num⟩
  · exact ⟨2, 1, 13, 8, by norm_num, by norm_num, 22, by norm_num⟩
  · exact ⟨1, 15, 2, 3, by norm_num, by norm_num, 15, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨0, 0, 4, 15, by norm_num, by norm_num, 12, by norm_num⟩
  · exact ⟨2, 3, 15, 2, by norm_num, by norm_num, 24, by norm_num⟩
  · exact ⟨7, 4, 3, 13, by norm_num, by norm_num, 13, by norm_num⟩
  · exact ⟨0, 10, 0, 12, by norm_num, by norm_num, 10, by norm_num⟩
  · exact ⟨4, 6, 7, 12, by norm_num, by norm_num, 18, by norm_num⟩
  · exact ⟨1, 15, 2, 4, by norm_num, by norm_num, 15, by norm_num⟩
  · exact ⟨2, 3, 3, 15, by norm_num, by norm_num, 12, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨4, 6, 14, 1, by norm_num, by norm_num, 24, by norm_num⟩
  · exact ⟨0, 0, 9, 13, by norm_num, by norm_num, 18, by norm_num⟩
  · exact ⟨5, 1, 0, 15, by norm_num, by norm_num, 5, by norm_num⟩
  · exact ⟨1, 13, 1, 9, by norm_num, by norm_num, 13, by norm_num⟩
  · exact ⟨3, 0, 12, 10, by norm_num, by norm_num, 21, by norm_num⟩
  · exact ⟨2, 3, 15, 4, by norm_num, by norm_num, 24, by norm_num⟩
  · exact ⟨1, 7, 6, 13, by norm_num, by norm_num, 17, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨0, 0, 1, 16, by norm_num, by norm_num, 6, by norm_num⟩
  · exact ⟨0, 16, 1, 1, by norm_num, by norm_num, 14, by norm_num⟩
  · exact ⟨1, 1, 1, 16, by norm_num, by norm_num, 7, by norm_num⟩
  · exact ⟨0, 0, 16, 2, by norm_num, by norm_num, 24, by norm_num⟩
  · exact ⟨0, 16, 1, 2, by norm_num, by norm_num, 14, by norm_num⟩
  · exact ⟨6, 9, 1, 12, by norm_num, by norm_num, 12, by norm_num⟩
  · exact ⟨2, 3, 15, 5, by norm_num, by norm_num, 24, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨0, 0, 16, 3, by norm_num, by norm_num, 24, by norm_num⟩
  · exact ⟨0, 16, 1, 3, by norm_num, by norm_num, 14, by norm_num⟩
  · exact ⟨1, 1, 3, 16, by norm_num, by norm_num, 11, by norm_num⟩
  · exact ⟨8, 10, 2, 10, by norm_num, by norm_num, 14, by norm_num⟩
  · exact ⟨0, 10, 0, 13, by norm_num, by norm_num, 10, by norm_num⟩
  · exact ⟨3, 0, 6, 15, by norm_num, by norm_num, 15, by norm_num⟩
  · exact ⟨1, 13, 1, 10, by norm_num, by norm_num, 13, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨0, 16, 1, 4, by norm_num, by norm_num, 14, by norm_num⟩
  · exact ⟨2, 1, 13, 10, by norm_num, by norm_num, 22, by norm_num⟩
  · exact ⟨9, 1, 7, 12, by norm_num, by norm_num, 17, by norm_num⟩
  · exact ⟨4, 4, 12, 10, by norm_num, by norm_num, 22, by norm_num⟩
  · exact ⟨0, 0, 9, 14, by norm_num, by norm_num, 18, by norm_num⟩
  · exact ⟨2, 3, 3, 16, by norm_num, by norm_num, 12, by norm_num⟩
  · exact ⟨1, 15, 2, 7, by norm_num, by norm_num, 15, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨0, 0, 16, 5, by norm_num, by norm_num, 24, by norm_num⟩
  · exact ⟨0, 16, 1, 5, by norm_num, by norm_num, 14, by norm_num⟩
  · exact ⟨1, 7, 8, 13, by norm_num, by norm_num, 19, by norm_num⟩
  · exact ⟨4, 6, 14, 6, by norm_num, by norm_num, 24, by norm_num⟩
  · exact ⟨0, 4, 10, 13, by norm_num, by norm_num, 20, by norm_num⟩
  · exact ⟨2, 1, 5, 16, by norm_num, by norm_num, 14, by norm_num⟩
  · exact ⟨2, 3, 15, 7, by norm_num, by norm_num, 24, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨8, 10, 2, 11, by norm_num, by norm_num, 14, by norm_num⟩
  · exact ⟨0, 0, 1, 17, by norm_num, by norm_num, 6, by norm_num⟩
  · exact ⟨1, 1, 17, 0, by norm_num, by norm_num, 25, by norm_num⟩
  · exact ⟨0, 0, 16, 6, by norm_num, by norm_num, 24, by norm_num⟩
  · exact ⟨0, 16, 1, 6, by norm_num, by norm_num, 14, by norm_num⟩
  · exact ⟨1, 15, 2, 8, by norm_num, by norm_num, 15, by norm_num⟩
  · exact ⟨1, 1, 17, 2, by norm_num, by norm_num, 25, by norm_num⟩
  · exact (h8 (by norm_num)).elim
  · exact ⟨3, 0, 12, 12, by norm_num, by norm_num, 21, by norm_num⟩
  · exact ⟨3, 0, 0, 17, by norm_num, by norm_num, 3, by norm_num⟩
  · exact ⟨1, 15, 8, 3, by norm_num, by norm_num, 21, by norm_num⟩
  · exact ⟨1, 1, 3, 17, by norm_num, by norm_num, 11, by norm_num⟩

end LB5a338019

theorem OMA.solution : OMA.R_oeis_a338019_R1.H1 := LB5a338019.H1
