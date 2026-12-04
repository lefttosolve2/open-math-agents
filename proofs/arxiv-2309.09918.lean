import OMAStatements.S_arxiv_2309_09918
import Mathlib

open OMA.S_arxiv_2309_09918

namespace P2309

lemma c2 (a b : ℤ) (hb : b ≠ 0) : cf [a, b] = ((a * b + 1 : ℤ) : ℚ) / ((b : ℤ) : ℚ) := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  show (a : ℚ) + 1 / (b : ℚ) = _
  push_cast
  field_simp

lemma c3 (a b c : ℤ) (hc : c ≠ 0) (h : b * c + 1 ≠ 0) :
    cf [a, b, c] = ((a * (b * c + 1) + c : ℤ) : ℚ) / ((b * c + 1 : ℤ) : ℚ) := by
  have e : cf [a, b, c] = (a : ℚ) + 1 / cf [b, c] := rfl
  have h' : ((b * c + 1 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h
  have hc' : ((c : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hc
  rw [e, c2 b c hc, one_div_div]
  rw [eq_div_iff h', add_mul, div_mul_cancel₀ _ h']
  push_cast; ring

lemma c4 (a b c d : ℤ) (hd : d ≠ 0) (h1 : c * d + 1 ≠ 0) (h2 : b * (c * d + 1) + d ≠ 0) :
    cf [a, b, c, d] = ((a * (b * (c * d + 1) + d) + (c * d + 1) : ℤ) : ℚ) /
      ((b * (c * d + 1) + d : ℤ) : ℚ) := by
  have e : cf [a, b, c, d] = (a : ℚ) + 1 / cf [b, c, d] := rfl
  have h' : ((b * (c * d + 1) + d : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h2
  rw [e, c3 b c d hd h1, one_div_div]
  rw [eq_div_iff h', add_mul, div_mul_cancel₀ _ h']
  push_cast; ring

lemma c5 (a b c d e : ℤ) (he : e ≠ 0) (h1 : d * e + 1 ≠ 0) (h2 : c * (d * e + 1) + e ≠ 0)
    (h3 : b * (c * (d * e + 1) + e) + (d * e + 1) ≠ 0) :
    cf [a, b, c, d, e] = ((a * (b * (c * (d * e + 1) + e) + (d * e + 1)) + (c * (d * e + 1) + e) : ℤ) : ℚ) /
      ((b * (c * (d * e + 1) + e) + (d * e + 1) : ℤ) : ℚ) := by
  have e' : cf [a, b, c, d, e] = (a : ℚ) + 1 / cf [b, c, d, e] := rfl
  have h' : ((b * (c * (d * e + 1) + e) + (d * e + 1) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h3
  rw [e', c4 b c d e he h1 h2, one_div_div]
  rw [eq_div_iff h', add_mul, div_mul_cancel₀ _ h']
  push_cast; ring

lemma qeq (N D N' D' : ℤ) (hD : D ≠ 0) (hD' : D' ≠ 0) (h : N * D' = N' * D) :
    ((N : ℤ) : ℚ) / ((D : ℤ) : ℚ) = ((N' : ℤ) : ℚ) / ((D' : ℤ) : ℚ) := by
  rw [div_eq_div_iff (by exact_mod_cast hD) (by exact_mod_cast hD')]
  exact_mod_cast h

end P2309

open P2309

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_09918.main := by
  intro w v u H
  have hw1 : 1 ≤ w := by rcases H with ⟨h, -, -⟩ | ⟨h, -, -⟩ <;> omega
  have hwu : u = -1 → w = 1 := by
    intro hu
    rcases H with ⟨h, -, -⟩ | ⟨-, h, -⟩
    · exact h
    · rw [hu] at h; norm_num at h
  have hw2 : u ≠ -1 → 2 ≤ w := by
    intro hu
    rcases H with ⟨-, h, -⟩ | ⟨h, -, -⟩
    · exact absurd h hu
    · exact h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hv hu
    refine ⟨rfl, ?_⟩
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  · intro hv hu
    subst hv
    refine ⟨?_, ?_⟩
    · rw [c3 _ _ _ (by omega) (by omega), c2 _ _ (by omega)]
      exact qeq _ _ _ _ (by omega) (by omega) (by ring)
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
  · intro hv hu
    have hw := hwu hu
    subst hu hw
    refine ⟨?_, ?_⟩
    · rw [c3 _ _ _ (by omega) (by nlinarith), c3 _ _ _ (by omega) (by nlinarith)]
      exact qeq _ _ _ _ (by nlinarith) (by nlinarith) (by ring)
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega
  · intro hv hu
    refine ⟨?_, ?_⟩
    · rw [c3 _ _ _ (by omega) (by nlinarith), c4 _ _ _ _ (by omega) (by omega) (by nlinarith)]
      exact qeq _ _ _ _ (by nlinarith) (by nlinarith) (by ring)
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega
  · intro hv hu
    have hw := hw2 (by omega)
    subst hv
    refine ⟨?_, ?_⟩
    · rw [c3 _ _ _ (by omega) (by omega), c3 _ _ _ (by omega) (by omega)]
      exact qeq _ _ _ _ (by omega) (by omega) (by ring)
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega
  · intro hv hu
    subst hv
    refine ⟨?_, ?_⟩
    · rw [c3 _ _ _ (by omega) (by omega), c3 _ _ _ (by omega) (by nlinarith)]
      exact qeq _ _ _ _ (by omega) (by nlinarith) (by ring)
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega
  · intro hv hu
    refine ⟨?_, ?_⟩
    · rw [c3 _ _ _ (by omega) (by nlinarith),
        c5 _ _ _ _ _ (by omega) (by omega) (by nlinarith) (by nlinarith)]
      exact qeq _ _ _ _ (by nlinarith) (by nlinarith) (by ring)
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
  · intro hv hu
    subst hv
    refine ⟨?_, ?_⟩
    · rw [c3 _ _ _ (by omega) (by omega), c2 _ _ (by omega)]
      exact qeq _ _ _ _ (by omega) (by omega) (by ring)
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
  · intro hv hu
    have hw := hwu hu
    subst hu hw
    refine ⟨?_, ?_⟩
    · rw [c3 _ _ _ (by omega) (by omega), c4 _ _ _ _ (by omega) (by omega) (by omega)]
      exact qeq _ _ _ _ (by omega) (by omega) (by ring)
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega
  · intro hv hu
    refine ⟨?_, ?_⟩
    · rw [c3 _ _ _ (by omega) (by nlinarith), c4 _ _ _ _ (by omega) (by nlinarith) (by nlinarith)]
      exact qeq _ _ _ _ (by nlinarith) (by nlinarith) (by ring)
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega

