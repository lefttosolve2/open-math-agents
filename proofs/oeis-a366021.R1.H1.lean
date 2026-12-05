import OMAReductions.R_oeis_a366021_R1

namespace OMA.A366021Small

open OMA.S_oeis_a366021

theorem next_eq (l : List ℕ) (m : ℕ) (h0 : l ≠ []) (h1 : l ≠ [1])
    (h : 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getLastD 0) ∧
      (m < l.length + 1 → 1 < Nat.gcd m (l.getD (l.length - m) 0)))
    (hlow : ∀ k < m, ¬ (0 < k ∧ k ∉ l ∧ 1 < Nat.gcd k (l.getLastD 0) ∧
      (k < l.length + 1 → 1 < Nat.gcd k (l.getD (l.length - k) 0)))) :
    next l = m := by
  unfold next
  rw [if_neg h0, if_neg h1]
  apply le_antisymm (Nat.sInf_le h)
  apply le_csInf ⟨m, h⟩
  intro k hk
  by_contra hlt
  exact hlow k (by omega) hk

theorem p0 : pre 0 = [] := rfl

theorem p1 : pre 1 = [1] := by
  rw [pre, p0]
  simp [next]

theorem p2 : pre 2 = [1, 2] := by
  rw [pre, p1]
  simp [next]

theorem p3 : pre 3 = [1, 2, 4] := by
  rw [pre, p2, next_eq _ 4 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p4 : pre 4 = [1, 2, 4, 6] := by
  rw [pre, p3, next_eq _ 6 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p5 : pre 5 = [1, 2, 4, 6, 8] := by
  rw [pre, p4, next_eq _ 8 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p6 : pre 6 = [1, 2, 4, 6, 8, 10] := by
  rw [pre, p5, next_eq _ 10 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p7 : pre 7 = [1, 2, 4, 6, 8, 10, 12] := by
  rw [pre, p6, next_eq _ 12 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p8 : pre 8 = [1, 2, 4, 6, 8, 10, 12, 9] := by
  rw [pre, p7, next_eq _ 9 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p9 : pre 9 = [1, 2, 4, 6, 8, 10, 12, 9, 15] := by
  rw [pre, p8, next_eq _ 15 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p10 : pre 10 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3] := by
  rw [pre, p9, next_eq _ 3 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p11 : pre 11 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18] := by
  rw [pre, p10, next_eq _ 18 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p12 : pre 12 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14] := by
  rw [pre, p11, next_eq _ 14 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p13 : pre 13 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16] := by
  rw [pre, p12, next_eq _ 16 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p14 : pre 14 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20] := by
  rw [pre, p13, next_eq _ 20 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p15 : pre 15 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22] := by
  rw [pre, p14, next_eq _ 22 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p16 : pre 16 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24] := by
  rw [pre, p15, next_eq _ 24 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p17 : pre 17 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21] := by
  rw [pre, p16, next_eq _ 21 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p18 : pre 18 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27] := by
  rw [pre, p17, next_eq _ 27 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p19 : pre 19 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30] := by
  rw [pre, p18, next_eq _ 30 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p20 : pre 20 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25] := by
  rw [pre, p19, next_eq _ 25 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p21 : pre 21 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35] := by
  rw [pre, p20, next_eq _ 35 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p22 : pre 22 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28] := by
  rw [pre, p21, next_eq _ 28 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p23 : pre 23 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26] := by
  rw [pre, p22, next_eq _ 26 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p24 : pre 24 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32] := by
  rw [pre, p23, next_eq _ 32 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p25 : pre 25 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34] := by
  rw [pre, p24, next_eq _ 34 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p26 : pre 26 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36] := by
  rw [pre, p25, next_eq _ 36 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p27 : pre 27 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33] := by
  rw [pre, p26, next_eq _ 33 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p28 : pre 28 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39] := by
  rw [pre, p27, next_eq _ 39 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p29 : pre 29 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42] := by
  rw [pre, p28, next_eq _ 42 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p30 : pre 30 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38] := by
  rw [pre, p29, next_eq _ 38 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p31 : pre 31 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40] := by
  rw [pre, p30, next_eq _ 40 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p32 : pre 32 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44] := by
  rw [pre, p31, next_eq _ 44 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p33 : pre 33 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46] := by
  rw [pre, p32, next_eq _ 46 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p34 : pre 34 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48] := by
  rw [pre, p33, next_eq _ 48 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p35 : pre 35 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45] := by
  rw [pre, p34, next_eq _ 45 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p36 : pre 36 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5] := by
  rw [pre, p35, next_eq _ 5 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p37 : pre 37 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50] := by
  rw [pre, p36, next_eq _ 50 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p38 : pre 38 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52] := by
  rw [pre, p37, next_eq _ 52 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p39 : pre 39 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54] := by
  rw [pre, p38, next_eq _ 54 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p40 : pre 40 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51] := by
  rw [pre, p39, next_eq _ 51 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p41 : pre 41 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57] := by
  rw [pre, p40, next_eq _ 57 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p42 : pre 42 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60] := by
  rw [pre, p41, next_eq _ 60 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p43 : pre 43 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60, 55] := by
  rw [pre, p42, next_eq _ 55 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p44 : pre 44 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60, 55, 65] := by
  rw [pre, p43, next_eq _ 65 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p45 : pre 45 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60, 55, 65, 70] := by
  rw [pre, p44, next_eq _ 70 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p46 : pre 46 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60, 55, 65, 70, 49] := by
  rw [pre, p45, next_eq _ 49 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p47 : pre 47 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60, 55, 65, 70, 49, 56] := by
  rw [pre, p46, next_eq _ 56 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p48 : pre 48 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60, 55, 65, 70, 49, 56, 58] := by
  rw [pre, p47, next_eq _ 58 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p49 : pre 49 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60, 55, 65, 70, 49, 56, 58, 62] := by
  rw [pre, p48, next_eq _ 62 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p50 : pre 50 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60, 55, 65, 70, 49, 56, 58, 62, 64] := by
  rw [pre, p49, next_eq _ 64 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p51 : pre 51 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60, 55, 65, 70, 49, 56, 58, 62, 64, 66] := by
  rw [pre, p50, next_eq _ 66 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p52 : pre 52 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60, 55, 65, 70, 49, 56, 58, 62, 64, 66, 63] := by
  rw [pre, p51, next_eq _ 63 (by simp) (by simp) (by decide) (by decide)]
  rfl

theorem p53 : pre 53 = [1, 2, 4, 6, 8, 10, 12, 9, 15, 3, 18, 14, 16, 20, 22, 24, 21, 27, 30, 25, 35, 28, 26, 32, 34, 36, 33, 39, 42, 38, 40, 44, 46, 48, 45, 5, 50, 52, 54, 51, 57, 60, 55, 65, 70, 49, 56, 58, 62, 64, 66, 63, 7] := by
  rw [pre, p52, next_eq _ 7 (by simp) (by simp) (by decide) (by decide)]
  rfl

end OMA.A366021Small

open OMA.A366021Small in
theorem OMA.solution : OMA.R_oeis_a366021_R1.H1 := by
  intro m h0 h10
  interval_cases m
  · exact ⟨0, by simp [OMA.S_oeis_a366021.a, p0, OMA.S_oeis_a366021.next]⟩
  · exact ⟨1, by simp [OMA.S_oeis_a366021.a, p1, OMA.S_oeis_a366021.next]⟩
  · refine ⟨9, ?_⟩
    rw [OMA.S_oeis_a366021.a, p9]
    exact next_eq _ _ (by simp) (by simp) (by decide) (by decide)
  · refine ⟨2, ?_⟩
    rw [OMA.S_oeis_a366021.a, p2]
    exact next_eq _ _ (by simp) (by simp) (by decide) (by decide)
  · refine ⟨35, ?_⟩
    rw [OMA.S_oeis_a366021.a, p35]
    exact next_eq _ _ (by simp) (by simp) (by decide) (by decide)
  · refine ⟨3, ?_⟩
    rw [OMA.S_oeis_a366021.a, p3]
    exact next_eq _ _ (by simp) (by simp) (by decide) (by decide)
  · refine ⟨52, ?_⟩
    rw [OMA.S_oeis_a366021.a, p52]
    exact next_eq _ _ (by simp) (by simp) (by decide) (by decide)
  · refine ⟨4, ?_⟩
    rw [OMA.S_oeis_a366021.a, p4]
    exact next_eq _ _ (by simp) (by simp) (by decide) (by decide)
  · refine ⟨7, ?_⟩
    rw [OMA.S_oeis_a366021.a, p7]
    exact next_eq _ _ (by simp) (by simp) (by decide) (by decide)
  · refine ⟨5, ?_⟩
    rw [OMA.S_oeis_a366021.a, p5]
    exact next_eq _ _ (by simp) (by simp) (by decide) (by decide)
