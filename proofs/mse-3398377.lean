import OMAStatements.S_mse_3398377

namespace OMA.S_mse_3398377

private lemma isMondrian_three {k a b : ℕ}
    (ha0 : 0 < a) (hak : a < k) (hb0 : 0 < b) (hbk : b < k) (hb : b ≠ k - b) :
    IsMondrian k [⟨0, 0, a, k⟩, ⟨a, 0, k - a, b⟩, ⟨a, b, k - a, k - b⟩] := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> dsimp <;> omega
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, false_implies, and_true]
    refine ⟨?_, ?_, fun _ => trivial⟩
    · intro s hs
      rcases hs with rfl | rfl
      · refine ⟨?_, ?_⟩
        · rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Rect.cells, Finset.mem_product, Finset.mem_Ico] at hp1 hp2
          omega
        · simp only [Rect.Congruent]
          omega
      · refine ⟨?_, ?_⟩
        · rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Rect.cells, Finset.mem_product, Finset.mem_Ico] at hp1 hp2
          omega
        · simp only [Rect.Congruent]
          omega
    · intro s hs
      rcases hs with rfl
      refine ⟨?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Rect.cells, Finset.mem_product, Finset.mem_Ico] at hp1 hp2
        omega
      · simp only [Rect.Congruent]
        omega
  · intro ⟨x, y⟩
    simp only [Finset.mem_product, Finset.mem_range, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, Rect.cells, Finset.mem_Ico]
    constructor
    · intro ⟨hx, hy⟩
      by_cases hxa : x < a
      · left; omega
      · by_cases hyb : y < b
        · right; left; omega
        · right; right; omega
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega

private lemma mondrianDefect_le_of_three {k a b d : ℕ}
    (ha0 : 0 < a) (hak : a < k) (hb0 : 0 < b) (hbk : b < k) (hb : b ≠ k - b)
    (h12 : a * k ≤ (k - a) * b + d)
    (h13 : a * k ≤ (k - a) * (k - b) + d)
    (h21 : (k - a) * b ≤ a * k + d)
    (h23 : (k - a) * b ≤ (k - a) * (k - b) + d)
    (h31 : (k - a) * (k - b) ≤ a * k + d)
    (h32 : (k - a) * (k - b) ≤ (k - a) * b + d) :
    mondrianDefect k ≤ d := by
  apply Nat.sInf_le
  refine ⟨[⟨0, 0, a, k⟩, ⟨a, 0, k - a, b⟩, ⟨a, b, k - a, k - b⟩],
    isMondrian_three ha0 hak hb0 hbk hb, ?_⟩
  intro r hr s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr hs
  rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;>
    simp only [Rect.area] <;> omega

private lemma mondrianDefect_nat_bound (k : ℕ) (hk_odd : Odd k) (hk3 : 3 ≤ k) :
    6 * mondrianDefect k ≤ 5 * k + 1 := by
  obtain ⟨m, rfl⟩ := hk_odd
  set n := (2 * m + 1) / 6
  have hmod : (2 * m + 1) % 6 = 1 ∨ (2 * m + 1) % 6 = 3 ∨ (2 * m + 1) % 6 = 5 := by omega
  rcases hmod with h1 | h3 | h5
  · have hk : 2 * m + 1 = 6 * n + 1 := by omega
    have hn : 1 ≤ n := by omega
    rw [hk]
    have hd : mondrianDefect (6 * n + 1) ≤ 5 * n + 1 := by
      apply mondrianDefect_le_of_three (a := 2 * n) (b := 3 * n)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      all_goals
        have hka : 6 * n + 1 - 2 * n = 4 * n + 1 := by omega
        have hkb : 6 * n + 1 - 3 * n = 3 * n + 1 := by omega
        simp only [hka, hkb]
        nlinarith
    omega
  · have hk : 2 * m + 1 = 6 * n + 3 := by omega
    rw [hk]
    have hd : mondrianDefect (6 * n + 3) ≤ 4 * n + 2 := by
      apply mondrianDefect_le_of_three (a := 2 * n + 1) (b := 3 * n + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      all_goals
        have hka : 6 * n + 3 - (2 * n + 1) = 4 * n + 2 := by omega
        have hkb : 6 * n + 3 - (3 * n + 1) = 3 * n + 2 := by omega
        simp only [hka, hkb]
        nlinarith
    omega
  · have hk : 2 * m + 1 = 6 * n + 5 := by omega
    rw [hk]
    have hd : mondrianDefect (6 * n + 5) ≤ 5 * n + 4 := by
      apply mondrianDefect_le_of_three (a := 2 * n + 2) (b := 3 * n + 2)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      all_goals
        have hka : 6 * n + 5 - (2 * n + 2) = 4 * n + 3 := by omega
        have hkb : 6 * n + 5 - (3 * n + 2) = 3 * n + 3 := by omega
        simp only [hka, hkb]
        nlinarith
    omega

end OMA.S_mse_3398377

theorem OMA.solution : type_of% @OMA.S_mse_3398377.main := by
  intro k hk_odd hk3
  have h := OMA.S_mse_3398377.mondrianDefect_nat_bound k hk_odd hk3
  have hR : ((6 * OMA.S_mse_3398377.mondrianDefect k : ℕ) : ℝ) ≤ ((5 * k + 1 : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at hR
  linarith
