import OMAStatements.S_arxiv_2004_12025

open OMA.S_arxiv_2004_12025

namespace OMA.X_arxiv_2004_12025

theorem facts (χ : ℝ → ℝ) (_hodd : Function.Odd χ) (hrange : ∀ s, χ s ∈ Set.Icc (-1) 1)
    (hlo : ∀ s ≤ -1, χ s = -1) (hhi : ∀ s ≥ 1, χ s = 1)
    (hneg : ∀ s ∈ Set.Icc (-1) 0, χ s ≤ s) (hpos : ∀ s ∈ Set.Icc 0 1, s ≤ χ s)
    (a b : ℝ) (hab : a ≤ b) :
    a ≤ regularize χ a b ∧ regularize χ a b ≤ b ∧ (0 ≤ a → regularize χ a b = b) ∧
      (b ≤ 0 → regularize χ a b = a) ∧
      (a ≤ 0 → 0 ≤ b → 0 ≤ a + b → a + b ≤ regularize χ a b) ∧
      (a ≤ 0 → 0 ≤ b → a + b ≤ 0 → regularize χ a b ≤ a + b) := by
  rcases eq_or_lt_of_le hab with h | h
  · subst h
    have : regularize χ a a = a := by simp [regularize]
    rw [this]
    refine ⟨le_rfl, le_rfl, fun _ => rfl, fun _ => rfl, fun h1 h2 _ => by linarith,
      fun h1 h2 _ => by linarith⟩
  · have hd : 0 < b - a := by linarith
    set s := (b + a) / (b - a) with hs
    have hR : regularize χ a b = (b + a) / 2 + (b - a) / 2 * χ s := rfl
    have hr := hrange s
    rw [Set.mem_Icc] at hr
    rw [hR]
    have hsd : s * (b - a) = b + a := by rw [hs]; field_simp
    refine ⟨by nlinarith, by nlinarith, fun h0 => ?_, fun h0 => ?_, fun h1 h2 h3 => ?_,
      fun h1 h2 h3 => ?_⟩
    · have : 1 ≤ s := by rw [hs, le_div_iff₀ hd]; linarith
      rw [hhi s this]; ring
    · have : s ≤ -1 := by rw [hs, div_le_iff₀ hd]; linarith
      rw [hlo s this]; ring
    · have h0s : 0 ≤ s := by rw [hs]; apply div_nonneg <;> linarith
      have hs1 : s ≤ 1 := by rw [hs, div_le_iff₀ hd]; linarith
      have := hpos s ⟨h0s, hs1⟩
      nlinarith
    · have h0s : s ≤ 0 := by rw [hs]; apply div_nonpos_of_nonpos_of_nonneg <;> linarith
      have hs1 : -1 ≤ s := by rw [hs, le_div_iff₀ hd]; linarith
      have := hneg s ⟨hs1, h0s⟩
      nlinarith

theorem key (P Q a b z : ℝ) (hab : a ≤ b)
    (F : a ≤ P ∧ P ≤ b ∧ (0 ≤ a → P = b) ∧ (b ≤ 0 → P = a) ∧
      (a ≤ 0 → 0 ≤ b → 0 ≤ a + b → a + b ≤ P) ∧ (a ≤ 0 → 0 ≤ b → a + b ≤ 0 → P ≤ a + b))
    (G : min z a ≤ Q ∧ Q ≤ max z b ∧ (0 ≤ min z a → Q = max z b) ∧ (max z b ≤ 0 → Q = min z a) ∧
      (min z a ≤ 0 → 0 ≤ max z b → 0 ≤ min z a + max z b → min z a + max z b ≤ Q) ∧
      (min z a ≤ 0 → 0 ≤ max z b → min z a + max z b ≤ 0 → Q ≤ min z a + max z b))
    (hQ : a ≤ z → z ≤ b → Q = P) :
    |Q - P| ≤ 2 * |z| := by
  obtain ⟨F1, F2, F3, F4, F5, F6⟩ := F
  rcases le_total z a with hza | hza
  · rw [min_eq_left hza, max_eq_right (hza.trans hab)] at G
    obtain ⟨G1, G2, G3, G4, G5, G6⟩ := G
    rw [abs_le]
    rcases le_total 0 z with h0 | h0 <;> rcases le_total 0 a with h1 | h1 <;>
      rcases le_total 0 b with h2 | h2 <;> rcases le_total 0 (a + b) with h3 | h3 <;>
      rcases le_total 0 (z + b) with h4 | h4 <;>
      simp only [abs_of_nonneg, abs_of_nonpos, h0] <;>
      (try have e1 := F3 h1) <;> (try have e2 := F4 h2) <;> (try have e3 := F5 h1 h2 h3) <;>
      (try have e4 := F6 h1 h2 h3) <;> (try have e5 := G3 h0) <;> (try have e6 := G4 h2) <;>
      (try have e7 := G5 h0 h2 h4) <;> (try have e8 := G6 h0 h2 h4) <;>
      (try have e7' := G5 (hza.trans h1) h2 h4) <;>
      (try have e8' := G6 (hza.trans h1) h2 h4) <;>
      constructor <;> linarith
  · rcases le_total z b with hzb | hzb
    · rw [hQ hza hzb, sub_self, abs_zero]; positivity
    · rw [min_eq_right hza, max_eq_left hzb] at G
      obtain ⟨G1, G2, G3, G4, G5, G6⟩ := G
      rw [abs_le]
      rcases le_total 0 z with h0 | h0 <;> rcases le_total 0 a with h1 | h1 <;>
        rcases le_total 0 b with h2 | h2 <;> rcases le_total 0 (a + b) with h3 | h3 <;>
        rcases le_total 0 (a + z) with h4 | h4 <;>
        simp only [abs_of_nonneg, abs_of_nonpos, h0] <;>
        (try have e1 := F3 h1) <;> (try have e2 := F4 h2) <;> (try have e3 := F5 h1 h2 h3) <;>
        (try have e4 := F6 h1 h2 h3) <;> (try have e5 := G3 h1) <;> (try have e6 := G4 h0) <;>
        (try have e7 := G5 h1 h0 h4) <;> (try have e8 := G6 h1 h0 h4) <;>
        (try have e7' := G5 h1 (h2.trans hzb) h4) <;>
        (try have e8' := G6 h1 (h2.trans hzb) h4) <;>
        constructor <;> linarith

end OMA.X_arxiv_2004_12025

open OMA.X_arxiv_2004_12025 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2004_12025.main := by
  intro χ _ hodd hrange hlo hhi _ hneg hpos z xs
  have F := facts χ hodd hrange hlo hhi hneg hpos
  cases hxs : xs with
  | nil =>
    have := F z z le_rfl
    have hz : regularize χ z z = z := le_antisymm this.2.1 this.1
    simp [multiplier, hz]
    rcases le_total 0 z with h | h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_nonpos h]; linarith
  | cons x t =>
    rw [← hxs]
    have hne : xs ≠ [] := by rw [hxs]; simp
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (mt List.min?_eq_none_iff.mp hne)
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (mt List.max?_eq_none_iff.mp hne)
    have hab : a ≤ b := by
      have hamem := List.min?_mem ha
      exact (List.max?_eq_some_iff.mp hb).2 a hamem
    have hm1 : multiplier χ xs = regularize χ a b := by simp [multiplier, ha, hb]
    have hm2 : multiplier χ (z :: xs) = regularize χ (min z a) (max z b) := by
      simp [multiplier, List.min?_cons, List.max?_cons, ha, hb]
    rw [hm1, hm2]
    apply key _ _ a b z hab (F a b hab) (F _ _ (min_le_right z a |>.trans (hab.trans (le_max_right z b))))
    intro h1 h2
    rw [min_eq_right h1, max_eq_right h2]
