import OMAStatements.S_arxiv_2610_05838
import Mathlib

open OMA.S_arxiv_2610_05838

private lemma midpoint_mem_openSegment' {a b p q : ℝ × ℝ}
    (hp : p ∈ segment ℝ a b) (hq : q ∈ segment ℝ a b) (hpq : p ≠ q) :
    ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) ∈ openSegment ℝ a b := by
  rcases hp with ⟨u1, v1, hu1, hv1, huv1, rfl⟩
  rcases hq with ⟨u2, v2, hu2, hv2, huv2, rfl⟩
  have hne : u1 ≠ u2 := by
    intro h
    apply hpq
    have hv : v1 = v2 := by linarith
    rw [h, hv]
  refine ⟨(u1 + u2) / 2, (v1 + v2) / 2, ?_, ?_, by linarith, ?_⟩
  · rcases lt_or_gt_of_ne hne with h | h <;> linarith
  · have hvne : v1 ≠ v2 := by intro h; exact hne (by linarith)
    rcases lt_or_gt_of_ne hvne with h | h <;> linarith
  · ext <;> simp <;> ring

private lemma unique_inter {a1 b1 a2 b2 p q : ℝ × ℝ}
    (hdisj : Disjoint (openSegment ℝ a1 b1) (openSegment ℝ a2 b2))
    (hp1 : p ∈ segment ℝ a1 b1) (hp2 : p ∈ segment ℝ a2 b2)
    (hq1 : q ∈ segment ℝ a1 b1) (hq2 : q ∈ segment ℝ a2 b2) : p = q := by
  by_contra hpq
  have hm1 := midpoint_mem_openSegment' hp1 hq1 hpq
  have hm2 := midpoint_mem_openSegment' hp2 hq2 hpq
  exact Set.disjoint_left.mp hdisj hm1 hm2

private lemma mem_horiz_segment {a b p : ℝ × ℝ} (hab : a.2 = b.2) (hne : a ≠ b) :
    p ∈ segment ℝ a b ↔ p.2 = a.2 ∧ min a.1 b.1 ≤ p.1 ∧ p.1 ≤ max a.1 b.1 := by
  have h1ne : a.1 ≠ b.1 := fun h => hne (Prod.ext h hab)
  constructor
  · rintro ⟨u, v, hu, hv, huv, rfl⟩
    refine ⟨by simp [← hab]; linear_combination a.2 * huv, ?_, ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      have h1 : u * min a.1 b.1 ≤ u * a.1 := mul_le_mul_of_nonneg_left (min_le_left _ _) hu
      have h2 : v * min a.1 b.1 ≤ v * b.1 := mul_le_mul_of_nonneg_left (min_le_right _ _) hv
      linarith [show (u + v) * min a.1 b.1 = min a.1 b.1 by rw [huv, one_mul]]
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      have h1 : u * a.1 ≤ u * max a.1 b.1 := mul_le_mul_of_nonneg_left (le_max_left _ _) hu
      have h2 : v * b.1 ≤ v * max a.1 b.1 := mul_le_mul_of_nonneg_left (le_max_right _ _) hv
      linarith [show (u + v) * max a.1 b.1 = max a.1 b.1 by rw [huv, one_mul]]
  · rintro ⟨hp2, hlo, hhi⟩
    set t : ℝ := (p.1 - a.1) / (b.1 - a.1)
    have ht0 : 0 ≤ t := by
      dsimp [t]
      rcases lt_or_gt_of_ne h1ne with h | h
      · rw [min_eq_left h.le] at hlo; exact div_nonneg (by linarith) (by linarith)
      · rw [max_eq_left h.le] at hhi; exact div_nonneg_of_nonpos (by linarith) (by linarith)
    have ht1 : t ≤ 1 := by
      dsimp [t]
      rcases lt_or_gt_of_ne h1ne with h | h
      · rw [max_eq_right h.le] at hhi; rw [div_le_one (by linarith)]; linarith
      · rw [min_eq_right h.le] at hlo
        have : (p.1 - a.1) / (b.1 - a.1) = (a.1 - p.1) / (a.1 - b.1) := by
          field_simp [sub_ne_zero.mpr h1ne.symm]; ring
        rw [this, div_le_one (by linarith)]; linarith
    refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      dsimp [t]; field_simp [sub_ne_zero.mpr h1ne.symm]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, ← hab, hp2]; ring

private lemma mem_horiz_openSegment {a b p : ℝ × ℝ} (hab : a.2 = b.2) (hne : a ≠ b) :
    p ∈ openSegment ℝ a b ↔ p.2 = a.2 ∧ min a.1 b.1 < p.1 ∧ p.1 < max a.1 b.1 := by
  have h1ne : a.1 ≠ b.1 := fun h => hne (Prod.ext h hab)
  constructor
  · rintro ⟨u, v, hu, hv, huv, rfl⟩
    refine ⟨by simp [← hab]; linear_combination a.2 * huv, ?_, ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rcases lt_or_gt_of_ne h1ne with h | h
      · rw [min_eq_left h.le]
        have : u * a.1 + v * b.1 - a.1 = v * (b.1 - a.1) := by linear_combination a.1 * huv
        nlinarith
      · rw [min_eq_right h.le]
        have : u * a.1 + v * b.1 - b.1 = u * (a.1 - b.1) := by linear_combination b.1 * huv
        nlinarith
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rcases lt_or_gt_of_ne h1ne with h | h
      · rw [max_eq_right h.le]
        have : b.1 - (u * a.1 + v * b.1) = u * (b.1 - a.1) := by linear_combination -b.1 * huv
        nlinarith
      · rw [max_eq_left h.le]
        have : a.1 - (u * a.1 + v * b.1) = v * (a.1 - b.1) := by linear_combination -a.1 * huv
        nlinarith
  · rintro ⟨hp2, hlo, hhi⟩
    set t : ℝ := (p.1 - a.1) / (b.1 - a.1)
    have ht0 : 0 < t := by
      dsimp [t]
      rcases lt_or_gt_of_ne h1ne with h | h
      · rw [min_eq_left h.le] at hlo; exact div_pos (by linarith) (by linarith)
      · rw [max_eq_left h.le] at hhi; exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    have ht1 : t < 1 := by
      dsimp [t]
      rcases lt_or_gt_of_ne h1ne with h | h
      · rw [max_eq_right h.le] at hhi; rw [div_lt_one (by linarith)]; linarith
      · rw [min_eq_right h.le] at hlo
        have : (p.1 - a.1) / (b.1 - a.1) = (a.1 - p.1) / (a.1 - b.1) := by
          field_simp [sub_ne_zero.mpr h1ne.symm]; ring
        rw [this, div_lt_one (by linarith)]; linarith
    refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      dsimp [t]; field_simp [sub_ne_zero.mpr h1ne.symm]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, ← hab, hp2]; ring

private lemma mem_vert_segment {a b p : ℝ × ℝ} (hab : a.1 = b.1) (hne : a ≠ b) :
    p ∈ segment ℝ a b ↔ p.1 = a.1 ∧ min a.2 b.2 ≤ p.2 ∧ p.2 ≤ max a.2 b.2 := by
  have hsw : p ∈ segment ℝ a b ↔ p.swap ∈ segment ℝ a.swap b.swap := by
    constructor
    · rintro ⟨u, v, hu, hv, huv, rfl⟩
      exact ⟨u, v, hu, hv, huv, by ext <;> simp⟩
    · rintro ⟨u, v, hu, hv, huv, h⟩
      exact ⟨u, v, hu, hv, huv, by ext <;> [exact congrArg Prod.snd h; exact congrArg Prod.fst h]⟩
  rw [hsw, mem_horiz_segment hab (fun h => hne (Prod.swap_injective h))]
  rfl

private lemma mem_vert_openSegment {a b p : ℝ × ℝ} (hab : a.1 = b.1) (hne : a ≠ b) :
    p ∈ openSegment ℝ a b ↔ p.1 = a.1 ∧ min a.2 b.2 < p.2 ∧ p.2 < max a.2 b.2 := by
  have hsw : p ∈ openSegment ℝ a b ↔ p.swap ∈ openSegment ℝ a.swap b.swap := by
    constructor
    · rintro ⟨u, v, hu, hv, huv, rfl⟩
      exact ⟨u, v, hu, hv, huv, by ext <;> simp⟩
    · rintro ⟨u, v, hu, hv, huv, h⟩
      exact ⟨u, v, hu, hv, huv, by ext <;> [exact congrArg Prod.snd h; exact congrArg Prod.fst h]⟩
  rw [hsw, mem_horiz_openSegment hab (fun h => hne (Prod.swap_injective h))]
  rfl

private lemma two_horiz_one_common {a0 b0 a1 b1 a2 b2 : ℝ × ℝ}
    (hne0 : a0 ≠ b0) (hne1 : a1 ≠ b1) (hne2 : a2 ≠ b2)
    (hh0 : a0.2 = b0.2) (hh1 : a1.2 = b1.2) (hax2 : a2.1 = b2.1 ∨ a2.2 = b2.2)
    (hi01 : (segment ℝ a0 b0 ∩ segment ℝ a1 b1).Nonempty)
    (hi02 : (segment ℝ a0 b0 ∩ segment ℝ a2 b2).Nonempty)
    (hi12 : (segment ℝ a1 b1 ∩ segment ℝ a2 b2).Nonempty)
    (hd01 : Disjoint (openSegment ℝ a0 b0) (openSegment ℝ a1 b1))
    (_hd02 : Disjoint (openSegment ℝ a0 b0) (openSegment ℝ a2 b2))
    (_hd12 : Disjoint (openSegment ℝ a1 b1) (openSegment ℝ a2 b2)) :
    ∃ p : ℝ × ℝ, p ∈ segment ℝ a0 b0 ∧ p ∈ segment ℝ a1 b1 ∧ p ∈ segment ℝ a2 b2 := by
  obtain ⟨p, hp0, hp1⟩ := hi01
  obtain ⟨q0, hq00, hq02⟩ := hi02
  obtain ⟨q1, hq11, hq12⟩ := hi12
  rw [mem_horiz_segment hh0 hne0] at hp0 hq00
  rw [mem_horiz_segment hh1 hne1] at hp1 hq11
  have hy : a0.2 = a1.2 := by linarith [hp0.1, hp1.1]
  have hsep : max a0.1 b0.1 ≤ min a1.1 b1.1 ∨ max a1.1 b1.1 ≤ min a0.1 b0.1 := by
    by_contra hnot
    push Not at hnot
    let x := (max (min a0.1 b0.1) (min a1.1 b1.1) + min (max a0.1 b0.1) (max a1.1 b1.1)) / 2
    have hlo : max (min a0.1 b0.1) (min a1.1 b1.1) < min (max a0.1 b0.1) (max a1.1 b1.1) := by
      have h0lt : min a0.1 b0.1 < max a0.1 b0.1 := by
        have : a0.1 ≠ b0.1 := fun h => hne0 (Prod.ext h hh0)
        rcases lt_or_gt_of_ne this with h | h <;> simp [h.le, h]
      have h1lt : min a1.1 b1.1 < max a1.1 b1.1 := by
        have : a1.1 ≠ b1.1 := fun h => hne1 (Prod.ext h hh1)
        rcases lt_or_gt_of_ne this with h | h <;> simp [h.le, h]
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨h0lt, hnot.2⟩, ⟨hnot.1, h1lt⟩⟩
    have hm0 : (x, a0.2) ∈ openSegment ℝ a0 b0 := by
      rw [mem_horiz_openSegment hh0 hne0]
      refine ⟨rfl, ?_, ?_⟩
      · have := le_max_left (min a0.1 b0.1) (min a1.1 b1.1); dsimp only [x]; linarith
      · have := min_le_left (max a0.1 b0.1) (max a1.1 b1.1); dsimp only [x]; linarith
    have hm1 : (x, a0.2) ∈ openSegment ℝ a1 b1 := by
      rw [mem_horiz_openSegment hh1 hne1]
      refine ⟨hy, ?_, ?_⟩
      · have := le_max_right (min a0.1 b0.1) (min a1.1 b1.1); dsimp only [x]; linarith
      · have := min_le_right (max a0.1 b0.1) (max a1.1 b1.1); dsimp only [x]; linarith
    exact Set.disjoint_left.mp hd01 hm0 hm1
  refine ⟨p, (mem_horiz_segment hh0 hne0).mpr hp0, (mem_horiz_segment hh1 hne1).mpr hp1, ?_⟩
  rcases hax2 with hv2 | hh2
  · rw [mem_vert_segment hv2 hne2] at hq02 hq12 ⊢
    have hpx : p.1 = a2.1 := by
      rcases hsep with h | h <;> linarith [hp0.2.1, hp0.2.2, hp1.2.1, hp1.2.2,
        hq00.2.1, hq00.2.2, hq11.2.1, hq11.2.2, hq02.1, hq12.1]
    exact ⟨hpx, by linarith [hp0.1, hq00.1, hq02.2.1], by linarith [hp0.1, hq00.1, hq02.2.2]⟩
  · rw [mem_horiz_segment hh2 hne2] at hq02 hq12 ⊢
    refine ⟨by linarith [hp0.1, hq00.1, hq02.1], ?_, ?_⟩
    · rcases hsep with h | h <;> linarith [hp0.2.1, hp0.2.2, hp1.2.1, hp1.2.2,
        hq00.2.1, hq00.2.2, hq11.2.1, hq11.2.2, hq02.2.1, hq12.2.1]
    · rcases hsep with h | h <;> linarith [hp0.2.1, hp0.2.2, hp1.2.1, hp1.2.2,
        hq00.2.1, hq00.2.2, hq11.2.1, hq11.2.2, hq02.2.2, hq12.2.2]

private lemma triangle_common (a b : Fin 3 → ℝ × ℝ)
    (hne : ∀ i, a i ≠ b i)
    (hax : ∀ i, (a i).1 = (b i).1 ∨ (a i).2 = (b i).2)
    (hi : ∀ i j, i ≠ j → (segment ℝ (a i) (b i) ∩ segment ℝ (a j) (b j)).Nonempty)
    (hd : ∀ i j, i ≠ j → Disjoint (openSegment ℝ (a i) (b i)) (openSegment ℝ (a j) (b j))) :
    ∃! p : ℝ × ℝ, ∀ i, p ∈ segment ℝ (a i) (b i) := by
  have hex_pair : ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (((a i).2 = (b i).2 ∧ (a j).2 = (b j).2) ∨ ((a i).1 = (b i).1 ∧ (a j).1 = (b j).1)) := by
    rcases hax 0 with h0 | h0 <;> rcases hax 1 with h1 | h1 <;> rcases hax 2 with h2 | h2
    · exact ⟨0, 1, 2, by decide, by decide, by decide, Or.inr ⟨h0, h1⟩⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, Or.inr ⟨h0, h1⟩⟩
    · exact ⟨0, 2, 1, by decide, by decide, by decide, Or.inr ⟨h0, h2⟩⟩
    · exact ⟨1, 2, 0, by decide, by decide, by decide, Or.inl ⟨h1, h2⟩⟩
    · exact ⟨1, 2, 0, by decide, by decide, by decide, Or.inr ⟨h1, h2⟩⟩
    · exact ⟨0, 2, 1, by decide, by decide, by decide, Or.inl ⟨h0, h2⟩⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, Or.inl ⟨h0, h1⟩⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, Or.inl ⟨h0, h1⟩⟩
  obtain ⟨i, j, k, hij, hik, hjk, hsame⟩ := hex_pair
  have hex : ∃ p : ℝ × ℝ, ∀ r : Fin 3, p ∈ segment ℝ (a r) (b r) := by
    have hcover : ∀ r : Fin 3, r = i ∨ r = j ∨ r = k := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> decide
    rcases hsame with ⟨hhi, hhj⟩ | ⟨hvi, hvj⟩
    · obtain ⟨p, hpi, hpj, hpk⟩ := two_horiz_one_common (hne i) (hne j) (hne k) hhi hhj (hax k)
        (hi i j hij) (hi i k hik) (hi j k hjk) (hd i j hij) (hd i k hik) (hd j k hjk)
      refine ⟨p, fun r => ?_⟩
      rcases hcover r with rfl | rfl | rfl <;> assumption
    · let a' : Fin 3 → ℝ × ℝ := fun r => (a r).swap
      let b' : Fin 3 → ℝ × ℝ := fun r => (b r).swap
      have hsw_seg (r : Fin 3) (p : ℝ × ℝ) :
          p ∈ segment ℝ (a r) (b r) ↔ p.swap ∈ segment ℝ (a' r) (b' r) := by
        constructor
        · rintro ⟨u, v, hu, hv, huv, rfl⟩; exact ⟨u, v, hu, hv, huv, by ext <;> simp [a', b']⟩
        · rintro ⟨u, v, hu, hv, huv, h⟩
          exact ⟨u, v, hu, hv, huv, by ext <;> [exact congrArg Prod.snd h; exact congrArg Prod.fst h]⟩
      have hsw_open (r : Fin 3) (p : ℝ × ℝ) :
          p ∈ openSegment ℝ (a r) (b r) ↔ p.swap ∈ openSegment ℝ (a' r) (b' r) := by
        constructor
        · rintro ⟨u, v, hu, hv, huv, rfl⟩; exact ⟨u, v, hu, hv, huv, by ext <;> simp [a', b']⟩
        · rintro ⟨u, v, hu, hv, huv, h⟩
          exact ⟨u, v, hu, hv, huv, by ext <;> [exact congrArg Prod.snd h; exact congrArg Prod.fst h]⟩
      have hi' : ∀ r s, r ≠ s → (segment ℝ (a' r) (b' r) ∩ segment ℝ (a' s) (b' s)).Nonempty :=
        fun r s hrs => let ⟨p, hp1, hp2⟩ := hi r s hrs; ⟨p.swap, (hsw_seg r p).mp hp1, (hsw_seg s p).mp hp2⟩
      have hd' : ∀ r s, r ≠ s → Disjoint (openSegment ℝ (a' r) (b' r)) (openSegment ℝ (a' s) (b' s)) :=
        fun r s hrs => Set.disjoint_left.mpr fun p hp1 hp2 =>
          Set.disjoint_left.mp (hd r s hrs) ((hsw_open r p.swap).mpr (by simpa using hp1))
            ((hsw_open s p.swap).mpr (by simpa using hp2))
      obtain ⟨p', hpi, hpj, hpk⟩ := two_horiz_one_common
        (fun h => hne i (Prod.swap_injective h))
        (fun h => hne j (Prod.swap_injective h))
        (fun h => hne k (Prod.swap_injective h))
        hvi hvj (Or.symm (hax k))
        (hi' i j hij) (hi' i k hik) (hi' j k hjk) (hd' i j hij) (hd' i k hik) (hd' j k hjk)
      refine ⟨p'.swap, fun r => ?_⟩
      rw [hsw_seg r p'.swap, Prod.swap_swap]
      rcases hcover r with rfl | rfl | rfl <;> assumption
  obtain ⟨p, hp⟩ := hex
  exact ⟨p, hp, fun q hq => unique_inter (hd 0 1 (by decide)) (hq 0) (hq 1) (hp 0) (hp 1)⟩

private lemma openSegment_contradicts_three_others {a0 b0 : ℝ × ℝ} {a b : Fin 3 → ℝ × ℝ}
    (hne0 : a0 ≠ b0) (hh0 : a0.2 = b0.2)
    (hne : ∀ i, a i ≠ b i) (hax : ∀ i, (a i).1 = (b i).1 ∨ (a i).2 = (b i).2)
    {p : ℝ × ℝ} (hp0 : p ∈ openSegment ℝ a0 b0) (hp : ∀ i, p ∈ segment ℝ (a i) (b i))
    (hd0 : ∀ i, Disjoint (openSegment ℝ a0 b0) (openSegment ℝ (a i) (b i)))
    (hd : ∀ i j, i ≠ j → Disjoint (openSegment ℝ (a i) (b i)) (openSegment ℝ (a j) (b j))) :
    False := by
  rw [mem_horiz_openSegment hh0 hne0] at hp0
  have hvert : ∀ i : Fin 3, (a i).1 = (b i).1 := by
    intro i
    rcases hax i with hv | hh
    · exact hv
    · exfalso
      have hpi := (mem_horiz_segment hh (hne i)).mp (hp i)
      have hne_i : (a i).1 ≠ (b i).1 := fun h => hne i (Prod.ext h hh)
      have hlt_i : min (a i).1 (b i).1 < max (a i).1 (b i).1 := by
        rcases lt_or_gt_of_ne hne_i with h | h <;> simp [h.le, h]
      by_cases hright : p.1 < max (a i).1 (b i).1
      · let x := (p.1 + min (max a0.1 b0.1) (max (a i).1 (b i).1)) / 2
        have hm0 : (x, a0.2) ∈ openSegment ℝ a0 b0 := by
          rw [mem_horiz_openSegment hh0 hne0]
          have := min_le_left (max a0.1 b0.1) (max (a i).1 (b i).1)
          have hlt : p.1 < min (max a0.1 b0.1) (max (a i).1 (b i).1) := lt_min hp0.2.2 hright
          dsimp only [x]; exact ⟨rfl, by linarith, by linarith⟩
        have hmi : (x, a0.2) ∈ openSegment ℝ (a i) (b i) := by
          rw [mem_horiz_openSegment hh (hne i)]
          have := min_le_right (max a0.1 b0.1) (max (a i).1 (b i).1)
          have hlt : p.1 < min (max a0.1 b0.1) (max (a i).1 (b i).1) := lt_min hp0.2.2 hright
          dsimp only [x]; exact ⟨by linarith [hp0.1, hpi.1], by linarith [hpi.2.1], by linarith⟩
        exact Set.disjoint_left.mp (hd0 i) hm0 hmi
      · have hleft : min (a i).1 (b i).1 < p.1 := by linarith [hpi.2.2]
        let x := (max (min a0.1 b0.1) (min (a i).1 (b i).1) + p.1) / 2
        have hm0 : (x, a0.2) ∈ openSegment ℝ a0 b0 := by
          rw [mem_horiz_openSegment hh0 hne0]
          have := le_max_left (min a0.1 b0.1) (min (a i).1 (b i).1)
          have hlt : max (min a0.1 b0.1) (min (a i).1 (b i).1) < p.1 := max_lt hp0.2.1 hleft
          dsimp only [x]; exact ⟨rfl, by linarith, by linarith⟩
        have hmi : (x, a0.2) ∈ openSegment ℝ (a i) (b i) := by
          rw [mem_horiz_openSegment hh (hne i)]
          have := le_max_right (min a0.1 b0.1) (min (a i).1 (b i).1)
          have hlt : max (min a0.1 b0.1) (min (a i).1 (b i).1) < p.1 := max_lt hp0.2.1 hleft
          dsimp only [x]; exact ⟨by linarith [hp0.1, hpi.1], by linarith, by linarith [hpi.2.2]⟩
        exact Set.disjoint_left.mp (hd0 i) hm0 hmi
  have hdir : ∀ i : Fin 3, p.2 < max (a i).2 (b i).2 ∨ min (a i).2 (b i).2 < p.2 := by
    intro i
    have hne_i : (a i).2 ≠ (b i).2 := fun h => hne i (Prod.ext (hvert i) h)
    have hlt_i : min (a i).2 (b i).2 < max (a i).2 (b i).2 := by
      rcases lt_or_gt_of_ne hne_i with h | h <;> simp [h.le, h]
    by_cases h : p.2 < max (a i).2 (b i).2
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hsame_dir : ∃ i j : Fin 3, i ≠ j ∧
      ((p.2 < max (a i).2 (b i).2 ∧ p.2 < max (a j).2 (b j).2) ∨
       (min (a i).2 (b i).2 < p.2 ∧ min (a j).2 (b j).2 < p.2)) := by
    rcases hdir 0 with h0 | h0 <;> rcases hdir 1 with h1 | h1 <;> rcases hdir 2 with h2 | h2
    · exact ⟨0, 1, by decide, Or.inl ⟨h0, h1⟩⟩
    · exact ⟨0, 1, by decide, Or.inl ⟨h0, h1⟩⟩
    · exact ⟨0, 2, by decide, Or.inl ⟨h0, h2⟩⟩
    · exact ⟨1, 2, by decide, Or.inr ⟨h1, h2⟩⟩
    · exact ⟨1, 2, by decide, Or.inl ⟨h1, h2⟩⟩
    · exact ⟨0, 2, by decide, Or.inr ⟨h0, h2⟩⟩
    · exact ⟨0, 1, by decide, Or.inr ⟨h0, h1⟩⟩
    · exact ⟨0, 1, by decide, Or.inr ⟨h0, h1⟩⟩
  obtain ⟨i, j, hij, hcases⟩ := hsame_dir
  have hpi := (mem_vert_segment (hvert i) (hne i)).mp (hp i)
  have hpj := (mem_vert_segment (hvert j) (hne j)).mp (hp j)
  rcases hcases with ⟨hi_up, hj_up⟩ | ⟨hi_dn, hj_dn⟩
  · let y := (p.2 + min (max (a i).2 (b i).2) (max (a j).2 (b j).2)) / 2
    have hlt := lt_min hi_up hj_up
    have hmi : (p.1, y) ∈ openSegment ℝ (a i) (b i) := by
      rw [mem_vert_openSegment (hvert i) (hne i)]
      have := min_le_left (max (a i).2 (b i).2) (max (a j).2 (b j).2)
      dsimp only [y]; exact ⟨hpi.1, by linarith [hpi.2.1], by linarith⟩
    have hmj : (p.1, y) ∈ openSegment ℝ (a j) (b j) := by
      rw [mem_vert_openSegment (hvert j) (hne j)]
      have := min_le_right (max (a i).2 (b i).2) (max (a j).2 (b j).2)
      dsimp only [y]; exact ⟨hpj.1, by linarith [hpj.2.1], by linarith⟩
    exact Set.disjoint_left.mp (hd i j hij) hmi hmj
  · let y := (max (min (a i).2 (b i).2) (min (a j).2 (b j).2) + p.2) / 2
    have hlt := max_lt hi_dn hj_dn
    have hmi : (p.1, y) ∈ openSegment ℝ (a i) (b i) := by
      rw [mem_vert_openSegment (hvert i) (hne i)]
      have := le_max_left (min (a i).2 (b i).2) (min (a j).2 (b j).2)
      dsimp only [y]; exact ⟨hpi.1, by linarith, by linarith [hpi.2.2]⟩
    have hmj : (p.1, y) ∈ openSegment ℝ (a j) (b j) := by
      rw [mem_vert_openSegment (hvert j) (hne j)]
      have := le_max_right (min (a i).2 (b i).2) (min (a j).2 (b j).2)
      dsimp only [y]; exact ⟨hpj.1, by linarith, by linarith [hpj.2.2]⟩
    exact Set.disjoint_left.mp (hd i j hij) hmi hmj

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_05838.main := by
  refine ⟨triangle_common, ?_⟩
  intro a b hne hax hi hd
  let f0 : Fin 3 → Fin 4 := Fin.castSucc
  let f1 : Fin 3 → Fin 4 := ![0, 1, 3]
  have hf0_inj : Function.Injective f0 := Fin.castSucc_injective 3
  have hf1_inj : Function.Injective f1 := by decide
  obtain ⟨p, hp0, _⟩ := triangle_common (a ∘ f0) (b ∘ f0)
    (fun i => hne (f0 i)) (fun i => hax (f0 i))
    (fun i j hij => hi (f0 i) (f0 j) (hf0_inj.ne hij))
    (fun i j hij => hd (f0 i) (f0 j) (hf0_inj.ne hij))
  obtain ⟨q, hq1, _⟩ := triangle_common (a ∘ f1) (b ∘ f1)
    (fun i => hne (f1 i)) (fun i => hax (f1 i))
    (fun i j hij => hi (f1 i) (f1 j) (hf1_inj.ne hij))
    (fun i j hij => hd (f1 i) (f1 j) (hf1_inj.ne hij))
  have hpq : q = p := unique_inter (hd 0 1 (by decide)) (hq1 0) (hq1 1) (hp0 0) (hp0 1)
  have hp_all : ∀ i : Fin 4, p ∈ segment ℝ (a i) (b i) := by
    intro i
    fin_cases i
    · exact hp0 0
    · exact hp0 1
    · exact hp0 2
    · rw [← hpq]; exact hq1 2
  refine ⟨p, fun i => ⟨hp_all i, ?_⟩, fun q hq =>
    unique_inter (hd 0 1 (by decide)) (hq 0) (hq 1) (hp_all 0) (hp_all 1)⟩
  by_contra hnot
  push Not at hnot
  have hp_open : p ∈ openSegment ℝ (a i) (b i) := by
    rcases hp_all i with ⟨u, v, hu, hv, huv, heq⟩
    have hu_pos : 0 < u := by
      rcases hu.lt_or_eq with h | h
      · exact h
      · exfalso; apply hnot.2
        rw [← heq, ← h, zero_smul, zero_add, show v = 1 by linarith, one_smul]
    have hv_pos : 0 < v := by
      rcases hv.lt_or_eq with h | h
      · exact h
      · exfalso; apply hnot.1
        rw [← heq, ← h, zero_smul, add_zero, show u = 1 by linarith, one_smul]
    exact ⟨u, v, hu_pos, hv_pos, huv, heq⟩
  let g : Fin 3 → Fin 4 := i.succAbove
  have hg_inj : Function.Injective g := Fin.succAbove_right_injective
  have hg_ne : ∀ j : Fin 3, i ≠ g j := fun j => (Fin.succAbove_ne i j).symm
  rcases hax i with hvi | hhi
  · have hsw_seg (r : Fin 4) (x : ℝ × ℝ) :
        x ∈ segment ℝ (a r) (b r) ↔ x.swap ∈ segment ℝ (a r).swap (b r).swap := by
      constructor
      · rintro ⟨u, v, hu, hv, huv, rfl⟩; exact ⟨u, v, hu, hv, huv, by ext <;> simp⟩
      · rintro ⟨u, v, hu, hv, huv, h⟩
        exact ⟨u, v, hu, hv, huv, by ext <;> [exact congrArg Prod.snd h; exact congrArg Prod.fst h]⟩
    have hsw_open (r : Fin 4) (x : ℝ × ℝ) :
        x ∈ openSegment ℝ (a r) (b r) ↔ x.swap ∈ openSegment ℝ (a r).swap (b r).swap := by
      constructor
      · rintro ⟨u, v, hu, hv, huv, rfl⟩; exact ⟨u, v, hu, hv, huv, by ext <;> simp⟩
      · rintro ⟨u, v, hu, hv, huv, h⟩
        exact ⟨u, v, hu, hv, huv, by ext <;> [exact congrArg Prod.snd h; exact congrArg Prod.fst h]⟩
    exact openSegment_contradicts_three_others
      (a0 := (a i).swap) (b0 := (b i).swap)
      (a := fun j => (a (g j)).swap) (b := fun j => (b (g j)).swap)
      (fun h => hne i (Prod.swap_injective h)) hvi
      (fun j h => hne (g j) (Prod.swap_injective h))
      (fun j => Or.symm (hax (g j)))
      ((hsw_open i p).mp hp_open)
      (fun j => (hsw_seg (g j) p).mp (hp_all (g j)))
      (fun j => Set.disjoint_left.mpr fun x hx1 hx2 =>
        Set.disjoint_left.mp (hd i (g j) (hg_ne j))
          ((hsw_open i x.swap).mpr (by simpa using hx1))
          ((hsw_open (g j) x.swap).mpr (by simpa using hx2)))
      (fun j1 j2 h12 => Set.disjoint_left.mpr fun x hx1 hx2 =>
        Set.disjoint_left.mp (hd (g j1) (g j2) (hg_inj.ne h12))
          ((hsw_open (g j1) x.swap).mpr (by simpa using hx1))
          ((hsw_open (g j2) x.swap).mpr (by simpa using hx2)))
  · exact openSegment_contradicts_three_others
      (a0 := a i) (b0 := b i) (a := a ∘ g) (b := b ∘ g)
      (hne i) hhi (fun j => hne (g j)) (fun j => hax (g j))
      hp_open (fun j => hp_all (g j))
      (fun j => hd i (g j) (hg_ne j))
      (fun j1 j2 h12 => hd (g j1) (g j2) (hg_inj.ne h12))
