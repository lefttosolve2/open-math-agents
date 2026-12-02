import OMAStatements.S_mo_212890

namespace OMA.Sol_mo_212890

open Set

private lemma mem_p0_iff {x y : ℝ} :
    (x, y) ∈ OMA.S_mo_212890.p0 ↔ 0 ≤ x ∧ x ≤ 1 / 2 ∧ 0 ≤ y ∧ y ≤ 1 / 2 := by
  unfold OMA.S_mo_212890.p0
  constructor
  · rintro ⟨s, hs, t, ht, hst⟩
    rw [mem_Icc] at hs ht
    rw [Prod.mk.injEq] at hst
    obtain ⟨hx, hy⟩ := hst
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hx]; linarith [hs.1]
    · rw [hx]; linarith [hs.2]
    · rw [hy]; linarith [ht.1]
    · rw [hy]; linarith [ht.2]
  · rintro ⟨hx0, hx1, hy0, hy1⟩
    refine ⟨2 * x, ?_, 2 * y, ?_, ?_⟩
    · rw [mem_Icc]; constructor <;> linarith
    · rw [mem_Icc]; constructor <;> linarith
    · rw [Prod.mk.injEq]; constructor <;> ring

private lemma mem_p1_iff {x y : ℝ} :
    (x, y) ∈ OMA.S_mo_212890.p1 ↔ 0 ≤ y ∧ y ≤ 1 / 2 ∧ 1 / 2 ≤ x + y ∧ x + y ≤ 1 := by
  unfold OMA.S_mo_212890.p1
  constructor
  · rintro ⟨s, hs, t, ht, hst⟩
    rw [mem_Icc] at hs ht
    rw [Prod.mk.injEq] at hst
    obtain ⟨hx, hy⟩ := hst
    have hsum : x + y = 1 - s / 2 := by rw [hx, hy]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hy]; linarith [ht.1]
    · rw [hy]; linarith [ht.2]
    · rw [hsum]; linarith [hs.2]
    · rw [hsum]; linarith [hs.1]
  · rintro ⟨hy0, hy1, hlo, hhi⟩
    refine ⟨2 * (1 - x - y), ?_, 2 * y, ?_, ?_⟩
    · rw [mem_Icc]; constructor <;> linarith
    · rw [mem_Icc]; constructor <;> linarith
    · rw [Prod.mk.injEq]; constructor <;> ring

private lemma mem_p2_iff {x y : ℝ} :
    (x, y) ∈ OMA.S_mo_212890.p2 ↔ 0 ≤ x ∧ x ≤ 1 / 2 ∧ 1 / 2 ≤ x + y ∧ x + y ≤ 1 := by
  unfold OMA.S_mo_212890.p2
  constructor
  · rintro ⟨s, hs, t, ht, hst⟩
    rw [mem_Icc] at hs ht
    rw [Prod.mk.injEq] at hst
    obtain ⟨hx, hy⟩ := hst
    have hsum : x + y = 1 - t / 2 := by rw [hx, hy]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hx]; linarith [hs.1]
    · rw [hx]; linarith [hs.2]
    · rw [hsum]; linarith [ht.2]
    · rw [hsum]; linarith [ht.1]
  · rintro ⟨hx0, hx1, hlo, hhi⟩
    refine ⟨2 * x, ?_, 2 * (1 - x - y), ?_, ?_⟩
    · rw [mem_Icc]; constructor <;> linarith
    · rw [mem_Icc]; constructor <;> linarith
    · rw [Prod.mk.injEq]; constructor <;> ring

theorem aux : OMA.S_mo_212890.triangle = OMA.S_mo_212890.p0 ∪ OMA.S_mo_212890.p1 ∪ OMA.S_mo_212890.p2 := by
  unfold OMA.S_mo_212890.triangle
  ext p
  obtain ⟨x, y⟩ := p
  simp only [mem_union, mem_setOf_eq, mem_p0_iff, mem_p1_iff, mem_p2_iff]
  constructor
  · rintro ⟨hx0, hy0, hxy⟩
    by_cases hA : x + y ≤ 1 / 2
    · exact Or.inl (Or.inl ⟨hx0, by linarith, hy0, by linarith⟩)
    · have hA' : 1 / 2 < x + y := lt_of_not_ge hA
      by_cases hB : y ≤ 1 / 2
      · exact Or.inl (Or.inr ⟨hy0, hB, le_of_lt hA', hxy⟩)
      · have hB' : 1 / 2 < y := lt_of_not_ge hB
        exact Or.inr ⟨hx0, by linarith, le_of_lt hA', hxy⟩
  · rintro ((⟨hx0, hx1, hy0, hy1⟩ | ⟨hy0, hy1, hlo, hhi⟩) | ⟨hx0, hx1, hlo, hhi⟩)
    · exact ⟨hx0, hy0, by linarith⟩
    · exact ⟨by linarith, by linarith, hhi⟩
    · exact ⟨by linarith, by linarith, hhi⟩

end OMA.Sol_mo_212890

theorem OMA.solution : type_of% @OMA.S_mo_212890.main :=
  OMA.Sol_mo_212890.aux
