import OMAStatements.S_mo_212890
import Mathlib

open OMA.S_mo_212890

theorem OMA.solution : type_of% @OMA.S_mo_212890.main := by
  ext ⟨x, y⟩
  simp only [triangle, p0, p1, p2, Set.mem_union, Set.mem_setOf_eq, Set.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨hx, hy, hxy⟩
    by_cases hx2 : x ≤ 1 / 2
    · by_cases hy2 : y ≤ 1 / 2
      · left; left
        exact ⟨2 * x, ⟨by linarith, by linarith⟩, 2 * y, ⟨by linarith, by linarith⟩, by constructor <;> linarith⟩
      · right
        exact ⟨2 * x, ⟨by linarith, by linarith⟩, 2 * (1 - x - y), ⟨by linarith, by linarith⟩, by constructor <;> linarith⟩
    · left; right
      exact ⟨2 * (1 - x - y), ⟨by linarith, by linarith⟩, 2 * y, ⟨by linarith, by linarith⟩, by constructor <;> linarith⟩
  · rintro ((⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, rfl, rfl⟩ | ⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, rfl, rfl⟩) | ⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, rfl, rfl⟩)
    · exact ⟨by linarith, by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith, by linarith⟩
