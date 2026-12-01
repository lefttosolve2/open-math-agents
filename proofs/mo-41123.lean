import OMAStatements.S_mo_41123
import Mathlib

/-!
Fix an edge {a, b}. If every edge contains a, or every edge contains b, the clique is a star.
Otherwise some edge misses a, so it is {b, c} with c ≠ a, and some edge misses b, so it is
{a, d} with d ≠ b; these two edges meet, which forces c = d. Every edge meets {a, b}, {b, c} and
{a, c}; an edge {x, y} with x outside {a, b, c} would need y in all three, impossible since a, b,
c are distinct. So every edge lies inside {a, b, c}.
-/

namespace OMA.Q41123

theorem two_of_mem {α : Type} [DecidableEq α] (e : Finset α) (he : e.card = 2) (b : α)
    (hb : b ∈ e) : ∃ c, c ≠ b ∧ e = {b, c} := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl
  · exact ⟨y, fun h => hxy h.symm, rfl⟩
  · exact ⟨x, hxy, Finset.pair_comm _ _⟩

theorem other {α : Type} [DecidableEq α] (x y : α) (T : Finset α)
    (h : ({x, y} ∩ T).Nonempty) (hx : x ∉ T) : y ∈ T := by
  obtain ⟨w, hw⟩ := h
  rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with ⟨rfl | rfl, h2⟩
  · exact absurd h2 hx
  · exact h2

end OMA.Q41123

theorem OMA.solution : type_of% @OMA.S_mo_41123.main := by
  intro α ι _ E hne hcard hint
  obtain ⟨i0⟩ := hne
  obtain ⟨a, b, hab, he0⟩ := Finset.card_eq_two.mp (hcard i0)
  by_cases hA : ∀ i, a ∈ E i
  · exact Or.inl ⟨a, hA⟩
  by_cases hB : ∀ i, b ∈ E i
  · exact Or.inl ⟨b, hB⟩
  push Not at hA hB
  obtain ⟨i1, hi1⟩ := hA
  obtain ⟨i2, hi2⟩ := hB
  -- the edge i1 contains b, the edge i2 contains a
  have hb1 : b ∈ E i1 := by
    have h := hint i0 i1
    rw [he0] at h
    exact OMA.Q41123.other a b (E i1) h hi1
  have ha2 : a ∈ E i2 := by
    have h := hint i0 i2
    rw [he0, Finset.pair_comm] at h
    exact OMA.Q41123.other b a (E i2) h hi2
  obtain ⟨c, hcb, he1⟩ := OMA.Q41123.two_of_mem (E i1) (hcard i1) b hb1
  obtain ⟨d, hda, he2⟩ := OMA.Q41123.two_of_mem (E i2) (hcard i2) a ha2
  have hca : c ≠ a := by
    intro h
    apply hi1
    rw [he1, h]
    simp
  have hdb : d ≠ b := by
    intro h
    apply hi2
    rw [he2, h]
    simp
  have hcd : c = d := by
    obtain ⟨w, hw⟩ := hint i1 i2
    rw [he1, he2, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with ⟨rfl | rfl, rfl | rfl⟩
    · exact absurd rfl hab
    · exact absurd rfl hdb
    · exact absurd rfl hca
    · rfl
  subst hcd
  right
  refine ⟨a, b, c, ?_⟩
  intro i x hx
  by_contra hxn
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxn
  obtain ⟨hxa, hxb, hxc⟩ := hxn
  obtain ⟨y, hyx, hei⟩ := OMA.Q41123.two_of_mem (E i) (hcard i) x hx
  have k0 := hint i i0
  have k1 := hint i i1
  have k2 := hint i i2
  rw [hei, he0] at k0
  rw [hei, he1] at k1
  rw [hei, he2] at k2
  have y0 := OMA.Q41123.other x y _ k0 (by simp [hxa, hxb])
  have y1 := OMA.Q41123.other x y _ k1 (by simp [hxb, hxc])
  have y2 := OMA.Q41123.other x y _ k2 (by simp [hxa, hxc])
  simp only [Finset.mem_insert, Finset.mem_singleton] at y0 y1 y2
  rcases y1 with rfl | rfl
  · rcases y2 with h | h
    · exact hab h.symm
    · exact hcb h.symm
  · rcases y0 with h | h
    · exact hca h
    · exact hcb h
