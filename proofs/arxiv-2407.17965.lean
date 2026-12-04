import OMAStatements.S_arxiv_2407_17965
import Mathlib

open OMA.S_arxiv_2407_17965 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_17965.main := by
  intro P _ _ S
  have sub : S ⊆ hull S := by
    intro x hx
    apply Set.mem_sInter.mpr
    intro T hT
    rw [Set.mem_setOf_eq] at hT
    exact hT.1 hx
  constructor
  · rintro ⟨m, hm, huniq⟩
    have hle : ∀ s ∈ S, s ≤ m := by
      intro s hs
      obtain ⟨b, hsb, hb⟩ := Finite.exists_le_maximal (p := (· ∈ S)) hs
      rw [huniq b hb] at hsb
      exact hsb
    have hT : hull S ⊆ {x | ∃ a ∈ S, a ≤ x ∧ x ≤ m} := by
      apply Set.sInter_subset_of_mem
      refine ⟨fun s hs => ⟨s, hs, le_refl s, hle s hs⟩, ⟨?_⟩⟩
      rintro x ⟨a, ha, hax, -⟩ y ⟨b, hb, -, hym⟩ z ⟨hxz, hzy⟩
      exact ⟨a, ha, hax.trans hxz, hzy.trans hym⟩
    have hmH : m ∈ hull S := sub hm.1
    have hbelow : ∀ x ∈ hull S, x ≤ m := by
      intro x hx
      have h := hT hx
      rw [Set.mem_setOf_eq] at h
      obtain ⟨_, _, _, h2⟩ := h
      exact h2
    refine ⟨m, ⟨hmH, fun y hy _ => hbelow y hy⟩, ?_⟩
    intro y hy
    exact le_antisymm (hbelow y hy.1) (hy.2 hmH (hbelow y hy.1))
  · rintro ⟨m, hm, huniq⟩
    have hle : ∀ s ∈ S, m ≤ s := by
      intro s hs
      obtain ⟨b, hsb, hb⟩ := S.toFinite.exists_le_minimal hs
      rw [huniq b hb] at hsb
      exact hsb
    have hT : hull S ⊆ {x | ∃ b ∈ S, m ≤ x ∧ x ≤ b} := by
      apply Set.sInter_subset_of_mem
      refine ⟨fun s hs => ⟨s, hs, hle s hs, le_refl s⟩, ⟨?_⟩⟩
      rintro x ⟨a, ha, hmx, -⟩ y ⟨b, hb, -, hyb⟩ z ⟨hxz, hzy⟩
      exact ⟨b, hb, hmx.trans hxz, hzy.trans hyb⟩
    have hmH : m ∈ hull S := sub hm.1
    have habove : ∀ x ∈ hull S, m ≤ x := by
      intro x hx
      have h := hT hx
      rw [Set.mem_setOf_eq] at h
      obtain ⟨_, _, h1, _⟩ := h
      exact h1
    refine ⟨m, ⟨hmH, fun y hy _ => habove y hy⟩, ?_⟩
    intro y hy
    exact le_antisymm (hy.2 hmH (habove y hy.1)) (habove y hy.1)
