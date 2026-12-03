import OMAStatements.S_mo_260431
import Mathlib

namespace OMA.X_mo_260431
open OMA.S_mo_260431

theorem part2 (P : Finset ℝ) (hP : 4 ≤ P.card) (hsub : (P : Set ℝ) ⊆ Set.Icc 0 1) :
    ¬ Shatters D P := by
  intro hsh
  set f := P.orderEmbOfFin rfl
  have hmem : ∀ i, f i ∈ P := fun i => P.orderEmbOfFin_mem rfl i
  let i0 : Fin P.card := ⟨0, by omega⟩
  let i1 : Fin P.card := ⟨1, by omega⟩
  let i2 : Fin P.card := ⟨2, by omega⟩
  let i3 : Fin P.card := ⟨3, by omega⟩
  have h01 : f i0 < f i1 := f.strictMono (by simp [i0, i1, Fin.lt_def])
  have h12 : f i1 < f i2 := f.strictMono (by simp [Fin.lt_def, i1, i2])
  have h23 : f i2 < f i3 := f.strictMono (by simp [Fin.lt_def, i2, i3])
  obtain ⟨s, ⟨_, hs⟩, hsP⟩ := hsh {f i0, f i2} (by
    intro x hx
    rcases hx with rfl | rfl <;> simp [hmem])
  have in0 : f i0 ∈ s := by
    have : f i0 ∈ s ∩ (P : Set ℝ) := by rw [hsP]; simp
    exact this.1
  have in2 : f i2 ∈ s := by
    have : f i2 ∈ s ∩ (P : Set ℝ) := by rw [hsP]; simp
    exact this.1
  have out1 : f i1 ∉ s := by
    intro h
    have : f i1 ∈ s ∩ (P : Set ℝ) := ⟨h, by simp [hmem]⟩
    rw [hsP] at this
    rcases this with h' | h'
    · linarith
    · rw [Set.mem_singleton_iff] at h'; linarith
  have out3 : f i3 ∉ s := by
    intro h
    have : f i3 ∈ s ∩ (P : Set ℝ) := ⟨h, by simp [hmem]⟩
    rw [hsP] at this
    rcases this with h' | h'
    · linarith
    · rw [Set.mem_singleton_iff] at h'; linarith
  rcases hs with hc | hc
  · exact out1 (hc.out in0 in2 ⟨h01.le, h12.le⟩)
  · have m1 : f i1 ∈ Set.Icc 0 1 \ s := ⟨hsub (by simp [hmem]), out1⟩
    have m3 : f i3 ∈ Set.Icc 0 1 \ s := ⟨hsub (by simp [hmem]), out3⟩
    exact (hc.out m1 m3 ⟨h12.le, h23.le⟩).2 in2

theorem part1 : Shatters D (({1/4, 1/2, 3/4} : Finset ℝ) : Set ℝ) := by
  intro Q hQ
  have hQ' : ∀ x ∈ Q, x = 1/4 ∨ x = 1/2 ∨ x = 3/4 := fun x hx => by simpa using hQ hx
  by_cases hA : (1/4:ℝ) ∈ Q ∧ (3/4:ℝ) ∈ Q ∧ (1/2:ℝ) ∉ Q
  · refine ⟨Set.Icc 0 1 \ Set.Ioo (3/8) (5/8), ⟨Set.sdiff_subset, Or.inr ?_⟩, ?_⟩
    · rw [Set.sdiff_sdiff_right_self]
      exact Set.OrdConnected.inter inferInstance inferInstance
    · ext x
      simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_Icc, Set.mem_Ioo, Finset.coe_insert,
        Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨_, hx⟩, rfl | rfl | rfl⟩
        · exact hA.1
        · norm_num at hx
        · exact hA.2.1
      · intro hx
        rcases hQ' x hx with rfl | rfl | rfl
        · norm_num
        · exact absurd hx hA.2.2
        · norm_num
  · refine ⟨{x | x ∈ Set.Icc (0:ℝ) 1 ∧ ∃ q1 ∈ Q, ∃ q2 ∈ Q, q1 ≤ x ∧ x ≤ q2},
      ⟨fun x hx => hx.1, Or.inl ?_⟩, ?_⟩
    · constructor
      rintro x ⟨hx0, q1, hq1, -, -, h1, -⟩ y ⟨hy0, -, -, q2, hq2, -, h2⟩ z ⟨hxz, hzy⟩
      exact ⟨⟨hx0.1.trans hxz, hzy.trans hy0.2⟩, q1, hq1, q2, hq2, h1.trans hxz, hzy.trans h2⟩
    · ext x
      constructor
      · rintro ⟨⟨_, q1, hq1, q2, hq2, h1, h2⟩, hxP⟩
        by_contra hxQ
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hxP
        rcases hQ' q1 hq1 with rfl | rfl | rfl <;> rcases hQ' q2 hq2 with rfl | rfl | rfl <;>
          rcases hxP with rfl | rfl | rfl <;>
          first | exact hxQ hq1 | exact hxQ hq2 | linarith | exact hA ⟨hq1, hq2, hxQ⟩
      · intro hx
        refine ⟨⟨?_, x, hx, x, hx, le_rfl, le_rfl⟩, hQ hx⟩
        rcases hQ' x hx with rfl | rfl | rfl <;> norm_num

end OMA.X_mo_260431

theorem OMA.solution : type_of% @OMA.S_mo_260431.main := by
  refine ⟨⟨{1/4, 1/2, 3/4}, ?_, ?_, OMA.X_mo_260431.part1⟩, OMA.X_mo_260431.part2⟩
  · rw [Finset.card_eq_three]
    exact ⟨1/4, 1/2, 3/4, by norm_num, by norm_num, by norm_num, rfl⟩
  · intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num
