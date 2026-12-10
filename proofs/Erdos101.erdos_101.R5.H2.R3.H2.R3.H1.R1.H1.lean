import OMAReductions.R_Erdos101_erdos_101_R5_H2_R3_H2_R3_H1_R1
import Mathlib
namespace OMAProof86687H1
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R3_H1_R1.H1 := by
  intro α β V W A r hA huniq
  have ex : ∀ b ∈ A, ∃ p : Fin 4 → α, Function.Injective p ∧ (∀ i, p i ∈ V) ∧ p 0 ∈ W ∧
      ∀ i, r (p i) b := by
    intro b hb
    obtain ⟨h4, x, hxW, hxV, hrx⟩ := hA b hb
    have hR : ((V.filter (fun y => r y b)).erase x).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hxV, hrx⟩), h4]
    let e := ((V.filter (fun y => r y b)).erase x).equivFinOfCardEq hR
    let g : Fin 3 → α := fun i => (e.symm i : α)
    have hgR : ∀ i, g i ∈ (V.filter (fun y => r y b)).erase x := fun i => (e.symm i).2
    have hginj : Function.Injective g := fun i j h => e.symm.injective (Subtype.ext h)
    have hgV : ∀ i, g i ∈ V ∧ r (g i) b := fun i =>
      Finset.mem_filter.mp (Finset.mem_of_mem_erase (hgR i))
    refine ⟨Fin.cons x g, ?_, ?_, ?_, ?_⟩
    · rw [Fin.cons_injective_iff]
      refine ⟨?_, hginj⟩
      rintro ⟨i, hi⟩
      have := hgR i
      rw [hi] at this
      exact Finset.notMem_erase x _ this
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hxV
      · simpa using (hgV j).1
    · simpa using hxW
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hrx
      · simpa using (hgV j).2
  rcases A.eq_empty_or_nonempty with hA0 | ⟨b0, hb0⟩
  · exact ⟨∅, by simp [hA0], by simp, by simp⟩
  obtain ⟨p0, -⟩ := ex b0 hb0
  haveI : Nonempty α := ⟨p0 0⟩
  choose! P hPinj hPV hPW hPr using ex
  refine ⟨A.image P, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn]
    intro b hb c hc h
    exact huniq b hb c hc (P b 0) (hPV b hb 0) (P b 1) (hPV b hb 1)
      (fun h' => absurd (hPinj b hb h') (by decide)) (hPr b hb 0) (hPr b hb 1)
      (by rw [h]; exact hPr c hc 0) (by rw [h]; exact hPr c hc 1)
  · intro p hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hPinj b hb, hPV b hb, hPW b hb, b, hb, hPr b hb⟩
  · intro p hp q hq i j hij hi hj
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hq
    have : b = c := huniq b hb c hc (P b i) (hPV b hb i) (P b j) (hPV b hb j)
      (fun h => absurd (hPinj b hb h) (ne_of_lt hij)) (hPr b hb i) (hPr b hb j)
      (by rw [hi]; exact hPr c hc i) (by rw [hj]; exact hPr c hc j)
    rw [this]

end OMAProof86687H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R3_H1_R1.H1 := OMAProof86687H1.main
