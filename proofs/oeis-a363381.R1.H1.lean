import OMAReductions.R_oeis_a363381_R1
import Mathlib

open OMA.S_oeis_a363381

namespace OMA.P_oeis_a363381_R1_H1

lemma mem_board (n : ℕ) (c : Cell) :
    c ∈ board n ↔ 0 ≤ c.1 ∧ c.1 < n ∧ 0 ≤ c.2 ∧ c.2 < n := by
  obtain ⟨x, y⟩ := c
  rw [board, show (Finset.range n).product (Finset.range n) = Finset.range n ×ˢ Finset.range n
    from rfl]
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists,
    Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl, rfl⟩
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨x.toNat, y.toNat, ⟨by omega, by omega⟩, by omega, by omega⟩

lemma mem_copy (n j : ℕ) (c : Cell) :
    c ∈ copy ((Finset.range n).image (fun i : ℕ => ((i : ℤ), (0 : ℤ))))
      ⟨false, false, false⟩ (0, (j : ℤ)) ↔ 0 ≤ c.1 ∧ c.1 < n ∧ c.2 = j := by
  obtain ⟨x, y⟩ := c
  simp only [copy, Motion.move, Finset.mem_image, Finset.mem_range, Bool.false_eq_true,
    if_false, Prod.mk_add_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨c, ⟨i, hi, rfl⟩, h1, h2⟩
    simp at h1 h2
    omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(x, 0), ⟨x.toNat, by omega, by simp; omega⟩, by simp, by simp; omega⟩

end OMA.P_oeis_a363381_R1_H1

open OMA.P_oeis_a363381_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a363381_R1.H1 := by
  intro n
  refine ⟨?_, ?_, fun _ => ⟨false, false, false⟩, fun j => (0, ((j : ℕ) : ℤ)), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (by intro a b h; simpa using h)]
    simp
  · intro c hc
    rw [mem_board]
    simp only [Finset.mem_image, Finset.mem_range] at hc
    obtain ⟨i, hi, rfl⟩ := hc
    simp
    omega
  · intro j c hc
    rw [mem_copy] at hc
    rw [mem_board]
    have := j.isLt
    omega
  · intro j j' hjj
    ext c
    simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
    intro h1 h2
    rw [mem_copy] at h1 h2
    apply hjj
    ext
    omega
  · intro c hc
    rw [mem_board] at hc
    refine ⟨⟨c.2.toNat, by omega⟩, ?_⟩
    rw [mem_copy]
    simp
    omega
