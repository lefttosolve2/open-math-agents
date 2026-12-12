import OMAReductions.R_Erdos142_erdos_142_variants_lower_R21_H2_R1

open Erdos142 Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R21_H2_R1.H2 := by
  intro N
  let m := N / 3
  suffices r 3 m ≤ r 3 N / 2 by dsimp [m] at this; omega
  unfold r Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro n ⟨S, hS, free, rfl⟩
  have bounds {x : ℕ} (hx : x ∈ S) : 1 ≤ x ∧ x ≤ m := mem_Icc.mp (hS hx)
  let f := fun x : ℕ => x + 2 * m
  let U := S ∪ S.image f
  have disj : Disjoint S (S.image f) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨y, hmem, rfl⟩ := mem_image.mp hy
    have := bounds hx
    have := bounds hmem
    unfold f at *
    omega
  have size : U.card = 2 * S.card := by
    unfold U
    rw [card_union_of_disjoint disj, card_image_of_injective S
      (show Function.Injective f from fun _ _ h => Nat.add_right_cancel h), two_mul]
  have loc {x : ℕ} (hx : x ∈ U) :
      (x ∈ S ∧ 1 ≤ x ∧ x ≤ m) ∨ (x - 2*m ∈ S ∧ 2*m < x ∧ x ≤ 3*m) := by
    rcases mem_union.mp hx with h | h
    · exact Or.inl ⟨h, bounds h⟩
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h
    have := bounds hy
    unfold f
    exact Or.inr ⟨by simpa using hy, by omega, by omega⟩
  have sub : U ⊆ Icc 1 N := by
    intro x hx
    apply mem_Icc.mpr
    have := loc hx
    dsimp [m] at this
    omega
  have good : (U : Set ℕ).IsAPOfLengthFree (↑(3 : ℕ)) := by
    rintro t ht ⟨a, d, hc, he⟩
    have term (i : ℕ) (hi : i < 3) : a + i * d ∈ U := by
      apply ht
      rw [he]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have ha := loc (term 0 (by decide))
    have hb := loc (term 1 (by decide))
    have hz := loc (term 2 (by decide))
    simp only [zero_mul, add_zero, one_mul] at ha hb
    have range {x : ℕ} (hx : x ∈ t) : a ≤ x ∧ x ≤ a + 2*d := by
      rw [he] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      have hi' : i < 3 := by exact_mod_cast hi
      rw [smul_eq_mul]
      exact ⟨by omega, Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega : i ≤ 2)) a⟩
    by_cases h : a ≤ m
    · apply free t _ ⟨a, d, hc, he⟩
      intro x hx
      have := range hx
      rcases loc (ht hx) with hl | hr
      · exact hl.1
      omega
    let g := fun x : ℕ => x - 2*m
    have inj : Set.InjOn g t := by
      intro x hx y hy eq
      have := range hx
      have := range hy
      unfold g at eq
      omega
    apply free (g '' t)
    · rintro _ ⟨x, hx, rfl⟩
      have := range hx
      exact ((loc (ht hx)).resolve_left (by omega)).1
    refine ⟨a - 2*m, d, (ENat.card_image_of_injOn inj).trans hc, ?_⟩
    rw [he]
    ext x
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, by unfold g; omega⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, ⟨i, hi, rfl⟩, by unfold g; omega⟩
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  rw [mul_comm, ← size]
  refine le_csSup ?_ ⟨U, sub, good, rfl⟩
  refine ⟨(Icc 1 N).card, ?_⟩
  rintro _ ⟨T, hT, _, rfl⟩
  exact card_le_card hT
