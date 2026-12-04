import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R2

/-! Cover the interval by three residue classes and the initial points 1 and 2. -/

open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R2.H3 := by
  intro N S hN hS
  constructor
  · intro r hr j hj
    have hrle : r ≤ 2 := by
      simp only [mem_insert, mem_singleton] at hr
      omega
    obtain ⟨hjpos, hjmax⟩ := mem_Icc.mp hj
    have hjmul := (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mp hjmax
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · let F (r : ℕ) := (Icc 1 ((N - r) / 3)).filter (fun j => r + 3 * j ∈ S)
    let G (r : ℕ) := (F r).image (fun j => r + 3 * j)
    change S.card ≤ (F 0).card + (F 1).card + (F 2).card + 2
    have hcover : S ⊆ G 0 ∪ G 1 ∪ G 2 ∪ ({1, 2} : Finset ℕ) := by
      intro x hx
      obtain ⟨hxpos, hxmax⟩ := mem_Icc.mp (hS hx)
      by_cases hxsmall : x < 3
      · apply mem_union.mpr
        right
        simp only [mem_insert, mem_singleton]
        omega
      · let r := x % 3
        let j := x / 3
        have hr : r < 3 := Nat.mod_lt x (by decide)
        have hj : 1 ≤ j := (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr (by omega)
        have hxrep : r + 3 * j = x := Nat.mod_add_div x 3
        have hmax : j * 3 ≤ N - r := by omega
        have hmem : j ∈ F r := mem_filter.mpr
          ⟨mem_Icc.mpr ⟨hj, (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr hmax⟩,
            hxrep.symm ▸ hx⟩
        have himg : x ∈ G r := mem_image.mpr ⟨j, hmem, hxrep⟩
        simp only [mem_union, mem_insert, mem_singleton]
        have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        rcases hcases with heq | heq | heq <;> rw [heq] at himg <;> tauto
    have h0 : (G 0).card ≤ (F 0).card := card_image_le
    have h1 : (G 1).card ≤ (F 1).card := card_image_le
    have h2 : (G 2).card ≤ (F 2).card := card_image_le
    have hu01 := card_union_le (G 0) (G 1)
    have hu012 := card_union_le (G 0 ∪ G 1) (G 2)
    have hu := card_union_le (G 0 ∪ G 1 ∪ G 2) ({1, 2} : Finset ℕ)
    have hs := card_le_card hcover
    rw [show ({1, 2} : Finset ℕ).card = 2 by decide] at hu
    omega
