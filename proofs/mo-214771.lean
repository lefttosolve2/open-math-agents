import OMAStatements.S_mo_214771
open OMA.S_mo_214771
namespace OMAAux_S_mo_214771

theorem main_aux : ∀ n : ℕ,
    let pairs := (Finset.Icc 1 n).product (Finset.Icc 1 n)
    let lcms := pairs.image (fun ab => Nat.lcm ab.1 ab.2)
    let products := pairs.image (fun ab => ab.1 * ab.2)
    lcms.card ≤ products.card ∧ (2 ≤ n → lcms.card < products.card)  := by
  intro n pairs lcms products
  have hmem : ∀ a b : ℕ, (a, b) ∈ pairs ↔ (1 ≤ a ∧ a ≤ n) ∧ (1 ≤ b ∧ b ≤ n) := by
    intro a b
    simp only [pairs]
    rw [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  have hsub : lcms ⊆ products := by
    intro L hL
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 hL
    rw [hmem] at hab
    obtain ⟨⟨ha1, ha2⟩, hb1, hb2⟩ := hab
    have hg : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
    have hb' : 1 ≤ b / Nat.gcd a b :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hg) (Nat.gcd_pos_of_pos_left b (by omega))
    refine Finset.mem_image.2 ⟨(a, b / Nat.gcd a b), (hmem _ _).2
      ⟨⟨ha1, ha2⟩, hb', (Nat.div_le_self _ _).trans hb2⟩, ?_⟩
    show a * (b / Nat.gcd a b) = Nat.lcm a b
    rw [Nat.lcm, Nat.mul_div_assoc a hg]
  refine ⟨Finset.card_le_card hsub, fun hn => ?_⟩
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun heq => ?_⟩)
  have h1 : n * n ∈ products :=
    Finset.mem_image.2 ⟨(n, n), (hmem _ _).2 ⟨⟨by omega, le_rfl⟩, by omega, le_rfl⟩, rfl⟩
  rw [← heq] at h1
  obtain ⟨⟨a, b⟩, hab, h2⟩ := Finset.mem_image.1 h1
  rw [hmem] at hab
  obtain ⟨⟨ha1, ha2⟩, hb1, hb2⟩ := hab
  change Nat.lcm a b = n * n at h2
  have h3 : Nat.lcm a b ≤ a * b :=
    Nat.le_of_dvd (Nat.mul_pos ha1 hb1) (Nat.lcm_dvd_mul a b)
  have h4 : a = n := by
    by_contra h
    have : a < n := lt_of_le_of_ne ha2 h
    have : a * b < n * n := Nat.mul_lt_mul_of_lt_of_le this hb2 (by omega)
    omega
  have h5 : b = n := by
    by_contra h
    have : b < n := lt_of_le_of_ne hb2 h
    have : a * b < n * n := Nat.mul_lt_mul_of_le_of_lt ha2 this (by omega)
    omega
  rw [h4, h5, Nat.lcm_self] at h2
  have : n * 1 < n * n := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  omega
end OMAAux_S_mo_214771

theorem OMA.solution : type_of% @OMA.S_mo_214771.main := by exact @OMAAux_S_mo_214771.main_aux
