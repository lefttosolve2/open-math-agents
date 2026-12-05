import OMAStatements.S_mo_214771
import Mathlib

namespace OMA.P_mo_214771

/-- Every LCM of two integers in `{1, ..., n}` is also a product of two integers in `{1, ..., n}`
via `lcm a b = a * (b / gcd a b)`, and for `n ≥ 2` the product `n * n` is not an LCM of two
integers in `{1, ..., n}`. -/
theorem solution : ∀ n : ℕ,
    let pairs := (Finset.Icc 1 n).product (Finset.Icc 1 n)
    let lcms := pairs.image (fun ab => Nat.lcm ab.1 ab.2)
    let products := pairs.image (fun ab => ab.1 * ab.2)
    lcms.card ≤ products.card ∧ (2 ≤ n → lcms.card < products.card) := by
  intro n pairs lcms products
  have hsub : lcms ⊆ products := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨⟨a, b⟩, hab, rfl⟩
    dsimp only [pairs] at hab
    rw [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hab
    have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b (by omega)
    have hg_dvd : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
    have hb_div_pos : 1 ≤ b / Nat.gcd a b := by
      have hg_le : Nat.gcd a b ≤ b := Nat.le_of_dvd (by omega) hg_dvd
      exact Nat.div_pos hg_le hg_pos
    have hb_div_le : b / Nat.gcd a b ≤ n := le_trans (Nat.div_le_self b _) hab.2.2
    refine Finset.mem_image.mpr ⟨(a, b / Nat.gcd a b), ?_, ?_⟩
    · dsimp only [pairs]
      rw [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨hab.1, ⟨hb_div_pos, hb_div_le⟩⟩
    · have hmul : Nat.gcd a b * Nat.lcm a b = a * b := Nat.gcd_mul_lcm a b
      have hdiv : a * (b / Nat.gcd a b) * Nat.gcd a b = Nat.lcm a b * Nat.gcd a b := by
        calc a * (b / Nat.gcd a b) * Nat.gcd a b
            = a * ((b / Nat.gcd a b) * Nat.gcd a b) := by ring
          _ = a * b := by rw [Nat.div_mul_cancel hg_dvd]
          _ = Nat.lcm a b * Nat.gcd a b := by linarith
      exact Nat.eq_of_mul_eq_mul_right hg_pos hdiv
  refine ⟨Finset.card_le_card hsub, fun hn => ?_⟩
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨hsub, fun heq => ?_⟩
  have hmem_prod : n * n ∈ products := by
    refine Finset.mem_image.mpr ⟨(n, n), ?_, rfl⟩
    dsimp only [pairs]
    rw [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨by omega, le_refl n⟩, ⟨by omega, le_refl n⟩⟩
  rw [← heq] at hmem_prod
  rcases Finset.mem_image.mp hmem_prod with ⟨⟨a, b⟩, hab, hnn⟩
  dsimp only [pairs] at hab
  rw [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hab
  have hle_mul : Nat.lcm a b ≤ a * b := by
    have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b (by omega)
    have h1 := Nat.gcd_mul_lcm a b
    nlinarith
  have hab_le : a * b ≤ n * n := Nat.mul_le_mul hab.1.2 hab.2.2
  have hab_eq : a * b = n * n := le_antisymm hab_le (hnn ▸ hle_mul)
  have ha_eq : a = n := by nlinarith [hab.1.2, hab.2.2]
  have hb_eq : b = n := by nlinarith [hab.1.2, hab.2.2]
  rw [ha_eq, hb_eq, Nat.lcm_self] at hnn
  nlinarith

end OMA.P_mo_214771

theorem OMA.solution : type_of% @OMA.S_mo_214771.main :=
  OMA.P_mo_214771.solution
