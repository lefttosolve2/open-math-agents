import OMAStatements.S_mo_214771
import Mathlib

lemma OMA.aux214771_sub (n : ℕ) :
    ((Finset.Icc 1 n).product (Finset.Icc 1 n)).image (fun ab => Nat.lcm ab.1 ab.2) ⊆
    ((Finset.Icc 1 n).product (Finset.Icc 1 n)).image (fun ab => ab.1 * ab.2) := by
  intro x hx
  rw [Finset.mem_image] at hx ⊢
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := hx
  have hab' : (a ∈ Finset.Icc 1 n) ∧ (b ∈ Finset.Icc 1 n) := Finset.mem_product.mp hab
  rw [Finset.mem_Icc, Finset.mem_Icc] at hab'
  obtain ⟨⟨ha1, han⟩, ⟨hb1, hbn⟩⟩ := hab'
  refine ⟨(a, b / Nat.gcd a b), ?_, ?_⟩
  · apply Finset.mem_product.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨ha1, han⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
    · exact Nat.div_pos (Nat.le_of_dvd hb1 (Nat.gcd_dvd_right a b))
        (Nat.gcd_pos_of_pos_left b ha1)
    · exact le_trans (Nat.div_le_self _ _) hbn
  · exact (Nat.mul_div_assoc a (Nat.gcd_dvd_right a b)).symm

lemma OMA.aux214771_not (n : ℕ) (hn : 2 ≤ n) :
    n * n ∉ ((Finset.Icc 1 n).product (Finset.Icc 1 n)).image
      (fun ab => Nat.lcm ab.1 ab.2) := by
  intro hx
  rw [Finset.mem_image] at hx
  obtain ⟨⟨a, b⟩, hab, hlcm⟩ := hx
  have hab' : (a ∈ Finset.Icc 1 n) ∧ (b ∈ Finset.Icc 1 n) := Finset.mem_product.mp hab
  rw [Finset.mem_Icc, Finset.mem_Icc] at hab'
  obtain ⟨⟨ha1, han⟩, ⟨hb1, hbn⟩⟩ := hab'
  have hlcm' : Nat.lcm a b = n * n := hlcm
  have hg : Nat.gcd a b * Nat.lcm a b = a * b := Nat.gcd_mul_lcm a b
  rw [hlcm'] at hg
  have hgpos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha1
  have hle : a * b ≤ n * n := Nat.mul_le_mul han hbn
  have h4 : 0 < n * n := Nat.mul_pos (by omega) (by omega)
  have hg1 : Nat.gcd a b = 1 := by
    by_contra hne
    have h2 : 2 ≤ Nat.gcd a b := by omega
    have h3 : 2 * (n * n) ≤ Nat.gcd a b * (n * n) := Nat.mul_le_mul_right _ h2
    linarith
  rw [hg1, one_mul] at hg
  have han' : a = n := by
    rcases Nat.lt_or_ge a n with h | h
    · exfalso
      nlinarith
    · omega
  have hbn' : b = n := by
    rcases Nat.lt_or_ge b n with h | h
    · exfalso
      nlinarith
    · omega
  rw [han', hbn', Nat.gcd_self] at hg1
  omega

theorem OMA.solution : type_of% @OMA.S_mo_214771.main := by
  intro n pairs lcms products
  have hsub : lcms ⊆ products := OMA.aux214771_sub n
  refine ⟨Finset.card_le_card hsub, fun hn => ?_⟩
  apply Finset.card_lt_card
  refine ⟨hsub, fun h => OMA.aux214771_not n hn (h ?_)⟩
  show n * n ∈ products
  apply Finset.mem_image.mpr
  refine ⟨(n, n), ?_, rfl⟩
  apply Finset.mem_product.mpr
  exact ⟨Finset.mem_Icc.mpr ⟨by omega, le_refl n⟩, Finset.mem_Icc.mpr ⟨by omega, le_refl n⟩⟩
