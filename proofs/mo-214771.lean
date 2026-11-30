import OMAStatements.S_mo_214771
import Mathlib

/-!
# mo-214771: the table of LCMs has fewer distinct values than the table of products

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/214771

Proof. Every LCM is a product of a pair in range: `lcm a b = a * (b / gcd a b)` and
`1 ≤ b / gcd a b ≤ b ≤ n`. So the set of LCMs is contained in the set of products.
For `n ≥ 2` the product `n * n` is not an LCM: `lcm a b ≤ a * b ≤ n * n`, with equality
only for `a = b = n`, where the LCM is `n < n * n`. The inclusion is then strict.
-/

theorem OMA.solution : type_of% @OMA.S_mo_214771.main := by
  intro n
  dsimp only
  have hsub : ((Finset.Icc 1 n).product (Finset.Icc 1 n)).image (fun ab => Nat.lcm ab.1 ab.2) ⊆
      ((Finset.Icc 1 n).product (Finset.Icc 1 n)).image (fun ab => ab.1 * ab.2) := by
    intro x hx
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hx
    have hab' : a ∈ Finset.Icc 1 n ∧ b ∈ Finset.Icc 1 n := Finset.mem_product.mp hab
    rw [Finset.mem_Icc, Finset.mem_Icc] at hab'
    obtain ⟨⟨ha1, han⟩, hb1, hbn⟩ := hab'
    have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha1
    have hdvd : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
    refine Finset.mem_image.mpr ⟨(a, b / Nat.gcd a b), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, han⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
      · exact Nat.div_pos (Nat.le_of_dvd hb1 hdvd) hg
      · exact (Nat.div_le_self _ _).trans hbn
    · show a * (b / Nat.gcd a b) = Nat.lcm a b
      rw [Nat.lcm, Nat.mul_div_assoc _ hdvd]
  refine ⟨Finset.card_le_card hsub, fun hn => Finset.card_lt_card ⟨hsub, ?_⟩⟩
  intro hrev
  have hmem : n * n ∈ ((Finset.Icc 1 n).product (Finset.Icc 1 n)).image (fun ab => ab.1 * ab.2) :=
    Finset.mem_image.mpr ⟨(n, n), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, le_refl n⟩, Finset.mem_Icc.mpr ⟨by omega, le_refl n⟩⟩, rfl⟩
  obtain ⟨⟨a, b⟩, hab, h⟩ := Finset.mem_image.mp (hrev hmem)
  have hab' : a ∈ Finset.Icc 1 n ∧ b ∈ Finset.Icc 1 n := Finset.mem_product.mp hab
  rw [Finset.mem_Icc, Finset.mem_Icc] at hab'
  obtain ⟨⟨ha1, han⟩, hb1, hbn⟩ := hab'
  have h' : Nat.lcm a b = n * n := h
  have hle : Nat.lcm a b ≤ a * b := by
    rw [Nat.lcm]; exact Nat.div_le_self _ _
  have han' : a = n := by
    by_contra hne
    have : a + 1 ≤ n := by omega
    nlinarith
  have hbn' : b = n := by
    by_contra hne
    have : b + 1 ≤ n := by omega
    nlinarith
  rw [han', hbn', Nat.lcm_self] at h'
  nlinarith
