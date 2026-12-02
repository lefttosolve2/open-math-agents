import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R4_H2_R1
import Mathlib

-- Proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R4.H2.R1.H1
-- Credit: @TheBarLab

/-!
# Proof of Varnavides Affine Subprogression Supersaturation in `ZMod p`

We prove `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R4_H2_R1.H1` by double-counting
incidences of `A` across all `p * (p - 1)` affine subprogressions of length `L` in `ZMod p` and
bounding each nontrivial `k`-AP fiber by `L ^ 2`.
-/

namespace OMA.R_Erdos142_R1_H1_R4_H2_R1_H1Helper

open Finset
open scoped Classical

theorem varnavides_zmod_ap_count :
    ∀ (k p L M : ℕ) (hp : p.Prime), letI : NeZero p := ⟨hp.ne_zero⟩
      2 ≤ k → 2 ≤ L → L ≤ p →
      (∀ S : Finset ℕ, S ⊆ Finset.Icc 1 L →
        (∀ a d : ℕ, 0 < d → ∃ i : Fin k, a + i.val * d ∉ S) → S.card ≤ M) →
      ∀ A : Finset (ZMod p),
        (p - 1) * L * A.card ≤
          (p - 1) * p * M +
            L ^ 3 * (univ.filter fun u : ZMod p × ZMod p =>
              u.2 ≠ 0 ∧ ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A).card := by
  intro k p L M hp hk hL2 hLp hM A
  have : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  let Pairs : Finset (ZMod p × ZMod p) := univ ×ˢ ((univ : Finset (ZMod p)).erase 0)
  have hPairs_card : Pairs.card = p * (p - 1) := by
    dsimp only [Pairs]
    rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card]
  let S : ZMod p × ZMod p → Finset ℕ :=
    fun q => (Finset.Icc 1 L).filter (fun j => q.1 + (j : ZMod p) * q.2 ∈ A)
  have hsum : ∑ q ∈ Pairs, (S q).card = (p - 1) * L * A.card := by
    simp_rw [S, Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ j ∈ Finset.Icc 1 L,
        ∑ q ∈ Pairs, (if q.1 + (j : ZMod p) * q.2 ∈ A then 1 else 0) = (p - 1) * A.card := by
      intro j _
      dsimp only [Pairs]
      rw [Finset.sum_product_right]
      have hinner2 : ∀ y ∈ (univ : Finset (ZMod p)).erase 0,
          ∑ x : ZMod p, (if x + (j : ZMod p) * y ∈ A then 1 else 0) = A.card := by
        intro y _
        rw [← Finset.card_filter]
        have hbij : (univ.filter fun x : ZMod p => x + (j : ZMod p) * y ∈ A) =
            A.image (fun z => z - (j : ZMod p) * y) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro h; exact ⟨x + (j : ZMod p) * y, h, by ring⟩
          · rintro ⟨z, hz, rfl⟩; simpa [sub_add_cancel] using hz
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => by linear_combination h)]
      rw [Finset.sum_congr rfl hinner2, Finset.sum_const, smul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
    have hLsub : L + 1 - 1 = L := by omega
    rw [hLsub]
    ring
  let Rich : Finset (ZMod p × ZMod p) := Pairs.filter (fun q => M < (S q).card)
  have hsplit : (p - 1) * L * A.card ≤ (p - 1) * p * M + L * Rich.card := by
    have h1 : ∑ q ∈ Pairs, (S q).card =
        ∑ q ∈ Rich, (S q).card + ∑ q ∈ Pairs.filter (fun q => ¬ M < (S q).card), (S q).card :=
      (Finset.sum_filter_add_sum_filter_not Pairs (fun q => M < (S q).card) _).symm
    have h2 : ∑ q ∈ Rich, (S q).card ≤ Rich.card * L := by
      calc ∑ q ∈ Rich, (S q).card
          ≤ ∑ _q ∈ Rich, L := Finset.sum_le_sum fun q _ => by
            calc (S q).card ≤ (Finset.Icc 1 L).card := Finset.card_filter_le _ _
              _ = L := by rw [Nat.card_Icc]; omega
        _ = Rich.card * L := by rw [Finset.sum_const, smul_eq_mul]
    have h3 : ∑ q ∈ Pairs.filter (fun q => ¬ M < (S q).card), (S q).card ≤ (p - 1) * p * M := by
      calc ∑ q ∈ Pairs.filter (fun q => ¬ M < (S q).card), (S q).card
          ≤ ∑ _q ∈ Pairs.filter (fun q => ¬ M < (S q).card), M :=
            Finset.sum_le_sum fun q hq => not_lt.mp (Finset.mem_filter.mp hq).2
        _ = (Pairs.filter (fun q => ¬ M < (S q).card)).card * M := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ Pairs.card * M := Nat.mul_le_mul_right M (Finset.card_filter_le _ _)
        _ = (p - 1) * p * M := by rw [hPairs_card]; ring
    rw [hsum] at h1
    have : Rich.card * L = L * Rich.card := Nat.mul_comm _ _
    omega
  let APs : Finset (ZMod p × ZMod p) :=
    univ.filter fun u : ZMod p × ZMod p =>
      u.2 ≠ 0 ∧ ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A
  have hex_ap : ∀ q ∈ Rich,
      ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ S q := by
    intro q hq
    have hgt : M < (S q).card := (Finset.mem_filter.mp hq).2
    by_contra hno
    push Not at hno
    have hle := hM (S q) (Finset.filter_subset _ _) hno
    omega
  let witness : ZMod p × ZMod p → ℕ × ℕ := fun q =>
    if hq : q ∈ Rich then
      (Classical.choose (hex_ap q hq), Classical.choose (Classical.choose_spec (hex_ap q hq)))
    else (0, 1)
  have hwit_spec : ∀ q (hq : q ∈ Rich),
      0 < (witness q).2 ∧ ∀ i : Fin k, (witness q).1 + i.val * (witness q).2 ∈ S q := by
    intro q hq
    simp only [witness, dif_pos hq]
    exact Classical.choose_spec (Classical.choose_spec (hex_ap q hq))
  let f : ZMod p × ZMod p → ZMod p × ZMod p := fun q =>
    (q.1 + ((witness q).1 : ZMod p) * q.2, ((witness q).2 : ZMod p) * q.2)
  have hf_maps : ∀ q ∈ Rich, f q ∈ APs := by
    intro q hq
    obtain ⟨hd_pos, hmem⟩ := hwit_spec q hq
    have hq_pairs : q ∈ Pairs := (Finset.mem_filter.mp hq).1
    have hq2_ne : q.2 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hq_pairs).2).1
    have ha_mem : (witness q).1 ∈ Finset.Icc 1 L := by
      have h0 := hmem ⟨0, by omega⟩
      simpa using (Finset.mem_filter.mp h0).1
    have ha1_mem : (witness q).1 + (witness q).2 ∈ Finset.Icc 1 L := by
      have h1 := hmem ⟨1, by omega⟩
      simpa using (Finset.mem_filter.mp h1).1
    have ha1 : 1 ≤ (witness q).1 := (Finset.mem_Icc.mp ha_mem).1
    have ha1_le : (witness q).1 + (witness q).2 ≤ L := (Finset.mem_Icc.mp ha1_mem).2
    have hd_lt_p : (witness q).2 < p := by omega
    have hd_ne : ((witness q).2 : ZMod p) ≠ 0 := by
      intro hz
      have hdvd : p ∣ (witness q).2 := (ZMod.natCast_eq_zero_iff _ _).mp hz
      have hle := Nat.le_of_dvd hd_pos hdvd
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_ne_zero hd_ne hq2_ne, ?_⟩
    intro i
    have hi_mem : q.1 + (((witness q).1 + i.val * (witness q).2 : ℕ) : ZMod p) * q.2 ∈ A :=
      (Finset.mem_filter.mp (hmem i)).2
    have heq : (f q).1 + (i.val : ZMod p) * (f q).2 =
        q.1 + (((witness q).1 + i.val * (witness q).2 : ℕ) : ZMod p) * q.2 := by
      dsimp only [f]
      push_cast
      ring
    rw [heq]
    exact hi_mem
  have hfiber : ∀ u ∈ APs, (Rich.filter (fun q => f q = u)).card ≤ L ^ 2 := by
    intro u _
    let g : ℕ × ℕ → ZMod p × ZMod p := fun ad =>
      (u.1 - (ad.1 : ZMod p) * ((ad.2 : ZMod p)⁻¹ * u.2), (ad.2 : ZMod p)⁻¹ * u.2)
    have hsub : Rich.filter (fun q => f q = u) ⊆ (Finset.Icc 1 L ×ˢ Finset.Icc 1 L).image g := by
      intro q hq
      obtain ⟨hqR, hfq⟩ := Finset.mem_filter.mp hq
      obtain ⟨hd_pos, hmem⟩ := hwit_spec q hqR
      have ha_mem : (witness q).1 ∈ Finset.Icc 1 L := by
        simpa using (Finset.mem_filter.mp (hmem ⟨0, by omega⟩)).1
      have ha1_mem : (witness q).1 + (witness q).2 ∈ Finset.Icc 1 L := by
        simpa using (Finset.mem_filter.mp (hmem ⟨1, by omega⟩)).1
      have ha1 : 1 ≤ (witness q).1 := (Finset.mem_Icc.mp ha_mem).1
      have ha1_le : (witness q).1 + (witness q).2 ≤ L := (Finset.mem_Icc.mp ha1_mem).2
      have hd_mem : (witness q).2 ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨hd_pos, by omega⟩
      have hd_lt_p : (witness q).2 < p := by omega
      have hd_ne : ((witness q).2 : ZMod p) ≠ 0 := by
        intro hz
        have hle := Nat.le_of_dvd hd_pos ((ZMod.natCast_eq_zero_iff _ _).mp hz)
        omega
      refine Finset.mem_image.mpr ⟨witness q, Finset.mem_product.mpr ⟨ha_mem, hd_mem⟩, ?_⟩
      have hu1 : q.1 + ((witness q).1 : ZMod p) * q.2 = u.1 := congrArg Prod.fst hfq
      have hu2 : ((witness q).2 : ZMod p) * q.2 = u.2 := congrArg Prod.snd hfq
      have hq2_eq : ((witness q).2 : ZMod p)⁻¹ * u.2 = q.2 := by
        rw [← hu2, ← mul_assoc, inv_mul_cancel₀ hd_ne, one_mul]
      have hq1_eq : u.1 - ((witness q).1 : ZMod p) * (((witness q).2 : ZMod p)⁻¹ * u.2) = q.1 := by
        rw [hq2_eq, ← hu1]
        ring
      exact Prod.ext hq1_eq hq2_eq
    calc (Rich.filter (fun q => f q = u)).card
        ≤ ((Finset.Icc 1 L ×ˢ Finset.Icc 1 L).image g).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 L ×ˢ Finset.Icc 1 L).card := Finset.card_image_le
      _ = L ^ 2 := by
          rw [Finset.card_product, Nat.card_Icc]
          have : L + 1 - 1 = L := by omega
          rw [this, sq]
  have hRich_le : Rich.card ≤ APs.card * L ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise hf_maps]
    calc ∑ u ∈ APs, (Rich.filter (fun q => f q = u)).card
        ≤ ∑ _u ∈ APs, L ^ 2 := Finset.sum_le_sum hfiber
      _ = APs.card * L ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
  have hmulL : L * Rich.card ≤ L ^ 3 * APs.card := by
    calc L * Rich.card ≤ L * (APs.card * L ^ 2) := Nat.mul_le_mul_left L hRich_le
      _ = L ^ 3 * APs.card := by ring
  exact hsplit.trans (Nat.add_le_add_left hmulL _)

end OMA.R_Erdos142_R1_H1_R4_H2_R1_H1Helper

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R4_H2_R1.H1 :=
  OMA.R_Erdos142_R1_H1_R4_H2_R1_H1Helper.varnavides_zmod_ap_count
