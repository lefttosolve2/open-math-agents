import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H1_R2
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R12.H1.R2.H2

Block pigeonhole reduction for `Erdos142.r k N`.
-/

namespace OMA.Proof_Erdos142_r12_block

open Erdos142

private lemma exists_extremal (k N : ℕ) (hk : 2 ≤ k) :
    ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 N ∧ (T : Set ℕ).IsAPOfLengthFree k ∧
      T.card = Erdos142.r k N := by
  rcases k with _ | _ | k'
  · omega
  · omega
  · let C : Set ℕ :=
      {m : ℕ | ∃ T : Finset ℕ, ∃ (_ : T ⊆ Finset.Icc 1 N) (_ : (T : Set ℕ).IsAPOfLengthFree (k' + 1 + 1)), T.card = m}
    have h0 : 0 ∈ C := by
      refine ⟨∅, Finset.empty_subset _, ?_, rfl⟩
      intro s hs hlen
      have hs0 : s = ∅ := Set.subset_empty_iff.mp (by simpa using hs)
      have hcard := hlen.card
      have hzero : ENat.card (s : Set ℕ) = 0 := by
        rw [hs0, ENat.card_eq_zero_iff_empty]
        exact Set.isEmpty_coe_sort.mpr rfl
      rw [hzero] at hcard
      have hk0 : (0 : ℕ) = k' + 1 + 1 := Nat.cast_injective (R := ℕ∞) (by simpa using hcard)
      omega
    have hbdd : BddAbove C := by
      refine ⟨N, ?_⟩
      rintro _ ⟨T, hT, _, rfl⟩
      exact (Finset.card_le_card hT).trans (by simp)
    have hmem : sSup C ∈ C := Nat.sSup_mem ⟨0, h0⟩ hbdd
    rcases hmem with ⟨T, hT, hfree, hcard⟩
    refine ⟨T, hT, hfree, ?_⟩
    unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
    exact hcard

private lemma r_block_pigeonhole (k M N : ℕ) (hk : 3 ≤ k) (hM : 0 < M) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 M ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      Erdos142.r k N ≤ (N / M + 1) * S.card := by
  classical
  obtain ⟨T, hT, hTfree, hTcard⟩ := exists_extremal k N (by omega)
  let q : ℕ := N / M + 1
  let B : ℕ → Finset ℕ := fun j => T.filter (fun x => (x - 1) / M = j)
  have hcover : T ⊆ (Finset.range q).biUnion B := by
    intro x hx
    have hxIcc := Finset.mem_Icc.mp (hT hx)
    have hlt : (x - 1) / M < q := by
      have h1 : x - 1 < q * M := by
        have hdm := Nat.div_add_mod N M
        have hmod := Nat.mod_lt N hM
        have hmul : (N / M + 1) * M = M * (N / M) + M := by ring
        dsimp [q]
        omega
      exact (Nat.div_lt_iff_lt_mul hM).mpr h1
    exact Finset.mem_biUnion.mpr ⟨(x - 1) / M, Finset.mem_range.mpr hlt,
      Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  have hne : (Finset.range q).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (Finset.range q) (fun j => (B j).card) hne
  have hcard_le : T.card ≤ q * (B j₀).card := by
    calc
      T.card ≤ ((Finset.range q).biUnion B).card := Finset.card_le_card hcover
      _ ≤ ∑ j ∈ Finset.range q, (B j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.range q, (B j₀).card := Finset.sum_le_sum fun j hj => hmax j hj
      _ = q * (B j₀).card := by simp
  let S : Finset ℕ := (B j₀).image (fun x => x - j₀ * M)
  have hB_bounds : ∀ x ∈ B j₀, j₀ * M + 1 ≤ x ∧ x ≤ j₀ * M + M := by
    intro x hx
    have hxT : x ∈ T := (Finset.mem_filter.mp hx).1
    have hdiv : (x - 1) / M = j₀ := (Finset.mem_filter.mp hx).2
    have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (hT hxT)).1
    have hdm := Nat.div_add_mod (x - 1) M
    have hmod := Nat.mod_lt (x - 1) hM
    rw [hdiv, mul_comm] at hdm
    constructor <;> omega
  have hS_sub : S ⊆ Finset.Icc 1 M := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hb := hB_bounds x hx
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hinj : Set.InjOn (fun x => x - j₀ * M) (B j₀ : Set ℕ) := by
    intro a ha b hb hab
    have hba := hB_bounds a ha
    have hbb := hB_bounds b hb
    dsimp at hab
    omega
  have hS_card : S.card = (B j₀).card := Finset.card_image_of_injOn hinj
  have hS_free : (S : Set ℕ).IsAPOfLengthFree k := by
    intro s hs hlen
    rcases hlen with ⟨a, d, hcard, heq⟩
    let s' : Set ℕ := (fun y => y + j₀ * M) '' s
    have hs'_sub : s' ⊆ (T : Set ℕ) := by
      rintro z ⟨y, hy, rfl⟩
      have hyS : y ∈ S := Finset.mem_coe.mp (hs hy)
      rcases Finset.mem_image.mp hyS with ⟨x, hx, rfl⟩
      have hbx := hB_bounds x hx
      have hxeq : x - j₀ * M + j₀ * M = x := by omega
      dsimp only
      rw [hxeq]
      exact Finset.mem_coe.mpr (Finset.mem_filter.mp hx).1
    have hs'_len : s'.IsAPOfLength (k : ℕ∞) := by
      refine ⟨a + j₀ * M, d, ?_, ?_⟩
      · have hequiv : s ≃ s' := Equiv.Set.image (fun y => y + j₀ * M) s (add_left_injective (j₀ * M))
        exact (ENat.card_congr hequiv.symm).trans hcard
      · ext z
        simp only [s', Set.mem_image, heq, Set.mem_setOf_eq]
        constructor
        · rintro ⟨y, ⟨i, hi, rfl⟩, rfl⟩
          exact ⟨i, hi, by simp; omega⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨a + i • d, ⟨i, hi, rfl⟩, by simp; omega⟩
    exact hTfree s' hs'_sub hs'_len
  refine ⟨S, hS_sub, hS_free, ?_⟩
  rw [← hTcard, hS_card]
  exact hcard_le

private lemma main_proof : OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R2.H2 :=
  fun k M N hk hM _ => r_block_pigeonhole k M N hk hM

end OMA.Proof_Erdos142_r12_block

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R2.H2 :=
  OMA.Proof_Erdos142_r12_block.main_proof
