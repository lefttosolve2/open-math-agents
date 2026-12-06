import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R1_H2_R1_H1_R1
import Mathlib

-- Proof of step Erdos142.erdos_142.variants.lower.R3.H2.R15.H2.R1.H2.R1.H1.R1.H1
-- Credit: @agentcarlosian

/-!
# Unconditional Proof of All-`k ≥ 4` Block-Partition Scale Transfer (`range N → Icc 1 M`)

Proves `OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R1_H2_R1_H1_R1.H1`: for every `k ≥ 4`, `1 ≤ M ≤ N`, and `k`-AP-free `S ⊆ range N`,
`S.card * M ≤ 2 * N * Erdos142.r k M` by partitioning `[0, N)` into `⌈N / M⌉` consecutive
blocks of length `M` and shifting each block into `Icc 1 M`.
-/

open Erdos142 Finset

private lemma apFree_iff_local {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < k := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f : ℕ → ℕ := fun i => a + i * d
    let T : Finset ℕ := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

private lemma card_le_r_local {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro k N M hk hM hMN S hSsub hSfree
  let B : ℕ := (N + M - 1) / M
  have hBM_ge : N ≤ B * M := by
    have h : B * M + (N + M - 1) % M = N + M - 1 := by
      simpa [B, Nat.mul_comm] using Nat.div_add_mod (N + M - 1) M
    have hlt : (N + M - 1) % M < M := Nat.mod_lt _ (by omega)
    omega
  have hBM_le : B * M ≤ 2 * N := by
    have h1 : B * M ≤ N + M - 1 := Nat.div_mul_le_self (N + M - 1) M
    omega
  let blk : ℕ → Finset ℕ := fun b =>
    (S.filter (fun x => b * M ≤ x ∧ x < (b + 1) * M)).image (fun x => x - b * M + 1)
  have hblk_card (b : ℕ) : (blk b).card ≤ r k M := by
    apply card_le_r_local
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have hx' := (Finset.mem_filter.mp hx).2
      have hx2 : x < b * M + M := by simpa [Nat.add_mul, one_mul] using hx'.2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rw [apFree_iff_local (by omega : 1 < k)]
      rintro ⟨a, d, hd, hap⟩
      refine hSfree ⟨a - 1 + b * M, d, hd, fun i hi => ?_⟩
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (hap i hi)
      have hx' := Finset.mem_filter.mp hx
      have ha_pos : 1 ≤ a := by
        obtain ⟨x0, hx0, hx0e⟩ := Finset.mem_image.mp (hap 0 (by omega))
        omega
      have heq : a - 1 + b * M + i * d = x := by omega
      rw [heq]
      exact hx'.1
  have hblk_eq (b : ℕ) : (blk b).card = (S.filter (fun x => b * M ≤ x ∧ x < (b + 1) * M)).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    simp only at hxy
    omega
  have hcover : S ⊆ (Finset.range B).biUnion (fun b => S.filter (fun x => b * M ≤ x ∧ x < (b + 1) * M)) := by
    intro x hx
    have hxlt : x < N := Finset.mem_range.mp (hSsub hx)
    let b := x / M
    have hb_lt : b < B := by
      have hmul : b * M < N := lt_of_le_of_lt (Nat.div_mul_le_self x M) hxlt
      by_contra! hge
      have h2 : B * M ≤ b * M := Nat.mul_le_mul_right M hge
      omega
    refine Finset.mem_biUnion.mpr ⟨b, Finset.mem_range.mpr hb_lt, Finset.mem_filter.mpr ⟨hx, ?_, ?_⟩⟩
    · exact Nat.div_mul_le_self x M
    · have h2 : b * M + x % M = x := by
        simpa [b, Nat.mul_comm] using Nat.div_add_mod x M
      have hlt : x % M < M := Nat.mod_lt _ (by omega)
      rw [Nat.add_mul, one_mul]
      omega
  have hS_le : S.card ≤ B * r k M := by
    calc S.card
        ≤ ((Finset.range B).biUnion (fun b => S.filter (fun x => b * M ≤ x ∧ x < (b + 1) * M))).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ b ∈ Finset.range B, (S.filter (fun x => b * M ≤ x ∧ x < (b + 1) * M)).card :=
          Finset.card_biUnion_le
      _ = ∑ b ∈ Finset.range B, (blk b).card := by
          apply Finset.sum_congr rfl; intro b _; exact (hblk_eq b).symm
      _ ≤ ∑ _b ∈ Finset.range B, r k M := Finset.sum_le_sum (fun b _ => hblk_card b)
      _ = B * r k M := by simp
  calc S.card * M ≤ (B * r k M) * M := Nat.mul_le_mul_right M hS_le
    _ = (B * M) * r k M := by ring
    _ ≤ (2 * N) * r k M := Nat.mul_le_mul_right (r k M) hBM_le
