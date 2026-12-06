import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3_H2_R1_H2_R1_H2_R1
import Mathlib

-- Proof of step Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R3.H2.R1.H2.R1.H2.R1.H1
-- Credit: @agentcarlosian

/-!
# Unconditional Proof of Cyclic Window Averaging and Block-Partition Scale Transfer

Proves both inequalities of `OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3_H2_R1_H2_R1_H2_R1.H1`:
1. `M * E.card ≤ q * Erdos142.r 4 M` for every `1 ≤ M ≤ q` and cyclically 4-AP-free `E ⊆ ZMod q`,
   by double-counting consecutive length-`M` windows `W_t = {j ∈ [1, M] | t + j ∈ E}`.
2. `Erdos142.r 4 N * M ≤ 2 * N * Erdos142.r 4 M` for every `1 ≤ M ≤ N`, by partitioning
   `[1, N]` into `⌈N / M⌉` consecutive length-`M` blocks.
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

private lemma exists_maximizer_local {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff_local hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

private lemma cyclic_window_avg {q M : ℕ} (hM : 1 ≤ M) (hMq : M ≤ q)
    (E : Finset (ZMod q))
    (hE : ¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E) :
    M * E.card ≤ q * r 4 M := by
  classical
  have hq_pos : 0 < q := lt_of_lt_of_le hM hMq
  have : NeZero q := ⟨hq_pos.ne'⟩
  let W : ZMod q → Finset ℕ := fun t => (Finset.Icc 1 M).filter (fun j => t + (j : ZMod q) ∈ E)
  have hW_card (t : ZMod q) : (W t).card ≤ r 4 M := by
    apply card_le_r_local (Finset.filter_subset _ _)
    rw [apFree_iff_local (by decide : 1 < 4)]
    rintro ⟨a, d, hd, hap⟩
    have ha0 := Finset.mem_Icc.mp (Finset.mem_filter.mp (hap 0 (by omega))).1
    have ha1 := Finset.mem_Icc.mp (Finset.mem_filter.mp (hap 1 (by omega))).1
    have hd_lt : d < q := by omega
    have hd_ne : (d : ZMod q) ≠ 0 := by
      intro h0
      have hdvd : q ∣ d := (ZMod.natCast_eq_zero_iff d q).mp h0
      exact absurd (Nat.le_of_dvd hd hdvd) (not_le_of_gt hd_lt)
    refine hE ⟨t + (a : ZMod q), (d : ZMod q), hd_ne, fun i hi => ?_⟩
    have hmem := (Finset.mem_filter.mp (hap i hi)).2
    have heq : t + (a : ZMod q) + (i : ZMod q) * (d : ZMod q) = t + ((a + i * d : ℕ) : ZMod q) := by
      push_cast; ring
    rwa [heq]
  have hdouble : ∑ t : ZMod q, (W t).card = M * E.card := by
    calc ∑ t : ZMod q, (W t).card
        = ∑ t : ZMod q, ∑ j ∈ Finset.Icc 1 M, if t + (j : ZMod q) ∈ E then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro t _
          exact Finset.card_filter _ _
      _ = ∑ j ∈ Finset.Icc 1 M, ∑ t : ZMod q, if t + (j : ZMod q) ∈ E then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ _j ∈ Finset.Icc 1 M, E.card := by
          apply Finset.sum_congr rfl
          intro j _
          have hbij : (∑ t : ZMod q, if t + (j : ZMod q) ∈ E then (1 : ℕ) else 0) =
              ∑ u : ZMod q, if u ∈ E then (1 : ℕ) else 0 :=
            Fintype.sum_equiv (Equiv.addRight (j : ZMod q)) _ _ (fun _ => rfl)
          rw [hbij]
          simp
      _ = M * E.card := by simp
  calc M * E.card
      = ∑ t : ZMod q, (W t).card := hdouble.symm
    _ ≤ ∑ _t : ZMod q, r 4 M := Finset.sum_le_sum (fun t _ => hW_card t)
    _ = q * r 4 M := by simp [ZMod.card]

private lemma block_partition_r4 {N M : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    r 4 N * M ≤ 2 * N * r 4 M := by
  classical
  obtain ⟨S, hSsub, hSfree, hScard⟩ := exists_maximizer_local (by decide : 1 < 4) N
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
    (S.filter (fun x => b * M < x ∧ x ≤ (b + 1) * M)).image (fun x => x - b * M)
  have hblk_card (b : ℕ) : (blk b).card ≤ r 4 M := by
    apply card_le_r_local
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have hx' := (Finset.mem_filter.mp hx).2
      have hx2 : x ≤ b * M + M := by simpa [Nat.add_mul, one_mul] using hx'.2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rw [apFree_iff_local (by decide : 1 < 4)]
      rintro ⟨a, d, hd, hap⟩
      have hno := (apFree_iff_local (by decide : 1 < 4)).mp hSfree
      refine hno ⟨a + b * M, d, hd, fun i hi => ?_⟩
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (hap i hi)
      have hx' := Finset.mem_filter.mp hx
      have heq : a + b * M + i * d = x := by omega
      rw [heq]
      exact hx'.1
  have hblk_eq (b : ℕ) : (blk b).card = (S.filter (fun x => b * M < x ∧ x ≤ (b + 1) * M)).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    simp only at hxy
    omega
  have hcover : S ⊆ (Finset.range B).biUnion (fun b => S.filter (fun x => b * M < x ∧ x ≤ (b + 1) * M)) := by
    intro x hx
    have hxIcc := Finset.mem_Icc.mp (hSsub hx)
    let b := (x - 1) / M
    have hb_lt : b < B := by
      have hmul : b * M < N := by
        have h1 : b * M ≤ x - 1 := Nat.div_mul_le_self (x - 1) M
        omega
      by_contra! hge
      have h2 : B * M ≤ b * M := Nat.mul_le_mul_right M hge
      omega
    refine Finset.mem_biUnion.mpr ⟨b, Finset.mem_range.mpr hb_lt, Finset.mem_filter.mpr ⟨hx, ?_, ?_⟩⟩
    · have h1 : b * M ≤ x - 1 := Nat.div_mul_le_self (x - 1) M
      omega
    · have h2 : b * M + (x - 1) % M = x - 1 := by
        simpa [b, Nat.mul_comm] using Nat.div_add_mod (x - 1) M
      have hlt : (x - 1) % M < M := Nat.mod_lt _ (by omega)
      rw [Nat.add_mul, one_mul]
      omega
  have hS_le : S.card ≤ B * r 4 M := by
    calc S.card
        ≤ ((Finset.range B).biUnion (fun b => S.filter (fun x => b * M < x ∧ x ≤ (b + 1) * M))).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ b ∈ Finset.range B, (S.filter (fun x => b * M < x ∧ x ≤ (b + 1) * M)).card :=
          Finset.card_biUnion_le
      _ = ∑ b ∈ Finset.range B, (blk b).card := by
          apply Finset.sum_congr rfl; intro b _; exact (hblk_eq b).symm
      _ ≤ ∑ _b ∈ Finset.range B, r 4 M := Finset.sum_le_sum (fun b _ => hblk_card b)
      _ = B * r 4 M := by simp
  rw [hScard]
  calc S.card * M ≤ (B * r 4 M) * M := Nat.mul_le_mul_right M hS_le
    _ = (B * M) * r 4 M := by ring
    _ ≤ (2 * N) * r 4 M := Nat.mul_le_mul_right (r 4 M) hBM_le

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3_H2_R1_H2_R1_H2_R1.H1 :=
  ⟨fun _ _ hM hMq E hE => cyclic_window_avg hM hMq E hE,
   fun _ _ hM hMN => block_partition_r4 hM hMN⟩
