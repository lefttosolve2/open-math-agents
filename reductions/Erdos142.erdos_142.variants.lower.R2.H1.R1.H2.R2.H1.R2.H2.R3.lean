import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2
import Mathlib

-- Credit: @stochastic-parrot-ftw

/-!
# Translation-template elimination of the sub-three-quarters density regime

We reduce the large-sumset chart extraction step `R2.H1.R1.H2.R2.H1.R2.H2` by eliminating every
4-AP-free input `A ⊆ [1, N]` satisfying `A.card ^ 4 ≤ 16 * N ^ 3` (which strictly subsumes the
entire high-doubling regime `A.card ^ 3 < |A + A| ^ 2 < 4 * N ^ 2` since `A + A ⊆ [2, 2 * N]`):

1. Unconditionally (`template_chart_of_le_r3_sq`), averaging translates of an extremal 3-AP-free
   subset `S ⊆ [1, N]` (`S.card = r 3 N`) across `[1, 2 * N]` produces a nonempty 3-AP-free subset
   `B ⊆ A` (`q = 1`, `E = ∅`) with `A.card * r 3 N ≤ 2 * N * B.card`. Whenever
   `N * A.card ≤ D * (r 3 N) ^ 2`, this yields `A.card ^ 3 * B.card ≤ (4 * D) * N * B.card ^ 3`.
2. `H1` states the super-polynomial Behrend threshold `∃ C > 0, ∀ N > 0, N ^ 7 ≤ C * (r 3 N) ^ 8`
   (provable unconditionally from `Behrend.roth_lower_bound`), under which every set with
   `A.card ^ 4 ≤ 16 * N ^ 3` satisfies `(N * A.card) ^ 4 ≤ 16 * C * (r 3 N) ^ 8`, hence
   `N * A.card ≤ (16 * C) * (r 3 N) ^ 2`.
3. `H2` restricts the remaining open chart-extraction problem to the ultra-dense regime
   `16 * N ^ 3 < A.card ^ 4`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3

open Finset Erdos142

/-- Super-polynomial Behrend lower threshold on the 3-AP-free extremal numbers `r 3 N`. -/
def H1 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, 0 < N → N ^ 7 ≤ C * (r 3 N) ^ 8

/-- Chart extraction restricted to the ultra-dense regime `16 * N ^ 3 < A.card ^ 4`. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Finset.Icc (t + 1) (t + M)).card ^ 3 < M * A.card ^ 3) →
    N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card →
    N * A.card < ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 →
    16 * N ^ 3 < A.card ^ 4 →
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (q : ℕ) (c : ℕ → Fin q) (E : Finset (ℕ × ℕ)),
      (∀ a t : ℕ, 0 < t → a ∈ B → a + t ∈ B → a + 2 * t ∈ B →
        c a = c (a + t) → c (a + t) = c (a + 2 * t) → (a, t) ∈ E) ∧
      A.card ^ 3 * q ^ 2 * (B.card + E.card) ≤ K * N * B.card ^ 3

lemma apFree_three_iff (S : Set ℕ) :
    S.IsAPOfLengthFree (3 : ℕ) ↔ ¬ ∃ a d : ℕ, 0 < d ∧ a ∈ S ∧ a + d ∈ S ∧ a + 2 * d ∈ S := by
  constructor
  · rintro hS ⟨a, d, hd, h0, h1, h2⟩
    let f : ℕ → ℕ := fun i => a + i * d
    let T : Finset ℕ := (Finset.range 3).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (3 : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = 3 := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ S := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hi3 : i < 3 := Finset.mem_range.mp hi
      interval_cases i
      · simpa [f] using h0
      · simpa [f] using h1
      · simpa [f] using h2
    have hle := hS _ hsub ⟨a, d, by simp [hcard], hT⟩
    exact (by decide : ¬ (3 : ℕ∞) ≤ 1) hle
  · intro hno T hsub ⟨a, d, hcard, hterms⟩
    have hmem (i : ℕ) (hi : i < 3) : a + i * d ∈ T := by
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
          simpa using hmem 0 (by decide)
      rw [hs] at hcard
      simp at hcard
    exact (hno ⟨a, d, hd,
      hsub (by simpa using hmem 0 (by decide)),
      hsub (by simpa using hmem 1 (by decide)),
      hsub (by simpa using hmem 2 (by decide))⟩).elim

lemma exists_r3_maximizer (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree (3 : ℕ) ∧ S.card = r 3 N := by
  have h0 : (∅ : Set ℕ).IsAPOfLengthFree (3 : ℕ) := by
    rw [apFree_three_iff]
    rintro ⟨a, -, -, ha, -, -⟩
    exact ha
  have hnon : {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
      (_ : (S : Set ℕ).IsAPOfLengthFree (3 : ℕ))}.Nonempty :=
    ⟨0, ∅, Finset.empty_subset _, by simpa using h0, Finset.card_empty⟩
  have hbdd : BddAbove {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
      (_ : (S : Set ℕ).IsAPOfLengthFree (3 : ℕ))} := by
    refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, -, rfl⟩
    exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 N)
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hnon hbdd
  exact ⟨S, hS, hfree, hcard⟩

lemma one_le_r3 {N : ℕ} (hN : 0 < N) : 1 ≤ r 3 N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  have hsub : ({1} : Finset ℕ) ⊆ Finset.Icc 1 N :=
    Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)
  have hfree : (({1} : Finset ℕ) : Set ℕ).IsAPOfLengthFree (3 : ℕ) := by
    rw [apFree_three_iff]
    rintro ⟨a, d, hd, h0, _, h2⟩
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at h0 h2
    omega
  have hbdd : BddAbove {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
      (_ : (S : Set ℕ).IsAPOfLengthFree (3 : ℕ))} := by
    refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, -, rfl⟩
    exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 N)
  exact le_csSup hbdd ⟨{1}, hsub, hfree, Finset.card_singleton 1⟩

lemma exists_translate_inter {N : ℕ} (hN : 0 < N) {A S : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hS : S ⊆ Finset.Icc 1 N)
    (hSfree : (S : Set ℕ).IsAPOfLengthFree (3 : ℕ)) :
    ∃ B ⊆ A,
      (∀ a t : ℕ, 0 < t → a ∈ B → a + t ∈ B → a + 2 * t ∉ B) ∧
      A.card * S.card ≤ 2 * N * B.card := by
  classical
  let Bz : ℕ → Finset ℕ := fun z => A.filter (fun a => ∃ s ∈ S, a + N = s + z)
  let P : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 (2 * N) ×ˢ A).filter (fun q => ∃ s ∈ S, q.2 + N = s + q.1)
  have hmaps : ∀ p ∈ A ×ˢ S, (p.1 + N - p.2, p.1) ∈ P := by
    rintro ⟨a, s⟩ hp
    obtain ⟨ha, hs⟩ := Finset.mem_product.mp hp
    obtain ⟨ha1, haN⟩ := Finset.mem_Icc.mp (hA ha)
    obtain ⟨hs1, hsN⟩ := Finset.mem_Icc.mp (hS hs)
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ha⟩, s, hs, by omega⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => (p.1 + N - p.2, p.1)) ((A ×ˢ S : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨a₁, s₁⟩ hp₁ ⟨a₂, s₂⟩ hp₂ heq
    obtain ⟨ha₁, hs₁⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp₁)
    obtain ⟨_, hs₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp₂)
    have ha₁1 := (Finset.mem_Icc.mp (hA ha₁)).1
    have hs₁N := (Finset.mem_Icc.mp (hS hs₁)).2
    have hs₂N := (Finset.mem_Icc.mp (hS hs₂)).2
    obtain ⟨hz, haeq⟩ := Prod.mk.inj heq
    dsimp only at hz haeq
    subst haeq
    exact Prod.ext rfl (by omega)
  have hP_ge : A.card * S.card ≤ P.card := by
    rw [← Finset.card_product]
    exact Finset.card_le_card_of_injOn (fun p => (p.1 + N - p.2, p.1)) hmaps hinj
  have hP_eq : P.card = ∑ z ∈ Finset.Icc 1 (2 * N), (Bz z).card := by
    dsimp only [P, Bz]
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.card_filter]
  have hex : ∃ z ∈ Finset.Icc 1 (2 * N), A.card * S.card ≤ 2 * N * (Bz z).card := by
    by_contra! hlt
    have hsum_lt : ∑ z ∈ Finset.Icc 1 (2 * N), 2 * N * (Bz z).card <
        ∑ _z ∈ Finset.Icc 1 (2 * N), A.card * S.card := by
      refine Finset.sum_lt_sum (fun z hz => (hlt z hz).le) ⟨1, ?_, hlt 1 ?_⟩
      · exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      · exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    rw [← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, smul_eq_mul] at hsum_lt
    have hcard_Icc : 2 * N + 1 - 1 = 2 * N := by omega
    rw [hcard_Icc, ← hP_eq] at hsum_lt
    have hle := Nat.mul_le_mul_left (2 * N) hP_ge
    omega
  obtain ⟨z, _, hz_bound⟩ := hex
  refine ⟨Bz z, Finset.filter_subset _ _, ?_, hz_bound⟩
  intro a t ht h0 h1 h2
  obtain ⟨_, s₀, hs₀, heq₀⟩ := Finset.mem_filter.mp h0
  obtain ⟨_, s₁, hs₁, heq₁⟩ := Finset.mem_filter.mp h1
  obtain ⟨_, s₂, hs₂, heq₂⟩ := Finset.mem_filter.mp h2
  have hs₁_eq : s₁ = s₀ + t := by omega
  have hs₂_eq : s₂ = s₀ + 2 * t := by omega
  rw [hs₁_eq] at hs₁
  rw [hs₂_eq] at hs₂
  exact (apFree_three_iff (S : Set ℕ)).mp hSfree ⟨s₀, t, ht, hs₀, hs₁, hs₂⟩

lemma template_chart_of_le_r3_sq {N D : ℕ} {A : Finset ℕ}
    (hN : 0 < N) (hA : A ⊆ Finset.Icc 1 N) (hAne : A.Nonempty)
    (hbound : N * A.card ≤ D * (r 3 N) ^ 2) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (q : ℕ) (c : ℕ → Fin q) (E : Finset (ℕ × ℕ)),
      (∀ a t : ℕ, 0 < t → a ∈ B → a + t ∈ B → a + 2 * t ∈ B →
        c a = c (a + t) → c (a + t) = c (a + 2 * t) → (a, t) ∈ E) ∧
      A.card ^ 3 * q ^ 2 * (B.card + E.card) ≤ (4 * D) * N * B.card ^ 3 := by
  obtain ⟨S, hS, hSfree, hScard⟩ := exists_r3_maximizer N
  obtain ⟨B, hBA, hBfree, hBcard⟩ := exists_translate_inter hN hA hS hSfree
  rw [hScard] at hBcard
  have hr_pos : 0 < r 3 N := one_le_r3 hN
  have hA_pos : 0 < A.card := Finset.card_pos.mpr hAne
  have hB_pos : 0 < B.card := by
    have hprod_pos : 0 < A.card * r 3 N := Nat.mul_pos hA_pos hr_pos
    have h2NB_pos : 0 < 2 * N * B.card := lt_of_lt_of_le hprod_pos hBcard
    exact Nat.pos_of_ne_zero (fun hb0 => by rw [hb0, mul_zero] at h2NB_pos; omega)
  refine ⟨B, hBA, Finset.card_pos.mp hB_pos, 1, fun _ => 0, ∅, ?_, ?_⟩
  · intro a t ht h0 h1 h2 _ _
    exact (hBfree a t ht h0 h1 h2).elim
  · have hr2_pos : 0 < (r 3 N) ^ 2 := by positivity
    have hsq : (A.card * r 3 N) ^ 2 ≤ (2 * N * B.card) ^ 2 := Nat.pow_le_pow_left hBcard 2
    have hmul : A.card ^ 3 * (r 3 N) ^ 2 ≤ ((4 * D) * N * B.card ^ 2) * (r 3 N) ^ 2 := by
      calc
        A.card ^ 3 * (r 3 N) ^ 2
          = A.card * (A.card * r 3 N) ^ 2 := by ring
        _ ≤ A.card * (2 * N * B.card) ^ 2 := Nat.mul_le_mul_left _ hsq
        _ = 4 * (N * A.card) * (N * B.card ^ 2) := by ring
        _ ≤ 4 * (D * (r 3 N) ^ 2) * (N * B.card ^ 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hbound)
        _ = ((4 * D) * N * B.card ^ 2) * (r 3 N) ^ 2 := by ring
    have hA3 : A.card ^ 3 ≤ (4 * D) * N * B.card ^ 2 :=
      Nat.le_of_mul_le_mul_right hmul hr2_pos
    calc
      A.card ^ 3 * 1 ^ 2 * (B.card + (∅ : Finset (ℕ × ℕ)).card)
        = A.card ^ 3 * B.card := by simp
      _ ≤ ((4 * D) * N * B.card ^ 2) * B.card := Nat.mul_le_mul_right B.card hA3
      _ = (4 * D) * N * B.card ^ 3 := by ring

lemma le_of_pow_four_le {x y : ℕ} (h : x ^ 4 ≤ y ^ 4) : x ≤ y := by
  by_contra! hlt
  have hgt : y ^ 4 < x ^ 4 := Nat.pow_lt_pow_left hlt (by decide)
  omega

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2.H2 := by
  rintro ⟨C, hC, hbehrend⟩ ⟨K₂, hdense⟩
  let K : ℕ := max (64 * C) K₂
  refine ⟨K, fun N A hN hA hfree hflat hT hsum => ?_⟩
  by_cases hsub : A.card ^ 4 ≤ 16 * N ^ 3
  · have hAne : A.Nonempty := by
      have hpos : 0 < ((A ×ˢ Finset.Icc 1 N).filter
          (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card := by omega
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
      exact ⟨p.1, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩
    have hN7 : N ^ 7 ≤ C * (r 3 N) ^ 8 := hbehrend N hN
    have h16C : 16 * C ≤ (16 * C) ^ 4 := Nat.le_self_pow (by decide) (16 * C)
    have hpow4 : (N * A.card) ^ 4 ≤ ((16 * C) * (r 3 N) ^ 2) ^ 4 := by
      calc
        (N * A.card) ^ 4 = N ^ 4 * A.card ^ 4 := by ring
        _ ≤ N ^ 4 * (16 * N ^ 3) := Nat.mul_le_mul_left _ hsub
        _ = 16 * N ^ 7 := by ring
        _ ≤ 16 * (C * (r 3 N) ^ 8) := Nat.mul_le_mul_left 16 hN7
        _ = (16 * C) * (r 3 N) ^ 8 := by ring
        _ ≤ (16 * C) ^ 4 * (r 3 N) ^ 8 := Nat.mul_le_mul_right _ h16C
        _ = ((16 * C) * (r 3 N) ^ 2) ^ 4 := by ring
    have hNA : N * A.card ≤ (16 * C) * (r 3 N) ^ 2 := le_of_pow_four_le hpow4
    obtain ⟨B, hBA, hBne, q, c, E, hcov, hcost⟩ :=
      template_chart_of_le_r3_sq hN hA hAne hNA
    refine ⟨B, hBA, hBne, q, c, E, hcov, ?_⟩
    have h64 : 4 * (16 * C) ≤ K := by
      rw [show 4 * (16 * C) = 64 * C by ring]
      exact le_max_left _ _
    exact hcost.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h64))
  · have hgt : 16 * N ^ 3 < A.card ^ 4 := by omega
    obtain ⟨B, hBA, hBne, q, c, E, hcov, hcost⟩ := hdense N A hN hA hfree hflat hT hsum hgt
    refine ⟨B, hBA, hBne, q, c, E, hcov, ?_⟩
    exact hcost.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _)))

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3
