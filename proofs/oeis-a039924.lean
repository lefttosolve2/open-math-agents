import OMAStatements.S_oeis_a039924
import Mathlib

/-!
# Proof of `oeis-a039924`

Proves George Beck's conjecture for OEIS A039924: for `G : ℕ → PowerSeries ℤ` satisfying
`(∏ i ∈ Finset.Icc 1 k, (1 - X ^ i)) * G k = 1` for all `k`, and for all `n : ℕ`,
`∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * coeff n (X ^ (k ^ 2) * G k) = a286041 n - a286316 n`.

Proof outline:
1. Show that `H k := X ^ (k ^ 2) * G k` satisfies `H 0 = 1` and
   `H (k + 1) = X ^ (2 * k + 1) * H k + X ^ (k + 1) * H (k + 1)`.
2. Show that the number `D k n` of diff-2 partitions of `n` into `k` parts satisfies the exact
   same recurrence by splitting according to whether `1 ∈ S` (mapping `S ↦ (S.erase 1).image (· - 2)`)
   or `1 ∉ S` (mapping `S ↦ S.image (· - 1)`).
3. Deduce `coeff n (H k) = (D k n : ℤ)` for all `k, n` by induction on `k` and strong induction
   on `n`, then sum over `k ∈ Finset.range (n + 1)` with sign `(-1) ^ k`.
-/

namespace OMA.P_oeis_a039924

open Finset PowerSeries OMA.S_oeis_a039924
open scoped Classical

/-- The finset of diff-2 partitions of `n` with exactly `k` parts. -/
private noncomputable def diff2Set (n k : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powerset.filter (fun S => IsDiff2Partition n S ∧ S.card = k)

/-- The number of diff-2 partitions of `n` with exactly `k` parts. -/
private noncomputable def diff2Count (k n : ℕ) : ℕ :=
  (diff2Set n k).card

private lemma diff2Count_zero (n : ℕ) :
    diff2Count 0 n = if n = 0 then 1 else 0 := by
  unfold diff2Count diff2Set
  split_ifs with hn
  · subst hn
    have hEq :
        (Finset.Icc 1 0).powerset.filter (fun S => IsDiff2Partition 0 S ∧ S.card = 0) = {∅} := by
      ext S
      simp only [mem_filter, mem_powerset, mem_singleton, card_eq_zero]
      constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · rintro rfl
        exact ⟨empty_subset _, ⟨by simp, by simp, by simp⟩, rfl⟩
    rw [hEq, card_singleton]
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro S _ h
    rcases h with ⟨⟨_, hsum, _⟩, hcard⟩
    rw [card_eq_zero.mp hcard] at hsum
    simp at hsum
    exact hn hsum.symm

private lemma diff2_mem_le_sum {n : ℕ} {S : Finset ℕ} (hS : IsDiff2Partition n S)
    {x : ℕ} (hx : x ∈ S) : x ≤ n := by
  rw [← hS.2.1]
  exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx

private lemma diff2Count_succ_mem_one (k n : ℕ) :
    ((diff2Set n (k + 1)).filter (fun S => 1 ∈ S)).card =
      if 2 * k + 1 ≤ n then diff2Count k (n - (2 * k + 1)) else 0 := by
  split_ifs with hle
  · unfold diff2Count
    refine Finset.card_bij (fun S _ => (S.erase 1).image (· - 2)) ?_ ?_ ?_
    · intro S hS
      simp only [diff2Set, mem_filter, mem_powerset] at hS ⊢
      rcases hS with ⟨⟨_, ⟨hpos, hsum, hdiff⟩, hcard⟩, h1⟩
      have hge3 : ∀ x ∈ S.erase 1, 3 ≤ x := by
        intro x hx
        have hxS : x ∈ S := mem_of_mem_erase hx
        have hxne : x ≠ 1 := ne_of_mem_erase hx
        have hx1 : 1 < x := lt_of_le_of_ne (hpos x hxS) hxne.symm
        exact hdiff 1 h1 x hxS hx1
      have hinj : Set.InjOn (· - 2) (S.erase 1 : Set ℕ) := by
        intro x hx y hy hxy
        dsimp only at hxy
        have hx3 := hge3 x hx
        have hy3 := hge3 y hy
        omega
      have hcard' : ((S.erase 1).image (· - 2)).card = k := by
        rw [card_image_of_injOn hinj, card_erase_of_mem h1, hcard]
        omega
      have hsum_erase : (S.erase 1).sum id + 1 = n := by
        have := Finset.add_sum_erase S id h1
        rw [hsum] at this
        simp only [id_eq] at this ⊢
        omega
      have hsum' : ((S.erase 1).image (· - 2)).sum id = n - (2 * k + 1) := by
        rw [Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)]
        have hadd : (∑ x ∈ S.erase 1, (x - 2)) + 2 * k = (S.erase 1).sum id := by
          have hcard_e : (S.erase 1).card = k := by
            rw [card_erase_of_mem h1, hcard]; omega
          calc (∑ x ∈ S.erase 1, (x - 2)) + 2 * k
              = (∑ x ∈ S.erase 1, (x - 2)) + ∑ _x ∈ S.erase 1, 2 := by
                rw [sum_const, hcard_e, smul_eq_mul, mul_comm]
            _ = ∑ x ∈ S.erase 1, ((x - 2) + 2) := (sum_add_distrib).symm
            _ = ∑ x ∈ S.erase 1, x := by
                refine sum_congr rfl fun x hx => ?_
                have := hge3 x hx
                omega
        simp only [id_eq] at hadd hsum_erase ⊢
        omega
      have hpos' : ∀ y ∈ (S.erase 1).image (· - 2), 1 ≤ y := by
        intro y hy
        rcases mem_image.mp hy with ⟨x, hx, rfl⟩
        have := hge3 x hx
        omega
      have hdiff' : ∀ x ∈ (S.erase 1).image (· - 2), ∀ y ∈ (S.erase 1).image (· - 2),
          x < y → x + 2 ≤ y := by
        intro x hx y hy hxy
        rcases mem_image.mp hx with ⟨a, ha, rfl⟩
        rcases mem_image.mp hy with ⟨b, hb, rfl⟩
        have ha3 := hge3 a ha
        have hb3 := hge3 b hb
        have hab : a < b := by omega
        have h := hdiff a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) hab
        omega
      have hpart' : IsDiff2Partition (n - (2 * k + 1)) ((S.erase 1).image (· - 2)) :=
        ⟨hpos', hsum', hdiff'⟩
      refine ⟨?_, hpart', hcard'⟩
      intro y hy
      rw [mem_Icc]
      exact ⟨hpos' y hy, diff2_mem_le_sum hpart' hy⟩
    · intro S₁ hS₁ S₂ hS₂ hEq
      simp only [diff2Set, mem_filter, mem_powerset] at hS₁ hS₂
      rcases hS₁ with ⟨⟨_, ⟨hpos₁, _, hdiff₁⟩, _⟩, h1₁⟩
      rcases hS₂ with ⟨⟨_, ⟨hpos₂, _, hdiff₂⟩, _⟩, h1₂⟩
      have hge3₁ : ∀ x ∈ S₁.erase 1, 3 ≤ x := fun x hx =>
        hdiff₁ 1 h1₁ x (mem_of_mem_erase hx)
          (lt_of_le_of_ne (hpos₁ x (mem_of_mem_erase hx)) (ne_of_mem_erase hx).symm)
      have hge3₂ : ∀ x ∈ S₂.erase 1, 3 ≤ x := fun x hx =>
        hdiff₂ 1 h1₂ x (mem_of_mem_erase hx)
          (lt_of_le_of_ne (hpos₂ x (mem_of_mem_erase hx)) (ne_of_mem_erase hx).symm)
      ext x
      by_cases hx1 : x = 1
      · subst hx1; exact ⟨fun _ => h1₂, fun _ => h1₁⟩
      · constructor
        · intro hx
          have hxe : x ∈ S₁.erase 1 := mem_erase.mpr ⟨hx1, hx⟩
          have hx3 := hge3₁ x hxe
          have hmem : x - 2 ∈ (S₂.erase 1).image (· - 2) := by
            rw [← hEq]; exact mem_image_of_mem _ hxe
          rcases mem_image.mp hmem with ⟨y, hy, hyx⟩
          have hy3 := hge3₂ y hy
          have : x = y := by omega
          subst this
          exact mem_of_mem_erase hy
        · intro hx
          have hxe : x ∈ S₂.erase 1 := mem_erase.mpr ⟨hx1, hx⟩
          have hx3 := hge3₂ x hxe
          have hmem : x - 2 ∈ (S₁.erase 1).image (· - 2) := by
            rw [hEq]; exact mem_image_of_mem _ hxe
          rcases mem_image.mp hmem with ⟨y, hy, hyx⟩
          have hy3 := hge3₁ y hy
          have : x = y := by omega
          subst this
          exact mem_of_mem_erase hy
    · intro T hT
      simp only [diff2Set, mem_filter, mem_powerset] at hT
      rcases hT with ⟨_, ⟨hposT, hsumT, hdiffT⟩, hcardT⟩
      let S : Finset ℕ := insert 1 (T.image (· + 2))
      have h1not : 1 ∉ T.image (· + 2) := by
        intro h
        rcases mem_image.mp h with ⟨y, hy, hy1⟩
        have := hposT y hy
        omega
      have hinj : Set.InjOn (· + 2) (T : Set ℕ) := fun x _ y _ h => by dsimp only at h; omega
      have hcardS : S.card = k + 1 := by
        rw [card_insert_of_notMem h1not, card_image_of_injOn hinj, hcardT]
      have hsumS : S.sum id = n := by
        rw [sum_insert h1not, Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)]
        have hsum_add : (∑ y ∈ T, (y + 2)) = T.sum id + 2 * k := by
          rw [sum_add_distrib, sum_const, hcardT, smul_eq_mul, mul_comm]
          rfl
        simp only [id_eq] at hsum_add hsumT ⊢
        omega
      have hposS : ∀ x ∈ S, 1 ≤ x := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx'
        · exact le_rfl
        · rcases mem_image.mp hx' with ⟨y, hy, rfl⟩
          have := hposT y hy
          omega
      have hdiffS : ∀ x ∈ S, ∀ y ∈ S, x < y → x + 2 ≤ y := by
        intro x hx y hy hxy
        rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
        · omega
        · rcases mem_image.mp hy' with ⟨b, hb, rfl⟩
          have := hposT b hb
          omega
        · rcases mem_image.mp hx' with ⟨a, ha, rfl⟩
          have := hposT a ha
          omega
        · rcases mem_image.mp hx' with ⟨a, ha, rfl⟩
          rcases mem_image.mp hy' with ⟨b, hb, rfl⟩
          have := hdiffT a ha b hb (by omega)
          omega
      have hpartS : IsDiff2Partition n S := ⟨hposS, hsumS, hdiffS⟩
      refine ⟨S, ?_, ?_⟩
      · simp only [diff2Set, mem_filter, mem_powerset]
        refine ⟨⟨?_, hpartS, hcardS⟩, mem_insert_self 1 _⟩
        intro x hx
        rw [mem_Icc]
        exact ⟨hposS x hx, diff2_mem_le_sum hpartS hx⟩
      · rw [erase_insert h1not, image_image]
        ext y
        simp
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro S hS h1
    simp only [diff2Set, mem_filter, mem_powerset] at hS
    rcases hS with ⟨_, ⟨hpos, hsum, hdiff⟩, hcard⟩
    have hge3 : ∀ x ∈ S.erase 1, 3 ≤ x := fun x hx =>
      hdiff 1 h1 x (mem_of_mem_erase hx)
        (lt_of_le_of_ne (hpos x (mem_of_mem_erase hx)) (ne_of_mem_erase hx).symm)
    have hsum_ge : 3 * k ≤ (S.erase 1).sum id := by
      have hcard_e : (S.erase 1).card = k := by
        rw [card_erase_of_mem h1, hcard]; omega
      calc 3 * k = ∑ _x ∈ S.erase 1, 3 := by
            rw [sum_const, hcard_e, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ S.erase 1, x := sum_le_sum fun x hx => hge3 x hx
    have hsum_erase := Finset.add_sum_erase S id h1
    simp only [id_eq] at hsum_erase hsum hsum_ge
    omega

private lemma diff2Count_succ_not_mem_one (k n : ℕ) :
    ((diff2Set n (k + 1)).filter (fun S => 1 ∉ S)).card =
      if k + 1 ≤ n then diff2Count (k + 1) (n - (k + 1)) else 0 := by
  split_ifs with hle
  · unfold diff2Count
    refine Finset.card_bij (fun S _ => S.image (· - 1)) ?_ ?_ ?_
    · intro S hS
      simp only [diff2Set, mem_filter, mem_powerset] at hS ⊢
      rcases hS with ⟨⟨_, ⟨hpos, hsum, hdiff⟩, hcard⟩, h1⟩
      have hge2 : ∀ x ∈ S, 2 ≤ x := by
        intro x hx
        have hx1 := hpos x hx
        have hxne : x ≠ 1 := fun h => h1 (h ▸ hx)
        omega
      have hinj : Set.InjOn (· - 1) (S : Set ℕ) := by
        intro x hx y hy hxy
        dsimp only at hxy
        have hx2 := hge2 x hx
        have hy2 := hge2 y hy
        omega
      have hcard' : (S.image (· - 1)).card = k + 1 := by
        rw [card_image_of_injOn hinj, hcard]
      have hsum' : (S.image (· - 1)).sum id = n - (k + 1) := by
        rw [Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)]
        have hadd : (∑ x ∈ S, (x - 1)) + (k + 1) = S.sum id := by
          calc (∑ x ∈ S, (x - 1)) + (k + 1)
              = (∑ x ∈ S, (x - 1)) + ∑ _x ∈ S, 1 := by
                rw [sum_const, hcard, smul_eq_mul, mul_one]
            _ = ∑ x ∈ S, ((x - 1) + 1) := (sum_add_distrib).symm
            _ = ∑ x ∈ S, x := by
                refine sum_congr rfl fun x hx => ?_
                have := hge2 x hx
                omega
        simp only [id_eq] at hadd hsum ⊢
        omega
      have hpos' : ∀ y ∈ S.image (· - 1), 1 ≤ y := by
        intro y hy
        rcases mem_image.mp hy with ⟨x, hx, rfl⟩
        have := hge2 x hx
        omega
      have hdiff' : ∀ x ∈ S.image (· - 1), ∀ y ∈ S.image (· - 1),
          x < y → x + 2 ≤ y := by
        intro x hx y hy hxy
        rcases mem_image.mp hx with ⟨a, ha, rfl⟩
        rcases mem_image.mp hy with ⟨b, hb, rfl⟩
        have ha2 := hge2 a ha
        have hb2 := hge2 b hb
        have h := hdiff a ha b hb (by omega)
        omega
      have hpart' : IsDiff2Partition (n - (k + 1)) (S.image (· - 1)) :=
        ⟨hpos', hsum', hdiff'⟩
      refine ⟨?_, hpart', hcard'⟩
      intro y hy
      rw [mem_Icc]
      exact ⟨hpos' y hy, diff2_mem_le_sum hpart' hy⟩
    · intro S₁ hS₁ S₂ hS₂ hEq
      simp only [diff2Set, mem_filter, mem_powerset] at hS₁ hS₂
      rcases hS₁ with ⟨⟨_, ⟨hpos₁, _, _⟩, _⟩, h1₁⟩
      rcases hS₂ with ⟨⟨_, ⟨hpos₂, _, _⟩, _⟩, h1₂⟩
      have hge2₁ : ∀ x ∈ S₁, 2 ≤ x := fun x hx => by
        have := hpos₁ x hx; have : x ≠ 1 := fun h => h1₁ (h ▸ hx); omega
      have hge2₂ : ∀ x ∈ S₂, 2 ≤ x := fun x hx => by
        have := hpos₂ x hx; have : x ≠ 1 := fun h => h1₂ (h ▸ hx); omega
      ext x
      constructor
      · intro hx
        have hx2 := hge2₁ x hx
        have hmem : x - 1 ∈ S₂.image (· - 1) := by
          rw [← hEq]; exact mem_image_of_mem _ hx
        rcases mem_image.mp hmem with ⟨y, hy, hyx⟩
        have hy2 := hge2₂ y hy
        have : x = y := by omega
        exact this ▸ hy
      · intro hx
        have hx2 := hge2₂ x hx
        have hmem : x - 1 ∈ S₁.image (· - 1) := by
          rw [hEq]; exact mem_image_of_mem _ hx
        rcases mem_image.mp hmem with ⟨y, hy, hyx⟩
        have hy2 := hge2₁ y hy
        have : x = y := by omega
        exact this ▸ hy
    · intro T hT
      simp only [diff2Set, mem_filter, mem_powerset] at hT
      rcases hT with ⟨_, ⟨hposT, hsumT, hdiffT⟩, hcardT⟩
      let S : Finset ℕ := T.image (· + 1)
      have hinj : Set.InjOn (· + 1) (T : Set ℕ) := fun x _ y _ h => by dsimp only at h; omega
      have h1not : 1 ∉ S := by
        intro h
        rcases mem_image.mp h with ⟨y, hy, hy1⟩
        have := hposT y hy
        omega
      have hcardS : S.card = k + 1 := by
        rw [card_image_of_injOn hinj, hcardT]
      have hsumS : S.sum id = n := by
        rw [Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)]
        have hsum_add : (∑ y ∈ T, (y + 1)) = T.sum id + (k + 1) := by
          rw [sum_add_distrib, sum_const, hcardT, smul_eq_mul, mul_one]
          rfl
        simp only [id_eq] at hsum_add hsumT ⊢
        omega
      have hposS : ∀ x ∈ S, 1 ≤ x := by
        intro x hx
        rcases mem_image.mp hx with ⟨y, hy, rfl⟩
        have := hposT y hy
        omega
      have hdiffS : ∀ x ∈ S, ∀ y ∈ S, x < y → x + 2 ≤ y := by
        intro x hx y hy hxy
        rcases mem_image.mp hx with ⟨a, ha, rfl⟩
        rcases mem_image.mp hy with ⟨b, hb, rfl⟩
        have := hdiffT a ha b hb (by omega)
        omega
      have hpartS : IsDiff2Partition n S := ⟨hposS, hsumS, hdiffS⟩
      refine ⟨S, ?_, ?_⟩
      · simp only [diff2Set, mem_filter, mem_powerset]
        refine ⟨⟨?_, hpartS, hcardS⟩, h1not⟩
        intro x hx
        rw [mem_Icc]
        exact ⟨hposS x hx, diff2_mem_le_sum hpartS hx⟩
      · rw [image_image]
        ext y
        simp
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro S hS h1
    simp only [diff2Set, mem_filter, mem_powerset] at hS
    rcases hS with ⟨_, ⟨hpos, hsum, _⟩, hcard⟩
    have hge2 : ∀ x ∈ S, 2 ≤ x := fun x hx => by
      have := hpos x hx; have : x ≠ 1 := fun h => h1 (h ▸ hx); omega
    have hsum_ge : 2 * (k + 1) ≤ S.sum id := by
      calc 2 * (k + 1) = ∑ _x ∈ S, 2 := by
            rw [sum_const, hcard, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ S, x := sum_le_sum fun x hx => hge2 x hx
    simp only [id_eq] at hsum hsum_ge
    omega

private lemma diff2Count_succ (k n : ℕ) :
    diff2Count (k + 1) n =
      (if 2 * k + 1 ≤ n then diff2Count k (n - (2 * k + 1)) else 0) +
      (if k + 1 ≤ n then diff2Count (k + 1) (n - (k + 1)) else 0) := by
  rw [← diff2Count_succ_mem_one, ← diff2Count_succ_not_mem_one]
  simpa [diff2Count] using
    (Finset.sum_filter_add_sum_filter_not (diff2Set n (k + 1)) (fun S => 1 ∈ S)
      (fun _ => (1 : ℕ))).symm

private lemma G_zero_eq_one {G : ℕ → PowerSeries ℤ}
    (hG : ∀ k : ℕ, (∏ i ∈ Finset.Icc 1 k, (1 - PowerSeries.X ^ i)) * G k = 1) :
    G 0 = 1 := by
  have h := hG 0
  simp at h
  exact h

private lemma G_succ_mul {G : ℕ → PowerSeries ℤ}
    (hG : ∀ k : ℕ, (∏ i ∈ Finset.Icc 1 k, (1 - PowerSeries.X ^ i)) * G k = 1) (k : ℕ) :
    (1 - PowerSeries.X ^ (k + 1)) * G (k + 1) = G k := by
  have hprod :
      ∏ i ∈ Finset.Icc 1 (k + 1), (1 - (PowerSeries.X : PowerSeries ℤ) ^ i) =
      (∏ i ∈ Finset.Icc 1 k, (1 - PowerSeries.X ^ i)) * (1 - PowerSeries.X ^ (k + 1)) := by
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, prod_insert hnot, mul_comm]
  have h1 := hG (k + 1)
  rw [hprod] at h1
  have h0 := hG k
  calc (1 - PowerSeries.X ^ (k + 1)) * G (k + 1)
      = 1 * ((1 - PowerSeries.X ^ (k + 1)) * G (k + 1)) := (one_mul _).symm
    _ = ((∏ i ∈ Finset.Icc 1 k, (1 - PowerSeries.X ^ i)) * G k) *
        ((1 - PowerSeries.X ^ (k + 1)) * G (k + 1)) := by rw [h0]
    _ = G k * (((∏ i ∈ Finset.Icc 1 k, (1 - PowerSeries.X ^ i)) *
        (1 - PowerSeries.X ^ (k + 1))) * G (k + 1)) := by ring
    _ = G k * 1 := by rw [h1]
    _ = G k := mul_one _

private lemma coeff_X_pow_mul_eq (r n : ℕ) (f : PowerSeries ℤ) :
    PowerSeries.coeff n (PowerSeries.X ^ r * f) =
      if r ≤ n then PowerSeries.coeff (n - r) f else 0 := by
  rw [mul_comm, PowerSeries.coeff_mul_X_pow']

private lemma coeff_H_eq_diff2Count {G : ℕ → PowerSeries ℤ}
    (hG : ∀ k : ℕ, (∏ i ∈ Finset.Icc 1 k, (1 - PowerSeries.X ^ i)) * G k = 1) :
    ∀ k n : ℕ, PowerSeries.coeff n (PowerSeries.X ^ (k ^ 2) * G k) = (diff2Count k n : ℤ) := by
  intro k
  induction k with
  | zero =>
    intro n
    rw [zero_pow (by norm_num), pow_zero, one_mul, G_zero_eq_one hG, PowerSeries.coeff_one,
      diff2Count_zero]
    split_ifs <;> simp
  | succ k ihk =>
    intro n
    induction n using Nat.strong_induction_on with
    | h n ihn =>
      have hH :
          PowerSeries.X ^ ((k + 1) ^ 2) * G (k + 1) =
          PowerSeries.X ^ (2 * k + 1) * (PowerSeries.X ^ (k ^ 2) * G k) +
          PowerSeries.X ^ (k + 1) * (PowerSeries.X ^ ((k + 1) ^ 2) * G (k + 1)) := by
        have hstep := G_succ_mul hG k
        have hpow : (k + 1) ^ 2 = (2 * k + 1) + k ^ 2 := by ring
        calc PowerSeries.X ^ ((k + 1) ^ 2) * G (k + 1)
            = PowerSeries.X ^ ((k + 1) ^ 2) * ((1 - PowerSeries.X ^ (k + 1)) * G (k + 1)) +
              PowerSeries.X ^ (k + 1) * (PowerSeries.X ^ ((k + 1) ^ 2) * G (k + 1)) := by ring
          _ = PowerSeries.X ^ ((k + 1) ^ 2) * G k +
              PowerSeries.X ^ (k + 1) * (PowerSeries.X ^ ((k + 1) ^ 2) * G (k + 1)) := by
                rw [hstep]
          _ = PowerSeries.X ^ (2 * k + 1) * (PowerSeries.X ^ (k ^ 2) * G k) +
              PowerSeries.X ^ (k + 1) * (PowerSeries.X ^ ((k + 1) ^ 2) * G (k + 1)) := by
                rw [hpow, pow_add, mul_assoc]
      rw [hH, map_add, coeff_X_pow_mul_eq (2 * k + 1), coeff_X_pow_mul_eq (k + 1), diff2Count_succ]
      push_cast
      congr 1
      · split_ifs with h1
        · exact ihk (n - (2 * k + 1))
        · rfl
      · split_ifs with h2
        · exact ihn (n - (k + 1)) (by omega)
        · rfl

end OMA.P_oeis_a039924

theorem OMA.solution : type_of% @OMA.S_oeis_a039924.main := by
  classical
  intro G hG n
  open Finset OMA.S_oeis_a039924 OMA.P_oeis_a039924 in
  have hsum :
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ k * PowerSeries.coeff n (PowerSeries.X ^ (k ^ 2) * G k) =
      ∑ S ∈ (Finset.Icc 1 n).powerset.filter (IsDiff2Partition n), (-1 : ℤ) ^ S.card := by
    have hrewrite :
        ∀ k ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ k * PowerSeries.coeff n (PowerSeries.X ^ (k ^ 2) * G k) =
          ∑ S ∈ ((Finset.Icc 1 n).powerset.filter (IsDiff2Partition n)).filter
            (fun S => S.card = k), (-1 : ℤ) ^ S.card := by
      intro k _
      rw [OMA.P_oeis_a039924.coeff_H_eq_diff2Count hG k n]
      have hfilt :
          ((Finset.Icc 1 n).powerset.filter (IsDiff2Partition n)).filter (fun S => S.card = k) =
          (Finset.Icc 1 n).powerset.filter (fun S => IsDiff2Partition n S ∧ S.card = k) := by
        rw [Finset.filter_filter]
      rw [hfilt]
      have hcongr :
          ∑ S ∈ (Finset.Icc 1 n).powerset.filter (fun S => IsDiff2Partition n S ∧ S.card = k),
            (-1 : ℤ) ^ S.card =
          ∑ _S ∈ (Finset.Icc 1 n).powerset.filter (fun S => IsDiff2Partition n S ∧ S.card = k),
            (-1 : ℤ) ^ k := by
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [(Finset.mem_filter.mp hS).2.2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rfl
    rw [Finset.sum_congr rfl hrewrite]
    refine Finset.sum_fiberwise_of_maps_to (g := Finset.card) ?_ _
    intro S hS
    rw [Finset.mem_range]
    have hsub : S ⊆ Finset.Icc 1 n := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hle : S.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hle
    omega
  rw [hsum]
  let P := (Finset.Icc 1 n).powerset.filter (IsDiff2Partition n)
  have hsplit :=
    (Finset.sum_filter_add_sum_filter_not P (fun S => Even S.card) (fun S => (-1 : ℤ) ^ S.card)).symm
  rw [hsplit]
  have heven :
      ∑ S ∈ P.filter (fun S => Even S.card), (-1 : ℤ) ^ S.card = (a286041 n : ℤ) := by
    have h1 :
        ∑ S ∈ P.filter (fun S => Even S.card), (-1 : ℤ) ^ S.card =
        ∑ _S ∈ P.filter (fun S => Even S.card), (1 : ℤ) := by
      refine Finset.sum_congr rfl fun S hS => ?_
      exact (Finset.mem_filter.mp hS).2.neg_one_pow
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp only [P, a286041, Finset.filter_filter]
  have hodd :
      ∑ S ∈ P.filter (fun S => ¬ Even S.card), (-1 : ℤ) ^ S.card = -(a286316 n : ℤ) := by
    have h1 :
        ∑ S ∈ P.filter (fun S => ¬ Even S.card), (-1 : ℤ) ^ S.card =
        ∑ _S ∈ P.filter (fun S => ¬ Even S.card), (-1 : ℤ) := by
      refine Finset.sum_congr rfl fun S hS => ?_
      exact (Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hS).2).neg_one_pow
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    congr 1
    simp only [P, a286316, Finset.filter_filter, Nat.not_even_iff_odd]
  rw [heven, hodd, sub_eq_add_neg]
