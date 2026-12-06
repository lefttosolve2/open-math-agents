import OMAStatements.S_mo_336383
import Mathlib

/-!
# Proof of mo-336383

Establishes `g(1) = 1`, `g(2) = 3`, `g(3) = 6`, and `g(4) = 9` via explicit
witnesses `[1]`, `[1, 2]`, `[1, 3, 2]`, and `[1, 1, 4, 3]` for achievability,
a counting injection from `Finset.Icc 1 n` into nonempty subintervals `(i, j)`
for the `k = 1, 2, 3` upper bounds, and an `a + b + c + d ≤ 10` pigeonhole
reduction followed by `decide +kernel` for `k = 4`.
-/

namespace OMA.P_mo_336383

open OMA.S_mo_336383

private def blkSum (A : List ℕ) (p : ℕ × ℕ) : ℕ :=
  ((A.drop p.1).take (p.2 - p.1)).sum

private def subIntervals (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range k ×ˢ Finset.Icc 1 k).filter (fun p => p.1 < p.2)

private lemma blkSum_inj_bound {k n : ℕ} {A : List ℕ}
    (hlen : A.length = k) (hgood : Good n A) :
    n ≤ (subIntervals k).card := by
  have himg : Finset.Icc 1 n ⊆ (subIntervals k).image (blkSum A) := by
    intro m hm
    obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
    obtain ⟨i, j, hij, hjk, hsum⟩ := hgood m hm1 hmn
    rw [hlen] at hjk
    refine Finset.mem_image.mpr ⟨(i, j), ?_, hsum⟩
    simp only [subIntervals, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_Icc]
    exact ⟨⟨by omega, by omega, hjk⟩, hij⟩
  calc n = (Finset.Icc 1 n).card := by simp
    _ ≤ ((subIntervals k).image (blkSum A)).card := Finset.card_le_card himg
    _ ≤ (subIntervals k).card := Finset.card_image_le

private lemma card_sub1 : (subIntervals 1).card = 1 := by decide +kernel
private lemma card_sub2 : (subIntervals 2).card = 3 := by decide +kernel
private lemma card_sub3 : (subIntervals 3).card = 6 := by decide +kernel
private lemma card_sub4 : (subIntervals 4).card = 10 := by decide +kernel

private lemma wit1 : Achievable 1 1 :=
  ⟨[1], rfl, by decide, fun m hm1 hmn => by
    have : m = 1 := by omega
    subst this; exact ⟨0, 1, by omega, by simp, by simp⟩⟩

private lemma wit2 : Achievable 2 3 :=
  ⟨[1, 2], rfl, by decide, fun m hm1 hmn => by
    interval_cases m
    · exact ⟨0, 1, by omega, by simp, by simp⟩
    · exact ⟨1, 2, by omega, by simp, by simp⟩
    · exact ⟨0, 2, by omega, by simp, by simp⟩⟩

private lemma wit3 : Achievable 3 6 :=
  ⟨[1, 3, 2], rfl, by decide, fun m hm1 hmn => by
    interval_cases m
    · exact ⟨0, 1, by omega, by simp, by simp⟩
    · exact ⟨2, 3, by omega, by simp, by simp⟩
    · exact ⟨1, 2, by omega, by simp, by simp⟩
    · exact ⟨0, 2, by omega, by simp, by simp⟩
    · exact ⟨1, 3, by omega, by simp, by simp⟩
    · exact ⟨0, 3, by omega, by simp, by simp⟩⟩

private lemma wit4 : Achievable 4 9 :=
  ⟨[1, 1, 4, 3], rfl, by decide, fun m hm1 hmn => by
    interval_cases m
    · exact ⟨0, 1, by omega, by simp, by simp⟩
    · exact ⟨0, 2, by omega, by simp, by simp⟩
    · exact ⟨3, 4, by omega, by simp, by simp⟩
    · exact ⟨2, 3, by omega, by simp, by simp⟩
    · exact ⟨1, 3, by omega, by simp, by simp⟩
    · exact ⟨0, 3, by omega, by simp, by simp⟩
    · exact ⟨2, 4, by omega, by simp, by simp⟩
    · exact ⟨1, 4, by omega, by simp, by simp⟩
    · exact ⟨0, 4, by omega, by simp, by simp⟩⟩

private lemma no_good10 :
    ∀ a ∈ Finset.Icc 1 10, ∀ b ∈ Finset.Icc 1 10, ∀ c ∈ Finset.Icc 1 10,
      ∀ d ∈ Finset.Icc 1 10, a + b + c + d ≤ 10 →
      ¬ (∀ m ∈ Finset.Icc 1 10, ∃ p ∈ subIntervals 4, blkSum [a, b, c, d] p = m) := by
  decide +kernel

private lemma bound4 : ∀ n, Achievable 4 n → n ≤ 9 := by
  intro n ⟨A, hlen, hpos, hgood⟩
  by_contra hlt
  have hn10 : 10 ≤ n := by omega
  rcases A with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at hlen
  have ha : 1 ≤ a := hpos a (by simp)
  have hb : 1 ≤ b := hpos b (by simp)
  have hc : 1 ≤ c := hpos c (by simp)
  have hd : 1 ≤ d := hpos d (by simp)
  have himg : Finset.Icc 1 10 ⊆ (subIntervals 4).image (blkSum [a, b, c, d]) := by
    intro m hm
    obtain ⟨hm1, hm10⟩ := Finset.mem_Icc.mp hm
    obtain ⟨i, j, hij, hjk, hsum⟩ := hgood m hm1 (le_trans hm10 hn10)
    simp only [List.length_cons, List.length_nil] at hjk
    refine Finset.mem_image.mpr ⟨(i, j), ?_, hsum⟩
    simp only [subIntervals, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_Icc]
    exact ⟨⟨by omega, by omega, hjk⟩, hij⟩
  have hcard_eq : ((subIntervals 4).image (blkSum [a, b, c, d])).card = (subIntervals 4).card := by
    have h1 : 10 ≤ ((subIntervals 4).image (blkSum [a, b, c, d])).card := by
      simpa using Finset.card_le_card himg
    have h2 : ((subIntervals 4).image (blkSum [a, b, c, d])).card ≤ 10 := by
      rw [← card_sub4]; exact Finset.card_image_le
    rw [card_sub4]; omega
  have heq : Finset.Icc 1 10 = (subIntervals 4).image (blkSum [a, b, c, d]) :=
    Finset.eq_of_subset_of_card_le himg (by rw [hcard_eq, card_sub4]; simp)
  have h04 : blkSum [a, b, c, d] (0, 4) ∈ Finset.Icc 1 10 := by
    rw [heq]
    exact Finset.mem_image_of_mem _ (by decide +kernel)
  have hsum_le : a + b + c + d ≤ 10 := by
    have hmem := (Finset.mem_Icc.mp h04).2
    simpa [blkSum, add_assoc] using hmem
  refine no_good10 a (Finset.mem_Icc.mpr ⟨ha, by omega⟩)
    b (Finset.mem_Icc.mpr ⟨hb, by omega⟩)
    c (Finset.mem_Icc.mpr ⟨hc, by omega⟩)
    d (Finset.mem_Icc.mpr ⟨hd, by omega⟩) hsum_le ?_
  intro m hm
  obtain ⟨hm1, hm10⟩ := Finset.mem_Icc.mp hm
  obtain ⟨i, j, hij, hjk, hsum⟩ := hgood m hm1 (le_trans hm10 hn10)
  simp only [List.length_cons, List.length_nil] at hjk
  refine ⟨(i, j), ?_, hsum⟩
  simp only [subIntervals, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_Icc]
  exact ⟨⟨by omega, by omega, hjk⟩, hij⟩

theorem main_proof :
    IsGreatest {n | Achievable 1 n} 1 ∧ IsGreatest {n | Achievable 2 n} 3 ∧
    IsGreatest {n | Achievable 3 n} 6 ∧ IsGreatest {n | Achievable 4 n} 9 := by
  refine ⟨⟨wit1, fun n ⟨A, hlen, _, hgood⟩ => ?_⟩,
          ⟨wit2, fun n ⟨A, hlen, _, hgood⟩ => ?_⟩,
          ⟨wit3, fun n ⟨A, hlen, _, hgood⟩ => ?_⟩,
          ⟨wit4, fun n hn => bound4 n hn⟩⟩
  · simpa [card_sub1] using blkSum_inj_bound hlen hgood
  · simpa [card_sub2] using blkSum_inj_bound hlen hgood
  · simpa [card_sub3] using blkSum_inj_bound hlen hgood

end OMA.P_mo_336383

theorem OMA.solution : type_of% @OMA.S_mo_336383.main := OMA.P_mo_336383.main_proof
