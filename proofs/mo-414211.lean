import OMAStatements.S_mo_414211
import Mathlib

namespace OMA.S_mo_414211

open Finset

private lemma exists_weak_monotone_four_aux (x : Fin 7 → ℝ) (hx : StrictMono x)
    (h23 : x 3 - x 2 ≤ x 4 - x 3) :
    ∃ i j k l : Fin 7, i < j ∧ j < k ∧ k < l ∧
      ((x j - x i ≤ x k - x j ∧ x k - x j ≤ x l - x k) ∨
       (x l - x k ≤ x k - x j ∧ x k - x j ≤ x j - x i)) := by
  have h01 : x 0 < x 1 := hx (by decide)
  have h12 : x 1 < x 2 := hx (by decide)
  have h23' : x 2 < x 3 := hx (by decide)
  have h34 : x 3 < x 4 := hx (by decide)
  have h45 : x 4 < x 5 := hx (by decide)
  by_cases h1 : x 2 - x 1 ≤ x 3 - x 2
  · exact ⟨1, 2, 3, 4, by decide, by decide, by decide, Or.inl ⟨h1, h23⟩⟩
  · by_cases h2 : x 4 - x 3 ≤ x 5 - x 4
    · exact ⟨2, 3, 4, 5, by decide, by decide, by decide, Or.inl ⟨h23, h2⟩⟩
    · push Not at h1 h2
      by_cases h3 : x 4 - x 3 ≤ x 3 - x 0
      · exact ⟨0, 3, 4, 5, by decide, by decide, by decide, Or.inr ⟨h2.le, h3⟩⟩
      · push Not at h3
        by_cases h4 : x 1 - x 0 ≤ x 2 - x 1
        · exact ⟨0, 1, 2, 4, by decide, by decide, by decide, Or.inl ⟨h4, by linarith⟩⟩
        · push Not at h4
          exact ⟨0, 1, 2, 3, by decide, by decide, by decide, Or.inr ⟨h1.le, h4.le⟩⟩

private lemma exists_weak_monotone_four (x : Fin 7 → ℝ) (hx : StrictMono x) :
    ∃ i j k l : Fin 7, i < j ∧ j < k ∧ k < l ∧
      ((x j - x i ≤ x k - x j ∧ x k - x j ≤ x l - x k) ∨
       (x l - x k ≤ x k - x j ∧ x k - x j ≤ x j - x i)) := by
  by_cases h23 : x 3 - x 2 ≤ x 4 - x 3
  · exact exists_weak_monotone_four_aux x hx h23
  · push Not at h23
    let y : Fin 7 → ℝ := fun i => -x ⟨6 - i.val, by omega⟩
    have hy : StrictMono y := by
      intro a b hab
      dsimp [y]
      have hlt : (⟨6 - b.val, by omega⟩ : Fin 7) < ⟨6 - a.val, by omega⟩ := by
        change 6 - b.val < 6 - a.val
        have : a.val < b.val := hab
        omega
      linarith [hx hlt]
    have hy23 : y 3 - y 2 ≤ y 4 - y 3 := by
      dsimp [y]
      linarith
    obtain ⟨i, j, k, l, hij, hjk, hkl, hmon⟩ := exists_weak_monotone_four_aux y hy hy23
    let rev : Fin 7 → Fin 7 := fun t => ⟨6 - t.val, by omega⟩
    refine ⟨rev l, rev k, rev j, rev i, ?_, ?_, ?_, ?_⟩
    · change 6 - l.val < 6 - k.val; have : k.val < l.val := hkl; omega
    · change 6 - k.val < 6 - j.val; have : j.val < k.val := hjk; omega
    · change 6 - j.val < 6 - i.val; have : i.val < j.val := hij; omega
    · dsimp [y, rev] at hmon ⊢
      rcases hmon with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; exact ⟨by linarith, by linarith⟩
      · left; exact ⟨by linarith, by linarith⟩

private lemma exists_strict_monotone_four (x : Fin 15 → ℝ) (hx : StrictMono x) :
    ∃ i j k l : Fin 15, i < j ∧ j < k ∧ k < l ∧
      ((x j - x i < x k - x j ∧ x k - x j < x l - x k) ∨
       (x l - x k < x k - x j ∧ x k - x j < x j - x i)) := by
  let y : Fin 7 → ℝ := fun t => x ⟨2 * t.val + 1, by omega⟩
  have hy : StrictMono y := by
    intro a b hab
    apply hx
    change 2 * a.val + 1 < 2 * b.val + 1
    have : a.val < b.val := hab
    omega
  obtain ⟨i, j, k, l, hij, hjk, hkl, hmon⟩ := exists_weak_monotone_four y hy
  have hij' : i.val < j.val := hij
  have hjk' : j.val < k.val := hjk
  have hkl' : k.val < l.val := hkl
  rcases hmon with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨⟨2 * i.val + 2, by omega⟩, ⟨2 * j.val + 1, by omega⟩,
        ⟨2 * k.val + 1, by omega⟩, ⟨2 * l.val + 2, by omega⟩, ?_, ?_, ?_, Or.inl ⟨?_, ?_⟩⟩
    · change 2 * i.val + 2 < 2 * j.val + 1; omega
    · change 2 * j.val + 1 < 2 * k.val + 1; omega
    · change 2 * k.val + 1 < 2 * l.val + 2; omega
    · have hlt : x ⟨2 * i.val + 1, by omega⟩ < x ⟨2 * i.val + 2, by omega⟩ :=
        hx (by change 2 * i.val + 1 < 2 * i.val + 2; omega)
      dsimp [y] at h1
      linarith
    · have hlt : x ⟨2 * l.val + 1, by omega⟩ < x ⟨2 * l.val + 2, by omega⟩ :=
        hx (by change 2 * l.val + 1 < 2 * l.val + 2; omega)
      dsimp [y] at h2
      linarith
  · refine ⟨⟨2 * i.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩,
        ⟨2 * k.val + 1, by omega⟩, ⟨2 * l.val, by omega⟩, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩
    · change 2 * i.val < 2 * j.val + 1; omega
    · change 2 * j.val + 1 < 2 * k.val + 1; omega
    · change 2 * k.val + 1 < 2 * l.val; omega
    · have hlt : x ⟨2 * l.val, by omega⟩ < x ⟨2 * l.val + 1, by omega⟩ :=
        hx (by change 2 * l.val < 2 * l.val + 1; omega)
      dsimp [y] at h1
      linarith
    · have hlt : x ⟨2 * i.val, by omega⟩ < x ⟨2 * i.val + 1, by omega⟩ :=
        hx (by change 2 * i.val < 2 * i.val + 1; omega)
      dsimp [y] at h2
      linarith

private lemma card_quad_of_lt {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ({a, b, c, d} : Finset ℝ).card = 4 := by
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp [ne_of_lt hcd]
  · simp [ne_of_lt hbc, ne_of_lt (lt_trans hbc hcd)]
  · simp [ne_of_lt hab, ne_of_lt (lt_trans hab hbc), ne_of_lt (lt_trans (lt_trans hab hbc) hcd)]

private lemma double_count_monotoneFour (strict : Bool) (m : ℕ) (hm : 4 ≤ m)
    (hex : ∀ B : Finset ℝ, B.card = m → ∃ S ⊆ B, S.card = 4 ∧ monotoneFour strict S)
    (A : Finset ℝ) :
    A.card.choose m ≤ countFour strict A * A.card.choose (m - 4) := by
  classical
  let Good : Finset (Finset ℝ) := (A.powersetCard 4).filter (monotoneFour strict)
  let Big : Finset (Finset ℝ) := A.powersetCard m
  have hGood_card : Good.card = countFour strict A := by
    dsimp [Good, countFour]
  have hBig_card : Big.card = A.card.choose m := Finset.card_powersetCard m A
  have hcover : Big ⊆ Good.biUnion (fun S => Big.filter (fun B => S ⊆ B)) := by
    intro B hB
    rw [Finset.mem_powersetCard] at hB
    obtain ⟨S, hSB, hScard, hSmon⟩ := hex B hB.2
    rw [Finset.mem_biUnion]
    refine ⟨S, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Subset.trans hSB hB.1, hScard⟩, hSmon⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr hB, hSB⟩
  have hfiber : ∀ S ∈ Good, (Big.filter (fun B => S ⊆ B)).card ≤ A.card.choose (m - 4) := by
    intro S hS
    have hS4 : S ⊆ A ∧ S.card = 4 := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1
    have hsub : (Big.filter (fun B => S ⊆ B)).image (fun B => B \ S) ⊆
        (A \ S).powersetCard (m - 4) := by
      intro T hT
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hT
      obtain ⟨hBbig, hSB⟩ := Finset.mem_filter.mp hB
      obtain ⟨hBA, hBm⟩ := Finset.mem_powersetCard.mp hBbig
      rw [Finset.mem_powersetCard]
      refine ⟨sdiff_subset_sdiff hBA Subset.rfl, ?_⟩
      rw [card_sdiff, inter_eq_left.mpr hSB, hBm, hS4.2]
    have hinj : Set.InjOn (fun B => B \ S) (Big.filter (fun B => S ⊆ B) : Set (Finset ℝ)) := by
      intro B1 hB1 B2 hB2 heq
      dsimp only at heq
      have h1 : S ⊆ B1 := (Finset.mem_filter.mp hB1).2
      have h2 : S ⊆ B2 := (Finset.mem_filter.mp hB2).2
      calc B1 = B1 \ S ∪ S := (sdiff_union_of_subset h1).symm
        _ = B2 \ S ∪ S := by rw [heq]
        _ = B2 := sdiff_union_of_subset h2
    calc (Big.filter (fun B => S ⊆ B)).card
        = ((Big.filter (fun B => S ⊆ B)).image (fun B => B \ S)).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((A \ S).powersetCard (m - 4)).card := Finset.card_le_card hsub
      _ = (A \ S).card.choose (m - 4) := Finset.card_powersetCard (m - 4) (A \ S)
      _ ≤ A.card.choose (m - 4) := Nat.choose_le_choose (m - 4) (Finset.card_le_card sdiff_subset)
  calc A.card.choose m
      = Big.card := hBig_card.symm
    _ ≤ (Good.biUnion (fun S => Big.filter (fun B => S ⊆ B))).card := Finset.card_le_card hcover
    _ ≤ ∑ S ∈ Good, (Big.filter (fun B => S ⊆ B)).card := Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ Good, A.card.choose (m - 4) := Finset.sum_le_sum hfiber
    _ = Good.card * A.card.choose (m - 4) := by rw [Finset.sum_const, smul_eq_mul]
    _ = countFour strict A * A.card.choose (m - 4) := by rw [hGood_card]

theorem w_main :
    ∀ A : Finset ℝ,
      A.card.choose 7 ≤ countFour false A * A.card.choose 3 ∧
      A.card.choose 79 ≤ countFour true A * A.card.choose 75 := by
  intro A
  constructor
  · apply double_count_monotoneFour false 7 (by omega)
    intro B hB
    let emb : Fin 7 ↪o ℝ := B.orderEmbOfFin hB
    obtain ⟨i, j, k, l, hij, hjk, hkl, hmon⟩ := exists_weak_monotone_four emb emb.strictMono
    refine ⟨{emb i, emb j, emb k, emb l}, ?_,
      card_quad_of_lt (emb.strictMono hij) (emb.strictMono hjk) (emb.strictMono hkl),
      ⟨emb i, emb j, emb k, emb l, emb.strictMono hij, emb.strictMono hjk, emb.strictMono hkl,
        rfl, by simpa [increasing] using hmon⟩⟩
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> exact orderEmbOfFin_mem B hB _
  · apply double_count_monotoneFour true 79 (by omega)
    intro B hB
    let emb : Fin 79 ↪o ℝ := B.orderEmbOfFin hB
    let x : Fin 15 → ℝ := fun t => emb ⟨t.val, by omega⟩
    have hx : StrictMono x := fun a b hab => emb.strictMono (by exact hab)
    obtain ⟨i, j, k, l, hij, hjk, hkl, hmon⟩ := exists_strict_monotone_four x hx
    refine ⟨{x i, x j, x k, x l}, ?_,
      card_quad_of_lt (hx hij) (hx hjk) (hx hkl),
      ⟨x i, x j, x k, x l, hx hij, hx hjk, hx hkl,
        rfl, by simpa [increasing] using hmon⟩⟩
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> exact orderEmbOfFin_mem B hB _

end OMA.S_mo_414211

theorem OMA.solution : type_of% @OMA.S_mo_414211.main := OMA.S_mo_414211.w_main
