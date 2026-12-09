import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R1

/-!
Exclusion of a heavy line in a binary codeword of weight twelve.
The argument uses binary orthogonality and a finite pigeonhole principle.
-/

open Finset
open scoped BigOperators

private theorem erdos723_binary_indicator :
    ∀ x : ZMod 2, x = (if x ≠ 0 then 1 else 0) := by
  decide

set_option maxHeartbeats 2000000 in
theorem OMA.solution :
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R1.H2 := by
  classical
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R1.H2
  intro I hrow hcol hll hpp
  dsimp only
  rintro ⟨a, hw, l₀, hheavy⟩

  let b : Fin 111 → Fin 111 → ZMod 2 :=
    fun l p => if I l p = true then 1 else 0

  let w : Fin 111 → ZMod 2 :=
    fun p => ∑ l, a l * b l p

  let S : Finset (Fin 111) :=
    univ.filter fun p => w p ≠ 0

  let T : Fin 111 → Finset (Fin 111) :=
    fun l => univ.filter fun p =>
      I l p = true ∧ w p ≠ 0

  have hS : S.card = 12 := by
    simpa only [S, w, b, hammingNorm] using hw

  have hheavy' : 3 ≤ (T l₀).card := by
    simpa only [T, w, b] using hheavy

  have hmemS (p : Fin 111) :
      p ∈ S ↔ w p ≠ 0 := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]

  have hmemT (l p : Fin 111) :
      p ∈ T l ↔ I l p = true ∧ w p ≠ 0 := by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]

  have hbrow (l : Fin 111) :
      (∑ p, b l p) = (1 : ZMod 2) := by
    calc
      (∑ p, b l p) =
          ((univ.filter fun p : Fin 111 =>
            I l p = true).card : ZMod 2) := by
        unfold b
        exact Finset.sum_boole
          (fun p : Fin 111 => I l p = true) univ
      _ = 1 := by
        rw [hrow l] <;> decide

  have hGram (l m : Fin 111) :
      (∑ p, b l p * b m p) = (1 : ZMod 2) := by
    by_cases he : l = m
    · subst m
      calc
        (∑ p, b l p * b l p) =
            ∑ p, b l p := by
          apply Finset.sum_congr rfl
          intro p _
          by_cases hp : I l p = true
          · simp [b, hp]
          · simp [b, hp]
        _ = 1 := hbrow l
    · obtain ⟨p, hp, hu⟩ := hll l m he
      calc
        (∑ q, b l q * b m q) =
            b l p * b m p := by
          apply Finset.sum_eq_single p
          · intro q _ hqp
            by_cases hq : I l q = true
            · have hqm : ¬ I m q = true := by
                intro hm
                exact hqp (hu q ⟨hq, hm⟩)
              simp [b, hqm]
            · simp [b, hq]
          · simp
        _ = 1 := by
          simp [b, hp.1, hp.2]

  have hwSum : (∑ p, w p) = 0 := by
    calc
      (∑ p, w p) =
          ∑ p, (if w p ≠ 0 then (1 : ZMod 2) else 0) := by
        apply Finset.sum_congr rfl
        intro p _
        exact erdos723_binary_indicator (w p)
      _ = (S.card : ZMod 2) := by
        exact Finset.sum_boole
          (fun p : Fin 111 => w p ≠ 0) univ
      _ = 0 := by
        rw [hS] <;> decide

  have hcoef : (∑ l, a l) = 0 := by
    calc
      (∑ l, a l) =
          ∑ l, a l * (∑ p, b l p) := by
        simp only [hbrow, mul_one]
      _ = ∑ l, ∑ p, a l * b l p := by
        simp only [Finset.mul_sum]
      _ = ∑ p, ∑ l, a l * b l p := by
        exact Finset.sum_comm
      _ = 0 := hwSum

  have horth (l : Fin 111) :
      (∑ p, w p * b l p) = 0 := by
    calc
      (∑ p, w p * b l p) =
          ∑ p, ∑ m, (a m * b m p) * b l p := by
        simp only [w, Finset.sum_mul]
      _ = ∑ m, ∑ p, (a m * b m p) * b l p := by
        exact Finset.sum_comm
      _ = ∑ m, a m * (∑ p, b m p * b l p) := by
        simp only [Finset.mul_sum, mul_assoc]
      _ = ∑ m, a m := by
        simp only [hGram, mul_one]
      _ = 0 := hcoef

  have hTcast (l : Fin 111) :
      ((T l).card : ZMod 2) = 0 := by
    calc
      ((T l).card : ZMod 2) =
          ∑ p, (if I l p = true ∧ w p ≠ 0
            then (1 : ZMod 2) else 0) := by
        exact (Finset.sum_boole
          (fun p : Fin 111 => I l p = true ∧ w p ≠ 0)
          univ).symm
      _ = ∑ p, w p * b l p := by
        apply Finset.sum_congr rfl
        intro p _
        by_cases hi : I l p = true
        · simpa only [b, hi, if_true, true_and, mul_one]
            using (erdos723_binary_indicator (w p)).symm
        · simp [b, hi]
      _ = 0 := horth l

  have hOther (l p : Fin 111) (hp : p ∈ T l) :
      ∃ q ∈ T l, q ≠ p := by
    have hpos : 0 < (T l).card :=
      Finset.card_pos.mpr ⟨p, hp⟩
    have hne : (T l).card ≠ 1 := by
      intro he
      have hh : (1 : ZMod 2) = 0 := by
        simpa only [he, Nat.cast_one] using hTcast l
      exact one_ne_zero hh
    exact Finset.exists_mem_ne (by omega) p

  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (T l₀).card by omega)
  have hp' := (hmemT l₀ p).mp hp
  let U := S.erase p
  let L := univ.filter (fun l => I l p = true)
  let through (x : Fin 111) := if h : p ≠ x then (hpp p x h).exists.choose else l₀

  -- Each other support point determines its unique line through p.
  have through_eq {x l} (hne : x ≠ p) (hlp : I l p = true) (hlx : I l x = true) :
      through x = l := by
    dsimp only [through]
    rw [dif_pos hne.symm]
    exact (hpp p x hne.symm).unique (hpp p x hne.symm).exists.choose_spec ⟨hlp, hlx⟩

  -- Parity gives a second support point on each of the eleven lines through p.
  have covers : L ⊆ U.image through := by
    intro l hl
    have hlp : I l p = true := (mem_filter.mp hl).2
    obtain ⟨x, hx, hne⟩ := hOther l p ((hmemT l p).mpr ⟨hlp, hp'.2⟩)
    obtain ⟨hlx, hwx⟩ := (hmemT l x).mp hx
    exact mem_image.mpr ⟨x, mem_erase.mpr ⟨hne, (hmemS x).mpr hwx⟩, through_eq hne hlp hlx⟩

  have hU : U.card = 11 := by
    dsimp only [U]
    rw [card_erase_of_mem ((hmemS p).mpr hp'.2), hS]
  have hL : L.card = 11 := hcol p
  have hinj : Set.InjOn through ↑U := card_image_iff.mp (le_antisymm card_image_le (by
    have bound := card_le_card covers
    omega))

  -- A heavy line provides two distinct preimages of the same line.
  have hremaining := card_erase_of_mem hp
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < ((T l₀).erase p).card by omega)
  have heavy_image {q} (hq : q ∈ (T l₀).erase p) : q ∈ U ∧ through q = l₀ := by
    obtain ⟨hne, hq⟩ := mem_erase.mp hq
    obtain ⟨hlq, hwq⟩ := (hmemT l₀ q).mp hq
    exact ⟨mem_erase.mpr ⟨hne, (hmemS q).mpr hwq⟩, through_eq hne hp'.1 hlq⟩
  exact hxy (hinj (heavy_image hx).1 (heavy_image hy).1
    ((heavy_image hx).2.trans (heavy_image hy).2.symm))
