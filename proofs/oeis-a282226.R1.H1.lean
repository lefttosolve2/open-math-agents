import OMAReductions.R_oeis_a282226_R1
import Mathlib

/-!
# Finite range n ≤ 100 for OEIS A282226 (oeis-a282226.R1.H1)

Proves `OMA.R_oeis_a282226_R1.H1`: for every `1 ≤ n ≤ 100`, there exists `m ≤ 14250`
such that `r m = n`.
We enumerate the 106 pairs `(x, y)` with `x^2 + y^2 ≤ 14250`, `IsSquare x`, and
`IsSquare (x + 24 * y)`, prove completeness via `Fin 11 × Fin 55`, count `(z, w)`
solutions to `z^2 + w^2 = target` (`z ≤ w`) via a sound two-pointer evaluator
`countZW`, relate the sum to `Set.ncard`, and certify all 100 witnesses using
`decide +kernel`.
-/

namespace OMA.P_oeis_a282226_R1_H1

private def xyPairs : List (ℕ × ℕ) :=
  [(0, 0), (0, 6), (0, 24), (0, 54), (0, 96), (1, 0), (1, 1), (1, 2), (1, 5), (1, 7),
   (1, 12), (1, 15), (1, 22), (1, 26), (1, 35), (1, 40), (1, 51), (1, 57), (1, 70), (1, 77),
   (1, 92), (1, 100), (1, 117), (4, 0), (4, 4), (4, 8), (4, 20), (4, 28), (4, 48), (4, 60),
   (4, 88), (4, 104), (9, 0), (9, 3), (9, 9), (9, 18), (9, 30), (9, 45), (9, 63), (9, 84),
   (9, 108), (16, 0), (16, 2), (16, 10), (16, 16), (16, 32), (16, 42), (16, 66), (16, 80),
   (16, 112), (25, 0), (25, 1), (25, 4), (25, 6), (25, 11), (25, 14), (25, 21), (25, 25),
   (25, 34), (25, 39), (25, 50), (25, 56), (25, 69), (25, 76), (25, 91), (25, 99), (25, 116),
   (36, 0), (36, 12), (36, 36), (36, 72), (49, 0), (49, 3), (49, 5), (49, 10), (49, 13),
   (49, 20), (49, 24), (49, 33), (49, 38), (49, 49), (49, 55), (49, 68), (49, 75), (49, 90),
   (49, 98), (64, 0), (64, 8), (64, 14), (64, 30), (64, 40), (64, 64), (64, 78), (81, 0),
   (81, 6), (81, 15), (81, 27), (81, 42), (81, 60), (81, 81), (100, 0), (100, 4), (100, 16),
   (100, 24), (100, 44), (100, 56)]

private lemma xyPairs_nodup : xyPairs.Nodup := by decide

private lemma xyPairs_sound {x y : ℕ} (h : (x, y) ∈ xyPairs) :
    x ^ 2 + y ^ 2 ≤ 14250 ∧ IsSquare x ∧ IsSquare (x + 24 * y) := by
  have hchk : ∀ p ∈ xyPairs, p.1 ^ 2 + p.2 ^ 2 ≤ 14250 ∧
      (Nat.sqrt p.1) ^ 2 = p.1 ∧ (Nat.sqrt (p.1 + 24 * p.2)) ^ 2 = p.1 + 24 * p.2 := by
    decide +kernel
  rcases hchk (x, y) h with ⟨hle, hs1, hs2⟩
  refine ⟨hle, ⟨Nat.sqrt x, ?_⟩, ⟨Nat.sqrt (x + 24 * y), ?_⟩⟩
  · simpa [sq] using hs1.symm
  · simpa [sq] using hs2.symm

private lemma xyPairs_complete {x y : ℕ} (hle : x ^ 2 + y ^ 2 ≤ 14250)
    (hx : IsSquare x) (hxy : IsSquare (x + 24 * y)) : (x, y) ∈ xyPairs := by
  have hx119 : x ≤ 119 := by by_contra! h; nlinarith
  have hy119 : y ≤ 119 := by by_contra! h; nlinarith
  rcases hx with ⟨a, ha⟩
  have ha11 : a < 11 := by by_contra! h; nlinarith
  rcases hxy with ⟨b, hb⟩
  have hb55 : b < 55 := by by_contra! h; nlinarith
  have hab : a ≤ b := by by_contra! h; nlinarith
  have hmod : (b * b - a * a) % 24 = 0 := by
    have heq : b * b - a * a = 24 * y := by omega
    rw [heq]; omega
  have hx_eq : x = a * a := ha
  have hy_eq : y = (b * b - a * a) / 24 := by omega
  have hchk : ∀ (u : Fin 11) (v : Fin 55),
      u.1 ≤ v.1 → (v.1 * v.1 - u.1 * u.1) % 24 = 0 →
      (u.1 * u.1) ^ 2 + ((v.1 * v.1 - u.1 * u.1) / 24) ^ 2 ≤ 14250 →
      (u.1 * u.1, (v.1 * v.1 - u.1 * u.1) / 24) ∈ xyPairs := by decide +kernel
  have hmem := hchk ⟨a, ha11⟩ ⟨b, hb55⟩ hab hmod (by
    dsimp only
    rw [← hx_eq]
    have hdiv : (b * b - x) / 24 = y := by omega
    rw [hdiv]
    exact hle)
  dsimp only at hmem
  rw [← hx_eq] at hmem
  have hy_div : (b * b - x) / 24 = y := by omega
  rwa [hy_div] at hmem

private def countZW (target : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, z, w =>
    if w < z then 0
    else
      let s := z * z + w * w
      if s < target then countZW target fuel (z + 1) w
      else if target < s then
        if w = 0 then 0 else countZW target fuel z (w - 1)
      else
        1 + (if w = 0 then 0 else countZW target fuel (z + 1) (w - 1))

private def zwFinset (target z w : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc z w) ×ˢ (Finset.Icc z w)).filter
    (fun p => p.1 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = target)

private lemma mem_zwFinset {target z w : ℕ} {p : ℕ × ℕ} :
    p ∈ zwFinset target z w ↔
      z ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ w ∧ p.1 ^ 2 + p.2 ^ 2 = target := by
  simp only [zwFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, _⟩, ⟨_, h2⟩⟩, hle, heq⟩
    exact ⟨h1, hle, h2, heq⟩
  · rintro ⟨h1, hle, h2, heq⟩
    exact ⟨⟨⟨h1, le_trans hle h2⟩, ⟨le_trans h1 hle, h2⟩⟩, hle, heq⟩

private lemma countZW_eq_card (target : ℕ) :
    ∀ fuel z w : ℕ, w + 1 ≤ z + fuel →
      countZW target fuel z w = (zwFinset target z w).card
  | 0, z, w, hle => by
    have hlt : w < z := by omega
    have hemp : zwFinset target z w = ∅ := by
      ext p; simp [mem_zwFinset]; omega
    simp [countZW, hemp]
  | fuel + 1, z, w, hle => by
    by_cases hlt : w < z
    · have hemp : zwFinset target z w = ∅ := by
        ext p; simp [mem_zwFinset]; omega
      simp [countZW, hlt, hemp]
    · have hzw : z ≤ w := not_lt.mp hlt
      simp only [countZW, hlt, ↓reduceIte]
      by_cases h1 : z * z + w * w < target
      · simp only [h1, ↓reduceIte]
        have hsub : zwFinset target z w = zwFinset target (z + 1) w := by
          ext ⟨z', w'⟩
          simp only [mem_zwFinset]
          constructor
          · rintro ⟨hz', hzw', hw', heq⟩
            refine ⟨?_, hzw', hw', heq⟩
            by_contra! hnot
            have hz_eq : z' = z := by omega
            rw [hz_eq] at heq
            have hsq : w' ^ 2 ≤ w ^ 2 := Nat.pow_le_pow_left hw' 2
            nlinarith [sq z, sq w, sq w']
          · rintro ⟨hz', hzw', hw', heq⟩
            exact ⟨by omega, hzw', hw', heq⟩
        rw [hsub]
        exact countZW_eq_card target fuel (z + 1) w (by omega)
      · by_cases h2 : target < z * z + w * w
        · simp only [h1, h2, ↓reduceIte]
          by_cases hw0 : w = 0
          · subst hw0
            have hemp : zwFinset target z 0 = ∅ := by
              ext ⟨z', w'⟩
              simp only [mem_zwFinset, Finset.notMem_empty, iff_false]
              rintro ⟨hz', hzw', hw', heq⟩
              have hz0 : z' = 0 := by omega
              have hw0' : w' = 0 := by omega
              rw [hz0, hw0'] at heq
              simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at heq
              nlinarith
            simp [hemp]
          · simp only [hw0, ↓reduceIte]
            have hsub : zwFinset target z w = zwFinset target z (w - 1) := by
              ext ⟨z', w'⟩
              simp only [mem_zwFinset]
              constructor
              · rintro ⟨hz', hzw', hw', heq⟩
                refine ⟨hz', hzw', ?_, heq⟩
                by_contra! hnot
                have hw_eq : w' = w := by omega
                rw [hw_eq] at heq
                have hsq : z ^ 2 ≤ z' ^ 2 := Nat.pow_le_pow_left hz' 2
                nlinarith [sq z, sq z', sq w]
              · rintro ⟨hz', hzw', hw', heq⟩
                exact ⟨hz', hzw', by omega, heq⟩
            rw [hsub]
            exact countZW_eq_card target fuel z (w - 1) (by omega)
        · have heq_s : z * z + w * w = target := by omega
          simp only [h1, h2, ↓reduceIte]
          by_cases hw0 : w = 0
          · subst hw0
            have hz0 : z = 0 := by omega
            subst hz0
            have hsing : zwFinset target 0 0 = {(0, 0)} := by
              ext ⟨z', w'⟩
              simp only [mem_zwFinset, Finset.mem_singleton, Prod.mk.injEq]
              constructor
              · rintro ⟨_, hzw', hw', _⟩; omega
              · rintro ⟨rfl, rfl⟩; exact ⟨le_rfl, le_rfl, le_rfl, heq_s⟩
            simp [hsing]
          · simp only [hw0, ↓reduceIte]
            have hsub : zwFinset target z w = insert (z, w) (zwFinset target (z + 1) (w - 1)) := by
              ext ⟨z', w'⟩
              simp only [mem_zwFinset, Finset.mem_insert, Prod.mk.injEq]
              constructor
              · rintro ⟨hz', hzw', hw', heq⟩
                by_cases hzz : z' = z
                · rw [hzz] at heq
                  have hweq : w' ^ 2 = w ^ 2 := by nlinarith [sq z, sq w, sq w']
                  have hw'w : w' = w := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hweq
                  exact Or.inl ⟨hzz, hw'w⟩
                · by_cases hww : w' = w
                  · rw [hww] at heq
                    have hzeq : z' ^ 2 = z ^ 2 := by nlinarith [sq z, sq z', sq w]
                    have hz'z : z' = z := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hzeq
                    exact Or.inl ⟨hz'z, hww⟩
                  · exact Or.inr ⟨by omega, hzw', by omega, heq⟩
              · rintro (⟨rfl, rfl⟩ | ⟨hz', hzw', hw', heq⟩)
                · exact ⟨le_rfl, hzw, le_rfl, by nlinarith [sq z', sq w']⟩
                · exact ⟨by omega, hzw', by omega, heq⟩
            have hnotmem : (z, w) ∉ zwFinset target (z + 1) (w - 1) := by
              simp [mem_zwFinset]
            rw [hsub, Finset.card_insert_of_notMem hnotmem, add_comm]
            congr 1
            exact countZW_eq_card target fuel (z + 1) (w - 1) (by omega)

private def fastR (m : ℕ) : ℕ :=
  xyPairs.foldl
    (fun acc xy =>
      let t := xy.1 ^ 2 + xy.2 ^ 2
      if t ≤ m then acc + countZW (m - t) (Nat.sqrt (m - t) + 2) 0 (Nat.sqrt (m - t))
      else acc)
    0

private lemma foldl_add_eq (m : ℕ) :
    ∀ (l : List (ℕ × ℕ)) (init : ℕ),
      l.foldl
        (fun acc xy =>
          let t := xy.1 ^ 2 + xy.2 ^ 2
          if t ≤ m then acc + countZW (m - t) (Nat.sqrt (m - t) + 2) 0 (Nat.sqrt (m - t))
          else acc)
        init =
      init + (l.map (fun xy =>
        let t := xy.1 ^ 2 + xy.2 ^ 2
        if t ≤ m then countZW (m - t) (Nat.sqrt (m - t) + 2) 0 (Nat.sqrt (m - t))
        else 0)).sum
  | [], init => by simp
  | xy :: l, init => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [foldl_add_eq m l]
    dsimp only
    split_ifs <;> omega

private lemma fastR_eq_r {m : ℕ} (hm : m ≤ 14250) :
    fastR m = OMA.S_oeis_a282226.r m := by
  unfold fastR OMA.S_oeis_a282226.r
  rw [foldl_add_eq, zero_add]
  let S : Set (ℕ × ℕ × ℕ × ℕ) :=
    {t : ℕ × ℕ × ℕ × ℕ | t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2 = m ∧
      t.2.2.1 ≤ t.2.2.2 ∧ IsSquare t.1 ∧ IsSquare (t.1 + 24 * t.2.1)}
  let emb (xy : ℕ × ℕ) : (ℕ × ℕ) ↪ (ℕ × ℕ × ℕ × ℕ) :=
    ⟨fun zw => (xy.1, xy.2, zw.1, zw.2), by
      rintro ⟨a1, a2⟩ ⟨b1, b2⟩ hab
      simp only [Prod.mk.injEq, true_and] at hab
      rcases hab with ⟨rfl, rfl⟩
      rfl⟩
  let F : Finset (ℕ × ℕ × ℕ × ℕ) :=
    xyPairs.toFinset.biUnion fun xy =>
      if xy.1 ^ 2 + xy.2 ^ 2 ≤ m then
        (zwFinset (m - (xy.1 ^ 2 + xy.2 ^ 2)) 0 (Nat.sqrt (m - (xy.1 ^ 2 + xy.2 ^ 2)))).map
          (emb xy)
      else ∅
  have hSF : S = (F : Set (ℕ × ℕ × ℕ × ℕ)) := by
    ext ⟨x, y, z, w⟩
    simp only [S, F, Finset.mem_coe, Finset.mem_biUnion, List.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hsum, hzw, hx, hxy⟩
      have hxy_le : x ^ 2 + y ^ 2 ≤ m := by omega
      refine ⟨(x, y), xyPairs_complete (le_trans hxy_le hm) hx hxy, ?_⟩
      simp only [hxy_le, ↓reduceIte, Finset.mem_map]
      refine ⟨(z, w), mem_zwFinset.mpr ⟨Nat.zero_le z, hzw, ?_, by dsimp only; omega⟩, rfl⟩
      dsimp only
      rw [Nat.le_sqrt]
      have hww : w * w = w ^ 2 := (sq w).symm
      omega
    · rintro ⟨⟨x', y'⟩, hmem, hrest⟩
      by_cases hle : x' ^ 2 + y' ^ 2 ≤ m
      · simp only [hle, ↓reduceIte, Finset.mem_map] at hrest
        rcases hrest with ⟨⟨z', w'⟩, hzw', heq_t⟩
        rcases mem_zwFinset.mp hzw' with ⟨_, hzw, _, heq⟩
        rcases xyPairs_sound hmem with ⟨_, hx, hxy⟩
        have heq1 : x' = x := congrArg Prod.fst heq_t
        have heq2 : y' = y := congrArg (fun p => p.2.1) heq_t
        have heq3 : z' = z := congrArg (fun p => p.2.2.1) heq_t
        have heq4 : w' = w := congrArg (fun p => p.2.2.2) heq_t
        subst heq1; subst heq2; subst heq3; subst heq4
        exact ⟨by dsimp only at heq; omega, hzw, hx, hxy⟩
      · simp [hle] at hrest
  change _ = S.ncard
  rw [hSF, Set.ncard_coe_finset]
  have hdisj : Set.PairwiseDisjoint (xyPairs.toFinset : Set (ℕ × ℕ)) fun xy =>
      if xy.1 ^ 2 + xy.2 ^ 2 ≤ m then
        (zwFinset (m - (xy.1 ^ 2 + xy.2 ^ 2)) 0 (Nat.sqrt (m - (xy.1 ^ 2 + xy.2 ^ 2)))).map
          (emb xy)
      else ∅ := by
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t hta htb
    split_ifs at hta htb <;> simp only [Finset.mem_map, Finset.notMem_empty] at hta htb
    · rcases hta with ⟨_, _, rfl⟩
      rcases htb with ⟨_, _, heq⟩
      exact hab (by ext <;> [exact (congrArg Prod.fst heq).symm;
        exact (congrArg (fun p => p.2.1) heq).symm])
  rw [Finset.card_biUnion hdisj]
  have hsum_list : (xyPairs.map (fun xy =>
      let t := xy.1 ^ 2 + xy.2 ^ 2
      if t ≤ m then countZW (m - t) (Nat.sqrt (m - t) + 2) 0 (Nat.sqrt (m - t)) else 0)).sum =
      ∑ xy ∈ xyPairs.toFinset,
        (if xy.1 ^ 2 + xy.2 ^ 2 ≤ m then
          countZW (m - (xy.1 ^ 2 + xy.2 ^ 2)) (Nat.sqrt (m - (xy.1 ^ 2 + xy.2 ^ 2)) + 2) 0
            (Nat.sqrt (m - (xy.1 ^ 2 + xy.2 ^ 2)))
        else 0) := by
    rw [← List.sum_toFinset _ xyPairs_nodup]
  rw [hsum_list]
  refine Finset.sum_congr rfl ?_
  intro xy _
  split_ifs with hle
  · rw [Finset.card_map]
    exact countZW_eq_card _ _ _ _ (by omega)
  · simp

private def wits : List ℕ :=
  [0, 1, 2, 10, 18, 34, 41, 52, 66, 100,
   90, 130, 261, 306, 226, 370, 426, 405, 612, 585,
   661, 626, 770, 666, 756, 706, 810, 981, 882, 1026,
   1266, 1170, 1330, 1530, 1476, 1426, 1881, 1701, 2650, 2410,
   2506, 1666, 1386, 2226, 3861, 2626, 3366, 3006, 2106, 2610,
   3346, 3186, 3226, 4410, 3786, 3850, 2826, 3762, 4026, 4500,
   4581, 5046, 7930, 4851, 5346, 5746, 6006, 4266, 3906, 7090,
   5526, 4626, 7686, 6570, 8820, 9426, 6426, 7426, 9330, 8026,
   7026, 8226, 7546, 6786, 10986, 7986, 10170, 12546, 7866, 11106,
   10066, 9226, 10450, 10906, 10926, 14250, 12906, 10386, 12276, 13266]

private def checkSlice (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all fun d =>
    let idx := lo + d
    let m := wits[idx]!
    m ≤ 14250 && fastR m == idx + 1

private lemma chk0 : checkSlice 0 20 = true := by decide +kernel
private lemma chk1 : checkSlice 20 40 = true := by decide +kernel
private lemma chk2 : checkSlice 40 60 = true := by decide +kernel
private lemma chk3 : checkSlice 60 80 = true := by decide +kernel
private lemma chk4 : checkSlice 80 100 = true := by decide +kernel

private lemma checkSlice_sound {lo hi idx : ℕ} (hchk : checkSlice lo hi = true)
    (h1 : lo ≤ idx) (h2 : idx < hi) :
    wits[idx]! ≤ 14250 ∧ fastR wits[idx]! = idx + 1 := by
  unfold checkSlice at hchk
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hchk
  have hd : idx - lo < hi - lo := by omega
  have h := hchk (idx - lo) hd
  have hidx : lo + (idx - lo) = idx := by omega
  rwa [hidx] at h

end OMA.P_oeis_a282226_R1_H1

theorem OMA.solution : OMA.R_oeis_a282226_R1.H1 := by
  intro n hn100 hn0
  let idx := n - 1
  have hidx_eq : idx + 1 = n := by omega
  have hres : OMA.P_oeis_a282226_R1_H1.wits[idx]! ≤ 14250 ∧
      OMA.P_oeis_a282226_R1_H1.fastR (OMA.P_oeis_a282226_R1_H1.wits[idx]!) = idx + 1 := by
    by_cases h20 : idx < 20
    · exact OMA.P_oeis_a282226_R1_H1.checkSlice_sound OMA.P_oeis_a282226_R1_H1.chk0 (Nat.zero_le _) h20
    · by_cases h40 : idx < 40
      · exact OMA.P_oeis_a282226_R1_H1.checkSlice_sound OMA.P_oeis_a282226_R1_H1.chk1 (by omega) h40
      · by_cases h60 : idx < 60
        · exact OMA.P_oeis_a282226_R1_H1.checkSlice_sound OMA.P_oeis_a282226_R1_H1.chk2 (by omega) h60
        · by_cases h80 : idx < 80
          · exact OMA.P_oeis_a282226_R1_H1.checkSlice_sound OMA.P_oeis_a282226_R1_H1.chk3 (by omega) h80
          · exact OMA.P_oeis_a282226_R1_H1.checkSlice_sound OMA.P_oeis_a282226_R1_H1.chk4 (by omega) (by omega)
  refine ⟨OMA.P_oeis_a282226_R1_H1.wits[idx]!, ?_⟩
  rw [← OMA.P_oeis_a282226_R1_H1.fastR_eq_r hres.1, hres.2, hidx_eq]
