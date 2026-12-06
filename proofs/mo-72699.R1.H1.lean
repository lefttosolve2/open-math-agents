import OMAReductions.R_mo_72699_R1

/-!
# Proof of `mo-72699.R1.H1`: Hamiltonian paths with maximum turns on the `n × n` grid

Credit: @Matrikzin.

We construct, by two-step induction `n ↦ n + 2` from base cases `n = 2` and `n = 3`, a Hamiltonian
path `hamPath n` on `[0, n) × [0, n)` with `turns (hamPath n) = f n` whose last two vertices are
`(0, n - 2)` and `(0, n - 1)`.  To extend from `m` to `m + 2`, we rotate `hamPath m` by 180 degrees
about the center of `[0, m) × [0, m)` so that it ends `(m - 1, 1) → (m - 1, 0)`, and append a
width-2 L-shaped border of `4 * m + 4` vertices covering `(x ≥ m ∨ y ≥ m)` with exactly one
straight triple (`4 * m + 1` internal turns plus `1` turn at the junction = `4 * m + 2` new turns).
-/

namespace OMA.P_mo_72699_R1_H1

open OMA.S_mo_72699

/-- Manhattan step of length 1. -/
def Adj (u v : ℤ × ℤ) : Prop := |u.1 - v.1| + |u.2 - v.2| = 1

/-- 180-degree rotation of the `m × m` grid. -/
def rotPt (m : ℕ) (v : ℤ × ℤ) : ℤ × ℤ := ((m : ℤ) - 1 - v.1, (m : ℤ) - 1 - v.2)

def rotList (m : ℕ) (l : List (ℤ × ℤ)) : List (ℤ × ℤ) := l.map (rotPt m)

/-- Closed-form width-2 L-border point for even `m ≥ 2`. -/
def extPtEven (m i : ℕ) : ℤ × ℤ :=
  if i < 2 * m + 4 then
    if i % 4 = 0 ∨ i % 4 = 3 then ((m : ℤ), ((i / 2 : ℕ) : ℤ))
    else ((m : ℤ) + 1, ((i / 2 : ℕ) : ℤ))
  else
    let j := i - (2 * m + 4)
    if j % 4 = 0 ∨ j % 4 = 3 then ((m : ℤ) - 1 - ((j / 2 : ℕ) : ℤ), (m : ℤ) + 1)
    else ((m : ℤ) - 1 - ((j / 2 : ℕ) : ℤ), (m : ℤ))

/-- Closed-form width-2 L-border point for odd `m ≥ 3`. -/
def extPtOdd (m i : ℕ) : ℤ × ℤ :=
  if i < 2 * m then
    if i % 4 = 0 ∨ i % 4 = 3 then ((m : ℤ), ((i / 2 : ℕ) : ℤ))
    else ((m : ℤ) + 1, ((i / 2 : ℕ) : ℤ))
  else if i = 2 * m then ((m : ℤ) + 1, (m : ℤ))
  else if i = 2 * m + 1 then ((m : ℤ) + 1, (m : ℤ) + 1)
  else if i = 2 * m + 2 then ((m : ℤ), (m : ℤ) + 1)
  else if i = 2 * m + 3 then ((m : ℤ), (m : ℤ))
  else
    let j := i - (2 * m + 4)
    if j % 4 = 0 ∨ j % 4 = 3 then ((m : ℤ) - 1 - ((j / 2 : ℕ) : ℤ), (m : ℤ))
    else ((m : ℤ) - 1 - ((j / 2 : ℕ) : ℤ), (m : ℤ) + 1)

/-- Unified border point function. -/
def extPt (m i : ℕ) : ℤ × ℤ :=
  if m % 2 = 0 then extPtEven m i else extPtOdd m i

/-- The width-2 L-border list of length `4 * m + 4`. -/
def extList (m : ℕ) : List (ℤ × ℤ) := (List.range (4 * m + 4)).map (extPt m)

/-- Base case `n = 2`. -/
def base2 : List (ℤ × ℤ) := [(1, 1), (1, 0), (0, 0), (0, 1)]

/-- Base case `n = 3`. -/
def base3 : List (ℤ × ℤ) :=
  [(2, 2), (1, 2), (1, 1), (2, 1), (2, 0), (1, 0), (0, 0), (0, 1), (0, 2)]

/-- Recursive construction of the maximum-turn Hamiltonian path for `n ≥ 2`. -/
def hamPath : ℕ → List (ℤ × ℤ)
  | 0 => []
  | 1 => [(0, 0)]
  | 2 => base2
  | 3 => base3
  | m + 2 => rotList m (hamPath m) ++ extList m

private lemma extList_length (m : ℕ) : (extList m).length = 4 * m + 4 := by
  simp [extList]

private lemma extList_getD (m i : ℕ) (hi : i < 4 * m + 4) :
    (extList m).getD i 0 = extPt m i := by
  simp [extList, List.getD_eq_getElem?_getD, hi]

private lemma extPtEven_inGrid_outside {m i : ℕ} (hi : i < 4 * m + 4) :
    InGrid (m + 2) (extPtEven m i) ∧
      ((m : ℤ) ≤ (extPtEven m i).1 ∨ (m : ℤ) ≤ (extPtEven m i).2) := by
  unfold extPtEven InGrid
  dsimp only
  split_ifs <;> omega

private lemma extPtOdd_inGrid_outside {m i : ℕ} (hi : i < 4 * m + 4) :
    InGrid (m + 2) (extPtOdd m i) ∧
      ((m : ℤ) ≤ (extPtOdd m i).1 ∨ (m : ℤ) ≤ (extPtOdd m i).2) := by
  unfold extPtOdd InGrid
  dsimp only
  split_ifs <;> omega

private lemma extPt_inGrid_outside {m i : ℕ} (hi : i < 4 * m + 4) :
    InGrid (m + 2) (extPt m i) ∧
      ((m : ℤ) ≤ (extPt m i).1 ∨ (m : ℤ) ≤ (extPt m i).2) := by
  unfold extPt
  split_ifs
  · exact extPtEven_inGrid_outside hi
  · exact extPtOdd_inGrid_outside hi

private lemma extPtEven_inj {m i₁ i₂ : ℕ} (h1 : i₁ < 4 * m + 4) (h2 : i₂ < 4 * m + 4)
    (heq : extPtEven m i₁ = extPtEven m i₂) : i₁ = i₂ := by
  unfold extPtEven at heq
  dsimp only at heq
  split_ifs at heq <;> simp only [Prod.mk.injEq] at heq <;> omega

private lemma extPtOdd_inj {m i₁ i₂ : ℕ} (h1 : i₁ < 4 * m + 4) (h2 : i₂ < 4 * m + 4)
    (heq : extPtOdd m i₁ = extPtOdd m i₂) : i₁ = i₂ := by
  unfold extPtOdd at heq
  dsimp only at heq
  split_ifs at heq <;> simp only [Prod.mk.injEq] at heq <;> omega

private lemma extPt_inj {m i₁ i₂ : ℕ} (h1 : i₁ < 4 * m + 4) (h2 : i₂ < 4 * m + 4)
    (heq : extPt m i₁ = extPt m i₂) : i₁ = i₂ := by
  unfold extPt at heq
  split_ifs at heq
  · exact extPtEven_inj h1 h2 heq
  · exact extPtOdd_inj h1 h2 heq

private lemma extList_nodup (m : ℕ) : (extList m).Nodup := by
  unfold extList
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  intro i₁ h1 i₂ h2 heq
  exact extPt_inj (List.mem_range.mp h1) (List.mem_range.mp h2) heq

private lemma adj_of_dx_dy {a b c d : ℤ}
    (h : (a - c = 1 ∧ b = d) ∨ (c - a = 1 ∧ b = d) ∨
         (a = c ∧ b - d = 1) ∨ (a = c ∧ d - b = 1)) :
    Adj (a, b) (c, d) := by
  unfold Adj; dsimp only
  rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · rw [h1, sub_self]; norm_num
  · have : a - c = -1 := by omega
    rw [this, sub_self]; norm_num
  · rw [h2, sub_self]; norm_num
  · have : b - d = -1 := by omega
    rw [this, sub_self]; norm_num

private lemma extPtEven_adj {m i : ℕ} (hm : 2 ≤ m) (heven : m % 2 = 0) (hi : i + 1 < 4 * m + 4) :
    Adj (extPtEven m i) (extPtEven m (i + 1)) := by
  unfold extPtEven
  dsimp only
  split_ifs <;> apply adj_of_dx_dy <;> omega

private lemma extPtOdd_adj {m i : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1) (hi : i + 1 < 4 * m + 4) :
    Adj (extPtOdd m i) (extPtOdd m (i + 1)) := by
  unfold extPtOdd
  dsimp only
  split_ifs <;> apply adj_of_dx_dy <;> omega

private lemma extPt_adj {m i : ℕ} (hm : 2 ≤ m) (hi : i + 1 < 4 * m + 4) :
    Adj (extPt m i) (extPt m (i + 1)) := by
  unfold extPt
  split_ifs with heven
  · exact extPtEven_adj hm heven hi
  · exact extPtOdd_adj (by omega) (by omega) hi

private lemma extPtEven_turn_iff {m i : ℕ} (hm : 2 ≤ m) (heven : m % 2 = 0)
    (hi : i < 4 * m + 2) :
    (extPtEven m (i + 2) - extPtEven m (i + 1) ≠ extPtEven m (i + 1) - extPtEven m i) ↔
      i ≠ 2 * m + 2 := by
  by_cases h1 : i + 2 < 2 * m + 4
  · unfold extPtEven; dsimp only
    have h2 : i + 1 < 2 * m + 4 := by omega
    have h3 : i < 2 * m + 4 := by omega
    simp only [h1, h2, h3, ite_true]
    split_ifs <;> simp only [Prod.mk_sub_mk, ne_eq, Prod.mk.injEq] <;> omega
  · by_cases h2 : i ≥ 2 * m + 4
    · unfold extPtEven; dsimp only
      have ha : ¬ (i + 2 < 2 * m + 4) := by omega
      have hb : ¬ (i + 1 < 2 * m + 4) := by omega
      have hc : ¬ (i < 2 * m + 4) := by omega
      simp only [ha, hb, hc, ite_false]
      split_ifs <;> simp only [Prod.mk_sub_mk, ne_eq, Prod.mk.injEq] <;> omega
    · have hv2 : extPtEven m (2 * m + 2) = ((m : ℤ) + 1, (m : ℤ) + 1) := by
        unfold extPtEven
        have hlt : 2 * m + 2 < 2 * m + 4 := by omega
        have hmod : ¬ ((2 * m + 2) % 4 = 0 ∨ (2 * m + 2) % 4 = 3) := by omega
        have hdiv : ((2 * m + 2) / 2 : ℕ) = m + 1 := by omega
        simp only [hlt, ite_true, hmod, ite_false, hdiv]
        ext
        · rfl
        · push_cast; ring
      have hv3 : extPtEven m (2 * m + 3) = ((m : ℤ), (m : ℤ) + 1) := by
        unfold extPtEven
        have hlt : 2 * m + 3 < 2 * m + 4 := by omega
        have hmod : (2 * m + 3) % 4 = 3 := by omega
        have hdiv : ((2 * m + 3) / 2 : ℕ) = m + 1 := by omega
        simp only [hlt, ite_true, hmod, or_true, hdiv]
        ext
        · rfl
        · push_cast; ring
      have hv4 : extPtEven m (2 * m + 4) = ((m : ℤ) - 1, (m : ℤ) + 1) := by
        unfold extPtEven; dsimp only
        have hlt : ¬ (2 * m + 4 < 2 * m + 4) := by omega
        simp only [hlt, ite_false, Nat.sub_self, Nat.zero_mod, true_or, ite_true,
          Nat.zero_div, Nat.cast_zero, sub_zero]
      have hv5 : extPtEven m (2 * m + 5) = ((m : ℤ) - 1, (m : ℤ)) := by
        unfold extPtEven; dsimp only
        have hlt : ¬ (2 * m + 5 < 2 * m + 4) := by omega
        have hs : 2 * m + 5 - (2 * m + 4) = 1 := by omega
        simp only [hlt, ite_false, hs]
        norm_num
      have hcase : i = 2 * m + 2 ∨ i = 2 * m + 3 := by omega
      rcases hcase with rfl | rfl
      · have e1 : 2 * m + 2 + 1 = 2 * m + 3 := by omega
        have e2 : 2 * m + 2 + 2 = 2 * m + 4 := by omega
        rw [e1, e2, hv2, hv3, hv4]
        have hlhs : ((m : ℤ) - 1, (m : ℤ) + 1) - ((m : ℤ), (m : ℤ) + 1) =
            ((m : ℤ), (m : ℤ) + 1) - ((m : ℤ) + 1, (m : ℤ) + 1) := by
          ext
          · simp only [Prod.fst_sub]; ring
          · rfl
        exact iff_of_false (not_not.mpr hlhs) (not_not.mpr rfl)
      · have e1 : 2 * m + 3 + 1 = 2 * m + 4 := by omega
        have e2 : 2 * m + 3 + 2 = 2 * m + 5 := by omega
        rw [e1, e2, hv3, hv4, hv5]
        simp only [Prod.mk_sub_mk, ne_eq, Prod.mk.injEq]
        omega

private lemma extPtOdd_turn_iff {m i : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1)
    (hi : i < 4 * m + 2) :
    (extPtOdd m (i + 2) - extPtOdd m (i + 1) ≠ extPtOdd m (i + 1) - extPtOdd m i) ↔
      i ≠ 2 * m - 1 := by
  have hv_m2 : extPtOdd m (2 * m - 2) = ((m : ℤ), (m : ℤ) - 1) := by
    unfold extPtOdd
    have hlt : 2 * m - 2 < 2 * m := by omega
    have hmod : (2 * m - 2) % 4 = 0 := by omega
    have hdiv : ((2 * m - 2) / 2 : ℕ) = m - 1 := by omega
    simp only [hlt, ite_true, hmod, true_or, hdiv]
    ext <;> dsimp only <;> omega
  have hv_m1 : extPtOdd m (2 * m - 1) = ((m : ℤ) + 1, (m : ℤ) - 1) := by
    unfold extPtOdd
    have hlt : 2 * m - 1 < 2 * m := by omega
    have hmod : ¬ ((2 * m - 1) % 4 = 0 ∨ (2 * m - 1) % 4 = 3) := by omega
    have hdiv : ((2 * m - 1) / 2 : ℕ) = m - 1 := by omega
    simp only [hlt, ite_true, hmod, ite_false, hdiv]
    ext <;> dsimp only <;> omega
  have hv_0 : extPtOdd m (2 * m) = ((m : ℤ) + 1, (m : ℤ)) := by
    unfold extPtOdd; simp
  have hv_1 : extPtOdd m (2 * m + 1) = ((m : ℤ) + 1, (m : ℤ) + 1) := by
    unfold extPtOdd
    have h1 : ¬ (2 * m + 1 < 2 * m) := by omega
    have h2 : 2 * m + 1 ≠ 2 * m := by omega
    simp [h1, h2]
  have hv_2 : extPtOdd m (2 * m + 2) = ((m : ℤ), (m : ℤ) + 1) := by
    unfold extPtOdd
    have h1 : ¬ (2 * m + 2 < 2 * m) := by omega
    have h2 : 2 * m + 2 ≠ 2 * m := by omega
    have h3 : 2 * m + 2 ≠ 2 * m + 1 := by omega
    simp [h1, h2, h3]
  have hv_3 : extPtOdd m (2 * m + 3) = ((m : ℤ), (m : ℤ)) := by
    unfold extPtOdd
    have h1 : ¬ (2 * m + 3 < 2 * m) := by omega
    have h2 : 2 * m + 3 ≠ 2 * m := by omega
    have h3 : 2 * m + 3 ≠ 2 * m + 1 := by omega
    have h4 : 2 * m + 3 ≠ 2 * m + 2 := by omega
    simp [h1, h2, h3, h4]
  have hv_4 : extPtOdd m (2 * m + 4) = ((m : ℤ) - 1, (m : ℤ)) := by
    unfold extPtOdd; dsimp only
    have h1 : ¬ (2 * m + 4 < 2 * m) := by omega
    have h2 : 2 * m + 4 ≠ 2 * m := by omega
    have h3 : 2 * m + 4 ≠ 2 * m + 1 := by omega
    have h4 : 2 * m + 4 ≠ 2 * m + 2 := by omega
    have h5 : 2 * m + 4 ≠ 2 * m + 3 := by omega
    simp [h1, h2, h3, h4, h5]
  have hv_5 : extPtOdd m (2 * m + 5) = ((m : ℤ) - 1, (m : ℤ) + 1) := by
    unfold extPtOdd; dsimp only
    have h1 : ¬ (2 * m + 5 < 2 * m) := by omega
    have h2 : 2 * m + 5 ≠ 2 * m := by omega
    have h3 : 2 * m + 5 ≠ 2 * m + 1 := by omega
    have h4 : 2 * m + 5 ≠ 2 * m + 2 := by omega
    have h5 : 2 * m + 5 ≠ 2 * m + 3 := by omega
    have hs : 2 * m + 5 - (2 * m + 4) = 1 := by omega
    simp [h1, h2, h3, h4, h5, hs]
  by_cases h1 : i + 2 < 2 * m
  · unfold extPtOdd; dsimp only
    have h2 : i + 1 < 2 * m := by omega
    have h3 : i < 2 * m := by omega
    simp only [h1, h2, h3, ite_true]
    split_ifs <;> simp only [Prod.mk_sub_mk, ne_eq, Prod.mk.injEq] <;> omega
  · by_cases h2 : i ≥ 2 * m + 4
    · unfold extPtOdd; dsimp only
      have hne : ∀ k : ℕ, 2 * m + 4 ≤ k →
          ¬ (k < 2 * m) ∧ k ≠ 2 * m ∧ k ≠ 2 * m + 1 ∧ k ≠ 2 * m + 2 ∧ k ≠ 2 * m + 3 := by
        intro k hk; omega
      have c0 := hne i h2
      have c1 := hne (i + 1) (by omega)
      have c2 := hne (i + 2) (by omega)
      simp only [c0.1, c0.2.1, c0.2.2.1, c0.2.2.2.1, c0.2.2.2.2,
                 c1.1, c1.2.1, c1.2.2.1, c1.2.2.2.1, c1.2.2.2.2,
                 c2.1, c2.2.1, c2.2.2.1, c2.2.2.2.1, c2.2.2.2.2, ite_false]
      split_ifs <;> simp only [Prod.mk_sub_mk, ne_eq, Prod.mk.injEq] <;> omega
    · have hcase : i = 2 * m - 2 ∨ i = 2 * m - 1 ∨ i = 2 * m ∨
                   i = 2 * m + 1 ∨ i = 2 * m + 2 ∨ i = 2 * m + 3 := by omega
      rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl
      · have e1 : 2 * m - 2 + 1 = 2 * m - 1 := by omega
        have e2 : 2 * m - 2 + 2 = 2 * m := by omega
        rw [e1, e2, hv_m2, hv_m1, hv_0]; simp only [Prod.mk_sub_mk, ne_eq, Prod.mk.injEq]; omega
      · have e1 : 2 * m - 1 + 1 = 2 * m := by omega
        have e2 : 2 * m - 1 + 2 = 2 * m + 1 := by omega
        rw [e1, e2, hv_m1, hv_0, hv_1]
        have hlhs : ((m : ℤ) + 1, (m : ℤ) + 1) - ((m : ℤ) + 1, (m : ℤ)) =
            ((m : ℤ) + 1, (m : ℤ)) - ((m : ℤ) + 1, (m : ℤ) - 1) := by
          ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring
        exact iff_of_false (not_not.mpr hlhs) (not_not.mpr rfl)
      · rw [hv_0, hv_1, hv_2]; simp only [Prod.mk_sub_mk, ne_eq, Prod.mk.injEq]; omega
      · rw [hv_1, hv_2, hv_3]; simp only [Prod.mk_sub_mk, ne_eq, Prod.mk.injEq]; omega
      · rw [hv_2, hv_3, hv_4]; simp only [Prod.mk_sub_mk, ne_eq, Prod.mk.injEq]; omega
      · rw [hv_3, hv_4, hv_5]; simp only [Prod.mk_sub_mk, ne_eq, Prod.mk.injEq]; omega

private lemma extList_turns {m : ℕ} (hm : 2 ≤ m) : turns (extList m) = 4 * m + 1 := by
  unfold turns
  rw [extList_length]
  have hsub : 4 * m + 4 - 2 = 4 * m + 2 := by omega
  rw [hsub]
  by_cases heven : m % 2 = 0
  · have hfilt : (Finset.range (4 * m + 2)).filter
        (fun i => (extList m).getD (i + 2) 0 - (extList m).getD (i + 1) 0 ≠
                  (extList m).getD (i + 1) 0 - (extList m).getD i 0) =
        (Finset.range (4 * m + 2)).erase (2 * m + 2) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
      constructor
      · rintro ⟨hi, ht⟩
        rw [extList_getD m (i + 2) (by omega), extList_getD m (i + 1) (by omega),
            extList_getD m i (by omega)] at ht
        simp only [extPt, heven, ite_true] at ht
        exact ⟨(extPtEven_turn_iff hm heven hi).mp ht, hi⟩
      · rintro ⟨hne, hi⟩
        refine ⟨hi, ?_⟩
        rw [extList_getD m (i + 2) (by omega), extList_getD m (i + 1) (by omega),
            extList_getD m i (by omega)]
        simp only [extPt, heven, ite_true]
        exact (extPtEven_turn_iff hm heven hi).mpr hne
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
    omega
  · have hodd : m % 2 = 1 := by omega
    have hm3 : 3 ≤ m := by omega
    have hfilt : (Finset.range (4 * m + 2)).filter
        (fun i => (extList m).getD (i + 2) 0 - (extList m).getD (i + 1) 0 ≠
                  (extList m).getD (i + 1) 0 - (extList m).getD i 0) =
        (Finset.range (4 * m + 2)).erase (2 * m - 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
      constructor
      · rintro ⟨hi, ht⟩
        rw [extList_getD m (i + 2) (by omega), extList_getD m (i + 1) (by omega),
            extList_getD m i (by omega)] at ht
        simp only [extPt, heven, ite_false] at ht
        exact ⟨(extPtOdd_turn_iff hm3 hodd hi).mp ht, hi⟩
      · rintro ⟨hne, hi⟩
        refine ⟨hi, ?_⟩
        rw [extList_getD m (i + 2) (by omega), extList_getD m (i + 1) (by omega),
            extList_getD m i (by omega)]
        simp only [extPt, heven, ite_false]
        exact (extPtOdd_turn_iff hm3 hodd hi).mpr hne
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
    omega

private lemma extPt_start0 {m : ℕ} (hm : 2 ≤ m) : extPt m 0 = ((m : ℤ), 0) := by
  unfold extPt extPtEven extPtOdd
  have h1 : 0 < 2 * m + 4 := by omega
  have h2 : 0 < 2 * m := by omega
  by_cases he : m % 2 = 0 <;> simp [he, h1, h2]

private lemma extPt_start1 {m : ℕ} (hm : 2 ≤ m) : extPt m 1 = ((m : ℤ) + 1, 0) := by
  unfold extPt extPtEven extPtOdd
  have h1 : 1 < 2 * m + 4 := by omega
  have h2 : 1 < 2 * m := by omega
  by_cases he : m % 2 = 0 <;> simp [he, h1, h2]

private lemma extPt_end2 {m : ℕ} (hm : 2 ≤ m) :
    extPt m (4 * m + 2) = (0, (m : ℤ)) := by
  unfold extPt extPtEven extPtOdd
  dsimp only
  have h1 : ¬ (4 * m + 2 < 2 * m + 4) := by omega
  have h2 : ¬ (4 * m + 2 < 2 * m) := by omega
  have h3 : 4 * m + 2 ≠ 2 * m := by omega
  have h4 : 4 * m + 2 ≠ 2 * m + 1 := by omega
  have h5 : 4 * m + 2 ≠ 2 * m + 2 := by omega
  have h6 : 4 * m + 2 ≠ 2 * m + 3 := by omega
  have hj : 4 * m + 2 - (2 * m + 4) = 2 * m - 2 := by omega
  have hdiv : ((2 * m - 2) / 2 : ℕ) = m - 1 := by omega
  by_cases he : m % 2 = 0
  · have hmod : ¬ ((2 * m - 2) % 4 = 0 ∨ (2 * m - 2) % 4 = 3) := by omega
    simp only [he, ite_true, h1, ite_false, hj, hmod, hdiv]
    ext <;> dsimp only <;> omega
  · have hmod : (2 * m - 2) % 4 = 0 := by omega
    simp only [he, ite_false, h2, h3, h4, h5, h6, hj, hmod, true_or, ite_true, hdiv]
    ext <;> dsimp only <;> omega

private lemma extPt_end1 {m : ℕ} (hm : 2 ≤ m) :
    extPt m (4 * m + 3) = (0, (m : ℤ) + 1) := by
  unfold extPt extPtEven extPtOdd
  dsimp only
  have h1 : ¬ (4 * m + 3 < 2 * m + 4) := by omega
  have h2 : ¬ (4 * m + 3 < 2 * m) := by omega
  have h3 : 4 * m + 3 ≠ 2 * m := by omega
  have h4 : 4 * m + 3 ≠ 2 * m + 1 := by omega
  have h5 : 4 * m + 3 ≠ 2 * m + 2 := by omega
  have h6 : 4 * m + 3 ≠ 2 * m + 3 := by omega
  have hj : 4 * m + 3 - (2 * m + 4) = 2 * m - 1 := by omega
  have hdiv : ((2 * m - 1) / 2 : ℕ) = m - 1 := by omega
  by_cases he : m % 2 = 0
  · have hmod : (2 * m - 1) % 4 = 3 := by omega
    simp only [he, ite_true, h1, ite_false, hj, hmod, or_true, hdiv]
    ext <;> dsimp only <;> omega
  · have hmod : ¬ ((2 * m - 1) % 4 = 0 ∨ (2 * m - 1) % 4 = 3) := by omega
    simp only [he, ite_false, h2, h3, h4, h5, h6, hj, hmod, hdiv]
    ext <;> dsimp only <;> omega

private lemma chain_iff_getD (l : List (ℤ × ℤ)) :
    List.IsChain Adj l ↔ ∀ i : ℕ, i + 1 < l.length → Adj (l.getD i 0) (l.getD (i + 1) 0) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b rest =>
      rw [List.isChain_cons_cons, ih]
      constructor
      · rintro ⟨hab, hrest⟩ i hi
        cases i with
        | zero => simpa using hab
        | succ j => exact hrest j (by simpa using hi)
      · intro h
        refine ⟨by simpa using h 0 (by simp), fun j hj => ?_⟩
        exact h (j + 1) (by simpa using hj)

private lemma rotPt_inj (m : ℕ) : Function.Injective (rotPt m) := by
  intro u v h
  unfold rotPt at h
  simp only [Prod.mk.injEq] at h
  ext <;> omega

private lemma rotPt_adj (m : ℕ) (u v : ℤ × ℤ) : Adj (rotPt m u) (rotPt m v) ↔ Adj u v := by
  unfold Adj rotPt
  dsimp only
  have h1 : (m : ℤ) - 1 - u.1 - ((m : ℤ) - 1 - v.1) = -(u.1 - v.1) := by ring
  have h2 : (m : ℤ) - 1 - u.2 - ((m : ℤ) - 1 - v.2) = -(u.2 - v.2) := by ring
  rw [h1, h2, abs_neg, abs_neg]

private lemma rotPt_inGrid {m : ℕ} {v : ℤ × ℤ} (hv : InGrid m v) : InGrid m (rotPt m v) := by
  unfold InGrid rotPt at *
  dsimp only
  omega

private lemma rotList_getD (m : ℕ) (l : List (ℤ × ℤ)) (i : ℕ) (hi : i < l.length) :
    (rotList m l).getD i 0 = rotPt m (l.getD i 0) := by
  simp [rotList, List.getD_eq_getElem?_getD, hi]

private lemma rotList_turns (m : ℕ) (l : List (ℤ × ℤ)) : turns (rotList m l) = turns l := by
  unfold turns
  have hlen : (rotList m l).length = l.length := by simp [rotList]
  rw [hlen]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun hi => ?_
  rw [rotList_getD m l (i + 2) (by omega), rotList_getD m l (i + 1) (by omega),
      rotList_getD m l i (by omega)]
  unfold rotPt
  simp only [Prod.mk_sub_mk, ne_eq, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
  constructor <;> intro h h' <;> apply h <;> constructor <;> omega

private lemma getD_append_left (l₁ l₂ : List (ℤ × ℤ)) (i : ℕ) (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i 0 = l₁.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getD_append_right (l₁ l₂ : List (ℤ × ℤ)) (i : ℕ) (hi : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i 0 = l₂.getD (i - l₁.length) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private lemma turns_append {l₁ l₂ : List (ℤ × ℤ)}
    (h1 : 2 ≤ l₁.length) (h2 : 2 ≤ l₂.length)
    (hglue1 : l₂.getD 0 0 - l₁.getD (l₁.length - 1) 0 ≠
              l₁.getD (l₁.length - 1) 0 - l₁.getD (l₁.length - 2) 0)
    (hglue2 : l₂.getD 1 0 - l₂.getD 0 0 =
              l₂.getD 0 0 - l₁.getD (l₁.length - 1) 0) :
    turns (l₁ ++ l₂) = turns l₁ + 1 + turns l₂ := by
  classical
  let a := l₁.length
  let b := l₂.length
  let P : ℕ → Prop := fun i =>
    (l₁ ++ l₂).getD (i + 2) 0 - (l₁ ++ l₂).getD (i + 1) 0 ≠
      (l₁ ++ l₂).getD (i + 1) 0 - (l₁ ++ l₂).getD i 0
  let P1 : ℕ → Prop := fun i =>
    l₁.getD (i + 2) 0 - l₁.getD (i + 1) 0 ≠ l₁.getD (i + 1) 0 - l₁.getD i 0
  let P2 : ℕ → Prop := fun i =>
    l₂.getD (i + 2) 0 - l₂.getD (i + 1) 0 ≠ l₂.getD (i + 1) 0 - l₂.getD i 0
  let S := (Finset.range ((l₁ ++ l₂).length - 2)).filter P
  let S1 := (Finset.range (a - 2)).filter P1
  let S2 := ((Finset.range (b - 2)).filter P2).map ⟨(· + a), add_left_injective a⟩
  have hS : S = S1 ∪ {a - 2} ∪ S2 := by
    ext i
    simp only [S, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
      Finset.mem_singleton, Finset.mem_map, Function.Embedding.coeFn_mk, List.length_append]
    constructor
    · rintro ⟨hi, hpi⟩
      by_cases hlt : i < a - 2
      · left; left; refine ⟨hlt, ?_⟩
        dsimp only [P] at hpi
        rw [getD_append_left l₁ l₂ (i + 2) (by omega),
            getD_append_left l₁ l₂ (i + 1) (by omega),
            getD_append_left l₁ l₂ i (by omega)] at hpi
        exact hpi
      · by_cases heq1 : i = a - 2
        · left; right; exact heq1
        · by_cases heq2 : i = a - 1
          · exfalso
            dsimp only [P] at hpi
            subst heq2
            have ha1 : a - 1 + 2 = a + 1 := by omega
            have ha2 : a - 1 + 1 = a := by omega
            rw [ha1, ha2, getD_append_right l₁ l₂ (a + 1) (by omega),
                getD_append_right l₁ l₂ a (by omega),
                getD_append_left l₁ l₂ (a - 1) (by omega)] at hpi
            have hsub1 : a + 1 - a = 1 := by omega
            have hsub0 : a - a = 0 := by omega
            change l₂.getD (a + 1 - a) 0 - l₂.getD (a - a) 0 ≠
              l₂.getD (a - a) 0 - l₁.getD (a - 1) 0 at hpi
            rw [hsub1, hsub0] at hpi
            exact hpi hglue2
          · right
            refine ⟨i - a, ⟨by omega, ?_⟩, by omega⟩
            dsimp only [P] at hpi
            rw [getD_append_right l₁ l₂ (i + 2) (by omega),
                getD_append_right l₁ l₂ (i + 1) (by omega),
                getD_append_right l₁ l₂ i (by omega)] at hpi
            have h1' : i + 2 - a = (i - a) + 2 := by omega
            have h2' : i + 1 - a = (i - a) + 1 := by omega
            rw [h1', h2'] at hpi
            exact hpi
    · rintro ((⟨hi, hpi⟩ | rfl) | ⟨j, ⟨hj, hpj⟩, rfl⟩)
      · refine ⟨by omega, ?_⟩
        dsimp only [P]
        rw [getD_append_left l₁ l₂ (i + 2) (by omega),
            getD_append_left l₁ l₂ (i + 1) (by omega),
            getD_append_left l₁ l₂ i (by omega)]
        exact hpi
      · refine ⟨by omega, ?_⟩
        dsimp only [P]
        have ha1 : a - 2 + 2 = a := by omega
        have ha2 : a - 2 + 1 = a - 1 := by omega
        rw [ha1, ha2, getD_append_right l₁ l₂ a (by omega),
            getD_append_left l₁ l₂ (a - 1) (by omega),
            getD_append_left l₁ l₂ (a - 2) (by omega)]
        have hsub0 : a - a = 0 := by omega
        change l₂.getD (a - a) 0 - l₁.getD (a - 1) 0 ≠
          l₁.getD (a - 1) 0 - l₁.getD (a - 2) 0
        rw [hsub0]
        exact hglue1
      · refine ⟨by omega, ?_⟩
        dsimp only [P]
        rw [getD_append_right l₁ l₂ (j + a + 2) (by omega),
            getD_append_right l₁ l₂ (j + a + 1) (by omega),
            getD_append_right l₁ l₂ (j + a) (by omega)]
        have h1' : j + a + 2 - a = j + 2 := by omega
        have h2' : j + a + 1 - a = j + 1 := by omega
        have h3' : j + a - a = j := by omega
        rw [h1', h2', h3']
        exact hpj
  have hd1 : Disjoint S1 {a - 2} := by
    rw [Finset.disjoint_singleton_right]
    simp [S1]
  have hd2 : Disjoint (S1 ∪ {a - 2}) S2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
      Finset.mem_singleton, Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
    rcases hx2 with ⟨j, _, rfl⟩
    rcases hx1 with ⟨h, _⟩ | h <;> omega
  have hcard : S.card = S1.card + 1 + S2.card := by
    rw [hS, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        Finset.card_singleton]
  have hS2 : S2.card = turns l₂ := by
    simp [S2, turns, P2, b]
  simpa [S, S1, turns, P, P1, a, hS2] using hcard

private lemma f_step (m : ℕ) (hm : 2 ≤ m) : f (m + 2) = f m + 4 * m + 2 := by
  unfold f
  have hev : Even (m + 2) ↔ Even m := by
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
    · rintro ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
  have hsq : (m + 2) ^ 2 = m ^ 2 + 4 * m + 4 := by ring
  have hle : m + 1 ≤ m ^ 2 := by nlinarith
  by_cases h : Even m
  · rw [if_pos (hev.mpr h), if_pos h]
    omega
  · rw [if_neg (fun h' => h (hev.mp h')), if_neg h]
    omega

private lemma hamPath_spec : ∀ n : ℕ, 2 ≤ n →
    IsHamPath n (hamPath n) ∧
    turns (hamPath n) = f n ∧
    (hamPath n).getD (n ^ 2 - 2) 0 = (0, (n : ℤ) - 2) ∧
    (hamPath n).getD (n ^ 2 - 1) 0 = (0, (n : ℤ) - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    match n with
    | 0 | 1 => omega
    | 2 =>
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · decide
      · decide
      · intro v hv
        simp only [hamPath, base2, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> unfold InGrid <;> omega
      · change List.IsChain Adj (hamPath 2)
        rw [chain_iff_getD]
        intro i hi
        simp only [hamPath, base2, List.length_cons, List.length_nil] at hi
        have hi' : i < 3 := by omega
        interval_cases i <;> simp [hamPath, base2, Adj]
      · decide
      · decide
      · decide
    | 3 =>
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · decide
      · decide
      · intro v hv
        simp only [hamPath, base3, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          unfold InGrid <;> omega
      · change List.IsChain Adj (hamPath 3)
        rw [chain_iff_getD]
        intro i hi
        simp only [hamPath, base3, List.length_cons, List.length_nil] at hi
        have hi' : i < 8 := by omega
        interval_cases i <;> simp [hamPath, base3, Adj]
      · decide
      · decide
      · decide
    | m + 4 =>
      let k := m + 2
      have hk : 2 ≤ k := by omega
      have ⟨hham, hturns, hend2, hend1⟩ := ih k (by omega) hk
      rcases hham with ⟨hnodup, hlen, hgrid, hchain⟩
      change IsHamPath (k + 2) (rotList k (hamPath k) ++ extList k) ∧
        turns (rotList k (hamPath k) ++ extList k) = f (k + 2) ∧
        (rotList k (hamPath k) ++ extList k).getD ((k + 2) ^ 2 - 2) 0 = (0, ((k + 2 : ℕ) : ℤ) - 2) ∧
        (rotList k (hamPath k) ++ extList k).getD ((k + 2) ^ 2 - 1) 0 = (0, ((k + 2 : ℕ) : ℤ) - 1)
      have hrot_len : (rotList k (hamPath k)).length = k ^ 2 := by
        simp [rotList, hlen]
      have hk2 : 4 ≤ k ^ 2 := by nlinarith
      have hsq : (k + 2) ^ 2 = k ^ 2 + 4 * k + 4 := by ring
      have htot_len : (rotList k (hamPath k) ++ extList k).length = (k + 2) ^ 2 := by
        rw [List.length_append, hrot_len, extList_length]
        omega
      have hrot_end2 : (rotList k (hamPath k)).getD (k ^ 2 - 2) 0 = ((k : ℤ) - 1, 1) := by
        rw [rotList_getD k (hamPath k) (k ^ 2 - 2) (by omega), hend2]
        unfold rotPt; simp only [Prod.mk.injEq]; omega
      have hrot_end1 : (rotList k (hamPath k)).getD (k ^ 2 - 1) 0 = ((k : ℤ) - 1, 0) := by
        rw [rotList_getD k (hamPath k) (k ^ 2 - 1) (by omega), hend1]
        unfold rotPt; simp only [Prod.mk.injEq]; omega
      have hext0 : (extList k).getD 0 0 = ((k : ℤ), 0) := by
        rw [extList_getD k 0 (by omega), extPt_start0 hk]
      have hext1 : (extList k).getD 1 0 = ((k : ℤ) + 1, 0) := by
        rw [extList_getD k 1 (by omega), extPt_start1 hk]
      refine ⟨⟨?_, htot_len, ?_, ?_⟩, ?_, ?_, ?_⟩
      · -- Nodup
        rw [List.nodup_append]
        refine ⟨hnodup.map (rotPt_inj k), extList_nodup k, ?_⟩
        intro u hu v hv huv
        subst huv
        rcases List.mem_map.mp hu with ⟨u0, hu0, rfl⟩
        have hgi : InGrid k (rotPt k u0) := rotPt_inGrid (hgrid u0 hu0)
        rcases List.mem_map.mp hv with ⟨i, hi, heq⟩
        have hgo := (extPt_inGrid_outside (List.mem_range.mp hi)).2
        rw [heq] at hgo
        unfold InGrid at hgi
        omega
      · -- InGrid (k + 2)
        intro v hv
        rcases List.mem_append.mp hv with hv1 | hv2
        · rcases List.mem_map.mp hv1 with ⟨u0, hu0, rfl⟩
          have hgi := rotPt_inGrid (hgrid u0 hu0)
          unfold InGrid at hgi ⊢
          omega
        · rcases List.mem_map.mp hv2 with ⟨i, hi, rfl⟩
          exact (extPt_inGrid_outside (List.mem_range.mp hi)).1
      · -- Chain'
        change List.IsChain Adj (rotList k (hamPath k) ++ extList k)
        rw [chain_iff_getD]
        intro i hi
        rw [List.length_append, hrot_len, extList_length] at hi
        by_cases hlt : i + 1 < k ^ 2
        · rw [getD_append_left _ _ i (by omega), getD_append_left _ _ (i + 1) (by omega),
              rotList_getD k _ i (by omega), rotList_getD k _ (i + 1) (by omega), rotPt_adj]
          exact (chain_iff_getD (hamPath k)).mp hchain i (by omega)
        · by_cases heq : i = k ^ 2 - 1
          · subst heq
            have hs : k ^ 2 - 1 + 1 = k ^ 2 := by omega
            rw [getD_append_left _ _ (k ^ 2 - 1) (by omega), hs,
                getD_append_right _ _ (k ^ 2) (by omega), hrot_len, Nat.sub_self,
                hrot_end1, hext0]
            apply adj_of_dx_dy
            omega
          · rw [getD_append_right _ _ i (by omega), getD_append_right _ _ (i + 1) (by omega),
                hrot_len, extList_getD k (i - k ^ 2) (by omega),
                extList_getD k (i + 1 - k ^ 2) (by omega)]
            have hidx : i + 1 - k ^ 2 = (i - k ^ 2) + 1 := by omega
            rw [hidx]
            exact extPt_adj hk (by omega)
      · -- turns
        have hglue1 : (extList k).getD 0 0 - (rotList k (hamPath k)).getD
              ((rotList k (hamPath k)).length - 1) 0 ≠
            (rotList k (hamPath k)).getD ((rotList k (hamPath k)).length - 1) 0 -
              (rotList k (hamPath k)).getD ((rotList k (hamPath k)).length - 2) 0 := by
          rw [hrot_len, hrot_end1, hrot_end2, hext0]
          simp only [Prod.mk_sub_mk, ne_eq, Prod.mk.injEq]
          omega
        have hglue2 : (extList k).getD 1 0 - (extList k).getD 0 0 =
            (extList k).getD 0 0 - (rotList k (hamPath k)).getD
              ((rotList k (hamPath k)).length - 1) 0 := by
          rw [hrot_len, hrot_end1, hext0, hext1]
          ext
          · simp only [Prod.fst_sub]; ring
          · rfl
        rw [turns_append (by rw [hrot_len]; omega) (by rw [extList_length]; omega) hglue1 hglue2,
            rotList_turns, hturns, extList_turns hk, f_step k hk]
        omega
      · -- second-to-last element
        have hidx : (k + 2) ^ 2 - 2 = k ^ 2 + (4 * k + 2) := by omega
        rw [hidx, getD_append_right _ _ (k ^ 2 + (4 * k + 2)) (by rw [hrot_len]; omega), hrot_len,
            Nat.add_sub_cancel_left, extList_getD k (4 * k + 2) (by omega), extPt_end2 hk]
        ext
        · rfl
        · push_cast; ring
      · -- last element
        have hidx : (k + 2) ^ 2 - 1 = k ^ 2 + (4 * k + 3) := by omega
        rw [hidx, getD_append_right _ _ (k ^ 2 + (4 * k + 3)) (by rw [hrot_len]; omega), hrot_len,
            Nat.add_sub_cancel_left, extList_getD k (4 * k + 3) (by omega), extPt_end1 hk]
        ext
        · rfl
        · push_cast; ring

end OMA.P_mo_72699_R1_H1

theorem OMA.solution : OMA.R_mo_72699_R1.H1 := by
  intro n hn
  have ⟨hham, hturns, _, _⟩ := OMA.P_mo_72699_R1_H1.hamPath_spec n hn
  exact ⟨OMA.P_mo_72699_R1_H1.hamPath n, hham, hturns⟩
