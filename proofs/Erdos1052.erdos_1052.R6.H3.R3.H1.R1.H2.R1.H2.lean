import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R1_H2_R1

/-! A uniform gap below two for products of a bounded number of factors. -/

open scoped BigOperators

private lemma extend_gap (n u v c : ℕ) (hn : 2 * c + 1 ≤ n)
    (hlt : (1 + n) * u < 2 * (n * v))
    (hg : u < 2 * v → u ≤ c * (2 * v - u)) :
    (1 + n) * u ≤ (2 * c) * (2 * (n * v) - (1 + n) * u) := by
  have huv : u < 2 * v := by
    by_contra! h
    have hh := Nat.mul_le_mul_left n h
    nlinarith
  let d := 2 * v - u
  let e := 2 * (n * v) - (1 + n) * u
  have hd : d + u = 2 * v := Nat.sub_add_cancel huv.le
  have he : e + (1 + n) * u = 2 * (n * v) := Nat.sub_add_cancel hlt.le
  have hde : (1 + n) * d ≤ 2 * e := by
    have hm := Nat.mul_le_mul_right d hn
    have hid := congrArg (n * ·) hd
    nlinarith only [hm, hid, he, hg huv]
  calc
    (1 + n) * u ≤ (1 + n) * (c * d) := Nat.mul_le_mul_left _ (hg huv)
    _ = c * ((1 + n) * d) := by ring
    _ ≤ c * (2 * e) := Nat.mul_le_mul_left _ hde
    _ = _ := by change c * (2 * e) = (2 * c) * e; ring

private lemma bounded_gap {α : Type*} (k : ℕ) :
    ∃ c : ℕ, ∀ (s : Finset α) (x : α → ℕ), s.card ≤ k →
      let u := ∏ i ∈ s, (1 + x i)
      let v := ∏ i ∈ s, x i
      u < 2 * v → u ≤ c * (2 * v - u) := by
  classical
  induction k with
  | zero =>
    refine ⟨1, fun s x hs => ?_⟩
    have : s = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [this]
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    let b := (2 * c + 1) ^ (k + 1)
    refine ⟨max (2 * c) b, ?_⟩
    intro s x hs
    dsimp only
    intro hlt
    by_cases large : ∃ i ∈ s, 2 * c + 1 ≤ x i
    · obtain ⟨i, hi, hi'⟩ := large
      have hn : (s.erase i).card ≤ k := by
        rw [Finset.card_erase_of_mem hi]
        omega
      have hu := Finset.mul_prod_erase s (fun j => 1 + x j) hi
      have hv := Finset.mul_prod_erase s x hi
      rw [← hu, ← hv] at hlt ⊢
      exact (extend_gap _ _ _ _ hi' hlt (hc _ x hn)).trans
        (Nat.mul_le_mul_right _ (le_max_left _ _))
    · push Not at large
      have hb : (∏ i ∈ s, (1 + x i)) ≤ b := calc
        _ ≤ ∏ _i ∈ s, (2 * c + 1) := Finset.prod_le_prod' fun i hi => by
          have := large i hi
          omega
        _ = (2 * c + 1) ^ s.card := Finset.prod_const _
        _ ≤ b := Nat.pow_le_pow_right (by omega) hs
      exact (hb.trans (le_max_right _ _)).trans
        (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hlt))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R1_H2_R1.H2 := by
  intro K
  obtain ⟨c, hc⟩ := bounded_gap (α := Option ℕ) (K + 1)
  refine ⟨c, ?_⟩
  intro S x y hs
  have h := hc S.insertNone (fun i => i.elim y x) (by simpa using hs)
  simpa [Finset.prod_insertNone] using h
