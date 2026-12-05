import OMAStatements.S_mo_296623
import Mathlib

open OMA.S_mo_296623 in
theorem OMA.rankKS_nonneg (a b : ℕ) (π : Equiv.Perm (Fin (a+b))) : 0 ≤ rankKS a b π := by
  unfold rankKS
  rw [Finset.le_sup'_iff]
  exact ⟨0, Finset.mem_univ _, abs_nonneg _⟩

theorem OMA.abs_sub_le_one_aux (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    |p - q| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith

open OMA.S_mo_296623 in
theorem OMA.rankKS_le_one (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (π : Equiv.Perm (Fin (a+b))) :
    rankKS a b π ≤ 1 := by
  unfold rankKS
  apply Finset.sup'_le
  intro k _
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have h1 : ((Finset.univ.filter fun i : Fin a => (π (i.castAdd b)).val < k.val).card : ℝ) ≤ a := by
    have h := Finset.card_filter_le (Finset.univ : Finset (Fin a))
      (fun i : Fin a => (π (i.castAdd b)).val < k.val)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  have h2 : ((Finset.univ.filter fun j : Fin b => (π (j.natAdd a)).val < k.val).card : ℝ) ≤ b := by
    have h := Finset.card_filter_le (Finset.univ : Finset (Fin b))
      (fun j : Fin b => (π (j.natAdd a)).val < k.val)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  apply OMA.abs_sub_le_one_aux
  · exact div_nonneg (Nat.cast_nonneg _) ha'.le
  · exact (div_le_one ha').2 h1
  · exact div_nonneg (Nat.cast_nonneg _) hb'.le
  · exact (div_le_one hb').2 h2

open OMA.S_mo_296623 in
theorem OMA.maxKS_le_iff (a b n : ℕ) (ω : Fin n → Equiv.Perm (Fin (a+b))) (x : ℝ) :
    maxKS a b n ω ≤ x ↔ 0 ≤ x ∧ ∀ i : Fin n, rankKS a b (ω i) ≤ x := by
  unfold maxKS
  rw [Finset.sup'_le_iff]
  constructor
  · intro h
    refine ⟨?_, fun i => ?_⟩
    · have h' := h (Fin.last n) (Finset.mem_univ _)
      simpa using h'
    · have h' := h i.castSucc (Finset.mem_univ _)
      simpa using h'
  · rintro ⟨h0, h⟩ i _
    split_ifs with hi
    · exact h _
    · exact h0

open OMA.S_mo_296623 in
theorem OMA.one_le_rankKS_one (a b : ℕ) (ha : 0 < a) : 1 ≤ rankKS a b 1 := by
  unfold rankKS
  rw [Finset.le_sup'_iff]
  refine ⟨⟨a, by omega⟩, Finset.mem_univ _, ?_⟩
  have h1 : (Finset.univ.filter fun i : Fin a =>
      ((1 : Equiv.Perm (Fin (a+b))) (i.castAdd b)).val < a) = Finset.univ := by
    ext i; simp
  have h2 : (Finset.univ.filter fun j : Fin b =>
      ((1 : Equiv.Perm (Fin (a+b))) (j.natAdd a)).val < a) = ∅ := by
    ext j; simp
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  show 1 ≤ |((Finset.univ.filter fun i : Fin a =>
      ((1 : Equiv.Perm (Fin (a+b))) (i.castAdd b)).val < a).card : ℝ) / a -
    ((Finset.univ.filter fun j : Fin b =>
      ((1 : Equiv.Perm (Fin (a+b))) (j.natAdd a)).val < a).card : ℝ) / b|
  rw [h1, h2]
  simp [ha']

theorem OMA.tendsto_aux (f : ℕ → ℝ) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    (h : ∀ n : ℕ, 0 < n → f n = ρ ^ n) : Filter.Tendsto f Filter.atTop (nhds 0) := by
  refine (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  exact (h n hn).symm

theorem OMA.solution : type_of% @OMA.S_mo_296623.main := by
  intro a b ha hb
  have hN : (0:ℝ) < Fintype.card (Equiv.Perm (Fin (a+b))) := by
    exact_mod_cast Fintype.card_pos
  refine (and_iff_left_of_imp ?_).mpr ?_
  · intro part1 x
    split_ifs with hx1
    · have hid : (1 : Equiv.Perm (Fin (a+b))) ∉ (Finset.univ.filter
          fun π : Equiv.Perm (Fin (a+b)) => OMA.S_mo_296623.rankKS a b π ≤ x) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        exact lt_of_lt_of_le hx1 (OMA.one_le_rankKS_one a b ha)
      have hlt : (Finset.univ.filter
          fun π : Equiv.Perm (Fin (a+b)) => OMA.S_mo_296623.rankKS a b π ≤ x).card <
          Fintype.card (Equiv.Perm (Fin (a+b))) := by
        rw [← Finset.card_univ]
        exact Finset.card_lt_card
          (Finset.ssubset_univ_iff.2 (fun h => hid (by rw [h]; exact Finset.mem_univ _)))
      refine OMA.tendsto_aux _ _ ?_ ?_ (fun n hn => part1 n hn x)
      · exact div_nonneg (Nat.cast_nonneg _) hN.le
      · rw [div_lt_one hN]
        exact_mod_cast hlt
    · have hx1 : 1 ≤ x := not_lt.1 hx1
      refine tendsto_const_nhds.congr (fun n => ?_)
      have hall : (Finset.univ.filter fun ω : Fin n → Equiv.Perm (Fin (a+b)) =>
          OMA.S_mo_296623.maxKS a b n ω ≤ x) = Finset.univ := by
        apply Finset.filter_true_of_mem
        intro ω _
        exact (OMA.maxKS_le_iff a b n ω x).2
          ⟨by linarith, fun i => le_trans (OMA.rankKS_le_one a b ha hb _) hx1⟩
      rw [hall, Finset.card_univ]
      exact (div_self (by exact_mod_cast Fintype.card_ne_zero)).symm
  · intro n hn x
    by_cases hx : 0 ≤ x
    · have hfilt : (Finset.univ.filter fun ω : Fin n → Equiv.Perm (Fin (a+b)) =>
          OMA.S_mo_296623.maxKS a b n ω ≤ x) =
          Fintype.piFinset (fun _ : Fin n => Finset.univ.filter
            (fun π : Equiv.Perm (Fin (a+b)) => OMA.S_mo_296623.rankKS a b π ≤ x)) := by
        ext ω
        simp [Fintype.mem_piFinset, OMA.maxKS_le_iff, hx]
      rw [hfilt, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Fintype.card_fun, Fintype.card_fin]
      push_cast
      rw [div_pow]
    · have hx : x < 0 := not_le.1 hx
      have h1 : (Finset.univ.filter fun ω : Fin n → Equiv.Perm (Fin (a+b)) =>
          OMA.S_mo_296623.maxKS a b n ω ≤ x) = ∅ := by
        apply Finset.filter_eq_empty_iff.2
        intro ω _ h
        exact absurd ((OMA.maxKS_le_iff a b n ω x).1 h).1 (not_le.2 hx)
      have h2 : (Finset.univ.filter fun π : Equiv.Perm (Fin (a+b)) =>
          OMA.S_mo_296623.rankKS a b π ≤ x) = ∅ := by
        apply Finset.filter_eq_empty_iff.2
        intro π _ h
        exact absurd (le_trans (OMA.rankKS_nonneg a b π) h) (not_le.2 hx)
      rw [h1, h2]
      simp [hn.ne']
