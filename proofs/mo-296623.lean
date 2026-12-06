import OMAStatements.S_mo_296623
import Mathlib

namespace OMA.Aux296623

open OMA.S_mo_296623

theorem rankKS_nonneg (a b : ℕ) (π : Equiv.Perm (Fin (a + b))) : 0 ≤ rankKS a b π := by
  unfold rankKS
  have h := Finset.le_sup' (fun k : Fin (a + b + 1) =>
    |((Finset.univ.filter fun i : Fin a => (π (i.castAdd b)).val < k.val).card : ℝ) / a -
      ((Finset.univ.filter fun j : Fin b => (π (j.natAdd a)).val < k.val).card : ℝ) / b|)
    (Finset.mem_univ (0 : Fin (a + b + 1)))
  exact le_trans (abs_nonneg _) h

theorem maxKS_le_iff (a b n : ℕ) (hn : 0 < n) (ω : Fin n → Equiv.Perm (Fin (a + b))) (x : ℝ) :
    maxKS a b n ω ≤ x ↔ ∀ i : Fin n, rankKS a b (ω i) ≤ x := by
  unfold maxKS
  rw [Finset.sup'_le_iff]
  constructor
  · intro h i
    have h1 := h ⟨i.val, by omega⟩ (Finset.mem_univ _)
    have h2 : (if h : i.val < n then rankKS a b (ω ⟨i.val, h⟩) else 0) ≤ x := h1
    rw [dif_pos i.2] at h2
    exact h2
  · intro h i _
    by_cases hi : i.val < n
    · rw [dif_pos hi]
      exact h ⟨i.val, hi⟩
    · rw [dif_neg hi]
      exact le_trans (rankKS_nonneg a b (ω ⟨0, hn⟩)) (h ⟨0, hn⟩)

theorem part1 (a b n : ℕ) (hn : 0 < n) (x : ℝ) :
    ((Finset.univ.filter fun ω : Fin n → Equiv.Perm (Fin (a + b)) =>
        maxKS a b n ω ≤ x).card : ℝ) /
      Fintype.card (Fin n → Equiv.Perm (Fin (a + b))) =
    (((Finset.univ.filter fun π : Equiv.Perm (Fin (a + b)) => rankKS a b π ≤ x).card : ℝ) /
      Fintype.card (Equiv.Perm (Fin (a + b)))) ^ n := by
  have e : (Finset.univ.filter fun ω : Fin n → Equiv.Perm (Fin (a + b)) =>
      maxKS a b n ω ≤ x) = Fintype.piFinset (fun _ : Fin n =>
        Finset.univ.filter fun π : Equiv.Perm (Fin (a + b)) => rankKS a b π ≤ x) := by
    ext ω
    simp [maxKS_le_iff a b n hn, Fintype.mem_piFinset]
  rw [e, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_fin]
  push_cast
  rw [div_pow]

theorem rank_one (a b : ℕ) (ha : 0 < a) : 1 ≤ rankKS a b 1 := by
  unfold rankKS
  refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (⟨a, by omega⟩ : Fin (a + b + 1))))
  have e1 : (Finset.univ.filter fun i : Fin a =>
      ((1 : Equiv.Perm (Fin (a + b))) (i.castAdd b)).val < a) = Finset.univ :=
    Finset.filter_true_of_mem (fun i _ => i.2)
  have e2 : (Finset.univ.filter fun j : Fin b =>
      ((1 : Equiv.Perm (Fin (a + b))) (j.natAdd a)).val < a) = ∅ :=
    Finset.filter_false_of_mem (fun j _ => by
      show ¬ (a + j.val < a)
      omega)
  show (1 : ℝ) ≤ |((Finset.univ.filter fun i : Fin a =>
      ((1 : Equiv.Perm (Fin (a + b))) (i.castAdd b)).val < a).card : ℝ) / a -
    ((Finset.univ.filter fun j : Fin b =>
      ((1 : Equiv.Perm (Fin (a + b))) (j.natAdd a)).val < a).card : ℝ) / b|
  rw [e1, e2]
  have ha' : (a : ℝ) ≠ 0 := by positivity
  simp [ha']

theorem rank_le_one (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (π : Equiv.Perm (Fin (a + b))) :
    rankKS a b π ≤ 1 := by
  unfold rankKS
  apply Finset.sup'_le
  intro k _
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : ((Finset.univ.filter fun i : Fin a => (π (i.castAdd b)).val < k.val).card : ℝ) / a
      ≤ 1 := by
    rw [div_le_one ha']
    have := Finset.card_filter_le (Finset.univ : Finset (Fin a))
      (fun i : Fin a => (π (i.castAdd b)).val < k.val)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have h2 : ((Finset.univ.filter fun j : Fin b => (π (j.natAdd a)).val < k.val).card : ℝ) / b
      ≤ 1 := by
    rw [div_le_one hb']
    have := Finset.card_filter_le (Finset.univ : Finset (Fin b))
      (fun j : Fin b => (π (j.natAdd a)).val < k.val)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have h3 : (0 : ℝ) ≤
      ((Finset.univ.filter fun i : Fin a => (π (i.castAdd b)).val < k.val).card : ℝ) / a := by
    positivity
  have h4 : (0 : ℝ) ≤
      ((Finset.univ.filter fun j : Fin b => (π (j.natAdd a)).val < k.val).card : ℝ) / b := by
    positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end OMA.Aux296623

open OMA.S_mo_296623 OMA.Aux296623 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_296623.main := by
  intro a b ha hb
  refine ⟨fun n hn x => part1 a b n hn x, fun x => ?_⟩
  have hN : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin (a + b))) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hev : (fun n : ℕ => ((Finset.univ.filter fun ω : Fin n → Equiv.Perm (Fin (a + b)) =>
        maxKS a b n ω ≤ x).card : ℝ) / Fintype.card (Fin n → Equiv.Perm (Fin (a + b))))
      =ᶠ[atTop] fun n : ℕ => (((Finset.univ.filter fun π : Equiv.Perm (Fin (a + b)) =>
        rankKS a b π ≤ x).card : ℝ) / Fintype.card (Equiv.Perm (Fin (a + b)))) ^ n := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact part1 a b n hn x
  refine Tendsto.congr' hev.symm ?_
  by_cases hx : x < 1
  · rw [if_pos hx]
    apply tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    rw [div_lt_one hN]
    have hnot : (1 : Equiv.Perm (Fin (a + b))) ∉
        (Finset.univ.filter fun π : Equiv.Perm (Fin (a + b)) => rankKS a b π ≤ x) := by
      intro hmem
      have h1 := (Finset.mem_filter.mp hmem).2
      linarith [rank_one a b ha]
    exact_mod_cast Finset.card_lt_univ_of_notMem hnot
  · rw [if_neg hx]
    have hall : (Finset.univ.filter fun π : Equiv.Perm (Fin (a + b)) => rankKS a b π ≤ x) =
        Finset.univ :=
      Finset.filter_true_of_mem (fun π _ => le_trans (rank_le_one a b ha hb π) (not_lt.mp hx))
    rw [hall, Finset.card_univ, div_self hN.ne']
    simp
