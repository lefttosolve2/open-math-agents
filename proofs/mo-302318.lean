import OMAStatements.S_mo_302318
import Mathlib

namespace OMAsol302318
open Finset Polynomial OMA.S_mo_302318

def sg (b : Bool) : ℤ := if b then -1 else 1

def chi {n : ℕ} (s : Slot n → Bool) (m : Row n) : ℤ := ∏ u ∈ OMA.S_mo_302318.support m, sg (s u)

lemma chi_eq {n : ℕ} (s : Slot n → Bool) (m : Row n) :
    chi s m = ∏ i, (if m i = 0 then 1 else sg (s (i, m i))) := by
  unfold chi OMA.S_mo_302318.support
  rw [Finset.prod_image (by
    intro a _ b _ h
    exact (Prod.mk.inj h).1)]
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : m i = 0 <;> simp [h]

lemma chi_pm {n : ℕ} (s : Slot n → Bool) (m : Row n) : chi s m = 1 ∨ chi s m = -1 := by
  unfold chi
  apply Finset.prod_induction _ (fun x : ℤ => x = 1 ∨ x = -1)
  · rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  · simp
  · intro u _
    unfold sg; split_ifs <;> simp

def w {n : ℕ} (s : Slot n → Bool) : ℕ := ((partitions n).filter (fun m => chi s m = -1)).card

lemma sum_chi {n : ℕ} (s : Slot n → Bool) :
    ∑ m ∈ partitions n, chi s m = ((partitions n).card : ℤ) - 2 * (w s : ℤ) := by
  have h1 : ∑ m ∈ (partitions n).filter (fun m => chi s m = -1), chi s m
      = ∑ m ∈ (partitions n).filter (fun m => chi s m = -1), (-1:ℤ) :=
    sum_congr rfl (fun m hm => (mem_filter.1 hm).2)
  have h2 : ∑ m ∈ (partitions n).filter (fun m => ¬ chi s m = -1), chi s m
      = ∑ m ∈ (partitions n).filter (fun m => ¬ chi s m = -1), (1:ℤ) :=
    sum_congr rfl (fun m hm => ((chi_pm s m).resolve_right (mem_filter.1 hm).2))
  have h4 : ((partitions n).card : ℤ) = ∑ m ∈ (partitions n).filter (fun m => chi s m = -1), (1:ℤ)
      + ∑ m ∈ (partitions n).filter (fun m => ¬ chi s m = -1), (1:ℤ) := by
    rw [sum_filter_add_sum_filter_not]; simp
  simp only [sum_const, nsmul_eq_mul, mul_one] at h4
  rw [← sum_filter_add_sum_filter_not (partitions n) (fun m => chi s m = -1), h1, h2]
  unfold w
  simp only [sum_const, smul_eq_mul, mul_neg, mul_one, nsmul_eq_mul]
  linarith

lemma prod_id {n : ℕ} (s : Slot n → Bool) :
    ∏ m ∈ partitions n, (C (chi s m) * (1 - X) + (1 + X))
      = C ((2:ℤ) ^ (partitions n).card) * X ^ (w s) := by
  have hf : ∀ m, C (chi s m) * (1 - X) + (1 + X)
      = C (2:ℤ) * (X : ℤ[X]) ^ (if chi s m = -1 then 1 else 0) := by
    intro m
    rcases chi_pm s m with h | h
    · rw [h]; simp; ring
    · rw [h]; simp; ring
  rw [prod_congr rfl (fun m _ => hf m), prod_mul_distrib, prod_const, prod_pow_eq_pow_sum,
    sum_boole]
  unfold w
  simp [map_pow]

open Classical in
lemma charsum {n : ℕ} (t : Finset (Row n)) :
    ∑ s : Slot n → Bool, ∏ m ∈ t, chi s m
      = if balanced t then (2:ℤ) ^ Fintype.card (Slot n) else 0 := by
  have e1 : ∀ s : Slot n → Bool, ∏ m ∈ t, chi s m
      = ∏ u : Slot n, sg (s u) ^ (t.filter fun m => u ∈ OMA.S_mo_302318.support m).card := by
    intro s
    have : ∀ m, chi s m = ∏ u : Slot n, (if u ∈ OMA.S_mo_302318.support m then sg (s u) else 1) := by
      intro m
      unfold chi
      rw [← Finset.prod_filter]
      congr 1
      ext u; simp
    simp only [this]
    rw [Finset.prod_comm]
    apply prod_congr rfl
    intro u _
    rw [← Finset.prod_filter, prod_const]
  simp only [e1]
  rw [← Fintype.prod_sum (fun (u : Slot n) (b : Bool) => sg b ^ (t.filter fun m => u ∈ OMA.S_mo_302318.support m).card)]
  simp only [Fintype.sum_bool, sg, if_true, Bool.false_eq_true, if_false, one_pow]
  split_ifs with hb
  · rw [prod_congr rfl (fun u _ => by rw [(hb u).neg_one_pow]), prod_const]
    norm_num
  · unfold balanced at hb
    push_neg at hb
    obtain ⟨u, hu⟩ := hb
    apply prod_eq_zero (mem_univ u)
    rw [(Nat.not_even_iff_odd.1 hu).neg_one_pow]; norm_num

lemma key (n : ℕ) : C ((2:ℤ) ^ Fintype.card (Slot n)) * enumerator n
    = C ((2:ℤ) ^ (partitions n).card) * ∑ s : Slot n → Bool, (X : ℤ[X]) ^ (w s) := by
  classical
  have hs : ∀ s : Slot n → Bool, C ((2:ℤ) ^ (partitions n).card) * (X : ℤ[X]) ^ (w s)
      = ∑ t ∈ (partitions n).powerset,
          C (∏ m ∈ t, chi s m) * ((1 + X) ^ ((partitions n).card - t.card) * (1 - X) ^ t.card) := by
    intro s
    rw [← prod_id, Finset.prod_add]
    apply sum_congr rfl
    intro t ht
    rw [mem_powerset] at ht
    rw [prod_mul_distrib, prod_const, prod_const, map_prod]
    have := Finset.card_sdiff_add_card_eq_card ht
    rw [show ((partitions n) \ t).card = (partitions n).card - t.card by omega]
    ring
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun s _ => hs s), Finset.sum_comm]
  unfold enumerator
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro t _
  rw [← Finset.sum_mul, ← map_sum, charsum]
  split_ifs <;> simp

lemma natDeg_sum {α : Type*} [Fintype α] [Nonempty α] (f : α → ℕ) :
    (∑ a, (X : ℤ[X]) ^ (f a)).natDegree = univ.sup f := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_sum_le_of_forall_le
    intro a _
    rw [natDegree_X_pow]
    exact le_sup (mem_univ a)
  · rw [finset_sum_coeff]
    simp only [coeff_X_pow]
    obtain ⟨a, _, ha⟩ := exists_mem_eq_sup univ univ_nonempty f
    rw [sum_boole]
    simp only [ne_eq, Nat.cast_eq_zero, card_eq_zero]
    intro h
    have : a ∈ univ.filter (fun x => univ.sup f = f x) := by simp [ha]
    rw [h] at this; simp at this

lemma hdeg (n : ℕ) : (enumerator n).natDegree = univ.sup (w (n := n)) := by
  have := congrArg natDegree (key n)
  rw [natDegree_C_mul (by positivity), natDegree_C_mul (by positivity), natDeg_sum] at this
  exact this

lemma coeff_sf (e : ℕ → ℕ → Bool) (k d : ℕ) : PowerSeries.coeff d (signedFactor e k)
    = if d = 0 then 1 else if k ∣ d then (if e k (d / k) then -1 else 1) else 0 := by
  unfold signedFactor; rw [PowerSeries.coeff_mk]

lemma coefficient_eq (e : ℕ → ℕ → Bool) (n k : ℕ) :
    coefficient (n + k) n e = ∑ m ∈ partitions n, chi (fun u => e (u.1.val + 1) u.2.val) m := by
  unfold coefficient
  rw [PowerSeries.coeff_prod]
  symm
  apply Finset.sum_bij_ne_zero (fun m _ _ => Finsupp.equivFunOnFinite.symm
    (Fin.addCases (fun i : Fin n => (i.val + 1) * (m i).val) (fun _ : Fin k => 0)))
  · intro m hm _
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, by simp⟩
    rw [Finsupp.coe_equivFunOnFinite_symm, Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, sum_const_zero, add_zero]
    exact (mem_filter.1 hm).2
  · intro m1 _ _ m2 _ _ h
    funext i
    have := DFunLike.congr_fun h (Fin.castAdd k i)
    simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.addCases_left] at this
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) this)
  · intro l hl hne
    rw [Finset.mem_finsuppAntidiag] at hl
    obtain ⟨hsum, -⟩ := hl
    have hle : ∀ j, l j ≤ n := by
      intro j
      calc l j ≤ univ.sum l :=
            Finset.single_le_sum (f := fun j => l j) (fun _ _ => Nat.zero_le _) (mem_univ j)
        _ = n := hsum
    have hnz : ∀ j : Fin (n + k), PowerSeries.coeff (l j) (signedFactor e (j.val + 1)) ≠ 0 :=
      fun j => (Finset.prod_ne_zero_iff.1 hne) j (mem_univ j)
    have hdvd : ∀ j : Fin (n + k), (j.val + 1) ∣ l j := by
      intro j
      have := hnz j
      rw [coeff_sf] at this
      by_cases h0 : l j = 0
      · simp [h0]
      by_contra hd
      simp [h0, hd] at this
    have hright : ∀ r : Fin k, l (Fin.natAdd n r) = 0 := by
      intro r
      obtain ⟨c, hc⟩ := hdvd (Fin.natAdd n r)
      have := hle (Fin.natAdd n r)
      simp only [Fin.coe_natAdd] at hc
      rcases c with _ | c
      · simpa using hc
      exfalso; rw [hc] at this; nlinarith
    have hsum' : ∑ i : Fin n, l (Fin.castAdd k i) = n := by
      have h2 := hsum
      rw [Fin.sum_univ_add] at h2
      simpa [hright] using h2
    refine ⟨fun i => ⟨l (Fin.castAdd k i) / (i.val + 1),
      Nat.lt_succ_of_le (le_trans (Nat.div_le_self _ _) (hle _))⟩, ?_, ?_, ?_⟩
    · rw [partitions, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      refine Eq.trans ?_ hsum'
      apply sum_congr rfl
      intro i _
      have := hdvd (Fin.castAdd k i)
      simp only [Fin.coe_castAdd] at this
      exact Nat.mul_div_cancel' this
    · intro h0
      rcases chi_pm (fun u => e (u.1.val + 1) u.2.val) _ with h | h <;> rw [h] at h0 <;> simp at h0
    · ext j
      refine Fin.addCases (fun i => ?_) (fun r => ?_) j
      · simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.addCases_left]
        have := hdvd (Fin.castAdd k i)
        simp only [Fin.coe_castAdd] at this
        exact Nat.mul_div_cancel' this
      · simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.addCases_right]
        exact (hright r).symm
  · intro m _ _
    rw [chi_eq]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    rw [Fin.prod_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, coeff_sf, Fin.coe_castAdd, Fin.coe_natAdd]
    simp only [if_true, prod_const_one, mul_one]
    apply prod_congr rfl
    intro i _
    by_cases h : m i = 0
    · simp [h]
    · have hv : (m i).val ≠ 0 := by
        intro hv; apply h; ext; simpa using hv
      simp [h, hv, sg]

lemma par (a b : ℕ) : sg (decide (Even a ∧ Odd b)) = (-1:ℤ) ^ ((a + 1) * b) := by
  rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
  · rw [(hb.mul_left _).neg_one_pow]; simp [sg, Nat.not_odd_iff_even.2 hb]
  · rw [(Nat.odd_mul.2 ⟨ha.add_one, hb⟩).neg_one_pow]; simp [sg, ha, hb]
  · rw [((ha.add_one).mul_right _).neg_one_pow]; simp [sg, Nat.not_even_iff_odd.2 ha]
  · rw [((ha.add_one).mul_right _).neg_one_pow]; simp [sg, Nat.not_even_iff_odd.2 ha]

end OMAsol302318

open OMAsol302318 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_302318.main := by
  intro n
  constructor
  · intro N hN
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    constructor
    · obtain ⟨s, -, hs⟩ := exists_mem_eq_sup univ univ_nonempty (w (n := n))
      refine ⟨fun a b => if h : a - 1 < n ∧ b < n + 1 then s (⟨a - 1, h.1⟩, ⟨b, h.2⟩) else false, ?_⟩
      have he : (fun u : OMA.S_mo_302318.Slot n =>
          (fun a b => if h : a - 1 < n ∧ b < n + 1 then s (⟨a - 1, h.1⟩, ⟨b, h.2⟩) else false)
            (u.1.val + 1) u.2.val) = s := by
        funext ⟨i, j⟩
        simp only
        rw [dif_pos ⟨by simp, j.isLt⟩]
        rfl
      show OMA.S_mo_302318.coefficient (n + k) n _ = _
      rw [coefficient_eq, he, sum_chi]
      unfold OMA.S_mo_302318.minimumFormula
      rw [hdeg, hs]
    · rintro z ⟨e, rfl⟩
      rw [coefficient_eq, sum_chi]
      unfold OMA.S_mo_302318.minimumFormula
      rw [hdeg]
      have := le_sup (f := w (n := n)) (mem_univ (fun u => e (u.1.val + 1) u.2.val))
      have : (w (fun u : OMA.S_mo_302318.Slot n => e (u.1.val + 1) u.2.val) : ℤ)
          ≤ (univ.sup (w (n := n)) : ℕ) := by exact_mod_cast this
      linarith
  · intro hn
    unfold OMA.S_mo_302318.minimumFormula
    rw [hdeg]
    have hw : w (fun u : OMA.S_mo_302318.Slot n => decide (Even u.1.val ∧ Odd u.2.val))
        = (OMA.S_mo_302318.partitions n).card := by
      unfold w
      rw [filter_true_of_mem]
      intro m hm
      rw [chi_eq]
      have : ∀ i, (if m i = 0 then (1:ℤ) else sg (decide (Even (i, m i).1.val ∧ Odd (i, m i).2.val)))
          = (-1:ℤ) ^ ((i.val + 1) * (m i).val) := by
        intro i
        rw [par]
        split_ifs with h
        · simp [h]
        · rfl
      simp only [this]
      rw [prod_pow_eq_pow_sum]
      unfold OMA.S_mo_302318.partitions at hm
      rw [(mem_filter.1 hm).2]
      exact hn.neg_one_pow
    have : univ.sup (w (n := n)) = (OMA.S_mo_302318.partitions n).card := by
      apply le_antisymm
      · exact Finset.sup_le (fun s _ => card_filter_le _ _)
      · rw [← hw]; exact le_sup (mem_univ _)
    rw [this]; ring
