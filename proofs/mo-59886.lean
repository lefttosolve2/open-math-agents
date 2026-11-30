import OMAStatements.S_mo_59886
import Mathlib

namespace OMA.S_mo_59886

private def enc (y : Fin 3 → Bool) (j : Fin 7) : Bool :=
  let m := j.val + 1
  xor (xor (decide (m % 2 = 1) && y 0) (decide ((m / 2) % 2 = 1) && y 1))
    (decide ((m / 4) % 2 = 1) && y 2)

private noncomputable def wFun (x : Fin 7 → Bool) : ℝ :=
  ∑ y : Fin 3 → Bool, if enc y = x then (1 / 8 : ℝ) else 0

private lemma sum_wFun_ite (P : (Fin 7 → Bool) → Prop) [DecidablePred P] :
    (∑ x : Fin 7 → Bool, if P x then wFun x else 0) =
      ∑ y : Fin 3 → Bool, if P (enc y) then (1 / 8 : ℝ) else 0 := by
  unfold wFun
  trans (∑ x : Fin 7 → Bool, ∑ y : Fin 3 → Bool, if enc y = x then (if P x then (1 / 8 : ℝ) else 0) else 0)
  · refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hP : P x
    · simp [hP]
    · simp [hP]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_ite_eq]
    simp

private lemma wFun_nonneg (x : Fin 7 → Bool) : 0 ≤ wFun x := by
  unfold wFun
  exact Finset.sum_nonneg fun y _ => by split_ifs <;> norm_num

private lemma sum_wFun_eq_one : (∑ x : Fin 7 → Bool, wFun x) = 1 := by
  have h := sum_wFun_ite (fun _ => True)
  simp only [if_true] at h
  rw [h, Finset.sum_const, Finset.card_univ]
  norm_num

private lemma card_single_eq (i : Fin 7) (b : Bool) :
    (Finset.univ.filter fun y : Fin 3 → Bool => enc y i = b).card = 4 := by
  revert i b
  decide

private lemma card_pair_eq (i j : Fin 7) (hij : i ≠ j) (b1 b2 : Bool) :
    (Finset.univ.filter fun y : Fin 3 → Bool => enc y i = b1 ∧ enc y j = b2).card = 2 := by
  revert i j b1 b2
  decide

private lemma wFun_pairwise (S : Finset (Fin 7)) (b : Fin 7 → Bool) (hS : S.card ≤ 2) :
    (∑ x : Fin 7 → Bool, if ∀ i ∈ S, x i = b i then wFun x else 0) =
      ∏ i ∈ S, ∑ x : Fin 7 → Bool, if x i = b i then wFun x else 0 := by
  have hsingle : ∀ i : Fin 7,
      (∑ x : Fin 7 → Bool, if x i = b i then wFun x else 0) = (1 / 2 : ℝ) := by
    intro i
    rw [sum_wFun_ite]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_single_eq]
    norm_num
  have hrhs : (∏ i ∈ S, ∑ x : Fin 7 → Bool, if x i = b i then wFun x else 0) = (1 / 2 : ℝ) ^ S.card := by
    rw [Finset.prod_congr rfl (fun i _ => hsingle i), Finset.prod_const]
  rw [hrhs]
  interval_cases hc : S.card
  · rw [Finset.card_eq_zero.mp hc]
    simp [sum_wFun_eq_one]
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
    simp [hsingle]
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hc
    rw [sum_wFun_ite]
    have hfilt : (Finset.univ.filter fun y : Fin 3 → Bool => ∀ k ∈ ({i, j} : Finset (Fin 7)), enc y k = b k) =
        Finset.univ.filter fun y : Fin 3 → Bool => enc y i = b i ∧ enc y j = b j := by
      ext y
      simp
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, card_pair_eq i j hij]
    norm_num

private lemma enc_weight_nonzero (y : Fin 3 → Bool) (hy : y ≠ fun _ => false) :
    (Finset.univ.filter fun i : Fin 7 => enc y i = true).card = 4 := by
  revert y
  decide

private lemma norm_pt_enc_zero : ‖pt (enc (fun _ => false))‖ = 0 := by
  rw [norm_eq_zero]
  ext i
  change (if enc (fun _ => false) i then (1 : ℝ) else 0) = 0
  have h0 : enc (fun _ => false) i = false := by revert i; decide
  simp [h0]

private lemma norm_pt_enc_nonzero (y : Fin 3 → Bool) (hy : y ≠ fun _ => false) :
    ‖pt (enc y)‖ = 2 := by
  have hsq : ‖pt (enc y)‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin 7, ‖(pt (enc y)) i‖ ^ 2 = if enc y i = true then (1 : ℝ) else 0 := by
      intro i
      change ‖(if enc y i then (1 : ℝ) else 0)‖ ^ 2 = _
      cases enc y i <;> simp
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, enc_weight_nonzero y hy]
    norm_num
  have hnn : 0 ≤ ‖pt (enc y)‖ := norm_nonneg _
  nlinarith

private lemma exp_bound : (2 : ℝ) * Real.exp (-((19 / 10 : ℝ) ^ 2)) < 1 / 8 := by
  have hx : (0 : ℝ) ≤ (19 / 10 : ℝ) ^ 2 := by positivity
  have hsum : (∑ i ∈ Finset.range 4, ((19 / 10 : ℝ) ^ 2) ^ i / (i.factorial : ℝ)) ≤
      Real.exp ((19 / 10 : ℝ) ^ 2) :=
    Real.sum_le_exp_of_nonneg hx 4
  have hgt : (16 : ℝ) < Real.exp ((19 / 10 : ℝ) ^ 2) := by
    have hval : (∑ i ∈ Finset.range 4, ((19 / 10 : ℝ) ^ 2) ^ i / (i.factorial : ℝ)) > 16 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith
  rw [Real.exp_neg]
  have hpos : 0 < Real.exp ((19 / 10 : ℝ) ^ 2) := Real.exp_pos _
  rw [show (2 : ℝ) * (Real.exp ((19 / 10 : ℝ) ^ 2))⁻¹ = 2 / Real.exp ((19 / 10 : ℝ) ^ 2) by ring]
  rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 8)]
  linarith

end OMA.S_mo_59886

open Classical in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_59886.main) := by
  intro hmain
  have hinst := hmain 7 2 (le_refl 2) OMA.S_mo_59886.wFun OMA.S_mo_59886.wFun_nonneg
    OMA.S_mo_59886.sum_wFun_eq_one OMA.S_mo_59886.wFun_pairwise
    (fun v => ‖v‖) convexOn_univ_norm lipschitzWith_one_norm 2
  have hmed1 : (1 / 2 : ℝ) ≤ ∑ x : Fin 7 → Bool,
      if ‖OMA.S_mo_59886.pt x‖ ≤ 2 then OMA.S_mo_59886.wFun x else 0 := by
    rw [OMA.S_mo_59886.sum_wFun_ite]
    have hall : ∀ y : Fin 3 → Bool, ‖OMA.S_mo_59886.pt (OMA.S_mo_59886.enc y)‖ ≤ 2 := by
      intro y
      by_cases hy : y = fun _ => false
      · subst hy; rw [OMA.S_mo_59886.norm_pt_enc_zero]; norm_num
      · rw [OMA.S_mo_59886.norm_pt_enc_nonzero y hy]
    simp only [hall, if_true, Finset.sum_const, Finset.card_univ]
    norm_num
  have hmed2 : (1 / 2 : ℝ) ≤ ∑ x : Fin 7 → Bool,
      if 2 ≤ ‖OMA.S_mo_59886.pt x‖ then OMA.S_mo_59886.wFun x else 0 := by
    rw [OMA.S_mo_59886.sum_wFun_ite]
    have hsplit : (∑ y : Fin 3 → Bool,
        if 2 ≤ ‖OMA.S_mo_59886.pt (OMA.S_mo_59886.enc y)‖ then (1 / 8 : ℝ) else 0) =
        ∑ y : Fin 3 → Bool, if y ≠ fun _ => false then (1 / 8 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y = fun _ => false
      · subst hy; rw [OMA.S_mo_59886.norm_pt_enc_zero]; norm_num
      · rw [OMA.S_mo_59886.norm_pt_enc_nonzero y hy]; simp [hy]
    rw [hsplit, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun y : Fin 3 → Bool => y ≠ fun _ => false).card = 7 := by decide
    rw [hcard]
    norm_num
  have htail := hinst hmed1 hmed2 (19 / 10) (by norm_num)
  rw [OMA.S_mo_59886.sum_wFun_ite] at htail
  have htail_eq : (∑ y : Fin 3 → Bool,
      if (19 / 10 : ℝ) < |‖OMA.S_mo_59886.pt (OMA.S_mo_59886.enc y)‖ - 2| then (1 / 8 : ℝ) else 0) =
      1 / 8 := by
    have hsplit : (∑ y : Fin 3 → Bool,
        if (19 / 10 : ℝ) < |‖OMA.S_mo_59886.pt (OMA.S_mo_59886.enc y)‖ - 2| then (1 / 8 : ℝ) else 0) =
        ∑ y : Fin 3 → Bool, if y = fun _ => false then (1 / 8 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y = fun _ => false
      · subst hy; rw [OMA.S_mo_59886.norm_pt_enc_zero]; norm_num
      · rw [OMA.S_mo_59886.norm_pt_enc_nonzero y hy]; simp [hy]; norm_num
    rw [hsplit, Finset.sum_ite_eq']
    simp
  rw [htail_eq] at htail
  linarith [OMA.S_mo_59886.exp_bound]
