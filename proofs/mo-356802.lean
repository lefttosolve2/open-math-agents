import OMAStatements.S_mo_356802
import Mathlib

namespace P356802

open OMA.S_mo_356802

abbrev Q (q : ℕ) := (Fin q × Fin q) × Fin q

noncomputable def sp (q : ℕ) : ℝ := 3 / (2 * q)

noncomputable def P (q : ℕ) (p : Q q) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![4 * ((p.1.1 : ℕ) : ℝ) + ((p.2 : ℕ) : ℝ) * sp q, 4 * ((p.1.2 : ℕ) : ℝ)]

lemma dsq (q : ℕ) (p p' : Q q) : ‖P q p - P q p'‖ ^ 2 =
    (4 * (((p.1.1 : ℕ) : ℝ) - ((p'.1.1 : ℕ) : ℝ)) + (((p.2 : ℕ) : ℝ) - ((p'.2 : ℕ) : ℝ)) * sp q) ^ 2 +
    (4 * (((p.1.2 : ℕ) : ℝ) - ((p'.1.2 : ℕ) : ℝ))) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [P, Fin.sum_univ_two]
  ring

lemma nsq (q : ℕ) (p : Q q) : ‖P q p‖ ^ 2 =
    (4 * ((p.1.1 : ℕ) : ℝ) + ((p.2 : ℕ) : ℝ) * sp q) ^ 2 + (4 * ((p.1.2 : ℕ) : ℝ)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [P, Fin.sum_univ_two]

lemma one_le_sq_of_ne {n : ℕ} (a b : Fin n) (h : a ≠ b) :
    1 ≤ (((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)) ^ 2 := by
  have hv : (a : ℕ) ≠ (b : ℕ) := fun e => h (Fin.ext e)
  rcases Nat.lt_or_gt_of_ne hv with hl | hl
  · have : ((a : ℕ) : ℝ) + 1 ≤ ((b : ℕ) : ℝ) := by exact_mod_cast hl
    nlinarith
  · have : ((b : ℕ) : ℝ) + 1 ≤ ((a : ℕ) : ℝ) := by exact_mod_cast hl
    nlinarith

lemma abs_diff_lt {n : ℕ} (a b : Fin n) : |((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)| < n := by
  have ha : ((a : ℕ) : ℝ) < n := by exact_mod_cast a.isLt
  have hb : ((b : ℕ) : ℝ) < n := by exact_mod_cast b.isLt
  have ha0 : (0 : ℝ) ≤ ((a : ℕ) : ℝ) := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ ((b : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [abs_lt]
  constructor <;> linarith

lemma pair (q : ℕ) (hq : 0 < q) (p p' : Q q) (h : p ≠ p') :
    (p.1 = p'.1 ∧ 9 / (4 * (q : ℝ) ^ 2) ≤ ‖P q p - P q p'‖ ^ 2) ∨
    (p.1 ≠ p'.1 ∧ 4 ≤ ‖P q p - P q p'‖ ^ 2) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hsp : sp q * q = 3 / 2 := by unfold sp; field_simp
  have hsp0 : 0 < sp q := by unfold sp; positivity
  rw [dsq]
  by_cases h1 : p.1 = p'.1
  · left
    refine ⟨h1, ?_⟩
    have ht : p.2 ≠ p'.2 := by
      intro e; apply h; exact Prod.ext h1 e
    have hr : p.1.1 = p'.1.1 := by rw [h1]
    have hc : p.1.2 = p'.1.2 := by rw [h1]
    rw [hr, hc]
    have h2 := one_le_sq_of_ne _ _ ht
    have hs2 : sp q ^ 2 = 9 / (4 * (q : ℝ) ^ 2) := by unfold sp; field_simp; ring
    simp only [sub_self, mul_zero, zero_add]
    rw [mul_pow, ← hs2]
    have : 0 ≤ sp q ^ 2 := sq_nonneg _
    nlinarith
  · right
    refine ⟨h1, ?_⟩
    by_cases h2 : p.1.2 = p'.1.2
    · have hr : p.1.1 ≠ p'.1.1 := by
        intro e; apply h1; exact Prod.ext e h2
      rw [h2]
      simp only [sub_self, mul_zero]
      have hdr := one_le_sq_of_ne _ _ hr
      have hdt := abs_diff_lt p.2 p'.2
      set dr := ((p.1.1 : ℕ) : ℝ) - ((p'.1.1 : ℕ) : ℝ)
      set dt := ((p.2 : ℕ) : ℝ) - ((p'.2 : ℕ) : ℝ)
      have hw : |dt * sp q| ≤ 3 / 2 := by
        rw [abs_mul, abs_of_pos hsp0]
        have h' := mul_le_mul_of_nonneg_right hdt.le hsp0.le
        linarith [mul_comm (sp q) (q : ℝ)]
      have hdr1 : 1 ≤ |dr| := by
        have : (1 : ℝ) ≤ |dr| ^ 2 := by rw [sq_abs]; exact hdr
        nlinarith [abs_nonneg dr]
      have key : |4 * dr| - |-(dt * sp q)| ≤ |4 * dr - -(dt * sp q)| := abs_sub_abs_le_abs_sub _ _
      rw [abs_neg, abs_mul] at key
      have h4 : |(4 : ℝ)| = 4 := abs_of_pos (by norm_num)
      rw [h4, sub_neg_eq_add] at key
      have hge : (5 / 2 : ℝ) ≤ |4 * dr + dt * sp q| := by linarith
      have : (5 / 2 : ℝ) ^ 2 ≤ |4 * dr + dt * sp q| ^ 2 := by
        exact pow_le_pow_left₀ (by norm_num) hge 2
      rw [sq_abs] at this
      nlinarith
    · have hdc := one_le_sq_of_ne _ _ h2
      nlinarith [sq_nonneg (4 * (((p.1.1 : ℕ) : ℝ) - ((p'.1.1 : ℕ) : ℝ)) +
        (((p.2 : ℕ) : ℝ) - ((p'.2 : ℕ) : ℝ)) * sp q)]

lemma inv_le (q : ℕ) (hq : 0 < q) (p p' : Q q) (h : p ≠ p') :
    (‖P q p - P q p'‖ ^ 2)⁻¹ ≤ (if p.1 = p'.1 then 4 * (q : ℝ) ^ 2 / 9 else 0) + 1 / 4 := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  rcases pair q hq p p' h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_pos h1]
    have hpos : (0 : ℝ) < 9 / (4 * (q : ℝ) ^ 2) := by positivity
    have := inv_anti₀ hpos h2
    have e : (9 / (4 * (q : ℝ) ^ 2))⁻¹ = 4 * (q : ℝ) ^ 2 / 9 := by field_simp
    rw [e] at this
    linarith
  · rw [if_neg h1]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 4) h2
    linarith

lemma pos (q : ℕ) (hq : 0 < q) (p p' : Q q) (h : p ≠ p') : 0 < ‖P q p - P q p'‖ ^ 2 := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  rcases pair q hq p p' h with ⟨_, h2⟩ | ⟨_, h2⟩
  · have : (0 : ℝ) < 9 / (4 * (q : ℝ) ^ 2) := by positivity
    linarith
  · linarith

lemma P_inj (q : ℕ) (hq : 0 < q) : Function.Injective (P q) := by
  intro p p' h
  by_contra hne
  have := pos q hq p p' hne
  rw [h, sub_self, norm_zero] at this
  simp at this

lemma card_Q (q : ℕ) : Fintype.card (Q q) = q * q * q := by
  simp [Q, Fintype.card_prod, Fintype.card_fin]

lemma sum_h (q : ℕ) (p : Q q) :
    ∑ p' : Q q, ((if p.1 = p'.1 then 4 * (q : ℝ) ^ 2 / 9 else 0) + 1 / 4) =
      q * (4 * (q : ℝ) ^ 2 / 9) + (q * q * q : ℕ) / 4 := by
  have hin : ∀ a : Fin q × Fin q, (∑ b : Fin q,
      (if p.1 = ((a, b) : Q q).1 then 4 * (q : ℝ) ^ 2 / 9 else 0)) =
      (q : ℝ) * (if p.1 = a then 4 * (q : ℝ) ^ 2 / 9 else 0) := by
    intro a
    show (∑ _b : Fin q, (if p.1 = a then 4 * (q : ℝ) ^ 2 / 9 else 0)) = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have step : ∑ p' : Q q, (if p.1 = p'.1 then 4 * (q : ℝ) ^ 2 / 9 else 0) =
      ∑ a : Fin q × Fin q, (q : ℝ) * (if p.1 = a then 4 * (q : ℝ) ^ 2 / 9 else 0) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun a _ => hin a)
  rw [Finset.sum_add_distrib, step, ← Finset.mul_sum, Finset.sum_ite_eq]
  simp [card_Q] <;> ring

lemma norm_le (q : ℕ) (hq : 0 < q) (p : Q q) : ‖P q p‖ ^ 2 ≤ 52 * (q : ℝ) ^ 2 := by
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  rw [nsq]
  have hr : ((p.1.1 : ℕ) : ℝ) + 1 ≤ q := by exact_mod_cast p.1.1.isLt
  have hc : ((p.1.2 : ℕ) : ℝ) + 1 ≤ q := by exact_mod_cast p.1.2.isLt
  have ht : ((p.2 : ℕ) : ℝ) + 1 ≤ q := by exact_mod_cast p.2.isLt
  have hr0 : (0 : ℝ) ≤ ((p.1.1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ ((p.1.2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have ht0 : (0 : ℝ) ≤ ((p.2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsp : sp q * q = 3 / 2 := by unfold sp; field_simp
  have hsp0 : 0 < sp q := by unfold sp; positivity
  have hts : ((p.2 : ℕ) : ℝ) * sp q ≤ 3 / 2 := by
    have h' := mul_le_mul_of_nonneg_right (show ((p.2 : ℕ) : ℝ) ≤ q by linarith) hsp0.le
    linarith [mul_comm (sp q) (q : ℝ)]
  have hts0 : 0 ≤ ((p.2 : ℕ) : ℝ) * sp q := by positivity
  have hA : 4 * ((p.1.1 : ℕ) : ℝ) + ((p.2 : ℕ) : ℝ) * sp q ≤ 6 * q := by linarith
  have hA0 : 0 ≤ 4 * ((p.1.1 : ℕ) : ℝ) + ((p.2 : ℕ) : ℝ) * sp q := by positivity
  have hB : 4 * ((p.1.2 : ℕ) : ℝ) ≤ 4 * q := by linarith
  nlinarith [mul_le_mul hA hA hA0 (by linarith), mul_le_mul hB hB (by positivity) (by linarith)]

end P356802

open P356802 OMA.S_mo_356802 in
theorem OMA.solution : type_of% @OMA.S_mo_356802.main := by
  rintro ⟨c, hc, N₀, h⟩
  set q : ℕ := N₀ + ⌈52 / c ^ 2⌉₊ + 1 with hqdef
  have hq : 0 < q := by omega
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hqbig : 52 / c ^ 2 < q := by
    have h1 := Nat.le_ceil (52 / c ^ 2)
    have : ((⌈52 / c ^ 2⌉₊ : ℕ) : ℝ) + 1 ≤ q := by
      rw [hqdef]; push_cast; linarith [(Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)]
    linarith
  let e := Fintype.equivFin (Q q)
  have hN : Fintype.card (Q q) = q * q * q := card_Q q
  let x : Fin (Fintype.card (Q q)) → EuclideanSpace ℝ (Fin 2) := fun i => P q (e.symm i)
  have hNge : N₀ ≤ Fintype.card (Q q) := by
    rw [hN]
    have : q ≤ q * q * q := by
      have h1 : 1 ≤ q * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
      calc q = 1 * q := by ring
        _ ≤ (q * q) * q := Nat.mul_le_mul_right _ h1
    omega
  have hinj : Function.Injective x := by
    intro i j hij
    exact e.symm.injective (P_inj q hq hij)
  have hNr : ((Fintype.card (Q q) : ℕ) : ℝ) = (q : ℝ) ^ 3 := by rw [hN]; push_cast; ring
  have hF : F x ≤ 1 := by
    unfold F
    have hrow : ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (‖x i - x j‖ ^ 2)⁻¹ ≤
        q * (4 * (q : ℝ) ^ 2 / 9) + (q * q * q : ℕ) / 4 := by
      intro i
      calc ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (‖x i - x j‖ ^ 2)⁻¹
          ≤ ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
              ((if (e.symm i).1 = (e.symm j).1 then 4 * (q : ℝ) ^ 2 / 9 else 0) + 1 / 4) := by
            apply Finset.sum_le_sum
            intro j hj
            have hji : j ≠ i := (Finset.mem_filter.mp hj).2
            apply inv_le q hq
            intro he
            exact hji (e.symm.injective he).symm
        _ ≤ ∑ j, ((if (e.symm i).1 = (e.symm j).1 then 4 * (q : ℝ) ^ 2 / 9 else 0) + 1 / 4) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro j _ _
            have : (0 : ℝ) ≤ (if (e.symm i).1 = (e.symm j).1 then 4 * (q : ℝ) ^ 2 / 9 else 0) := by
              split_ifs <;> positivity
            linarith
        _ = q * (4 * (q : ℝ) ^ 2 / 9) + (q * q * q : ℕ) / 4 := by
            rw [e.symm.sum_comp (fun p' => (if (e.symm i).1 = p'.1 then 4 * (q : ℝ) ^ 2 / 9 else 0) + 1 / 4)]
            exact sum_h q (e.symm i)
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hrow i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    rw [hNr]
    rw [hNr] at hsum
    push_cast at hsum
    have hq3 : (0 : ℝ) < (q : ℝ) ^ 3 := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    nlinarith
  have hC := h _ hNge x hinj hF
  have hconf : confNorm x ≤ Real.sqrt (52 * (q : ℝ) ^ 5) := by
    unfold confNorm
    apply Real.sqrt_le_sqrt
    calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin (Fintype.card (Q q)), 52 * (q : ℝ) ^ 2 :=
          Finset.sum_le_sum (fun i _ => norm_le q hq _)
      _ = 52 * (q : ℝ) ^ 5 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hNr]; ring
  have h1 : c * ((Fintype.card (Q q) : ℕ) : ℝ) ≤ Real.sqrt (52 * (q : ℝ) ^ 5) := le_trans hC hconf
  rw [hNr] at h1
  have h0 : 0 ≤ c * (q : ℝ) ^ 3 := by positivity
  have h2 : (c * (q : ℝ) ^ 3) ^ 2 ≤ 52 * (q : ℝ) ^ 5 := by
    have := pow_le_pow_left₀ h0 h1 2
    rwa [Real.sq_sqrt (by positivity)] at this
  have h3 : c ^ 2 * q ≤ 52 := by
    have hq5 : (0 : ℝ) < (q : ℝ) ^ 5 := by positivity
    have : (c ^ 2 * q) * (q : ℝ) ^ 5 ≤ 52 * (q : ℝ) ^ 5 := by nlinarith
    exact le_of_mul_le_mul_right this hq5
  have hc2 : 0 < c ^ 2 := by positivity
  have : 52 < c ^ 2 * q := by
    have := (div_lt_iff₀ hc2).mp hqbig
    linarith
  linarith
