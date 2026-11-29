import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.S27b

open Finset
open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem char_norm (χ : AddChar G ℂ) (x : G) : ‖χ x‖ = 1 := by
  have h : χ x * (starRingEnd ℂ) (χ x) = 1 := by
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, add_neg_cancel,
      AddChar.map_zero_eq_one]
  rw [Complex.mul_conj'] at h
  have h' : ‖χ x‖ ^ 2 = 1 := by exact_mod_cast h
  have h0 := norm_nonneg (χ x)
  nlinarith

variable [DecidableEq G]

/-- Fourier inversion on a finite abelian group, in the form used below. -/
theorem inversion (F : G → ℂ) (w : G) :
    ∑ χ : AddChar G ℂ, (𝔼 z, χ z * F z) * χ (-w) = F w := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := G)).ne'
  calc ∑ χ : AddChar G ℂ, (𝔼 z, χ z * F z) * χ (-w)
      = ∑ χ : AddChar G ℂ, ∑ z, (F z * χ (z - w)) / (Fintype.card G : ℂ) := by
        refine sum_congr rfl fun χ _ => ?_
        rw [Fintype.expect_eq_sum_div_card, div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
        refine sum_congr rfl fun z _ => ?_
        rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
        ring
    _ = ∑ z, (F z * ∑ χ : AddChar G ℂ, χ (z - w)) / (Fintype.card G : ℂ) := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun z _ => ?_
        rw [← Finset.sum_div, ← Finset.mul_sum]
    _ = F w := by
        simp only [AddChar.sum_apply_eq_ite, sub_eq_zero, mul_ite, mul_zero]
        simp only [ite_div, zero_div, Finset.sum_ite_eq', mem_univ, if_true]
        field_simp

theorem box_bound (F : G → ℂ) (ε : ℝ) (hF : ∀ χ : AddChar G ℂ, ‖𝔼 z, χ z * F z‖ ≤ ε)
    (B : Finset G) (c : G) :
    ‖∑ a ∈ B, ∑ b ∈ B, F (c + a - b)‖ ≤ ε * ((Fintype.card G : ℝ) * (B.card : ℝ)) := by
  have hpars : ∑ χ : AddChar G ℂ, ‖∑ b ∈ B, χ b‖ ^ 2 = (Fintype.card G : ℝ) * (B.card : ℝ) := by
    have h : ∑ χ : AddChar G ℂ, (((‖∑ b ∈ B, χ b‖ ^ 2 : ℝ)) : ℂ) =
        (((Fintype.card G : ℝ) * (B.card : ℝ) : ℝ) : ℂ) := by
      calc ∑ χ : AddChar G ℂ, (((‖∑ b ∈ B, χ b‖ ^ 2 : ℝ)) : ℂ)
          = ∑ χ : AddChar G ℂ, ∑ a ∈ B, ∑ b ∈ B, χ (a - b) := by
            refine sum_congr rfl fun χ _ => ?_
            push_cast
            rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
            refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
            rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
        _ = ∑ a ∈ B, ∑ b ∈ B, ∑ χ : AddChar G ℂ, χ (a - b) := by
            rw [Finset.sum_comm]
            exact sum_congr rfl fun a _ => Finset.sum_comm
        _ = _ := by
            simp only [AddChar.sum_apply_eq_ite, sub_eq_zero, Finset.sum_ite_eq]
            rw [Finset.sum_congr rfl (fun a ha => if_pos ha), Finset.sum_const, nsmul_eq_mul]
            push_cast
            ring
    exact_mod_cast h
  calc ‖∑ a ∈ B, ∑ b ∈ B, F (c + a - b)‖
      = ‖∑ χ : AddChar G ℂ, (𝔼 z, χ z * F z) * (χ (-c) *
          ((starRingEnd ℂ) (∑ a ∈ B, χ a) * ∑ b ∈ B, χ b))‖ := by
        congr 1
        calc ∑ a ∈ B, ∑ b ∈ B, F (c + a - b)
            = ∑ a ∈ B, ∑ b ∈ B, ∑ χ : AddChar G ℂ, (𝔼 z, χ z * F z) * χ (-(c + a - b)) :=
              sum_congr rfl fun a _ => sum_congr rfl fun b _ => (inversion F _).symm
          _ = ∑ χ : AddChar G ℂ, ∑ a ∈ B, ∑ b ∈ B, (𝔼 z, χ z * F z) * χ (-(c + a - b)) := by
              refine (sum_congr rfl fun a _ => Finset.sum_comm).trans ?_
              exact Finset.sum_comm
          _ = _ := by
              refine sum_congr rfl fun χ _ => ?_
              rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine sum_congr rfl fun b _ => ?_
              rw [show -(c + a - b) = -c + (-a + b) by abel, AddChar.map_add_eq_mul,
                AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj χ a]
    _ ≤ ∑ χ : AddChar G ℂ, ε * ‖∑ b ∈ B, χ b‖ ^ 2 := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
        rw [norm_mul, norm_mul, norm_mul, char_norm, RCLike.norm_conj, one_mul, ← sq]
        exact mul_le_mul_of_nonneg_right (hF χ) (sq_nonneg _)
    _ = ε * ((Fintype.card G : ℝ) * (B.card : ℝ)) := by rw [← Finset.mul_sum, hpars]

theorem card_lt (N L : ℕ) [NeZero N] (hL : L ≤ N) :
    (univ.filter (fun x : ZMod N => x.val < L)).card = L := by
  have : univ.filter (fun x : ZMod N => x.val < L) = (range L).image (Nat.cast : ℕ → ZMod N) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_range]
    constructor
    · intro h
      exact ⟨x.val, h, ZMod.natCast_zmod_val x⟩
    · rintro ⟨n, hn, rfl⟩
      rwa [ZMod.val_natCast_of_lt (hn.trans_le hL)]
  rw [this, Finset.card_image_of_injOn, card_range]
  intro x hx y hy h
  have hx' := (mem_range.mp (mem_coe.mp hx)).trans_le hL
  have hy' := (mem_range.mp (mem_coe.mp hy)).trans_le hL
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt hx', ZMod.val_natCast_of_lt hy'] at this

end OMA.S27b

open Finset OMA.S27b in
open scoped BigOperators in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro k hk
  refine ⟨1 / (65 * k), by positivity, ?_⟩
  intro N hp
  have : NeZero N := ⟨hp.ne_zero⟩
  intro μ hN hμ hfree
  by_contra hcon
  have hall : ∀ χ : AddChar (ZMod N × ZMod N) ℂ,
      ‖𝔼 z, χ z * ((∏ j : Fin k, ((μ (z.1 + (j.val : ZMod N) * z.2).val : ℝ) : ℂ)) - 1)‖ ≤
        1 / (65 * k) := by
    intro χ
    by_contra h
    exact hcon ⟨χ, not_le.mp h⟩
  set L1 := N / 4 with hL1
  set L2 := N / (4 * k) with hL2
  have h4 : 4 * L1 ≤ N := Nat.mul_div_le N 4
  have h4k : 4 * k * L2 ≤ N := Nat.mul_div_le N (4 * k)
  have hkL2 : k * L2 ≤ N / 4 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    calc k * L2 * 4 = 4 * k * L2 := by ring
      _ ≤ N := h4k
  set B : Finset (ZMod N × ZMod N) :=
    (univ.filter (fun x : ZMod N => x.val < L1)) ×ˢ (univ.filter (fun x : ZMod N => x.val < L2))
    with hB
  have hBcard : B.card = L1 * L2 := by
    rw [hB, card_product, card_lt N L1 (by omega), card_lt N L2 (by
      have : L2 ≤ k * L2 := Nat.le_mul_of_pos_left _ (by omega)
      omega)]
  set c : ZMod N × ZMod N := ((L1 : ZMod N), (L2 : ZMod N)) with hc
  have hval : ∀ a ∈ B, ∀ b ∈ B,
      (∏ j : Fin k, ((μ ((c + a - b).1 + (j.val : ZMod N) * (c + a - b).2).val : ℝ) : ℂ)) - 1 = -1 := by
    intro a ha b hb
    have ha' := mem_product.mp ha
    have hb' := mem_product.mp hb
    have ha1 : a.1.val < L1 := (mem_filter.mp ha'.1).2
    have ha2 : a.2.val < L2 := (mem_filter.mp ha'.2).2
    have hb1 : b.1.val < L1 := (mem_filter.mp hb'.1).2
    have hb2 : b.2.val < L2 := (mem_filter.mp hb'.2).2
    have e1 : (c + a - b).1 = ((L1 + a.1.val - b.1.val : ℕ) : ZMod N) := by
      show (L1 : ZMod N) + a.1 - b.1 = _
      rw [Nat.cast_sub (by omega)]
      push_cast
      simp
    have e2 : (c + a - b).2 = ((L2 + a.2.val - b.2.val : ℕ) : ZMod N) := by
      show (L2 : ZMod N) + a.2 - b.2 = _
      rw [Nat.cast_sub (by omega)]
      push_cast
      simp
    rw [e1, e2]
    have hbound : ∀ j : ℕ, j < k →
        (L1 + a.1.val - b.1.val) + j * (L2 + a.2.val - b.2.val) < N := by
      intro j hj
      have h1 : L1 + a.1.val - b.1.val ≤ 2 * L1 - 1 := by omega
      have h2 : L2 + a.2.val - b.2.val ≤ 2 * L2 := by omega
      have h3 : j * (L2 + a.2.val - b.2.val) ≤ k * (2 * L2) :=
        Nat.mul_le_mul hj.le h2
      have h5 : 0 < L1 := by omega
      have h6 : k * (2 * L2) = 2 * (k * L2) := by ring
      omega
    obtain ⟨j, hj, hz⟩ : ∃ j, j < k ∧
        μ ((L1 + a.1.val - b.1.val) + j * (L2 + a.2.val - b.2.val)) = 0 := by
      by_contra hne
      apply hfree
      refine ⟨L1 + a.1.val - b.1.val, L2 + a.2.val - b.2.val, by omega, fun j hj => ⟨hbound j hj, ?_⟩⟩
      intro hzero
      exact hne ⟨j, hj, hzero⟩
    rw [Finset.prod_eq_zero (mem_univ (⟨j, hj⟩ : Fin k)), zero_sub]
    have e3 : ((L1 + a.1.val - b.1.val : ℕ) : ZMod N) +
        (((⟨j, hj⟩ : Fin k).val : ℕ) : ZMod N) * ((L2 + a.2.val - b.2.val : ℕ) : ZMod N) =
        (((L1 + a.1.val - b.1.val) + j * (L2 + a.2.val - b.2.val) : ℕ) : ZMod N) := by
      push_cast
      ring
    rw [e3, ZMod.val_natCast_of_lt (hbound j hj), hz]
    simp
  have hbox := box_bound
    (fun z : ZMod N × ZMod N =>
      (∏ j : Fin k, ((μ (z.1 + (j.val : ZMod N) * z.2).val : ℝ) : ℂ)) - 1)
    (1 / (65 * k)) hall B c
  have hsum : ∑ a ∈ B, ∑ b ∈ B,
      ((∏ j : Fin k, ((μ ((c + a - b).1 + (j.val : ZMod N) * (c + a - b).2).val : ℝ) : ℂ)) - 1) =
      -((B.card : ℂ) * (B.card : ℂ)) := by
    rw [Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => hval a ha b hb))]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsum, norm_neg, norm_mul, Complex.norm_natCast] at hbox
  simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul] at hbox
  rw [hBcard] at hbox
  have hNr : (64 * k : ℝ) ≤ N := by exact_mod_cast hN
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hL1r : (N : ℝ) / 8 ≤ L1 := by
    have h := Nat.lt_mul_div_succ N (show 0 < 4 by norm_num)
    have h' : (N : ℝ) < 4 * ((L1 : ℝ) + 1) := by
      rw [hL1]
      exact_mod_cast h
    nlinarith
  have hL2r : (N : ℝ) / (8 * k) ≤ L2 := by
    have h := Nat.lt_mul_div_succ N (show 0 < 4 * k by omega)
    have h' : (N : ℝ) < 4 * k * ((L2 : ℝ) + 1) := by
      rw [hL2]
      exact_mod_cast h
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hN0 : (0 : ℝ) < N := by nlinarith
  have hpos1 : (0 : ℝ) < L1 := lt_of_lt_of_le (div_pos hN0 (by norm_num)) hL1r
  have hpos2 : (0 : ℝ) < L2 := lt_of_lt_of_le (div_pos hN0 (by positivity)) hL2r
  have hBpos : (0 : ℝ) < ((L1 * L2 : ℕ) : ℝ) := by
    push_cast
    exact mul_pos hpos1 hpos2
  have h1 : ((L1 * L2 : ℕ) : ℝ) ≤ 1 / (65 * k) * ((N : ℝ) * N) := by
    have h1' : ((L1 * L2 : ℕ) : ℝ) * ((L1 * L2 : ℕ) : ℝ) ≤
        (1 / (65 * k) * ((N : ℝ) * N)) * ((L1 * L2 : ℕ) : ℝ) := by
      calc ((L1 * L2 : ℕ) : ℝ) * ((L1 * L2 : ℕ) : ℝ)
          ≤ 1 / (65 * k) * ((N : ℝ) * N * ((L1 * L2 : ℕ) : ℝ)) := hbox
        _ = _ := by ring
    exact le_of_mul_le_mul_right h1' hBpos
  have h2 : (N : ℝ) / 8 * ((N : ℝ) / (8 * k)) ≤ ((L1 * L2 : ℕ) : ℝ) := by
    push_cast
    exact mul_le_mul hL1r hL2r (by positivity) hpos1.le
  have h3 : (N : ℝ) / 8 * ((N : ℝ) / (8 * k)) = (N : ℝ) * N / (64 * k) := by
    field_simp
    ring
  have h4' : 1 / (65 * (k : ℝ)) * ((N : ℝ) * N) = (N : ℝ) * N / (65 * k) := by ring
  have h5 : (N : ℝ) * N / (65 * k) < (N : ℝ) * N / (64 * k) := by
    apply div_lt_div_of_pos_left (by positivity) (by positivity)
    nlinarith
  linarith
