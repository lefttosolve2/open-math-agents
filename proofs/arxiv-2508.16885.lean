import OMAStatements.S_arxiv_2508_16885
import Mathlib

open Polynomial

namespace Aux2508

instance fact7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩

lemma card_pts {E : Type} [Field E] [Fintype E] [DecidableEq E] (hE : ringChar E ≠ 2) (g : E → E) :
    (Nat.card {pt : E × E // pt.2 ^ 2 = g pt.1} : ℤ) = ∑ x : E, (quadraticChar E (g x) + 1) := by
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun (a b : E) => b ^ 2 = g a)),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← quadraticChar_card_sqrts hE (g x), Set.toFinset_card]
  exact congrArg _ (Fintype.card_congr (Equiv.refl _))

lemma sum_char_odd {E : Type} [Field E] [Fintype E] [DecidableEq E] (hE : ringChar E ≠ 2)
    (h3 : Fintype.card E % 4 = 3) (g : E → E) (hg : ∀ x, g (-x) = - g x) :
    ∑ x : E, quadraticChar E (g x) = 0 := by
  have h1 : quadraticChar E (-1) = -1 := by
    rw [quadraticChar_neg_one hE, ZMod.χ₄_nat_three_mod_four h3]
  have h2 : ∑ x : E, quadraticChar E (g x) = ∑ x : E, quadraticChar E (g (-x)) :=
    (Fintype.sum_equiv (Equiv.neg E) _ _ (fun x => rfl)).symm
  have h3' : ∑ x : E, quadraticChar E (g (-x)) = - ∑ x : E, quadraticChar E (g x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hg, ← neg_one_mul (g x), map_mul, h1, neg_one_mul]
  linarith

lemma sum_char_49 {E : Type} [Field E] [Fintype E] [DecidableEq E] [CharP E 7]
    (hc : Fintype.card E = 49) :
    ∑ x : E, quadraticChar E (x ^ 7 - x) = 42 := by
  have hE : ringChar E ≠ 2 := by rw [ringChar.eq E 7]; norm_num
  have key : ∀ x : E, quadraticChar E (x ^ 7 - x) = if x ^ 7 = x then 0 else 1 := by
    intro x
    split_ifs with h
    · rw [h, sub_self, MulChar.map_zero]
    · have hz : x ^ 7 - x ≠ 0 := sub_ne_zero.mpr h
      rw [quadraticChar_eq_pow_of_char_ne_two hE hz, hc]
      have h7 : (x ^ 7 - x) ^ 7 = -(x ^ 7 - x) := by
        rw [sub_pow_char, ← pow_mul]
        have h49 : x ^ (7 * 7) = x := by
          have := FiniteField.pow_card x
          rwa [hc] at this
        rw [h49]; ring
      have h6 : (x ^ 7 - x) ^ 6 = -1 := by
        have : (x ^ 7 - x) * (x ^ 7 - x) ^ 6 = (x ^ 7 - x) * (-1) := by
          rw [← pow_succ', h7]; ring
        exact mul_left_cancel₀ hz this
      have h24 : (x ^ 7 - x) ^ (49 / 2) = 1 := by
        have : (49 / 2 : ℕ) = 6 * 4 := by norm_num
        rw [this, pow_mul, h6]; norm_num
      rw [if_pos h24]
  have hcnt : (Finset.univ.filter fun x : E => x ^ 7 = x).card = 7 := by
    have h1 := Subfield.card_bot E 7
    rw [Nat.card_congr (Equiv.subtypeEquivRight
      (fun x => Subfield.mem_bot_iff_pow_eq_self E 7 (x := x))),
      Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    exact h1
  have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset E))
    (fun x : E => x ^ 7 = x)
  rw [hcnt, Finset.card_univ, hc] at hadd
  simp_rw [key]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (Finset.univ.filter fun x : E => ¬ x ^ 7 = x).card = 42 := by omega
  rw [this]; norm_num

lemma pc_eq (E : Type) [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod 7) E] [CharP E 7] :
    (OMA.S_arxiv_2508_16885.pointCount (ZMod 7) E (X ^ 7 - X) : ℤ)
      = Fintype.card E + ∑ x : E, quadraticChar E (x ^ 7 - x) + 1 := by
  have hE : ringChar E ≠ 2 := by rw [ringChar.eq E 7]; norm_num
  have hd : (X ^ 7 - X : (ZMod 7)[X]).natDegree = 7 :=
    FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod 7) (by norm_num)
  unfold OMA.S_arxiv_2508_16885.pointCount
  rw [if_pos hd]
  have := card_pts hE (fun x : E => x ^ 7 - x)
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, eval_sub, eval_pow, eval_X]
  push_cast
  rw [this, Finset.sum_add_distrib]
  simp [Finset.card_univ]
  ring

lemma pc_odd (E : Type) [Field E] [Finite E] [Algebra (ZMod 7) E] [CharP E 7] (n : ℕ)
    (hn : Nat.card E = n) (h3 : n % 4 = 3) :
    OMA.S_arxiv_2508_16885.pointCount (ZMod 7) E (X ^ 7 - X) = n + 1 := by
  classical
  have := Fintype.ofFinite E
  have hE : ringChar E ≠ 2 := by rw [ringChar.eq E 7]; norm_num
  rw [Nat.card_eq_fintype_card] at hn
  have h := pc_eq E
  rw [sum_char_odd hE (by rw [hn]; exact h3) (fun x : E => x ^ 7 - x) (fun x => by ring), hn] at h
  exact_mod_cast h

lemma pc_49 (E : Type) [Field E] [Finite E] [Algebra (ZMod 7) E] [CharP E 7]
    (hn : Nat.card E = 49) :
    OMA.S_arxiv_2508_16885.pointCount (ZMod 7) E (X ^ 7 - X) = 92 := by
  classical
  have := Fintype.ofFinite E
  rw [Nat.card_eq_fintype_card] at hn
  have h := pc_eq E
  rw [sum_char_49 hn, hn] at h
  exact_mod_cast h

end Aux2508

open Aux2508

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2508_16885.main) := by
  intro h
  have hF : Nat.card (ZMod 7) = 7 ^ 1 := by simp
  have h2 : Nat.card (GaloisField 7 2) = (Nat.card (ZMod 7)) ^ 2 := by
    rw [GaloisField.card 7 2 (by norm_num), Nat.card_zmod]
  have h3 : Nat.card (GaloisField 7 3) = (Nat.card (ZMod 7)) ^ 3 := by
    rw [GaloisField.card 7 3 (by norm_num), Nat.card_zmod]
  have hsep : (X ^ 7 - X : (ZMod 7)[X]).Separable := galois_poly_separable 7 7 (dvd_refl 7)
  have hd : (X ^ 7 - X : (ZMod 7)[X]).natDegree = 7 :=
    FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod 7) (by norm_num)
  have p1 := pc_odd (ZMod 7) 7 (Nat.card_zmod 7) (by norm_num)
  have p2 := pc_49 (GaloisField 7 2) (by rw [GaloisField.card 7 2 (by norm_num)]; norm_num)
  have p3 := pc_odd (GaloisField 7 3) 343
    (by rw [GaloisField.card 7 3 (by norm_num)]; norm_num) (by norm_num)
  have hs : ((Real.sqrt 7 : ℝ) : ℂ) ^ 2 = 7 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hz2 : ((Real.sqrt 7 : ℝ) * Complex.I : ℂ) ^ 2 = -7 := by
    rw [mul_pow, hs, Complex.I_sq]; ring
  have hz3 : ((Real.sqrt 7 : ℝ) * Complex.I : ℂ) ^ 3 = -7 * ((Real.sqrt 7 : ℝ) * Complex.I) := by
    rw [pow_succ, hz2]
  have hc : (starRingEnd ℂ) ((Real.sqrt 7 : ℝ) * Complex.I : ℂ)
      = -((Real.sqrt 7 : ℝ) * Complex.I) := by
    simp
  have key := h (ZMod 7) (GaloisField 7 2) (GaloisField 7 3) 7 1 2 (by norm_num) (by decide)
    (by norm_num) (by norm_num) hF h2 h3 (X ^ 7 - X) hsep (Or.inl hd)
    (fun _ => (Real.sqrt 7 : ℂ) * Complex.I) ?_ ?_ ?_ ?_ (fun _ => 14) (fun _ _ _ => le_rfl) ?_
    (fun _ => ⟨2, by norm_num⟩)
  · exact key (Or.inr ⟨by norm_num, by norm_num⟩)
  · intro i
    rw [map_mul, Complex.normSq_I, mul_one, Complex.normSq_ofReal,
      Real.mul_self_sqrt (by norm_num), Nat.card_zmod]
    norm_num
  · rw [p1, Nat.card_zmod]
    simp only [OMA.S_arxiv_2508_16885.powerSum, Fin.sum_univ_three, hc]
    push_cast; ring
  · rw [p2, Nat.card_zmod]
    simp only [OMA.S_arxiv_2508_16885.powerSum, Fin.sum_univ_three, hc, neg_sq, hz2]
    push_cast; ring
  · rw [p3, Nat.card_zmod]
    simp only [OMA.S_arxiv_2508_16885.powerSum, Fin.sum_univ_three, hc, Odd.neg_pow (by decide : Odd 3), hz3]
    push_cast; ring
  · intro i
    simp only [hc, neg_sq, hz2]
    push_cast; ring
