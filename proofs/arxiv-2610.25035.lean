import OMAStatements.S_arxiv_2610_25035
import Mathlib

namespace Arxiv261025035

open Matrix

private lemma dotProduct_eigenvectorBasis {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i j : Fin n) :
    (⇑(hA.eigenvectorBasis i) : Fin n → ℝ) ⬝ᵥ (⇑(hA.eigenvectorBasis j) : Fin n → ℝ) =
      if i = j then 1 else 0 := by
  have h := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal i j
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simpa [dotProduct_comm] using h

private lemma bilinear_eigenbasis {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (u v : Fin n → ℝ) :
    u ⬝ᵥ (A *ᵥ v) =
      ∑ i : Fin n, hA.eigenvalues i *
        (u ⬝ᵥ (⇑(hA.eigenvectorBasis i) : Fin n → ℝ)) *
        (v ⬝ᵥ (⇑(hA.eigenvectorBasis i) : Fin n → ℝ)) := by
  let b := hA.eigenvectorBasis
  let eu : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u
  let ev : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hrepr_u : ∑ i : Fin n, (u ⬝ᵥ ⇑(b i)) • (⇑(b i) : Fin n → ℝ) = u := by
    have h := b.sum_repr' eu
    have hcoeff : ∀ i : Fin n, inner ℝ (b i) eu = u ⬝ᵥ ⇑(b i) := by
      intro i
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [eu]
    simp_rw [hcoeff] at h
    ext k
    have hk := congrFun (congrArg WithLp.ofLp h) k
    simpa [Finset.sum_apply, Pi.smul_apply, eu] using hk
  have hrepr_v : ∑ i : Fin n, (v ⬝ᵥ ⇑(b i)) • (⇑(b i) : Fin n → ℝ) = v := by
    have h := b.sum_repr' ev
    have hcoeff : ∀ i : Fin n, inner ℝ (b i) ev = v ⬝ᵥ ⇑(b i) := by
      intro i
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [ev]
    simp_rw [hcoeff] at h
    ext k
    have hk := congrFun (congrArg WithLp.ofLp h) k
    simpa [Finset.sum_apply, Pi.smul_apply, ev] using hk
  have hAv : A *ᵥ v = ∑ j : Fin n, (hA.eigenvalues j * (v ⬝ᵥ ⇑(b j))) • (⇑(b j) : Fin n → ℝ) := by
    conv_lhs => rw [← hrepr_v]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis j, smul_smul, mul_comm]
  rw [hAv, dotProduct_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [dotProduct_smul, smul_eq_mul]
  ring

private theorem proof_main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian),
    (∀ u v : Fin n → ℝ, u ⬝ᵥ u = 1 → v ⬝ᵥ v = 1 → u ⬝ᵥ v = 0 →
      (u ⬝ᵥ (A *ᵥ u)) * (v ⬝ᵥ (A *ᵥ v)) - (u ⬝ᵥ (A *ᵥ v)) ^ 2 ≤ 0) ↔
    ((Finset.univ.filter fun i => 0 < hA.eigenvalues i).card ≤ 1 ∧
      (Finset.univ.filter fun i => hA.eigenvalues i < 0).card ≤ 1) := by
  classical
  intro n A hA
  constructor
  · intro hsaddle
    constructor
    · by_contra hgt
      push Not at hgt
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hgt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      let u : Fin n → ℝ := ⇑(hA.eigenvectorBasis i)
      let v : Fin n → ℝ := ⇑(hA.eigenvectorBasis j)
      have huu : u ⬝ᵥ u = 1 := by simpa [u] using dotProduct_eigenvectorBasis hA i i
      have hvv : v ⬝ᵥ v = 1 := by simpa [v] using dotProduct_eigenvectorBasis hA j j
      have huv : u ⬝ᵥ v = 0 := by simpa [u, v, hij] using dotProduct_eigenvectorBasis hA i j
      have h1 := hsaddle u v huu hvv huv
      have hAu : u ⬝ᵥ (A *ᵥ u) = hA.eigenvalues i := by
        rw [hA.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, huu, mul_one]
      have hAv : v ⬝ᵥ (A *ᵥ v) = hA.eigenvalues j := by
        rw [hA.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul, hvv, mul_one]
      have hAuv : u ⬝ᵥ (A *ᵥ v) = 0 := by
        rw [hA.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul, huv, mul_zero]
      rw [hAu, hAv, hAuv] at h1
      nlinarith
    · by_contra hgt
      push Not at hgt
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hgt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      let u : Fin n → ℝ := ⇑(hA.eigenvectorBasis i)
      let v : Fin n → ℝ := ⇑(hA.eigenvectorBasis j)
      have huu : u ⬝ᵥ u = 1 := by simpa [u] using dotProduct_eigenvectorBasis hA i i
      have hvv : v ⬝ᵥ v = 1 := by simpa [v] using dotProduct_eigenvectorBasis hA j j
      have huv : u ⬝ᵥ v = 0 := by simpa [u, v, hij] using dotProduct_eigenvectorBasis hA i j
      have h1 := hsaddle u v huu hvv huv
      have hAu : u ⬝ᵥ (A *ᵥ u) = hA.eigenvalues i := by
        rw [hA.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, huu, mul_one]
      have hAv : v ⬝ᵥ (A *ᵥ v) = hA.eigenvalues j := by
        rw [hA.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul, hvv, mul_one]
      have hAuv : u ⬝ᵥ (A *ᵥ v) = 0 := by
        rw [hA.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul, huv, mul_zero]
      rw [hAu, hAv, hAuv] at h1
      nlinarith
  · rintro ⟨hpos, hneg⟩ u v _ _ _
    let Spos := Finset.univ.filter fun i : Fin n => 0 < hA.eigenvalues i
    let Sneg := Finset.univ.filter fun i : Fin n => hA.eigenvalues i < 0
    let x : Fin n → ℝ := fun i => u ⬝ᵥ ⇑(hA.eigenvectorBasis i)
    let y : Fin n → ℝ := fun i => v ⬝ᵥ ⇑(hA.eigenvectorBasis i)
    have hsplit : ∀ f : Fin n → ℝ,
        (∑ i : Fin n, hA.eigenvalues i * f i) =
          (∑ i ∈ Spos, hA.eigenvalues i * f i) + (∑ i ∈ Sneg, hA.eigenvalues i * f i) := by
      intro f
      have hdisj : Disjoint Spos Sneg := by
        rw [Finset.disjoint_filter]
        intro i _ h1 h2; linarith
      rw [← Finset.sum_union hdisj]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
      simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      push Not at hi
      have hzero : hA.eigenvalues i = 0 := le_antisymm hi.1 hi.2
      simp [hzero]
    have hcard_pos : ∃ (lp xp yp : ℝ), 0 ≤ lp ∧
        (∑ i ∈ Spos, hA.eigenvalues i * x i * x i) = lp * xp ^ 2 ∧
        (∑ i ∈ Spos, hA.eigenvalues i * y i * y i) = lp * yp ^ 2 ∧
        (∑ i ∈ Spos, hA.eigenvalues i * x i * y i) = lp * xp * yp := by
      rcases Finset.card_le_one.mp hpos |> fun h => Spos.eq_empty_or_nonempty with hE | ⟨ip, hip⟩
      · exact ⟨0, 0, 0, le_rfl, by simp [hE], by simp [hE], by simp [hE]⟩
      · have hS : Spos = {ip} := by
          ext i
          simp only [Finset.mem_singleton]
          exact ⟨fun hi => Finset.card_le_one.mp hpos i hi ip hip, fun hi => hi ▸ hip⟩
        have hlp : 0 < hA.eigenvalues ip := (Finset.mem_filter.mp hip).2
        refine ⟨hA.eigenvalues ip, x ip, y ip, hlp.le, ?_, ?_, ?_⟩
        · rw [hS, Finset.sum_singleton]; ring
        · rw [hS, Finset.sum_singleton]; ring
        · rw [hS, Finset.sum_singleton]
    have hcard_neg : ∃ (ln xn yn : ℝ), ln ≤ 0 ∧
        (∑ i ∈ Sneg, hA.eigenvalues i * x i * x i) = ln * xn ^ 2 ∧
        (∑ i ∈ Sneg, hA.eigenvalues i * y i * y i) = ln * yn ^ 2 ∧
        (∑ i ∈ Sneg, hA.eigenvalues i * x i * y i) = ln * xn * yn := by
      rcases Sneg.eq_empty_or_nonempty with hE | ⟨in_, hin⟩
      · exact ⟨0, 0, 0, le_rfl, by simp [hE], by simp [hE], by simp [hE]⟩
      · have hS : Sneg = {in_} := by
          ext i
          simp only [Finset.mem_singleton]
          exact ⟨fun hi => Finset.card_le_one.mp hneg i hi in_ hin, fun hi => hi ▸ hin⟩
        have hln : hA.eigenvalues in_ < 0 := (Finset.mem_filter.mp hin).2
        refine ⟨hA.eigenvalues in_, x in_, y in_, hln.le, ?_, ?_, ?_⟩
        · rw [hS, Finset.sum_singleton]; ring
        · rw [hS, Finset.sum_singleton]; ring
        · rw [hS, Finset.sum_singleton]
    obtain ⟨lp, xp, yp, hlp, hpxx, hpyy, hpxy⟩ := hcard_pos
    obtain ⟨ln, xn, yn, hln, hnxx, hnyy, hnxy⟩ := hcard_neg
    have h1 : u ⬝ᵥ (A *ᵥ u) = lp * xp ^ 2 + ln * xn ^ 2 := by
      rw [bilinear_eigenbasis hA u u]
      have hs := hsplit (fun i => x i * x i)
      simp_rw [mul_assoc] at hs ⊢
      have hpxx' : ∑ i ∈ Spos, hA.eigenvalues i * (x i * x i) = lp * xp ^ 2 := by
        simpa [mul_assoc] using hpxx
      have hnxx' : ∑ i ∈ Sneg, hA.eigenvalues i * (x i * x i) = ln * xn ^ 2 := by
        simpa [mul_assoc] using hnxx
      linarith
    have h2 : v ⬝ᵥ (A *ᵥ v) = lp * yp ^ 2 + ln * yn ^ 2 := by
      rw [bilinear_eigenbasis hA v v]
      have hs := hsplit (fun i => y i * y i)
      simp_rw [mul_assoc] at hs ⊢
      have hpyy' : ∑ i ∈ Spos, hA.eigenvalues i * (y i * y i) = lp * yp ^ 2 := by
        simpa [mul_assoc] using hpyy
      have hnyy' : ∑ i ∈ Sneg, hA.eigenvalues i * (y i * y i) = ln * yn ^ 2 := by
        simpa [mul_assoc] using hnyy
      linarith
    have h3 : u ⬝ᵥ (A *ᵥ v) = lp * xp * yp + ln * xn * yn := by
      rw [bilinear_eigenbasis hA u v]
      have hs := hsplit (fun i => x i * y i)
      simp_rw [mul_assoc] at hs ⊢
      have hpxy' : ∑ i ∈ Spos, hA.eigenvalues i * (x i * y i) = lp * xp * yp := by
        simpa [mul_assoc] using hpxy
      have hnxy' : ∑ i ∈ Sneg, hA.eigenvalues i * (x i * y i) = ln * xn * yn := by
        simpa [mul_assoc] using hnxy
      linarith
    rw [h1, h2, h3]
    have hid : (lp * xp ^ 2 + ln * xn ^ 2) * (lp * yp ^ 2 + ln * yn ^ 2) -
        (lp * xp * yp + ln * xn * yn) ^ 2 = lp * ln * (xp * yn - xn * yp) ^ 2 := by ring
    rw [hid]
    have hprod : lp * ln ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlp hln
    exact mul_nonpos_of_nonpos_of_nonneg hprod (sq_nonneg _)

end Arxiv261025035

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_25035.main := Arxiv261025035.proof_main
