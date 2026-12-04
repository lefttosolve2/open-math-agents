import OMAStatements.S_mo_43826
import Mathlib

open Polynomial PowerSeries

namespace OMA_mo_43826

private lemma reverse_coeff_eq {f : Polynomial (ZMod 2)} (j : ℕ) :
    f.reverse.coeff j = if j ≤ f.natDegree then f.coeff (f.natDegree - j) else 0 := by
  rw [Polynomial.coeff_reverse]
  split_ifs with h
  · rw [Polynomial.revAt_le h]
  · have hgt : f.natDegree < j := Nat.lt_of_not_ge h
    have hrev : Polynomial.revAt f.natDegree j = j := by
      change (if j ≤ f.natDegree then f.natDegree - j else j) = j
      rw [if_neg h]
    rw [hrev]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hgt

private lemma monic_of_irreducible_zmod2 {f : Polynomial (ZMod 2)} (hf : Irreducible f) :
    f.Monic := by
  have hne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf.ne_zero
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) f.leadingCoeff with h | h
  · exact absurd h hne
  · exact h

private lemma reverse_coeff_zero {f : Polynomial (ZMod 2)} (hf : f.Monic) :
    f.reverse.coeff 0 = 1 := by
  rw [reverse_coeff_eq 0, if_pos (Nat.zero_le _), Nat.sub_zero]
  exact hf

private lemma repr_mk_of_coeff_zero {f : Polynomial (ZMod 2)} (hf : f.Monic)
    {p : Polynomial (ZMod 2)} (hp : ∀ j, f.natDegree ≤ j → p.coeff j = 0)
    (i : Fin (AdjoinRoot.powerBasis hf.ne_zero).dim) :
    (AdjoinRoot.powerBasis hf.ne_zero).basis.repr (AdjoinRoot.mk f p) i = p.coeff i.val := by
  let pb := AdjoinRoot.powerBasis hf.ne_zero
  have hdim : pb.dim = f.natDegree := AdjoinRoot.powerBasis_dim hf.ne_zero
  have hp_eq : p = ∑ j : Fin pb.dim, Polynomial.C (p.coeff j.val) * Polynomial.X ^ j.val := by
    ext k
    rw [Polynomial.finset_sum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hk : k < pb.dim
    · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin pb.dim)]
      · simp
      · intro j _ hj
        rw [if_neg]
        intro heq
        exact hj (Fin.ext heq.symm)
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [hp k (by omega), Finset.sum_eq_zero]
      intro j _
      rw [if_neg]
      omega
  have hmk : AdjoinRoot.mk f p = ∑ j : Fin pb.dim, p.coeff j.val • pb.basis j := by
    conv_lhs => rw [hp_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, pb.basis_eq_pow,
      AdjoinRoot.powerBasis_gen, Algebra.smul_def]
    rfl
  change pb.basis.repr (AdjoinRoot.mk f p) i = p.coeff i.val
  rw [hmk, map_sum]
  simp only [map_smul, pb.basis.repr_self, Finsupp.coe_finsetSum, Finsupp.coe_smul,
    Finset.sum_apply, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [if_neg hj]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma trace_mk_eq_sum {f : Polynomial (ZMod 2)} (hf : f.Monic) (q : Polynomial (ZMod 2)) :
    Algebra.trace (ZMod 2) (AdjoinRoot f) (AdjoinRoot.mk f q) =
      ∑ i : Fin (AdjoinRoot.powerBasis hf.ne_zero).dim,
        (AdjoinRoot.powerBasis hf.ne_zero).basis.repr
          (AdjoinRoot.mk f (q * Polynomial.X ^ i.val)) i := by
  let pb := AdjoinRoot.powerBasis hf.ne_zero
  rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace (ZMod 2) pb.basis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change pb.basis.repr (AdjoinRoot.mk f q * pb.basis i) i = _
  rw [pb.basis_eq_pow, AdjoinRoot.powerBasis_gen, ← AdjoinRoot.mk_X, ← map_pow, ← map_mul]

private lemma coeff_X_mul_derivative (p : Polynomial (ZMod 2)) (k : ℕ) :
    (Polynomial.X * p.derivative).coeff k = (k : ZMod 2) * p.coeff k := by
  cases k with
  | zero => simp
  | succ m =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast
    ring

private lemma newton_trace_identity {f : Polynomial (ZMod 2)} (hf : f.Monic) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1),
      f.reverse.coeff j * Algebra.trace (ZMod 2) (AdjoinRoot f) (AdjoinRoot.mk f (Polynomial.X ^ (k - j))) =
    (f.natDegree : ZMod 2) * f.reverse.coeff k - (k : ZMod 2) * f.reverse.coeff k := by
  let n := f.natDegree
  let pb := AdjoinRoot.powerBasis hf.ne_zero
  have hdim : pb.dim = n := AdjoinRoot.powerBasis_dim hf.ne_zero
  let g : Polynomial (ZMod 2) :=
    ∑ j ∈ Finset.range (k + 1), Polynomial.C (f.reverse.coeff j) * Polynomial.X ^ (k - j)
  have hlhs : ∑ j ∈ Finset.range (k + 1),
      f.reverse.coeff j * Algebra.trace (ZMod 2) (AdjoinRoot f) (AdjoinRoot.mk f (Polynomial.X ^ (k - j))) =
      Algebra.trace (ZMod 2) (AdjoinRoot f) (AdjoinRoot.mk f g) := by
    simp only [g, map_sum, map_mul, AdjoinRoot.mk_C]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show AdjoinRoot.of f (f.reverse.coeff j) * AdjoinRoot.mk f (Polynomial.X ^ (k - j)) =
      f.reverse.coeff j • AdjoinRoot.mk f (Polynomial.X ^ (k - j)) from (Algebra.smul_def _ _).symm,
      map_smul, smul_eq_mul]
  rw [hlhs]
  have hf_rev_sum : f = ∑ j ∈ Finset.range (n + 1),
      Polynomial.C (f.reverse.coeff j) * Polynomial.X ^ (n - j) := by
    ext m
    rw [Polynomial.finset_sum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hm : m ≤ n
    · rw [Finset.sum_eq_single (n - m)]
      · rw [if_pos (by omega), reverse_coeff_eq, if_pos (by omega)]
        congr 1; omega
      · intro j hj hne
        rw [Finset.mem_range] at hj
        rw [if_neg]; omega
      · intro hnot
        exfalso; apply hnot; rw [Finset.mem_range]; omega
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Finset.sum_eq_zero]
      intro j hj
      rw [Finset.mem_range] at hj
      rw [if_neg]; omega
  by_cases hkn : k ≤ n
  · -- 0 ≤ k ≤ n
    let h : Polynomial (ZMod 2) :=
      ∑ j ∈ Finset.Ico (k + 1) (n + 1), Polynomial.C (f.reverse.coeff j) * Polynomial.X ^ (n - j)
    have hf_split : f = Polynomial.X ^ (n - k) * g + h := by
      rw [hf_rev_sum]
      have hrange : Finset.range (n + 1) = Finset.range (k + 1) ∪ Finset.Ico (k + 1) (n + 1) := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Ico (k + 1) (n + 1)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      rw [hrange, Finset.sum_union hdisj]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hexp : (n - k) + (k - j) = n - j := by omega
      calc Polynomial.C (f.reverse.coeff j) * Polynomial.X ^ (n - j)
          = Polynomial.C (f.reverse.coeff j) * (Polynomial.X ^ (n - k) * Polynomial.X ^ (k - j)) := by
            rw [← pow_add, hexp]
        _ = Polynomial.X ^ (n - k) * (Polynomial.C (f.reverse.coeff j) * Polynomial.X ^ (k - j)) := by
            ring
    have hg_coeff_zero : ∀ d, k < d → g.coeff d = 0 := by
      intro d hd
      rw [Polynomial.finset_sum_coeff]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
    have hg_coeff_zero_at_0 : g.coeff 0 = f.reverse.coeff k := by
      rw [Polynomial.finset_sum_coeff]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j hj hne
        rw [Finset.mem_range] at hj
        rw [if_neg]; omega
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hnot
    have hh_coeff_zero : ∀ d, n - k ≤ d → h.coeff d = 0 := by
      intro d hd
      rw [Polynomial.finset_sum_coeff]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
    rw [trace_mk_eq_sum hf g]
    have hterm : ∀ i : Fin pb.dim,
        pb.basis.repr (AdjoinRoot.mk f (g * Polynomial.X ^ i.val)) i =
        if i.val < n - k then f.reverse.coeff k else 0 := by
      intro i
      have hi_lt : i.val < n := hdim ▸ i.isLt
      split_ifs with hilt
      · rw [repr_mk_of_coeff_zero hf]
        · rw [Polynomial.coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, hg_coeff_zero_at_0]
        · intro d hd
          rw [Polynomial.coeff_mul_X_pow']
          split_ifs with hdi
          · exact hg_coeff_zero (d - i.val) (by omega)
          · rfl
      · let m := i.val - (n - k)
        have hm_eq : i.val = (n - k) + m := by omega
        have hmk_eq : AdjoinRoot.mk f (g * Polynomial.X ^ i.val) =
            AdjoinRoot.mk f (-h * Polynomial.X ^ m) := by
          have hpoly : g * Polynomial.X ^ i.val = f * Polynomial.X ^ m + (-h * Polynomial.X ^ m) := by
            rw [hm_eq, pow_add, hf_split]; ring
          rw [hpoly, map_add, map_mul, AdjoinRoot.mk_self, zero_mul, zero_add]
        rw [hmk_eq, repr_mk_of_coeff_zero hf]
        · rw [Polynomial.coeff_mul_X_pow']
          split_ifs with him
          · rw [Polynomial.coeff_neg, hh_coeff_zero (i.val - m) (by omega), neg_zero]
          · rfl
        · intro d hd
          rw [Polynomial.coeff_mul_X_pow']
          split_ifs with hdm
          · rw [Polynomial.coeff_neg, hh_coeff_zero (d - m) (by omega), neg_zero]
          · rfl
    refine (Finset.sum_congr rfl fun i _ => hterm i).trans ?_
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun i : Fin pb.dim => i.val < n - k).card = n - k := by
      have hbi : (Finset.univ.filter fun i : Fin pb.dim => i.val < n - k).card =
          (Finset.range (n - k)).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter] at hi
          exact Finset.mem_range.mpr hi.2
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro a ha
          rw [Finset.mem_range] at ha
          refine ⟨⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
      rw [hbi, Finset.card_range]
    rw [hcard, Nat.cast_sub hkn]
    ring
  · -- k > n
    have hkn' : n < k := Nat.lt_of_not_ge hkn
    have hg_eq : g = Polynomial.X ^ (k - n) * f := by
      rw [hf_rev_sum, Finset.mul_sum]
      have hrange : Finset.range (k + 1) = Finset.range (n + 1) ∪ Finset.Ico (n + 1) (k + 1) := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (n + 1)) (Finset.Ico (n + 1) (k + 1)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      dsimp only [g]
      rw [hrange, Finset.sum_union hdisj]
      have htail : ∑ j ∈ Finset.Ico (n + 1) (k + 1),
          Polynomial.C (f.reverse.coeff j) * Polynomial.X ^ (k - j) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        rw [reverse_coeff_eq, if_neg (by omega), map_zero, zero_mul]
      rw [htail, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hexp : (k - n) + (n - j) = k - j := by omega
      calc Polynomial.C (f.reverse.coeff j) * Polynomial.X ^ (k - j)
          = Polynomial.C (f.reverse.coeff j) * (Polynomial.X ^ (k - n) * Polynomial.X ^ (n - j)) := by
            rw [← pow_add, hexp]
        _ = Polynomial.X ^ (k - n) * (Polynomial.C (f.reverse.coeff j) * Polynomial.X ^ (n - j)) := by
            ring
    rw [hg_eq, map_mul, AdjoinRoot.mk_self, mul_zero, map_zero]
    rw [reverse_coeff_eq k, if_neg hkn]
    ring

end OMA_mo_43826

theorem OMA.solution : type_of% @OMA.S_mo_43826.main := by
  intro a f hf
  have hmon : f.Monic := OMA_mo_43826.monic_of_irreducible_zmod2 hf
  let n : ℕ := f.natDegree
  let T : PowerSeries (ZMod 2) :=
    PowerSeries.mk fun k => Algebra.trace (ZMod 2) (AdjoinRoot f) (AdjoinRoot.mk f (Polynomial.X ^ k))
  let r : Polynomial (ZMod 2) := PowerSeries.trunc (a.natDegree + 1) (f.reverse : PowerSeries (ZMod 2))
  let series : PowerSeries (ZMod 2) :=
    PowerSeries.C (n : ZMod 2) -
      PowerSeries.X * (r.derivative : PowerSeries (ZMod 2)) * (r : PowerSeries (ZMod 2))⁻¹
  have hr_coeff : ∀ i ≤ a.natDegree, r.coeff i = f.reverse.coeff i := by
    intro i hi
    dsimp only [r]
    rw [PowerSeries.coeff_trunc, if_pos (Nat.lt_succ_of_le hi), Polynomial.coeff_coe]
  have hr0 : r.coeff 0 = 1 := by
    rw [hr_coeff 0 (Nat.zero_le _), OMA_mo_43826.reverse_coeff_zero hmon]
  have hr_ne : PowerSeries.constantCoeff (r : PowerSeries (ZMod 2)) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, hr0]
    exact one_ne_zero
  have hr_mul_series : (r : PowerSeries (ZMod 2)) * series =
      PowerSeries.C (n : ZMod 2) * (r : PowerSeries (ZMod 2)) -
        PowerSeries.X * (r.derivative : PowerSeries (ZMod 2)) := by
    dsimp only [series]
    have hinv : (r : PowerSeries (ZMod 2)) * (r : PowerSeries (ZMod 2))⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel (r : PowerSeries (ZMod 2)) hr_ne
    calc (r : PowerSeries (ZMod 2)) *
          (PowerSeries.C (n : ZMod 2) -
            PowerSeries.X * (r.derivative : PowerSeries (ZMod 2)) * (r : PowerSeries (ZMod 2))⁻¹)
        = PowerSeries.C (n : ZMod 2) * (r : PowerSeries (ZMod 2)) -
          PowerSeries.X * (r.derivative : PowerSeries (ZMod 2)) *
            ((r : PowerSeries (ZMod 2)) * (r : PowerSeries (ZMod 2))⁻¹) := by ring
      _ = PowerSeries.C (n : ZMod 2) * (r : PowerSeries (ZMod 2)) -
          PowerSeries.X * (r.derivative : PowerSeries (ZMod 2)) := by rw [hinv, mul_one]
  have hcoeff_eq : ∀ i, i ≤ a.natDegree → PowerSeries.coeff i T = PowerSeries.coeff i series := by
    intro i
    induction i using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have hS_eq := congrArg (PowerSeries.coeff k) hr_mul_series
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun j l => PowerSeries.coeff j (r : PowerSeries (ZMod 2)) * PowerSeries.coeff l series),
        map_sub, PowerSeries.coeff_C_mul, Polynomial.coeff_coe] at hS_eq
      have hderiv_k : PowerSeries.coeff k (PowerSeries.X * (r.derivative : PowerSeries (ZMod 2))) =
          (k : ZMod 2) * r.coeff k := by
        have hcoe : PowerSeries.X * (r.derivative : PowerSeries (ZMod 2)) =
            ((Polynomial.X * r.derivative : Polynomial (ZMod 2)) : PowerSeries (ZMod 2)) := by
          simp
        rw [hcoe, Polynomial.coeff_coe, OMA_mo_43826.coeff_X_mul_derivative]
      rw [hderiv_k] at hS_eq
      have hT_eq : ∑ j ∈ Finset.range (k + 1), r.coeff j * PowerSeries.coeff (k - j) T =
          (n : ZMod 2) * r.coeff k - (k : ZMod 2) * r.coeff k := by
        rw [hr_coeff k hk]
        have hsum_congr : ∑ j ∈ Finset.range (k + 1), r.coeff j * PowerSeries.coeff (k - j) T =
            ∑ j ∈ Finset.range (k + 1),
              f.reverse.coeff j * Algebra.trace (ZMod 2) (AdjoinRoot f) (AdjoinRoot.mk f (Polynomial.X ^ (k - j))) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          rw [hr_coeff j (by omega)]
          simp [T]
        rw [hsum_congr]
        exact OMA_mo_43826.newton_trace_identity hmon k
      have hsum_eq : ∑ j ∈ Finset.range (k + 1), r.coeff j * PowerSeries.coeff (k - j) T =
          ∑ j ∈ Finset.range (k + 1), r.coeff j * PowerSeries.coeff (k - j) series := by
        rw [hT_eq, ← hS_eq]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Polynomial.coeff_coe]
      rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hsum_eq
      have htail_eq : ∑ j ∈ Finset.range k, r.coeff (j + 1) * PowerSeries.coeff (k - (j + 1)) T =
          ∑ j ∈ Finset.range k, r.coeff (j + 1) * PowerSeries.coeff (k - (j + 1)) series := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [ih (k - (j + 1)) (by omega) (by omega)]
      rw [htail_eq, hr0, Nat.sub_zero, one_mul, one_mul] at hsum_eq
      exact add_left_cancel hsum_eq
  unfold OMA.S_mo_43826.traceFromReciprocal
  change Algebra.trace (ZMod 2) (AdjoinRoot f) (AdjoinRoot.mk f a) =
    ∑ i ∈ Finset.range (a.natDegree + 1), a.coeff i * PowerSeries.coeff i series
  have ha_eq : a = ∑ i ∈ Finset.range (a.natDegree + 1), Polynomial.C (a.coeff i) * Polynomial.X ^ i :=
    a.as_sum_range_C_mul_X_pow
  conv_lhs => rw [ha_eq]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [map_mul, AdjoinRoot.mk_C,
    show AdjoinRoot.of f (a.coeff i) * AdjoinRoot.mk f (Polynomial.X ^ i) =
      a.coeff i • AdjoinRoot.mk f (Polynomial.X ^ i) from (Algebra.smul_def _ _).symm,
    map_smul, smul_eq_mul, ← hcoeff_eq i (by omega)]
  simp [T]
