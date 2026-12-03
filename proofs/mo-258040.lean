import OMAStatements.S_mo_258040

namespace OMA.X_mo_258040
open OMA.S_mo_258040 Polynomial Finset
open scoped ComplexConjugate

noncomputable def numerator (a : ℂ) : ℂ[X] := C (-conj a) * X + C 1
noncomputable def denominator (a : ℂ) : ℂ[X] := X - C a

noncomputable def equation {n : ℕ} (a : Fin n → ℂ) (c : ℂ) : ℂ[X] :=
  (∏ j, numerator (a j)) - C c * (∏ j, denominator (a j))

@[simp] lemma eval_num (a z : ℂ) :
    (numerator a).eval z = 1 - conj a * z := by simp [numerator]; ring

@[simp] lemma eval_den (a z : ℂ) : (denominator a).eval z = z - a := by simp [denominator]

@[simp] lemma eval_deriv_num (a z : ℂ) :
    (numerator a).derivative.eval z = -conj a := by simp [numerator]

@[simp] lemma eval_deriv_den (a z : ℂ) :
    (denominator a).derivative.eval z = 1 := by simp [denominator]

lemma product_eq_div {n : ℕ} (a : Fin n → ℂ) (z : ℂ) :
    B a z = (∏ j, (numerator (a j)).eval z) / (∏ j, (denominator (a j)).eval z) := by
  simp only [B, eval_num, eval_den, Finset.prod_div_distrib]

lemma num_ne_at_pole (a z : ℂ) (ha : 1 < ‖a‖) (hz : 1 < ‖z‖) :
    1 - conj a * z ≠ 0 := by
  intro h
  have he := congrArg norm (sub_eq_zero.mp h)
  rw [norm_one, norm_mul, Complex.norm_conj] at he
  have hlt : 1 < ‖a‖ * ‖z‖ := by nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hz)]
  exact hlt.ne he

lemma solution_iff_root {n : ℕ} (a : Fin n → ℂ) (c z : ℂ) (hc : c ≠ 0)
    (ha : ∀ j, 1 < ‖a j‖) :
    B a z = c ↔ (equation a c).IsRoot z := by
  rw [product_eq_div, IsRoot.def, equation, eval_sub, eval_mul, eval_C, eval_prod, eval_prod,
    sub_eq_zero]
  set d := ∏ j, (denominator (a j)).eval z
  by_cases hd : d = 0
  · have hnp : (∏ j, (numerator (a j)).eval z) ≠ 0 := by
      have hd' : (∏ j, (denominator (a j)).eval z) = 0 := hd
      obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hd'
      have he : z = a i := sub_eq_zero.mp (by simpa using hi)
      exact Finset.prod_ne_zero_iff.mpr (fun j _ => by
        simpa using num_ne_at_pole (a j) z (ha j) (he.symm ▸ ha i))
    simp only [hd, div_zero, mul_zero, iff_false_intro hc.symm, iff_false_intro hnp]
  · exact div_eq_iff hd

lemma square_comparison (a z : ℂ) :
    ‖1 - conj a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (‖a‖ ^ 2 - 1) * (‖z‖ ^ 2 - 1) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

lemma unit_solution {n : ℕ} (a : Fin n → ℂ) (hn : 0 < n) (ha : ∀ j, 1 < ‖a j‖)
    (c z : ℂ) (hc : ‖c‖ = 1) (hz : B a z = c) : ‖z‖ = 1 := by
  let r := fun j : Fin n => (1 - conj (a j) * z) / (z - a j)
  have hprod : (∏ j, r j) = c := hz
  have hc0 : c ≠ 0 := by
    intro he
    simp [he] at hc
  have hr (j : Fin n) : r j ≠ 0 := by
    intro hj
    exact hc0 (hprod.symm.trans (Finset.prod_eq_zero (mem_univ j) hj))
  have hd (j : Fin n) : 0 < ‖z - a j‖ := by
    apply norm_pos_iff.mpr
    intro he
    exact hr j (by simp [r, he])
  have hf (j : Fin n) : 0 < ‖a j‖ ^ 2 - 1 := by
    have h := pow_lt_pow_left₀ (ha j) zero_le_one (by decide : 2 ≠ 0)
    simpa using sub_pos.mpr h
  have hnorm : (∏ j, ‖r j‖) = 1 := by rw [← norm_prod, hprod, hc]
  have hN : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  rcases lt_trichotomy ‖z‖ 1 with hl | h | hh
  · have hs : ‖z‖ ^ 2 - 1 < 0 := by
      have h := pow_lt_pow_left₀ hl (norm_nonneg z) (by decide : 2 ≠ 0)
      simpa using sub_neg.mpr h
    have hlt (j : Fin n) : ‖r j‖ < 1 := by
      change ‖(1 - conj (a j) * z) / (z - a j)‖ < 1
      rw [norm_div, div_lt_one (hd j)]
      apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [← sub_neg, square_comparison]
      exact mul_neg_of_pos_of_neg (hf j) hs
    have hp := Finset.prod_lt_prod_of_nonempty (s := univ)
      (g := fun _ : Fin n => (1 : ℝ)) (fun j _ => norm_pos_iff.mpr (hr j)) (fun j _ => hlt j) hN
    simpa [hnorm] using hp
  · exact h
  · have hs : 0 < ‖z‖ ^ 2 - 1 := by
      have h := pow_lt_pow_left₀ hh zero_le_one (by decide : 2 ≠ 0)
      simpa using sub_pos.mpr h
    have hgt (j : Fin n) : 1 < ‖r j‖ := by
      change 1 < ‖(1 - conj (a j) * z) / (z - a j)‖
      rw [norm_div, lt_div_iff₀ (hd j), one_mul]
      apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [← sub_pos, square_comparison]
      exact mul_pos (hf j) hs
    have hp := Finset.prod_lt_prod_of_nonempty (s := univ)
      (f := fun _ : Fin n => (1 : ℝ)) (fun _ _ => zero_lt_one) (fun j _ => hgt j) hN
    simpa [hnorm] using hp

lemma equation_degree {n : ℕ} (a : Fin n → ℂ) (hn : 0 < n) (ha : ∀ j, 1 < ‖a j‖)
    (c : ℂ) (hc : ‖c‖ = 1) : (equation a c).natDegree = n := by
  have ha0 (j : Fin n) : -conj (a j) ≠ 0 := by
    apply norm_pos_iff.mp
    rw [norm_neg, Complex.norm_conj]
    exact zero_lt_one.trans (ha j)
  let p := ∏ j, numerator (a j)
  let q := ∏ j, denominator (a j)
  have hpdeg : p.natDegree = n := by
    unfold p
    rw [Polynomial.natDegree_prod _ _ (fun j _ => by
      have hh := leadingCoeff_linear (b := (1 : ℂ)) (ha0 j)
      exact leadingCoeff_ne_zero.mp (hh.trans_ne (ha0 j)))]
    simp only [numerator, natDegree_linear (ha0 _), sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hqdeg : q.natDegree = n := by
    unfold q denominator
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C (a j))]
    simp [denominator]
  have hplead : p.leadingCoeff = ∏ j, -conj (a j) := by
    unfold p
    rw [Polynomial.leadingCoeff_prod]
    exact prod_congr rfl fun j _ => leadingCoeff_linear (ha0 j)
  have hqlead : q.leadingCoeff = 1 := by
    unfold q
    rw [Polynomial.leadingCoeff_prod]
    simp [denominator, leadingCoeff_X_sub_C]
  have hpgt : 1 < ‖p.leadingCoeff‖ := by
    rw [hplead, norm_prod]
    simp only [norm_neg, Complex.norm_conj]
    have huniv : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
    simpa using Finset.prod_lt_prod_of_nonempty (s := univ)
      (f := fun _ : Fin n => (1 : ℝ)) (fun _ _ => zero_lt_one) (fun j _ => ha j) huniv
  change (p - C c * q).natDegree = n
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · simpa using natDegree_sub_le_of_le hpdeg.le ((natDegree_C_mul_le c q).trans hqdeg.le)
  · rw [coeff_sub, coeff_C_mul, ← hpdeg, coeff_natDegree, hpdeg, ← hqdeg, coeff_natDegree, hqlead, mul_one]
    intro h
    rw [sub_eq_zero.mp h, hc] at hpgt
    exact lt_irrefl _ hpgt

end OMA.X_mo_258040

namespace OMA.X_mo_258040
open OMA.S_mo_258040 Polynomial Finset
open scoped ComplexConjugate

lemma eval_derivative_product {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ι → ℂ[X]) (z : ℂ) (hp : ∀ i, (p i).eval z ≠ 0) :
    (derivative (∏ i, p i)).eval z =
      (∏ i, (p i).eval z) * ∑ i, (derivative (p i)).eval z / (p i).eval z := by
  rw [derivative_prod_finset]
  simp only [eval_finsetSum, eval_mul, eval_prod, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← Finset.mul_prod_erase univ (fun j => (p j).eval z) hi]
  field_simp [hp i]

lemma log_positive (a z : ℂ) (ha : 1 < ‖a‖) (hz : ‖z‖ = 1) :
    z * ((derivative (numerator a)).eval z / (numerator a).eval z -
      (derivative (denominator a)).eval z / (denominator a).eval z) =
      (((‖a‖ ^ 2 - 1) / ‖z - a‖ ^ 2 : ℝ) : ℂ) := by
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at hz
  have hza : z - a ≠ 0 := by
    intro h
    exact ha.ne (sub_eq_zero.mp h ▸ hz).symm
  have hzmul : z * conj z = 1 := by rw [Complex.mul_conj', hz]; norm_num
  have hnum : 1 - conj a * z = z * conj (z - a) := by
    rw [map_sub, mul_sub, hzmul]
    ring
  have hnum0 : 1 - conj a * z ≠ 0 := by
    rw [hnum]
    exact mul_ne_zero hz0 ((_root_.map_ne_zero (starRingEnd ℂ)).2 hza)
  have hprod : (1 - conj a * z) * (z - a) = z * (‖z - a‖ ^ 2 : ℝ) := by
    rw [hnum, mul_assoc, mul_comm (conj (z - a)), Complex.mul_conj', Complex.ofReal_pow]
  simp only [eval_num, eval_den, eval_deriv_num, eval_deriv_den]
  calc
    _ = z * ((((‖a‖ ^ 2 - 1 : ℝ) : ℂ)) / ((1 - conj a * z) * (z - a))) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, ← Complex.conj_mul']
      rw [div_sub_div _ _ hnum0 hza]
      congr 2
      ring
    _ = _ := by
      rw [hprod, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
      have hh : ((‖z - a‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_pos_iff.mpr hza).ne')
      field_simp [hz0, hh]

lemma derivative_nonzero {n : ℕ} (a : Fin n → ℂ) (hn : 0 < n) (ha : ∀ j, 1 < ‖a j‖)
    (c z : ℂ) (hc : ‖c‖ = 1) (hroot : (equation a c).IsRoot z) :
    (equation a c).derivative.eval z ≠ 0 := by
  have hc0 : c ≠ 0 := by intro h; simp [h] at hc
  have hz := unit_solution a hn ha c z hc ((solution_iff_root a c z hc0 ha).2 hroot)
  have hd (j : Fin n) : (denominator (a j)).eval z ≠ 0 := by
    rw [eval_den]
    intro hh
    have h := sub_eq_zero.mp hh
    rw [h] at hz
    exact (ha j).ne hz.symm
  have hp (j : Fin n) : (numerator (a j)).eval z ≠ 0 := by
    rw [eval_num]
    intro h
    have he := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one, norm_mul, Complex.norm_conj, hz, mul_one] at he
    exact (ha j).ne he
  have he : (∏ j, (numerator (a j)).eval z) =
      c * (∏ j, (denominator (a j)).eval z) := by
    simpa only [IsRoot.def, equation, eval_sub, eval_mul, eval_C, eval_prod, sub_eq_zero] using hroot
  let L := fun j : Fin n => (derivative (numerator (a j))).eval z / (numerator (a j)).eval z -
    (derivative (denominator (a j))).eval z / (denominator (a j)).eval z
  have hD : (equation a c).derivative.eval z =
      (∏ j, (numerator (a j)).eval z) * ∑ j, L j := by
    simp only [equation, derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add,
      eval_sub, eval_mul, eval_C]
    rw [eval_derivative_product _ _ hp, eval_derivative_product _ _ hd]
    simp only [L, sum_sub_distrib]
    rw [← mul_assoc, ← he]
    ring
  rw [hD]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => hp j) ?_
  intro hsum
  have hh : (∑ j : Fin n, (‖a j‖ ^ 2 - 1) / ‖z - a j‖ ^ 2) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_zero]
    have hcoefs (j : Fin n) : (((‖a j‖ ^ 2 - 1) / ‖z - a j‖ ^ 2 : ℝ) : ℂ) = z * L j :=
      (log_positive (a j) z (ha j) hz).symm
    simp_rw [hcoefs]
    rw [← Finset.mul_sum, hsum, mul_zero]
  have hL (j : Fin n) : 0 < (‖a j‖ ^ 2 - 1) / ‖z - a j‖ ^ 2 := by
    apply div_pos
    · have hs := pow_lt_pow_left₀ (ha j) zero_le_one (by decide : 2 ≠ 0)
      simpa using sub_pos.mpr hs
    · exact pow_pos (norm_pos_iff.mpr (by simpa using hd j)) _
  have hPos := Finset.sum_pos (s := univ) (fun j _ => hL j) (show (univ : Finset (Fin n)).Nonempty from
    ⟨⟨0, hn⟩, mem_univ _⟩)
  exact hPos.ne' hh

lemma count_unit_fiber {n : ℕ} (a : Fin n → ℂ) (hn : 0 < n) (ha : ∀ j, 1 < ‖a j‖)
    (c : ℂ) (hc : ‖c‖ = 1) : {z : ℂ | B a z = c}.ncard = n := by
  classical
  let p := equation a c
  have hp : p ≠ 0 := by
    intro h
    have he := equation_degree a hn ha c hc
    rw [← show p = equation a c from rfl, h, natDegree_zero] at he
    exact hn.ne' he.symm
  have hc0 : c ≠ 0 := by intro h; simp [h] at hc
  have hnd : p.roots.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro z
    rw [count_roots]
    by_contra! hz
    have hb := (one_lt_rootMultiplicity_iff_isRoot hp).mp hz
    exact derivative_nonzero a hn ha c z hc hb.1 hb.2
  have he : {z : ℂ | B a z = c} = (p.roots.toFinset : Set ℂ) := by
    ext z
    exact (solution_iff_root a c z hc0 ha).trans
      ((Finset.mem_coe.trans Multiset.mem_toFinset).trans (mem_roots hp)).symm
  rw [he, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup hnd,
    IsAlgClosed.card_roots_eq_natDegree]
  exact equation_degree a hn ha c hc

end OMA.X_mo_258040

theorem OMA.solution : type_of% @OMA.S_mo_258040.main := by
  intro n a hn ha c hsign
  have hc : ‖c‖ = 1 := by rcases hsign with rfl | rfl <;> simp
  exact ⟨fun z => OMA.X_mo_258040.unit_solution a hn ha c z hc,
    OMA.X_mo_258040.count_unit_fiber a hn ha c hc⟩
