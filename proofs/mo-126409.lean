import OMAStatements.S_mo_126409

open Finset Complex
open scoped BigOperators ComplexConjugate
open OMA.S_mo_126409

private lemma fourier_char_sum {n : ℕ} [NeZero n] (k : ZMod n) :
    (∑ j : ZMod n, ZMod.stdAddChar (j * k)) = if k = 0 then (n : ℂ) else 0 := by
  split_ifs with hk
  · simp [hk]
  · simpa only [mul_comm] using (show (∑ j, ZMod.stdAddChar (k * j)) = 0 from
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n hk))

private lemma conj_char {n : ℕ} [NeZero n] (k : ZMod n) :
    conj (ZMod.stdAddChar k) = ZMod.stdAddChar (-k) := by
  rw [AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply, ← Circle.coe_inv, Circle.coe_inv_eq_conj]

private lemma hat_sum {n : ℕ} [NeZero n] (h : ZMod n → Circle) :
    (∑ a, hat h a) = (h 0 : ℂ) := by
  have H := congrFun (ZMod.dft.apply_symm_apply (fun j => (h j : ℂ))) 0
  simpa only [ZMod.dft_apply_zero, hat] using H

-- Pair the inverse transform with its conjugate and use Fourier inversion.
private lemma hat_energy {n : ℕ} [NeZero n] (h : ZMod n → Circle) :
    (∑ a, normSq (hat h a)) = 1 := by
  have H (j : ZMod n) :
      (∑ a, conj (hat h a) * ZMod.stdAddChar (j * a)) = conj (h j : ℂ) := by
    have hj := congrFun (ZMod.dft.apply_symm_apply (fun k => (h k : ℂ))) j
    rw [ZMod.dft_apply] at hj
    change (∑ a, ZMod.stdAddChar (-(a * j)) * hat h a) = _ at hj
    rw [← hj, map_sum]
    apply sum_congr rfl
    intro a _
    rw [map_mul (starRingEnd ℂ), conj_char, neg_neg, mul_comm a j, mul_comm]
  apply Complex.ofReal_injective
  push_cast
  simp_rw [normSq_eq_conj_mul_self]
  calc
    _ = ∑ a, conj (hat h a) *
        ((n : ℂ)⁻¹ * ∑ j, ZMod.stdAddChar (j * a) * (h j : ℂ)) := by
      refine sum_congr rfl fun a _ => congrArg (fun z => conj (hat h a) * z) ?_
      rw [hat, ZMod.invDFT_apply]
      simp only [smul_eq_mul]
    _ = (n : ℂ)⁻¹ * ∑ a, ∑ j, conj (hat h a) * ZMod.stdAddChar (j * a) * (h j : ℂ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      rw [mul_left_comm (conj (hat h a))]
      congr 1
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by
      rw [sum_comm]
      simp_rw [← sum_mul, H, ← normSq_eq_conj_mul_self, Circle.normSq_coe]
      simp [NeZero.ne (n : ℂ)]

private lemma square_sum {ι : Type*} (z : ι → ℂ) (A : Finset ι) :
    normSq (∑ a ∈ A, z a) = ∑ a ∈ A, ∑ b ∈ A, (z a * conj (z b)).re := by
  calc
    _ = ((∑ a ∈ A, z a) * conj (∑ b ∈ A, z b)).re := by rw [Complex.mul_conj]; simp
    _ = _ := by
      simp only [map_sum, sum_mul, mul_sum, ← Complex.reCLM_apply]
      rw [sum_comm]

private lemma subset_average {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℂ) (hz : ∑ a, normSq (z a) = 1) (hfull : normSq (∑ a, z a) = 1)
    (r : ℕ) (hr : 1 ≤ r) :
    (∑ A ∈ (univ : Finset ι).powersetCard r, normSq (∑ a ∈ A, z a)) =
      ((Fintype.card ι - 1).choose (r - 1) : ℝ) := by
  let N := Fintype.card ι
  let F := (univ : Finset ι).powersetCard r
  let c : ℝ := ((N - 1).choose (r - 1) : ℝ)
  let d : ℝ := if 2 ≤ r then ((N - 2).choose (r - 2) : ℝ) else 0
  -- A diagonal term occurs in c subsets and each off-diagonal term occurs in d subsets.
  let w (a b : ι) := (z a * conj (z b)).re
  have hdiag (a : ι) : w a a = normSq (z a) := by
    dsimp only [w]
    rw [Complex.mul_conj, ofReal_re]
  have hweight (a b : ι) :
      (∑ A ∈ F, if a ∈ A ∧ b ∈ A then w a b else 0) =
        d * w a b + (if a = b then (c - d) * w a b else 0) := by
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    by_cases hab : a = b
    · subst b
      have hf : F.filter (fun A => a ∈ A ∧ a ∈ A) = F.filter (({a} : Finset ι) ⊆ ·) := by
        ext A; simp
      rw [hf, card_filter_powersetCard_subset _ _ _ (subset_univ _)]
      simp only [card_univ, card_singleton, if_true, c, N]
      ring
      simpa using hr
    · rw [if_neg hab, add_zero]
      by_cases h2 : 2 ≤ r
      · have hf : F.filter (fun A => a ∈ A ∧ b ∈ A) =
            F.filter (({a, b} : Finset ι) ⊆ ·) := by
          ext A; simp [insert_subset_iff]
        rw [hf, card_filter_powersetCard_subset _ _ _ (subset_univ _)]
        all_goals simp [d, N, h2, card_insert_of_notMem, hab]
      · have hf : F.filter (fun A => a ∈ A ∧ b ∈ A) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro A hA
          obtain ⟨hAF, ha, hb⟩ := mem_filter.mp hA
          have hc := card_le_card (show ({a, b} : Finset ι) ⊆ A by exact insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩)
          have hc' : ({a, b} : Finset ι).card = 2 := by simp [card_insert_of_notMem, hab]
          rw [hc', mem_powersetCard_univ.mp hAF] at hc
          exact h2 hc
        simp [hf, d, h2]
  have hExtend (A : Finset ι) :
      normSq (∑ a ∈ A, z a) = ∑ a, ∑ b, if a ∈ A ∧ b ∈ A then w a b else 0 := by
    rw [square_sum]
    have h (a : ι) :
        (∑ b, if a ∈ A ∧ b ∈ A then w a b else 0) =
          if a ∈ A then ∑ b ∈ A, w a b else 0 := by
      by_cases ha : a ∈ A
      · simp only [ha, true_and, if_true]
        rw [← sum_filter]
        simp
      · simp [ha]
    simp_rw [h]
    rw [← sum_filter]
    simp only [filter_mem_eq_inter, univ_inter, w]
  have htotal : (∑ a, ∑ b, w a b) = 1 := (square_sum z univ).symm.trans hfull
  change (∑ A ∈ F, normSq (∑ a ∈ A, z a)) = c
  simp_rw [hExtend]
  rw [sum_comm]
  simp_rw [sum_comm (s := F), hweight, sum_add_distrib, ← mul_sum]
  simp only [htotal, mul_one, sum_ite_eq, mem_univ, if_true, hdiag]
  rw [← mul_sum, hz, mul_one]
  ring

private lemma max_lower {n : ℕ} [NeZero n] (r : ℕ) (hrn : r ≤ n)
    (h : ZMod n → Circle) : Real.sqrt ((r : ℝ) / n) ≤ maxSum h r hrn := by
  let F := (univ : Finset (ZMod n)).powersetCard r
  have hF : F.Nonempty := powersetCard_nonempty.mpr (by simpa using hrn)
  have hbound (A : Finset (ZMod n)) (hA : A ∈ F) :
      ‖∑ a ∈ A, hat h a‖ ≤ maxSum h r hrn := by
    unfold maxSum
    exact le_sup' (fun T : Finset (ZMod n) => ‖∑ a ∈ T, hat h a‖) hA
  have hM : 0 ≤ maxSum h r hrn := by
    obtain ⟨A, hA⟩ := hF
    exact (norm_nonneg _).trans (hbound A hA)
  by_cases hr : r = 0
  · simpa [hr] using hM
  have hrpos : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hsum := subset_average (hat h) (hat_energy h)
    (by rw [hat_sum, Circle.normSq_coe]) r hrpos
  have havg : (∑ A ∈ F, normSq (∑ a ∈ A, hat h a)) =
      (F.card : ℝ) * ((r : ℝ) / n) := by
    have hcount : n * (n - 1).choose (r - 1) = n.choose r * r := by
      conv_lhs => congr; rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))]
      rw [Nat.add_one_mul_choose_eq, Nat.sub_add_cancel hrpos,
        Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))]
    rw [show F.card = n.choose r by simp [F, card_powersetCard, ZMod.card]]
    rw [show (∑ A ∈ F, normSq (∑ a ∈ A, hat h a)) =
      ((n - 1).choose (r - 1) : ℝ) by simpa only [ZMod.card, F] using hsum]
    rw [← mul_div_assoc]
    apply (eq_div_iff hnpos.ne').mpr
    exact_mod_cast (by simpa only [mul_comm] using hcount : (n - 1).choose (r - 1) * n = _)
  have hsumle : (∑ A ∈ F, normSq (∑ a ∈ A, hat h a)) ≤
      (F.card : ℝ) * (maxSum h r hrn)^2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro A hA
    rw [normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbound A hA) _
  rw [havg, mul_le_mul_iff_of_pos_left (show 0 < (F.card : ℝ) by exact_mod_cast hF.card_pos)] at hsumle
  have hs := Real.sq_sqrt (show 0 ≤ (r : ℝ) / n by positivity)
  nlinarith [Real.sqrt_nonneg ((r : ℝ) / n)]

private lemma max_witness {n : ℕ} [NeZero n] (r : ℕ) (hrn : r ≤ n) (hquarter : n ≤ 4 * r) :
    ∃ h : ZMod n → Circle, maxSum h r hrn ≤ Real.sqrt ((r : ℝ) / n) := by
  -- Set h to 1 at zero and to one fixed phase elsewhere. Subsets then have two
  -- possible sums, depending on whether they contain the exceptional Fourier coefficient.
  let t : ℝ := (r : ℝ) / n
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have ht : 1 / 4 ≤ t := by
    have hq : (n : ℝ) ≤ 4 * (r : ℝ) := by exact_mod_cast hquarter
    change 1 / 4 ≤ (r : ℝ) / n
    apply (le_div_iff₀ hn).mpr
    linarith
  have htp : 0 < t := by linarith
  let s := 1 - 1/(2*t)
  have hsl : -1 ≤ s := by
    change -1 ≤ 1 - 1/(2*t)
    have h := (div_le_iff₀ (show 0 < 2*t by positivity)).mpr
      (show (1 : ℝ) ≤ 2 * (2*t) by linarith)
    linarith
  have hsu : s ≤ 1 := sub_le_self _ (by positivity)
  let v := Real.sqrt (1 - s^2)
  have hv : v^2 = 1 - s^2 := Real.sq_sqrt (by nlinarith [mul_nonneg (by linarith : 0 ≤ 1-s) (by linarith : 0 ≤ 1+s)])
  let u : ℂ := ⟨s, v⟩
  have hu : normSq u = 1 := by
    change s*s + v*v = 1
    linarith [show s*s + v*v = s^2 + v^2 by ring]
  let U : Circle := ⟨u, by
    change u ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right, Complex.norm_def, hu, Real.sqrt_one]⟩
  let h (j : ZMod n) : Circle := if j = 0 then 1 else U
  have hh (j : ZMod n) : (h j : ℂ) = u + if j = 0 then 1-u else 0 := by
    by_cases hj : j = 0 <;> simp [h, hj, U]
  have hhat (a : ZMod n) : hat h a = (1-u) / n + if a = 0 then u else 0 := by
    rw [hat, ZMod.invDFT_apply]
    simp only [smul_eq_mul, hh, mul_add, mul_ite, mul_zero, sum_add_distrib,
      sum_ite_eq', mem_univ, if_true, zero_mul, AddChar.map_zero_eq_one, one_mul]
    rw [← sum_mul, fourier_char_sum]
    split_ifs <;> field_simp [NeZero.ne (n : ℂ)] <;> ring
  have hst : 2*t*(1-s) = 1 := by
    dsimp [s]
    field_simp
    ring
  refine ⟨h, ?_⟩
  unfold maxSum
  apply sup'_le
  intro A hA
  have hAc := mem_powersetCard_univ.mp hA
  have htcast : ((t : ℝ) : ℂ) = (r : ℂ) / (n : ℂ) := by simp [t]
  have hsums : (∑ a ∈ A, hat h a) = (t : ℂ) * (1-u) + if 0 ∈ A then u else 0 := by
    simp only [hhat, sum_add_distrib, sum_const, nsmul_eq_mul, hAc, sum_ite_eq',
      htcast]
    ring
  rw [hsums]
  have hsquare : normSq ((t : ℂ) * (1-u) + if 0 ∈ A then u else 0) = t := by
    split_ifs with h0
    · simp only [Complex.normSq_apply, add_re, add_im, mul_re, mul_im,
        ofReal_re, ofReal_im, sub_re, sub_im, one_re, one_im, u]
      linear_combination (1-t)^2 * hv + (t-1) * hst
    · simp only [add_zero, Complex.normSq_apply, mul_re, mul_im,
        ofReal_re, ofReal_im, sub_re, sub_im, one_re, one_im, u]
      linear_combination t^2 * hv + t * hst
  rw [Complex.norm_def, hsquare]

theorem OMA.solution : type_of% @OMA.S_mo_126409.main := by
  intro n _ r hr
  have hlo : Real.sqrt ((r : ℝ) / n) ≤ b n r hr :=
    le_ciInf (max_lower r hr)
  refine ⟨hlo, fun hnr => le_antisymm ?_ hlo⟩
  obtain ⟨h, hh⟩ := max_witness r hr hnr
  have H : BddBelow (Set.range (fun g : ZMod n → Circle => maxSum g r hr)) := by
    refine ⟨Real.sqrt ((r : ℝ) / n), fun x ⟨g, hg⟩ => ?_⟩
    rw [← hg]
    exact max_lower r hr g
  exact (ciInf_le H h).trans hh
