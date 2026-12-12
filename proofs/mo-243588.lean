import OMAStatements.S_mo_243588

open OMA.S_mo_243588

namespace OMA.P_mo_243588

lemma val4 (a : Form 4) (x y : ℝ) :
    value a x y = a 0 * y^4 + a 1 * x * y^3 + a 2 * x^2 * y^2 + a 3 * x^3 * y + a 4 * x^4 := by
  simp [value, Fin.sum_univ_succ]
  ring

lemma coeffs (a b : Form 4) (p q r s : ℝ)
    (h : ∀ x y, value b x y = value a (p*x+q*y) (r*x+s*y)) :
    b 0 = a 0*s^4 + a 1*q*s^3 + a 2*q^2*s^2 + a 3*q^3*s + a 4*q^4 ∧
    b 1 = 4*a 0*r*s^3 + a 1*p*s^3 + 3*a 1*q*r*s^2 + 2*a 2*p*q*s^2 + 2*a 2*q^2*r*s
      + 3*a 3*p*q^2*s + a 3*q^3*r + 4*a 4*p*q^3 ∧
    b 2 = 6*a 0*r^2*s^2 + 3*a 1*p*r*s^2 + 3*a 1*q*r^2*s + a 2*p^2*s^2 + 4*a 2*p*q*r*s
      + a 2*q^2*r^2 + 3*a 3*p^2*q*s + 3*a 3*p*q^2*r + 6*a 4*p^2*q^2 ∧
    b 3 = 4*a 0*r^3*s + 3*a 1*p*r^2*s + a 1*q*r^3 + 2*a 2*p^2*r*s + 2*a 2*p*q*r^2
      + a 3*p^3*s + 3*a 3*p^2*q*r + 4*a 4*p^3*q ∧
    b 4 = a 0*r^4 + a 1*p*r^3 + a 2*p^2*r^2 + a 3*p^3*r + a 4*p^4 := by
  have h10 := h 1 0
  have h01 := h 0 1
  have h11 := h 1 1
  have hm1 := h (-1) 1
  have h21 := h 2 1
  have hm2 := h (-2) 1
  simp only [val4] at h10 h01 h11 hm1 h21 hm2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination h01
  · linear_combination (2/3 : ℝ) * h11 - (2/3 : ℝ) * hm1 - (1/12 : ℝ) * h21 + (1/12 : ℝ) * hm2
  · linear_combination (1/2 : ℝ) * h11 + (1/2 : ℝ) * hm1 - h01 - h10
  · linear_combination (1/12 : ℝ) * h21 - (1/12 : ℝ) * hm2 - (1/6 : ℝ) * h11 + (1/6 : ℝ) * hm1
  · linear_combination h10

lemma I_inv (a b : Form 4) (p q r s : ℝ)
    (h : ∀ x y, value b x y = value a (p*x+q*y) (r*x+s*y)) (hd : (p*s-q*r)^2 = 1) :
    I b = I a := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := coeffs a b p q r s h
  unfold I
  rw [h0, h1, h2, h3, h4]
  linear_combination (12*a 4*a 0 - 3*a 3*a 1 + a 2^2) * ((p*s-q*r)^2 + 1) * hd

lemma J_inv (a b : Form 4) (p q r s : ℝ)
    (h : ∀ x y, value b x y = value a (p*x+q*y) (r*x+s*y)) (hd : (p*s-q*r)^2 = 1) :
    J b = J a := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := coeffs a b p q r s h
  unfold J
  rw [h0, h1, h2, h3, h4]
  linear_combination (72*a 4*a 2*a 0 + 9*a 3*a 2*a 1 - 27*a 4*a 1^2 - 27*a 0*a 3^2 - 2*a 2^3)
    * ((p*s-q*r)^4 + (p*s-q*r)^2 + 1) * hd

end OMA.P_mo_243588

theorem OMA.solution : type_of% @OMA.S_mo_243588.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n ι _ _ f d e D hsys hde _
    obtain ⟨hinv, hhom⟩ := hsys
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      have hh : ∀ i, f i b = f i a := fun i => hinv i a b hab
      simp only [height, hh]
    · intro t a
      have hh : ∀ i, |f i (fun j => t * a j)| ^ (e i) = |t| ^ D * |f i a| ^ (e i) := by
        intro i
        rw [hhom, abs_mul, abs_pow, mul_pow, ← pow_mul, (hde i).2.2]
      simp only [height, hh]
      have hc : (0 : ℝ) ≤ |t| ^ D := pow_nonneg (abs_nonneg t) D
      apply le_antisymm
      · exact Finset.sup'_le _ _ (fun i hi =>
          mul_le_mul_of_nonneg_left (Finset.le_sup' (fun i => |f i a| ^ (e i)) hi) hc)
      · obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := ι))
          (fun i => |f i a| ^ (e i))
        rw [hmax]
        exact Finset.le_sup' (fun i => |t| ^ D * |f i a| ^ (e i)) hi
    · intro a T hT
      unfold height
      rw [Finset.sup'_le_iff]
      constructor
      · intro h i
        have hi := h i (Finset.mem_univ _)
        rw [← (hde i).2.2, pow_mul] at hi
        exact (pow_le_pow_iff_left₀ (abs_nonneg _) (pow_nonneg hT _) (hde i).2.1.ne').1 hi
      · intro h i _
        rw [← (hde i).2.2, pow_mul]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i) _
  · refine ⟨?_, ?_⟩
    · intro i a b hab
      obtain ⟨p, q, r, s, hd, h⟩ := hab
      have hd2 : (p*s-q*r)^2 = 1 := by
        rcases hd with hd | hd <;> rw [hd] <;> norm_num
      cases i
      · show I b = I a
        exact OMA.P_mo_243588.I_inv a b p q r s h hd2
      · show J b / 2 = J a / 2
        rw [OMA.P_mo_243588.J_inv a b p q r s h hd2]
    · intro i t a
      cases i
      · show I (fun j => t * a j) = t ^ 2 * I a
        unfold I
        ring
      · show J (fun j => t * a j) / 2 = t ^ 3 * (J a / 2)
        unfold J
        ring
  · intro a
    unfold height
    apply le_antisymm
    · refine Finset.sup'_le _ _ (fun i _ => ?_)
      cases i
      · show |I a| ^ 3 ≤ _
        exact le_max_left _ _
      · show |J a / 2| ^ 2 ≤ _
        rw [sq_abs, div_pow]
        exact le_trans (le_of_eq (by norm_num)) (le_max_right _ _)
    · apply max_le
      · refine le_trans (le_of_eq ?_) (Finset.le_sup' _ (Finset.mem_univ false))
        rfl
      · refine le_trans (le_of_eq ?_) (Finset.le_sup' _ (Finset.mem_univ true))
        show J a ^ 2 / 4 = |J a / 2| ^ 2
        rw [sq_abs, div_pow]
        norm_num
