import OMAStatements.S_mo_243588
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_243588.Pf

theorem value_eq (c : Form 4) (x y : ℝ) :
    value c x y = c 0 * y^4 + c 1 * x * y^3 + c 2 * x^2 * y^2 + c 3 * x^3 * y + c 4 * x^4 := by
  unfold value
  rw [Fin.sum_univ_five]
  norm_num

theorem coeffs (a b : Form 4) (p q r s : ℝ)
    (h : ∀ x y, value b x y = value a (p*x+q*y) (r*x+s*y)) :
    b 0 = a 0*s^4 + a 1*q*s^3 + a 2*q^2*s^2 + a 3*q^3*s + a 4*q^4 ∧
    b 1 = 4*a 0*r*s^3 + a 1*p*s^3 + 3*a 1*q*r*s^2 + 2*a 2*p*q*s^2 + 2*a 2*q^2*r*s + 3*a 3*p*q^2*s + a 3*q^3*r + 4*a 4*p*q^3 ∧
    b 2 = 6*a 0*r^2*s^2 + 3*a 1*p*r*s^2 + 3*a 1*q*r^2*s + a 2*p^2*s^2 + 4*a 2*p*q*r*s + a 2*q^2*r^2 + 3*a 3*p^2*q*s + 3*a 3*p*q^2*r + 6*a 4*p^2*q^2 ∧
    b 3 = 4*a 0*r^3*s + 3*a 1*p*r^2*s + a 1*q*r^3 + 2*a 2*p^2*r*s + 2*a 2*p*q*r^2 + a 3*p^3*s + 3*a 3*p^2*q*r + 4*a 4*p^3*q ∧
    b 4 = a 0*r^4 + a 1*p*r^3 + a 2*p^2*r^2 + a 3*p^3*r + a 4*p^4 := by
  have e0 := h 0 1
  have e1 := h 1 0
  have e2 := h 1 1
  have e3 := h 1 (-1)
  have e4 := h 2 1
  simp only [value_eq] at e0 e1 e2 e3 e4
  norm_num at e0 e1 e2 e3 e4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination e0
  · linear_combination (-1/2:ℝ)*e0 + 2*e1 + e2 - (1/3:ℝ)*e3 - (1/6:ℝ)*e4
  · linear_combination (-1:ℝ)*e0 - e1 + (1/2:ℝ)*e2 + (1/2:ℝ)*e3
  · linear_combination (1/2:ℝ)*e0 - 2*e1 - (1/2:ℝ)*e2 - (1/6:ℝ)*e3 + (1/6:ℝ)*e4
  · linear_combination e1

theorem I_inv (a b : Form 4) (h : Related a b) : I b = I a := by
  obtain ⟨p, q, r, s, hd, h⟩ := h
  obtain ⟨h0, h1, h2, h3, h4⟩ := coeffs a b p q r s h
  simp only [I]
  rw [h0, h1, h2, h3, h4]
  rcases hd with hd | hd
  · linear_combination ((p*s-q*r)^3 + (p*s-q*r)^2 + (p*s-q*r) + 1) *
      (12*a 4*a 0 - 3*a 3*a 1 + a 2^2) * hd
  · linear_combination ((p*s-q*r)^3 - (p*s-q*r)^2 + (p*s-q*r) - 1) *
      (12*a 4*a 0 - 3*a 3*a 1 + a 2^2) * hd

theorem J_inv (a b : Form 4) (h : Related a b) : J b = J a := by
  obtain ⟨p, q, r, s, hd, h⟩ := h
  obtain ⟨h0, h1, h2, h3, h4⟩ := coeffs a b p q r s h
  simp only [J]
  rw [h0, h1, h2, h3, h4]
  rcases hd with hd | hd
  · linear_combination ((p*s-q*r)^5 + (p*s-q*r)^4 + (p*s-q*r)^3 + (p*s-q*r)^2 + (p*s-q*r) + 1) *
      (72*a 4*a 2*a 0 + 9*a 3*a 2*a 1 - 27*a 4*a 1^2 - 27*a 0*a 3^2 - 2*a 2^3) * hd
  · linear_combination ((p*s-q*r)^5 - (p*s-q*r)^4 + (p*s-q*r)^3 - (p*s-q*r)^2 + (p*s-q*r) - 1) *
      (72*a 4*a 2*a 0 + 9*a 3*a 2*a 1 - 27*a 4*a 1^2 - 27*a 0*a 3^2 - 2*a 2^3) * hd

theorem sup_mul {ι : Type} [Fintype ι] [Nonempty ι] (g : ι → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    Finset.univ.sup' Finset.univ_nonempty (fun i => c * g i) =
      c * Finset.univ.sup' Finset.univ_nonempty g := by
  obtain ⟨i0, -, h0⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := ι)) g
  obtain ⟨i1, -, h1⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := ι)) (fun i => c * g i)
  rw [h0, h1]
  apply le_antisymm
  · exact mul_le_mul_of_nonneg_left (h0 ▸ Finset.le_sup' g (Finset.mem_univ i1)) hc
  · exact h1 ▸ Finset.le_sup' (fun i => c * g i) (Finset.mem_univ i0)

theorem part1 {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → Form n → ℝ) (d e : ι → ℕ) (D : ℕ)
      (hs : system f d) (hde : ∀ i, 0 < d i ∧ 0 < e i ∧ d i * e i = D) :
      (∀ a b, Related a b → height f e b = height f e a) ∧
      (∀ (t : ℝ) a, height f e (fun j => t*a j) = |t|^D * height f e a) ∧
      (∀ a (T : ℝ), 0 ≤ T → (height f e a ≤ T^D ↔ ∀ i, |f i a| ≤ T^(d i))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    simp only [height, hs.1 _ a b hab]
  · intro t a
    simp only [height]
    rw [← sup_mul _ _ (pow_nonneg (abs_nonneg t) D)]
    congr 1
    funext i
    rw [hs.2 i t a, abs_mul, abs_pow, mul_pow, ← pow_mul, (hde i).2.2]
  · intro a T hT
    simp only [height, Finset.sup'_le_iff, Finset.mem_univ, true_implies]
    refine forall_congr' fun i => ?_
    rw [← (hde i).2.2, pow_mul]
    exact pow_le_pow_iff_left₀ (abs_nonneg _) (pow_nonneg hT _) (hde i).2.1.ne'

theorem part2 : system quartic (fun i => if i then 3 else 2) := by
  refine ⟨?_, ?_⟩
  · intro i a b hab
    cases i
    · exact I_inv a b hab
    · simp only [quartic]; rw [J_inv a b hab]
  · intro i t a
    cases i
    · simp only [quartic, I]; norm_num; ring
    · simp only [quartic, J]; norm_num; ring

theorem part3 (a : Form 4) : height quartic (fun i => if i then 2 else 3) a = max (|I a|^3) (J a^2/4) := by
  simp only [height]
  have : (Finset.univ : Finset Bool) = {false, true} := by decide
  simp only [this, quartic]
  norm_num
  ring_nf

end OMA.S_mo_243588.Pf

theorem OMA.solution : type_of% @OMA.S_mo_243588.main :=
  ⟨fun f d e D hs hde _ => OMA.S_mo_243588.Pf.part1 f d e D hs hde,
    OMA.S_mo_243588.Pf.part2, OMA.S_mo_243588.Pf.part3⟩
