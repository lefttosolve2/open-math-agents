import OMAReductions.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R1

open EuclideanGeometry MvPolynomial

namespace OMA.S101ps

/-- A coordinate of an affine equivalence of the plane is a polynomial of degree at most one. -/
lemma affine_coord (g : ℝ² ≃ᵃ[ℝ] ℝ²) (i : Fin 2) :
    ∃ L : MvPolynomial (Fin 2) ℝ, L.totalDegree ≤ 1 ∧
      ∀ p : ℝ², eval (fun j => p j) L = g p i := by
  refine ⟨C (g 0 i) + C (g.linear (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) i) * X 0 +
    C (g.linear (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) i) * X 1, ?_, ?_⟩
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
    · simp
    · refine (totalDegree_mul _ _).trans ?_
      simp
    · refine (totalDegree_mul _ _).trans ?_
      simp
  · intro p
    have hp : p = p 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        p 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext j
      fin_cases j <;> simp
    have hg : g p = g.linear p + g 0 := by
      have h := g.map_vadd 0 p
      simpa using h
    have hl : g.linear p = p 0 • g.linear (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        p 1 • g.linear (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
      conv_lhs => rw [hp]
      rw [map_add, map_smul, map_smul]
    rw [hg, hl]
    simp
    ring

/-- Exponents in the support are bounded by the total degree. -/
lemma supp_deg {G : MvPolynomial (Fin 2) ℝ} {m : Fin 2 →₀ ℕ} (hm : m ∈ G.support) :
    m 0 + m 1 ≤ G.totalDegree := by
  have h := le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
  exact h

/-- Degree of one homogenized term. -/
lemma term_deg (U W : MvPolynomial (Fin 2) ℝ) (hU : U.totalDegree ≤ 1)
    (hW : W.totalDegree ≤ 1) (c : ℝ) (a b e : ℕ) :
    (C c * U ^ a * (U - 1) ^ b * W ^ e).totalDegree ≤ a + b + e := by
  have h1 : (U - 1).totalDegree ≤ 1 := by
    refine (totalDegree_sub _ _).trans (max_le hU ?_)
    simp
  have ha : (U ^ a).totalDegree ≤ a :=
    (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left a hU).trans (Nat.mul_one a).le)
  have hb : ((U - 1) ^ b).totalDegree ≤ b :=
    (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left b h1).trans (Nat.mul_one b).le)
  have he : (W ^ e).totalDegree ≤ e :=
    (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left e hW).trans (Nat.mul_one e).le)
  have hc : (C c : MvPolynomial (Fin 2) ℝ).totalDegree = 0 := totalDegree_C c
  have t1 := totalDegree_mul (C c * U ^ a * (U - 1) ^ b) (W ^ e)
  have t2 := totalDegree_mul (C c * U ^ a) ((U - 1) ^ b)
  have t3 := totalDegree_mul (C c) (U ^ a)
  omega

/-- The termwise homogenization identity. -/
lemma term_id (c u w : ℝ) (hw : w ≠ 0) (a b d : ℕ) (h : a + b ≤ d) :
    c * u ^ a * (u - 1) ^ b * w ^ (d - (a + b)) =
      w ^ d * (c * ((u / w) ^ a * ((u - 1) / w) ^ b)) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, div_pow, div_pow, pow_add, pow_add]
  field_simp

/-- A nonzero polynomial is nonzero at some point off the diagonal. -/
lemma exists_point (G : MvPolynomial (Fin 2) ℝ) (hG : G ≠ 0) :
    ∃ q : Fin 2 → ℝ, eval q G ≠ 0 ∧ q 0 ≠ q 1 := by
  by_contra hex
  have hcon : ∀ q : Fin 2 → ℝ, eval q G ≠ 0 → q 0 = q 1 := by
    intro q h
    by_contra h2
    exact hex ⟨q, h, h2⟩
  have hX : (X 0 - X 1 : MvPolynomial (Fin 2) ℝ) ≠ 0 := by
    intro h
    have h2 := congrArg (eval ![(1 : ℝ), 0]) h
    simp at h2
  have hz : G * (X 0 - X 1) = 0 := by
    apply MvPolynomial.funext
    intro q
    rw [map_mul, map_zero]
    by_cases h : eval q G = 0
    · rw [h, zero_mul]
    · have h3 := hcon q h
      simp [h3]
  rcases mul_eq_zero.mp hz with h | h
  · exact hG h
  · exact hX h

end OMA.S101ps

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R1.H4 := by
  intro g d G hG hdeg
  obtain ⟨U, hUd, hU⟩ := OMA.S101ps.affine_coord g 0
  obtain ⟨W, hWd, hW⟩ := OMA.S101ps.affine_coord g 1
  have heval : ∀ p : ℝ², g p 1 ≠ 0 →
      eval (fun i => p i) (∑ m ∈ G.support,
        C (coeff m G) * U ^ (m 0) * (U - 1) ^ (m 1) * W ^ (d - (m 0 + m 1))) =
      (g p 1) ^ d * eval ![g p 0 / g p 1, (g p 0 - 1) / g p 1] G := by
    intro p hw
    rw [eval_eq' _ G, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl ?_
    intro m hm
    rw [Fin.prod_univ_two]
    simp only [map_mul, map_pow, map_sub, map_one, eval_C, hU, hW, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact OMA.S101ps.term_id _ _ _ hw _ _ _ ((OMA.S101ps.supp_deg hm).trans hdeg)
  refine ⟨_, ?_, ?_, heval⟩
  · intro hF
    obtain ⟨q, hq, hne⟩ := OMA.S101ps.exists_point G hG
    have hd : q 0 - q 1 ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨w, hwdef⟩ : ∃ w : ℝ, w = 1 / (q 0 - q 1) := ⟨_, rfl⟩
    have hw : w ≠ 0 := by
      rw [hwdef]
      exact one_div_ne_zero hd
    obtain ⟨p, hgp⟩ : ∃ p : ℝ², g p = WithLp.toLp 2 ![q 0 * w, w] :=
      ⟨g.symm _, g.apply_symm_apply _⟩
    have h0 : g p 0 = q 0 * w := by
      rw [hgp]
      rfl
    have h1 : g p 1 = w := by
      rw [hgp]
      rfl
    have h := heval p (by rw [h1]; exact hw)
    rw [hF, map_zero, h0, h1] at h
    have e0 : q 0 * w / w = q 0 := mul_div_cancel_right₀ _ hw
    have e1 : (q 0 * w - 1) / w = q 1 := by
      rw [hwdef]
      field_simp
      ring
    have hq' : ![q 0 * w / w, (q 0 * w - 1) / w] = q := by
      rw [e0, e1]
      funext i
      fin_cases i <;> rfl
    rw [hq'] at h
    rcases mul_eq_zero.mp h.symm with h2 | h2
    · exact pow_ne_zero d hw h2
    · exact hq h2
  · refine totalDegree_finsetSum_le ?_
    intro m hm
    refine (OMA.S101ps.term_deg U W hUd hWd _ _ _ _).trans ?_
    have hmd := (OMA.S101ps.supp_deg hm).trans hdeg
    omega
