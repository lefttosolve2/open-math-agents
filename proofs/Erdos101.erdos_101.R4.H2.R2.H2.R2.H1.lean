import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H2_R2
import Mathlib

-- Step Erdos101.erdos_101.R4.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R4.H2.R2.H2.R2

/-! `MvPolynomial (Fin 2) ℝ` is a unique factorization domain. Write `F` as a unit times a product of
irreducible factors. Total degree is additive on products and each irreducible factor has total degree at
least one, so there are at most `totalDegree F ≤ d` factors and each has total degree at most `d`. A zero of
`F` is a zero of the product, hence of one factor. The distinct factors embed into `Fin (d + 1)`; indices
outside the image repeat one fixed factor. -/

namespace OMA.W9E101Factor

/-- A multiset of irreducible polynomials has at most as many members as the total degree of its product. -/
theorem card_le_totalDegree_prod (f : Multiset (MvPolynomial (Fin 2) ℝ)) :
    (∀ b ∈ f, Irreducible b) → Multiset.card f ≤ f.prod.totalDegree := by
  induction f using Multiset.induction_on with
  | empty =>
    intro _
    simp
  | cons g s ih =>
    intro h
    have hg : Irreducible g := h g (Multiset.mem_cons_self g s)
    have hs : ∀ b ∈ s, Irreducible b := fun b hb => h b (Multiset.mem_cons_of_mem hb)
    have hs0 : s.prod ≠ 0 := by
      intro h0
      exact (hs 0 (Multiset.prod_eq_zero_iff.mp h0)).ne_zero rfl
    have hg1 : 1 ≤ g.totalDegree := by
      by_contra hlt
      have h0 : g.totalDegree = 0 := by omega
      have hC : g = MvPolynomial.C (g.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      have hc : g.coeff 0 ≠ 0 := by
        intro hc0
        apply hg.ne_zero
        rw [hC, hc0, MvPolynomial.C_0]
      apply hg.not_isUnit
      rw [hC]
      exact (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C
    have ih' := ih hs
    rw [Multiset.prod_cons, Multiset.card_cons,
      MvPolynomial.totalDegree_mul_of_isDomain hg.ne_zero hs0]
    omega

/-- A zero of a divisor of the product is a zero of one of the factors. -/
theorem exists_factor_eval_zero (f : Multiset (MvPolynomial (Fin 2) ℝ))
    (F : MvPolynomial (Fin 2) ℝ) (hdvd : F ∣ f.prod) (x : Fin 2 → ℝ)
    (hx : MvPolynomial.eval x F = 0) : ∃ b ∈ f, MvPolynomial.eval x b = 0 := by
  obtain ⟨w, hw⟩ := hdvd
  have hprod0 : MvPolynomial.eval x f.prod = 0 := by
    rw [hw, map_mul, hx, zero_mul]
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at hprod0
  obtain ⟨b, hb, hb0⟩ := Multiset.mem_map.mp hprod0
  exact ⟨b, hb, hb0⟩

end OMA.W9E101Factor

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R2.H1 := by
  classical
  intro d F hF0 hpos hd
  obtain ⟨f, hirr, hassoc⟩ := WfDvdMonoid.exists_factors F hF0
  have hprod_dvd : f.prod ∣ F := hassoc.dvd
  have hF_dvd : F ∣ f.prod := hassoc.symm.dvd
  have hdeg : ∀ b ∈ f, b.totalDegree ≤ d := fun b hb =>
    (MvPolynomial.totalDegree_le_of_dvd_of_isDomain
      ((Multiset.dvd_prod hb).trans hprod_dvd) hF0).trans hd
  have hcard : Multiset.card f ≤ d :=
    ((OMA.W9E101Factor.card_le_totalDegree_prod f hirr).trans
      (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hprod_dvd hF0)).trans hd
  -- there is at least one factor, since `F` is not constant
  have hfne : f ≠ 0 := by
    intro hf0
    rw [hf0, Multiset.prod_zero] at hF_dvd
    have h1 := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hF_dvd one_ne_zero
    rw [MvPolynomial.totalDegree_one] at h1
    omega
  obtain ⟨b0, hb0⟩ := Multiset.exists_mem_of_ne_zero hfne
  -- index the distinct factors by `Fin (d + 1)`
  have hcard2 : Fintype.card (↥(f.toFinset)) ≤ Fintype.card (Fin (d + 1)) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact (Multiset.toFinset_card_le f).trans (hcard.trans (Nat.le_succ d))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard2
  obtain ⟨G, hG⟩ : ∃ G : Fin (d + 1) → MvPolynomial (Fin 2) ℝ,
      ∀ i, G i = if h : ∃ b : ↥(f.toFinset), e b = i then
        (h.choose : MvPolynomial (Fin 2) ℝ) else b0 :=
    ⟨_, fun _ => rfl⟩
  have hmem : ∀ i, G i ∈ f := by
    intro i
    rw [hG i]
    split_ifs with h
    · exact Multiset.mem_toFinset.mp h.choose.2
    · exact hb0
  refine ⟨G, fun i => ⟨hirr _ (hmem i), hdeg _ (hmem i)⟩, ?_⟩
  intro p hp
  obtain ⟨b, hb, hbz⟩ := OMA.W9E101Factor.exists_factor_eval_zero f F hF_dvd _ hp
  have hbf : b ∈ f.toFinset := Multiset.mem_toFinset.mpr hb
  have hex : ∃ b' : ↥(f.toFinset), e b' = e ⟨b, hbf⟩ := ⟨⟨b, hbf⟩, rfl⟩
  have hch : hex.choose = ⟨b, hbf⟩ := e.injective hex.choose_spec
  refine ⟨e ⟨b, hbf⟩, ?_⟩
  rw [hG, dif_pos hex, hch]
  exact hbz
