import OMAStatements.S_arxiv_2111_05162
import Mathlib

namespace OMA.Aux_2111_05162

open MvPolynomial

/-- A variable that does not occur has zero partial derivative. -/
theorem pderiv_eq_zero_of_degreeOf {ι R : Type} [CommRing R] (p : MvPolynomial ι R) (a : ι)
    (h : degreeOf a p = 0) : pderiv a p = 0 := by
  classical
  ext m
  rw [coeff_pderiv, coeff_zero]
  have h0 : coeff (m + Finsupp.single a 1) p = 0 := by
    by_contra hne
    have := (degreeOf_le_iff.mp (le_of_eq h)) _ (mem_support_iff.mpr hne)
    simp at this
  rw [h0, zero_mul]

/-- If no monomial contains both variables, the mixed second derivative vanishes. -/
theorem pderiv_pderiv_eq_zero {ι R : Type} [CommRing R] (p : MvPolynomial ι R) (a b : ι)
    (h : ∀ d ∈ p.support, d a = 0 ∨ d b = 0) : pderiv a (pderiv b p) = 0 := by
  classical
  ext m
  rw [coeff_pderiv, coeff_pderiv, coeff_zero]
  have h0 : coeff (m + Finsupp.single a 1 + Finsupp.single b 1) p = 0 := by
    by_contra hne
    rcases h _ (mem_support_iff.mpr hne) with h1 | h1 <;> simp at h1
  rw [h0, zero_mul, zero_mul]

/-- A variable occurring with degree exactly one has nonzero partial derivative. -/
theorem pderiv_ne_zero_of_degreeOf {ι R : Type} [CommRing R] (p : MvPolynomial ι R) (a : ι)
    (h : degreeOf a p = 1) : pderiv a p ≠ 0 := by
  classical
  have hex : ∃ d ∈ p.support, d a = 1 := by
    by_contra hall
    push Not at hall
    have hle : degreeOf a p ≤ 0 := degreeOf_le_iff.mpr (fun d hd => by
      have h1 := degreeOf_le_iff.mp (le_of_eq h) d hd
      have h2 := hall d hd
      omega)
    omega
  obtain ⟨d, hd, hda⟩ := hex
  have hd' : d - Finsupp.single a 1 + Finsupp.single a 1 = d := by
    ext k
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_apply]
    split_ifs with hk
    · subst hk; omega
    · omega
  intro hzero
  have hc := congrArg (coeff (d - Finsupp.single a 1)) hzero
  rw [coeff_pderiv, hd', coeff_zero] at hc
  simp [hda] at hc
  exact (mem_support_iff.mp hd) hc

end OMA.Aux_2111_05162

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_05162.main := by
  intro ι R _ _ _ f hmul hocc hconn hprim
  classical
  have hne : Nonempty ι := hconn.nonempty
  have hdeg : ∀ i, degreeOf i f = 1 := by
    intro i
    apply le_antisymm
    · rw [degreeOf_le_iff]
      exact fun d hd => hmul d hd i
    · obtain ⟨d, hd, hdi⟩ := hocc i
      by_contra hlt
      have h0 : degreeOf i f ≤ 0 := by omega
      rw [degreeOf_le_iff] at h0
      exact hdi (Nat.le_zero.mp (h0 d hd))
  have hf0 : f ≠ 0 := by
    obtain ⟨i⟩ := hne
    intro h
    have h1 := hdeg i
    rw [h, degreeOf_zero] at h1
    exact absurd h1 (by norm_num)
  -- a factor in which no variable occurs is a unit, by primitivity
  have hconst : ∀ g h : MvPolynomial ι R, f = g * h → (∀ i, degreeOf i h = 0) → IsUnit h := by
    intro g h hfg hh
    obtain ⟨c, rfl⟩ : ∃ c, h = C c := by
      refine ⟨coeff 0 h, ?_⟩
      ext d
      rw [coeff_C]
      split_ifs with hd
      · rw [hd]
      · by_contra hne
        apply hd
        ext i
        have h1 := (degreeOf_le_iff.mp (le_of_eq (hh i))) d (mem_support_iff.mpr hne)
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
    have hu : IsUnit c := by
      rw [← Ideal.span_singleton_eq_top, eq_top_iff, ← hprim, Ideal.span_le]
      rintro _ ⟨d, rfl⟩
      simp only [hfg, SetLike.mem_coe]
      rw [mul_comm g (C c), coeff_C_mul]
      exact Ideal.mem_span_singleton'.mpr ⟨coeff d g, mul_comm _ _⟩
    exact hu.map C
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    obtain ⟨u, hu'⟩ := hu.exists_right_inv
    obtain ⟨i⟩ := hne
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu'
    have h1 := degreeOf_mul_eq (n := i) hf0 hu0
    rw [hu', degreeOf_one, hdeg i] at h1
    omega
  · intro g h hfg
    have hg0 : g ≠ 0 := by
      rintro rfl
      exact hf0 (by simpa using hfg)
    have hh0 : h ≠ 0 := by
      rintro rfl
      exact hf0 (by simpa using hfg)
    have hsum : ∀ i, degreeOf i g + degreeOf i h = 1 := by
      intro i
      rw [← degreeOf_mul_eq hg0 hh0, ← hfg, hdeg i]
    by_cases hA : ∀ i, degreeOf i h = 0
    · right
      exact hconst g h hfg hA
    by_cases hB : ∀ i, degreeOf i g = 0
    · left
      exact hconst h g (by rw [hfg, mul_comm]) hB
    exfalso
    push Not at hA hB
    obtain ⟨j, hj⟩ := hA
    obtain ⟨i, hi⟩ := hB
    obtain ⟨p⟩ := hconn.preconnected i j
    obtain ⟨a, b, hd1, hd2, hadj⟩ : ∃ a b : ι, degreeOf a g ≠ 0 ∧ degreeOf b g = 0 ∧
        ∀ e ∈ f.support, e a = 0 ∨ e b = 0 := by
      obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {k | degreeOf k g ≠ 0} hi
        (fun hmem => hmem (by
          have h1 := hsum j
          omega))
      have hadj : d.fst ≠ d.snd ∧ ∀ e ∈ f.support, e d.fst = 0 ∨ e d.snd = 0 := d.adj
      refine ⟨d.fst, d.snd, hd1, ?_, hadj.2⟩
      by_contra hc
      exact hd2 hc
    have ha_g : degreeOf a g = 1 := by
      have h1 := hsum a
      omega
    have ha_h : degreeOf a h = 0 := by
      have h1 := hsum a
      omega
    have hb_h : degreeOf b h = 1 := by
      have h1 := hsum b
      omega
    have h1 : pderiv b g = 0 := OMA.Aux_2111_05162.pderiv_eq_zero_of_degreeOf g _ hd2
    have h2 : pderiv a (pderiv b h) = 0 := by
      apply OMA.Aux_2111_05162.pderiv_pderiv_eq_zero
      intro e he
      left
      exact Nat.le_zero.mp ((degreeOf_le_iff.mp (le_of_eq ha_h)) e he)
    have h3 : pderiv a g ≠ 0 := OMA.Aux_2111_05162.pderiv_ne_zero_of_degreeOf g _ ha_g
    have h4 : pderiv b h ≠ 0 := OMA.Aux_2111_05162.pderiv_ne_zero_of_degreeOf h _ hb_h
    have h5 : pderiv a (pderiv b f) = 0 :=
      OMA.Aux_2111_05162.pderiv_pderiv_eq_zero f _ _ hadj
    rw [hfg, pderiv_mul, h1, zero_mul, zero_add, pderiv_mul, h2, mul_zero, add_zero] at h5
    rcases mul_eq_zero.mp h5 with h6 | h6
    · exact h3 h6
    · exact h4 h6
