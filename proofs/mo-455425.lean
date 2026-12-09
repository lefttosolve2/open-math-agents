import OMAStatements.S_mo_455425

open OMA.S_mo_455425
open Filter Polynomial

namespace OMA.S_mo_455425

private lemma tendsto_poly_atTop :
    Tendsto (fun x : ℝ => x ^ 101 + x ^ 3 + 17) Filter.atTop Filter.atTop := by
  let p : ℝ[X] := X ^ 101 + X ^ 3 + Polynomial.C 17
  have hpnat : p.natDegree = 101 := by
    dsimp [p]
    compute_degree!
  have hpdeg : 0 < p.degree := by
    rw [← Polynomial.natDegree_pos_iff_degree_pos, hpnat]
    norm_num
  have hpcoeff : p.coeff 101 = 1 := by
    dsimp [p]
    compute_degree!
  have hplead : 0 ≤ p.leadingCoeff := by
    rw [← Polynomial.coeff_natDegree, hpnat, hpcoeff]
    norm_num
  have htop : Tendsto (fun x : ℝ => Polynomial.eval x p) Filter.atTop Filter.atTop :=
    Polynomial.tendsto_atTop_of_leadingCoeff_nonneg p hpdeg hplead
  convert htop using 1
  funext x
  simp [p]

private lemma tendsto_poly_atBot :
    Tendsto (fun x : ℝ => x ^ 101 + x ^ 3 + 17) Filter.atBot Filter.atBot := by
  let p : ℝ[X] := X ^ 101 + X ^ 3 + Polynomial.C 17
  let q : ℝ[X] := p.comp (-X)
  have hpnat : p.natDegree = 101 := by
    dsimp [p]
    compute_degree!
  have hpdeg : 0 < p.degree := by
    rw [← Polynomial.natDegree_pos_iff_degree_pos, hpnat]
    norm_num
  have hqdeg : 0 < q.degree := by
    dsimp [q]
    simpa using hpdeg
  have hqlead : q.leadingCoeff ≤ 0 := by
    dsimp [q]
    simp only [Polynomial.comp_neg_X_leadingCoeff_eq]
    rw [hpnat]
    have hpcoeff : p.coeff 101 = 1 := by
      dsimp [p]
      compute_degree!
    have hplead : p.leadingCoeff = 1 := by
      rw [← Polynomial.coeff_natDegree, hpnat, hpcoeff]
    rw [hplead]
    norm_num
  have hq : Tendsto (fun x : ℝ => Polynomial.eval x q) Filter.atTop Filter.atBot :=
    Polynomial.tendsto_atBot_of_leadingCoeff_nonpos q hqdeg hqlead
  have hcomp : Tendsto (fun x : ℝ => Polynomial.eval (-x) q) Filter.atBot Filter.atBot :=
    hq.comp tendsto_neg_atBot_atTop
  convert hcomp using 1
  funext x
  simp [q, p]

end OMA.S_mo_455425

theorem OMA.solution : type_of% @OMA.S_mo_455425.main := by
  constructor
  · constructor
    · intro x y h
      linarith
    · intro y
      exact ⟨y - 1, by ring⟩
  · constructor
    · intro x y h
      by_contra hxy
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · have h101 : x ^ 101 < y ^ 101 :=
          (show Odd 101 by norm_num).pow_lt_pow.mpr hlt
        have h3 : x ^ 3 < y ^ 3 :=
          (show Odd 3 by norm_num).pow_lt_pow.mpr hlt
        linarith
      · have h101 : y ^ 101 < x ^ 101 :=
          (show Odd 101 by norm_num).pow_lt_pow.mpr hgt
        have h3 : y ^ 3 < x ^ 3 :=
          (show Odd 3 by norm_num).pow_lt_pow.mpr hgt
        linarith
    · intro y
      by_cases hy : 17 ≤ y
      · have hsub : Set.Ici ((fun x : ℝ => x ^ 101 + x ^ 3 + 17) 0) ⊆
            (fun x : ℝ => x ^ 101 + x ^ 3 + 17) '' Set.Ici (0 : ℝ) :=
          intermediate_value_Ici (a := (0 : ℝ))
            (f := fun x : ℝ => x ^ 101 + x ^ 3 + 17)
            (by fun_prop) tendsto_poly_atTop
        have hy' : y ∈ Set.Ici ((fun x : ℝ => x ^ 101 + x ^ 3 + 17) 0) := by
          simpa using hy
        rcases hsub hy' with ⟨x, -, hx⟩
        exact ⟨x, hx⟩
      · have hy' : y ∈ Set.Iic ((fun x : ℝ => x ^ 101 + x ^ 3 + 17) 0) := by
          simpa using le_of_not_ge hy
        have hsub : Set.Iic ((fun x : ℝ => x ^ 101 + x ^ 3 + 17) 0) ⊆
            (fun x : ℝ => x ^ 101 + x ^ 3 + 17) '' Set.Iic (0 : ℝ) :=
          intermediate_value_Iic (a := (0 : ℝ))
            (f := fun x : ℝ => x ^ 101 + x ^ 3 + 17)
            (by fun_prop) tendsto_poly_atBot
        rcases hsub hy' with ⟨x, -, hx⟩
        exact ⟨x, hx⟩
