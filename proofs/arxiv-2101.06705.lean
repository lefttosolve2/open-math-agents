import OMAStatements.S_arxiv_2101_06705

open OMA.S_arxiv_2101_06705

namespace OMA.P_arxiv_2101_06705

lemma fwd (t : ℤ) (f m : ℕ) (hm : 0 < m) (hf : 0 < f) (h : t ^ 2 - 4 * (m : ℤ) = (f : ℤ) ^ 2) :
    ∃ d₁ d₂ : ℕ, 0 < d₁ ∧ 0 < d₂ ∧ d₁ ≠ d₂ ∧ m = d₁ * d₂ ∧
      ((t : ℚ) + f) / ((t : ℚ) - f) = (d₁ : ℚ) / d₂ := by
  have hprod : (t + f) * (t - f) = 4 * (m : ℤ) := by linear_combination h
  have hev : Even (t + f) := by
    rcases Int.even_or_odd (t + f) with he | ho
    · exact he
    · exfalso
      have ho2 : Odd (t - f) := by
        have : t - f = (t + f) - 2 * f := by ring
        rw [this]; exact ho.sub_even (even_two_mul _)
      have : Odd (4 * (m : ℤ)) := hprod ▸ ho.mul ho2
      have he4 : Even (4 * (m : ℤ)) := ⟨2 * m, by ring⟩
      exact (Int.not_even_iff_odd.mpr this) he4
  obtain ⟨r, hr⟩ := hev
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hf' : (0 : ℤ) < f := by exact_mod_cast hf
  have hrr : r * (r - f) = m := by
    have : (r + r) * (r + r - 2 * f) = 4 * (m : ℤ) := by
      rw [← hr]; linear_combination hprod
    have h4 : 4 * (r * (r - f)) = 4 * m := by linear_combination this
    linarith
  rcases lt_trichotomy r 0 with hneg | hzero | hpos
  · -- both factors negative
    have h2 : r - f < 0 := by linarith
    refine ⟨(-r).toNat, (f - r).toNat, by omega, by omega, by omega, ?_, ?_⟩
    · have : ((((-r).toNat * (f - r).toNat : ℕ)) : ℤ) = m := by
        push_cast
        rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
        linear_combination hrr
      exact_mod_cast this.symm
    · have e1 : (((-r).toNat : ℕ) : ℚ) = -(r : ℚ) := by
        have : (((-r).toNat : ℕ) : ℤ) = -r := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      have e2 : (((f - r).toNat : ℕ) : ℚ) = (f : ℚ) - r := by
        have : (((f - r).toNat : ℕ) : ℤ) = f - r := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [e1, e2]
      have ht : (t : ℚ) = 2 * r - f := by
        have : t = 2 * r - f := by linarith
        exact_mod_cast this
      have hfr : (f : ℚ) - r ≠ 0 := by
        have : (0 : ℚ) < (f : ℚ) - r := by
          have : (0 : ℤ) < f - r := by omega
          exact_mod_cast this
        exact this.ne'
      have hd : (t : ℚ) - f ≠ 0 := by
        rw [ht]; intro hc; apply hfr; linarith
      rw [div_eq_div_iff hd hfr, ht]; ring
  · exfalso; rw [hzero] at hrr; simp at hrr; omega
  · have h2 : 0 < r - f := by
      by_contra hc
      have hc : r - f ≤ 0 := not_lt.mp hc
      have : r * (r - f) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos.le hc
      omega
    refine ⟨r.toNat, (r - f).toNat, by omega, by omega, by omega, ?_, ?_⟩
    · have : (((r.toNat * (r - f).toNat : ℕ)) : ℤ) = m := by
        push_cast
        rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
        exact hrr
      exact_mod_cast this.symm
    · have e1 : ((r.toNat : ℕ) : ℚ) = (r : ℚ) := by
        have : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      have e2 : (((r - f).toNat : ℕ) : ℚ) = (r : ℚ) - f := by
        have : (((r - f).toNat : ℕ) : ℤ) = r - f := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [e1, e2]
      have ht : (t : ℚ) = 2 * r - f := by
        have : t = 2 * r - f := by linarith
        exact_mod_cast this
      have hfr : (r : ℚ) - f ≠ 0 := by
        have : (0 : ℚ) < (r : ℚ) - f := by exact_mod_cast h2
        exact this.ne'
      have hd : (t : ℚ) - f ≠ 0 := by
        rw [ht]; intro hc; apply hfr; linarith
      rw [div_eq_div_iff hd hfr, ht]; ring

lemma bwd (m d₁ d₂ : ℕ) (h1 : 0 < d₁) (h2 : 0 < d₂) (hne : d₁ ≠ d₂) (hm : m = d₁ * d₂) :
    ∃ t : ℤ, ∃ f : ℕ, 0 < f ∧ t ^ 2 - 4 * (m : ℤ) = (f : ℤ) ^ 2 ∧
      (d₁ : ℚ) / d₂ = ((t : ℚ) + f) / ((t : ℚ) - f) := by
  subst hm
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨-((d₁ : ℤ) + d₂), d₂ - d₁, by omega, ?_, ?_⟩
    · push_cast [hlt.le]; ring
    · have hd2 : (d₂ : ℚ) ≠ 0 := by positivity
      have hc : (((d₂ - d₁ : ℕ)) : ℚ) = (d₂ : ℚ) - d₁ := by push_cast [hlt.le]; ring
      rw [hc]; push_cast
      rw [show -((d₁ : ℚ) + d₂) + (d₂ - d₁) = -2 * d₁ by ring,
        show -((d₁ : ℚ) + d₂) - (d₂ - d₁) = -2 * d₂ by ring]
      field_simp
  · refine ⟨(d₁ : ℤ) + d₂, d₁ - d₂, by omega, ?_, ?_⟩
    · push_cast [hgt.le]; ring
    · have hd2 : (d₂ : ℚ) ≠ 0 := by positivity
      have hc : (((d₁ - d₂ : ℕ)) : ℚ) = (d₁ : ℚ) - d₂ := by push_cast [hgt.le]; ring
      rw [hc]; push_cast
      rw [show ((d₁ : ℚ) + d₂) + (d₁ - d₂) = 2 * d₁ by ring,
        show ((d₁ : ℚ) + d₂) - (d₁ - d₂) = 2 * d₂ by ring]
      field_simp

end OMA.P_arxiv_2101_06705

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_06705.main := by
  intro S m hm
  ext a
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hU, h1, t, f, hf, h, ha⟩
    obtain ⟨d₁, d₂, p1, p2, p3, p4, p5⟩ := OMA.P_arxiv_2101_06705.fwd t f m hm hf h
    exact ⟨hU, h1, d₁, d₂, p1, p2, p3, p4, ha.trans p5⟩
  · rintro ⟨hU, h1, d₁, d₂, p1, p2, p3, p4, ha⟩
    obtain ⟨t, f, q1, q2, q3⟩ := OMA.P_arxiv_2101_06705.bwd m d₁ d₂ p1 p2 p3 p4
    exact ⟨hU, h1, t, f, q1, q2, ha.trans q3⟩
