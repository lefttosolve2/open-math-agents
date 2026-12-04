import OMAStatements.S_mo_45135

open OMA.S_mo_45135

namespace OMA.P_mo_45135
end OMA.P_mo_45135

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_45135.main := by
  rintro ⟨F, p, hdeg, hF, hfix⟩
  have hinj : Function.Injective (fun x : ℝ => p.eval x) := by
    intro x y hxy
    simp only [hF] at hxy
    exact F.symm.injective (add_left_cancel (F.injective hxy))
  have hcont : Continuous (fun x : ℝ => p.eval x) := p.continuous
  have hroot : ∀ x y : ℝ, p.eval x - x ≤ 0 → 0 ≤ p.eval y - y → False := by
    intro x y hx hy
    have hc : Continuous (fun x : ℝ => p.eval x - x) := hcont.sub continuous_id
    obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨x, hx⟩ ⟨y, hy⟩
    exact hfix z (sub_eq_zero.mp hz)
  rcases hcont.strictMono_of_inj hinj with hm | ha
  · have hp0 : p ≠ 0 := by rintro rfl; simp at hdeg
    have h0X : (0 : WithBot ℕ) < (X : ℝ[X]).degree := by rw [degree_X]; exact zero_lt_one
    have hXlt : (X : ℝ[X]).degree < p.degree := by
      rw [degree_X, degree_eq_natDegree hp0]; exact_mod_cast (by omega : 1 < p.natDegree)
    have hqdeg : 0 < (p - X).degree := by
      rw [degree_sub_eq_left_of_degree_lt hXlt]; exact h0X.trans hXlt
    have hqlc : (p - X).leadingCoeff = p.leadingCoeff := leadingCoeff_sub_of_degree_lt hXlt
    have hrnat : (p.comp (-X)).natDegree = p.natDegree := by rw [natDegree_comp]; simp
    have hr0 : p.comp (-X) ≠ 0 := by
      intro h; rw [h] at hrnat; simp at hrnat; omega
    have hXltr : (X : ℝ[X]).degree < (p.comp (-X)).degree := by
      rw [degree_X, degree_eq_natDegree hr0, hrnat]; exact_mod_cast (by omega : 1 < p.natDegree)
    have hreval : ∀ x : ℝ, (p.comp (-X)).eval x = p.eval (-x) := by intro x; simp
    have hapos : 0 < p.leadingCoeff := by
      by_contra hneg
      have ht := p.tendsto_atBot_of_leadingCoeff_nonpos (h0X.trans hXlt) (not_lt.mp hneg)
      obtain ⟨x, hx1, hx2⟩ := ((ht.eventually (Filter.eventually_lt_atBot (p.eval 0))).and
        (Filter.eventually_ge_atTop 0)).exists
      have h3 : p.eval 0 ≤ p.eval x := hm.monotone hx2
      have h4 : p.eval x < p.eval 0 := hx1
      linarith
    obtain ⟨y, hy⟩ : ∃ y : ℝ, 0 ≤ p.eval y - y := by
      have ht := (p - X).tendsto_atTop_of_leadingCoeff_nonneg hqdeg (by rw [hqlc]; exact hapos.le)
      obtain ⟨y, hy⟩ := (ht.eventually (Filter.eventually_ge_atTop 0)).exists
      exact ⟨y, by simpa using hy⟩
    rcases lt_or_ge 0 (p.comp (-X)).leadingCoeff with hb | hb
    · have ht := (p.comp (-X)).tendsto_atTop_of_leadingCoeff_nonneg (h0X.trans hXltr) hb.le
      obtain ⟨x, hx1, hx2⟩ := ((ht.eventually (Filter.eventually_gt_atTop (p.eval 0))).and
        (Filter.eventually_ge_atTop 0)).exists
      have hx1' : p.eval 0 < p.eval (-x) := by simpa using hx1
      have h3 : p.eval (-x) ≤ p.eval 0 := hm.monotone (neg_nonpos.mpr hx2)
      linarith
    · have hlc : (p.comp (-X) + X).leadingCoeff = (p.comp (-X)).leadingCoeff :=
        leadingCoeff_add_of_degree_lt' hXltr
      have hd : 0 < (p.comp (-X) + X).degree := by
        rw [degree_add_eq_left_of_degree_lt hXltr]; exact h0X.trans hXltr
      have ht := (p.comp (-X) + X).tendsto_atBot_of_leadingCoeff_nonpos hd (by rw [hlc]; exact hb)
      obtain ⟨x, hx⟩ := (ht.eventually (Filter.eventually_le_atBot 0)).exists
      have hx' : p.eval (-x) - (-x) ≤ 0 := by simpa using hx
      exact hroot _ _ hx' hy
  · rcases le_total (p.eval 0) 0 with hc | hc
    · have h3 : p.eval 0 ≤ p.eval (p.eval 0) := ha.antitone hc
      exact hroot 0 (p.eval 0) (by simpa using hc) (by linarith)
    · have h3 : p.eval (p.eval 0) ≤ p.eval 0 := ha.antitone hc
      exact hroot (p.eval 0) 0 (by linarith) (by simpa using hc)
