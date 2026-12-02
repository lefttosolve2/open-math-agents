import OMAStatements.S_arxiv_2302_05791

/-!
Proof of OMA.S_arxiv_2302_05791.main.

With `q = μ₃(θ₄ − θ₃)`: (s2-f1), (s2-f2) give `θ₂ = θ₁ + m₁q`, `θ₅ = −m₅q`, `θ₃ = θ₄ − m₃q`,
and (s2-f3) with `m₁ + m₃ = 1 − m₅`, `m₂ = 1 − m₄` gives `q = (θ₄ − m₄θ₁)/(m₄ − m₅)`, where
`m₄ − m₅ > 0` by (2s-mv). On `Θ_L` (rewritten as `θ₄ < (m₄ − (m₄ − m₅)/m₁)θ₁`, `m₄θ₁ < θ₄`
using `θ₁ < 0`) we get `q > 0` and `m₁q < −θ₁`, so `θ₂, θ₃, θ₅ < 0`; the set is open as a
finite intersection of strict linear inequalities and contains `(−1, −(m₄ − ε))` for small `ε`.
-/

namespace OMA.P_arxiv_2302_05791

open OMA.S_arxiv_2302_05791

/-- every solution has the explicit form -/
lemma solve (m1 m2 m3 m4 m5 θ1 θ2 θ3 θ4 θ5 : ℝ) (h1 : 0 < m1) (h2 : 0 < m2) (h3 : 0 < m3)
    (h4 : 0 < m4) (h5 : 0 < m5) (hs : m1 + m3 + m5 = 1) (hs2 : m2 + m4 = 1) (hd : m5 < m4)
    (hL : LinSys m1 m2 m3 m4 m5 θ1 θ2 θ3 θ4 θ5) :
    θ2 = θ1 + m1 * ((θ4 - θ1 * m4) / (m4 - m5)) ∧ θ3 = θ4 - m3 * ((θ4 - θ1 * m4) / (m4 - m5)) ∧
      θ5 = -m5 * ((θ4 - θ1 * m4) / (m4 - m5)) := by
  obtain ⟨e1, e2, e3⟩ := hL
  have hne : m4 - m5 ≠ 0 := by linarith
  set q := (θ4 - θ3) / m3 with hq
  have a1 : θ2 = θ1 + m1 * q := by
    rw [hq]; field_simp at e1 ⊢; linarith
  have a2 : θ5 = -m5 * q := by
    rw [hq]; field_simp at e2 ⊢; linarith
  have a3 : θ3 = θ4 - m3 * q := by rw [hq]; field_simp; ring
  rw [a1, a2, a3] at e3
  have hm1 : m1 = 1 - m3 - m5 := by linarith
  have hm2 : m2 = 1 - m4 := by linarith
  have hqv : q = (θ4 - θ1 * m4) / (m4 - m5) := by
    rw [eq_div_iff hne]
    field_simp at e3
    rw [hm1, hm2] at e3
    rw [hm1] at *
    nlinarith [e3]
  refine ⟨by rw [a1, hqv], by rw [a3, hqv], by rw [a2, hqv]⟩

end OMA.P_arxiv_2302_05791

open OMA.P_arxiv_2302_05791 OMA.S_arxiv_2302_05791 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_05791.main := by
  intro m1 m2 m3 m4 m5 h1 h2 h3 h4 h5 hs hs2 hlt
  have hd : m5 < m4 := by linarith
  have hne : m4 - m5 ≠ 0 := by linarith
  have hLb : m4 - ((1 / m5) * m4 - 1) / (m1 * (1 / m5)) = m4 - (m4 - m5) / m1 := by
    field_simp
  have hset : ThetaL m1 m4 m5 =
      {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0 ∧ p.2 < (m4 - (m4 - m5) / m1) * p.1 ∧ m4 * p.1 < p.2} := by
    ext ⟨a, b⟩
    simp only [ThetaL, Set.mem_ofPred_eq, hLb]
    constructor
    · rintro ⟨ha, hb, hl, hr⟩
      refine ⟨ha, hb, ?_, ?_⟩
      · rwa [lt_div_iff_of_neg ha] at hl
      · rwa [div_lt_iff_of_neg ha] at hr
    · rintro ⟨ha, hb, hl, hr⟩
      refine ⟨ha, hb, ?_, ?_⟩
      · rwa [lt_div_iff_of_neg ha]
      · rwa [div_lt_iff_of_neg ha]
  refine ⟨fun θ1 θ4 => ?_, ?_, ?_, ?_⟩
  · set q := (θ4 - θ1 * m4) / (m4 - m5) with hq
    refine ⟨(θ1 + m1 * q, θ4 - m3 * q, -m5 * q), ?_, ?_⟩
    · have hm1 : m1 = 1 - m3 - m5 := by linarith
      have hm2 : m2 = 1 - m4 := by linarith
      refine ⟨?_, ?_, ?_⟩
      · simp only; field_simp; ring
      · simp only; field_simp; ring
      · simp only
        rw [hq]
        field_simp
        rw [hm1, hm2]
        ring
    · rintro ⟨a, b, c⟩ hL
      obtain ⟨e1, e2, e3⟩ := solve m1 m2 m3 m4 m5 θ1 a b θ4 c h1 h2 h3 h4 h5 hs hs2 hd hL
      rw [e1, e2, e3]
  · set ε := min m4 ((m4 - m5) / m1) / 2 with hε
    have hε0 : 0 < ε := by
      have : 0 < (m4 - m5) / m1 := div_pos (by linarith) h1
      have := lt_min h4 this
      linarith
    have hεa : ε < m4 := by
      have := min_le_left m4 ((m4 - m5) / m1); linarith
    have hεb : ε < (m4 - m5) / m1 := by
      have := min_le_right m4 ((m4 - m5) / m1); linarith
    refine ⟨(-1, -(m4 - ε)), ?_⟩
    rw [hset]
    simp only [Set.mem_ofPred_eq]
    refine ⟨by norm_num, by linarith, by linarith, by linarith⟩
  · rw [hset]
    refine IsOpen.inter (isOpen_lt continuous_fst continuous_const)
      (IsOpen.inter (isOpen_lt continuous_snd continuous_const)
        (IsOpen.inter (isOpen_lt continuous_snd (continuous_const.mul continuous_fst))
          (isOpen_lt (continuous_const.mul continuous_fst) continuous_snd)))
  · intro θ1 θ4 θ2 θ3 θ5 hmem hL
    rw [hset] at hmem
    obtain ⟨ha, hb, hl, hr⟩ := hmem
    simp only at ha hb hl hr
    obtain ⟨e1, e2, e3⟩ := solve m1 m2 m3 m4 m5 θ1 θ2 θ3 θ4 θ5 h1 h2 h3 h4 h5 hs hs2 hd hL
    have hpos : 0 < m4 - m5 := by linarith
    have hqpos : 0 < (θ4 - θ1 * m4) / (m4 - m5) := div_pos (by linarith) hpos
    refine ⟨?_, ?_, ?_⟩
    · rw [e1]
      have : m1 * ((θ4 - θ1 * m4) / (m4 - m5)) < -θ1 := by
        rw [← mul_div_assoc, div_lt_iff₀ hpos]
        have hl' : θ4 < m4 * θ1 - (m4 - m5) / m1 * θ1 := by linarith
        have : m1 * θ4 < m1 * (m4 * θ1) - (m4 - m5) * θ1 := by
          have := mul_lt_mul_of_pos_left hl' h1
          have e : m1 * ((m4 - m5) / m1 * θ1) = (m4 - m5) * θ1 := by field_simp
          rw [mul_sub, e] at this
          linarith
        nlinarith
      linarith
    · rw [e2]; nlinarith
    · rw [e3]; nlinarith
