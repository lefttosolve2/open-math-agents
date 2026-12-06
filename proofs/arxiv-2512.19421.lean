import OMAStatements.S_arxiv_2512_19421

open Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_19421.main := by
  intro c₁ c₂ α β q hc₁ h₁ hₘ h₂
  by_cases hn : β = α
  · subst β
    simp
  have hlt : β < α := lt_of_le_of_ne hₘ hn
  have hβ : 0 < β := hc₁.trans_le h₁
  have hα : 0 < α := hβ.trans hlt
  obtain ⟨c, hc, hder⟩ := exists_hasDerivAt_eq_slope (f := fun x : ℝ => x ^ q)
    (f' := fun x => q * x ^ (q - 1)) hlt
    (continuousOn_id.rpow_const (fun x hx => Or.inl (hβ.trans_le hx.1).ne'))
    (fun x hx => Real.hasDerivAt_rpow_const (Or.inl (hβ.trans hx.1).ne'))
  have hcₗ : c₁ ≤ c := h₁.trans hc.1.le
  have hcᵣ : c ≤ c₂ := hc.2.le.trans h₂
  have hc₀ : 0 < c := hc₁.trans_le hcₗ
  have hc₂ : 0 < c₂ := hc₀.trans_le hcᵣ
  have hdiff : 0 ≤ α - β := sub_nonneg.mpr hₘ
  have hEq : q * c ^ (q - 1) * (α - β) = α ^ q - β ^ q :=
    (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hder
  have bounds {a b d e : ℝ} (hq : 0 < q)
      (hl : a / b ≤ c ^ (q - 1)) (hu : c ^ (q - 1) ≤ d / e) :
      q * (a / b) * (α - β) ≤ α ^ q - β ^ q ∧
        α ^ q - β ^ q ≤ q * (d / e) * (α - β) := by
    rw [← hEq]
    exact ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hq.le) hdiff,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hq.le) hdiff⟩
  constructor
  · intro hq
    have hq₀ : 0 < q := by linarith
    apply bounds hq₀
    · rw [Real.rpow_sub_one hc₀.ne']
      gcongr
    · rw [Real.rpow_sub_one hc₀.ne']
      gcongr
  · intro hq hq₁
    have he : 0 ≤ 2 - q := by linarith
    have heq : c ^ (q - 1) = c / c ^ (2 - q) := by
      calc
        c ^ (q - 1) = c ^ (1 - (2 - q)) := by congr 1; ring
        _ = _ := by rw [Real.rpow_sub hc₀, Real.rpow_one]
    apply bounds hq
    · rw [heq]
      gcongr
    · rw [heq]
      gcongr
