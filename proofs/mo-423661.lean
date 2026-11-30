import OMAStatements.S_mo_423661
import Mathlib


open Function in
theorem OMA.key (g : ℤ × ℤ → ℂ) (hg : Summable g) (k2 k4 : ℂ)
    (h2 : ∀ u v : ℤ, g (u + v, u - v) = k2 * g (u, v))
    (h4 : ∀ c d : ℤ, g (2 * c, 2 * d) = k4 * g (c, d))
    (hsym : ∀ a b : ℤ, g (a, b) = g (b, a)) :
    2 * ∑' p : ℤ × ℤ, g (2 * p.1, p.2) = (1 + 2 * k4 - k2) * ∑' p : ℤ × ℤ, g p := by
  set S1 : Set (ℤ × ℤ) := {p | Even p.1} with hS1
  set S2 : Set (ℤ × ℤ) := {p | Even p.2} with hS2
  set S3 : Set (ℤ × ℤ) := {p | Even (p.1 + p.2)} with hS3
  set S4 : Set (ℤ × ℤ) := {p | Even p.1 ∧ Even p.2} with hS4
  have mem : ∀ (S : Set (ℤ × ℤ)) (p : ℤ × ℤ), p ∈ support (S.indicator g) → p ∈ S := by
    intro S p hp
    by_contra h
    exact hp (Set.indicator_of_notMem h g)
  have e1 : ∑' p : ℤ × ℤ, g (2 * p.1, p.2) = ∑' p, S1.indicator g p := by
    have hinj : Injective (fun p : ℤ × ℤ => ((2 * p.1, p.2) : ℤ × ℤ)) := by
      intro p q h
      simp only [Prod.mk.injEq] at h
      ext <;> omega
    have hsupp : support (S1.indicator g) ⊆ Set.range (fun p : ℤ × ℤ => ((2 * p.1, p.2) : ℤ × ℤ)) := by
      intro p hp
      obtain ⟨c, hc⟩ := mem S1 p hp
      refine ⟨(c, p.2), ?_⟩
      ext
      · simp only; omega
      · simp only
    rw [← hinj.tsum_eq hsupp]
    apply tsum_congr
    intro p
    simp [hS1, Set.indicator]
  have e2 : ∑' p : ℤ × ℤ, g (2 * p.1, p.2) = ∑' p, S2.indicator g p := by
    have hinj : Injective (fun p : ℤ × ℤ => ((p.1, 2 * p.2) : ℤ × ℤ)) := by
      intro p q h
      simp only [Prod.mk.injEq] at h
      ext <;> omega
    have hsupp : support (S2.indicator g) ⊆ Set.range (fun p : ℤ × ℤ => ((p.1, 2 * p.2) : ℤ × ℤ)) := by
      intro p hp
      obtain ⟨c, hc⟩ := mem S2 p hp
      refine ⟨(p.1, c), ?_⟩
      ext
      · simp only
      · simp only; omega
    rw [← hinj.tsum_eq hsupp]
    rw [← (Equiv.prodComm ℤ ℤ).tsum_eq (fun p : ℤ × ℤ => g (2 * p.1, p.2))]
    apply tsum_congr
    intro p
    simp [hS2, Set.indicator, hsym (2 * p.2) p.1]
  have e3 : k2 * ∑' p : ℤ × ℤ, g p = ∑' p, S3.indicator g p := by
    have hinj : Injective (fun p : ℤ × ℤ => ((p.1 + p.2, p.1 - p.2) : ℤ × ℤ)) := by
      intro p q h
      simp only [Prod.mk.injEq] at h
      ext <;> omega
    have hsupp : support (S3.indicator g) ⊆
        Set.range (fun p : ℤ × ℤ => ((p.1 + p.2, p.1 - p.2) : ℤ × ℤ)) := by
      intro p hp
      obtain ⟨c, hc⟩ := mem S3 p hp
      refine ⟨(c, c - p.2), ?_⟩
      ext
      · simp only; omega
      · simp only; omega
    rw [← hinj.tsum_eq hsupp, ← tsum_mul_left]
    apply tsum_congr
    intro p
    simp [hS3, Set.indicator, h2 p.1 p.2]
  have e4 : k4 * ∑' p : ℤ × ℤ, g p = ∑' p, S4.indicator g p := by
    have hinj : Injective (fun p : ℤ × ℤ => ((2 * p.1, 2 * p.2) : ℤ × ℤ)) := by
      intro p q h
      simp only [Prod.mk.injEq] at h
      ext <;> omega
    have hsupp : support (S4.indicator g) ⊆
        Set.range (fun p : ℤ × ℤ => ((2 * p.1, 2 * p.2) : ℤ × ℤ)) := by
      intro p hp
      obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := mem S4 p hp
      refine ⟨(c, d), ?_⟩
      ext
      · simp only; omega
      · simp only; omega
    rw [← hinj.tsum_eq hsupp, ← tsum_mul_left]
    apply tsum_congr
    intro p
    simp [hS4, Set.indicator, h4 p.1 p.2]
  have hpt : ∀ p : ℤ × ℤ, S1.indicator g p + S2.indicator g p + S3.indicator g p =
      g p + 2 * S4.indicator g p := by
    intro p
    by_cases ha : Even p.1 <;> by_cases hb : Even p.2 <;>
      simp [hS1, hS2, hS3, hS4, Set.indicator, ha, hb, Int.even_add]
    ring
  have hsum : ∑' p, S1.indicator g p + ∑' p, S2.indicator g p + ∑' p, S3.indicator g p =
      ∑' p, g p + 2 * ∑' p, S4.indicator g p := by
    rw [← tsum_mul_left, ← (hg.indicator S1).tsum_add (hg.indicator S2),
      ← ((hg.indicator S1).add (hg.indicator S2)).tsum_add (hg.indicator S3),
      ← hg.tsum_add ((hg.indicator S4).mul_left 2)]
    exact tsum_congr hpt
  rw [← e1, ← e2, ← e3, ← e4] at hsum
  linear_combination hsum

theorem OMA.summable_aux (s : ℂ) (hs : 1 < s.re) :
    Summable (fun p : ℤ × ℤ => ((((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 : ℝ) : ℂ)) ^ (-s)) := by
  have hk : 2 < 2 * s.re := by linarith
  have h0 := EisensteinSeries.summable_one_div_norm_rpow hk
  rw [← (finTwoArrowEquiv ℤ).symm.summable_iff] at h0
  refine Summable.of_norm_bounded h0 ?_
  intro p
  simp only [Function.comp_def, finTwoArrowEquiv_symm_apply]
  by_cases hp : p = 0
  · subst hp
    have hs0 : -s ≠ 0 := by
      intro h
      have : s.re = 0 := by
        have := congrArg Complex.re h
        simpa using this
      linarith
    have hk0 : -(2 * s.re) ≠ 0 := by linarith
    simp [Complex.zero_cpow hs0]
    rw [show (![0, 0] : Fin 2 → ℤ) = 0 from by ext i; fin_cases i <;> rfl]
    simp [Real.zero_rpow hk0]
  · set m : ℝ := ‖(![p.1, p.2] : Fin 2 → ℤ)‖ with hm
    have hne : (![p.1, p.2] : Fin 2 → ℤ) ≠ 0 := by
      intro h
      apply hp
      have h1 := congrFun h 0
      have h2 := congrFun h 1
      simp at h1 h2
      ext <;> simp [h1, h2]
    have hmpos : 0 < m := norm_pos_iff.mpr hne
    set n : ℝ := (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 with hn
    have hmn : m ^ 2 ≤ n := by
      have hle : m ≤ Real.sqrt n := by
        rw [hm, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
        intro i
        fin_cases i
        · show ‖p.1‖ ≤ Real.sqrt n
          apply Real.le_sqrt_of_sq_le
          rw [Int.norm_eq_abs, sq_abs]
          nlinarith [sq_nonneg (p.2 : ℝ)]
        · show ‖p.2‖ ≤ Real.sqrt n
          apply Real.le_sqrt_of_sq_le
          rw [Int.norm_eq_abs, sq_abs]
          nlinarith [sq_nonneg (p.1 : ℝ)]
      have hn0 : 0 ≤ n := by positivity
      calc m ^ 2 ≤ (Real.sqrt n) ^ 2 := by gcongr
        _ = n := Real.sq_sqrt hn0
    have hnpos : 0 < n := lt_of_lt_of_le (by positivity) hmn
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hnpos]
    have h1 : m ^ (-(2 * s.re)) = (m ^ 2) ^ (-s.re) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hmpos.le]
      congr 1
      ring
    rw [h1]
    simp only [Complex.neg_re]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hmn (by linarith)

theorem OMA.solution : type_of% @OMA.S_mo_423661.main := by
  intro s hs
  set g : ℤ × ℤ → ℂ := fun p => ((((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 : ℝ) : ℂ)) ^ (-s) with hgdef
  have hs0 : -s ≠ 0 := by
    intro h
    have : s.re = 0 := by
      have := congrArg Complex.re h
      simpa using this
    linarith
  have hg : Summable g := OMA.summable_aux s hs
  have h2 : ∀ u v : ℤ, g (u + v, u - v) = (2 : ℂ) ^ (-s) * g (u, v) := by
    intro u v
    simp only [hgdef]
    have : (((u + v : ℤ) : ℝ) ^ 2 + ((u - v : ℤ) : ℝ) ^ 2 : ℝ) = 2 * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) := by
      push_cast; ring
    rw [this, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by norm_num) (by positivity)]
    norm_num
  have h4 : ∀ c d : ℤ, g (2 * c, 2 * d) = ((2 : ℂ) ^ (-s) * (2 : ℂ) ^ (-s)) * g (c, d) := by
    intro c d
    simp only [hgdef]
    have : (((2 * c : ℤ) : ℝ) ^ 2 + ((2 * d : ℤ) : ℝ) ^ 2 : ℝ)
        = 2 * (2 * ((c : ℝ) ^ 2 + (d : ℝ) ^ 2)) := by
      push_cast; ring
    rw [this, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by norm_num) (by positivity),
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by norm_num) (by positivity)]
    norm_num
    ring
  have hsym : ∀ a b : ℤ, g (a, b) = g (b, a) := by
    intro a b
    simp only [hgdef]
    rw [add_comm]
  have key := OMA.key g hg _ _ h2 h4 hsym
  have hL : ∀ p : ℤ × ℤ, (if p = 0 then (0 : ℂ) else ((4 * p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℂ) ^ (-s))
      = g (2 * p.1, p.2) := by
    intro p
    by_cases hp : p = 0
    · subst hp
      simp [hgdef, Complex.zero_cpow hs0]
    · simp only [hp, if_false, hgdef]
      congr 1
      push_cast
      ring
  have hR : ∀ p : ℤ × ℤ, (if p = 0 then (0 : ℂ) else ((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℂ) ^ (-s))
      = g p := by
    intro p
    by_cases hp : p = 0
    · subst hp
      simp [hgdef, Complex.zero_cpow hs0]
    · simp only [hp, if_false, hgdef]
      congr 1
      push_cast
      ring
  rw [tsum_congr hL, tsum_congr hR]
  have h22 : (2 : ℂ) ^ (1 - 2 * s) = 2 * ((2 : ℂ) ^ (-s) * (2 : ℂ) ^ (-s)) := by
    rw [show (1 - 2 * s : ℂ) = 1 + (-s + -s) by ring,
      Complex.cpow_add _ _ (by norm_num), Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
  rw [h22]
  linear_combination (1 / 2 : ℂ) * key
