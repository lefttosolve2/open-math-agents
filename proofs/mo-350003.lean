import OMAStatements.S_mo_350003
import Mathlib

namespace OMA_mo_350003

/-- The rational circle `ℚ / ℤ`. -/
abbrev QCirc := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

/-- Nonnegative rationals. -/
abbrev QNN := { q : ℚ // 0 ≤ q }

/-- The underlying set of the circular Bing space: `(ℚ / ℤ) × ℚ_{≥ 0}`. -/
abbrev BCirc := QCirc × QNN

/-- Map `ℝ → ℂ` via `t ↦ exp(2π i t)`. -/
noncomputable def phi (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * t)

private lemma phi_add_int (t : ℝ) (k : ℤ) : phi (t + k) = phi t := by
  unfold phi
  have h : 2 * ↑Real.pi * Complex.I * ↑(t + k) =
      2 * ↑Real.pi * Complex.I * ↑t + (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma phi_eq_iff (x y : ℝ) : phi x = phi y ↔ ∃ k : ℤ, x - y = k := by
  unfold phi
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hne : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h1 : (2 * ↑Real.pi * Complex.I) * ((x - y : ℝ) : ℂ) =
        (2 * ↑Real.pi * Complex.I) * (k : ℂ) := by
      push_cast
      linear_combination hk
    have h2 : ((x - y : ℝ) : ℂ) = (k : ℂ) := mul_left_cancel₀ hne h1
    exact_mod_cast h2
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h2 : ((x - y : ℝ) : ℂ) = (k : ℂ) := by exact_mod_cast hk
    push_cast at h2
    linear_combination (2 * ↑Real.pi * Complex.I) * h2

private lemma phi_norm (t : ℝ) : ‖phi t‖ = 1 := by
  unfold phi
  have h : 2 * ↑Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma phi_nat_mul (n : ℕ) (t : ℝ) : phi (n * t) = (phi t) ^ n := by
  unfold phi
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast; ring

private lemma continuous_phi : Continuous phi := by
  unfold phi
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

/-- Well-defined `ℚ / ℤ → ℂ` sending `a mod 1` to `exp(2π i a)`. -/
noncomputable def phiQ : QCirc → ℂ :=
  Quotient.lift (fun q : ℚ => phi (q : ℝ)) (by
    intro a b hab
    have hab' : (a : QCirc) = (b : QCirc) := Quotient.sound hab
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hab'
    rcases hab' with ⟨k, hk⟩
    simp only [zsmul_eq_mul, mul_one] at hk
    have hba : (b : ℝ) = (a : ℝ) + (k : ℤ) := by
      have : b = a + (k : ℚ) := by linarith
      rw [this]; push_cast; rfl
    rw [hba, phi_add_int])

private lemma phiQ_mk (q : ℚ) : phiQ (q : QCirc) = phi (q : ℝ) := rfl

private lemma phiQ_norm (a : QCirc) : ‖phiQ a‖ = 1 := by
  induction a using QuotientAddGroup.induction_on with
  | H q => exact phi_norm (q : ℝ)

private lemma phiQ_nsmul (n : ℕ) (a : QCirc) : phiQ (n • a) = (phiQ a) ^ n := by
  induction a using QuotientAddGroup.induction_on with
  | H q =>
    change phiQ ((n • q : ℚ) : QCirc) = (phiQ (q : QCirc)) ^ n
    rw [phiQ_mk, phiQ_mk, nsmul_eq_mul, Rat.cast_mul, Rat.cast_natCast, phi_nat_mul]

/-- Left and right feet of a point in `BCirc` on the unit circle `ℂ`. -/
noncomputable def footL (p : BCirc) : ℂ :=
  phiQ p.1 * phi (-(p.2.1 : ℝ) / Real.sqrt 2)

noncomputable def footR (p : BCirc) : ℂ :=
  phiQ p.1 * phi ((p.2.1 : ℝ) / Real.sqrt 2)

private lemma footL_mk (q : ℚ) (b : QNN) :
    footL ((q : QCirc), b) = phi ((q : ℝ) - (b.1 : ℝ) / Real.sqrt 2) := by
  unfold footL
  rw [phiQ_mk]
  unfold phi
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private lemma footR_mk (q : ℚ) (b : QNN) :
    footR ((q : QCirc), b) = phi ((q : ℝ) + (b.1 : ℝ) / Real.sqrt 2) := by
  unfold footR
  rw [phiQ_mk]
  unfold phi
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private lemma footL_norm (p : BCirc) : ‖footL p‖ = 1 := by
  unfold footL
  rw [norm_mul, phiQ_norm, phi_norm, mul_one]

private lemma footR_norm (p : BCirc) : ‖footR p‖ = 1 := by
  unfold footR
  rw [norm_mul, phiQ_norm, phi_norm, mul_one]

private lemma footL_zero (a : QCirc) : footL (a, ⟨0, le_rfl⟩) = phiQ a := by
  unfold footL; simp [phi]

private lemma footR_zero (a : QCirc) : footR (a, ⟨0, le_rfl⟩) = phiQ a := by
  unfold footR; simp [phi]

/-- The circular Bing topology on `BCirc`. -/
noncomputable instance instTopologicalSpaceBCirc : TopologicalSpace BCirc where
  IsOpen U := ∀ p ∈ U, ∃ ε : ℝ, 0 < ε ∧ ∀ x : QCirc,
    (‖phiQ x - footL p‖ < ε ∨ ‖phiQ x - footR p‖ < ε) → (x, ⟨0, le_rfl⟩) ∈ U
  isOpen_univ := fun _ _ => ⟨1, one_pos, fun _ _ => trivial⟩
  isOpen_inter U V hU hV := by
    rintro p ⟨hpU, hpV⟩
    obtain ⟨ε₁, hε₁, h1⟩ := hU p hpU
    obtain ⟨ε₂, hε₂, h2⟩ := hV p hpV
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun x hx => ⟨h1 x ?_, h2 x ?_⟩⟩
    · exact hx.imp (fun h => lt_of_lt_of_le h (min_le_left _ _))
        (fun h => lt_of_lt_of_le h (min_le_left _ _))
    · exact hx.imp (fun h => lt_of_lt_of_le h (min_le_right _ _))
        (fun h => lt_of_lt_of_le h (min_le_right _ _))
  isOpen_sUnion S hS := by
    rintro p ⟨U, hUS, hpU⟩
    obtain ⟨ε, hε, hU⟩ := hS U hUS p hpU
    exact ⟨ε, hε, fun x hx => ⟨U, hUS, hU x hx⟩⟩

/-- Basic open neighborhood of `p` of radius `ε > 0`. -/
def basicOpen (p : BCirc) (ε : ℝ) : Set BCirc :=
  {q | q = p ∨ (q.2.1 = 0 ∧ (‖phiQ q.1 - footL p‖ < ε ∨ ‖phiQ q.1 - footR p‖ < ε))}

private lemma isOpen_basicOpen (p : BCirc) {ε : ℝ} (hε : 0 < ε) :
    IsOpen (basicOpen p ε) := by
  rintro q (rfl | ⟨hq0, hq⟩)
  · refine ⟨ε, hε, fun x hx => Or.inr ⟨rfl, hx⟩⟩
  · rcases hq with hL | hR
    · refine ⟨ε - ‖phiQ q.1 - footL p‖, sub_pos.mpr hL, fun x hx => Or.inr ⟨rfl, Or.inl ?_⟩⟩
      have hqeq : q = (q.1, ⟨0, le_rfl⟩) := Prod.ext rfl (Subtype.ext hq0)
      rw [hqeq, footL_zero, footR_zero, or_self] at hx
      calc ‖phiQ x - footL p‖
          = ‖(phiQ x - phiQ q.1) + (phiQ q.1 - footL p)‖ := by ring_nf
        _ ≤ ‖phiQ x - phiQ q.1‖ + ‖phiQ q.1 - footL p‖ := norm_add_le _ _
        _ < (ε - ‖phiQ q.1 - footL p‖) + ‖phiQ q.1 - footL p‖ := by linarith
        _ = ε := by ring
    · refine ⟨ε - ‖phiQ q.1 - footR p‖, sub_pos.mpr hR, fun x hx => Or.inr ⟨rfl, Or.inr ?_⟩⟩
      have hqeq : q = (q.1, ⟨0, le_rfl⟩) := Prod.ext rfl (Subtype.ext hq0)
      rw [hqeq, footL_zero, footR_zero, or_self] at hx
      calc ‖phiQ x - footR p‖
          = ‖(phiQ x - phiQ q.1) + (phiQ q.1 - footR p)‖ := by ring_nf
        _ ≤ ‖phiQ x - phiQ q.1‖ + ‖phiQ q.1 - footR p‖ := norm_add_le _ _
        _ < (ε - ‖phiQ q.1 - footR p‖) + ‖phiQ q.1 - footR p‖ := by linarith
        _ = ε := by ring

/-- Auxiliary irrationality lemma: `a + b / √2 = k` for `a, b ∈ ℚ`, `k ∈ ℤ` implies `b = 0` and `a = k`. -/
private lemma rat_add_div_sqrt_two_eq_int {a b : ℚ} {k : ℤ}
    (h : (a : ℝ) + (b : ℝ) / Real.sqrt 2 = k) : b = 0 ∧ a = k := by
  have hsq : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hb : b = 0 := by
    by_contra hb0
    have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast hb0
    have hrat : Real.sqrt 2 = (((b / ((k : ℚ) - a) : ℚ)) : ℝ) := by
      have hka : (k : ℝ) - (a : ℝ) = (b : ℝ) / Real.sqrt 2 := by linarith
      have hka_ne : (k : ℝ) - (a : ℝ) ≠ 0 := by
        rw [hka]; exact div_ne_zero hbr hsq
      push_cast
      field_simp [hsq, hka_ne] at hka ⊢
      linarith
    exact irrational_sqrt_two ⟨b / ((k : ℚ) - a), hrat.symm⟩
  refine ⟨hb, ?_⟩
  subst hb
  simp only [Rat.cast_zero, zero_div, add_zero] at h
  exact_mod_cast h

/-- Distinct points in `BCirc` have completely disjoint feet on the unit circle. -/
private lemma feet_disjoint {p q : BCirc} (hpq : p ≠ q) :
    footL p ≠ footL q ∧ footL p ≠ footR q ∧ footR p ≠ footL q ∧ footR p ≠ footR q := by
  rcases p with ⟨a1, b1⟩
  rcases q with ⟨a2, b2⟩
  induction a1 using QuotientAddGroup.induction_on with
  | H q1 =>
  induction a2 using QuotientAddGroup.induction_on with
  | H q2 =>
  have hne : ((q1 : QCirc), b1) ≠ ((q2 : QCirc), b2) := hpq
  have mk_eq : ∀ (x y : ℚ), (x : QCirc) = (y : QCirc) ↔ ∃ k : ℤ, x - y = k := by
    intro x y
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨-k, ?_⟩
      simp only [zsmul_eq_mul, mul_one] at hk
      push_cast; linarith
    · rintro ⟨k, hk⟩
      refine ⟨-k, ?_⟩
      simp only [zsmul_eq_mul, mul_one]
      push_cast; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    rw [footL_mk, footL_mk, phi_eq_iff] at h
    rcases h with ⟨k, hk⟩
    have hk' : ((q1 - q2 : ℚ) : ℝ) + ((b2.1 - b1.1 : ℚ) : ℝ) / Real.sqrt 2 = k := by
      push_cast; ring_nf at hk ⊢; linarith
    obtain ⟨hb, ha⟩ := rat_add_div_sqrt_two_eq_int hk'
    apply hne
    refine Prod.ext ((mk_eq q1 q2).mpr ⟨k, ha⟩) (Subtype.ext (by linarith))
  · intro h
    rw [footL_mk, footR_mk, phi_eq_iff] at h
    rcases h with ⟨k, hk⟩
    have hk' : ((q1 - q2 : ℚ) : ℝ) + ((-(b1.1 + b2.1) : ℚ) : ℝ) / Real.sqrt 2 = k := by
      push_cast; ring_nf at hk ⊢; linarith
    obtain ⟨hb, ha⟩ := rat_add_div_sqrt_two_eq_int hk'
    have hb1 : b1.1 = 0 := by linarith [b1.2, b2.2]
    have hb2 : b2.1 = 0 := by linarith [b1.2, b2.2]
    apply hne
    refine Prod.ext ((mk_eq q1 q2).mpr ⟨k, ha⟩) (Subtype.ext (by linarith))
  · intro h
    rw [footR_mk, footL_mk, phi_eq_iff] at h
    rcases h with ⟨k, hk⟩
    have hk' : ((q1 - q2 : ℚ) : ℝ) + ((b1.1 + b2.1 : ℚ) : ℝ) / Real.sqrt 2 = k := by
      push_cast; ring_nf at hk ⊢; linarith
    obtain ⟨hb, ha⟩ := rat_add_div_sqrt_two_eq_int hk'
    have hb1 : b1.1 = 0 := by linarith [b1.2, b2.2]
    have hb2 : b2.1 = 0 := by linarith [b1.2, b2.2]
    apply hne
    refine Prod.ext ((mk_eq q1 q2).mpr ⟨k, ha⟩) (Subtype.ext (by linarith))
  · intro h
    rw [footR_mk, footR_mk, phi_eq_iff] at h
    rcases h with ⟨k, hk⟩
    have hk' : ((q1 - q2 : ℚ) : ℝ) + ((b1.1 - b2.1 : ℚ) : ℝ) / Real.sqrt 2 = k := by
      push_cast; ring_nf at hk ⊢; linarith
    obtain ⟨hb, ha⟩ := rat_add_div_sqrt_two_eq_int hk'
    apply hne
    refine Prod.ext ((mk_eq q1 q2).mpr ⟨k, ha⟩) (Subtype.ext (by linarith))

private instance instT2SpaceBCirc : T2Space BCirc where
  t2 p q hpq := by
    obtain ⟨h1, h2, h3, h4⟩ := feet_disjoint hpq
    set d := min (min ‖footL p - footL q‖ ‖footL p - footR q‖)
                 (min ‖footR p - footL q‖ ‖footR p - footR q‖)
    have hd : 0 < d := by
      simp only [d, lt_min_iff, norm_pos_iff, sub_ne_zero]
      exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    have hdLL : d ≤ ‖footL p - footL q‖ := le_trans (min_le_left _ _) (min_le_left _ _)
    have hdLR : d ≤ ‖footL p - footR q‖ := le_trans (min_le_left _ _) (min_le_right _ _)
    have hdRL : d ≤ ‖footR p - footL q‖ := le_trans (min_le_right _ _) (min_le_left _ _)
    have hdRR : d ≤ ‖footR p - footR q‖ := le_trans (min_le_right _ _) (min_le_right _ _)
    refine ⟨basicOpen p (d / 2), basicOpen q (d / 2),
      isOpen_basicOpen p (half_pos hd), isOpen_basicOpen q (half_pos hd),
      Or.inl rfl, Or.inl rfl, Set.disjoint_left.mpr ?_⟩
    rintro r (rfl | ⟨hr0, hrp⟩) (hqr | ⟨hq0, hrq⟩)
    · exact hpq hqr
    · have hp0 : r = (r.1, (⟨0, le_rfl⟩ : QNN)) := Prod.ext rfl (Subtype.ext hq0)
      have hfp : phiQ r.1 = footL r := by rw [← footL_zero r.1, ← hp0]
      rw [hfp] at hrq
      rcases hrq with hqL | hqR <;> linarith
    · subst hqr
      have hq0 : r = (r.1, (⟨0, le_rfl⟩ : QNN)) := Prod.ext rfl (Subtype.ext hr0)
      have hfq : phiQ r.1 = footL r := by rw [← footL_zero r.1, ← hq0]
      rw [hfq] at hrp
      rcases hrp with hpL | hpR
      · rw [norm_sub_rev] at hpL; linarith
      · rw [norm_sub_rev] at hpR; linarith
    · rcases hrp with hpL | hpR <;> rcases hrq with hqL | hqR
      · have htri : ‖footL p - footL q‖ ≤ ‖phiQ r.1 - footL p‖ + ‖phiQ r.1 - footL q‖ := by
          calc ‖footL p - footL q‖
              = ‖-(phiQ r.1 - footL p) + (phiQ r.1 - footL q)‖ := by ring_nf
            _ ≤ ‖-(phiQ r.1 - footL p)‖ + ‖phiQ r.1 - footL q‖ := norm_add_le _ _
            _ = ‖phiQ r.1 - footL p‖ + ‖phiQ r.1 - footL q‖ := by rw [norm_neg]
        linarith
      · have htri : ‖footL p - footR q‖ ≤ ‖phiQ r.1 - footL p‖ + ‖phiQ r.1 - footR q‖ := by
          calc ‖footL p - footR q‖
              = ‖-(phiQ r.1 - footL p) + (phiQ r.1 - footR q)‖ := by ring_nf
            _ ≤ ‖-(phiQ r.1 - footL p)‖ + ‖phiQ r.1 - footR q‖ := norm_add_le _ _
            _ = ‖phiQ r.1 - footL p‖ + ‖phiQ r.1 - footR q‖ := by rw [norm_neg]
        linarith
      · have htri : ‖footR p - footL q‖ ≤ ‖phiQ r.1 - footR p‖ + ‖phiQ r.1 - footL q‖ := by
          calc ‖footR p - footL q‖
              = ‖-(phiQ r.1 - footR p) + (phiQ r.1 - footL q)‖ := by ring_nf
            _ ≤ ‖-(phiQ r.1 - footR p)‖ + ‖phiQ r.1 - footL q‖ := norm_add_le _ _
            _ = ‖phiQ r.1 - footR p‖ + ‖phiQ r.1 - footL q‖ := by rw [norm_neg]
        linarith
      · have htri : ‖footR p - footR q‖ ≤ ‖phiQ r.1 - footR p‖ + ‖phiQ r.1 - footR q‖ := by
          calc ‖footR p - footR q‖
              = ‖-(phiQ r.1 - footR p) + (phiQ r.1 - footR q)‖ := by ring_nf
            _ ≤ ‖-(phiQ r.1 - footR p)‖ + ‖phiQ r.1 - footR q‖ := norm_add_le _ _
            _ = ‖phiQ r.1 - footR p‖ + ‖phiQ r.1 - footR q‖ := by rw [norm_neg]
        linarith

/-- Every nonempty open set in `BCirc` contains an interval of points `(q, 0)` on the circle. -/
private lemma open_contains_interval {U : Set BCirc} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ (t : ℝ) (δ : ℝ), 0 < δ ∧ ∀ q : ℚ, |(q : ℝ) - t| < δ → ((q : QCirc), ⟨0, le_rfl⟩) ∈ U := by
  obtain ⟨⟨a, b⟩, hpU⟩ := hne
  obtain ⟨ε, hε, hball⟩ := hU (a, b) hpU
  induction a using QuotientAddGroup.induction_on with
  | H q0 =>
  set t : ℝ := (q0 : ℝ) - (b.1 : ℝ) / Real.sqrt 2
  have hcont : ContinuousAt phi t := continuous_phi.continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hδball⟩ := hcont ε hε
  refine ⟨t, δ, hδ, fun q hq => hball (q : QCirc) (Or.inl ?_)⟩
  rw [phiQ_mk, footL_mk]
  have hdist : dist (phi (q : ℝ)) (phi t) < ε := hδball (by simpa [Real.dist_eq] using hq)
  simpa [dist_eq_norm, t] using hdist

/-- `BCirc` is connected because no two nonempty open sets can partition it. -/
private lemma isPreconnected_univ_BCirc : IsPreconnected (Set.univ : Set BCirc) := by
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_univ]
  intro U V hUc hVc hUV hdisj
  by_contra hnot
  push_neg at hnot
  obtain ⟨hUnot, hVnot⟩ := hnot
  have hVne : V.Nonempty := by
    obtain ⟨x, -, hxU⟩ := Set.not_subset.mp hUnot
    rcases hUV (Set.mem_univ x) with hx | hx
    · exact (hxU hx).elim
    · exact ⟨x, hx⟩
  have hUne : U.Nonempty := by
    obtain ⟨x, -, hxV⟩ := Set.not_subset.mp hVnot
    rcases hUV (Set.mem_univ x) with hx | hx
    · exact ⟨x, hx⟩
    · exact (hxV hx).elim
  have hU_eq_compl : U = Vᶜ := by
    ext x
    constructor
    · intro hxU hxV
      exact Set.disjoint_left.mp hdisj hxU hxV
    · intro hxV
      rcases hUV (Set.mem_univ x) with hx | hx
      · exact hx
      · exact (hxV hx).elim
  have hV_eq_compl : V = Uᶜ := by
    ext x; rw [hU_eq_compl]; simp
  have hUo : IsOpen U := by rw [hU_eq_compl]; exact hVc.isOpen_compl
  have hVo : IsOpen V := by rw [hV_eq_compl]; exact hUc.isOpen_compl
  obtain ⟨t1, δ1, hδ1, hI1⟩ := open_contains_interval hUo hUne
  obtain ⟨t2, δ2, hδ2, hI2⟩ := open_contains_interval hVo hVne
  -- Shift `t2` by an integer `m` so that `t2' > t1`.
  obtain ⟨m, hm⟩ := exists_int_gt (t1 - t2)
  set t2' : ℝ := t2 + (m : ℝ)
  have ht12 : t1 < t2' := by linarith
  have hI2' : ∀ q : ℚ, |(q : ℝ) - t2'| < δ2 → ((q : QCirc), ⟨0, le_rfl⟩) ∈ V := by
    intro q hq
    have hqm : ((q : QCirc)) = (((q - m : ℚ)) : QCirc) := by
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      refine ⟨-m, ?_⟩
      simp only [zsmul_eq_mul, mul_one]; push_cast; ring
    rw [hqm]
    apply hI2 (q - m)
    push_cast
    have : (q : ℝ) - (m : ℝ) - t2 = (q : ℝ) - t2' := by simp [t2']; ring
    rwa [this]
  set δ := min δ1 δ2
  have hδ : 0 < δ := lt_min hδ1 hδ2
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  -- Pick `a ∈ ℚ` close to `(t1 + t2') / 2` and `b ∈ ℚ_{> 0}` close to `√2 * (t2' - t1) / 2`.
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show (t1 + t2') / 2 - δ / 4 < (t1 + t2') / 2 + δ / 4 by linarith)
  set lo : ℝ := max 0 (Real.sqrt 2 * ((t2' - t1) / 2 - δ / 4))
  set hi : ℝ := Real.sqrt 2 * ((t2' - t1) / 2 + δ / 4)
  have hlohi : lo < hi := by
    simp only [lo, hi, max_lt_iff]
    constructor
    · positivity
    · exact mul_lt_mul_of_pos_left (by linarith) hsq2
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn hlohi
  have hb0 : (0 : ℚ) ≤ b := by
    have : (0 : ℝ) < (b : ℝ) := lt_of_le_of_lt (le_max_left _ _) hb1
    exact_mod_cast le_of_lt this
  have hL_in : |((a : ℝ) - (b : ℝ) / Real.sqrt 2) - t1| < δ1 := by
    have hb_lo : (t2' - t1) / 2 - δ / 4 < (b : ℝ) / Real.sqrt 2 := by
      rw [lt_div_iff₀ hsq2]
      have := lt_of_le_of_lt (le_max_right _ _) hb1
      linarith
    have hb_hi : (b : ℝ) / Real.sqrt 2 < (t2' - t1) / 2 + δ / 4 := by
      rw [div_lt_iff₀ hsq2, mul_comm]
      exact hb2
    rw [abs_lt]
    have hδ1' : δ ≤ δ1 := min_le_left _ _
    constructor <;> linarith
  have hR_in : |((a : ℝ) + (b : ℝ) / Real.sqrt 2) - t2'| < δ2 := by
    have hb_lo : (t2' - t1) / 2 - δ / 4 < (b : ℝ) / Real.sqrt 2 := by
      rw [lt_div_iff₀ hsq2]
      have := lt_of_le_of_lt (le_max_right _ _) hb1
      linarith
    have hb_hi : (b : ℝ) / Real.sqrt 2 < (t2' - t1) / 2 + δ / 4 := by
      rw [div_lt_iff₀ hsq2, mul_comm]
      exact hb2
    rw [abs_lt]
    have hδ2' : δ ≤ δ2 := min_le_right _ _
    constructor <;> linarith
  set r : BCirc := ((a : QCirc), ⟨b, hb0⟩)
  rcases hUV (Set.mem_univ r) with hrU | hrV
  · -- `r ∈ U`, so points near its right foot lie in `U ∩ V`!
    obtain ⟨η, hη, hrball⟩ := hUo r hrU
    set xR : ℝ := (a : ℝ) + (b : ℝ) / Real.sqrt 2
    have hcont : ContinuousAt phi xR := continuous_phi.continuousAt
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨γ, hγ, hγball⟩ := hcont η hη
    set ρ := min γ (δ2 - |xR - t2'|)
    have hρ : 0 < ρ := lt_min hγ (sub_pos.mpr hR_in)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show xR - ρ < xR + ρ by linarith)
    have hq_close : |(q : ℝ) - xR| < γ := by
      rw [abs_lt]
      have : ρ ≤ γ := min_le_left _ _
      constructor <;> linarith
    have hqU : ((q : QCirc), ⟨0, le_rfl⟩) ∈ U := by
      apply hrball (q : QCirc) (Or.inr ?_)
      rw [phiQ_mk, footR_mk]
      have := hγball (by simpa [Real.dist_eq] using hq_close)
      simpa [dist_eq_norm, xR] using this
    have hqV : ((q : QCirc), ⟨0, le_rfl⟩) ∈ V := by
      apply hI2' q
      have h1 : |(q : ℝ) - xR| < δ2 - |xR - t2'| := by
        rw [abs_lt]
        have : ρ ≤ δ2 - |xR - t2'| := min_le_right _ _
        constructor <;> linarith
      calc |(q : ℝ) - t2'|
          = |((q : ℝ) - xR) + (xR - t2')| := by ring_nf
        _ ≤ |(q : ℝ) - xR| + |xR - t2'| := abs_add_le _ _
        _ < δ2 := by linarith
    exact Set.disjoint_left.mp hdisj hqU hqV
  · -- `r ∈ V`, so points near its left foot lie in `U ∩ V`!
    obtain ⟨η, hη, hrball⟩ := hVo r hrV
    set xL : ℝ := (a : ℝ) - (b : ℝ) / Real.sqrt 2
    have hcont : ContinuousAt phi xL := continuous_phi.continuousAt
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨γ, hγ, hγball⟩ := hcont η hη
    set ρ := min γ (δ1 - |xL - t1|)
    have hρ : 0 < ρ := lt_min hγ (sub_pos.mpr hL_in)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show xL - ρ < xL + ρ by linarith)
    have hq_close : |(q : ℝ) - xL| < γ := by
      rw [abs_lt]
      have : ρ ≤ γ := min_le_left _ _
      constructor <;> linarith
    have hqV : ((q : QCirc), ⟨0, le_rfl⟩) ∈ V := by
      apply hrball (q : QCirc) (Or.inl ?_)
      rw [phiQ_mk, footL_mk]
      have := hγball (by simpa [Real.dist_eq] using hq_close)
      simpa [dist_eq_norm, xL] using this
    have hqU : ((q : QCirc), ⟨0, le_rfl⟩) ∈ U := by
      apply hI1 q
      have h1 : |(q : ℝ) - xL| < δ1 - |xL - t1| := by
        rw [abs_lt]
        have : ρ ≤ δ1 - |xL - t1| := min_le_right _ _
        constructor <;> linarith
      calc |(q : ℝ) - t1|
          = |((q : ℝ) - xL) + (xL - t1)| := by ring_nf
        _ ≤ |(q : ℝ) - xL| + |xL - t1| := abs_add_le _ _
        _ < δ1 := by linarith
    exact Set.disjoint_left.mp hdisj hqU hqV

private instance instConnectedSpaceBCirc : ConnectedSpace BCirc :=
  { toNonempty := ⟨(((0 : ℚ) : QCirc), ⟨0, le_rfl⟩)⟩
    isPreconnected_univ := isPreconnected_univ_BCirc }

/-- Norm bound `‖z^n - w^n‖ ≤ n * ‖z - w‖` on the unit circle. -/
private lemma norm_pow_sub_pow_le {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ∀ n : ℕ, ‖z ^ n - w ^ n‖ ≤ (n : ℝ) * ‖z - w‖
  | 0 => by simp
  | n + 1 => by
    have hstep : z ^ (n + 1) - w ^ (n + 1) = z * (z ^ n - w ^ n) + (z - w) * w ^ n := by ring
    rw [hstep]
    calc ‖z * (z ^ n - w ^ n) + (z - w) * w ^ n‖
        ≤ ‖z * (z ^ n - w ^ n)‖ + ‖(z - w) * w ^ n‖ := norm_add_le _ _
      _ = ‖z‖ * ‖z ^ n - w ^ n‖ + ‖z - w‖ * ‖w‖ ^ n := by rw [norm_mul, norm_mul, norm_pow]
      _ = ‖z ^ n - w ^ n‖ + ‖z - w‖ := by rw [hz, hw]; ring
      _ ≤ (n : ℝ) * ‖z - w‖ + ‖z - w‖ := by linarith [norm_pow_sub_pow_le hz hw n]
      _ = ((n + 1 : ℕ) : ℝ) * ‖z - w‖ := by push_cast; ring

/-- Multiplication-by-`n` map on `BCirc`: `(a, b) ↦ (n • a, n * b)`. -/
def mulMap (n : ℕ) (p : BCirc) : BCirc :=
  (n • p.1, ⟨(n : ℚ) * p.2.1, mul_nonneg (Nat.cast_nonneg n) p.2.2⟩)

private lemma footL_mulMap (n : ℕ) (p : BCirc) : footL (mulMap n p) = (footL p) ^ n := by
  rcases p with ⟨a, b⟩
  induction a using QuotientAddGroup.induction_on with
  | H q =>
  change footL (((n • q : ℚ) : QCirc), ⟨(n : ℚ) * b.1, _⟩) = _
  rw [footL_mk, footL_mk, ← phi_nat_mul]
  congr 1
  simp only [nsmul_eq_mul, Rat.cast_mul, Rat.cast_natCast]
  ring

private lemma footR_mulMap (n : ℕ) (p : BCirc) : footR (mulMap n p) = (footR p) ^ n := by
  rcases p with ⟨a, b⟩
  induction a using QuotientAddGroup.induction_on with
  | H q =>
  change footR (((n • q : ℚ) : QCirc), ⟨(n : ℚ) * b.1, _⟩) = _
  rw [footR_mk, footR_mk, ← phi_nat_mul]
  congr 1
  simp only [nsmul_eq_mul, Rat.cast_mul, Rat.cast_natCast]
  ring

private lemma continuous_mulMap {n : ℕ} (hn : 0 < n) : Continuous (mulMap n) := by
  rw [continuous_def]
  intro U hU p hp
  obtain ⟨ε, hε, hball⟩ := hU (mulMap n p) hp
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨ε / n, div_pos hε hnR, fun x hx => ?_⟩
  change mulMap n (x, ⟨0, le_rfl⟩) ∈ U
  have hmul0 : mulMap n (x, ⟨0, le_rfl⟩) = (n • x, ⟨0, le_rfl⟩) := by
    ext <;> simp [mulMap]
  rw [hmul0]
  apply hball (n • x)
  rw [phiQ_nsmul, footL_mulMap, footR_mulMap]
  rcases hx with hL | hR
  · left
    calc ‖phiQ x ^ n - footL p ^ n‖
        ≤ (n : ℝ) * ‖phiQ x - footL p‖ := norm_pow_sub_pow_le (phiQ_norm x) (footL_norm p) n
      _ < (n : ℝ) * (ε / n) := mul_lt_mul_of_pos_left hL hnR
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hnR)
  · right
    calc ‖phiQ x ^ n - footR p ^ n‖
        ≤ (n : ℝ) * ‖phiQ x - footR p‖ := norm_pow_sub_pow_le (phiQ_norm x) (footR_norm p) n
      _ < (n : ℝ) * (ε / n) := mul_lt_mul_of_pos_left hR hnR
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hnR)

/-- Each fiber of `mulMap n` has cardinality `n` (for `n > 0`). -/
private lemma card_fiber_mulMap {n : ℕ} (hn : 0 < n) (y : BCirc) :
    Cardinal.mk ↥(mulMap n ⁻¹' {y}) = (n : Cardinal.{0}) := by
  rcases y with ⟨c, d⟩
  induction c using QuotientAddGroup.induction_on with
  | H c0 =>
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  have hfin : Nonempty (Fin n ≃ ↥(mulMap n ⁻¹' {((c0 : QCirc), d)})) := by
    refine ⟨{
      toFun := fun k =>
        ⟨((((c0 + (k.1 : ℚ)) / (n : ℚ)) : QCirc),
          ⟨d.1 / (n : ℚ), div_nonneg d.2 (Nat.cast_nonneg n)⟩), by
          change mulMap n _ = _
          refine Prod.ext ?_ (Subtype.ext ?_)
          · change ((((n : ℚ) * ((c0 + (k.1 : ℚ)) / (n : ℚ))) : ℚ) : QCirc) = (c0 : QCirc)
            rw [mul_div_cancel₀ _ hnQ, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
            refine ⟨-(k.1 : ℤ), ?_⟩
            simp only [zsmul_eq_mul, mul_one]; push_cast; ring
          · simp [mulMap, mul_div_cancel₀ _ hnQ]⟩
      invFun := fun ⟨⟨a, b⟩, hab⟩ => by
        -- Pick the canonical residue in `Fin n` from `a - c0 / n`
        have ha : n • a = (c0 : QCirc) := congrArg Prod.fst hab
        let q : ℚ := Quotient.out a
        have hq : (q : QCirc) = a := Quotient.out_eq a
        have hnq : ((n : ℚ) * q : QCirc) = (c0 : QCirc) := by
          rw [← hq] at ha
          simpa [nsmul_eq_mul] using ha
        rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hnq
        let m : ℤ := Classical.choose hnq
        exact ⟨((-m) % (n : ℤ)).toNat, by
          have hm1 : 0 ≤ (-m) % (n : ℤ) := Int.emod_nonneg (-m) (by omega)
          have hm2 : (-m) % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos (-m) (by omega)
          omega⟩
      left_inv := fun k => by
        ext
        dsimp only
        generalize_proofs h1 h2
        set q := Quotient.out ((((c0 + (k.1 : ℚ)) / (n : ℚ)) : QCirc))
        have hq : (q : QCirc) = (((c0 + (k.1 : ℚ)) / (n : ℚ)) : QCirc) := Quotient.out_eq _
        rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hq
        rcases hq with ⟨t, ht⟩
        simp only [zsmul_eq_mul, mul_one] at ht
        have hm := Classical.choose_spec h1
        set m := Classical.choose h1
        simp only [zsmul_eq_mul, mul_one] at hm
        have hmq : (m : ℚ) = -(n : ℚ) * q + c0 := by linarith
        have hqeq : q = (c0 + (k.1 : ℚ)) / (n : ℚ) - t := by linarith
        have hmeq : (m : ℚ) = (n : ℚ) * t - (k.1 : ℚ) := by
          rw [hmq, hqeq]; field_simp [hnQ]; ring
        have hmZ : -m = (k.1 : ℤ) + (n : ℤ) * (-t) := by
          have : ((-m : ℤ) : ℚ) = ((k.1 : ℤ) + (n : ℤ) * (-t) : ℤ) := by
            push_cast; linarith
          exact_mod_cast this
        rw [hmZ, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
        simp
      right_inv := fun ⟨⟨a, b⟩, hab⟩ => by
        ext1
        dsimp only
        generalize_proofs h1 h2
        have hb : (n : ℚ) * b.1 = d.1 := congrArg (fun p => p.2.1) hab
        have hbeq : b = ⟨d.1 / (n : ℚ), div_nonneg d.2 (Nat.cast_nonneg n)⟩ := by
          ext; field_simp [hnQ]; linarith
        refine Prod.ext ?_ hbeq.symm
        set q := Quotient.out a
        have hq : (q : QCirc) = a := Quotient.out_eq a
        have hm := Classical.choose_spec h1
        set m := Classical.choose h1
        simp only [zsmul_eq_mul, mul_one] at hm
        rw [← hq, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
        have hmod : ((-m) % (n : ℤ) : ℤ) + (n : ℤ) * ((-m) / (n : ℤ)) = -m := by
          linarith [Int.emod_add_mul_ediv (-m) (n : ℤ)]
        have htoNat : ((((-m) % (n : ℤ)).toNat : ℕ) : ℤ) = (-m) % (n : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg (-m) (by omega))
        refine ⟨(-m) / (n : ℤ), ?_⟩
        simp only [zsmul_eq_mul, mul_one]
        have h1Q : ((((-m) % (n : ℤ)).toNat : ℕ) : ℚ) + (n : ℚ) * (((-m) / (n : ℤ) : ℤ) : ℚ) = (-m : ℚ) := by
          have : (((((-m) % (n : ℤ)).toNat : ℕ) : ℤ) + (n : ℤ) * ((-m) / (n : ℤ)) : ℤ) = -m := by
            rw [htoNat]; exact hmod
          exact_mod_cast this
        have h2Q : (n : ℚ) * q = c0 - (m : ℚ) := by linarith
        field_simp [hnQ]
        linarith
    }⟩
  rw [← Cardinal.mk_congr hfin.some, Cardinal.mk_fintype, Fintype.card_fin]

/-- Basepoint of `BCirc`. -/
def basePt : BCirc := (((0 : ℚ) : QCirc), ⟨0, le_rfl⟩)

/-- The finitely supported power `⊕_{k : ℕ} BCirc` with the subspace topology from `ℕ → BCirc`. -/
abbrev X : Type := { f : ℕ → BCirc // ∃ N : ℕ, ∀ k ≥ N, f k = basePt }

private instance instT2SpaceX : T2Space X := inferInstance

private instance instInfiniteBCirc : Infinite BCirc :=
  Infinite.of_injective (fun n : ℕ => (((0 : ℚ) : QCirc), ⟨(n : ℚ), Nat.cast_nonneg n⟩))
    (fun m n h => by
      have : ((m : ℚ) : ℚ) = (n : ℚ) := congrArg (fun p : BCirc => p.2.1) h
      exact_mod_cast this)

private instance instCountableBCirc : Countable BCirc := by
  have h1 : Countable QCirc := Quotient.countable
  have h2 : Countable QNN := Subtype.countable
  exact instCountableProd

private lemma card_BCirc : Cardinal.mk BCirc = Cardinal.aleph0 :=
  Cardinal.mk_eq_aleph0 BCirc

private instance instInfiniteX : Infinite X :=
  Infinite.of_injective
    (fun n : ℕ => ⟨fun k => if k = 0 then (((0 : ℚ) : QCirc), ⟨(n : ℚ), Nat.cast_nonneg n⟩) else basePt,
      ⟨1, fun k hk => by simp [Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hk)]⟩⟩)
    (fun m n h => by
      have h0 : (if (0 : ℕ) = 0 then (((0 : ℚ) : QCirc), ⟨(m : ℚ), Nat.cast_nonneg m⟩) else basePt) =
                (if (0 : ℕ) = 0 then (((0 : ℚ) : QCirc), ⟨(n : ℚ), Nat.cast_nonneg n⟩) else basePt) :=
        congrArg (fun x : X => x.1 0) h
      simp only [ite_true] at h0
      have : (m : ℚ) = (n : ℚ) := congrArg (fun p : BCirc => p.2.1) h0
      exact_mod_cast this)

private instance instCountableX : Countable X := by
  let emb : X → Σ N : ℕ, Fin N → BCirc :=
    fun x => ⟨Classical.choose x.2, fun i => x.1 i.1⟩
  have hsigma : ∀ (m n : ℕ) (hm : m = n) (f : Fin m → BCirc) (g : Fin n → BCirc),
      HEq f g → ∀ (k : ℕ) (hk : k < m), f ⟨k, hk⟩ = g ⟨k, hm ▸ hk⟩ := by
    rintro m _ rfl f g hfg k hk
    cases eq_of_heq hfg
    rfl
  have hemb : Function.Injective emb := by
    intro x y hxy
    have hN : Classical.choose x.2 = Classical.choose y.2 := congrArg Sigma.fst hxy
    apply Subtype.ext
    funext k
    by_cases hk : k < Classical.choose x.2
    · exact hsigma _ _ hN _ _ (Sigma.ext_iff.mp hxy).2 k hk
    · have hx : x.1 k = basePt := Classical.choose_spec x.2 k (Nat.le_of_not_lt hk)
      have hy : y.1 k = basePt := Classical.choose_spec y.2 k (by rw [← hN]; exact Nat.le_of_not_lt hk)
      rw [hx, hy]
  exact Function.Injective.countable hemb

private lemma card_X : Cardinal.mk X = Cardinal.aleph0 :=
  Cardinal.mk_eq_aleph0 X

/-- Constant basepoint element of `X`. -/
def zeroX : X := ⟨fun _ => basePt, ⟨0, fun _ _ => rfl⟩⟩

private instance instConnectedSpaceX : ConnectedSpace X :=
  { toNonempty := ⟨zeroX⟩
    isPreconnected_univ := by
      let embed (N : ℕ) : (Fin N → BCirc) → X :=
        fun g => ⟨fun k => if h : k < N then g ⟨k, h⟩ else basePt,
          ⟨N, fun k hk => by simp [Nat.not_lt.mpr hk]⟩⟩
      have hcont (N : ℕ) : Continuous (embed N) := by
        apply Continuous.subtype_mk
        apply continuous_pi
        intro k
        by_cases h : k < N
        · simp only [dif_pos h]; exact continuous_apply (⟨k, h⟩ : Fin N)
        · simp only [dif_neg h]; exact continuous_const
      have hrange_conn (N : ℕ) : IsPreconnected (Set.range (embed N)) := by
        rw [← Set.image_univ]
        exact (isPreconnected_univ : IsPreconnected (Set.univ : Set (Fin N → BCirc))).image
          (embed N) (hcont N).continuousOn
      have hzero_mem (N : ℕ) : zeroX ∈ Set.range (embed N) :=
        ⟨fun _ => basePt, by apply Subtype.ext; funext k; dsimp [embed, zeroX]; split_ifs <;> rfl⟩
      have hunion : (⋃ N : ℕ, Set.range (embed N)) = Set.univ := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
        obtain ⟨N, hN⟩ := x.2
        refine ⟨N, fun i => x.1 i.1, ?_⟩
        apply Subtype.ext
        funext k
        dsimp [embed]
        split_ifs with h
        · rfl
        · exact (hN k (Nat.le_of_not_lt h)).symm
      rw [← hunion]
      exact isPreconnected_iUnion ⟨zeroX, Set.mem_iInter.mpr hzero_mem⟩ hrange_conn }

end OMA_mo_350003

theorem OMA.solution : type_of% @OMA.S_mo_350003.main := by
  refine ⟨OMA_mo_350003.X, inferInstance,
    OMA_mo_350003.instConnectedSpaceX, OMA_mo_350003.instT2SpaceX,
    OMA_mo_350003.instInfiniteX, ?_⟩
  intro α hα0 hαle
  rw [OMA_mo_350003.card_X] at hαle
  rcases lt_or_eq_of_le hαle with hlt | rfl
  · -- Finite nonzero cardinal `α = n`
    obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp hlt
    have hn : 0 < n := Nat.pos_of_ne_zero (by simpa using hα0)
    let f : OMA_mo_350003.X → OMA_mo_350003.X := fun x =>
      ⟨fun k => if k = 0 then OMA_mo_350003.mulMap n (x.1 0) else x.1 k, by
        obtain ⟨N, hN⟩ := x.2
        refine ⟨max N 1, fun k hk => ?_⟩
        have hk0 : k ≠ 0 := by omega
        simp [hk0, hN k (le_trans (le_max_left _ _) hk)]⟩
    refine ⟨f, ?_, ?_⟩
    · apply Continuous.subtype_mk
      apply continuous_pi
      intro k
      by_cases hk : k = 0
      · subst hk
        simp only [ite_true]
        exact (OMA_mo_350003.continuous_mulMap hn).comp
          ((continuous_apply 0).comp continuous_subtype_val)
      · simp only [ite_false, hk]
        exact (continuous_apply k).comp continuous_subtype_val
    · intro y
      have heq : Nonempty (↥(f ⁻¹' {y}) ≃ ↥(OMA_mo_350003.mulMap n ⁻¹' {y.1 0})) := by
        refine ⟨{
          toFun := fun ⟨x, hx⟩ => ⟨x.1 0, by
            have h0 := congrArg (fun z : OMA_mo_350003.X => z.1 0) hx
            simpa [f] using h0⟩
          invFun := fun ⟨p, hp⟩ => ⟨⟨fun k => if k = 0 then p else y.1 k, by
            obtain ⟨N, hN⟩ := y.2
            refine ⟨max N 1, fun k hk => ?_⟩
            have hk0 : k ≠ 0 := by omega
            simp [hk0, hN k (le_trans (le_max_left _ _) hk)]⟩, by
            apply Subtype.ext; funext k
            by_cases hk : k = 0
            · subst hk; simpa [f] using hp
            · simp [f, hk]⟩
          left_inv := fun ⟨x, hx⟩ => by
            apply Subtype.ext; apply Subtype.ext; funext k
            by_cases hk : k = 0
            · subst hk; simp
            · have hk' := congrArg (fun z : OMA_mo_350003.X => z.1 k) hx
              simp only [f, hk, ite_false] at hk' ⊢
              exact hk'.symm
          right_inv := fun ⟨p, hp⟩ => by
            apply Subtype.ext; simp
        }⟩
      rw [Cardinal.mk_congr heq.some, OMA_mo_350003.card_fiber_mulMap hn (y.1 0)]
  · -- Countably infinite cardinal `α = ℵ₀`
    let shift : OMA_mo_350003.X → OMA_mo_350003.X := fun x =>
      ⟨fun k => x.1 (k + 1), by
        obtain ⟨N, hN⟩ := x.2
        exact ⟨N, fun k hk => hN (k + 1) (by omega)⟩⟩
    refine ⟨shift, ?_, ?_⟩
    · apply Continuous.subtype_mk
      apply continuous_pi
      intro k
      exact (continuous_apply (k + 1)).comp continuous_subtype_val
    · intro y
      have heq : Nonempty (↥(shift ⁻¹' {y}) ≃ OMA_mo_350003.BCirc) := by
        refine ⟨{
          toFun := fun ⟨x, _⟩ => x.1 0
          invFun := fun p => ⟨⟨fun k => match k with | 0 => p | k + 1 => y.1 k, by
            obtain ⟨N, hN⟩ := y.2
            refine ⟨N + 1, fun k hk => ?_⟩
            cases k with
            | zero => omega
            | succ k => exact hN k (by omega)⟩, by
            apply Subtype.ext; funext k; rfl⟩
          left_inv := fun ⟨x, hx⟩ => by
            apply Subtype.ext; apply Subtype.ext; funext k
            cases k with
            | zero => rfl
            | succ k =>
              have hk := congrArg (fun z : OMA_mo_350003.X => z.1 k) hx
              simpa [shift] using hk.symm
          right_inv := fun _ => rfl
        }⟩
      rw [Cardinal.mk_congr heq.some, OMA_mo_350003.card_BCirc]

