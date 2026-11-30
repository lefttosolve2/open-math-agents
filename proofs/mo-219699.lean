import OMAStatements.S_mo_219699

-- Credit: @faddat

open Polynomial in
/-- The upper half of the binomial expansion of `(X + (1 - X)) ^ (2 m + 1)`. -/
noncomputable def OMA.Q219699 (m : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (2 * m + 2),
    if m + 1 ≤ i then C (((2 * m + 1).choose i : ℕ) : ℝ) * X ^ i * (1 - X) ^ (2 * m + 1 - i) else 0

theorem OMA.Q219699_deg (m : ℕ) : (OMA.Q219699 m).natDegree ≤ 2 * m + 1 := by
  unfold OMA.Q219699
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  have hi' : i ≤ 2 * m + 1 := by
    have := Finset.mem_range.mp hi; omega
  split_ifs
  · have h1 : (Polynomial.C (((2 * m + 1).choose i : ℕ) : ℝ) * Polynomial.X ^ i).natDegree ≤ i := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      simp
    have h2 : ((1 - Polynomial.X : Polynomial ℝ) ^ (2 * m + 1 - i)).natDegree ≤ 2 * m + 1 - i := by
      refine Polynomial.natDegree_pow_le.trans ?_
      have : (1 - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_sub_le _ _).trans ?_
        simp
      calc (2 * m + 1 - i) * (1 - Polynomial.X : Polynomial ℝ).natDegree
          ≤ (2 * m + 1 - i) * 1 := Nat.mul_le_mul_left _ this
        _ = 2 * m + 1 - i := by simp
    refine Polynomial.natDegree_mul_le.trans ?_
    omega
  · simp

theorem OMA.Q219699_eval (m : ℕ) (t : ℝ) :
    (OMA.Q219699 m).eval t = ∑ i ∈ Finset.range (2 * m + 2),
      if m + 1 ≤ i then ((2 * m + 1).choose i : ℝ) * t ^ i * (1 - t) ^ (2 * m + 1 - i) else 0 := by
  unfold OMA.Q219699
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem OMA.sum219699 (m : ℕ) (t : ℝ) :
    ∑ i ∈ Finset.range (2 * m + 2), ((2 * m + 1).choose i : ℝ) * t ^ i * (1 - t) ^ (2 * m + 1 - i)
      = 1 := by
  have h := add_pow t (1 - t) (2 * m + 1)
  have h1 : t + (1 - t) = 1 := by ring
  rw [h1, one_pow] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h.symm
  ring

theorem OMA.choose219699 (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m + 2), ((2 * m + 1).choose i : ℝ) = 2 ^ (2 * m + 1) := by
  have := Nat.sum_range_choose (2 * m + 1)
  have h2 : ((∑ i ∈ Finset.range (2 * m + 1 + 1), (2 * m + 1).choose i : ℕ) : ℝ)
      = ((2 ^ (2 * m + 1) : ℕ) : ℝ) := by rw [this]
  push_cast at h2
  exact h2

theorem OMA.Q219699_bounds (m : ℕ) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ (OMA.Q219699 m).eval t ∧ (OMA.Q219699 m).eval t ≤ 1 ∧
    (OMA.Q219699 m).eval t ≤ 2 ^ (2 * m + 1) * t ^ (m + 1) ∧
    1 - (OMA.Q219699 m).eval t ≤ 2 ^ (2 * m + 1) * (1 - t) ^ (m + 1) := by
  have h1t : 0 ≤ 1 - t := by linarith
  have h1t' : 1 - t ≤ 1 := by linarith
  have hT : ∀ i : ℕ, 0 ≤ ((2 * m + 1).choose i : ℝ) * t ^ i * (1 - t) ^ (2 * m + 1 - i) := by
    intro i; positivity
  have hcompl : 1 - (OMA.Q219699 m).eval t = ∑ i ∈ Finset.range (2 * m + 2),
      if m + 1 ≤ i then 0 else ((2 * m + 1).choose i : ℝ) * t ^ i * (1 - t) ^ (2 * m + 1 - i) := by
    have hs := OMA.sum219699 m t
    have key : (∑ i ∈ Finset.range (2 * m + 2),
        ((2 * m + 1).choose i : ℝ) * t ^ i * (1 - t) ^ (2 * m + 1 - i))
        - (∑ i ∈ Finset.range (2 * m + 2),
          if m + 1 ≤ i then ((2 * m + 1).choose i : ℝ) * t ^ i * (1 - t) ^ (2 * m + 1 - i) else 0)
        = ∑ i ∈ Finset.range (2 * m + 2),
          if m + 1 ≤ i then 0 else ((2 * m + 1).choose i : ℝ) * t ^ i * (1 - t) ^ (2 * m + 1 - i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [OMA.Q219699_eval]
    linarith [key, hs]
  have hnn : 0 ≤ (OMA.Q219699 m).eval t := by
    rw [OMA.Q219699_eval]
    refine Finset.sum_nonneg fun i _ => ?_
    split_ifs
    · exact hT i
    · exact le_refl _
  have hcnn : 0 ≤ 1 - (OMA.Q219699 m).eval t := by
    rw [hcompl]
    refine Finset.sum_nonneg fun i _ => ?_
    split_ifs
    · exact le_refl _
    · exact hT i
  refine ⟨hnn, by linarith, ?_, ?_⟩
  · rw [OMA.Q219699_eval, ← OMA.choose219699 m, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hc : (0 : ℝ) ≤ ((2 * m + 1).choose i : ℝ) := by positivity
    split_ifs with h
    · have e1 : t ^ i ≤ t ^ (m + 1) := pow_le_pow_of_le_one h0 h1 h
      have e2 : (1 - t) ^ (2 * m + 1 - i) ≤ 1 := pow_le_one₀ h1t h1t'
      have e3 : 0 ≤ t ^ i := by positivity
      have e4 : 0 ≤ t ^ (m + 1) := by positivity
      calc ((2 * m + 1).choose i : ℝ) * t ^ i * (1 - t) ^ (2 * m + 1 - i)
          ≤ ((2 * m + 1).choose i : ℝ) * t ^ i * 1 := by
            apply mul_le_mul_of_nonneg_left e2; positivity
        _ ≤ ((2 * m + 1).choose i : ℝ) * t ^ (m + 1) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left e1 hc
    · positivity
  · rw [hcompl, ← OMA.choose219699 m, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hc : (0 : ℝ) ≤ ((2 * m + 1).choose i : ℝ) := by positivity
    have hi' : i ≤ 2 * m + 1 := by
      have := Finset.mem_range.mp hi; omega
    split_ifs with h
    · positivity
    · have e1 : (1 - t) ^ (2 * m + 1 - i) ≤ (1 - t) ^ (m + 1) :=
        pow_le_pow_of_le_one h1t h1t' (by omega)
      have e2 : t ^ i ≤ 1 := pow_le_one₀ h0 h1
      have e4 : 0 ≤ (1 - t) ^ (2 * m + 1 - i) := by positivity
      calc ((2 * m + 1).choose i : ℝ) * t ^ i * (1 - t) ^ (2 * m + 1 - i)
          ≤ ((2 * m + 1).choose i : ℝ) * 1 * (1 - t) ^ (2 * m + 1 - i) := by
            apply mul_le_mul_of_nonneg_right _ e4
            exact mul_le_mul_of_nonneg_left e2 hc
        _ ≤ ((2 * m + 1).choose i : ℝ) * (1 - t) ^ (m + 1) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left e1 hc

theorem OMA.aux219699 (A B u : ℝ) (hA : 0 ≤ A) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |(A + B * u) ^ 2 - A ^ 2| ≤ |B| * (2 * A + |B|) * u := by
  have e : (A + B * u) ^ 2 - A ^ 2 = B * (u * (2 * A + B * u)) := by ring
  rw [e, abs_mul, abs_mul, abs_of_nonneg hu0]
  have hB : 0 ≤ |B| := abs_nonneg B
  have h3 : |2 * A + B * u| ≤ 2 * A + |B| := by
    have h4 : |B * u| ≤ |B| := by
      rw [abs_mul, abs_of_nonneg hu0]
      nlinarith
    calc |2 * A + B * u| ≤ |2 * A| + |B * u| := abs_add_le _ _
      _ ≤ 2 * A + |B| := by rw [abs_of_nonneg (by linarith)]; linarith
  calc |B| * (u * |2 * A + B * u|) ≤ |B| * (u * (2 * A + |B|)) := by
        apply mul_le_mul_of_nonneg_left _ hB
        exact mul_le_mul_of_nonneg_left h3 hu0
    _ = |B| * (2 * A + |B|) * u := by ring

theorem OMA.pow219699 (m : ℕ) :
    (2 : ℝ) ^ (2 * m + 1) * (1 / 8) ^ (m + 1) ≤ (1 / 2) ^ m := by
  have h : (2 : ℝ) ^ (2 * m + 1) * (1 / 8) ^ (m + 1) = (1 / 2) ^ m * (1 / 4) := by
    rw [pow_succ, pow_succ, pow_mul]
    have : ((2 : ℝ) ^ 2) ^ m * (1 / 8) ^ m = (1 / 2) ^ m := by
      rw [← mul_pow]; norm_num
    calc (2 ^ 2) ^ m * 2 * ((1 / 8) ^ m * (1 / 8)) = ((2 : ℝ) ^ 2) ^ m * (1 / 8) ^ m * (1 / 4) := by ring
      _ = (1 / 2) ^ m * (1 / 4) := by rw [this]
  rw [h]
  have : (0 : ℝ) ≤ (1 / 2) ^ m := by positivity
  linarith

theorem OMA.core219699 (y0 y1 : ℝ) (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1) (K0 K1 : Set ℝ)
    (s : Polynomial ℝ)
    (h0 : ∀ x ∈ K0, 0 ≤ s.eval x ∧ s.eval x ≤ 1 / 8)
    (h1 : ∀ x ∈ K1, 7 / 8 ≤ s.eval x ∧ s.eval x ≤ 1) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∃ p : Polynomial ℝ, (p.natDegree : ℝ) ≤ C * Real.log (1 / ε) ∧
        (∀ x : ℝ, 0 ≤ p.eval x) ∧
        (∀ x ∈ K0, |p.eval x - y0| ≤ ε) ∧
        (∀ x ∈ K1, |p.eval x - y1| ≤ ε) := by
  set A0 := Real.sqrt y0 with hA0
  set A1 := Real.sqrt y1 with hA1
  set Δ := A1 - A0 with hΔ
  have hA0n : 0 ≤ A0 := Real.sqrt_nonneg _
  have hA1n : 0 ≤ A1 := Real.sqrt_nonneg _
  have hA0s : A0 ^ 2 = y0 := Real.sq_sqrt hy0
  have hA1s : A1 ^ 2 = y1 := Real.sq_sqrt hy1
  set M := |Δ| * (2 * A0 + 2 * A1 + |Δ|) + 1 with hM
  have hM1 : 1 ≤ M := by
    have : 0 ≤ |Δ| * (2 * A0 + 2 * A1 + |Δ|) := by positivity
    linarith
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set D : ℝ := (s.natDegree : ℝ) with hD
  have hDn : 0 ≤ D := by positivity
  refine ⟨6 * D * (Real.log M / (Real.log 2) ^ 2 + 2 / Real.log 2), ?_⟩
  intro ε hε hε2
  set L := Real.log (1 / ε) with hL
  have hLge : Real.log 2 ≤ L := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hε]; linarith
  have hLpos : 0 < L := lt_of_lt_of_le hl2 hLge
  set m : ℕ := ⌈(Real.log M + L) / Real.log 2⌉₊ with hm
  have hm1 : (Real.log M + L) / Real.log 2 ≤ (m : ℝ) := Nat.le_ceil _
  have hm2 : (m : ℝ) < (Real.log M + L) / Real.log 2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  -- 2^m ≥ M / ε
  have hpow : M / ε ≤ (2 : ℝ) ^ m := by
    have e1 : Real.log M + L ≤ (m : ℝ) * Real.log 2 := by
      rw [div_le_iff₀ hl2] at hm1; exact hm1
    have e2 : Real.exp (Real.log M + L) ≤ Real.exp ((m : ℝ) * Real.log 2) := Real.exp_le_exp.mpr e1
    rw [Real.exp_add, Real.exp_log (by linarith), Real.exp_log (by positivity), Real.exp_nat_mul,
      Real.exp_log (by norm_num)] at e2
    calc M / ε = M * (1 / ε) := by ring
      _ ≤ 2 ^ m := e2
  have hsmall : M * (1 / 2) ^ m ≤ ε := by
    have h2m : (0 : ℝ) < 2 ^ m := by positivity
    have : M ≤ ε * 2 ^ m := by
      rw [div_le_iff₀ hε] at hpow; linarith
    rw [one_div, inv_pow]
    calc M * ((2 : ℝ) ^ m)⁻¹ ≤ ε * 2 ^ m * ((2 : ℝ) ^ m)⁻¹ :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = ε := by field_simp
  -- the polynomial
  set r : Polynomial ℝ := Polynomial.C A0 + Polynomial.C Δ * (OMA.Q219699 m).comp s with hr
  refine ⟨r ^ 2, ?_, ?_, ?_, ?_⟩
  · -- degree
    have d1 : ((OMA.Q219699 m).comp s).natDegree ≤ (2 * m + 1) * s.natDegree :=
      Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_right _ (OMA.Q219699_deg m))
    have d2 : r.natDegree ≤ (2 * m + 1) * s.natDegree := by
      rw [hr]
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      rw [Polynomial.natDegree_C]
      refine max_le (Nat.zero_le _) ?_
      exact (Polynomial.natDegree_C_mul_le _ _).trans d1
    have d3 : (r ^ 2).natDegree ≤ 2 * ((2 * m + 1) * s.natDegree) :=
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ d2)
    have d4 : ((r ^ 2).natDegree : ℝ) ≤ 2 * ((2 * (m : ℝ) + 1) * D) := by
      have : (((r ^ 2).natDegree : ℕ) : ℝ) ≤ ((2 * ((2 * m + 1) * s.natDegree) : ℕ) : ℝ) :=
        Nat.cast_le.mpr d3
      push_cast at this
      exact this
    have hmL : (m : ℝ) ≤ (Real.log M / (Real.log 2) ^ 2 + 2 / Real.log 2) * L := by
      have a1 : Real.log M / Real.log 2 ≤ Real.log M / (Real.log 2) ^ 2 * L := by
        rw [div_le_iff₀ hl2]
        have : Real.log M / Real.log 2 ^ 2 * L * Real.log 2 = Real.log M * (L / Real.log 2) := by
          field_simp
        rw [this]
        have : 1 ≤ L / Real.log 2 := by rw [le_div_iff₀ hl2]; linarith
        nlinarith
      have a2 : 1 ≤ L / Real.log 2 := by rw [le_div_iff₀ hl2]; linarith
      have a3 : (Real.log M + L) / Real.log 2 = Real.log M / Real.log 2 + L / Real.log 2 := by
        field_simp
      have a4 : (Real.log M / (Real.log 2) ^ 2 + 2 / Real.log 2) * L
          = Real.log M / (Real.log 2) ^ 2 * L + 2 * (L / Real.log 2) := by ring
      rw [a4]; linarith
    have hm1' : 1 ≤ (Real.log M / (Real.log 2) ^ 2 + 2 / Real.log 2) * L := by
      have a2 : 1 ≤ L / Real.log 2 := by rw [le_div_iff₀ hl2]; linarith
      have a4 : (Real.log M / (Real.log 2) ^ 2 + 2 / Real.log 2) * L
          = Real.log M / (Real.log 2) ^ 2 * L + 2 * (L / Real.log 2) := by ring
      have a5 : 0 ≤ Real.log M / (Real.log 2) ^ 2 * L := by positivity
      rw [a4]; linarith
    set c1 := (Real.log M / (Real.log 2) ^ 2 + 2 / Real.log 2) * L with hc1
    calc ((r ^ 2).natDegree : ℝ) ≤ 2 * ((2 * (m : ℝ) + 1) * D) := d4
      _ ≤ 2 * ((2 * c1 + c1) * D) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply mul_le_mul_of_nonneg_right _ hDn
          linarith
      _ = 6 * D * (Real.log M / (Real.log 2) ^ 2 + 2 / Real.log 2) * L := by rw [hc1]; ring
  · intro x
    rw [Polynomial.eval_pow]; positivity
  · intro x hx
    obtain ⟨hs0, hs1⟩ := h0 x hx
    obtain ⟨q0, q1, q2, _⟩ := OMA.Q219699_bounds m (s.eval x) hs0 (by linarith)
    have hev : (r ^ 2).eval x = (A0 + Δ * (OMA.Q219699 m).eval (s.eval x)) ^ 2 := by
      rw [hr]; simp [Polynomial.eval_comp]
    rw [hev, ← hA0s]
    refine (OMA.aux219699 A0 Δ _ hA0n q0 q1).trans ?_
    have hq : (OMA.Q219699 m).eval (s.eval x) ≤ (1 / 2) ^ m := by
      refine q2.trans (le_trans ?_ (OMA.pow219699 m))
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ hs0 hs1 _
    have hc : |Δ| * (2 * A0 + |Δ|) ≤ M := by
      have : 0 ≤ |Δ| * (2 * A1) := by positivity
      rw [hM]; nlinarith
    have hcn : 0 ≤ |Δ| * (2 * A0 + |Δ|) := by positivity
    calc |Δ| * (2 * A0 + |Δ|) * (OMA.Q219699 m).eval (s.eval x)
        ≤ M * (1 / 2) ^ m := mul_le_mul hc hq q0 (by linarith)
      _ ≤ ε := hsmall
  · intro x hx
    obtain ⟨hs0, hs1⟩ := h1 x hx
    obtain ⟨q0, q1, _, q3⟩ := OMA.Q219699_bounds m (s.eval x) (by linarith) hs1
    have hev : (r ^ 2).eval x = (A1 + (-Δ) * (1 - (OMA.Q219699 m).eval (s.eval x))) ^ 2 := by
      rw [hr]; simp [Polynomial.eval_comp]; rw [hΔ]; ring
    rw [hev, ← hA1s]
    refine (OMA.aux219699 A1 (-Δ) _ hA1n (by linarith) (by linarith)).trans ?_
    have hq : 1 - (OMA.Q219699 m).eval (s.eval x) ≤ (1 / 2) ^ m := by
      refine q3.trans (le_trans ?_ (OMA.pow219699 m))
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
    rw [abs_neg]
    have hc : |Δ| * (2 * A1 + |Δ|) ≤ M := by
      have : 0 ≤ |Δ| * (2 * A0) := by positivity
      rw [hM]; nlinarith
    calc |Δ| * (2 * A1 + |Δ|) * (1 - (OMA.Q219699 m).eval (s.eval x))
        ≤ M * (1 / 2) ^ m := mul_le_mul hc hq (by linarith) (by linarith)
      _ ≤ ε := hsmall

theorem OMA.solution : type_of% @OMA.S_mo_219699.main := by
  intro y0 y1 a b c d hy0 hy1 _ hab hcd hdisj
  have hcases : b < c ∨ d < a := by
    by_contra hcon
    obtain ⟨h1, h2⟩ := not_or.mp hcon
    have h1 := not_lt.mp h1
    have h2 := not_lt.mp h2
    rw [Set.disjoint_left] at hdisj
    rcases le_total a c with hac | hca
    · exact hdisj (show c ∈ Set.Icc a b from ⟨hac, h1⟩) ⟨le_refl _, hcd⟩
    · exact hdisj (show a ∈ Set.Icc a b from ⟨le_refl _, hab⟩) ⟨hca, h2⟩
  rcases hcases with hbc | hda
  · set g : ℝ → ℝ := fun x => 1 / 16 + 7 / 8 * max 0 (min 1 ((x - b) / (c - b))) with hg
    have hgc : Continuous g := by rw [hg]; fun_prop
    obtain ⟨s, hs⟩ := exists_polynomial_near_of_continuousOn a d g hgc.continuousOn (1 / 16)
      (by norm_num)
    have hcb : 0 < c - b := by linarith
    refine OMA.core219699 y0 y1 hy0 hy1 _ _ s ?_ ?_
    · intro x hx
      have hxa : x ∈ Set.Icc a d := ⟨hx.1, by linarith [hx.2]⟩
      have h := hs x hxa
      have hgx : g x = 1 / 16 := by
        have : (x - b) / (c - b) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) hcb.le
        have h2 : min 1 ((x - b) / (c - b)) ≤ 0 := (min_le_right _ _).trans this
        simp only [hg]; rw [max_eq_left h2]; norm_num
      rw [hgx, abs_lt] at h
      constructor <;> linarith [h.1, h.2]
    · intro x hx
      have hxa : x ∈ Set.Icc a d := ⟨by linarith [hx.1], hx.2⟩
      have h := hs x hxa
      have hgx : g x = 15 / 16 := by
        have : 1 ≤ (x - b) / (c - b) := by rw [le_div_iff₀ hcb]; linarith [hx.1]
        simp only [hg]; rw [min_eq_left this, max_eq_right (by norm_num)]; norm_num
      rw [hgx, abs_lt] at h
      constructor <;> linarith [h.1, h.2]
  · set g : ℝ → ℝ := fun x => 15 / 16 - 7 / 8 * max 0 (min 1 ((x - d) / (a - d))) with hg
    have hgc : Continuous g := by rw [hg]; fun_prop
    obtain ⟨s, hs⟩ := exists_polynomial_near_of_continuousOn c b g hgc.continuousOn (1 / 16)
      (by norm_num)
    have had : 0 < a - d := by linarith
    refine OMA.core219699 y0 y1 hy0 hy1 _ _ s ?_ ?_
    · intro x hx
      have hxa : x ∈ Set.Icc c b := ⟨by linarith [hx.1], hx.2⟩
      have h := hs x hxa
      have hgx : g x = 1 / 16 := by
        have : 1 ≤ (x - d) / (a - d) := by rw [le_div_iff₀ had]; linarith [hx.1]
        simp only [hg]; rw [min_eq_left this, max_eq_right (by norm_num)]; norm_num
      rw [hgx, abs_lt] at h
      constructor <;> linarith [h.1, h.2]
    · intro x hx
      have hxa : x ∈ Set.Icc c b := ⟨hx.1, by linarith [hx.2]⟩
      have h := hs x hxa
      have hgx : g x = 15 / 16 := by
        have : (x - d) / (a - d) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) had.le
        have h2 : min 1 ((x - d) / (a - d)) ≤ 0 := (min_le_right _ _).trans this
        simp only [hg]; rw [max_eq_left h2]; norm_num
      rw [hgx, abs_lt] at h
      constructor <;> linarith [h.1, h.2]
