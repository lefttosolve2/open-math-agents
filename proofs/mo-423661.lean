import OMAStatements.S_mo_423661

private noncomputable def term (s : ℂ) (p : ℤ × ℤ) : ℂ :=
  if p = 0 then 0 else ((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℂ) ^ (-s)

private lemma two_mul_sq_add_sq_ge (a b : ℕ) (h : a ≠ 0 ∨ b ≠ 0) :
    (a + 1) * (b + 1) ≤ 2 * (a ^ 2 + b ^ 2) := by
  zify
  rcases h with ha | hb
  · have ha1 : (1 : ℤ) ≤ a := by omega
    by_cases hb0 : b = 0
    · subst hb0
      simp only [Nat.cast_zero]
      nlinarith
    · have hb1 : (1 : ℤ) ≤ b := by omega
      nlinarith [sq_nonneg ((a : ℤ) - b)]
  · have hb1 : (1 : ℤ) ≤ b := by omega
    by_cases ha0 : a = 0
    · subst ha0
      simp only [Nat.cast_zero]
      nlinarith
    · have ha1 : (1 : ℤ) ≤ a := by omega
      nlinarith [sq_nonneg ((a : ℤ) - b)]

private lemma summable_int_rpow (r : ℝ) (hr : 1 < r) :
    Summable (fun n : ℤ => ((n.natAbs + 1 : ℕ) : ℝ) ^ (-r)) := by
  have hnat : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-r)) := by
    have h0 : Summable (fun n : ℕ => (n : ℝ) ^ (-r)) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using Real.summable_nat_rpow_inv.mpr hr
    exact (summable_nat_add_iff 1).mpr h0
  let f : ℤ → ℝ := fun n => ((n.natAbs + 1 : ℕ) : ℝ) ^ (-r)
  have hpos : Summable ((Set.range Int.ofNat).indicator f) := by
    rw [← summable_subtype_iff_indicator]
    let e := Equiv.ofInjective Int.ofNat (fun _ _ h => Int.ofNat.inj h)
    rw [← e.summable_iff]
    convert hnat using 1
    ext n
    change f (Int.ofNat n) = ((n + 1 : ℕ) : ℝ) ^ (-r)
    rfl
  have hneg : Summable ((Set.range Int.negSucc).indicator f) := by
    rw [← summable_subtype_iff_indicator]
    let e := Equiv.ofInjective Int.negSucc (fun _ _ h => Int.negSucc.inj h)
    rw [← e.summable_iff]
    have h2 : Summable (fun n : ℕ => (((n + 1) + 1 : ℕ) : ℝ) ^ (-r)) :=
      (summable_nat_add_iff 1).mpr hnat
    convert h2 using 1
    ext n
    change f (Int.negSucc n) = (((n + 1) + 1 : ℕ) : ℝ) ^ (-r)
    simp only [f, Int.natAbs_negSucc]
  have hadd : f = (Set.range Int.ofNat).indicator f + (Set.range Int.negSucc).indicator f := by
    ext z
    cases z with
    | ofNat n =>
      have h1 : Int.ofNat n ∈ Set.range Int.ofNat := ⟨n, rfl⟩
      have h2 : Int.ofNat n ∉ Set.range Int.negSucc := by rintro ⟨m, hm⟩; exact Int.noConfusion hm
      simp only [Pi.add_apply, Set.indicator, h1, h2, ↓reduceIte, add_zero]
    | negSucc n =>
      have h1 : Int.negSucc n ∉ Set.range Int.ofNat := by rintro ⟨m, hm⟩; exact Int.noConfusion hm
      have h2 : Int.negSucc n ∈ Set.range Int.negSucc := ⟨n, rfl⟩
      simp only [Pi.add_apply, Set.indicator, h1, h2, ↓reduceIte, zero_add]
  rw [show (fun n : ℤ => ((n.natAbs + 1 : ℕ) : ℝ) ^ (-r)) = f from rfl, hadd]
  exact hpos.add hneg

private lemma summable_term (s : ℂ) (hs : 1 < s.re) : Summable (term s) := by
  refine Summable.of_norm ?_
  have h1 := summable_int_rpow s.re hs
  have hprod : Summable (fun p : ℤ × ℤ =>
      (2 : ℝ) ^ s.re * (((p.1.natAbs + 1 : ℕ) : ℝ) ^ (-s.re) *
        ((p.2.natAbs + 1 : ℕ) : ℝ) ^ (-s.re))) :=
    (h1.mul_of_nonneg h1 (fun _ => by positivity) (fun _ => by positivity)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hprod
  intro p
  by_cases hp : p = 0
  · subst hp
    simp only [term, ↓reduceIte, norm_zero]
    positivity
  · simp only [term, hp, ↓reduceIte]
    have hne : p.1.natAbs ≠ 0 ∨ p.2.natAbs ≠ 0 := by
      by_contra h
      push Not at h
      apply hp
      ext <;> exact Int.natAbs_eq_zero.mp (by tauto)
    have hpos : (0 : ℝ) < ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast (by rcases hne with ha | hb <;> positivity : 0 < p.1.natAbs ^ 2 + p.2.natAbs ^ 2)
    have hcast : ((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℂ) =
        (((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ) : ℂ) := by
      have hsq : p.1 ^ 2 + p.2 ^ 2 = ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℤ) := by
        push_cast
        rw [sq_abs, sq_abs]
      rw [hsq]
      norm_cast
    rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
    have hineq : ((p.1.natAbs + 1 : ℕ) : ℝ) * ((p.2.natAbs + 1 : ℕ) : ℝ) ≤
        2 * ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast two_mul_sq_add_sq_ge p.1.natAbs p.2.natAbs hne
    have hpos2 : (0 : ℝ) < ((p.1.natAbs + 1 : ℕ) : ℝ) * ((p.2.natAbs + 1 : ℕ) : ℝ) := by
      positivity
    have hle1 : (2 * ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ)) ^ (-s.re) ≤
        (((p.1.natAbs + 1 : ℕ) : ℝ) * ((p.2.natAbs + 1 : ℕ) : ℝ)) ^ (-s.re) :=
      Real.rpow_le_rpow_of_nonpos hpos2 hineq (by linarith)
    rw [Real.mul_rpow (by positivity) hpos.le,
        Real.mul_rpow (by positivity) (by positivity)] at hle1
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ s.re := by positivity
    have hmul := mul_le_mul_of_nonneg_left hle1 h2pos.le
    have hcancel : (2 : ℝ) ^ s.re * (2 : ℝ) ^ (-s.re) = 1 := by
      rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    linarith [show (2 : ℝ) ^ s.re * ((2 : ℝ) ^ (-s.re) *
        ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ) ^ (-s.re)) =
        ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ) ^ (-s.re) by
      rw [← mul_assoc, hcancel, one_mul]]

private lemma cpow_two_mul_int (s : ℂ) (n : ℤ) (hn : 0 < n) :
    ((2 * n : ℤ) : ℂ) ^ (-s) = (2 : ℂ) ^ (-s) * (n : ℂ) ^ (-s) := by
  have h1 : ((2 * n : ℤ) : ℂ) = (((2 : ℝ) : ℂ) * ((n : ℝ) : ℂ)) := by push_cast; ring
  rw [h1, Complex.mul_cpow_ofReal_nonneg (by norm_num) (by exact_mod_cast hn.le)]
  norm_cast

private lemma cpow_four_mul_int (s : ℂ) (n : ℤ) (hn : 0 < n) :
    ((4 * n : ℤ) : ℂ) ^ (-s) = (2 : ℂ) ^ (-2 * s) * (n : ℂ) ^ (-s) := by
  have h1 : ((4 * n : ℤ) : ℂ) = (((4 : ℝ) : ℂ) * ((n : ℝ) : ℂ)) := by push_cast; ring
  rw [h1, Complex.mul_cpow_ofReal_nonneg (by norm_num) (by exact_mod_cast hn.le)]
  congr 1
  have h4 : ((4 : ℝ) : ℂ) = ((2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) := by norm_num
  rw [h4, Complex.mul_cpow_ofReal_nonneg (by norm_num) (by norm_num),
      ← Complex.cpow_add _ _ (by norm_num)]
  simp only [Complex.ofReal_ofNat]
  congr 1
  ring

theorem OMA.solution : type_of% @OMA.S_mo_423661.main := by
  intro s hs
  have hsum : Summable (term s) := summable_term s hs
  let L₁ : Set (ℤ × ℤ) := {p | Even p.1}
  let L₂ : Set (ℤ × ℤ) := {p | Even p.2}
  let L₃ : Set (ℤ × ℤ) := {p | Even (p.1 + p.2)}
  let L₄ : Set (ℤ × ℤ) := {p | Even p.1 ∧ Even p.2}
  have hpt : ∀ p : ℤ × ℤ,
      L₁.indicator (term s) p + L₂.indicator (term s) p + L₃.indicator (term s) p =
        term s p + 2 * L₄.indicator (term s) p := by
    intro ⟨a, b⟩
    by_cases ha : Even a <;> by_cases hb : Even b
    · have hab : Even (a + b) := ha.add hb
      simp [L₁, L₂, L₃, L₄, Set.indicator, ha, hb, hab]
      ring
    · have hab : ¬ Even (a + b) := by
        intro h
        have : Even b := by simpa [add_sub_cancel_left] using h.sub ha
        exact hb this
      simp [L₁, L₂, L₃, L₄, Set.indicator, ha, hb, hab]
    · have hab : ¬ Even (a + b) := by
        intro h
        have : Even a := by simpa [add_sub_cancel_right] using h.sub hb
        exact ha this
      simp [L₁, L₂, L₃, L₄, Set.indicator, ha, hb, hab]
    · have hab : Even (a + b) := by
        rw [Int.not_even_iff_odd] at ha hb
        exact ha.add_odd hb
      simp [L₁, L₂, L₃, L₄, Set.indicator, ha, hb, hab]
  have hs1 : Summable (L₁.indicator (term s)) := hsum.indicator L₁
  have hs2 : Summable (L₂.indicator (term s)) := hsum.indicator L₂
  have hs3 : Summable (L₃.indicator (term s)) := hsum.indicator L₃
  have hs4 : Summable (L₄.indicator (term s)) := hsum.indicator L₄
  have htsum_eq :
      (∑' p, L₁.indicator (term s) p) + (∑' p, L₂.indicator (term s) p) +
        (∑' p, L₃.indicator (term s) p) =
      (∑' p, term s p) + 2 * (∑' p, L₄.indicator (term s) p) := by
    rw [← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_add hs3,
        ← tsum_mul_left, ← hsum.tsum_add (hs4.mul_left 2)]
    exact tsum_congr hpt
  let A : ℂ := ∑' p : ℤ × ℤ, if p = 0 then (0 : ℂ) else ((4 * p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℂ) ^ (-s)
  let E : ℂ := ∑' p : ℤ × ℤ, term s p
  have hL1 : ∑' p, L₁.indicator (term s) p = A := by
    rw [← tsum_subtype L₁ (term s)]
    let e : (ℤ × ℤ) ≃ L₁ :=
      { toFun := fun p => ⟨(2 * p.1, p.2), even_two_mul p.1⟩
        invFun := fun q => (q.1.1 / 2, q.1.2)
        left_inv := fun ⟨c, d⟩ => by ext <;> simp
        right_inv := fun ⟨⟨a, b⟩, ha⟩ => by
          apply Subtype.ext
          ext
          · obtain ⟨k, hk⟩ := ha
            dsimp only at hk ⊢
            omega
          · rfl }
    rw [← e.tsum_eq]
    refine tsum_congr fun ⟨c, d⟩ => ?_
    simp only [e, Equiv.coe_fn_mk, term]
    have h0 : ((2 * c, d) : ℤ × ℤ) = 0 ↔ (c, d) = 0 := by
      simp [Prod.ext_iff]
    by_cases hcd : (c, d) = 0
    · rw [if_pos (h0.mpr hcd), if_pos hcd]
    · rw [if_neg (mt h0.mp hcd), if_neg hcd]
      congr 2
      ring
  have hL2 : ∑' p, L₂.indicator (term s) p = A := by
    rw [← tsum_subtype L₂ (term s)]
    let e : (ℤ × ℤ) ≃ L₂ :=
      { toFun := fun p => ⟨(p.2, 2 * p.1), even_two_mul p.1⟩
        invFun := fun q => (q.1.2 / 2, q.1.1)
        left_inv := fun ⟨c, d⟩ => by ext <;> simp
        right_inv := fun ⟨⟨a, b⟩, hb⟩ => by
          apply Subtype.ext
          ext
          · rfl
          · obtain ⟨k, hk⟩ := hb
            dsimp only at hk ⊢
            omega }
    rw [← e.tsum_eq]
    refine tsum_congr fun ⟨c, d⟩ => ?_
    simp only [e, Equiv.coe_fn_mk, term]
    have h0 : ((d, 2 * c) : ℤ × ℤ) = 0 ↔ (c, d) = 0 := by
      simp [Prod.ext_iff, and_comm]
    by_cases hcd : (c, d) = 0
    · rw [if_pos (h0.mpr hcd), if_pos hcd]
    · rw [if_neg (mt h0.mp hcd), if_neg hcd]
      congr 2
      ring
  have hL3 : ∑' p, L₃.indicator (term s) p = (2 : ℂ) ^ (-s) * E := by
    rw [← tsum_subtype L₃ (term s)]
    let e : (ℤ × ℤ) ≃ L₃ :=
      { toFun := fun p => ⟨(p.1 + p.2, p.1 - p.2), ⟨p.1, by ring⟩⟩
        invFun := fun q => ((q.1.1 + q.1.2) / 2, (q.1.1 - q.1.2) / 2)
        left_inv := fun ⟨u, v⟩ => by ext <;> dsimp only <;> omega
        right_inv := fun ⟨⟨a, b⟩, hab⟩ => by
          apply Subtype.ext
          obtain ⟨k, hk⟩ := hab
          dsimp only at hk ⊢
          ext <;> dsimp only <;> omega }
    rw [← e.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun ⟨u, v⟩ => ?_
    simp only [e, Equiv.coe_fn_mk, term]
    have h0 : ((u + v, u - v) : ℤ × ℤ) = 0 ↔ (u, v) = 0 := by
      simp [Prod.ext_iff]
      omega
    by_cases huv : (u, v) = 0
    · rw [if_pos (h0.mpr huv), if_pos huv, mul_zero]
    · rw [if_neg (mt h0.mp huv), if_neg huv]
      have hpos : 0 < u ^ 2 + v ^ 2 := by
        have : u ≠ 0 ∨ v ≠ 0 := by
          by_contra h
          push Not at h
          exact huv (Prod.ext h.1 h.2)
        rcases this with hu | hv
        · nlinarith [sq_pos_of_ne_zero hu, sq_nonneg v]
        · nlinarith [sq_pos_of_ne_zero hv, sq_nonneg u]
      have hsq : (u + v) ^ 2 + (u - v) ^ 2 = 2 * (u ^ 2 + v ^ 2) := by ring
      rw [hsq, cpow_two_mul_int s _ hpos]
  have hL4 : ∑' p, L₄.indicator (term s) p = (2 : ℂ) ^ (-2 * s) * E := by
    rw [← tsum_subtype L₄ (term s)]
    let e : (ℤ × ℤ) ≃ L₄ :=
      { toFun := fun p => ⟨(2 * p.1, 2 * p.2), even_two_mul p.1, even_two_mul p.2⟩
        invFun := fun q => (q.1.1 / 2, q.1.2 / 2)
        left_inv := fun ⟨c, d⟩ => by ext <;> simp
        right_inv := fun ⟨⟨a, b⟩, ha, hb⟩ => by
          apply Subtype.ext
          obtain ⟨k₁, hk₁⟩ := ha
          obtain ⟨k₂, hk₂⟩ := hb
          dsimp only at hk₁ hk₂ ⊢
          ext <;> dsimp only <;> omega }
    rw [← e.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun ⟨c, d⟩ => ?_
    simp only [e, Equiv.coe_fn_mk, term]
    have h0 : ((2 * c, 2 * d) : ℤ × ℤ) = 0 ↔ (c, d) = 0 := by
      simp [Prod.ext_iff]
    by_cases hcd : (c, d) = 0
    · rw [if_pos (h0.mpr hcd), if_pos hcd, mul_zero]
    · rw [if_neg (mt h0.mp hcd), if_neg hcd]
      have hpos : 0 < c ^ 2 + d ^ 2 := by
        have : c ≠ 0 ∨ d ≠ 0 := by
          by_contra h
          push Not at h
          exact hcd (Prod.ext h.1 h.2)
        rcases this with hc | hd
        · nlinarith [sq_pos_of_ne_zero hc, sq_nonneg d]
        · nlinarith [sq_pos_of_ne_zero hd, sq_nonneg c]
      have hsq : (2 * c) ^ 2 + (2 * d) ^ 2 = 4 * (c ^ 2 + d ^ 2) := by ring
      rw [hsq, cpow_four_mul_int s _ hpos]
  rw [hL1, hL2, hL3, hL4] at htsum_eq
  have h2pow : (2 : ℂ) * (2 : ℂ) ^ (-2 * s) = (2 : ℂ) ^ (1 - 2 * s) := by
    calc (2 : ℂ) * (2 : ℂ) ^ (-2 * s)
        = (2 : ℂ) ^ (1 : ℂ) * (2 : ℂ) ^ (-2 * s) := by rw [Complex.cpow_one]
      _ = (2 : ℂ) ^ ((1 : ℂ) + (-2 * s)) := (Complex.cpow_add _ _ (by norm_num)).symm
      _ = (2 : ℂ) ^ (1 - 2 * s) := by congr 1; ring
  change A = (1 - (2 : ℂ) ^ (-s) + (2 : ℂ) ^ (1 - 2 * s)) / 2 * E
  have hlin : 2 * A = (1 - (2 : ℂ) ^ (-s) + (2 : ℂ) ^ (1 - 2 * s)) * E := by
    linear_combination htsum_eq + E * h2pow
  linear_combination hlin / 2
