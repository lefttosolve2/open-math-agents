import OMAStatements.S_mo_453801

namespace OMA.S_mo_453801_Proof

open OMA.S_mo_453801 Set

-- ============================================================================
-- Section 1: Exact parameterization of tables with given pairwise marginals
-- ============================================================================

private lemma shift_eq_of_hasMarginals {p q r : PairTable} {g : Table}
    (hg : HasMarginals g p q r) :
    g = shift (signed p q r) (g false false false) := by
  rcases hg with ⟨hp, hq, hr⟩
  funext x y z
  have h00 : g false false false + g false false true = p false false := hp false false
  have h01 : g false true false + g false true true = p false true := hp false true
  have h10 : g true false false + g true false true = p true false := hp true false
  have h11 : g true true false + g true true true = p true true := hp true true
  have q00 : g false false false + g false true false = q false false := hq false false
  have q10 : g true false false + g true true false = q true false := hq true false
  have r00 : g false false false + g true false false = r false false := hr false false
  cases x <;> cases y <;> cases z <;> simp [shift, signed] <;> linarith

private lemma hasMarginals_shift {f : Table} {p q r : PairTable}
    (hf : HasMarginals f p q r) (t : ℝ) :
    HasMarginals (shift f t) p q r := by
  rcases hf with ⟨hp, hq, hr⟩
  refine ⟨fun x y => ?_, fun x z => ?_, fun y z => ?_⟩
  · have h := hp x y
    cases x <;> cases y <;> simp only [shift] at * <;> simp <;> linarith
  · have h := hq x z
    cases x <;> cases z <;> simp only [shift] at * <;> simp <;> linarith
  · have h := hr y z
    cases y <;> cases z <;> simp only [shift] at * <;> simp <;> linarith

private lemma nonneg_shift_iff {f : Table} {t : ℝ} :
    (∀ x y z, 0 ≤ shift f t x y z) ↔ t ∈ Icc (lower f) (upper f) := by
  simp only [mem_Icc, lower, upper, max_le_iff, le_min_iff]
  constructor
  · intro h
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
    · have := h false false false; simp [shift] at this; linarith
    · have := h false true true; simp [shift] at this; linarith
    · have := h true false true; simp [shift] at this; linarith
    · have := h true true false; simp [shift] at this; linarith
    · have := h false false true; simp [shift] at this; linarith
    · have := h false true false; simp [shift] at this; linarith
    · have := h true false false; simp [shift] at this; linarith
    · have := h true true true; simp [shift] at this; linarith
  · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨⟨h5, h6⟩, ⟨h7, h8⟩⟩⟩ x y z
    cases x <;> cases y <;> cases z <;> simp [shift] <;> linarith

private lemma isJointLaw_shift {p q r : PairTable} (hp : IsPairLaw p)
    {f : Table} (hf : HasMarginals f p q r) {t : ℝ} (ht : t ∈ Icc (lower f) (upper f)) :
    IsJointLaw (shift f t) := by
  refine ⟨nonneg_shift_iff.mpr ht, ?_⟩
  have hm := (hasMarginals_shift hf t).1
  rw [hm false false, hm false true, hm true false, hm true true]
  exact hp.2

private lemma exists_joint_iff {p q r : PairTable} (hp : IsPairLaw p) :
    (∃ g : Table, IsJointLaw g ∧ HasMarginals g p q r) ↔
      HasMarginals (signed p q r) p q r ∧ lower (signed p q r) ≤ upper (signed p q r) := by
  let f := signed p q r
  constructor
  · rintro ⟨g, hg_law, hg_marg⟩
    have hshift : g = shift f (g false false false) := shift_eq_of_hasMarginals hg_marg
    have hf_marg : HasMarginals f p q r := by
      have h := hasMarginals_shift (by rwa [hshift] at hg_marg) (-(g false false false))
      have heq : shift (shift f (g false false false)) (-(g false false false)) = f := by
        funext x y z; cases x <;> cases y <;> cases z <;> simp [shift]
      rwa [heq] at h
    have ht : g false false false ∈ Icc (lower f) (upper f) :=
      nonneg_shift_iff.mp (by rw [← hshift]; exact hg_law.1)
    exact ⟨hf_marg, le_trans ht.1 ht.2⟩
  · rintro ⟨hf_marg, hle⟩
    exact ⟨shift f (lower f), isJointLaw_shift hp hf_marg ⟨le_rfl, hle⟩,
      hasMarginals_shift hf_marg (lower f)⟩

-- ============================================================================
-- Section 2: Monotonicity of evenProduct and oddProduct on [lower f, upper f]
-- ============================================================================

private lemma even_entries_nonneg {f : Table} {s : ℝ} (hs : lower f ≤ s) :
    0 ≤ shift f s false false false ∧ 0 ≤ shift f s false true true ∧
    0 ≤ shift f s true false true ∧ 0 ≤ shift f s true true false := by
  simp only [lower, max_le_iff] at hs
  rcases hs with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [shift] <;> linarith

private lemma odd_entries_nonneg {f : Table} {s : ℝ} (hs : s ≤ upper f) :
    0 ≤ shift f s false false true ∧ 0 ≤ shift f s false true false ∧
    0 ≤ shift f s true false false ∧ 0 ≤ shift f s true true true := by
  simp only [upper, le_min_iff] at hs
  rcases hs with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [shift] <;> linarith

private lemma even_entries_pos {f : Table} {s : ℝ} (hs : lower f < s) :
    0 < shift f s false false false ∧ 0 < shift f s false true true ∧
    0 < shift f s true false true ∧ 0 < shift f s true true false := by
  simp only [lower, max_lt_iff] at hs
  rcases hs with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [shift] <;> linarith

private lemma odd_entries_pos {f : Table} {s : ℝ} (hs : s < upper f) :
    0 < shift f s false false true ∧ 0 < shift f s false true false ∧
    0 < shift f s true false false ∧ 0 < shift f s true true true := by
  simp only [upper, lt_min_iff] at hs
  rcases hs with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [shift] <;> linarith

private lemma evenProduct_lower (f : Table) : evenProduct (shift f (lower f)) = 0 := by
  simp only [evenProduct, shift]
  simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  unfold lower
  rcases max_choice (max (-f false false false) (-f false true true))
      (max (-f true false true) (-f true true false)) with h1 | h1 <;> rw [h1]
  · rcases max_choice (-f false false false) (-f false true true) with h2 | h2 <;>
      rw [h2] <;> ring
  · rcases max_choice (-f true false true) (-f true true false) with h2 | h2 <;>
      rw [h2] <;> ring

private lemma oddProduct_upper (f : Table) : oddProduct (shift f (upper f)) = 0 := by
  simp only [oddProduct, shift]
  simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, ↓reduceIte]
  unfold upper
  rcases min_choice (min (f false false true) (f false true false))
      (min (f true false false) (f true true true)) with h1 | h1 <;> rw [h1]
  · rcases min_choice (f false false true) (f false true false) with h2 | h2 <;>
      rw [h2] <;> ring
  · rcases min_choice (f true false false) (f true true true) with h2 | h2 <;>
      rw [h2] <;> ring

private lemma mul4_lt_mul4 {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (ha₄ : 0 ≤ a₄)
    (h1 : a₁ < b₁) (h2 : a₂ < b₂) (h3 : a₃ < b₃) (h4 : a₄ < b₄) :
    a₁ * a₂ * a₃ * a₄ < b₁ * b₂ * b₃ * b₄ := by
  have hb₁ : 0 < b₁ := by linarith
  have hb₂ : 0 < b₂ := by linarith
  have hb₃ : 0 < b₃ := by linarith
  have hb₄ : 0 < b₄ := by linarith
  have h12 : a₁ * a₂ < b₁ * b₂ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_of_lt h1) ha₂) (mul_lt_mul_of_pos_left h2 hb₁)
  have h123 : a₁ * a₂ * a₃ < b₁ * b₂ * b₃ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_of_lt h12) ha₃)
      (mul_lt_mul_of_pos_left h3 (mul_pos hb₁ hb₂))
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_of_lt h123) ha₄)
    (mul_lt_mul_of_pos_left h4 (mul_pos (mul_pos hb₁ hb₂) hb₃))

private lemma strictMonoOn_evenProduct (f : Table) :
    StrictMonoOn (fun s => evenProduct (shift f s)) (Icc (lower f) (upper f)) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  obtain ⟨ha1, ha2, ha3, ha4⟩ := even_entries_nonneg hs₁.1
  unfold evenProduct
  refine mul4_lt_mul4 ha1 ha2 ha3 ha4 ?_ ?_ ?_ ?_ <;> simp [shift] <;> linarith

private lemma strictAntiOn_oddProduct (f : Table) :
    StrictAntiOn (fun s => oddProduct (shift f s)) (Icc (lower f) (upper f)) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  obtain ⟨hb1, hb2, hb3, hb4⟩ := odd_entries_nonneg hs₂.2
  unfold oddProduct
  refine mul4_lt_mul4 hb1 hb2 hb3 hb4 ?_ ?_ ?_ ?_ <;> simp [shift] <;> linarith

-- ============================================================================
-- Section 3: Derivative of entropy(shift f s) on (lower f, upper f)
-- ============================================================================

private lemma continuous_entropy_shift (f : Table) :
    Continuous (fun s : ℝ => entropy (shift f s)) := by
  unfold entropy shift
  simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  fun_prop

private lemma hasDerivAt_entropy_shift {f : Table} {s : ℝ}
    (hs : s ∈ Ioo (lower f) (upper f)) :
    HasDerivAt (fun u : ℝ => entropy (shift f u))
      (Real.log (oddProduct (shift f s)) - Real.log (evenProduct (shift f s))) s := by
  obtain ⟨he1, he2, he3, he4⟩ := even_entries_pos hs.1
  obtain ⟨ho1, ho2, ho3, ho4⟩ := odd_entries_pos hs.2
  have hplus : ∀ c : ℝ, 0 < c + s →
      HasDerivAt (fun u : ℝ => Real.negMulLog (c + u)) (-(Real.log (c + s) + 1)) s := by
    intro c hc
    have h1 : HasDerivAt (fun u : ℝ => c + u) 1 s := by simpa using (hasDerivAt_id s).const_add c
    have h2 := (Real.hasDerivAt_negMulLog (ne_of_gt hc)).comp s h1
    refine h2.congr_deriv ?_
    ring
  have hminus : ∀ c : ℝ, 0 < c + -s →
      HasDerivAt (fun u : ℝ => Real.negMulLog (c + -u)) (Real.log (c + -s) + 1) s := by
    intro c hc
    have h1 : HasDerivAt (fun u : ℝ => c + -u) (-1) s := by
      simpa using (hasDerivAt_id s).neg.const_add c
    have h2 := (Real.hasDerivAt_negMulLog (ne_of_gt hc)).comp s h1
    refine h2.congr_deriv ?_
    ring
  have he1' : 0 < f false false false + s := by simpa [shift] using he1
  have he2' : 0 < f false true true + s := by simpa [shift] using he2
  have he3' : 0 < f true false true + s := by simpa [shift] using he3
  have he4' : 0 < f true true false + s := by simpa [shift] using he4
  have ho1' : 0 < f false false true + -s := by simpa [shift] using ho1
  have ho2' : 0 < f false true false + -s := by simpa [shift] using ho2
  have ho3' : 0 < f true false false + -s := by simpa [shift] using ho3
  have ho4' : 0 < f true true true + -s := by simpa [shift] using ho4
  have hsum := ((((((hplus _ he1').add (hplus _ he2')).add (hplus _ he3')).add (hplus _ he4')).add
    (hminus _ ho1')).add (hminus _ ho2')).add (hminus _ ho3') |>.add (hminus _ ho4')
  have hfun : (fun u : ℝ => entropy (shift f u)) =
      fun u : ℝ =>
        Real.negMulLog (f false false false + u) + Real.negMulLog (f false true true + u) +
        Real.negMulLog (f true false true + u) + Real.negMulLog (f true true false + u) +
        Real.negMulLog (f false false true + -u) + Real.negMulLog (f false true false + -u) +
        Real.negMulLog (f true false false + -u) + Real.negMulLog (f true true true + -u) := by
    funext u
    unfold entropy shift
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
  rw [hfun]
  refine hsum.congr_deriv ?_
  have hlogE : Real.log (evenProduct (shift f s)) =
      Real.log (f false false false + s) + Real.log (f false true true + s) +
      Real.log (f true false true + s) + Real.log (f true true false + s) := by
    unfold evenProduct shift
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    rw [Real.log_mul (ne_of_gt (mul_pos (mul_pos he1' he2') he3')) (ne_of_gt he4'),
      Real.log_mul (ne_of_gt (mul_pos he1' he2')) (ne_of_gt he3'),
      Real.log_mul (ne_of_gt he1') (ne_of_gt he2')]
  have hlogO : Real.log (oddProduct (shift f s)) =
      Real.log (f false false true + -s) + Real.log (f false true false + -s) +
      Real.log (f true false false + -s) + Real.log (f true true true + -s) := by
    unfold oddProduct shift
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      ↓reduceIte]
    rw [Real.log_mul (ne_of_gt (mul_pos (mul_pos ho1' ho2') ho3')) (ne_of_gt ho4'),
      Real.log_mul (ne_of_gt (mul_pos ho1' ho2')) (ne_of_gt ho3'),
      Real.log_mul (ne_of_gt ho1') (ne_of_gt ho2')]
  rw [hlogE, hlogO]
  ring

-- ============================================================================
-- Section 4: Main theorem
-- ============================================================================

private theorem main_proof :
    ∀ p q r : PairTable, IsPairLaw p → IsPairLaw q → IsPairLaw r →
      let f := signed p q r
      ((∃ g : Table, IsJointLaw g ∧ HasMarginals g p q r) ↔
        HasMarginals f p q r ∧ lower f ≤ upper f) ∧
      (HasMarginals f p q r → lower f ≤ upper f →
        ∃ t : ℝ, t ∈ Icc (lower f) (upper f) ∧
          evenProduct (shift f t) = oddProduct (shift f t) ∧
          (∀ s ∈ Icc (lower f) (upper f),
            evenProduct (shift f s) = oddProduct (shift f s) → s = t) ∧
          IsJointLaw (shift f t) ∧ HasMarginals (shift f t) p q r ∧
          ∀ g : Table, IsJointLaw g → HasMarginals g p q r →
            g ≠ shift f t → entropy g < entropy (shift f t)) := by
  intro p q r hp _hq _hr
  dsimp only
  set f := signed p q r
  refine ⟨exists_joint_iff hp, fun hf_marg hle => ?_⟩
  rcases eq_or_lt_of_le hle with heq | hlt
  · -- Degenerate case: lower f = upper f
    refine ⟨lower f, ⟨le_rfl, hle⟩, ?_, ?_, isJointLaw_shift hp hf_marg ⟨le_rfl, hle⟩,
      hasMarginals_shift hf_marg (lower f), ?_⟩
    · rw [evenProduct_lower, heq, oddProduct_upper]
    · intro s hs _; linarith [hs.1, hs.2]
    · intro g hg_law hg_marg hne
      exfalso
      have hg_shift : g = shift f (g false false false) := shift_eq_of_hasMarginals hg_marg
      have ht : g false false false ∈ Icc (lower f) (upper f) :=
        nonneg_shift_iff.mp (by rw [← hg_shift]; exact hg_law.1)
      have hval : g false false false = lower f := by linarith [ht.1, ht.2]
      exact hne (by rw [hg_shift, hval])
  · -- Non-degenerate case: lower f < upper f
    let D : ℝ → ℝ := fun s => evenProduct (shift f s) - oddProduct (shift f s)
    have hD_cont : ContinuousOn D (Icc (lower f) (upper f)) := by
      refine Continuous.continuousOn ?_
      unfold D evenProduct oddProduct shift
      simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      fun_prop
    have hD_strict : StrictMonoOn D (Icc (lower f) (upper f)) := by
      intro s₁ hs₁ s₂ hs₂ h12
      have hE := strictMonoOn_evenProduct f hs₁ hs₂ h12
      have hO := strictAntiOn_oddProduct f hs₁ hs₂ h12
      dsimp only [D]; linarith
    have hD_lo : D (lower f) < 0 := by
      dsimp only [D]
      rw [evenProduct_lower, zero_sub, neg_lt_zero]
      obtain ⟨ho1, ho2, ho3, ho4⟩ := odd_entries_pos hlt
      unfold oddProduct; positivity
    have hD_hi : 0 < D (upper f) := by
      dsimp only [D]
      rw [oddProduct_upper, sub_zero]
      obtain ⟨he1, he2, he3, he4⟩ := even_entries_pos hlt
      unfold evenProduct; positivity
    have h0_mem : (0 : ℝ) ∈ Icc (D (lower f)) (D (upper f)) := ⟨le_of_lt hD_lo, le_of_lt hD_hi⟩
    obtain ⟨t, ht_mem, ht_zero⟩ := intermediate_value_Icc hle hD_cont h0_mem
    have ht_eq : evenProduct (shift f t) = oddProduct (shift f t) := sub_eq_zero.mp ht_zero
    have ht_lo : lower f < t := by
      rcases eq_or_lt_of_le ht_mem.1 with rfl | h
      · linarith
      · exact h
    have ht_hi : t < upper f := by
      rcases eq_or_lt_of_le ht_mem.2 with rfl | h
      · linarith
      · exact h
    have ht_uniq : ∀ s ∈ Icc (lower f) (upper f),
        evenProduct (shift f s) = oddProduct (shift f s) → s = t := by
      intro s hs heq
      have hDs : D s = D t := by dsimp only [D]; linarith
      exact hD_strict.injOn hs ht_mem hDs
    refine ⟨t, ht_mem, ht_eq, ht_uniq, isJointLaw_shift hp hf_marg ht_mem,
      hasMarginals_shift hf_marg t, ?_⟩
    -- Strict maximality of entropy(shift f t)
    have hmono_left : StrictMonoOn (fun u => entropy (shift f u)) (Icc (lower f) t) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc (lower f) t)
        (continuous_entropy_shift f).continuousOn ?_
      intro s hs
      rw [interior_Icc] at hs
      have hs_Ioo : s ∈ Ioo (lower f) (upper f) := ⟨hs.1, lt_trans hs.2 ht_hi⟩
      rw [(hasDerivAt_entropy_shift hs_Ioo).deriv]
      have hEs_pos : 0 < evenProduct (shift f s) := by
        obtain ⟨h1, h2, h3, h4⟩ := even_entries_pos hs_Ioo.1
        unfold evenProduct; positivity
      have hOs_gt : evenProduct (shift f s) < oddProduct (shift f s) := by
        have hE := strictMonoOn_evenProduct f ⟨le_of_lt hs.1, le_of_lt hs_Ioo.2⟩ ht_mem hs.2
        have hO := strictAntiOn_oddProduct f ⟨le_of_lt hs.1, le_of_lt hs_Ioo.2⟩ ht_mem hs.2
        linarith
      linarith [Real.log_lt_log hEs_pos hOs_gt]
    have hanti_right : StrictAntiOn (fun u => entropy (shift f u)) (Icc t (upper f)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc t (upper f))
        (continuous_entropy_shift f).continuousOn ?_
      intro s hs
      rw [interior_Icc] at hs
      have hs_Ioo : s ∈ Ioo (lower f) (upper f) := ⟨lt_trans ht_lo hs.1, hs.2⟩
      rw [(hasDerivAt_entropy_shift hs_Ioo).deriv]
      have hOs_pos : 0 < oddProduct (shift f s) := by
        obtain ⟨h1, h2, h3, h4⟩ := odd_entries_pos hs_Ioo.2
        unfold oddProduct; positivity
      have hEs_gt : oddProduct (shift f s) < evenProduct (shift f s) := by
        have hE := strictMonoOn_evenProduct f ht_mem ⟨le_of_lt hs_Ioo.1, le_of_lt hs.2⟩ hs.1
        have hO := strictAntiOn_oddProduct f ht_mem ⟨le_of_lt hs_Ioo.1, le_of_lt hs.2⟩ hs.1
        linarith
      linarith [Real.log_lt_log hOs_pos hEs_gt]
    intro g hg_law hg_marg hne
    have hg_shift : g = shift f (g false false false) := shift_eq_of_hasMarginals hg_marg
    set s := g false false false
    have hs_mem : s ∈ Icc (lower f) (upper f) :=
      nonneg_shift_iff.mp (by rw [← hg_shift]; exact hg_law.1)
    have hst : s ≠ t := fun h => hne (by rw [hg_shift, h])
    rw [hg_shift]
    rcases lt_or_gt_of_ne hst with hlt_s | hgt_s
    · exact hmono_left ⟨hs_mem.1, le_of_lt hlt_s⟩ ⟨le_of_lt ht_lo, le_rfl⟩ hlt_s
    · exact hanti_right ⟨le_rfl, le_of_lt ht_hi⟩ ⟨le_of_lt hgt_s, hs_mem.2⟩ hgt_s

end OMA.S_mo_453801_Proof

theorem OMA.solution : type_of% @OMA.S_mo_453801.main :=
  OMA.S_mo_453801_Proof.main_proof
