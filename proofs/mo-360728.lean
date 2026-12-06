import OMAStatements.S_mo_360728

-- Problem: Can the conductor of a local, unramified, Cohen-Macaulay domain ever be contained in a parameter ideal?
-- Upstream: formal-conjectures statements/mo-360728.lean:0 (declaration OMA.S_mo_360728.main)
-- Credit: @survexman (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Witness: Kimura (arXiv 2501.03442, Example 2.9, a = b = 4) realized as the monomial ring
-- Q[s^3, t^3, s^8 t^4, s^4 t^8] localized at its irrelevant ideal.


/-! ## Common definitions for the mo-360728 witness

Ambient ring `P = ℚ[s,t]` (`s = X 0`, `t = X 1`).  The semigroup
`S = 3ℕ×3ℕ + {(0,0),(8,4),(4,8)}` is described by `InS`.  `R0` is the subalgebra of
polynomials supported on `S`, i.e. `ℚ[s^3, t^3, s^8 t^4, s^4 t^8]`, and `R` is its
localization at the ideal `m0` of elements with zero constant coefficient. -/

namespace W360

noncomputable section

open MvPolynomial

abbrev P := MvPolynomial (Fin 2) ℚ

/-- Exponents in the semigroup `S`. -/
def InS (e : Fin 2 →₀ ℕ) : Prop :=
  (e 0 % 3 = 0 ∧ e 1 % 3 = 0) ∨ (e 0 % 3 = 2 ∧ e 1 % 3 = 1 ∧ 8 ≤ e 0 ∧ 4 ≤ e 1) ∨
    (e 0 % 3 = 1 ∧ e 1 % 3 = 2 ∧ 4 ≤ e 0 ∧ 8 ≤ e 1)

lemma inS_zero : InS 0 := by simp [InS]

lemma inS_add {e f : Fin 2 →₀ ℕ} (he : InS e) (hf : InS f) : InS (e + f) := by
  unfold InS at *
  simp only [Finsupp.coe_add, Pi.add_apply]
  omega

/-- The subalgebra of polynomials supported on `S`. -/
def R0 : Subalgebra ℚ P where
  carrier := {f | ∀ e ∈ f.support, InS e}
  mul_mem' := by
    intro f g hf hg e he
    classical
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul f g he)
    exact inS_add (hf a ha) (hg b hb)
  add_mem' := by
    intro f g hf hg e he
    classical
    rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
    · exact hf e h
    · exact hg e h
  algebraMap_mem' := by
    intro c e he
    classical
    have : e ∈ (C c : P).support := by simpa [MvPolynomial.algebraMap_eq] using he
    rw [MvPolynomial.support_C] at this
    split_ifs at this with h
    · simp at this
    · simp only [Finset.mem_singleton] at this
      subst this
      exact inS_zero

lemma mem_R0 {f : P} : f ∈ R0 ↔ ∀ e ∈ f.support, InS e := Iff.rfl

/-- The ideal of `R0` of elements with zero constant coefficient. -/
def m0 : Ideal R0 := RingHom.ker ((MvPolynomial.constantCoeff : P →+* ℚ).comp R0.val.toRingHom)

lemma mem_m0 {f : R0} : f ∈ m0 ↔ MvPolynomial.constantCoeff (f : P) = 0 := Iff.rfl

instance m0_isMaximal : m0.IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective
  intro c
  exact ⟨algebraMap ℚ R0 c, by simp⟩

instance m0_isPrime : m0.IsPrime := m0_isMaximal.isPrime

/-- The witness ring, a type synonym for `Localization.AtPrime m0` with explicitly
declared instances (this avoids instance-path mismatches). -/
def R : Type := Localization.AtPrime m0

instance : CommRing R := inferInstanceAs (CommRing (Localization.AtPrime m0))
instance : Algebra R0 R := inferInstanceAs (Algebra R0 (Localization.AtPrime m0))
instance : Algebra ℚ R := inferInstanceAs (Algebra ℚ (Localization.AtPrime m0))
instance R_isLocalization : IsLocalization.AtPrime R m0 :=
  inferInstanceAs (IsLocalization.AtPrime (Localization.AtPrime m0) m0)
instance : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R m0
instance : IsDomain R := IsLocalization.isDomain_localization m0.primeCompl_le_nonZeroDivisors

/-- Monomials `x = s^3`, `w = t^3`, `y = s^8 t^4`, `z = s^4 t^8` in `R0`. -/
def ex : Fin 2 →₀ ℕ := Finsupp.single 0 3
def ew : Fin 2 →₀ ℕ := Finsupp.single 1 3
def ey : Fin 2 →₀ ℕ := Finsupp.single 0 8 + Finsupp.single 1 4
def ez : Fin 2 →₀ ℕ := Finsupp.single 0 4 + Finsupp.single 1 8

lemma monomial_mem_R0 {e : Fin 2 →₀ ℕ} (he : InS e) (c : ℚ) : monomial e c ∈ R0 := by
  intro e' h'
  classical
  rw [MvPolynomial.support_monomial] at h'
  split_ifs at h'
  · simp at h'
  · simp only [Finset.mem_singleton] at h'
    subst h'
    exact he

lemma inS_ex : InS ex := by simp [InS, ex]
lemma inS_ew : InS ew := by simp [InS, ew]
lemma inS_ey : InS ey := by simp [InS, ey]
lemma inS_ez : InS ez := by simp [InS, ez]

def x0 : R0 := ⟨monomial ex 1, monomial_mem_R0 inS_ex 1⟩
def w0 : R0 := ⟨monomial ew 1, monomial_mem_R0 inS_ew 1⟩
def y0 : R0 := ⟨monomial ey 1, monomial_mem_R0 inS_ey 1⟩
def z0 : R0 := ⟨monomial ez 1, monomial_mem_R0 inS_ez 1⟩

/-- Images in `R`. -/
abbrev xR : R := algebraMap R0 R x0
abbrev wR : R := algebraMap R0 R w0

/-- The parameter ideal `(x, w)` of `R`. -/
def I : Ideal R := Ideal.span {xR, wR}

end

end W360

namespace W360

noncomputable section

open MvPolynomial

/-! Part 1: Noetherianity of `R0`, basic instances on `R`, radical of `I` -/

theorem p1_isDomain : IsDomain R := inferInstance

theorem p1_isLocal : IsLocalRing R := inferInstance

/-- Every exponent in `S` is `a • ex + b • ew + r` with `r ∈ {0, ey, ez}`. -/
lemma p1_decomp {e : Fin 2 →₀ ℕ} (he : InS e) :
    ∃ a b : ℕ, e = a • ex + b • ew ∨ e = a • ex + b • ew + ey ∨ e = a • ex + b • ew + ez := by
  unfold InS at he
  rcases he with h | h | h
  · refine ⟨e 0 / 3, e 1 / 3, Or.inl ?_⟩
    ext i; fin_cases i <;> simp [ex, ew] <;> omega
  · refine ⟨(e 0 - 8) / 3, (e 1 - 4) / 3, Or.inr (Or.inl ?_)⟩
    ext i; fin_cases i <;> simp [ex, ew, ey] <;> omega
  · refine ⟨(e 0 - 4) / 3, (e 1 - 8) / 3, Or.inr (Or.inr ?_)⟩
    ext i; fin_cases i <;> simp [ex, ew, ez] <;> omega

/-- `R0` as a subalgebra of `P` is generated by the four monomials. -/
lemma p1_R0_eq_adjoin :
    Algebra.adjoin ℚ ({monomial ex 1, monomial ew 1, monomial ey 1, monomial ez 1} : Set P) = R0 := by
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact monomial_mem_R0 inS_ex 1
    · exact monomial_mem_R0 inS_ew 1
    · exact monomial_mem_R0 inS_ey 1
    · exact monomial_mem_R0 inS_ez 1
  · intro f hf
    rw [← support_sum_monomial_coeff f]
    refine Subalgebra.sum_mem _ (fun e he => ?_)
    set A := Algebra.adjoin ℚ ({monomial ex 1, monomial ew 1, monomial ey 1, monomial ez 1} : Set P)
    have hx : monomial ex (1 : ℚ) ∈ A := Algebra.subset_adjoin (by simp)
    have hw : monomial ew (1 : ℚ) ∈ A := Algebra.subset_adjoin (by simp)
    have hy : monomial ey (1 : ℚ) ∈ A := Algebra.subset_adjoin (by simp)
    have hz : monomial ez (1 : ℚ) ∈ A := Algebra.subset_adjoin (by simp)
    have hC : ∀ c : ℚ, monomial 0 c ∈ A := fun c => by
      rw [← C_apply, ← algebraMap_eq]; exact Subalgebra.algebraMap_mem _ c
    obtain ⟨a, b, h | h | h⟩ := p1_decomp (hf e he)
    · have : monomial e (coeff e f) =
          monomial 0 (coeff e f) * (monomial ex 1) ^ a * (monomial ew 1) ^ b := by
        rw [monomial_pow, monomial_pow, monomial_mul, monomial_mul, h]; simp
      rw [this]
      exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hC _) (Subalgebra.pow_mem _ hx _))
        (Subalgebra.pow_mem _ hw _)
    · have : monomial e (coeff e f) =
          monomial 0 (coeff e f) * (monomial ex 1) ^ a * (monomial ew 1) ^ b * monomial ey 1 := by
        rw [monomial_pow, monomial_pow, monomial_mul, monomial_mul, monomial_mul, h]; simp
      rw [this]
      exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _
        (Subalgebra.mul_mem _ (hC _) (Subalgebra.pow_mem _ hx _)) (Subalgebra.pow_mem _ hw _)) hy
    · have : monomial e (coeff e f) =
          monomial 0 (coeff e f) * (monomial ex 1) ^ a * (monomial ew 1) ^ b * monomial ez 1 := by
        rw [monomial_pow, monomial_pow, monomial_mul, monomial_mul, monomial_mul, h]; simp
      rw [this]
      exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _
        (Subalgebra.mul_mem _ (hC _) (Subalgebra.pow_mem _ hx _)) (Subalgebra.pow_mem _ hw _)) hz

theorem p1_noetherian : IsNoetherianRing R0 := by
  have hfg : R0.FG := by
    rw [Subalgebra.fg_def]
    exact ⟨_, Set.toFinite _, p1_R0_eq_adjoin⟩
  have : Algebra.FiniteType ℚ R0 := (Subalgebra.fg_iff_finiteType R0).mp hfg
  exact Algebra.FiniteType.isNoetherianRing ℚ R0

theorem p1_noetherianR : IsNoetherianRing R :=
  IsLocalization.isNoetherianRing m0.primeCompl R p1_noetherian

/-- The cube of a nonzero exponent in `S` is divisible within `S` by `ex` or `ew`. -/
lemma p1_cube {e : Fin 2 →₀ ℕ} (hne : e ≠ 0) :
    ∃ e', InS e' ∧ (3 • e = ex + e' ∨ 3 • e = ew + e') := by
  by_cases h0 : e 0 = 0
  · have h1 : e 1 ≠ 0 := by
      intro h1; apply hne; ext i; fin_cases i <;> simp [h0, h1]
    refine ⟨3 • e - ew, ?_, Or.inr ?_⟩
    · unfold InS
      simp [ew]
      omega
    · ext i; fin_cases i <;> simp [ew]; omega
  · refine ⟨3 • e - ex, ?_, Or.inl ?_⟩
    · unfold InS
      simp [ex]
      omega
    · ext i; fin_cases i <;> simp [ex]; omega

lemma p1_mono_mem_radical {e : Fin 2 →₀ ℕ} (he : InS e) (hne : e ≠ 0) (c : ℚ) :
    (⟨monomial e c, monomial_mem_R0 he c⟩ : R0) ∈ (Ideal.span {x0, w0} : Ideal R0).radical := by
  obtain ⟨e', he', h | h⟩ := p1_cube hne
  · refine ⟨3, ?_⟩
    have : (⟨monomial e c, monomial_mem_R0 he c⟩ : R0) ^ 3 =
        x0 * ⟨monomial e' (c ^ 3), monomial_mem_R0 he' _⟩ := by
      apply Subtype.ext
      simp only [SubmonoidClass.coe_pow, Subalgebra.coe_mul, x0]
      rw [monomial_pow, monomial_mul, h, one_mul]
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  · refine ⟨3, ?_⟩
    have : (⟨monomial e c, monomial_mem_R0 he c⟩ : R0) ^ 3 =
        w0 * ⟨monomial e' (c ^ 3), monomial_mem_R0 he' _⟩ := by
      apply Subtype.ext
      simp only [SubmonoidClass.coe_pow, Subalgebra.coe_mul, w0]
      rw [monomial_pow, monomial_mul, h, one_mul]
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))

lemma p1_m0_le_radical : m0 ≤ (Ideal.span {x0, w0} : Ideal R0).radical := by
  intro f hf
  rw [mem_m0] at hf
  have hsum : f = ∑ e ∈ (f : P).support.attach,
      (⟨monomial e.1 (coeff e.1 (f : P)), monomial_mem_R0 (f.2 e.1 e.2) _⟩ : R0) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only
    rw [Finset.sum_attach (f : P).support (fun e => monomial e (coeff e (f : P))),
      support_sum_monomial_coeff]
  rw [hsum]
  refine Ideal.sum_mem _ (fun e _ => ?_)
  refine p1_mono_mem_radical (f.2 e.1 e.2) ?_ _
  intro h0
  have := e.2
  rw [mem_support_iff, h0, ← constantCoeff_eq] at this
  exact this hf

lemma p1_x0_mem : x0 ∈ m0 := by
  rw [mem_m0]; simp [x0, ex, constantCoeff_monomial]

lemma p1_w0_mem : w0 ∈ m0 := by
  rw [mem_m0]; simp [w0, ew, constantCoeff_monomial]

theorem p1_radical : I.radical = IsLocalRing.maximalIdeal R := by
  apply le_antisymm
  · rw [(IsLocalRing.maximalIdeal.isMaximal R).isPrime.radical_le_iff]
    unfold I
    rw [Ideal.span_le]
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R m0 x0).mpr p1_x0_mem
    · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R m0 w0).mpr p1_w0_mem
  · rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m0 R]
    have hI : Ideal.map (algebraMap R0 R) (Ideal.span {x0, w0}) = I := by
      rw [Ideal.map_span, Set.image_pair]; rfl
    calc Ideal.map (algebraMap R0 R) m0
        ≤ Ideal.map (algebraMap R0 R) (Ideal.span {x0, w0} : Ideal R0).radical :=
          Ideal.map_mono p1_m0_le_radical
      _ ≤ (Ideal.map (algebraMap R0 R) (Ideal.span {x0, w0})).radical := Ideal.map_radical_le _
      _ = I.radical := by rw [hI]

end

end W360

namespace W360

noncomputable section

open MvPolynomial RingTheory.Sequence

/-- Key divisibility lemma in `P`: if `t^3 f = s^3 g` with `f g` supported on `S`, then
`f = s^3 k` with `k` supported on `S`. -/
lemma p2_key (f g : P) (hf : f ∈ R0) (hg : g ∈ R0)
    (h : monomial ew (1 : ℚ) * f = monomial ex (1 : ℚ) * g) :
    ∃ k ∈ R0, f = monomial ex (1 : ℚ) * k := by
  have hmod : f.modMonomial ex = 0 := by
    ext u
    by_cases hu : ex ≤ u
    · rw [coeff_modMonomial_of_le _ hu, coeff_zero]
    · rw [coeff_modMonomial_of_not_le _ hu, coeff_zero]
      have h1 := congrArg (coeff (ew + u)) h
      rw [coeff_monomial_mul, coeff_monomial_mul', if_neg] at h1
      · simpa using h1
      · intro hle
        apply hu
        rw [Finsupp.le_def] at hle ⊢
        intro i
        have h0 := hle 0
        fin_cases i <;> simp [ex, ew] at h0 ⊢
        exact h0
  refine ⟨f.divMonomial ex, ?_, ?_⟩
  · intro m hm
    rw [mem_support_iff, coeff_divMonomial] at hm
    have h1 := hf (ex + m) (mem_support_iff.mpr hm)
    have h2 := congrArg (coeff (ew + (ex + m))) h
    rw [coeff_monomial_mul, show ew + (ex + m) = ex + (ew + m) by abel, coeff_monomial_mul,
      one_mul, one_mul] at h2
    have h3 : coeff (ew + m) g ≠ 0 := by rw [← h2]; exact hm
    have h4 := hg _ (mem_support_iff.mpr h3)
    unfold InS at h1 h4 ⊢
    simp [ex, ew] at h1 h4
    omega
  · have := divMonomial_add_modMonomial f ex
    rw [hmod, add_zero] at this
    exact this.symm

lemma p2_x0_ne : x0 ≠ 0 := by
  intro h
  have := congrArg (fun r : R0 => (r : P)) h
  simp [x0] at this

lemma p2_reg_x0 : IsSMulRegular R0 x0 := by
  intro a b hab
  exact mul_left_cancel₀ p2_x0_ne hab

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
lemma p2_reg_w0 : IsSMulRegular (QuotSMulTop x0 R0) w0 := by
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  intro m hm
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hm
  rw [Submodule.Quotient.mk_eq_zero]
  obtain ⟨g, -, hg⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hm
  have hP : monomial ew (1 : ℚ) * (f : P) = monomial ex (1 : ℚ) * (g : P) := by
    have := congrArg (fun r : R0 => (r : P)) hg
    simpa [x0, w0] using this.symm
  obtain ⟨k, hk, hfk⟩ := p2_key f g f.2 g.2 hP
  refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨⟨k, hk⟩, trivial, ?_⟩
  apply Subtype.ext
  simp [x0, hfk]

set_option synthInstance.maxHeartbeats 200000 in
lemma p2_weakly : IsWeaklyRegular R0 [x0, w0] := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
  exact ⟨p2_reg_x0, p2_reg_w0⟩

set_option synthInstance.maxHeartbeats 200000 in
lemma p2_regR : IsRegular R [xR, wR] := by
  have := p2_weakly.isRegular_of_isLocalization_of_mem R m0 (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [mem_m0]; simp [x0, ex, constantCoeff_monomial]
    · rw [mem_m0]; simp [w0, ew, constantCoeff_monomial])
  simpa using this

lemma p2_ofList : Ideal.ofList [xR, wR] = I := by
  unfold Ideal.ofList I
  congr 1
  ext r
  simp

lemma p2_dimI (hrad : I.radical = IsLocalRing.maximalIdeal R) : ringKrullDim (R ⧸ I) = 0 := by
  have hI : I ≠ ⊤ := by
    intro h
    rw [h, Ideal.radical_top] at hrad
    exact IsLocalRing.maximalIdeal.isMaximal R |>.ne_top hrad.symm
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have : Ring.KrullDimLE 0 (R ⧸ I) := Ring.krullDimLE_zero_iff.mpr fun J hJ => by
    apply Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := R)
    have hQ : (J.comap (algebraMap R (R ⧸ I))).IsPrime := hJ.comap _
    have hle : I ≤ J.comap (algebraMap R (R ⧸ I)) := by
      intro a ha
      rw [Ideal.mem_comap, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact J.zero_mem
    have h1 : IsLocalRing.maximalIdeal R ≤ J.comap (algebraMap R (R ⧸ I)) := by
      rw [← hrad]
      exact (hQ.radical_le_iff).mpr hle
    have h2 := IsLocalRing.le_maximalIdeal hQ.ne_top
    rw [le_antisymm h2 h1]
    exact IsLocalRing.maximalIdeal.isMaximal R
  exact ringKrullDimZero_iff_ringKrullDim_eq_zero.mp this

theorem p2_main [IsNoetherianRing R0] (hrad : I.radical = IsLocalRing.maximalIdeal R) :
    IsCohenMacaulayLocal R ∧ IsParameterIdeal I := by
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing m0.primeCompl R inferInstance
  have hreg := p2_regR
  have hI0 := p2_dimI hrad
  have hI : I ≠ ⊤ := by
    intro h
    rw [h, Ideal.radical_top] at hrad
    exact IsLocalRing.maximalIdeal.isMaximal R |>.ne_top hrad.symm
  have hdim : ringKrullDim R = 2 := by
    have := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular [xR, wR] hreg
    rw [p2_ofList, hI0] at this
    rw [← this]
    simp
  have hdepth : Module.depth R R = 2 := by
    apply le_antisymm
    · apply sSup_le
      rintro _ ⟨rs, hrs, rfl⟩
      have h1 := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular rs hrs
      have hne : Ideal.ofList rs ≠ ⊤ := by
        intro htop
        apply hrs.top_ne_smul
        rw [htop, Submodule.top_smul]
      have : Nontrivial (R ⧸ Ideal.ofList rs) := Ideal.Quotient.nontrivial_iff.mpr hne
      have h2 := ringKrullDim_nonneg_of_nontrivial (R := R ⧸ Ideal.ofList rs)
      rw [hdim] at h1
      generalize ringKrullDim (R ⧸ Ideal.ofList rs) = d at h1 h2
      induction d using WithBot.recBotCoe with
      | bot => exact absurd h2 (by simp)
      | coe d =>
        have h3' : ((d + (rs.length : ℕ∞) : ℕ∞) : WithBot ℕ∞) = ((2 : ℕ∞) : WithBot ℕ∞) := by
          push_cast
          exact h1
        have h3 : (d + (rs.length : ℕ∞) : ℕ∞) = 2 := WithBot.coe_inj.mp h3'
        calc (rs.length : ℕ∞) ≤ d + (rs.length : ℕ∞) := le_add_self
          _ = 2 := h3
    · apply le_sSup
      exact ⟨[xR, wR], hreg, by simp⟩
  have hspan : I.spanFinrank = 2 := by
    apply le_antisymm
    · unfold I
      refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans ?_
      exact (Set.ncard_insert_le _ _).trans (by simp)
    · have h := ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank I (by
        rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
        exact IsLocalRing.le_maximalIdeal hI)
      rw [hdim, hI0, zero_add] at h
      exact_mod_cast h
  refine ⟨?_, hrad, ?_⟩
  · unfold IsCohenMacaulayLocal
    rw [hdepth, hdim]
    rfl
  · rw [hspan, hdim]
    rfl

end

end W360

namespace W360

noncomputable section

open MvPolynomial

/-! Part 3: finiteness of the normalization of `R`. -/

lemma p3_finiteType : Algebra.FiniteType ℚ R0 :=
  (Subalgebra.fg_iff_finiteType R0).mp
    ((Subalgebra.fg_def).mpr ⟨_, Set.toFinite _, p1_R0_eq_adjoin⟩)

lemma p3_injective_R0_L : Function.Injective (algebraMap R0 (FractionRing R)) := by
  rw [IsScalarTower.algebraMap_eq R0 R (FractionRing R)]
  exact (IsFractionRing.injective R (FractionRing R)).comp
    (IsLocalization.injective R m0.primeCompl_le_nonZeroDivisors)

lemma p3_isFractionRing : IsFractionRing R0 (FractionRing R) := by
  have h := IsLocalization.localization_localization_isLocalization_of_has_all_units
    m0.primeCompl (nonZeroDivisors R) (FractionRing R) (S := R)
    (fun x hx => hx.mem_nonZeroDivisors)
  have he : (nonZeroDivisors R).comap (algebraMap R0 R) = nonZeroDivisors R0 := by
    ext x
    simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact (map_ne_zero_iff _ (IsLocalization.injective R m0.primeCompl_le_nonZeroDivisors))
  rw [he] at h
  exact h

theorem p3_finite [IsNoetherianRing R0] :
    Module.Finite R (integralClosure R (FractionRing R)) := by
  classical
  have : Algebra.FiniteType ℚ R0 := p3_finiteType
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing m0.primeCompl R inferInstance
  have : IsFractionRing R0 (FractionRing R) := p3_isFractionRing
  obtain ⟨n, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg ℚ R0
  let : Algebra (MvPolynomial (Fin n) ℚ) R0 := g.toRingHom.toAlgebra
  have : Module.Finite (MvPolynomial (Fin n) ℚ) R0 := hfin
  let : Algebra (MvPolynomial (Fin n) ℚ) R := ((algebraMap R0 R).comp g.toRingHom).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin n) ℚ) R0 R :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower (MvPolynomial (Fin n) ℚ) R (FractionRing R) := inferInstance
  have : IsScalarTower (MvPolynomial (Fin n) ℚ) R0 (FractionRing R) :=
    IsScalarTower.of_algebraMap_eq (fun a => by
      rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin n) ℚ) R (FractionRing R),
        IsScalarTower.algebraMap_apply R0 R (FractionRing R)]
      rfl)
  have : FaithfulSMul (MvPolynomial (Fin n) ℚ) R0 :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : FaithfulSMul (MvPolynomial (Fin n) ℚ) (FractionRing R) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (p3_injective_R0_L.comp hinj)
  let : Algebra (FractionRing (MvPolynomial (Fin n) ℚ)) (FractionRing R) :=
    FractionRing.liftAlgebra _ _
  have : IsScalarTower (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ))
      (FractionRing R) :=
    FractionRing.isScalarTower_liftAlgebra _ _
  have : Algebra.IsIntegral (MvPolynomial (Fin n) ℚ) R0 := inferInstance
  have : Algebra.IsAlgebraic (MvPolynomial (Fin n) ℚ) R0 := inferInstance
  have : IsLocalization (Algebra.algebraMapSubmonoid R0 (nonZeroDivisors (MvPolynomial (Fin n) ℚ)))
      (FractionRing R) := inferInstance
  have : FiniteDimensional (FractionRing (MvPolynomial (Fin n) ℚ)) (FractionRing R) :=
    Module.Finite.of_isLocalization (MvPolynomial (Fin n) ℚ) R0
      (nonZeroDivisors (MvPolynomial (Fin n) ℚ))
  have : Algebra.IsSeparable (FractionRing (MvPolynomial (Fin n) ℚ)) (FractionRing R) :=
    inferInstance
  have hC : Module.Finite (MvPolynomial (Fin n) ℚ)
      (integralClosure (MvPolynomial (Fin n) ℚ) (FractionRing R)) :=
    IsIntegralClosure.finite (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ))
      (FractionRing R) _
  obtain ⟨T, hT⟩ : (Subalgebra.toSubmodule
      (integralClosure (MvPolynomial (Fin n) ℚ) (FractionRing R))).FG :=
    Module.Finite.iff_fg.mp hC
  have hle : Subalgebra.toSubmodule (integralClosure R (FractionRing R)) ≤
      Submodule.span R (T : Set (FractionRing R)) := by
    intro x hx
    have hx' : IsIntegral R x := hx
    obtain ⟨⟨m, hm⟩, hmx⟩ :=
      IsIntegral.exists_multiple_integral_of_isLocalization m0.primeCompl x hx'
    have h2 : IsIntegral (MvPolynomial (Fin n) ℚ) ((⟨m, hm⟩ : m0.primeCompl) • x) :=
      isIntegral_trans _ hmx
    have h3 : ((⟨m, hm⟩ : m0.primeCompl) • x) ∈
        Submodule.span (MvPolynomial (Fin n) ℚ) (T : Set (FractionRing R)) := by
      rw [hT, Subalgebra.mem_toSubmodule]
      exact h2
    have h4 := Submodule.span_le_restrictScalars (MvPolynomial (Fin n) ℚ) R
      (T : Set (FractionRing R)) h3
    have h5 : ((⟨m, hm⟩ : m0.primeCompl) • x) = (algebraMap R0 R m) • x := by
      rw [Submonoid.smul_def, algebraMap_smul]
    obtain ⟨u, hu⟩ := IsLocalization.map_units R (⟨m, hm⟩ : m0.primeCompl)
    have h6 : x = ((u⁻¹ : Rˣ) : R) • ((u : R) • x) := by
      rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    rw [h6, hu]
    rw [h5] at h4
    exact Submodule.smul_mem _ _ h4
  have hfg : (Subalgebra.toSubmodule (integralClosure R (FractionRing R))).FG := by
    have : IsNoetherian R (Submodule.span R (T : Set (FractionRing R))) :=
      isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span T.finite_toSet)
    exact (isNoetherian_submodule.mp this) _ hle
  exact Module.Finite.iff_fg.mpr hfg

end

end W360

namespace W360

noncomputable section

open MvPolynomial

lemma p4_finsupp_eq_iff (a b : Fin 2 →₀ ℕ) : a = b ↔ a 0 = b 0 ∧ a 1 = b 1 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1

lemma p4_finsupp_le_iff (a b : Fin 2 →₀ ℕ) : a ≤ b ↔ a 0 ≤ b 0 ∧ a 1 ≤ b 1 := by
  rw [Finsupp.le_def, Fin.forall_fin_two]

lemma p4_coeff_eq_zero {p : P} (hp : p ∈ R0) {e : Fin 2 →₀ ℕ} (he : ¬ InS e) :
    coeff e p = 0 := by
  by_contra h
  exact he (hp e (mem_support_iff.mpr h))

lemma p4_coeff_mul_unique {p q : P} (hp : p ∈ R0) (hq : q ∈ R0) {u : Fin 2 →₀ ℕ}
    (hu0 : u ≠ 0) (hu : ∀ a b : Fin 2 →₀ ℕ, a + b = u → InS a → InS b → a = 0 ∨ b = 0) :
    coeff u (p * q) = coeff 0 p * coeff u q + coeff u p * coeff 0 q := by
  classical
  rw [coeff_mul]
  rw [Finset.sum_eq_add_of_mem ((0 : Fin 2 →₀ ℕ), u) (u, 0) (by simp) (by simp)
    (by simp [Prod.ext_iff, hu0, Ne.symm hu0])]
  intro c hc hne
  replace hc : c.1 + c.2 = u := Finset.HasAntidiagonal.mem_antidiagonal.mp hc
  by_cases ha : InS c.1
  · by_cases hb : InS c.2
    · exfalso
      rcases hu c.1 c.2 hc ha hb with h | h
      · apply hne.1
        rw [h, zero_add] at hc
        exact Prod.ext h hc
      · apply hne.2
        rw [h, add_zero] at hc
        exact Prod.ext hc h
    · rw [p4_coeff_eq_zero hq hb, mul_zero]
  · rw [p4_coeff_eq_zero hp ha, zero_mul]

lemma p4_ey_val0 : ey 0 = 8 := by simp [ey]
lemma p4_ey_val1 : ey 1 = 4 := by simp [ey]
lemma p4_ez_val0 : ez 0 = 4 := by simp [ez]
lemma p4_ez_val1 : ez 1 = 8 := by simp [ez]
lemma p4_ex_val0 : ex 0 = 3 := by simp [ex]
lemma p4_ex_val1 : ex 1 = 0 := by simp [ex]
lemma p4_ew_val0 : ew 0 = 0 := by simp [ew]
lemma p4_ew_val1 : ew 1 = 3 := by simp [ew]

lemma p4_unique_ey : ∀ a b : Fin 2 →₀ ℕ, a + b = ey → InS a → InS b → a = 0 ∨ b = 0 := by
  intro a b hab ha hb
  rw [p4_finsupp_eq_iff] at hab
  simp only [Finsupp.coe_add, Pi.add_apply, p4_ey_val0, p4_ey_val1] at hab
  rw [p4_finsupp_eq_iff, p4_finsupp_eq_iff]
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  unfold InS at ha hb
  omega

lemma p4_unique_ez : ∀ a b : Fin 2 →₀ ℕ, a + b = ez → InS a → InS b → a = 0 ∨ b = 0 := by
  intro a b hab ha hb
  rw [p4_finsupp_eq_iff] at hab
  simp only [Finsupp.coe_add, Pi.add_apply, p4_ez_val0, p4_ez_val1] at hab
  rw [p4_finsupp_eq_iff, p4_finsupp_eq_iff]
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  unfold InS at ha hb
  omega

lemma p4_ey_ne_zero : ey ≠ 0 := by
  rw [Ne, p4_finsupp_eq_iff]
  simp [p4_ey_val0]

lemma p4_ez_ne_zero : ez ≠ 0 := by
  rw [Ne, p4_finsupp_eq_iff]
  simp [p4_ez_val0]

/-- exponent of `x^2 w`. -/
def p4_dA : Fin 2 →₀ ℕ := Finsupp.single 0 6 + Finsupp.single 1 3
/-- exponent of `x w^2`. -/
def p4_dB : Fin 2 →₀ ℕ := Finsupp.single 0 3 + Finsupp.single 1 6

lemma p4_dA_val0 : p4_dA 0 = 6 := by simp [p4_dA]
lemma p4_dA_val1 : p4_dA 1 = 3 := by simp [p4_dA]
lemma p4_dB_val0 : p4_dB 0 = 3 := by simp [p4_dB]
lemma p4_dB_val1 : p4_dB 1 = 6 := by simp [p4_dB]

lemma p4_inS_dA : InS p4_dA := by simp [InS, p4_dA]
lemma p4_inS_dB : InS p4_dB := by simp [InS, p4_dB]

def p4_DA : R0 := ⟨monomial p4_dA 1, monomial_mem_R0 p4_inS_dA 1⟩
def p4_DB : R0 := ⟨monomial p4_dB 1, monomial_mem_R0 p4_inS_dB 1⟩

lemma p4_y_cube : y0 ^ 3 = p4_DA ^ 4 := by
  apply Subtype.ext
  simp only [SubmonoidClass.coe_pow, y0, p4_DA, monomial_pow, one_pow]
  have he : 3 • ey = 4 • p4_dA := by
    rw [p4_finsupp_eq_iff]
    simp [p4_ey_val0, p4_ey_val1, p4_dA_val0, p4_dA_val1]
  rw [he]

lemma p4_z_cube : z0 ^ 3 = p4_DB ^ 4 := by
  apply Subtype.ext
  simp only [SubmonoidClass.coe_pow, z0, p4_DB, monomial_pow, one_pow]
  have he : 3 • ez = 4 • p4_dB := by
    rw [p4_finsupp_eq_iff]
    simp [p4_ez_val0, p4_ez_val1, p4_dB_val0, p4_dB_val1]
  rw [he]

lemma p4_DA_ne_zero : p4_DA ≠ 0 := by
  intro h
  have := congrArg Subtype.val h
  simp [p4_DA] at this

lemma p4_DB_ne_zero : p4_DB ≠ 0 := by
  intro h
  have := congrArg Subtype.val h
  simp [p4_DB] at this

lemma p4_comb_nat (a b : ℕ)
    (hS : (a % 3 = 0 ∧ b % 3 = 0) ∨ (a % 3 = 2 ∧ b % 3 = 1 ∧ 8 ≤ a ∧ 4 ≤ b) ∨
      (a % 3 = 1 ∧ b % 3 = 2 ∧ 4 ≤ a ∧ 8 ≤ b))
    (h0 : ¬ (a = 0 ∧ b = 0)) (hy : ¬ (a = 8 ∧ b = 4)) (hz : ¬ (a = 4 ∧ b = 8))
    (hn : ¬ ((3 ≤ a ∧ 0 ≤ b) ∧ (((a - 3) % 3 = 0 ∧ b % 3 = 0) ∨
      ((a - 3) % 3 = 2 ∧ b % 3 = 1 ∧ 8 ≤ a - 3 ∧ 4 ≤ b) ∨
      ((a - 3) % 3 = 1 ∧ b % 3 = 2 ∧ 4 ≤ a - 3 ∧ 8 ≤ b)))) :
    (0 ≤ a ∧ 3 ≤ b) ∧ ((a % 3 = 0 ∧ (b - 3) % 3 = 0) ∨
      (a % 3 = 2 ∧ (b - 3) % 3 = 1 ∧ 8 ≤ a ∧ 4 ≤ b - 3) ∨
      (a % 3 = 1 ∧ (b - 3) % 3 = 2 ∧ 4 ≤ a ∧ 8 ≤ b - 3)) := by
  rcases hS with ⟨s1, s2⟩ | ⟨s1, s2, s3, s4⟩ | ⟨s1, s2, s3, s4⟩
  · have ha : ¬ 3 ≤ a := fun h => hn ⟨⟨h, Nat.zero_le _⟩, Or.inl ⟨by omega, s2⟩⟩
    clear hn hy hz
    exact ⟨⟨Nat.zero_le _, by omega⟩, Or.inl ⟨s1, by omega⟩⟩
  · have ha : ¬ 11 ≤ a := fun h =>
      hn ⟨⟨by omega, Nat.zero_le _⟩, Or.inr (Or.inl ⟨by omega, s2, by omega, s4⟩)⟩
    clear hn h0 hz
    have hb : 7 ≤ b := by omega
    exact ⟨⟨Nat.zero_le _, by omega⟩, Or.inr (Or.inl ⟨s1, by omega, s3, by omega⟩)⟩
  · by_cases hb : 11 ≤ b
    · exact ⟨⟨Nat.zero_le _, by omega⟩, Or.inr (Or.inr ⟨s1, by omega, s3, by omega⟩)⟩
    · exfalso
      have ha : 7 ≤ a := by clear hn h0 hy; omega
      exact hn ⟨⟨by omega, Nat.zero_le _⟩, Or.inr (Or.inr ⟨by omega, s2, by omega, s4⟩)⟩

/-- combinatorial splitting of `S` minus `{0, ey, ez}`. -/
lemma p4_comb (e : Fin 2 →₀ ℕ) (hS : InS e) (h0 : e ≠ 0) (hy : e ≠ ey) (hz : e ≠ ez)
    (hn : ¬ (ex ≤ e ∧ InS (e - ex))) : ew ≤ e ∧ InS (e - ew) := by
  rw [Ne, p4_finsupp_eq_iff, p4_ey_val0, p4_ey_val1] at hy
  rw [Ne, p4_finsupp_eq_iff, p4_ez_val0, p4_ez_val1] at hz
  rw [Ne, p4_finsupp_eq_iff, Finsupp.coe_zero, Pi.zero_apply, Pi.zero_apply] at h0
  rw [p4_finsupp_le_iff, p4_ex_val0, p4_ex_val1] at hn
  rw [p4_finsupp_le_iff, p4_ew_val0, p4_ew_val1]
  unfold InS at hS hn ⊢
  have k0 : (e - ex) 0 = e 0 - 3 := by simp [ex]
  have k1 : (e - ex) 1 = e 1 := by simp [ex]
  have k2 : (e - ew) 0 = e 0 := by simp [ew]
  have k3 : (e - ew) 1 = e 1 - 3 := by simp [ew]
  rw [k0, k1] at hn
  rw [k2, k3]
  exact p4_comb_nat (e 0) (e 1) hS h0 hy hz hn

lemma p4_split (f : P) (hf : f ∈ R0) (h0 : coeff 0 f = 0) (hy : coeff ey f = 0)
    (hz : coeff ez f = 0) :
    ∃ h1 ∈ R0, ∃ h2 ∈ R0, f = monomial ex 1 * h1 + monomial ew 1 * h2 := by
  classical
  refine ⟨∑ e ∈ f.support with (ex ≤ e ∧ InS (e - ex)), monomial (e - ex) (coeff e f), ?_,
    ∑ e ∈ f.support with ¬ (ex ≤ e ∧ InS (e - ex)), monomial (e - ew) (coeff e f), ?_, ?_⟩
  · refine sum_mem (fun e he => monomial_mem_R0 ?_ _)
    exact (Finset.mem_filter.1 he).2.2
  · refine sum_mem (fun e he => monomial_mem_R0 ?_ _)
    have he' := Finset.mem_filter.1 he
    have hsup := he'.1
    refine (p4_comb e (hf e hsup) ?_ ?_ ?_ he'.2).2
    · rintro rfl
      exact (mem_support_iff.1 hsup) h0
    · rintro rfl
      exact (mem_support_iff.1 hsup) hy
    · rintro rfl
      exact (mem_support_iff.1 hsup) hz
  · rw [Finset.mul_sum, Finset.mul_sum]
    conv_lhs => rw [f.as_sum, ← Finset.sum_filter_add_sum_filter_not f.support
      (fun e => ex ≤ e ∧ InS (e - ex))]
    congr 1
    · refine Finset.sum_congr rfl (fun e he => ?_)
      rw [monomial_mul, one_mul, add_tsub_cancel_of_le (Finset.mem_filter.1 he).2.1]
    · refine Finset.sum_congr rfl (fun e he => ?_)
      have he' := Finset.mem_filter.1 he
      have hsup := he'.1
      have hle : ew ≤ e := by
        refine (p4_comb e (hf e hsup) ?_ ?_ ?_ he'.2).1
        · rintro rfl
          exact (mem_support_iff.1 hsup) h0
        · rintro rfl
          exact (mem_support_iff.1 hsup) hy
        · rintro rfl
          exact (mem_support_iff.1 hsup) hz
      rw [monomial_mul, one_mul, add_tsub_cancel_of_le hle]

lemma p4_cc (p : P) : coeff 0 p = constantCoeff p := by
  rw [constantCoeff_eq]

lemma p4_coeffs {u d : Fin 2 →₀ ℕ} (hu0 : u ≠ 0)
    (huu : ∀ a b : Fin 2 →₀ ℕ, a + b = u → InS a → InS b → a = 0 ∨ b = 0)
    (hd1 : d ≤ u) (hn1 : ¬ InS (u - d)) (hd2 : d ≤ u + u) (hn2 : ¬ InS (u + u - d))
    {f f1 g g1 : P} (hf : f ∈ R0) (hf1 : f1 ∈ R0) (hg : g ∈ R0) (hg1 : g1 ∈ R0)
    (hg1c : coeff 0 g1 ≠ 0) (E : f1 * g * monomial d 1 = f * g1 * monomial u 1) :
    coeff 0 f = 0 ∧ coeff u f = 0 := by
  have h00 : coeff 0 (f * g1) = coeff 0 f * coeff 0 g1 := by
    simp only [p4_cc, map_mul]
  have hA := congrArg (coeff u) E
  have hB := congrArg (coeff (u + u)) E
  have hle : u ≤ u + u := le_add_self
  rw [coeff_mul_monomial', coeff_mul_monomial', if_pos hd1, if_pos le_rfl, tsub_self, mul_one,
    mul_one, p4_coeff_eq_zero (mul_mem hf1 hg) hn1, h00] at hA
  have hc0 : coeff 0 f = 0 := by
    rcases mul_eq_zero.mp hA.symm with h | h
    · exact h
    · exact absurd h hg1c
  refine ⟨hc0, ?_⟩
  rw [coeff_mul_monomial', coeff_mul_monomial', if_pos hd2, if_pos hle, add_tsub_cancel_right,
    mul_one, mul_one, p4_coeff_eq_zero (mul_mem hf1 hg) hn2,
    p4_coeff_mul_unique hf hg1 hu0 huu, hc0, zero_mul, zero_add] at hB
  rcases mul_eq_zero.mp hB.symm with h | h
  · exact h
  · exact absurd h hg1c

lemma p4_le1 : p4_dA ≤ ey := by
  rw [p4_finsupp_le_iff, p4_dA_val0, p4_dA_val1, p4_ey_val0, p4_ey_val1]
  omega

lemma p4_le2 : p4_dA ≤ ey + ey := by
  rw [p4_finsupp_le_iff, p4_dA_val0, p4_dA_val1, Finsupp.add_apply, Finsupp.add_apply,
    p4_ey_val0, p4_ey_val1]
  omega

lemma p4_le3 : p4_dB ≤ ez := by
  rw [p4_finsupp_le_iff, p4_dB_val0, p4_dB_val1, p4_ez_val0, p4_ez_val1]
  omega

lemma p4_le4 : p4_dB ≤ ez + ez := by
  rw [p4_finsupp_le_iff, p4_dB_val0, p4_dB_val1, Finsupp.add_apply, Finsupp.add_apply,
    p4_ez_val0, p4_ez_val1]
  omega

lemma p4_n1 : ¬ InS (ey - p4_dA) := by
  unfold InS
  rw [Finsupp.tsub_apply, Finsupp.tsub_apply, p4_dA_val0, p4_dA_val1, p4_ey_val0, p4_ey_val1]
  omega

lemma p4_n2 : ¬ InS (ey + ey - p4_dA) := by
  unfold InS
  rw [Finsupp.tsub_apply, Finsupp.tsub_apply, p4_dA_val0, p4_dA_val1, Finsupp.add_apply,
    Finsupp.add_apply, p4_ey_val0, p4_ey_val1]
  omega

lemma p4_n3 : ¬ InS (ez - p4_dB) := by
  unfold InS
  rw [Finsupp.tsub_apply, Finsupp.tsub_apply, p4_dB_val0, p4_dB_val1, p4_ez_val0, p4_ez_val1]
  omega

lemma p4_n4 : ¬ InS (ez + ez - p4_dB) := by
  unfold InS
  rw [Finsupp.tsub_apply, Finsupp.tsub_apply, p4_dB_val0, p4_dB_val1, Finsupp.add_apply,
    Finsupp.add_apply, p4_ez_val0, p4_ez_val1]
  omega

lemma p4_inj : Function.Injective
    (fun x : R0 => algebraMap R (FractionRing R) (algebraMap R0 R x)) :=
  (IsFractionRing.injective R (FractionRing R)).comp
    (IsLocalization.injective (M := m0.primeCompl) R m0.primeCompl_le_nonZeroDivisors)

lemma p4_cond_eq (r : R) (hr : r ∈ integralClosureConductor R) (Y D : R0) (hD : D ≠ 0)
    (hYD : Y ^ 3 = D ^ 4) (f g : R0) (hfg : r * algebraMap R0 R g = algebraMap R0 R f) :
    ∃ f' g' : R0, g' ∉ m0 ∧ f' * g * D = f * g' * Y := by
  have hDL : algebraMap R (FractionRing R) (algebraMap R0 R D) ≠ 0 := by
    intro h
    apply hD
    apply p4_inj
    simp only [map_zero]
    exact h
  set θ : FractionRing R := algebraMap R (FractionRing R) (algebraMap R0 R Y) /
    algebraMap R (FractionRing R) (algebraMap R0 R D) with hθ
  have hθ3 : θ ^ 3 = algebraMap R (FractionRing R) (algebraMap R0 R D) := by
    rw [hθ, div_pow, ← map_pow, ← map_pow, hYD, map_pow, map_pow]
    field_simp
  have hint : IsIntegral R θ := by
    refine IsIntegral.of_pow (n := 3) (by norm_num) ?_
    rw [hθ3]
    exact isIntegral_algebraMap
  obtain ⟨y1, hy1⟩ := hr ⟨θ, hint⟩
  have hy1' : algebraMap R (FractionRing R) y1 = algebraMap R (FractionRing R) r * θ := by
    have := congrArg Subtype.val hy1
    simpa [Algebra.smul_def] using this
  obtain ⟨⟨f', g'⟩, hfg'⟩ := IsLocalization.surj m0.primeCompl y1
  refine ⟨f', g', g'.2, ?_⟩
  apply p4_inj
  have e1 := congrArg (algebraMap R (FractionRing R)) hfg
  have e2 := congrArg (algebraMap R (FractionRing R)) hfg'
  simp only [map_mul] at e1 e2 ⊢
  rw [← e1, ← e2, hy1', hθ]
  field_simp

theorem p4_conductor : integralClosureConductor R ⊆ (I : Set R) := by
  intro r hr
  obtain ⟨⟨f, g⟩, hfg⟩ := IsLocalization.surj m0.primeCompl r
  obtain ⟨f1, g1, hg1, e1⟩ := p4_cond_eq r hr y0 p4_DA p4_DA_ne_zero p4_y_cube f g hfg
  obtain ⟨f2, g2, hg2, e2⟩ := p4_cond_eq r hr z0 p4_DB p4_DB_ne_zero p4_z_cube f g hfg
  have E1 : (f1 : P) * ((g : R0) : P) * monomial p4_dA 1 = (f : P) * (g1 : P) * monomial ey 1 :=
    congrArg Subtype.val e1
  have E2 : (f2 : P) * ((g : R0) : P) * monomial p4_dB 1 = (f : P) * (g2 : P) * monomial ez 1 :=
    congrArg Subtype.val e2
  have hg1c : coeff 0 (g1 : P) ≠ 0 := by
    rw [p4_cc]
    exact hg1
  have hg2c : coeff 0 (g2 : P) ≠ 0 := by
    rw [p4_cc]
    exact hg2
  obtain ⟨hc0, hcy⟩ := p4_coeffs p4_ey_ne_zero p4_unique_ey p4_le1 p4_n1 p4_le2 p4_n2
    f.2 f1.2 (g : R0).2 g1.2 hg1c E1
  obtain ⟨-, hcz⟩ := p4_coeffs p4_ez_ne_zero p4_unique_ez p4_le3 p4_n3 p4_le4 p4_n4
    f.2 f2.2 (g : R0).2 g2.2 hg2c E2
  obtain ⟨h1, hh1, h2, hh2, hsplit⟩ := p4_split (f : P) f.2 hc0 hcy hcz
  have hf : f = x0 * ⟨h1, hh1⟩ + w0 * ⟨h2, hh2⟩ := Subtype.ext hsplit
  have hmem : algebraMap R0 R f ∈ I := by
    rw [hf, map_add, map_mul, map_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  rw [← hfg] at hmem
  exact (Ideal.mul_unit_mem_iff_mem I (IsLocalization.map_units R g)).mp hmem

end

end W360


/-! ## Part 5: the completion of `R` is reduced -/

namespace W360

noncomputable section

open MvPolynomial

/-- Order (lowest total degree) of a polynomial, viewed as a power series. -/
def p5_ord (p : P) : ℕ∞ := (p : MvPowerSeries (Fin 2) ℚ).order

lemma p5_ord_mul (p q : P) : p5_ord (p * q) = p5_ord p + p5_ord q := by
  unfold p5_ord
  rw [MvPolynomial.coe_mul, MvPowerSeries.order_mul]

lemma p5_ord_eq_zero (p : P) (hp : constantCoeff p ≠ 0) : p5_ord p = 0 := by
  unfold p5_ord
  rw [← nonpos_iff_eq_zero]
  have h := MvPowerSeries.order_le (f := (p : MvPowerSeries (Fin 2) ℚ)) (d := 0)
    (by rw [MvPolynomial.coeff_coe]; exact hp)
  simpa using h

lemma p5_ord_pow (p : P) (k : ℕ) : p5_ord (p ^ k) = (k : ℕ∞) * p5_ord p := by
  induction k with
  | zero => rw [pow_zero, p5_ord_eq_zero 1 (by simp)]; simp
  | succ k ih => rw [pow_succ, p5_ord_mul, ih]; push_cast; ring

lemma p5_ord_add (p q : P) : min (p5_ord p) (p5_ord q) ≤ p5_ord (p + q) := by
  unfold p5_ord
  rw [MvPolynomial.coe_add]
  exact MvPowerSeries.min_order_le_add

lemma p5_ord_le (p : P) (e : Fin 2 →₀ ℕ) (he : coeff e p ≠ 0) :
    p5_ord p ≤ ((e 0 + e 1 : ℕ) : ℕ∞) := by
  unfold p5_ord
  have h := MvPowerSeries.order_le (f := (p : MvPowerSeries (Fin 2) ℚ)) (d := e)
    (by rwa [MvPolynomial.coeff_coe])
  rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h

lemma p5_le_ord (p : P) (D : ℕ) (h : ∀ e ∈ p.support, D ≤ e 0 + e 1) :
    (D : ℕ∞) ≤ p5_ord p := by
  unfold p5_ord
  apply MvPowerSeries.nat_le_order
  intro d hd
  rw [MvPolynomial.coeff_coe]
  by_contra hne
  have := h d (MvPolynomial.mem_support_iff.mpr hne)
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hd
  omega

lemma p5_inS_deg (e : Fin 2 →₀ ℕ) (he : InS e) (h0 : e ≠ 0) : 3 ≤ e 0 + e 1 := by
  have : e 0 ≠ 0 ∨ e 1 ≠ 0 := by
    by_contra hc
    simp only [ne_eq, not_or, not_not] at hc
    apply h0
    ext i
    fin_cases i
    · simpa using hc.1
    · simpa using hc.2
  unfold InS at he
  omega

lemma p5_m0_ord (p : R0) (hp : p ∈ m0) : (3 : ℕ∞) ≤ p5_ord (p : P) := by
  have := p5_le_ord (p : P) 3 (fun e he => by
    apply p5_inS_deg e (mem_R0.1 p.2 e he)
    rintro rfl
    rw [mem_m0] at hp
    rw [MvPolynomial.mem_support_iff] at he
    exact he hp)
  exact_mod_cast this

lemma p5_pow_ord (N : ℕ) : ∀ p ∈ m0 ^ N, ((3 * N : ℕ) : ℕ∞) ≤ p5_ord (p : P) := by
  induction N with
  | zero => intro p _; simp
  | succ N ih =>
    intro p hp
    rw [pow_succ'] at hp
    refine Submodule.mul_induction_on hp ?_ ?_
    · intro a ha b hb
      rw [MulMemClass.coe_mul, p5_ord_mul]
      have h1 := p5_m0_ord a ha
      have h2 := ih b hb
      calc ((3 * (N + 1) : ℕ) : ℕ∞) = 3 + ((3 * N : ℕ) : ℕ∞) := by push_cast; ring
        _ ≤ _ := add_le_add h1 h2
    · intro x y hx hy
      rw [AddMemClass.coe_add]
      exact le_trans (le_min hx hy) (p5_ord_add _ _)

lemma p5_x0_mem : x0 ∈ m0 := by
  rw [mem_m0]
  show constantCoeff (monomial ex (1 : ℚ)) = 0
  simp [ex, constantCoeff_monomial]

lemma p5_w0_mem : w0 ∈ m0 := by
  rw [mem_m0]
  show constantCoeff (monomial ew (1 : ℚ)) = 0
  simp [ew, constantCoeff_monomial]

lemma p5_split_nat (u v : ℕ)
    (he : (u % 3 = 0 ∧ v % 3 = 0) ∨ (u % 3 = 2 ∧ v % 3 = 1 ∧ 8 ≤ u ∧ 4 ≤ v) ∨
      (u % 3 = 1 ∧ v % 3 = 2 ∧ 4 ≤ u ∧ 8 ≤ v)) (h : 15 ≤ u + v) :
    (3 ≤ u ∧ (((u - 3) % 3 = 0 ∧ v % 3 = 0) ∨
      ((u - 3) % 3 = 2 ∧ v % 3 = 1 ∧ 8 ≤ u - 3 ∧ 4 ≤ v) ∨
      ((u - 3) % 3 = 1 ∧ v % 3 = 2 ∧ 4 ≤ u - 3 ∧ 8 ≤ v))) ∨
    (3 ≤ v ∧ ((u % 3 = 0 ∧ (v - 3) % 3 = 0) ∨
      (u % 3 = 2 ∧ (v - 3) % 3 = 1 ∧ 8 ≤ u ∧ 4 ≤ v - 3) ∨
      (u % 3 = 1 ∧ (v - 3) % 3 = 2 ∧ 4 ≤ u ∧ 8 ≤ v - 3))) := by
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · by_cases hu : 3 ≤ u
    · exact Or.inl ⟨hu, Or.inl ⟨by omega, h2⟩⟩
    · exact Or.inr ⟨by omega, Or.inl ⟨h1, by omega⟩⟩
  · by_cases hu : 11 ≤ u
    · exact Or.inl ⟨by omega, Or.inr (Or.inl ⟨by omega, h2, by omega, h4⟩)⟩
    · exact Or.inr ⟨by omega, Or.inr (Or.inl ⟨h1, by omega, h3, by omega⟩)⟩
  · by_cases hu : 7 ≤ u
    · exact Or.inl ⟨by omega, Or.inr (Or.inr ⟨by omega, h2, by omega, h4⟩)⟩
    · exact Or.inr ⟨by omega, Or.inr (Or.inr ⟨h1, by omega, h3, by omega⟩)⟩

lemma p5_split (e : Fin 2 →₀ ℕ) (he : InS e) (h : 15 ≤ e 0 + e 1) :
    ∃ e', InS e' ∧ e' 0 + e' 1 + 3 = e 0 + e 1 ∧ (e = ex + e' ∨ e = ew + e') := by
  have k0 : (e - ex) 0 = e 0 - 3 := by simp [ex]
  have k1 : (e - ex) 1 = e 1 := by simp [ex]
  have l0 : (e - ew) 0 = e 0 := by simp [ew]
  have l1 : (e - ew) 1 = e 1 - 3 := by simp [ew]
  rcases p5_split_nat (e 0) (e 1) he h with ⟨hu, hS⟩ | ⟨hv, hS⟩
  · refine ⟨e - ex, ?_, ?_, Or.inl ?_⟩
    · unfold InS
      rw [k0, k1]
      exact hS
    · rw [k0, k1]
      omega
    · ext i
      fin_cases i
      · simp [ex]; omega
      · simp [ex]
  · refine ⟨e - ew, ?_, ?_, Or.inr ?_⟩
    · unfold InS
      rw [l0, l1]
      exact hS
    · rw [l0, l1]
      omega
    · ext i
      fin_cases i
      · simp [ew]
      · simp [ew]; omega

lemma p5_mono_mem (n : ℕ) : ∀ (e : Fin 2 →₀ ℕ) (he : InS e) (c : ℚ), 15 * n ≤ e 0 + e 1 →
    (⟨monomial e c, monomial_mem_R0 he c⟩ : R0) ∈ m0 ^ n := by
  induction n with
  | zero => intros; simp
  | succ n ih =>
    intro e he c hdeg
    obtain ⟨e', he', hd', hcase⟩ := p5_split e he (by omega)
    rw [pow_succ']
    rcases hcase with h | h
    · have : (⟨monomial e c, monomial_mem_R0 he c⟩ : R0) =
          x0 * ⟨monomial e' c, monomial_mem_R0 he' c⟩ := by
        apply Subtype.ext
        show monomial e c = monomial ex 1 * monomial e' c
        rw [monomial_mul, one_mul, ← h]
      rw [this]
      exact Ideal.mul_mem_mul p5_x0_mem (ih e' he' c (by omega))
    · have : (⟨monomial e c, monomial_mem_R0 he c⟩ : R0) =
          w0 * ⟨monomial e' c, monomial_mem_R0 he' c⟩ := by
        apply Subtype.ext
        show monomial e c = monomial ew 1 * monomial e' c
        rw [monomial_mul, one_mul, ← h]
      rw [this]
      exact Ideal.mul_mem_mul p5_w0_mem (ih e' he' c (by omega))

lemma p5_poly_mem (n : ℕ) (a : R0) (h : ∀ e ∈ (a : P).support, 15 * n ≤ e 0 + e 1) :
    a ∈ m0 ^ n := by
  classical
  let g : (Fin 2 →₀ ℕ) → R0 := fun e =>
    if he : InS e then ⟨monomial e (coeff e (a : P)), monomial_mem_R0 he _⟩ else 0
  have hg : ∀ e (he : e ∈ (a : P).support),
      g e = ⟨monomial e (coeff e (a : P)), monomial_mem_R0 (mem_R0.1 a.2 e he) _⟩ := by
    intro e he
    simp only [g, dif_pos (mem_R0.1 a.2 e he)]
  have hsum : a = ∑ e ∈ (a : P).support, g e := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    conv_lhs => rw [(a : P).as_sum]
    apply Finset.sum_congr rfl
    intro e he
    rw [hg e he]
  rw [hsum]
  apply Ideal.sum_mem
  intro e he
  rw [hg e he]
  exact p5_mono_mem n e (mem_R0.1 a.2 e he) _ (h e he)

lemma p5_key (K n : ℕ) (hK : 0 < K) (r : R)
    (hr : r ^ K ∈ (IsLocalRing.maximalIdeal R) ^ (5 * K * n)) :
    r ∈ (IsLocalRing.maximalIdeal R) ^ n := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m0 R, ← Ideal.map_pow] at hr ⊢
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective m0.primeCompl r
  dsimp only at hr ⊢
  obtain ⟨⟨⟨c, hc⟩, d⟩, hcd⟩ := (IsLocalization.mem_map_algebraMap_iff m0.primeCompl R).1 hr
  simp only at hcd
  have key : a ^ K * (d : R0) = c * (b : R0) ^ K := by
    apply IsLocalization.injective R (Ideal.primeCompl_le_nonZeroDivisors m0)
    rw [map_mul, map_mul, map_pow, map_pow, ← hcd, ← IsLocalization.mk'_spec R a b]
    ring
  have hb : constantCoeff ((b : R0) : P) ≠ 0 := fun h => b.2 (mem_m0.2 h)
  have hd : constantCoeff ((d : R0) : P) ≠ 0 := fun h => d.2 (mem_m0.2 h)
  have hcN := p5_pow_ord _ c hc
  have e1 : p5_ord ((a : P) ^ K * (d : P)) = p5_ord ((c : P) * (b : P) ^ K) := by
    congr 1
    exact_mod_cast congrArg Subtype.val key
  rw [p5_ord_mul, p5_ord_mul, p5_ord_pow, p5_ord_pow, p5_ord_eq_zero _ hb,
    p5_ord_eq_zero _ hd] at e1
  simp only [mul_zero, add_zero] at e1
  have h2 : ((3 * (5 * K * n) : ℕ) : ℕ∞) ≤ (K : ℕ∞) * p5_ord (a : P) := e1 ▸ hcN
  have hA : ((15 * n : ℕ) : ℕ∞) ≤ p5_ord (a : P) := by
    generalize p5_ord (a : P) = o at h2 ⊢
    induction o using ENat.recTopCoe with
    | top => exact le_top
    | coe j =>
      norm_cast at h2 ⊢
      exact Nat.le_of_mul_le_mul_left (by linarith [h2] : K * (15 * n) ≤ K * j) hK
  have ha : a ∈ m0 ^ n := p5_poly_mem n a (fun e he => by
    have := le_trans hA (p5_ord_le _ e (MvPolynomial.mem_support_iff.1 he))
    exact_mod_cast this)
  rw [IsLocalization.mk'_eq_mul_mk'_one]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha)

theorem p5_reduced : IsReduced (AdicCompletion (IsLocalRing.maximalIdeal R) R) := by
  constructor
  rintro f ⟨k, hk⟩
  have hk1 : f ^ (k + 1) = 0 := by rw [pow_succ, hk, zero_mul]
  apply AdicCompletion.ext
  intro n
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (f.val (5 * (k + 1) * n))
  have h1 : (f.val (5 * (k + 1) * n)) ^ (k + 1) = 0 :=
    congrArg (fun g => g.val (5 * (k + 1) * n)) hk1
  rw [← hr, ← map_pow, Ideal.Quotient.eq_zero_iff_mem] at h1
  have h2 : r ^ (k + 1) ∈ (IsLocalRing.maximalIdeal R) ^ (5 * (k + 1) * n) := by
    simpa [smul_eq_mul, Ideal.mul_top] using h1
  have h3 := p5_key (k + 1) n (Nat.succ_pos k) r h2
  have hle : n ≤ 5 * (k + 1) * n := by nlinarith
  rw [← f.property hle, ← hr]
  show Ideal.Quotient.mk _ r = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  simpa [smul_eq_mul, Ideal.mul_top] using h3

end

end W360


theorem OMA.solution : type_of% @OMA.S_mo_360728.main := by
  haveI : IsNoetherianRing W360.R0 := W360.p1_noetherian
  haveI : IsDomain W360.R := W360.p1_isDomain
  haveI : IsLocalRing W360.R := W360.p1_isLocal
  haveI : IsNoetherianRing W360.R := W360.p1_noetherianR
  obtain ⟨hcm, hpar⟩ := W360.p2_main W360.p1_radical
  exact ⟨W360.R, inferInstance, inferInstance, inferInstance, inferInstance, hcm,
    W360.p5_reduced, W360.p3_finite, W360.I, hpar, W360.p4_conductor⟩
