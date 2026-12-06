import OMAStatements.S_mo_212537

noncomputable section

open OMA.S_mo_212537

namespace Disproof_mo_212537

open scoped Classical

/-! ### Section 1: Universal catenarity of Q -/

/-- Helper: inserting an element comparable with every element of a chain gives a chain. -/
lemma isChain_insert_of_comparable {α : Type*} [PartialOrder α] {a : α} {c : Set α}
    (hc : IsChain (· ≤ ·) c) (hcomp : ∀ y ∈ c, a ≤ y ∨ y ≤ a) :
    IsChain (· ≤ ·) (insert a c) := by
  intro x hx y hy hne
  rcases Set.mem_insert_iff.mp hx with rfl | hxc <;>
    rcases Set.mem_insert_iff.mp hy with rfl | hyc
  · exact absurd rfl hne
  · exact hcomp y hyc
  · exact (hcomp x hxc).symm
  · exact hc hxc hyc hne

/-- Integral extension preserves ringKrullDim (Going-Up + Incomparability). -/
lemma ringKrullDim_eq_of_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] [FaithfulSMul R S] :
    ringKrullDim R = ringKrullDim S := by
  apply le_antisymm
  · rw [ringKrullDim, ringKrullDim, Order.krullDim, Order.krullDim]
    apply iSup_le
    intro p
    have hlift : ∀ (k : ℕ) (f : Fin (k + 1) → PrimeSpectrum R), StrictMono f →
        ∃ g : Fin (k + 1) → PrimeSpectrum S, StrictMono g ∧
          ∀ i, (g i).asIdeal.comap (algebraMap R S) = (f i).asIdeal := by
      intro k
      induction k with
      | zero =>
        intro f _
        have hker : (⊥ : Ideal S).comap (algebraMap R S) ≤ (f 0).asIdeal := by
          have hinj := FaithfulSMul.algebraMap_injective R S
          rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp hinj]
          exact bot_le
        obtain ⟨Q, _, hQp, hQc⟩ :=
          Ideal.exists_ideal_over_prime_of_isIntegral (f 0).asIdeal (⊥ : Ideal S) hker
        refine ⟨fun _ => ⟨Q, hQp⟩, ?_, fun i => by fin_cases i; exact hQc⟩
        intro i j hij; omega
      | succ k ih =>
        intro f hf
        have hcast : StrictMono (Fin.castSucc : Fin (k + 1) → Fin (k + 2)) :=
          fun _ _ h => Fin.castSucc_lt_castSucc_iff.mpr h
        obtain ⟨g₀, hg₀_mono, hg₀_over⟩ := ih (f ∘ Fin.castSucc) (hf.comp hcast)
        have hlt_last : Fin.castSucc (Fin.last k) < Fin.last (k + 1) :=
          Fin.castSucc_lt_last (Fin.last k)
        have hle : (g₀ (Fin.last k)).asIdeal.comap (algebraMap R S) ≤
            (f (Fin.last (k + 1))).asIdeal := by
          rw [hg₀_over (Fin.last k)]
          exact le_of_lt (hf hlt_last)
        obtain ⟨Q, hQge, hQp, hQc⟩ :=
          Ideal.exists_ideal_over_prime_of_isIntegral (f (Fin.last (k + 1))).asIdeal
            (g₀ (Fin.last k)).asIdeal hle
        have hQgt : g₀ (Fin.last k) < ⟨Q, hQp⟩ := by
          apply lt_of_le_of_ne hQge
          intro heq
          have h1 : (g₀ (Fin.last k)).asIdeal.comap (algebraMap R S) =
              Q.comap (algebraMap R S) := congrArg (Ideal.comap (algebraMap R S)) heq
          rw [hg₀_over, hQc] at h1
          exact ne_of_lt (hf hlt_last) (PrimeSpectrum.ext h1)
        let g : Fin (k + 2) → PrimeSpectrum S := Fin.snoc g₀ ⟨Q, hQp⟩
        refine ⟨g, ?_, ?_⟩
        · intro i j hij
          revert hij
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · refine Fin.lastCases (fun h => absurd h (lt_irrefl _)) (fun i' _ => ?_) i
            simp only [g, Fin.snoc_castSucc, Fin.snoc_last]
            exact lt_of_le_of_lt (hg₀_mono.monotone (Fin.le_last i')) hQgt
          · refine Fin.lastCases (fun h => absurd h (not_lt.mpr (Fin.le_last _))) (fun i' hi' => ?_) i
            simp only [g, Fin.snoc_castSucc]
            exact hg₀_mono (Fin.castSucc_lt_castSucc_iff.mp hi')
        · intro i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · simpa [g] using hQc
          · simpa [g] using hg₀_over i'
    obtain ⟨g, hg_mono, _⟩ := hlift p.length p.toFun p.strictMono
    let q : LTSeries (PrimeSpectrum S) :=
      { length := p.length
        toFun := g
        step := fun i => hg_mono (by simp [Fin.lt_def]) }
    exact le_iSup_of_le q le_rfl
  · rw [ringKrullDim, ringKrullDim]
    apply Order.krullDim_le_of_strictMono
      (fun Q : PrimeSpectrum S => (⟨Q.asIdeal.comap (algebraMap R S), inferInstance⟩ : PrimeSpectrum R))
    intro Q₁ Q₂ hlt
    have hltI : Q₁.asIdeal < Q₂.asIdeal := hlt
    obtain ⟨x, hx₂, hx₁⟩ := SetLike.exists_of_lt hltI
    exact Ideal.comap_lt_comap_of_integral_mem_sdiff hltI.le ⟨hx₂, hx₁⟩
      (Algebra.IsIntegral.isIntegral x)

/-- Every nonzero multivariate polynomial over Q takes a nonzero value at some rational point. -/
lemma mvPoly_exists_eval_ne_zero :
    ∀ (n : ℕ) (f : MvPolynomial (Fin n) ℚ), f ≠ 0 →
      ∃ c : Fin n → ℚ, MvPolynomial.eval c f ≠ 0
  | 0, f, hf => by
    refine ⟨Fin.elim0, ?_⟩
    have hC : f = MvPolynomial.C (MvPolynomial.coeff 0 f) := MvPolynomial.eq_C_of_isEmpty f
    have hc : MvPolynomial.coeff 0 f ≠ 0 := by
      intro h0
      apply hf
      rw [hC, h0, map_zero]
    rw [hC, MvPolynomial.eval_C]
    exact hc
  | n + 1, f, hf => by
    let g : Polynomial (MvPolynomial (Fin n) ℚ) := MvPolynomial.finSuccEquiv ℚ n f
    have hg : g ≠ 0 := fun h => hf ((MvPolynomial.finSuccEquiv ℚ n).injective (by simpa [g] using h))
    have hex_k : ∃ k : ℕ, g.coeff k ≠ 0 := by
      by_contra h
      push Not at h
      exact hg (Polynomial.ext fun k => by simp [h k])
    obtain ⟨k, hk⟩ := hex_k
    obtain ⟨c', hc'⟩ := mvPoly_exists_eval_ne_zero n (g.coeff k) hk
    let p : Polynomial ℚ := g.map (MvPolynomial.eval c')
    have hp : p ≠ 0 := by
      intro h0
      have hck : p.coeff k = 0 := by rw [h0]; rfl
      rw [Polynomial.coeff_map] at hck
      exact hc' hck
    have hinf : (Set.univ : Set ℚ).Infinite := Set.infinite_univ
    have hfin : (p.roots.toFinset : Set ℚ).Finite := Finset.finite_toSet _
    obtain ⟨c₀, _, hc₀⟩ := (hinf.sdiff hfin).nonempty
    have hpeval : p.eval c₀ ≠ 0 := by
      intro h0
      apply hc₀
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]
      exact h0
    refine ⟨Fin.cons c₀ c', ?_⟩
    have hev : MvPolynomial.eval (Fin.cons c₀ c') f = p.eval c₀ :=
      MvPolynomial.eval_eq_eval_mv_eval' c' c₀ f
    rw [hev]
    exact hpeval

/-- Lower bound on the Krull dimension of a basic open localization of Q[X_0, ..., X_{n-1}]. -/
lemma mvPoly_localized_krullDim_ge (n : ℕ) (a : MvPolynomial (Fin n) ℚ) (ha : a ≠ 0) :
    (n : WithBot ℕ∞) ≤ ringKrullDim (Localization.Away a) := by
  obtain ⟨c, hc⟩ := mvPoly_exists_eval_ne_zero n a ha
  let ev : Fin (n + 1) → (MvPolynomial (Fin n) ℚ →ₐ[ℚ] MvPolynomial (Fin n) ℚ) := fun j =>
    MvPolynomial.aeval fun i : Fin n =>
      if i.val < j.val then MvPolynomial.C (c i) else MvPolynomial.X i
  let P : Fin (n + 1) → Ideal (MvPolynomial (Fin n) ℚ) := fun j =>
    RingHom.ker (ev j).toRingHom
  have hP_prime : ∀ j : Fin (n + 1), (P j).IsPrime := fun j =>
    RingHom.ker_isPrime (ev j).toRingHom
  have hcomp : ∀ (j₁ j₂ : Fin (n + 1)), j₁ ≤ j₂ →
      (ev j₂).comp (ev j₁) = ev j₂ := by
    intro j₁ j₂ hle
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.coe_comp, Function.comp_apply, ev, MvPolynomial.aeval_X]
    by_cases h1 : i.val < j₁.val
    · have h2 : i.val < j₂.val := lt_of_lt_of_le h1 hle
      simp [h1, h2]
    · simp only [h1, ↓reduceIte, MvPolynomial.aeval_X]
  have hP_mono : ∀ (j₁ j₂ : Fin (n + 1)), j₁ ≤ j₂ → P j₁ ≤ P j₂ := by
    intro j₁ j₂ hle f hf
    change ev j₂ f = 0
    have h1 : ev j₁ f = 0 := hf
    have h2 := AlgHom.congr_fun (hcomp j₁ j₂ hle) f
    simp only [AlgHom.coe_comp, Function.comp_apply] at h2
    rw [← h2, h1, map_zero]
  have hP_strict : StrictMono P := by
    intro j₁ j₂ hlt
    refine lt_of_le_of_ne (hP_mono j₁ j₂ (le_of_lt hlt)) ?_
    intro heq
    let i : Fin n := ⟨j₁.val, by omega⟩
    let f : MvPolynomial (Fin n) ℚ := MvPolynomial.X i - MvPolynomial.C (c i)
    have hf2 : f ∈ P j₂ := by
      change ev j₂ f = 0
      have hi : i.val < j₂.val := hlt
      simp [ev, f, hi]
    have hf1 : f ∉ P j₁ := by
      change ev j₁ f ≠ 0
      have hi : ¬ i.val < j₁.val := by simp [i]
      have hevf : ev j₁ f = MvPolynomial.X i - MvPolynomial.C (c i) := by
        simp [ev, f, hi]
      rw [hevf]
      intro h0
      have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single i 1)) h0
      have hne : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 := by
        intro heq0
        have := congrArg (fun d : Fin n →₀ ℕ => d i) heq0
        simp at this
      simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C, hne] at hcoeff
    rw [heq] at hf1
    exact hf1 hf2
  have ha_notMem : ∀ j : Fin (n + 1), a ∉ P j := by
    intro j haP
    have haLast : a ∈ P (Fin.last n) := hP_mono j (Fin.last n) (Fin.le_last j) haP
    have hevLast : ev (Fin.last n) a = MvPolynomial.C (MvPolynomial.eval c a) := by
      have h1 : (ev (Fin.last n)).toRingHom =
          (MvPolynomial.C : ℚ →+* MvPolynomial (Fin n) ℚ).comp (MvPolynomial.eval c) := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp [ev]
        · intro i; simp [ev, i.isLt]
      exact RingHom.congr_fun h1 a
    change ev (Fin.last n) a = 0 at haLast
    rw [hevLast] at haLast
    exact hc (MvPolynomial.C_injective (Fin n) ℚ (by simpa using haLast))
  have hdisj : ∀ j : Fin (n + 1),
      Disjoint (Submonoid.powers a : Set (MvPolynomial (Fin n) ℚ)) (P j) := by
    intro j
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hmem
    exact ha_notMem j ((hP_prime j).mem_of_pow_mem k hmem)
  let Q : Fin (n + 1) → PrimeSpectrum (Localization.Away a) := fun j =>
    ⟨Ideal.map (algebraMap (MvPolynomial (Fin n) ℚ) (Localization.Away a)) (P j),
      IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers a) (Localization.Away a)
        (P j) (hP_prime j) (hdisj j)⟩
  have hQ_strict : StrictMono Q := by
    intro j₁ j₂ hlt
    have hle : Q j₁ ≤ Q j₂ := Ideal.map_mono (le_of_lt (hP_strict hlt))
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hcomap1 : (Q j₁).asIdeal.comap (algebraMap _ (Localization.Away a)) = P j₁ :=
      IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers a) (Localization.Away a)
        (hP_prime j₁) (hdisj j₁)
    have hcomap2 : (Q j₂).asIdeal.comap (algebraMap _ (Localization.Away a)) = P j₂ :=
      IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers a) (Localization.Away a)
        (hP_prime j₂) (hdisj j₂)
    have hPe : P j₁ = P j₂ := by
      rw [← hcomap1, ← hcomap2, heq]
    exact ne_of_lt (hP_strict hlt) hPe
  let s : LTSeries (PrimeSpectrum (Localization.Away a)) :=
    { length := n
      toFun := Q
      step := fun i => hQ_strict (by simp [Fin.lt_def]) }
  rw [ringKrullDim, Order.krullDim]
  exact le_iSup_of_le s le_rfl

/-- Every LTSeries in a localization maps to an LTSeries of the same length in the base ring. -/
lemma ringKrullDim_localization_le {R : Type*} [CommRing R] (M : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S] :
    ringKrullDim S ≤ ringKrullDim R := by
  rw [ringKrullDim, ringKrullDim]
  apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
  intro p q hpq
  refine lt_of_le_of_ne (Ideal.comap_mono (le_of_lt hpq)) ?_
  intro heq
  have heq' : p.asIdeal.comap (algebraMap R S) = q.asIdeal.comap (algebraMap R S) :=
    congrArg PrimeSpectrum.asIdeal heq
  have hp : Ideal.map (algebraMap R S) (p.asIdeal.comap (algebraMap R S)) = p.asIdeal :=
    IsLocalization.map_comap M S p.asIdeal
  have hq : Ideal.map (algebraMap R S) (q.asIdeal.comap (algebraMap R S)) = q.asIdeal :=
    IsLocalization.map_comap M S q.asIdeal
  have hpq_eq : p = q := PrimeSpectrum.ext (by rw [← hp, ← hq, heq'])
  exact ne_of_lt hpq hpq_eq

private abbrev awayHom {B : Type} [CommRing B] (b : B) : B →+* Localization.Away b :=
  algebraMap B (Localization.Away b)

private lemma away_comp_ringHom {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (b : B) :
    ∃ f : A →+* Localization.Away b, ∀ x, f x = awayHom b (φ x) :=
  ⟨(awayHom b).comp φ, fun _ => rfl⟩

/-- For a prime element f of Q[X_0, ..., X_{s-1}], we have 1 <= s and dim(R / (f)) = s - 1. -/
lemma mvPoly_quot_principal_krullDim {s : ℕ} {f : MvPolynomial (Fin s) ℚ} (hf : Prime f) :
    1 ≤ s ∧ ringKrullDim (MvPolynomial (Fin s) ℚ ⧸ Ideal.span {f}) =
      ((s - 1 : ℕ) : WithBot ℕ∞) := by
  have hf_ne : f ≠ 0 := hf.ne_zero
  have hf_nu : ¬ IsUnit f := hf.not_unit
  cases s with
  | zero =>
    exfalso
    have hC : f = MvPolynomial.C (MvPolynomial.coeff 0 f) := MvPolynomial.eq_C_of_isEmpty f
    have hc : MvPolynomial.coeff 0 f ≠ 0 := fun h0 => hf_ne (by rw [hC, h0, map_zero])
    exact hf_nu (by rw [hC]; exact (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C)
  | succ m =>
    refine ⟨Nat.succ_pos m, ?_⟩
    simp only [Nat.add_sub_cancel]
    have hle_degOf : ∀ (p : MvPolynomial (Fin (m + 1)) ℚ) (i : Fin (m + 1))
        (e : Fin (m + 1) →₀ ℕ), e ∈ p.support → e i ≤ p.degreeOf i := by
      intro p i e he
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun d : Fin (m + 1) →₀ ℕ => d i) he
    have hex_var : ∃ i : Fin (m + 1), 0 < f.degreeOf i := by
      by_contra h
      push Not at h
      have h0 : ∀ i : Fin (m + 1), f.degreeOf i = 0 := fun i => Nat.eq_zero_of_le_zero (h i)
      have hsupp : ∀ e ∈ f.support, e = 0 := by
        intro e he
        ext i
        have hle := hle_degOf f i e he
        rw [h0 i] at hle
        exact Nat.eq_zero_of_le_zero hle
      have hC : f = MvPolynomial.C (MvPolynomial.coeff 0 f) := by
        ext e
        by_cases he : e = 0
        · subst he; simp
        · rw [MvPolynomial.coeff_C, if_neg (Ne.symm he)]
          by_contra hne
          exact he (hsupp e (MvPolynomial.mem_support_iff.mpr hne))
      have hc : MvPolynomial.coeff 0 f ≠ 0 := fun h0 => hf_ne (by rw [hC, h0, map_zero])
      exact hf_nu (by rw [hC]; exact (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C)
    obtain ⟨i₀, hi₀⟩ := hex_var
    let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i₀
    let eSwap := MvPolynomial.renameEquiv ℚ σ
    let f' : MvPolynomial (Fin (m + 1)) ℚ := eSwap f
    have hdeg0 : 0 < f'.degreeOf 0 := by
      have hmem : ∃ e ∈ f.support, 0 < e i₀ := by
        by_contra h
        push Not at h
        have hle : f.degreeOf i₀ ≤ 0 := by
          rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
          intro e he
          exact h e he
        omega
      obtain ⟨e, he, hei⟩ := hmem
      let e' : Fin (m + 1) →₀ ℕ := Finsupp.mapDomain σ e
      have he'_mem : e' ∈ f'.support := by
        rw [MvPolynomial.mem_support_iff]
        have hcoeff : MvPolynomial.coeff e' f' = MvPolynomial.coeff e f := by
          exact MvPolynomial.coeff_rename_mapDomain σ σ.injective f e
        rw [hcoeff]
        exact MvPolynomial.mem_support_iff.mp he
      have hle := hle_degOf f' 0 e' he'_mem
      have he'0 : e' 0 = e i₀ := by
        have hσ0 : σ i₀ = 0 := Equiv.swap_apply_right 0 i₀
        rw [← hσ0]
        exact Finsupp.mapDomain_apply σ.injective e i₀
      omega
    -- Step 1: Upper bound dim(R / (f)) <= m
    have hupper : ringKrullDim (MvPolynomial (Fin (m + 1)) ℚ ⧸ Ideal.span {f}) ≤ (m : WithBot ℕ∞) := by
      have hdimR : ringKrullDim (MvPolynomial (Fin (m + 1)) ℚ) = ((m + 1 : ℕ) : WithBot ℕ∞) := by
        rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field ℚ]
        simp
      have hnz : f ∈ nonZeroDivisors (MvPolynomial (Fin (m + 1)) ℚ) :=
        mem_nonZeroDivisors_of_ne_zero hf_ne
      have hstep := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hnz
      rw [hdimR] at hstep
      cases hq : ringKrullDim (MvPolynomial (Fin (m + 1)) ℚ ⧸ Ideal.span {f}) with
      | bot => exact bot_le
      | coe x =>
        rw [hq] at hstep
        cases x with
        | top =>
          exfalso
          have htop : ((⊤ : ℕ∞) : WithBot ℕ∞) + 1 = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
            rw [← WithBot.coe_one, ← WithBot.coe_add, top_add]
          rw [htop] at hstep
          have hlt : ((m + 1 : ℕ) : WithBot ℕ∞) < ((⊤ : ℕ∞) : WithBot ℕ∞) := by
            exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top (m + 1))
          exact not_le_of_gt hlt hstep
        | coe k =>
          have hk : k + 1 ≤ m + 1 := by exact_mod_cast hstep
          exact_mod_cast Nat.le_of_succ_le_succ hk
    -- Step 2: Lower bound m <= dim(R / (f)) via finSuccEquiv and localization at leadingCoeff
    let R' := MvPolynomial (Fin m) ℚ
    let φ := MvPolynomial.finSuccEquiv ℚ m
    let g : Polynomial R' := φ f'
    have hg_deg : 0 < g.natDegree := by
      rw [MvPolynomial.natDegree_finSuccEquiv]
      exact hdeg0
    have hg_ne : g ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hg_deg
      omega
    let a : R' := g.leadingCoeff
    have ha_ne : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
    let Q := Polynomial R' ⧸ Ideal.span {g}
    have heqQ : (MvPolynomial (Fin (m + 1)) ℚ ⧸ Ideal.span {f}) ≃+* Q := by
      let eTotal : MvPolynomial (Fin (m + 1)) ℚ ≃+* Polynomial R' :=
        (eSwap.trans φ).toRingEquiv
      refine Ideal.quotientEquiv (Ideal.span {f}) (Ideal.span {g}) eTotal ?_
      rw [Ideal.map_span]
      simp [eTotal, g, f', eSwap]
    let πQ : Polynomial R' →+* Q := Ideal.Quotient.mk (Ideal.span {g})
    let aQ : Q := πQ (Polynomial.C a)
    let S' := Localization.Away a
    let Q_a := Localization.Away aQ
    obtain ⟨baseMap, hbaseMap⟩ := away_comp_ringHom (πQ.comp Polynomial.C) aQ
    have hunit : ∀ y : Submonoid.powers a, IsUnit (baseMap y.1) := by
      rintro ⟨_, k, rfl⟩
      rw [map_pow, hbaseMap]
      exact (IsLocalization.Away.algebraMap_isUnit (S := Q_a) aQ).pow k
    let ψ : S' →+* Q_a := IsLocalization.lift hunit
    have hψ_inj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨⟨r, ⟨_, k, rfl⟩⟩, hzk⟩ := IsLocalization.surj (Submonoid.powers a) z
      have hz' : baseMap r = 0 := by
        have h1 : ψ (z * algebraMap R' S' (a ^ k)) = ψ (algebraMap R' S' r) := congrArg ψ hzk
        rw [RingHom.map_mul, hz, zero_mul, IsLocalization.lift_eq] at h1
        exact h1.symm
      have hzero_Q : ∃ m' : ℕ, aQ ^ m' * πQ (Polynomial.C r) = 0 := by
        have h1 := (hbaseMap r).symm.trans hz'
        obtain ⟨⟨_, m', rfl⟩, hm'⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers aQ) Q_a _).mp h1
        exact ⟨m', hm'⟩
      obtain ⟨m', hm'⟩ := hzero_Q
      have hdvd : g ∣ Polynomial.C (a ^ m' * r) := by
        have hmem : Polynomial.C (a ^ m' * r) ∈ Ideal.span {g} := by
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          simpa [πQ, aQ, map_mul, map_pow] using hm'
        exact Ideal.mem_span_singleton.mp hmem
      have har0 : a ^ m' * r = 0 := by
        by_contra hne
        obtain ⟨q, hq⟩ := hdvd
        have hq_ne : q ≠ 0 := fun h0 => hne (by
          have : Polynomial.C (a ^ m' * r) = 0 := by rw [hq, h0, mul_zero]
          exact Polynomial.C_eq_zero.mp this)
        have hdeg_eq := congrArg Polynomial.natDegree hq
        rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hg_ne hq_ne] at hdeg_eq
        omega
      have hr0 : r = 0 := (mul_eq_zero.mp har0).resolve_left (pow_ne_zero m' ha_ne)
      have hzk0 : z * algebraMap R' S' (a ^ k) = 0 := by
        have hzk' : z * algebraMap R' S' (a ^ k) = algebraMap R' S' r := hzk
        rw [hzk', hr0, RingHom.map_zero]
      obtain ⟨u, hu⟩ := (IsLocalization.Away.algebraMap_isUnit (S := S') a).pow k
      have hzu : z * (u : S') = 0 := by
        rw [hu, ← RingHom.map_pow]
        exact hzk0
      calc
        z = z * (u : S') * (u⁻¹ : S'ˣ) := by rw [mul_assoc, Units.mul_inv, mul_one]
        _ = 0 := by rw [hzu, zero_mul]
    letI : Algebra S' Q_a := ψ.toAlgebra
    haveI : FaithfulSMul S' Q_a := (faithfulSMul_iff_algebraMap_injective S' Q_a).mpr hψ_inj
    have hψ_int : Algebra.IsIntegral S' Q_a := by
      let xQ : Q_a := awayHom aQ (πQ Polynomial.X)
      have hxQ_int : IsIntegral S' xQ := by
        let aInv : S' := IsLocalization.Away.invSelf (S := S') a
        have haInv : aInv * algebraMap R' S' a = 1 := by
          rw [mul_comm]
          exact IsLocalization.Away.mul_invSelf (S := S') a
        let gS : Polynomial S' := g.map (algebraMap R' S')
        let pMon : Polynomial S' := Polynomial.C aInv * gS
        have hpMon_monic : pMon.Monic := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff]
          have hlc : gS.coeff g.natDegree = algebraMap R' S' a := by
            rw [Polynomial.coeff_map]
            rfl
          have hdeg_p : pMon.natDegree = g.natDegree := by
            apply le_antisymm
            · exact le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_map_le
            · apply Polynomial.le_natDegree_of_ne_zero
              rw [Polynomial.coeff_C_mul, hlc, haInv]
              intro h10
              have h0 : algebraMap R' S' (1 : R') = 0 := by rw [map_one]; exact h10
              obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
                (IsLocalization.map_eq_zero_iff (Submonoid.powers a) S' 1).mp h0
              rw [mul_one] at hk
              exact pow_ne_zero k ha_ne hk
          rw [hdeg_p, Polynomial.coeff_C_mul, hlc, haInv]
        have hpMon_eval : Polynomial.aeval xQ pMon = 0 := by
          have hgS_eval : Polynomial.aeval xQ gS = 0 := by
            have hcomp : Polynomial.aeval xQ gS = awayHom aQ (πQ g) := by
              rw [Polynomial.aeval_def, Polynomial.eval₂_map]
              have hhom : (algebraMap S' Q_a).comp (algebraMap R' S') = baseMap := by
                apply RingHom.ext
                intro r
                change ψ (algebraMap R' S' r) = baseMap r
                exact IsLocalization.lift_eq hunit r
              rw [hhom]
              have haux : ∀ r : Polynomial R', Polynomial.eval₂ baseMap xQ r = awayHom aQ (πQ r) := by
                intro r
                induction r using Polynomial.induction_on' with
                | add p₁ p₂ ih₁ ih₂ => simp [Polynomial.eval₂_add, map_add, ih₁, ih₂]
                | monomial k c =>
                  rw [Polynomial.eval₂_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
                  simp only [hbaseMap, RingHom.comp_apply, xQ, map_mul, map_pow]
              exact haux g
            rw [hcomp]
            have hg0 : πQ g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
            rw [hg0, map_zero]
          simp [pMon, hgS_eval]
        exact ⟨pMon, hpMon_monic, hpMon_eval⟩
      have hrange : ∀ y : Q_a, y ∈ (integralClosure S' Q_a) := by
        intro y
        obtain ⟨⟨q, ⟨_, k, rfl⟩⟩, hyk⟩ := IsLocalization.surj (Submonoid.powers aQ) y
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
        have hmk : y = algebraMap S' Q_a (IsLocalization.Away.invSelf (S := S') a ^ k) *
            awayHom aQ (πQ p) := by
          have hmul : algebraMap S' Q_a (IsLocalization.Away.invSelf (S := S') a ^ k) *
              (awayHom aQ aQ) ^ k = 1 := by
            have h1 : awayHom aQ aQ = algebraMap S' Q_a (algebraMap R' S' a) := by
              change awayHom aQ ((πQ.comp Polynomial.C) a) = _
              rw [← hbaseMap a]
              exact (IsLocalization.lift_eq hunit a).symm
            rw [h1, ← map_pow, ← map_mul, ← mul_pow,
              show IsLocalization.Away.invSelf (S := S') a * algebraMap R' S' a = 1 by
                rw [mul_comm]
                exact IsLocalization.Away.mul_invSelf (S := S') a,
              one_pow, map_one]
          have hyk' : y * (awayHom aQ aQ) ^ k = awayHom aQ (πQ p) := by
            have hyk0 : y * awayHom aQ (aQ ^ k) = awayHom aQ (πQ p) := hyk
            rw [map_pow] at hyk0
            exact hyk0
          calc
            y = y * 1 := (mul_one y).symm
            _ = y * ((awayHom aQ aQ) ^ k *
                  algebraMap S' Q_a (IsLocalization.Away.invSelf (S := S') a ^ k)) := by
                rw [mul_comm _ (algebraMap S' Q_a _), hmul]
            _ = algebraMap S' Q_a (IsLocalization.Away.invSelf (S := S') a ^ k) *
                  (y * (awayHom aQ aQ) ^ k) := by ring
            _ = algebraMap S' Q_a (IsLocalization.Away.invSelf (S := S') a ^ k) *
                  awayHom aQ (πQ p) := by rw [hyk']
        rw [hmk]
        apply Subalgebra.mul_mem _ (algebraMap_mem _ _)
        have hp_int : ∀ p' : Polynomial R', awayHom aQ (πQ p') ∈ integralClosure S' Q_a := by
          intro p'
          induction p' using Polynomial.induction_on' with
          | add p₁ p₂ ih₁ ih₂ =>
            rw [map_add, map_add]
            exact Subalgebra.add_mem _ ih₁ ih₂
          | monomial j r =>
            have hterm : awayHom aQ (πQ (Polynomial.monomial j r)) =
                algebraMap S' Q_a (algebraMap R' S' r) * xQ ^ j := by
              rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow]
              congr 1
              change awayHom aQ ((πQ.comp Polynomial.C) r) = _
              rw [← hbaseMap r]
              exact (IsLocalization.lift_eq hunit r).symm
            rw [hterm]
            exact Subalgebra.mul_mem _ (algebraMap_mem _ _) (Subalgebra.pow_mem _ hxQ_int j)
        exact hp_int p
      exact ⟨fun y => hrange y⟩
    have hdim_eq : ringKrullDim S' = ringKrullDim Q_a := ringKrullDim_eq_of_isIntegral
    have hlower : (m : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin (m + 1)) ℚ ⧸ Ideal.span {f}) := by
      calc
        (m : WithBot ℕ∞) ≤ ringKrullDim S' := mvPoly_localized_krullDim_ge m a ha_ne
        _ = ringKrullDim Q_a := hdim_eq
        _ ≤ ringKrullDim Q := ringKrullDim_localization_le (Submonoid.powers aQ) Q_a
        _ = ringKrullDim (MvPolynomial (Fin (m + 1)) ℚ ⧸ Ideal.span {f}) :=
          (ringKrullDim_eq_of_ringEquiv heqQ).symm
    exact le_antisymm hupper hlower

/-- In a finitely generated Q-domain, quotienting by a height-1 prime drops Krull dimension by 1. -/
lemma fg_domain_quot_height_one_krullDim {B : Type} [CommRing B] [IsDomain B] [Algebra ℚ B]
    [Algebra.FiniteType ℚ B] {d : ℕ} (hdimB : ringKrullDim B = (d : WithBot ℕ∞))
    {P : Ideal B} [P.IsPrime] (hP_ne : P ≠ ⊥)
    (hP_min : ∀ Q : Ideal B, Q.IsPrime → Q < P → Q = ⊥) :
    1 ≤ d ∧ ringKrullDim (B ⧸ P) = ((d - 1 : ℕ) : WithBot ℕ∞) := by
  obtain ⟨s, g, hg_inj, hg_int⟩ := exists_integral_inj_algHom_of_fg ℚ B
  let R := MvPolynomial (Fin s) ℚ
  letI : Algebra R B := g.toRingHom.toAlgebra
  haveI : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective R B).mpr hg_inj
  haveI : Algebra.IsIntegral R B := Algebra.isIntegral_def.mpr hg_int
  have hdimR : ringKrullDim R = (s : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field ℚ]
    simp
  have hs_eq_d : s = d := by
    have h1 : ringKrullDim R = ringKrullDim B := ringKrullDim_eq_of_isIntegral
    rw [hdimR, hdimB] at h1
    exact_mod_cast h1
  subst hs_eq_d
  let p : Ideal R := P.comap (algebraMap R B)
  haveI : p.IsPrime := Ideal.IsPrime.comap (algebraMap R B)
  have hp_ne : p ≠ ⊥ := by
    intro hp0
    obtain ⟨x, hxP, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP_ne
    have hlt := Ideal.comap_lt_comap_of_integral_mem_sdiff (R := R) (S := B)
      (I := ⊥) (J := P) bot_le ⟨hxP, fun h => hx_ne (Ideal.mem_bot.mp h)⟩
      (Algebra.IsIntegral.isIntegral x)
    have hbot_comap : (⊥ : Ideal B).comap (algebraMap R B) = ⊥ := by
      ext r
      simp [Ideal.mem_comap, (FaithfulSMul.algebraMap_injective R B).eq_iff]
    rw [hbot_comap] at hlt
    exact (ne_of_lt hlt) hp0.symm
  have hp_min : ∀ q : Ideal R, q.IsPrime → q < p → q = ⊥ := by
    intro q hq hqp
    haveI : q.IsPrime := hq
    haveI : P.LiesOver p := ⟨rfl⟩
    obtain ⟨Q, hQP, hQprime, hQover⟩ := Ideal.exists_ideal_lt_liesOver_of_lt P hqp
    have hQbot : Q = ⊥ := hP_min Q hQprime hQP
    have h1 : q = Q.comap (algebraMap R B) := hQover.over
    rw [hQbot] at h1
    rw [h1]
    ext r
    simp [Ideal.mem_comap, (FaithfulSMul.algebraMap_injective R B).eq_iff]
  have hp_ht : p.height = 1 := by
    apply le_antisymm
    · change (⟨p, inferInstance⟩ : PrimeSpectrum R).asIdeal.height ≤ 1
      rw [PrimeSpectrum.height_eq_orderHeight]
      refine iSup₂_le fun l hl => ?_
      by_contra hgt
      have hgt' : ¬ l.length ≤ 1 := fun h => hgt (by exact_mod_cast h)
      have h2 : 2 ≤ l.length := by omega
      have h01 : l ⟨0, by omega⟩ < l ⟨1, by omega⟩ := l.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have h12 : l ⟨1, by omega⟩ < l ⟨2, by omega⟩ := l.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have h2p : l ⟨2, by omega⟩ ≤ ⟨p, inferInstance⟩ :=
        le_trans (l.monotone (Fin.le_last _)) hl
      have h1p : (l ⟨1, by omega⟩).asIdeal < p := lt_of_lt_of_le h12 h2p
      have h1bot : (l ⟨1, by omega⟩).asIdeal = ⊥ :=
        hp_min (l ⟨1, by omega⟩).asIdeal (l ⟨1, by omega⟩).isPrime h1p
      have h0lt : (l ⟨0, by omega⟩).asIdeal < ⊥ := by rw [← h1bot]; exact h01
      exact not_lt_bot h0lt
    · have hbot_lt : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) < ⟨p, inferInstance⟩ :=
        lt_of_le_of_ne bot_le (fun h => hp_ne (congrArg PrimeSpectrum.asIdeal h).symm)
      let l : LTSeries (PrimeSpectrum R) :=
        { length := 1
          toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨p, inferInstance⟩]
          step := fun i => by fin_cases i; exact hbot_lt }
      have hle : (1 : ℕ∞) ≤ p.height := by
        have h1 : (l.length : ℕ∞) ≤ Order.height (⟨p, inferInstance⟩ : PrimeSpectrum R) :=
          le_iSup_of_le l (le_iSup_of_le (le_rfl : l.last ≤ ⟨p, inferInstance⟩) le_rfl)
        rwa [← PrimeSpectrum.height_eq_orderHeight] at h1
      exact hle
  obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp_ne
  obtain ⟨facs, hfacs_prime, hassoc⟩ := UniqueFactorizationMonoid.exists_prime_factors y hy_ne
  have hprod_mem : facs.prod ∈ p := by
    obtain ⟨u, hu⟩ := hassoc
    have hmem : y * (u⁻¹ : Rˣ) ∈ p := p.mul_mem_right _ hy_mem
    have heq : facs.prod = y * (u⁻¹ : Rˣ) := by
      rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [heq]
    exact hmem
  have hex_f : ∃ f ∈ facs, f ∈ p := by
    have haux : ∀ (fs : Multiset R), (∀ q ∈ fs, Prime q) → fs.prod ∈ p → ∃ f ∈ fs, f ∈ p := by
      intro fs
      induction fs using Multiset.induction_on with
      | empty =>
        intro _ h1
        simp only [Multiset.prod_zero] at h1
        exact absurd (Ideal.eq_top_of_isUnit_mem p h1 isUnit_one) ‹p.IsPrime›.ne_top
      | cons a s ih =>
        intro hpr h1
        rw [Multiset.prod_cons] at h1
        rcases ‹p.IsPrime›.mem_or_mem h1 with ha | hs
        · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
        · obtain ⟨f, hf_s, hf_p⟩ := ih (fun q hq => hpr q (Multiset.mem_cons_of_mem hq)) hs
          exact ⟨f, Multiset.mem_cons_of_mem hf_s, hf_p⟩
    exact haux facs hfacs_prime hprod_mem
  obtain ⟨f, hf_facs, hf_p⟩ := hex_f
  have hf_prime : Prime f := hfacs_prime f hf_facs
  have hp_eq : p = Ideal.span {f} :=
    Ideal.eq_span_singleton_of_height_eq_one hp_ht hf_p hf_prime
  obtain ⟨hs1, hdim_Rp⟩ := mvPoly_quot_principal_krullDim hf_prime
  rw [← hp_eq] at hdim_Rp
  -- Induced map R / p -> B / P is injective and integral
  let ι : (R ⧸ p) →+* (B ⧸ P) :=
    Ideal.Quotient.lift p ((Ideal.Quotient.mk P).comp (algebraMap R B)) (fun r hr => by
      simp only [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact hr)
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change Ideal.Quotient.mk P (algebraMap R B r) = 0 at hx
    have hrP : algebraMap R B r ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp hx
    exact hrP
  letI : Algebra (R ⧸ p) (B ⧸ P) := ι.toAlgebra
  haveI : FaithfulSMul (R ⧸ p) (B ⧸ P) :=
    (faithfulSMul_iff_algebraMap_injective (R ⧸ p) (B ⧸ P)).mpr hι_inj
  haveI : Algebra.IsIntegral (R ⧸ p) (B ⧸ P) := by
    constructor
    intro z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨q, hq_mon, hq_eval⟩ := Algebra.IsIntegral.isIntegral (R := R) b
    refine ⟨q.map (Ideal.Quotient.mk p), hq_mon.map _, ?_⟩
    have hev : ∀ r : Polynomial R, Polynomial.eval₂ (algebraMap (R ⧸ p) (B ⧸ P))
        (Ideal.Quotient.mk P b) (r.map (Ideal.Quotient.mk p)) =
        Ideal.Quotient.mk P (Polynomial.aeval b r) := by
      intro r
      rw [Polynomial.eval₂_map, Polynomial.aeval_def]
      induction r using Polynomial.induction_on' with
      | add q₁ q₂ ih₁ ih₂ => simp [Polynomial.eval₂_add, map_add, ih₁, ih₂]
      | monomial k c =>
        simp only [Polynomial.eval₂_monomial, map_mul, map_pow]
        rfl
    change Polynomial.eval₂ (algebraMap (R ⧸ p) (B ⧸ P)) (Ideal.Quotient.mk P b)
      (q.map (Ideal.Quotient.mk p)) = 0
    rw [hev q, Polynomial.aeval_def, hq_eval, map_zero]
  have hdim_BP : ringKrullDim (B ⧸ P) = ringKrullDim (R ⧸ p) :=
    (ringKrullDim_eq_of_isIntegral (R := R ⧸ p) (S := B ⧸ P)).symm
  exact ⟨hs1, hdim_BP.trans hdim_Rp⟩

/-- Every finitely generated Q-domain has finite natural Krull dimension. -/
lemma fg_domain_ringKrullDim_eq_nat (B : Type) [CommRing B] [IsDomain B] [Algebra ℚ B]
    [Algebra.FiniteType ℚ B] :
    ∃ d : ℕ, ringKrullDim B = (d : WithBot ℕ∞) := by
  obtain ⟨s, g, hg_inj, hg_int⟩ := exists_integral_inj_algHom_of_fg ℚ B
  let R := MvPolynomial (Fin s) ℚ
  letI : Algebra R B := g.toRingHom.toAlgebra
  haveI : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective R B).mpr hg_inj
  haveI : Algebra.IsIntegral R B := Algebra.isIntegral_def.mpr hg_int
  refine ⟨s, ?_⟩
  rw [← ringKrullDim_eq_of_isIntegral (R := R) (S := B),
    MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field ℚ]
  simp

/-- A chain in a ring of Krull dimension d is finite. -/
lemma chain_finite_of_ringKrullDim_eq_nat {B : Type} [CommRing B] {d : ℕ}
    (hdim : ringKrullDim B = (d : WithBot ℕ∞)) {s : Set (PrimeSpectrum B)}
    (hs : IsChain (· ≤ ·) s) : s.Finite := by
  by_contra hinf
  have hinf' : s.Infinite := hinf
  have ⟨t, ht_sub, ht_card⟩ := hinf'.exists_subset_card_eq (d + 2)
  letI : LinearOrder t :=
    { (inferInstance : PartialOrder t) with
      le_total := fun a b => hs.total (ht_sub a.2) (ht_sub b.2)
      toDecidableLE := Classical.decRel _ }
  let e : Fin (d + 2) ≃o t := Fintype.orderIsoFinOfCardEq (α := t) (by simpa using ht_card)
  let l : LTSeries (PrimeSpectrum B) :=
    { length := d + 1
      toFun := fun i => (e i).1
      step := fun i => e.strictMono (by simp [Fin.lt_def]) }
  have hle : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim B := by
    rw [ringKrullDim, Order.krullDim]
    exact le_iSup_of_le l le_rfl
  rw [hdim] at hle
  have hnat : d + 1 ≤ d := by exact_mod_cast hle
  omega

/-- Key induction: in a finitely generated Q-domain of Krull dim d, every maximal chain in [bot, Q]
has cardinality d - dim(B / Q) + 1. -/
lemma fg_domain_maxChain_encard :
    ∀ (d : ℕ) (B : Type) [CommRing B] [IsDomain B] [Algebra ℚ B] [Algebra.FiniteType ℚ B],
      ringKrullDim B = (d : WithBot ℕ∞) →
      ∀ (Q : PrimeSpectrum B) (e : ℕ),
        ringKrullDim (B ⧸ Q.asIdeal) = (e : WithBot ℕ∞) →
        ∀ c : Set (Set.Icc (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum B) Q),
          IsMaxChain (· ≤ ·) c → c.encard = ((d - e + 1 : ℕ) : ℕ∞) := by
  intro d
  induction d with
  | zero =>
    intro B _ _ _ _ hdimB Q e hdimQ c hc
    have hQ_bot : Q = ⟨⊥, Ideal.isPrime_bot⟩ := by
      by_contra hne
      have hlt : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum B) < Q :=
        lt_of_le_of_ne bot_le (Ne.symm hne)
      let l : LTSeries (PrimeSpectrum B) :=
        { length := 1
          toFun := ![⟨⊥, Ideal.isPrime_bot⟩, Q]
          step := fun i => by fin_cases i; exact hlt }
      have hle : (1 : WithBot ℕ∞) ≤ ringKrullDim B := by
        rw [ringKrullDim, Order.krullDim]
        exact le_iSup_of_le l le_rfl
      rw [hdimB] at hle
      have : 1 ≤ 0 := by exact_mod_cast hle
      omega
    have he0 : e = 0 := by
      have hle : ringKrullDim (B ⧸ Q.asIdeal) ≤ ringKrullDim B := ringKrullDim_quotient_le _
      rw [hdimQ, hdimB] at hle
      have : e ≤ 0 := by exact_mod_cast hle
      omega
    subst he0
    let botEl : Set.Icc (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum B) Q :=
      ⟨⟨⊥, Ideal.isPrime_bot⟩, le_rfl, bot_le⟩
    have hbot_mem : botEl ∈ c := by
      by_contra hnm
      have hc' : IsChain (· ≤ ·) (insert botEl c) :=
        isChain_insert_of_comparable hc.1 (fun y _ => Or.inl y.2.1)
      exact hnm (hc.2 hc' (Set.subset_insert _ _) ▸ Set.mem_insert _ _)
    have hc_eq : c = {botEl} := by
      ext x
      simp only [Set.mem_singleton_iff]
      constructor
      · intro _
        have hx_le : x.1 ≤ botEl.1 := le_trans x.2.2 (le_of_eq hQ_bot)
        exact Subtype.ext (le_antisymm hx_le x.2.1)
      · rintro rfl
        exact hbot_mem
    rw [hc_eq, Set.encard_singleton]
    rfl
  | succ d ih =>
    intro B _ _ _ _ hdimB Q e hdimQ c hc
    let botP : PrimeSpectrum B := ⟨⊥, Ideal.isPrime_bot⟩
    let botEl : Set.Icc botP Q := ⟨botP, le_rfl, bot_le⟩
    have hbot_mem : botEl ∈ c := by
      by_contra hnm
      have hc' : IsChain (· ≤ ·) (insert botEl c) :=
        isChain_insert_of_comparable hc.1 (fun y _ => Or.inl y.2.1)
      exact hnm (hc.2 hc' (Set.subset_insert _ _) ▸ Set.mem_insert _ _)
    let qEl : Set.Icc botP Q := ⟨Q, bot_le, le_rfl⟩
    have hq_mem : qEl ∈ c := by
      by_contra hnm
      have hc' : IsChain (· ≤ ·) (insert qEl c) :=
        isChain_insert_of_comparable hc.1 (fun y _ => Or.inr y.2.2)
      exact hnm (hc.2 hc' (Set.subset_insert _ _) ▸ Set.mem_insert _ _)
    by_cases hQ : Q = botP
    · have he_eq : e = d + 1 := by
        have hBQ : (B ⧸ Q.asIdeal) ≃+* B := by
          rw [hQ]
          exact RingEquiv.quotientBot B
        have h1 : ringKrullDim (B ⧸ Q.asIdeal) = ringKrullDim B := ringKrullDim_eq_of_ringEquiv hBQ
        rw [hdimQ, hdimB] at h1
        exact_mod_cast h1
      have hc_eq : c = {botEl} := by
        ext x
        simp only [Set.mem_singleton_iff]
        constructor
        · intro _
          apply Subtype.ext
          exact le_antisymm (hQ ▸ x.2.2) x.2.1
        · rintro rfl; exact hbot_mem
      rw [hc_eq, Set.encard_singleton, he_eq]
      simp
    · -- Q != botP: find the minimum element P1 of c \ {botEl}
      have hc_fin : c.Finite := by
        have himg : (Subtype.val '' c).Finite :=
          chain_finite_of_ringKrullDim_eq_nat hdimB
            (fun x hx y hy hne => by
              obtain ⟨x', hx', rfl⟩ := hx
              obtain ⟨y', hy', rfl⟩ := hy
              exact hc.1 hx' hy' (fun h => hne (congrArg Subtype.val h)))
        exact himg.of_finite_image Subtype.val_injective.injOn
      let c_rest : Set (Set.Icc botP Q) := c \ {botEl}
      have hrest_fin : c_rest.Finite := hc_fin.subset Set.diff_subset
      have hrest_ne : c_rest.Nonempty := ⟨qEl, hq_mem, fun h => hQ (congrArg Subtype.val h)⟩
      have hex_min : ∃ P1 ∈ c_rest, ∀ y ∈ c_rest, P1 ≤ y := by
        have haux : ∀ (S : Finset (Set.Icc botP Q)), S.Nonempty →
            (∀ a ∈ S, ∀ b ∈ S, a ≤ b ∨ b ≤ a) → ∃ m ∈ S, ∀ y ∈ S, m ≤ y := by
          intro S
          induction S using Finset.induction_on with
          | empty => intro h; exact absurd h Finset.not_nonempty_empty
          | @insert a s ha ihS =>
            intro _ hlin
            by_cases hs : s.Nonempty
            · obtain ⟨m, hm_s, hm_le⟩ := ihS hs (fun x hx y hy =>
                hlin x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
              rcases hlin a (Finset.mem_insert_self a s) m (Finset.mem_insert_of_mem hm_s) with ham | hma
              · refine ⟨a, Finset.mem_insert_self a s, fun y hy => ?_⟩
                rcases Finset.mem_insert.mp hy with rfl | hys
                · exact le_rfl
                · exact le_trans ham (hm_le y hys)
              · refine ⟨m, Finset.mem_insert_of_mem hm_s, fun y hy => ?_⟩
                rcases Finset.mem_insert.mp hy with rfl | hys
                · exact hma
                · exact hm_le y hys
            · rw [Finset.not_nonempty_iff_eq_empty] at hs
              subst hs
              refine ⟨a, Finset.mem_insert_self a ∅, fun y hy => ?_⟩
              simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hy
              rw [hy]
        obtain ⟨x, hx⟩ := hrest_ne
        obtain ⟨m, hm, hle⟩ := haux hrest_fin.toFinset ⟨x, hrest_fin.mem_toFinset.mpr hx⟩
          (fun a ha b hb => by
            by_cases hab : a = b
            · exact Or.inl (le_of_eq hab)
            · exact hc.1 (hrest_fin.mem_toFinset.mp ha).1 (hrest_fin.mem_toFinset.mp hb).1 hab)
        exact ⟨m, hrest_fin.mem_toFinset.mp hm, fun y hy => hle y (hrest_fin.mem_toFinset.mpr hy)⟩
      obtain ⟨P1, hP1_mem, hP1_le⟩ := hex_min
      have hP1_ne : P1.1.asIdeal ≠ ⊥ := by
        intro h0
        apply hP1_mem.2
        exact Subtype.ext (PrimeSpectrum.ext h0)
      have hP1_min : ∀ R' : Ideal B, R'.IsPrime → R' < P1.1.asIdeal → R' = ⊥ := by
        intro R' hR'_prime hR'_lt
        by_contra hR'_ne
        let R_el : Set.Icc botP Q :=
          ⟨⟨R', hR'_prime⟩, bot_le, le_trans (le_of_lt hR'_lt) P1.2.2⟩
        have hR_not_mem : R_el ∉ c := by
          intro hRc
          have hR_rest : R_el ∈ c_rest :=
            ⟨hRc, fun h => hR'_ne (congrArg (fun z : Set.Icc botP Q => z.1.asIdeal) h)⟩
          exact not_le_of_gt hR'_lt (hP1_le R_el hR_rest)
        have hc' : IsChain (· ≤ ·) (insert R_el c) :=
          isChain_insert_of_comparable hc.1 fun y hy => by
            by_cases hyb : y = botEl
            · right; rw [hyb]; exact R_el.2.1
            · left; exact le_trans (le_of_lt hR'_lt) (hP1_le y ⟨hy, hyb⟩)
        exact hR_not_mem (hc.2 hc' (Set.subset_insert _ _) ▸ Set.mem_insert _ _)
      haveI : P1.1.asIdeal.IsPrime := P1.1.isPrime
      obtain ⟨_, hdim_BP1⟩ := fg_domain_quot_height_one_krullDim hdimB hP1_ne hP1_min
      simp only [Nat.add_sub_cancel] at hdim_BP1
      -- Pass to B' = B / P1
      let B' := B ⧸ P1.1.asIdeal
      haveI : Algebra.FiniteType ℚ B' :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℚ P1.1.asIdeal)
          Ideal.Quotient.mk_surjective
      let Q' : PrimeSpectrum B' :=
        ⟨Q.asIdeal.map (Ideal.Quotient.mk P1.1.asIdeal),
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
            rw [Ideal.mk_ker]; exact P1.2.2)⟩
      have hB'Q'_equiv : (B' ⧸ Q'.asIdeal) ≃+* (B ⧸ Q.asIdeal) :=
        DoubleQuot.quotQuotEquivQuotOfLE P1.2.2
      have hdimQ' : ringKrullDim (B' ⧸ Q'.asIdeal) = (e : WithBot ℕ∞) := by
        rw [ringKrullDim_eq_of_ringEquiv hB'Q'_equiv, hdimQ]
      have he_le_d : e ≤ d := by
        have hle := ringKrullDim_quotient_le (R := B') Q'.asIdeal
        rw [hdimQ', hdim_BP1] at hle
        exact_mod_cast hle
      let botP' : PrimeSpectrum B' := ⟨⊥, Ideal.isPrime_bot⟩
      have hker_eq : Ideal.comap (Ideal.Quotient.mk P1.1.asIdeal) ⊥ = P1.1.asIdeal := by
        rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
      let toQuot : Set.Icc P1.1 Q → Set.Icc botP' Q' := fun x =>
        ⟨⟨x.1.asIdeal.map (Ideal.Quotient.mk P1.1.asIdeal),
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
            rw [Ideal.mk_ker]; exact x.2.1)⟩,
          bot_le, Ideal.map_mono x.2.2⟩
      let ofQuot : Set.Icc botP' Q' → Set.Icc P1.1 Q := fun y =>
        ⟨⟨y.1.asIdeal.comap (Ideal.Quotient.mk P1.1.asIdeal), Ideal.IsPrime.comap _⟩,
          by
            intro r hr
            simp only [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hr, Submodule.zero_mem],
          by
            have h1 : y.1.asIdeal.comap (Ideal.Quotient.mk P1.1.asIdeal) ≤
                Q'.asIdeal.comap (Ideal.Quotient.mk P1.1.asIdeal) := Ideal.comap_mono y.2.2
            have h2 : Q'.asIdeal.comap (Ideal.Quotient.mk P1.1.asIdeal) = Q.asIdeal := by
              change (Q.asIdeal.map (Ideal.Quotient.mk P1.1.asIdeal)).comap
                (Ideal.Quotient.mk P1.1.asIdeal) = Q.asIdeal
              rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, hker_eq]
              exact sup_eq_left.mpr P1.2.2
            rwa [h2] at h1⟩
      have hto_of : ∀ y, toQuot (ofQuot y) = y := fun y => by
        apply Subtype.ext; apply PrimeSpectrum.ext
        exact Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _
      have hof_to : ∀ x, ofQuot (toQuot x) = x := fun x => by
        apply Subtype.ext; apply PrimeSpectrum.ext
        change (x.1.asIdeal.map (Ideal.Quotient.mk P1.1.asIdeal)).comap
          (Ideal.Quotient.mk P1.1.asIdeal) = x.1.asIdeal
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, hker_eq]
        exact sup_eq_left.mpr x.2.1
      have hto_le : ∀ x₁ x₂ : Set.Icc P1.1 Q, toQuot x₁ ≤ toQuot x₂ ↔ x₁ ≤ x₂ := by
        intro x₁ x₂
        constructor
        · intro h
          have h1 := Ideal.comap_mono (f := Ideal.Quotient.mk P1.1.asIdeal) h
          have h2 : (toQuot x₁).1.asIdeal.comap (Ideal.Quotient.mk P1.1.asIdeal) = x₁.1.asIdeal :=
            congrArg (fun z : Set.Icc P1.1 Q => z.1.asIdeal) (hof_to x₁)
          have h3 : (toQuot x₂).1.asIdeal.comap (Ideal.Quotient.mk P1.1.asIdeal) = x₂.1.asIdeal :=
            congrArg (fun z : Set.Icc P1.1 Q => z.1.asIdeal) (hof_to x₂)
          rwa [h2, h3] at h1
        · intro h; exact Ideal.map_mono h
      let liftRest : c_rest → Set.Icc P1.1 Q := fun x => ⟨x.1.1, hP1_le x.1 x.2, x.1.2.2⟩
      let c' : Set (Set.Icc botP' Q') := Set.range (fun x : c_rest => toQuot (liftRest x))
      have hc'_max : IsMaxChain (· ≤ ·) c' := by
        constructor
        · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
          have hxy : x.1 ≠ y.1 := fun h => hne (by congr 1; exact Subtype.ext h)
          rcases hc.1 x.2.1 y.2.1 hxy with h | h
          · exact Or.inl ((hto_le _ _).mpr h)
          · exact Or.inr ((hto_le _ _).mpr h)
        · intro t ht hc't
          apply Set.Subset.antisymm hc't
          intro y hyt
          let y_el : Set.Icc botP Q := ⟨(ofQuot y).1, bot_le, (ofQuot y).2.2⟩
          have hy_in_c : y_el ∈ c := by
            by_contra hnm
            have hct : IsChain (· ≤ ·) (insert y_el c) :=
              isChain_insert_of_comparable hc.1 fun z hz => by
                by_cases hzb : z = botEl
                · right; rw [hzb]; exact y_el.2.1
                · let z_q : Set.Icc botP' Q' := toQuot (liftRest ⟨z, hz, hzb⟩)
                  have hzq_t : z_q ∈ t := hc't ⟨⟨z, hz, hzb⟩, rfl⟩
                  by_cases hyz : y = z_q
                  · left
                    have h1 : ofQuot y = liftRest ⟨z, hz, hzb⟩ := by rw [hyz, hof_to]
                    exact le_of_eq (Subtype.ext (congrArg (fun u : Set.Icc P1.1 Q => u.1) h1))
                  · rcases ht hyt hzq_t hyz with h | h
                    · left
                      have h1 : ofQuot y ≤ liftRest ⟨z, hz, hzb⟩ :=
                        (hto_le _ _).mp (by rwa [hto_of])
                      exact h1
                    · right
                      have h1 : liftRest ⟨z, hz, hzb⟩ ≤ ofQuot y :=
                        (hto_le _ _).mp (by rwa [hto_of])
                      exact h1
            exact hnm (hc.2 hct (Set.subset_insert _ _) ▸ Set.mem_insert _ _)
          have hy_ne_bot : y_el ≠ botEl := by
            intro h0
            have hle : P1.1 ≤ botP := by
              have h1 := (ofQuot y).2.1
              have h2 : (ofQuot y).1 = botP := congrArg Subtype.val h0
              rwa [h2] at h1
            exact hP1_ne (le_antisymm hle bot_le)
          refine ⟨⟨y_el, hy_in_c, hy_ne_bot⟩, ?_⟩
          change toQuot (liftRest ⟨y_el, hy_in_c, hy_ne_bot⟩) = y
          have h1 : liftRest ⟨y_el, hy_in_c, hy_ne_bot⟩ = ofQuot y := rfl
          rw [h1, hto_of]
      have hc'_card := ih B' hdim_BP1 Q' e hdimQ' c' hc'_max
      have hinj : Function.Injective (fun x : c_rest => toQuot (liftRest x)) := by
        intro x y hxy
        have h1 : liftRest x = liftRest y := by
          have := congrArg ofQuot hxy
          rwa [hof_to, hof_to] at this
        have h2 : x.1.1 = y.1.1 := congrArg (fun u : Set.Icc P1.1 Q => u.1) h1
        exact Subtype.ext (Subtype.ext h2)
      have hc_eq_ins : c = insert botEl c_rest := by
        ext x
        simp only [c_rest, Set.mem_insert_iff, Set.mem_diff, Set.mem_singleton_iff]
        constructor
        · intro hx
          by_cases hxb : x = botEl
          · exact Or.inl hxb
          · exact Or.inr ⟨hx, hxb⟩
        · rintro (rfl | ⟨hx, _⟩)
          · exact hbot_mem
          · exact hx
      have hbot_not_rest : botEl ∉ c_rest := fun h => h.2 rfl
      have hrest_eq' : c_rest.encard = ((d - e + 1 : ℕ) : ℕ∞) := by
        let fMap : Set.Icc botP Q → Set.Icc botP' Q' := fun x =>
          if hx : x ∈ c_rest then toQuot (liftRest ⟨x, hx⟩) else toQuot (liftRest ⟨P1, hP1_mem⟩)
        have h_injOn : Set.InjOn fMap c_rest := by
          intro x hx y hy hxy
          simp only [fMap, dif_pos hx, dif_pos hy] at hxy
          exact congrArg Subtype.val (hinj hxy)
        have h_img : fMap '' c_rest = c' := by
          ext y
          simp only [Set.mem_image, c', Set.mem_range]
          constructor
          · rintro ⟨x, hx, rfl⟩
            exact ⟨⟨x, hx⟩, by simp [fMap, dif_pos hx]⟩
          · rintro ⟨⟨x, hx⟩, rfl⟩
            exact ⟨x, hx, by simp [fMap, dif_pos hx]⟩
        rw [← h_injOn.encard_image, h_img, hc'_card]
      rw [hc_eq_ins, Set.encard_insert_of_notMem hbot_not_rest, hrest_eq']
      have hnat : d - e + 1 + 1 = d + 1 - e + 1 := by omega
      exact_mod_cast hnat

/-- Every field (in particular Q) is universally catenary. -/
theorem isUniversallyCatenary_rat : IsUniversallyCatenary ℚ := by
  refine ⟨inferInstance, ?_⟩
  intro A _ _ _ p q hpq
  let B := A ⧸ p.asIdeal
  haveI : p.asIdeal.IsPrime := p.isPrime
  haveI : Algebra.FiniteType ℚ B :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℚ p.asIdeal)
      Ideal.Quotient.mk_surjective
  obtain ⟨d, hdimB⟩ := fg_domain_ringKrullDim_eq_nat B
  let q' : PrimeSpectrum B :=
    ⟨q.asIdeal.map (Ideal.Quotient.mk p.asIdeal),
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
        rw [Ideal.mk_ker]; exact hpq)⟩
  haveI : q'.asIdeal.IsPrime := q'.isPrime
  haveI : Algebra.FiniteType ℚ (B ⧸ q'.asIdeal) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℚ q'.asIdeal)
      Ideal.Quotient.mk_surjective
  obtain ⟨e, hdimQ'⟩ := fg_domain_ringKrullDim_eq_nat (B ⧸ q'.asIdeal)
  refine ⟨d - e + 1, ?_⟩
  intro c hc
  let botB : PrimeSpectrum B := ⟨⊥, Ideal.isPrime_bot⟩
  have hker_eq : Ideal.comap (Ideal.Quotient.mk p.asIdeal) ⊥ = p.asIdeal := by
    rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  let toQuot : Set.Icc p q → Set.Icc botB q' := fun x =>
    ⟨⟨x.1.asIdeal.map (Ideal.Quotient.mk p.asIdeal),
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
        rw [Ideal.mk_ker]; exact x.2.1)⟩,
      bot_le, Ideal.map_mono x.2.2⟩
  let ofQuot : Set.Icc botB q' → Set.Icc p q := fun y =>
    ⟨⟨y.1.asIdeal.comap (Ideal.Quotient.mk p.asIdeal), Ideal.IsPrime.comap _⟩,
      by
        intro r hr
        simp only [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hr, Submodule.zero_mem],
      by
        have h1 : y.1.asIdeal.comap (Ideal.Quotient.mk p.asIdeal) ≤
            q'.asIdeal.comap (Ideal.Quotient.mk p.asIdeal) := Ideal.comap_mono y.2.2
        have h2 : q'.asIdeal.comap (Ideal.Quotient.mk p.asIdeal) = q.asIdeal := by
          change (q.asIdeal.map (Ideal.Quotient.mk p.asIdeal)).comap
            (Ideal.Quotient.mk p.asIdeal) = q.asIdeal
          rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, hker_eq]
          exact sup_eq_left.mpr hpq
        rwa [h2] at h1⟩
  have hto_of : ∀ y, toQuot (ofQuot y) = y := fun y => by
    apply Subtype.ext; apply PrimeSpectrum.ext
    exact Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _
  have hof_to : ∀ x, ofQuot (toQuot x) = x := fun x => by
    apply Subtype.ext; apply PrimeSpectrum.ext
    change (x.1.asIdeal.map (Ideal.Quotient.mk p.asIdeal)).comap
      (Ideal.Quotient.mk p.asIdeal) = x.1.asIdeal
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, hker_eq]
    exact sup_eq_left.mpr x.2.1
  have hto_le : ∀ x₁ x₂ : Set.Icc p q, toQuot x₁ ≤ toQuot x₂ ↔ x₁ ≤ x₂ := by
    intro x₁ x₂
    constructor
    · intro h
      have h1 := Ideal.comap_mono (f := Ideal.Quotient.mk p.asIdeal) h
      have h2 : (toQuot x₁).1.asIdeal.comap (Ideal.Quotient.mk p.asIdeal) = x₁.1.asIdeal :=
        congrArg (fun z : Set.Icc p q => z.1.asIdeal) (hof_to x₁)
      have h3 : (toQuot x₂).1.asIdeal.comap (Ideal.Quotient.mk p.asIdeal) = x₂.1.asIdeal :=
        congrArg (fun z : Set.Icc p q => z.1.asIdeal) (hof_to x₂)
      rwa [h2, h3] at h1
    · intro h; exact Ideal.map_mono h
  have hto_inj : Function.Injective toQuot := Function.LeftInverse.injective hof_to
  let c' : Set (Set.Icc botB q') := toQuot '' c
  have hc'_max : IsMaxChain (· ≤ ·) c' := by
    constructor
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      have hxy : x ≠ y := fun h => hne (by rw [h])
      rcases hc.1 hx hy hxy with h | h
      · exact Or.inl ((hto_le _ _).mpr h)
      · exact Or.inr ((hto_le _ _).mpr h)
    · intro t ht hc't
      apply Set.Subset.antisymm hc't
      intro y hyt
      refine ⟨ofQuot y, ?_, hto_of y⟩
      by_contra hnm
      have hct : IsChain (· ≤ ·) (insert (ofQuot y) c) :=
        isChain_insert_of_comparable hc.1 fun z hz => by
          have hzt : toQuot z ∈ t := hc't ⟨z, hz, rfl⟩
          by_cases hyz : y = toQuot z
          · left; rw [hyz, hof_to]
          · rcases ht hyt hzt hyz with h | h
            · left; exact (hto_le _ _).mp (by rwa [hto_of])
            · right; exact (hto_le _ _).mp (by rwa [hto_of])
      exact hnm (hc.2 hct (Set.subset_insert _ _) ▸ Set.mem_insert _ _)
  have hc'_card := fg_domain_maxChain_encard d B hdimB q' e hdimQ' c' hc'_max
  rw [← hc'_card]
  exact (hto_inj.encard_image c).symm

/-! ### Section 2: Non-catenary rank-3 monoid algebra over Q -/

/-- The irrational linear functional b + sqrt(2) * c on Q^3. -/
def lam (v : Fin 3 → ℚ) : ℝ := (v 1 : ℝ) + Real.sqrt 2 * (v 2 : ℝ)

lemma lam_zero : lam 0 = 0 := by simp [lam]

lemma lam_add (v w : Fin 3 → ℚ) : lam (v + w) = lam v + lam w := by
  simp only [lam, Pi.add_apply, Rat.cast_add]; ring

lemma lam_sub (v w : Fin 3 → ℚ) : lam (v - w) = lam v - lam w := by
  simp only [lam, Pi.sub_apply, Rat.cast_sub]; ring

lemma lam_eq_zero_iff (v : Fin 3 → ℚ) : lam v = 0 ↔ v 1 = 0 ∧ v 2 = 0 := by
  constructor
  · intro h
    by_cases h2 : v 2 = 0
    · unfold lam at h
      rw [h2] at h
      simp only [Rat.cast_zero, mul_zero, add_zero, Rat.cast_eq_zero] at h
      exact ⟨h, h2⟩
    · exfalso
      have h2r : (v 2 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h2
      have hsqrt : Real.sqrt 2 = ((-(v 1) / (v 2) : ℚ) : ℝ) := by
        rw [Rat.cast_div, Rat.cast_neg]
        unfold lam at h
        field_simp [h2r]
        linarith
      exact irrational_sqrt_two ⟨-(v 1) / (v 2), hsqrt.symm⟩
  · rintro ⟨h1, h2⟩
    simp [lam, h1, h2]

/-- The rank-3 submonoid M = ({0} x N^2) U (Z_{>0} x V_{sqrt 2}) inside Q^3. -/
def M : AddSubmonoid (Fin 3 → ℚ) where
  carrier := {v : Fin 3 → ℚ |
    (∃ a b c : ℤ, v = ![(a : ℚ), (b : ℚ), (c : ℚ)]) ∧
    0 ≤ v 0 ∧ 0 ≤ lam v ∧ (0 < v 0 ∨ (0 ≤ v 1 ∧ 0 ≤ v 2))}
  zero_mem' := by
    refine ⟨⟨0, 0, 0, ?_⟩, le_rfl, by simp [lam_zero], Or.inr ⟨le_rfl, le_rfl⟩⟩
    funext i; fin_cases i <;> simp
  add_mem' := by
    rintro v w ⟨⟨a₁, b₁, c₁, rfl⟩, hv0, hvl, hv3⟩ ⟨⟨a₂, b₂, c₂, rfl⟩, hw0, hwl, hw3⟩
    refine ⟨⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, ?_⟩, ?_, ?_, ?_⟩
    · funext i; fin_cases i <;> simp
    · simp only [Pi.add_apply]; linarith
    · rw [lam_add]; linarith
    · rcases hv3 with hv_pos | ⟨hv1, hv2⟩
      · left; simp only [Pi.add_apply]; linarith
      · rcases hw3 with hw_pos | ⟨hw1, hw2⟩
        · left; simp only [Pi.add_apply]; linarith
        · right; simp only [Pi.add_apply]; exact ⟨by linarith, by linarith⟩

abbrev A := AddMonoidAlgebra ℚ M

/-- Helper to construct an element of M from three integers. -/
def mkM (a b c : ℤ) (ha : 0 ≤ a) (hlam : 0 ≤ (b : ℝ) + Real.sqrt 2 * (c : ℝ))
    (hcond : 0 < a ∨ (0 ≤ b ∧ 0 ≤ c)) : M :=
  ⟨![(a : ℚ), (b : ℚ), (c : ℚ)], by
    refine ⟨⟨a, b, c, rfl⟩, ?_, ?_, ?_⟩
    · simp only [Matrix.cons_val_zero]; exact_mod_cast ha
    · simpa [lam] using hlam
    · rcases hcond with h | ⟨h1, h2⟩
      · left; simp only [Matrix.cons_val_zero]; exact_mod_cast h
      · right
        exact ⟨by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; exact_mod_cast h1,
               by simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; exact_mod_cast h2⟩⟩

/-- Canonical injective ring hom A -> AddMonoidAlgebra Q (Fin 3 -> Q). -/
def embA : A →+* AddMonoidAlgebra ℚ (Fin 3 → ℚ) :=
  AddMonoidAlgebra.mapDomainRingHom ℚ M.subtype

lemma embA_injective : Function.Injective embA := by
  intro f g hfg
  apply AddMonoidAlgebra.coeff_injective
  have h1 : f.coeff.mapDomain Subtype.val = g.coeff.mapDomain Subtype.val :=
    congrArg AddMonoidAlgebra.coeff hfg
  exact Finsupp.mapDomain_injective Subtype.val_injective h1

/-- Lexicographic linear order on Fin 3 -> Q, showing AddMonoidAlgebra Q (Fin 3 -> Q) is a domain. -/
instance isDomain_monoidQ3 : IsDomain (AddMonoidAlgebra ℚ (Fin 3 → ℚ)) := by
  let e : (Fin 3 → ℚ) ≃+ Lex (Fin 3 → ℚ) :=
    { toFun := toLex
      invFun := ofLex
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let eAlg : AddMonoidAlgebra ℚ (Fin 3 → ℚ) ≃+* AddMonoidAlgebra ℚ (Lex (Fin 3 → ℚ)) :=
    AddMonoidAlgebra.mapDomainRingEquiv ℚ e
  haveI : IsDomain (AddMonoidAlgebra ℚ (Lex (Fin 3 → ℚ))) := inferInstance
  exact eAlg.toMulEquiv.isDomain (AddMonoidAlgebra ℚ (Lex (Fin 3 → ℚ)))

instance isDomain_A : IsDomain A := embA_injective.isDomain embA

/-- Linear induction principle on AddMonoidAlgebra via coeff. -/
lemma addMonoidAlgebra_induction_linear {P : A → Prop} (h0 : P 0)
    (hadd : ∀ f g, P f → P g → P (f + g))
    (hsingle : ∀ m r, P (AddMonoidAlgebra.single m r)) (f : A) : P f := by
  have h : P (AddMonoidAlgebra.ofCoeff f.coeff) := by
    induction f.coeff using Finsupp.induction_linear with
    | zero => exact h0
    | add x y ihx ihy => exact hadd _ _ ihx ihy
    | single m r => exact hsingle m r
  exact h

/-- A face F of M induces a prime ideal {f | support f.coeff disjoint from F} of A. -/
structure Face where
  carrier : Set M
  zero_mem : (0 : M) ∈ carrier
  add_mem_iff : ∀ x y : M, x + y ∈ carrier ↔ x ∈ carrier ∧ y ∈ carrier

/-- Projection ring hom A -> AddMonoidAlgebra Q (Fin 3 -> Q) killing monomials outside F. -/
def faceProj (F : Face) : A →+* AddMonoidAlgebra ℚ (Fin 3 → ℚ) :=
  AddMonoidAlgebra.liftNCRingHom
    (AddMonoidAlgebra.singleZeroRingHom (R := ℚ) (M := Fin 3 → ℚ))
    { toFun := fun m =>
        if Multiplicative.toAdd m ∈ F.carrier then
          AddMonoidAlgebra.single (Multiplicative.toAdd m).1 (1 : ℚ)
        else 0
      map_one' := by simp [F.zero_mem, AddMonoidAlgebra.one_def]
      map_mul' := fun x y => by
        simp only [toAdd_mul]
        rw [F.add_mem_iff]
        by_cases hx : Multiplicative.toAdd x ∈ F.carrier <;>
          by_cases hy : Multiplicative.toAdd y ∈ F.carrier <;>
          simp [hx, hy, AddMonoidAlgebra.single_mul_single] }
    (fun r m => by
      by_cases hm : Multiplicative.toAdd m ∈ F.carrier <;>
        simp [hm, AddMonoidAlgebra.single_mul_single, mul_comm])

lemma faceProj_single (F : Face) (m : M) (r : ℚ) :
    faceProj F (AddMonoidAlgebra.single m r) =
      if m ∈ F.carrier then AddMonoidAlgebra.single m.1 r else 0 := by
  simp only [faceProj, AddMonoidAlgebra.liftNCRingHom_single, MonoidHom.coe_mk, OneHom.coe_mk,
    toAdd_ofAdd]
  by_cases hm : m ∈ F.carrier
  · simp [hm, AddMonoidAlgebra.single_mul_single]
  · simp [hm]

lemma faceProj_apply_coeff (F : Face) (f : A) (v : Fin 3 → ℚ) :
    (faceProj F f).coeff v =
      if hv : ∃ m : M, m.1 = v ∧ m ∈ F.carrier then f.coeff hv.choose else 0 := by
  induction f using addMonoidAlgebra_induction_linear with
  | h0 =>
    simp only [map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs <;> rfl
  | hadd f₁ f₂ ih₁ ih₂ =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih₁, ih₂, AddMonoidAlgebra.coeff_add]
    split_ifs <;> simp
  | hsingle m r =>
    rw [faceProj_single]
    by_cases hm : m ∈ F.carrier
    · simp only [hm, ↓reduceIte, AddMonoidAlgebra.coeff_single]
      by_cases hmv : m.1 = v
      · have hex : ∃ m' : M, m'.1 = v ∧ m' ∈ F.carrier := ⟨m, hmv, hm⟩
        rw [dif_pos hex, hmv, Finsupp.single_eq_same]
        have hch : hex.choose = m := Subtype.ext (hex.choose_spec.1.trans hmv.symm)
        rw [hch, Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne (Ne.symm hmv)]
        split_ifs with hex
        · have hne : m ≠ hex.choose := fun h => hmv (h ▸ hex.choose_spec.1)
          exact (Finsupp.single_eq_of_ne hne.symm).symm
        · rfl
    · simp only [hm, ↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
        AddMonoidAlgebra.coeff_single]
      split_ifs with hex
      · have hne : m ≠ hex.choose := fun h => hm (h ▸ hex.choose_spec.2)
        exact (Finsupp.single_eq_of_ne hne.symm).symm
      · rfl

def faceIdeal (F : Face) : Ideal A := RingHom.ker (faceProj F)

instance faceIdeal_isPrime (F : Face) : (faceIdeal F).IsPrime :=
  RingHom.ker_isPrime (faceProj F)

lemma mem_faceIdeal_iff (F : Face) (f : A) :
    f ∈ faceIdeal F ↔ ∀ m ∈ f.coeff.support, m ∉ F.carrier := by
  change faceProj F f = 0 ↔ _
  constructor
  · intro h0 m hm hmF
    have hv := congrArg (fun g : AddMonoidAlgebra ℚ (Fin 3 → ℚ) => g.coeff m.1) h0
    rw [faceProj_apply_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hv
    have hex : ∃ m' : M, m'.1 = m.1 ∧ m' ∈ F.carrier := ⟨m, rfl, hmF⟩
    rw [dif_pos hex] at hv
    have hch : hex.choose = m := Subtype.ext hex.choose_spec.1
    rw [hch] at hv
    exact Finsupp.mem_support_iff.mp hm hv
  · intro hall
    apply AddMonoidAlgebra.coeff_injective
    ext v
    rw [faceProj_apply_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs with hex
    · by_contra hne
      exact hall hex.choose (Finsupp.mem_support_iff.mpr hne) hex.choose_spec.2
    · rfl

lemma single_mem_faceIdeal_iff (F : Face) (m : M) {r : ℚ} (hr : r ≠ 0) :
    AddMonoidAlgebra.single m r ∈ faceIdeal F ↔ m ∉ F.carrier := by
  rw [mem_faceIdeal_iff, AddMonoidAlgebra.coeff_single, Finsupp.support_single_ne_zero m hr]
  simp

/-- Four explicit faces of M. -/
def faceYZ : Face where
  carrier := {m : M | m.1 0 = 0}
  zero_mem := rfl
  add_mem_iff := fun x y => by
    change x.1 0 + y.1 0 = 0 ↔ x.1 0 = 0 ∧ y.1 0 = 0
    have hx := x.2.2.1
    have hy := y.2.2.1
    constructor
    · intro h; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩; linarith

def faceZ : Face where
  carrier := {m : M | m.1 0 = 0 ∧ m.1 1 = 0}
  zero_mem := ⟨rfl, rfl⟩
  add_mem_iff := fun x y => by
    change (x.1 0 + y.1 0 = 0 ∧ x.1 1 + y.1 1 = 0) ↔
      (x.1 0 = 0 ∧ x.1 1 = 0) ∧ (y.1 0 = 0 ∧ y.1 1 = 0)
    have hx0 := x.2.2.1
    have hy0 := y.2.2.1
    constructor
    · rintro ⟨h0, h1⟩
      have hx0' : x.1 0 = 0 := by linarith
      have hy0' : y.1 0 = 0 := by linarith
      have hx1 : 0 ≤ x.1 1 := (x.2.2.2.2.resolve_left (by linarith)).1
      have hy1 : 0 ≤ y.1 1 := (y.2.2.2.2.resolve_left (by linarith)).1
      exact ⟨⟨hx0', by linarith⟩, ⟨hy0', by linarith⟩⟩
    · rintro ⟨⟨hx0', hx1'⟩, ⟨hy0', hy1'⟩⟩
      exact ⟨by linarith, by linarith⟩

def faceZero : Face where
  carrier := {0}
  zero_mem := rfl
  add_mem_iff := fun x y => by
    change x + y = 0 ↔ x = 0 ∧ y = 0
    constructor
    · intro h
      have h0 : x.1 0 + y.1 0 = 0 := congrArg (fun m : M => m.1 0) h
      have hx0 : x.1 0 = 0 := by linarith [x.2.2.1, y.2.2.1]
      have hy0 : y.1 0 = 0 := by linarith [x.2.2.1, y.2.2.1]
      have hlam : lam x.1 + lam y.1 = 0 := by
        rw [← lam_add]
        have : x.1 + y.1 = 0 := congrArg Subtype.val h
        rw [this, lam_zero]
      have hxl : lam x.1 = 0 := by linarith [x.2.2.2.1, y.2.2.2.1]
      have hyl : lam y.1 = 0 := by linarith [x.2.2.2.1, y.2.2.2.1]
      obtain ⟨hx1, hx2⟩ := (lam_eq_zero_iff x.1).mp hxl
      obtain ⟨hy1, hy2⟩ := (lam_eq_zero_iff y.1).mp hyl
      constructor <;> (apply Subtype.ext; funext i; fin_cases i <;> assumption)
    · rintro ⟨rfl, rfl⟩; simp

def faceX : Face where
  carrier := {m : M | m.1 1 = 0 ∧ m.1 2 = 0}
  zero_mem := ⟨rfl, rfl⟩
  add_mem_iff := fun x y => by
    change (x.1 1 + y.1 1 = 0 ∧ x.1 2 + y.1 2 = 0) ↔
      (x.1 1 = 0 ∧ x.1 2 = 0) ∧ (y.1 1 = 0 ∧ y.1 2 = 0)
    constructor
    · rintro ⟨h1, h2⟩
      have hlam : lam x.1 + lam y.1 = 0 := by
        rw [← lam_add]
        exact (lam_eq_zero_iff (x.1 + y.1)).mpr ⟨h1, h2⟩
      have hxl : lam x.1 = 0 := by linarith [x.2.2.2.1, y.2.2.2.1]
      have hyl : lam y.1 = 0 := by linarith [x.2.2.2.1, y.2.2.2.1]
      exact ⟨(lam_eq_zero_iff x.1).mp hxl, (lam_eq_zero_iff y.1).mp hyl⟩
    · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      exact ⟨by linarith, by linarith⟩

/-- Key generators of M: X = (1,0,0), Y = (0,1,0), Z = (0,0,1). -/
def mX : M := mkM 1 0 0 (by omega) (by norm_num) (Or.inl (by omega))
def mY : M := mkM 0 1 0 (by omega) (by norm_num) (Or.inr ⟨by omega, by omega⟩)
def mZ : M := mkM 0 0 1 (by omega) (by positivity) (Or.inr ⟨by omega, by omega⟩)

def pBot : PrimeSpectrum A := ⟨⊥, Ideal.isPrime_bot⟩
def pIX : PrimeSpectrum A := ⟨faceIdeal faceYZ, faceIdeal_isPrime faceYZ⟩
def pQ2 : PrimeSpectrum A := ⟨faceIdeal faceZ, faceIdeal_isPrime faceZ⟩
def pMax : PrimeSpectrum A := ⟨faceIdeal faceZero, faceIdeal_isPrime faceZero⟩
def pP1 : PrimeSpectrum A := ⟨faceIdeal faceX, faceIdeal_isPrime faceX⟩

lemma pBot_lt_pIX : pBot < pIX := by
  refine lt_of_le_of_ne bot_le ?_
  intro h
  have hmem : AddMonoidAlgebra.single mX (1 : ℚ) ∈ faceIdeal faceYZ := by
    rw [single_mem_faceIdeal_iff _ _ one_ne_zero]
    simp [faceYZ, mX, mkM]
  have h0 : AddMonoidAlgebra.single mX (1 : ℚ) = 0 := by
    have : AddMonoidAlgebra.single mX (1 : ℚ) ∈ (⊥ : Ideal A) := by
      change AddMonoidAlgebra.single mX (1 : ℚ) ∈ pBot.asIdeal
      rw [h]; exact hmem
    exact Ideal.mem_bot.mp this
  exact one_ne_zero (α := ℚ) (by simpa using congrArg (fun f : A => f.coeff mX) h0)

lemma pIX_lt_pQ2 : pIX < pQ2 := by
  refine lt_of_le_of_ne (fun f hf => by
    change f ∈ faceIdeal faceYZ at hf
    change f ∈ faceIdeal faceZ
    rw [mem_faceIdeal_iff] at hf ⊢
    exact fun m hm hmZ => hf m hm hmZ.1) ?_
  intro h
  have hmem : AddMonoidAlgebra.single mY (1 : ℚ) ∈ faceIdeal faceZ := by
    rw [single_mem_faceIdeal_iff _ _ one_ne_zero]
    simp [faceZ, mY, mkM]
  have hnm : AddMonoidAlgebra.single mY (1 : ℚ) ∉ faceIdeal faceYZ := by
    rw [single_mem_faceIdeal_iff _ _ one_ne_zero]
    simp [faceYZ, mY, mkM]
  exact hnm (by change _ ∈ pIX.asIdeal; rw [h]; exact hmem)

lemma pQ2_lt_pMax : pQ2 < pMax := by
  refine lt_of_le_of_ne (fun f hf => by
    change f ∈ faceIdeal faceZ at hf
    change f ∈ faceIdeal faceZero
    rw [mem_faceIdeal_iff] at hf ⊢
    intro m hm hm0
    have hm0' : m = 0 := hm0
    exact hf m hm (hm0' ▸ faceZ.zero_mem)) ?_
  intro h
  have hmem : AddMonoidAlgebra.single mZ (1 : ℚ) ∈ faceIdeal faceZero := by
    rw [single_mem_faceIdeal_iff _ _ one_ne_zero]
    intro h0
    have h2 : (mZ : Fin 3 → ℚ) 2 = 0 := congrArg (fun m : M => m.1 2) h0
    simp [mZ, mkM] at h2
  have hnm : AddMonoidAlgebra.single mZ (1 : ℚ) ∉ faceIdeal faceZ := by
    rw [single_mem_faceIdeal_iff _ _ one_ne_zero]
    simp [faceZ, mZ, mkM]
  exact hnm (by change _ ∈ pQ2.asIdeal; rw [h]; exact hmem)

lemma pBot_lt_pP1 : pBot < pP1 := by
  refine lt_of_le_of_ne bot_le ?_
  intro h
  have hmem : AddMonoidAlgebra.single mY (1 : ℚ) ∈ faceIdeal faceX := by
    rw [single_mem_faceIdeal_iff _ _ one_ne_zero]
    simp [faceX, mY, mkM]
  have h0 : AddMonoidAlgebra.single mY (1 : ℚ) = 0 := by
    have : AddMonoidAlgebra.single mY (1 : ℚ) ∈ pBot.asIdeal := by rw [h]; exact hmem
    exact Ideal.mem_bot.mp this
  exact one_ne_zero (α := ℚ) (by simpa using congrArg (fun f : A => f.coeff mY) h0)

lemma pP1_lt_pMax : pP1 < pMax := by
  refine lt_of_le_of_ne (fun f hf => by
    change f ∈ faceIdeal faceX at hf
    change f ∈ faceIdeal faceZero
    rw [mem_faceIdeal_iff] at hf ⊢
    intro m hm hm0
    have hm0' : m = 0 := hm0
    exact hf m hm (hm0' ▸ faceX.zero_mem)) ?_
  intro h
  have hmem : AddMonoidAlgebra.single mX (1 : ℚ) ∈ faceIdeal faceZero := by
    rw [single_mem_faceIdeal_iff _ _ one_ne_zero]
    intro h0
    have h0' : (mX : Fin 3 → ℚ) 0 = 0 := congrArg (fun m : M => m.1 0) h0
    simp [mX, mkM] at h0'
  have hnm : AddMonoidAlgebra.single mX (1 : ℚ) ∉ faceIdeal faceX := by
    rw [single_mem_faceIdeal_iff _ _ one_ne_zero]
    simp [faceX, mX, mkM]
  exact hnm (by change _ ∈ pP1.asIdeal; rw [h]; exact hmem)

/-- Projection A -> Q[X] killing P1 and mapping m_M to (X). -/
def projX : A →+* Polynomial ℚ :=
  AddMonoidAlgebra.liftNCRingHom Polynomial.C
    { toFun := fun m =>
        if Multiplicative.toAdd m ∈ faceX.carrier then
          Polynomial.X ^ ((Multiplicative.toAdd m).1 0).num.toNat
        else 0
      map_one' := by simp [faceX.zero_mem]
      map_mul' := fun x y => by
        simp only [toAdd_mul]
        rw [faceX.add_mem_iff]
        by_cases hx : Multiplicative.toAdd x ∈ faceX.carrier <;>
          by_cases hy : Multiplicative.toAdd y ∈ faceX.carrier
        · simp only [hx, hy, and_self, ↓reduceIte, ← pow_add]
          congr 1
          obtain ⟨ax, bx, cx, hxe⟩ := (Multiplicative.toAdd x).2.1
          obtain ⟨ay, by_, cy, hye⟩ := (Multiplicative.toAdd y).2.1
          have hx0 : (Multiplicative.toAdd x).1 0 = (ax : ℚ) := by rw [hxe]; simp
          have hy0 : (Multiplicative.toAdd y).1 0 = (ay : ℚ) := by rw [hye]; simp
          have hax : 0 ≤ ax := by exact_mod_cast (hx0 ▸ (Multiplicative.toAdd x).2.2.1)
          have hay : 0 ≤ ay := by exact_mod_cast (hy0 ▸ (Multiplicative.toAdd y).2.2.1)
          have hxy0 : (Multiplicative.toAdd x + Multiplicative.toAdd y).1 0 = ((ax + ay : ℤ) : ℚ) := by
            change (Multiplicative.toAdd x).1 0 + (Multiplicative.toAdd y).1 0 = _
            rw [hx0, hy0]; push_cast; rfl
          rw [hx0, hy0, hxy0, Rat.num_intCast, Rat.num_intCast, Rat.num_intCast]
          omega
        · simp [hx, hy]
        · simp [hx, hy]
        · simp [hx, hy] }
    (fun _ _ => Commute.all _ _)

lemma projX_single (m : M) (r : ℚ) :
    projX (AddMonoidAlgebra.single m r) =
      if m ∈ faceX.carrier then Polynomial.C r * Polynomial.X ^ (m.1 0).num.toNat else 0 := by
  simp only [projX, AddMonoidAlgebra.liftNCRingHom_single, MonoidHom.coe_mk, OneHom.coe_mk,
    toAdd_ofAdd]
  by_cases hm : m ∈ faceX.carrier <;> simp [hm]

lemma projX_surjective : Function.Surjective projX := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨f₁, rfl⟩ := ih₁
    obtain ⟨f₂, rfl⟩ := ih₂
    exact ⟨f₁ + f₂, map_add projX f₁ f₂⟩
  | monomial k r =>
    let mk : M := mkM (k : ℤ) 0 0 (Int.natCast_nonneg k) (by norm_num) (Or.inr ⟨le_rfl, le_rfl⟩)
    refine ⟨AddMonoidAlgebra.single mk r, ?_⟩
    rw [projX_single]
    have hmem : mk ∈ faceX.carrier := by simp [faceX, mk, mkM]
    rw [if_pos hmem]
    have hnum : (mk.1 0).num.toNat = k := by
      have : mk.1 0 = ((k : ℤ) : ℚ) := by simp [mk, mkM]
      rw [this, Rat.num_intCast]
      omega
    rw [hnum, Polynomial.C_mul_X_pow_eq_monomial]

lemma projX_coeff (f : A) (k : ℕ) :
    (projX f).coeff k =
      f.coeff (mkM (k : ℤ) 0 0 (Int.natCast_nonneg k) (by norm_num) (Or.inr ⟨le_rfl, le_rfl⟩)) := by
  let mk : M := mkM (k : ℤ) 0 0 (Int.natCast_nonneg k) (by norm_num) (Or.inr ⟨le_rfl, le_rfl⟩)
  induction f using addMonoidAlgebra_induction_linear with
  | h0 => simp
  | hadd f₁ f₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | hsingle m r =>
    rw [projX_single]
    by_cases hm : m ∈ faceX.carrier
    · rw [if_pos hm, Polynomial.coeff_C_mul_X_pow]
      obtain ⟨a, b, c, hme⟩ := m.2.1
      have ha0 : 0 ≤ a := by
        have : m.1 0 = (a : ℚ) := by rw [hme]; simp
        exact_mod_cast (this ▸ m.2.2.1)
      have hb0 : b = 0 := by
        have : m.1 1 = (b : ℚ) := by rw [hme]; simp
        exact_mod_cast (this ▸ hm.1)
      have hc0 : c = 0 := by
        have : m.1 2 = (c : ℚ) := by rw [hme]; simp
        exact_mod_cast (this ▸ hm.2)
      have hnum : (m.1 0).num.toNat = a.toNat := by
        have : m.1 0 = (a : ℚ) := by rw [hme]; simp
        rw [this, Rat.num_intCast]
      rw [hnum]
      by_cases hka : k = a.toNat
      · rw [if_pos hka]
        have hmeq : m = mk := by
          apply Subtype.ext; funext i
          rw [hme, hb0, hc0]
          fin_cases i
          · simp only [mk, mkM, Matrix.cons_val_zero]
            have : a = (k : ℤ) := by omega
            rw [this]
          · simp [mk, mkM]
          · simp [mk, mkM]
        rw [hmeq, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      · rw [if_neg hka]
        have hmne : m ≠ mk := by
          intro h
          have h0 : m.1 0 = mk.1 0 := congrArg (fun z : M => z.1 0) h
          rw [hme] at h0
          simp only [mk, mkM, Matrix.cons_val_zero] at h0
          have : a = (k : ℤ) := by exact_mod_cast h0
          omega
        rw [AddMonoidAlgebra.coeff_single]
        exact (Finsupp.single_eq_of_ne hmne.symm).symm
    · rw [if_neg hm, Polynomial.coeff_zero, AddMonoidAlgebra.coeff_single]
      have hmne : m ≠ mk := fun h => hm (h ▸ by simp [faceX, mk, mkM])
      exact (Finsupp.single_eq_of_ne hmne.symm).symm

lemma ker_projX : RingHom.ker projX = pP1.asIdeal := by
  ext f
  rw [RingHom.mem_ker]
  change projX f = 0 ↔ f ∈ faceIdeal faceX
  rw [mem_faceIdeal_iff]
  constructor
  · intro h0 m hm hmF
    obtain ⟨a, b, c, hme⟩ := m.2.1
    have ha0 : 0 ≤ a := by
      have : m.1 0 = (a : ℚ) := by rw [hme]; simp
      exact_mod_cast (this ▸ m.2.2.1)
    have hb0 : b = 0 := by
      have : m.1 1 = (b : ℚ) := by rw [hme]; simp
      exact_mod_cast (this ▸ hmF.1)
    have hc0 : c = 0 := by
      have : m.1 2 = (c : ℚ) := by rw [hme]; simp
      exact_mod_cast (this ▸ hmF.2)
    have hcoeff := congrArg (fun p : Polynomial ℚ => p.coeff a.toNat) h0
    rw [projX_coeff, Polynomial.coeff_zero] at hcoeff
    have hmeq : mkM (a.toNat : ℤ) 0 0 (Int.natCast_nonneg _) (by norm_num)
        (Or.inr ⟨le_rfl, le_rfl⟩) = m := by
      apply Subtype.ext; funext i
      rw [hme, hb0, hc0]
      fin_cases i
      · simp only [mkM, Matrix.cons_val_zero]
        have : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha0
        rw [this]
      · simp [mkM]
      · simp [mkM]
    rw [hmeq] at hcoeff
    exact Finsupp.mem_support_iff.mp hm hcoeff
  · intro hall
    ext k
    rw [projX_coeff, Polynomial.coeff_zero]
    by_contra hne
    exact hall _ (Finsupp.mem_support_iff.mpr hne) (by simp [faceX, mkM])

lemma projX_pMax : pMax.asIdeal.map projX = Ideal.span {Polynomial.X} := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro f hf
    change projX f ∈ Ideal.span {Polynomial.X}
    rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, projX_coeff]
    have h0 : mkM (0 : ℕ) 0 0 (Int.natCast_nonneg 0) (by norm_num) (Or.inr ⟨le_rfl, le_rfl⟩) = 0 := by
      apply Subtype.ext; funext i; fin_cases i <;> simp [mkM]
    rw [h0]
    by_contra hne
    exact (mem_faceIdeal_iff faceZero f).mp hf 0 (Finsupp.mem_support_iff.mpr hne) rfl
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    have hmemX : AddMonoidAlgebra.single mX (1 : ℚ) ∈ pMax.asIdeal := by
      change AddMonoidAlgebra.single mX (1 : ℚ) ∈ faceIdeal faceZero
      rw [single_mem_faceIdeal_iff _ _ one_ne_zero]
      intro h0
      have : (mX : Fin 3 → ℚ) 0 = 0 := congrArg (fun m : M => m.1 0) h0
      simp [mX, mkM] at this
    have hprojX : projX (AddMonoidAlgebra.single mX (1 : ℚ)) = Polynomial.X := by
      rw [projX_single, if_pos (by simp [faceX, mX, mkM])]
      have h1 : (mX.1 0).num.toNat = 1 := by
        have : mX.1 0 = ((1 : ℤ) : ℚ) := by simp [mX, mkM]
        rw [this, Rat.num_intCast]; rfl
      simp [h1]
    rw [← hprojX]
    exact Ideal.mem_map_of_mem projX hmemX

/-- No prime ideal lies strictly between P1 and m_M. -/
lemma no_prime_between_pP1_pMax (P : PrimeSpectrum A) (h1 : pP1 < P) (h2 : P ≤ pMax) :
    P = pMax := by
  haveI : P.asIdeal.IsPrime := P.isPrime
  have hker : RingHom.ker projX ≤ P.asIdeal := by rw [ker_projX]; exact le_of_lt h1
  let Q : Ideal (Polynomial ℚ) := P.asIdeal.map projX
  haveI hQ_prime : Q.IsPrime := Ideal.map_isPrime_of_surjective projX_surjective hker
  have hQ_ne : Q ≠ ⊥ := by
    intro h0
    have hcomap : Q.comap projX = P.asIdeal := by
      rw [Ideal.comap_map_of_surjective _ projX_surjective, ← RingHom.ker_eq_comap_bot]
      exact sup_eq_left.mpr hker
    have hPe : P.asIdeal = pP1.asIdeal := by
      rw [← hcomap, h0, ← RingHom.ker_eq_comap_bot, ker_projX]
    exact ne_of_lt h1 (PrimeSpectrum.ext hPe.symm)
  have hQ_max : Q.IsMaximal := Ideal.IsPrime.isMaximal hQ_prime hQ_ne
  have hQ_le : Q ≤ Ideal.span {Polynomial.X} := by
    rw [← projX_pMax]; exact Ideal.map_mono h2
  have hX_ne_top : (Ideal.span {Polynomial.X} : Ideal (Polynomial ℚ)) ≠ ⊤ := by
    intro htop
    have h1 := Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : Polynomial ℚ) ∈ _)
    exact Polynomial.not_isUnit_X (isUnit_of_dvd_one h1)
  have hQ_eq : Q = Ideal.span {Polynomial.X} := hQ_max.eq_of_le hX_ne_top hQ_le
  apply PrimeSpectrum.ext
  have hcomapP : Q.comap projX = P.asIdeal := by
    rw [Ideal.comap_map_of_surjective _ projX_surjective, ← RingHom.ker_eq_comap_bot]
    exact sup_eq_left.mpr hker
  have hcomapMax : (pMax.asIdeal.map projX).comap projX = pMax.asIdeal := by
    rw [Ideal.comap_map_of_surjective _ projX_surjective, ← RingHom.ker_eq_comap_bot]
    exact sup_eq_left.mpr (by rw [ker_projX]; exact le_of_lt pP1_lt_pMax)
  rw [← hcomapP, hQ_eq, ← projX_pMax, hcomapMax]

/-- No prime ideal lies strictly between bot and P1 (via lam-minimum, X^2-factoring, and Archimedean). -/
lemma no_prime_between_pBot_pP1 (P : PrimeSpectrum A) (h1 : pBot < P) (h2 : P ≤ pP1) :
    P = pP1 := by
  haveI : P.asIdeal.IsPrime := P.isPrime
  have hP_ne : P.asIdeal ≠ ⊥ := fun h => ne_of_lt h1 (PrimeSpectrum.ext h.symm)
  obtain ⟨f, hf_mem, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP_ne
  have hf_P1 : f ∈ faceIdeal faceX := h2 hf_mem
  have hfc_ne : f.coeff ≠ 0 := fun h => hf_ne (AddMonoidAlgebra.coeff_injective h)
  have hsupp_ne : f.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hfc_ne
  obtain ⟨m₀, hm₀_supp, hm₀_min⟩ :=
    Finset.exists_min_image f.coeff.support (fun m : M => lam m.1) hsupp_ne
  have hm₀_notF : m₀ ∉ faceX.carrier := (mem_faceIdeal_iff faceX f).mp hf_P1 m₀ hm₀_supp
  have hlam₀_pos : 0 < lam m₀.1 := by
    refine lt_of_le_of_ne m₀.2.2.2.1 ?_
    intro h0
    exact hm₀_notF ((lam_eq_zero_iff m₀.1).mp h0.symm)
  obtain ⟨a₀, b₀, c₀, hm₀_eq⟩ := m₀.2.1
  have hlam_bc0 : (b₀ : ℝ) + Real.sqrt 2 * (c₀ : ℝ) = lam m₀.1 := by
    simp [lam, hm₀_eq]
  let mBase : M := mkM 1 b₀ c₀ (by omega) (by linarith) (Or.inl (by omega))
  have hmX_val : mX.1 = ![(1 : ℚ), 0, 0] := rfl
  have hmBase_val : mBase.1 = ![(1 : ℚ), (b₀ : ℚ), (c₀ : ℚ)] := rfl
  have hdiff_mem : ∀ m ∈ f.coeff.support,
      m.1 + mX.1 + mX.1 - mBase.1 ∈ M := by
    intro m hm
    obtain ⟨am, bm, cm, hme⟩ := m.2.1
    have ham : 0 ≤ am := by
      have : m.1 0 = (am : ℚ) := by rw [hme]; simp
      exact_mod_cast (this ▸ m.2.2.1)
    have hlam_le : lam m₀.1 ≤ lam m.1 := hm₀_min m hm
    have hcoord0 : (m.1 + mX.1 + mX.1 - mBase.1) 0 = (am : ℚ) + 1 := by
      simp only [Pi.sub_apply, Pi.add_apply, hme, hmX_val, hmBase_val, Matrix.cons_val_zero]; ring
    refine ⟨⟨am + 1, bm - b₀, cm - c₀, ?_⟩, ?_, ?_, Or.inl ?_⟩
    · funext i; fin_cases i
      · simp only [Pi.sub_apply, Pi.add_apply, hme, hmX_val, hmBase_val, Matrix.cons_val_zero]
        push_cast; ring
      · simp only [Pi.sub_apply, Pi.add_apply, hme, hmX_val, hmBase_val, Matrix.cons_val_one,
          Matrix.cons_val_zero]
        push_cast; ring
      · simp only [Pi.sub_apply, Pi.add_apply, hme, hmX_val, hmBase_val, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        push_cast; ring
    · rw [hcoord0]
      have : (0 : ℚ) ≤ (am : ℚ) := by exact_mod_cast ham
      linarith
    · rw [lam_sub, lam_add, lam_add]
      have hXlam : lam mX.1 = 0 := by simp [lam, hmX_val]
      have hBlam : lam mBase.1 = lam m₀.1 := by simp [lam, hmBase_val, hlam_bc0]
      linarith
    · rw [hcoord0]
      have : (0 : ℚ) ≤ (am : ℚ) := by exact_mod_cast ham
      linarith
  let shiftM (m : M) (hm : m ∈ f.coeff.support) : M :=
    ⟨m.1 + mX.1 + mX.1 - mBase.1, hdiff_mem m hm⟩
  let u : A := ∑ m ∈ f.coeff.support.attach, AddMonoidAlgebra.single (shiftM m.1 m.2) (f.coeff m.1)
  have hfactor : AddMonoidAlgebra.single mX (1 : ℚ) * (AddMonoidAlgebra.single mX (1 : ℚ) * f) =
      AddMonoidAlgebra.single mBase (1 : ℚ) * u := by
    have hf_sum : f = ∑ m ∈ f.coeff.support.attach, AddMonoidAlgebra.single m.1 (f.coeff m.1) := by
      apply AddMonoidAlgebra.coeff_injective
      rw [AddMonoidAlgebra.coeff_sum]
      simp only [AddMonoidAlgebra.coeff_single]
      rw [Finset.sum_attach (f := fun m : M => Finsupp.single m (f.coeff m))]
      exact (Finsupp.sum_single f.coeff).symm
    conv_lhs => rw [hf_sum]
    simp only [u, Finset.mul_sum, AddMonoidAlgebra.single_mul_single, one_mul]
    refine Finset.sum_congr rfl fun ⟨m, hm⟩ _ => ?_
    congr 1
    apply Subtype.ext
    change mX.1 + (mX.1 + m.1) = mBase.1 + (m.1 + mX.1 + mX.1 - mBase.1)
    abel
  have hu_not_P1 : u ∉ pP1.asIdeal := by
    intro huP1
    let target : M := shiftM m₀ hm₀_supp
    have htarget_in_F : target ∈ faceX.carrier := by
      simp only [faceX, target, shiftM, Set.mem_setOf_eq, Pi.sub_apply, Pi.add_apply,
        hm₀_eq, hmX_val, hmBase_val, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]
      exact ⟨by ring, by ring⟩
    have hcoeff_u : u.coeff target = f.coeff m₀ := by
      simp only [u, AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply,
        AddMonoidAlgebra.coeff_single]
      rw [Finset.sum_eq_single ⟨m₀, hm₀_supp⟩]
      · exact Finsupp.single_eq_same
      · rintro ⟨m, hm⟩ _ hne
        apply Finsupp.single_eq_of_ne
        intro heq
        apply hne
        apply Subtype.ext
        have hv : m.1 + mX.1 + mX.1 - mBase.1 = m₀.1 + mX.1 + mX.1 - mBase.1 :=
          congrArg Subtype.val heq.symm
        have hm_eq : m.1 = m₀.1 := by
          have := congrArg (fun z => z + mBase.1 - mX.1 - mX.1) hv
          simpa [add_sub_cancel_right, sub_add_cancel] using this
        exact Subtype.ext hm_eq
      · intro h; exact absurd (Finset.mem_attach _ ⟨m₀, hm₀_supp⟩) h
    have hsupp_t : target ∈ u.coeff.support := by
      rw [Finsupp.mem_support_iff, hcoeff_u]
      exact Finsupp.mem_support_iff.mp hm₀_supp
    exact (mem_faceIdeal_iff faceX u).mp huP1 target hsupp_t htarget_in_F
  have hu_not_P : u ∉ P.asIdeal := fun h => hu_not_P1 (h2 h)
  have hprod_in_P : AddMonoidAlgebra.single mBase (1 : ℚ) * u ∈ P.asIdeal := by
    rw [← hfactor]
    exact P.asIdeal.mul_mem_left _ (P.asIdeal.mul_mem_left _ hf_mem)
  have hmBase_in_P : AddMonoidAlgebra.single mBase (1 : ℚ) ∈ P.asIdeal :=
    (P.isPrime.mem_or_mem hprod_in_P).resolve_right hu_not_P
  have hX_not_P : AddMonoidAlgebra.single mX (1 : ℚ) ∉ P.asIdeal := by
    intro hXP
    have hXP1 : AddMonoidAlgebra.single mX (1 : ℚ) ∈ faceIdeal faceX := h2 hXP
    rw [single_mem_faceIdeal_iff _ _ one_ne_zero] at hXP1
    exact hXP1 (by simp [faceX, mX, mkM])
  have hmon_in_P : ∀ w : M, w ∉ faceX.carrier → AddMonoidAlgebra.single w (1 : ℚ) ∈ P.asIdeal := by
    intro w hw
    have hlamw : 0 < lam w.1 := by
      refine lt_of_le_of_ne w.2.2.2.1 ?_
      intro h0
      exact hw ((lam_eq_zero_iff w.1).mp h0.symm)
    obtain ⟨N, hN⟩ := exists_nat_gt (lam m₀.1 / lam w.1)
    let N' := N + 1
    have hN'_lam : lam m₀.1 < (N' : ℝ) * lam w.1 := by
      have h1 : lam m₀.1 / lam w.1 < (N' : ℝ) := lt_trans hN (by norm_cast; omega)
      exact (div_lt_iff₀ hlamw).mp h1
    obtain ⟨aw, bw, cw, hwe⟩ := w.2.1
    have haw : 0 ≤ aw := by
      have : w.1 0 = (aw : ℚ) := by rw [hwe]; simp
      exact_mod_cast (this ▸ w.2.2.1)
    have hrem0 : ((N' • w.1) + mX.1 + mX.1 - mBase.1) 0 = (N' : ℚ) * (aw : ℚ) + 1 := by
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, hwe, hmX_val, hmBase_val]
      simp [nsmul_eq_mul]
    have hrem_mem : (N' • w.1) + mX.1 + mX.1 - mBase.1 ∈ M := by
      refine ⟨⟨(N' : ℤ) * aw + 1, (N' : ℤ) * bw - b₀, (N' : ℤ) * cw - c₀, ?_⟩, ?_, ?_, Or.inl ?_⟩
      · funext i; fin_cases i
        · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, hwe, hmX_val, hmBase_val]
          simp [nsmul_eq_mul]
        · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, hwe, hmX_val, hmBase_val]
          simp [nsmul_eq_mul]
        · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, hwe, hmX_val, hmBase_val]
          simp [nsmul_eq_mul]
      · rw [hrem0]
        have : (0 : ℚ) ≤ (aw : ℚ) := by exact_mod_cast haw
        have : (0 : ℚ) ≤ (N' : ℚ) := Nat.cast_nonneg N'
        nlinarith
      · rw [lam_sub, lam_add, lam_add]
        have hXlam : lam mX.1 = 0 := by simp [lam, hmX_val]
        have hBlam : lam mBase.1 = lam m₀.1 := by simp [lam, hmBase_val, hlam_bc0]
        have hNw : lam (N' • w.1) = (N' : ℝ) * lam w.1 := by
          simp only [lam, Pi.smul_apply, nsmul_eq_mul, Rat.cast_mul, Rat.cast_natCast]; ring
        linarith
      · rw [hrem0]
        have : (0 : ℚ) ≤ (aw : ℚ) := by exact_mod_cast haw
        have : (0 : ℚ) ≤ (N' : ℚ) := Nat.cast_nonneg N'
        nlinarith
    let mRem : M := ⟨(N' • w.1) + mX.1 + mX.1 - mBase.1, hrem_mem⟩
    have hpow_single : (AddMonoidAlgebra.single w (1 : ℚ)) ^ N' =
        AddMonoidAlgebra.single (N' • w) (1 : ℚ) := by
      induction N' with
      | zero => simp [AddMonoidAlgebra.one_def]
      | succ k ih =>
        rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul, succ_nsmul]
    have hmul_eq : AddMonoidAlgebra.single mX (1 : ℚ) *
        (AddMonoidAlgebra.single mX (1 : ℚ) * (AddMonoidAlgebra.single w (1 : ℚ)) ^ N') =
        AddMonoidAlgebra.single mBase (1 : ℚ) * AddMonoidAlgebra.single mRem (1 : ℚ) := by
      rw [hpow_single, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.single_mul_single]
      simp only [one_mul]
      congr 1
      apply Subtype.ext
      change mX.1 + (mX.1 + N' • w.1) = mBase.1 + (N' • w.1 + mX.1 + mX.1 - mBase.1)
      abel
    have hmem_mul : AddMonoidAlgebra.single mX (1 : ℚ) *
        (AddMonoidAlgebra.single mX (1 : ℚ) * (AddMonoidAlgebra.single w (1 : ℚ)) ^ N') ∈ P.asIdeal := by
      rw [hmul_eq]
      exact P.asIdeal.mul_mem_right _ hmBase_in_P
    have hmem2 : AddMonoidAlgebra.single mX (1 : ℚ) * (AddMonoidAlgebra.single w (1 : ℚ)) ^ N' ∈ P.asIdeal :=
      (P.isPrime.mem_or_mem hmem_mul).resolve_left hX_not_P
    have hmem_pow : (AddMonoidAlgebra.single w (1 : ℚ)) ^ N' ∈ P.asIdeal :=
      (P.isPrime.mem_or_mem hmem2).resolve_left hX_not_P
    exact P.isPrime.mem_of_pow_mem N' hmem_pow
  apply le_antisymm h2
  intro g hg
  have hg_sum : g = ∑ m ∈ g.coeff.support, AddMonoidAlgebra.single m (g.coeff m) := by
    apply AddMonoidAlgebra.coeff_injective
    rw [AddMonoidAlgebra.coeff_sum]
    simp only [AddMonoidAlgebra.coeff_single]
    exact (Finsupp.sum_single g.coeff).symm
  rw [hg_sum]
  apply Submodule.sum_mem
  intro m hm
  have hsingle : AddMonoidAlgebra.single m (g.coeff m) =
      AddMonoidAlgebra.single 0 (g.coeff m) * AddMonoidAlgebra.single m (1 : ℚ) := by
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  rw [hsingle]
  exact P.asIdeal.mul_mem_left _ (hmon_in_P m ((mem_faceIdeal_iff faceX g).mp hg m hm))

/-- Therefore A = Q[M] is not catenary. -/
theorem not_isCatenary_A : ¬ IsCatenary A := by
  intro hcat
  have hbot_le : pBot ≤ pMax := bot_le
  obtain ⟨n, hn⟩ := hcat pBot pMax hbot_le
  let e0 : Set.Icc pBot pMax := ⟨pBot, le_rfl, hbot_le⟩
  let e1 : Set.Icc pBot pMax :=
    ⟨pIX, le_of_lt pBot_lt_pIX, le_trans (le_of_lt pIX_lt_pQ2) (le_of_lt pQ2_lt_pMax)⟩
  let e2 : Set.Icc pBot pMax :=
    ⟨pQ2, le_trans (le_of_lt pBot_lt_pIX) (le_of_lt pIX_lt_pQ2), le_of_lt pQ2_lt_pMax⟩
  let e3 : Set.Icc pBot pMax := ⟨pMax, hbot_le, le_rfl⟩
  let seq : Fin 4 → Set.Icc pBot pMax
    | ⟨0, _⟩ => e0
    | ⟨1, _⟩ => e1
    | ⟨2, _⟩ => e2
    | ⟨3, _⟩ => e3
  have hseq_mono : StrictMono seq := by
    have h01 : e0 < e1 := pBot_lt_pIX
    have h12 : e1 < e2 := pIX_lt_pQ2
    have h23 : e2 < e3 := pQ2_lt_pMax
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    change i < j at hij
    interval_cases i <;> interval_cases j
    · exact h01
    · exact lt_trans h01 h12
    · exact lt_trans (lt_trans h01 h12) h23
    · exact h12
    · exact lt_trans h12 h23
    · exact h23
  let s1 : Set (Set.Icc pBot pMax) := Set.range seq
  have hs1_chain : IsChain (· ≤ ·) s1 := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    rcases le_total i j with hij | hji
    · exact Or.inl (hseq_mono.monotone hij)
    · exact Or.inr (hseq_mono.monotone hji)
  obtain ⟨c1, hc1_max, hs1_sub⟩ := hs1_chain.exists_maxChain
  have hs1_card : s1.encard = 4 := by
    rw [show s1 = seq '' Set.univ by simp [s1], hseq_mono.injective.encard_image, Set.encard_univ]
    simp
  have h4_le_n : (4 : ℕ∞) ≤ n := by
    calc
      (4 : ℕ∞) = s1.encard := hs1_card.symm
      _ ≤ c1.encard := Set.encard_le_encard hs1_sub
      _ = n := hn c1 hc1_max
  let f1 : Set.Icc pBot pMax := ⟨pP1, le_of_lt pBot_lt_pP1, le_of_lt pP1_lt_pMax⟩
  let seq2 : Fin 3 → Set.Icc pBot pMax
    | ⟨0, _⟩ => e0
    | ⟨1, _⟩ => f1
    | ⟨2, _⟩ => e3
  have hseq2_mono : StrictMono seq2 := by
    have h01 : e0 < f1 := pBot_lt_pP1
    have h12 : f1 < e3 := pP1_lt_pMax
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    change i < j at hij
    interval_cases i <;> interval_cases j
    · exact h01
    · exact lt_trans h01 h12
    · exact h12
  let c2 : Set (Set.Icc pBot pMax) := Set.range seq2
  have hc2_max : IsMaxChain (· ≤ ·) c2 := by
    constructor
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
      rcases le_total i j with hij | hji
      · exact Or.inl (hseq2_mono.monotone hij)
      · exact Or.inr (hseq2_mono.monotone hji)
    · intro t ht hc2t
      apply Set.Subset.antisymm hc2t
      intro x hxt
      by_cases hx0 : x = e0
      · exact ⟨0, hx0.symm⟩
      · by_cases hxf1 : x = f1
        · exact ⟨1, hxf1.symm⟩
        · have hf1_t : f1 ∈ t := hc2t ⟨1, rfl⟩
          rcases ht hxt hf1_t hxf1 with hle | hge
          · have hbot_lt : pBot < x.1 := lt_of_le_of_ne x.2.1 (fun h => hx0 (Subtype.ext h.symm))
            have heq := no_prime_between_pBot_pP1 x.1 hbot_lt hle
            exact ⟨1, Subtype.ext heq.symm⟩
          · have hP1_lt : pP1 < x.1 := lt_of_le_of_ne hge (fun h => hxf1 (Subtype.ext h.symm))
            have heq := no_prime_between_pP1_pMax x.1 hP1_lt x.2.2
            exact ⟨2, Subtype.ext heq.symm⟩
  have hc2_card : c2.encard = 3 := by
    rw [show c2 = seq2 '' Set.univ by simp [c2], hseq2_mono.injective.encard_image, Set.encard_univ]
    simp
  have hn_eq_3 : (n : ℕ∞) = 3 := by
    rw [← hn c2 hc2_max, hc2_card]
  rw [hn_eq_3] at h4_le_n
  norm_num at h4_le_n

end Disproof_mo_212537

end

/-! ### Section 3: Final Disproof Theorem -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212537.main) := by
  intro hmain
  exact Disproof_mo_212537.not_isCatenary_A
    (hmain ℚ Disproof_mo_212537.isUniversallyCatenary_rat 3 Disproof_mo_212537.M)
