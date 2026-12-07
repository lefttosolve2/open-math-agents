import OMAStatements.S_mo_377373

/-!
# Disproof of MathOverflow 377373

None of the three conditions (1), (2), or (3) implies that a strict linear map
`φ : 𝓜(ℂ, A) → 𝓜(ℂ, B)` has strictly closed image. In fact, a single non-unital, commutative,
separable counterexample fails all three simultaneously (even with `φ` a unital contractive
`⋆`-homomorphism extending a nondegenerate injective `⋆`-homomorphism `A ↪ 𝓜(ℂ, B)`):

Take `A = C₀((0, 1], ℂ)` (so `𝓜(ℂ, A) ≅ C_b((0, 1], ℂ)`) and `B = C₀(ℕ, ℂ)` (so
`𝓜(ℂ, B) ≅ C_b(ℕ, ℂ) = ℓ^∞(ℕ)`), fix a bijection `q : ℕ → ℚ ∩ (0, 1]`, and define `φ` by
restriction `(φ f)(n) = f(q n)`. Then:
- `φ` is a unital strict `⋆`-homomorphism `𝓜(ℂ, A) → 𝓜(ℂ, B)`;
- `φ₀ = φ|_{C₀((0, 1], ℂ)} : A → 𝓜(ℂ, B)` is injective and strict, and `φ` is its unique strict
  linear extension (by strict density of the bounded approximate unit `e_k(t) = min(1, (k+1) t)`);
- the indicator sequence `y(n) = 1` if `1 < 2 (q n)^2` else `0` in `𝓜(ℂ, B)` lies in the strict
  closure of `Set.range φ` (approximated strictly by Urysohn interpolants `φ(f_N)` agreeing with
  `y` on `{0, …, N}`), yet `y ∉ Set.range φ` because any continuous `f : (0, 1] → ℂ` with
  `f(q n) = y(n)` would have a jump discontinuity at `1 / √2 ∈ (0, 1]`.
-/

namespace Mo377373Disproof

open Filter Topology BoundedContinuousFunction ZeroAtInftyContinuousMap OMA.S_mo_377373
open scoped MultiplierAlgebra BoundedContinuousFunction ZeroAtInfty

noncomputable section

/-! ### Section 1: The algebras `A = C₀((0, 1], ℂ)` and `B = C₀(ℕ, ℂ)` and their multipliers -/

private abbrev I : Type 0 := Set.Ioc (0 : ℝ) 1
private abbrev AlgA : Type 0 := C₀(I, ℂ)
private abbrev AlgB : Type 0 := C₀(ℕ, ℂ)

private lemma c0_norm_le {X : Type 0} [TopologicalSpace X] {a : C₀(X, ℂ)} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ x : X, ‖a x‖ ≤ C) : ‖a‖ ≤ C := by
  rw [← norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hC).mpr h

private lemma c0_norm_apply_le {X : Type 0} [TopologicalSpace X] (a : C₀(X, ℂ)) (x : X) :
    ‖a x‖ ≤ ‖a‖ := by
  rw [← norm_toBCF_eq_norm]
  exact norm_coe_le_norm a.toBCF x

private lemma dc_ext {C : Type 0} [NonUnitalCStarAlgebra C] {x y : 𝓜(ℂ, C)}
    (h₁ : ∀ a : C, x.fst a = y.fst a) (h₂ : ∀ a : C, x.snd a = y.snd a) : x = y :=
  DoubleCentralizer.ext ℂ C x y
    (Prod.ext (ContinuousLinearMap.ext h₁) (ContinuousLinearMap.ext h₂))

private lemma norm_coe_dc_le {C : Type 0} [NonUnitalCStarAlgebra C] (a : C) :
    ‖(a : 𝓜(ℂ, C))‖ ≤ ‖a‖ := by
  rw [← DoubleCentralizer.norm_fst, DoubleCentralizer.coe_fst]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun b => norm_mul_le a b

private lemma isCompact_Icc_in_I {c : ℝ} (hc : 0 < c) :
    IsCompact {t : I | c ≤ t.val} := by
  by_cases hle : c ≤ 1
  · have heq : {t : I | c ≤ t.val} =
        Set.range (fun s : Set.Icc c 1 => (⟨s.val, hc.trans_le s.2.1, s.2.2⟩ : I)) := by
      ext ⟨t, _, ht1⟩
      constructor
      · exact fun hct => ⟨⟨t, hct, ht1⟩, rfl⟩
      · rintro ⟨⟨s, hs1, _⟩, h⟩
        have hst : s = t := congrArg Subtype.val h
        exact hst ▸ hs1
    rw [heq]
    have : CompactSpace (Set.Icc c 1) := isCompact_iff_compactSpace.mp isCompact_Icc
    exact isCompact_range (continuous_subtype_val.subtype_mk _)
  · convert isCompact_empty
    ext ⟨t, _, ht1⟩
    exact ⟨fun hct => hle (hct.trans ht1), False.elim⟩

private lemma tendsto_cocompact_I_of_pos_bound {f : I → ℂ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ t : I, t.val < c → ‖f t‖ < ε) :
    Tendsto f (cocompact I) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨c, hc, hlt⟩ := h ε hε
  refine Filter.mem_of_superset (isCompact_Icc_in_I hc).compl_mem_cocompact ?_
  intro t ht
  change dist (f t) 0 < ε
  rw [dist_zero_right]
  exact hlt t (lt_of_not_ge ht)

private def idA : AlgA where
  toFun t := (t.val : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp continuous_subtype_val
  zero_at_infty' := tendsto_cocompact_I_of_pos_bound fun ε hε =>
    ⟨ε, hε, fun t ht => by
      rwa [Complex.norm_real, Real.norm_of_nonneg t.2.1.le]⟩

private lemma idA_ne_zero (t : I) : idA t ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt t.2.1)

private def cutoffA (c : ℝ) (hc : 0 < c) : AlgA where
  toFun t := ((min (1 : ℝ) (t.val / c) : ℝ) : ℂ)
  continuous_toFun :=
    Complex.continuous_ofReal.comp
      (continuous_const.min (continuous_subtype_val.div_const c))
  zero_at_infty' := tendsto_cocompact_I_of_pos_bound fun ε hε =>
    ⟨ε * c, mul_pos hε hc, fun t ht => by
      have hpos : 0 < t.val / c := div_pos t.2.1 hc
      have hle : min (1 : ℝ) (t.val / c) ≤ t.val / c := min_le_right _ _
      have h0 : 0 ≤ min (1 : ℝ) (t.val / c) := le_min zero_le_one hpos.le
      rw [Complex.norm_real, Real.norm_of_nonneg h0]
      exact hle.trans_lt ((div_lt_iff₀ hc).mpr ht)⟩

private lemma cutoffA_norm_le (c : ℝ) (hc : 0 < c) : ‖cutoffA c hc‖ ≤ 1 := by
  refine c0_norm_le zero_le_one fun t => ?_
  have h0 : 0 ≤ min (1 : ℝ) (t.val / c) := le_min zero_le_one (div_pos t.2.1 hc).le
  change ‖((min (1 : ℝ) (t.val / c) : ℝ) : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_of_nonneg h0]
  exact min_le_left _ _

private lemma cutoffA_eq_one {c : ℝ} (hc : 0 < c) {t : I} (ht : c ≤ t.val) :
    cutoffA c hc t = 1 := by
  change ((min (1 : ℝ) (t.val / c) : ℝ) : ℂ) = 1
  have h1 : (1 : ℝ) ≤ t.val / c := (one_le_div hc).mpr ht
  simp [min_eq_left h1]

private lemma bddMul_zero_at_infty {X : Type 0} [TopologicalSpace X]
    (f : X →ᵇ ℂ) (a : C₀(X, ℂ)) :
    Tendsto (fun x => f x * a x) (cocompact X) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hdenom : 0 < ‖f‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg f) zero_lt_one
  have ha := (Metric.tendsto_nhds.mp (zero_at_infty a)) (ε / (‖f‖ + 1)) (div_pos hε hdenom)
  refine ha.mono fun x hx => ?_
  rw [dist_zero_right] at hx ⊢
  rw [norm_mul]
  calc ‖f x‖ * ‖a x‖ ≤ (‖f‖ + 1) * ‖a x‖ :=
        mul_le_mul_of_nonneg_right ((norm_coe_le_norm f x).trans (lt_add_one ‖f‖).le)
          (norm_nonneg _)
    _ < (‖f‖ + 1) * (ε / (‖f‖ + 1)) := mul_lt_mul_of_pos_left hx hdenom
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hdenom)

private lemma bddAct_bound {X : Type 0} [TopologicalSpace X] (f : X →ᵇ ℂ) (a : C₀(X, ℂ)) :
    ‖(⟨⟨fun x => f x * a x, f.continuous.mul a.continuous⟩,
      bddMul_zero_at_infty f a⟩ : C₀(X, ℂ))‖ ≤ ‖f‖ * ‖a‖ :=
  c0_norm_le (mul_nonneg (norm_nonneg f) (norm_nonneg a)) fun x => by
    change ‖f x * a x‖ ≤ ‖f‖ * ‖a‖
    rw [norm_mul]
    exact mul_le_mul (norm_coe_le_norm f x) (c0_norm_apply_le a x)
      (norm_nonneg _) (norm_nonneg _)

private def bddActCLM {X : Type 0} [TopologicalSpace X] (f : X →ᵇ ℂ) :
    C₀(X, ℂ) →L[ℂ] C₀(X, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun a =>
        ⟨⟨fun x => f x * a x, f.continuous.mul a.continuous⟩, bddMul_zero_at_infty f a⟩
      map_add' := fun a₁ a₂ => by ext x; exact mul_add (f x) (a₁ x) (a₂ x)
      map_smul' := fun c a => by ext x; exact mul_left_comm (f x) c (a x) }
    ‖f‖
    (bddAct_bound f)

private def bddToMult {X : Type 0} [TopologicalSpace X] : (X →ᵇ ℂ) →⋆ₐ[ℂ] 𝓜(ℂ, C₀(X, ℂ)) where
  toFun f :=
    { fst := bddActCLM f
      snd := bddActCLM f
      central := fun a b => by
        ext x
        change (f x * a x) * b x = a x * (f x * b x)
        ring }
  map_one' := dc_ext (fun a => by ext x; exact one_mul (a x))
    (fun a => by ext x; exact one_mul (a x))
  map_mul' f g := dc_ext (fun a => by ext x; exact mul_assoc (f x) (g x) (a x))
    (fun a => by
      ext x
      change (f x * g x) * a x = g x * (f x * a x)
      ring)
  map_zero' := dc_ext (fun a => by ext x; exact zero_mul (a x))
    (fun a => by ext x; exact zero_mul (a x))
  map_add' f g := dc_ext (fun a => by ext x; exact add_mul (f x) (g x) (a x))
    (fun a => by ext x; exact add_mul (f x) (g x) (a x))
  commutes' _ := dc_ext (fun _ => by ext _; rfl) (fun _ => by ext _; rfl)
  map_star' f := dc_ext
    (fun a => by
      ext x
      change star (f x) * a x = star (f x * star (a x))
      simp [mul_comm])
    (fun a => by
      ext x
      change star (f x) * a x = star (f x * star (a x))
      simp [mul_comm])

private lemma norm_bddToMult_le {X : Type 0} [TopologicalSpace X] (f : X →ᵇ ℂ) :
    ‖bddToMult f‖ ≤ ‖f‖ := by
  rw [← DoubleCentralizer.norm_fst]
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg f) (bddAct_bound f)

private lemma multA_fst_eq (T : 𝓜(ℂ, AlgA)) (a : AlgA) (t : I) :
    T.fst a t = (T.fst idA t / idA t) * a t := by
  have hc1 : T.snd idA t * a t = idA t * T.fst a t :=
    congrArg (fun g : AlgA => g t) (T.central idA a)
  have hc2 : T.snd idA t * idA t = idA t * T.fst idA t :=
    congrArg (fun g : AlgA => g t) (T.central idA idA)
  have hne : idA t ≠ 0 := idA_ne_zero t
  have hsnd : T.snd idA t = T.fst idA t :=
    mul_left_cancel₀ hne (by rw [mul_comm (idA t) (T.snd idA t), hc2])
  rw [hsnd] at hc1
  exact mul_left_cancel₀ hne (by
    rw [← hc1, ← mul_assoc, mul_div_cancel₀ _ hne])

private lemma multA_snd_eq (T : 𝓜(ℂ, AlgA)) (a : AlgA) (t : I) :
    T.snd a t = (T.fst idA t / idA t) * a t := by
  have hc : T.snd a t * idA t = a t * T.fst idA t :=
    congrArg (fun g : AlgA => g t) (T.central a idA)
  have hne : idA t ≠ 0 := idA_ne_zero t
  exact mul_right_cancel₀ hne (by
    rw [hc, mul_right_comm, div_mul_cancel₀ _ hne, mul_comm])

private lemma multA_fn_norm_le (T : 𝓜(ℂ, AlgA)) (t : I) :
    ‖T.fst idA t / idA t‖ ≤ ‖T‖ := by
  have hcut := multA_fst_eq T (cutoffA t.val t.2.1) t
  rw [cutoffA_eq_one t.2.1 le_rfl, mul_one] at hcut
  rw [← hcut]
  calc ‖(T.fst (cutoffA t.val t.2.1)) t‖
      ≤ ‖T.fst (cutoffA t.val t.2.1)‖ := c0_norm_apply_le (T.fst (cutoffA t.val t.2.1)) t
    _ ≤ ‖T.fst‖ * ‖cutoffA t.val t.2.1‖ := T.fst.le_opNorm _
    _ ≤ ‖T.fst‖ * 1 := mul_le_mul_of_nonneg_left (cutoffA_norm_le t.val t.2.1) (norm_nonneg _)
    _ = ‖T‖ := by rw [mul_one, DoubleCentralizer.norm_fst]

private def multAToBdd : 𝓜(ℂ, AlgA) →⋆ₐ[ℂ] (I →ᵇ ℂ) where
  toFun T := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => T.fst idA t / idA t)
    ((T.fst idA).continuous.div idA.continuous idA_ne_zero)
    ‖T‖
    (multA_fn_norm_le T)
  map_one' := by ext t; exact div_self (idA_ne_zero t)
  map_mul' S T := by
    ext t
    change S.fst (T.fst idA) t / idA t = (S.fst idA t / idA t) * (T.fst idA t / idA t)
    rw [multA_fst_eq S (T.fst idA) t, mul_div_assoc]
  map_zero' := by ext t; exact zero_div _
  map_add' S T := by ext t; exact add_div _ _ _
  commutes' c := by
    ext t
    change (c * idA t) / idA t = c
    exact mul_div_cancel_right₀ c (idA_ne_zero t)
  map_star' T := by
    ext t
    have hstar : (star T).fst idA t = star (T.snd (star idA) t) := rfl
    have hconj : star (idA t) = idA t := Complex.conj_ofReal t.val
    have hid : (star idA : AlgA) t = idA t := hconj
    change (star T).fst idA t / idA t = star (T.fst idA t / idA t)
    rw [hstar, multA_snd_eq T (star idA) t, hid, star_mul', star_div₀, hconj,
      mul_div_cancel_right₀ _ (idA_ne_zero t)]

private lemma norm_multAToBdd_le (T : 𝓜(ℂ, AlgA)) : ‖multAToBdd T‖ ≤ ‖T‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg T)).mpr (multA_fn_norm_le T)

private lemma multAToBdd_coe (a : AlgA) (t : I) :
    multAToBdd (a : 𝓜(ℂ, AlgA)) t = a t := by
  change (a t * idA t) / idA t = a t
  exact mul_div_cancel_right₀ (a t) (idA_ne_zero t)

private lemma multAToBdd_bddToMult (f : I →ᵇ ℂ) : multAToBdd (bddToMult f) = f := by
  ext t
  change (f t * idA t) / idA t = f t
  exact mul_div_cancel_right₀ (f t) (idA_ne_zero t)

/-! ### Section 2: Rational restriction `φ : 𝓜(ℂ, AlgA) →⋆ₐ[ℂ] 𝓜(ℂ, AlgB)` -/

private abbrev RatI : Type 0 := {r : ℚ // (0 : ℚ) < r ∧ r ≤ 1}

private instance : Infinite RatI :=
  Infinite.of_injective
    (fun n : ℕ => (⟨1 / ((n : ℚ) + 1), by positivity,
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℚ) n]) (by positivity)⟩ : RatI))
    (fun a b h => by
      have h1 : ((a : ℚ) + 1)⁻¹ = ((b : ℚ) + 1)⁻¹ := by
        simpa only [one_div] using congrArg Subtype.val h
      exact Nat.cast_injective (add_right_cancel (inv_inj.mp h1)))

private def ratEnum : ℕ ≃ RatI :=
  (nonempty_equiv_of_countable (α := ℕ) (β := RatI)).some

private def qPt (n : ℕ) : I :=
  ⟨((ratEnum n).val : ℝ),
    Rat.cast_pos.mpr (ratEnum n).2.1,
    by exact_mod_cast (ratEnum n).2.2⟩

private lemma qPt_injective : Function.Injective qPt := fun _ _ h =>
  ratEnum.injective (Subtype.ext (Rat.cast_injective (congrArg Subtype.val h)))

private lemma exists_qPt_of_rat (r : ℚ) (h0 : (0 : ℝ) < r) (h1 : (r : ℝ) ≤ 1) :
    ∃ n : ℕ, (qPt n).val = (r : ℝ) :=
  ⟨ratEnum.symm ⟨r, Rat.cast_pos.mp h0, by exact_mod_cast h1⟩, by simp [qPt]⟩

private def pullQ : (I →ᵇ ℂ) →⋆ₐ[ℂ] (ℕ →ᵇ ℂ) where
  toFun f := f.compContinuous ⟨qPt, continuous_of_discreteTopology⟩
  map_one' := by ext _; rfl
  map_mul' _ _ := by ext _; rfl
  map_zero' := by ext _; rfl
  map_add' _ _ := by ext _; rfl
  commutes' _ := by ext _; rfl
  map_star' _ := by ext _; rfl

private lemma norm_pullQ_le (f : I →ᵇ ℂ) : ‖pullQ f‖ ≤ ‖f‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun n => norm_coe_le_norm f (qPt n)

private def phiAlg : 𝓜(ℂ, AlgA) →⋆ₐ[ℂ] 𝓜(ℂ, AlgB) :=
  bddToMult.comp (pullQ.comp multAToBdd)

private def phi : 𝓜(ℂ, AlgA) →⋆ₙₐ[ℂ] 𝓜(ℂ, AlgB) :=
  phiAlg.toNonUnitalStarAlgHom

private def phiLin : 𝓜(ℂ, AlgA) →ₗ[ℂ] 𝓜(ℂ, AlgB) :=
  (phi : 𝓜(ℂ, AlgA) →ₗ[ℂ] 𝓜(ℂ, AlgB))

private def coeLinA : AlgA →ₗ[ℂ] 𝓜(ℂ, AlgA) :=
  ((DoubleCentralizer.coeHom (𝕜 := ℂ) (A := AlgA)) : AlgA →ₗ[ℂ] 𝓜(ℂ, AlgA))

private def phi0 : AlgA →ₗ[ℂ] 𝓜(ℂ, AlgB) :=
  phiLin.comp coeLinA

private lemma norm_phi_le (T : 𝓜(ℂ, AlgA)) : ‖phi T‖ ≤ ‖T‖ :=
  (norm_bddToMult_le _).trans ((norm_pullQ_le _).trans (norm_multAToBdd_le T))

private lemma continuous_phi : Continuous phiLin :=
  AddMonoidHomClass.continuous_of_bound phiLin 1 fun T => by
    rw [one_mul]
    exact norm_phi_le T

private def deltaB (n : ℕ) : AlgB where
  toFun m := if m = n then 1 else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    refine Filter.mem_of_superset (isCompact_singleton (x := n)).compl_mem_cocompact ?_
    intro m hm
    have hne : m ≠ n := hm
    change dist (if m = n then (1 : ℂ) else 0) 0 < ε
    simp [hne, hε]

private lemma phi0_injective : Function.Injective phi0 := by
  intro a₁ a₂ h
  have hrat : ∀ (r : ℚ) (h0 : (0 : ℝ) < r) (h1 : (r : ℝ) ≤ 1),
      a₁ ⟨r, h0, h1⟩ = a₂ ⟨r, h0, h1⟩ := by
    intro r h0 h1
    obtain ⟨n, hn⟩ := exists_qPt_of_rat r h0 h1
    have hpt : qPt n = ⟨r, h0, h1⟩ := Subtype.ext hn
    have hev := congrArg (fun T : 𝓜(ℂ, AlgB) => T.fst (deltaB n) n) h
    change multAToBdd (a₁ : 𝓜(ℂ, AlgA)) (qPt n) * deltaB n n =
      multAToBdd (a₂ : 𝓜(ℂ, AlgA)) (qPt n) * deltaB n n at hev
    have hd1 : deltaB n n = 1 := if_pos rfl
    rw [hd1, mul_one, mul_one, multAToBdd_coe, multAToBdd_coe, hpt] at hev
    exact hev
  ext ⟨t, ht0, ht1⟩
  by_contra hne
  let d : ℝ := dist (a₁ ⟨t, ht0, ht1⟩) (a₂ ⟨t, ht0, ht1⟩)
  have hd : 0 < d := dist_pos.mpr hne
  obtain ⟨δ₁, hδ₁, H₁⟩ :=
    Metric.continuousAt_iff.mp (a₁.continuous.continuousAt (x := ⟨t, ht0, ht1⟩))
      (d / 2) (half_pos hd)
  obtain ⟨δ₂, hδ₂, H₂⟩ :=
    Metric.continuousAt_iff.mp (a₂.continuous.continuousAt (x := ⟨t, ht0, ht1⟩))
      (d / 2) (half_pos hd)
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (max_lt ht0 (sub_lt_self t hδ))
  have hr0 : (0 : ℝ) < r := (le_max_left _ _).trans_lt hr1
  have hrle : (r : ℝ) ≤ 1 := hr2.le.trans ht1
  have hdist : dist (⟨(r : ℝ), hr0, hrle⟩ : I) ⟨t, ht0, ht1⟩ < δ := by
    change |(r : ℝ) - t| < δ
    rw [abs_lt]
    exact ⟨by linarith [(le_max_right 0 (t - δ)).trans_lt hr1], by linarith⟩
  have heq := hrat r hr0 hrle
  have hlt1 : dist (a₁ ⟨r, hr0, hrle⟩) (a₁ ⟨t, ht0, ht1⟩) < d / 2 :=
    H₁ (hdist.trans_le (min_le_left _ _))
  have hlt2 : dist (a₂ ⟨r, hr0, hrle⟩) (a₂ ⟨t, ht0, ht1⟩) < d / 2 :=
    H₂ (hdist.trans_le (min_le_right _ _))
  have htri : d ≤ dist (a₁ ⟨t, ht0, ht1⟩) (a₁ ⟨r, hr0, hrle⟩) +
      dist (a₂ ⟨r, hr0, hrle⟩) (a₂ ⟨t, ht0, ht1⟩) := by
    rw [heq]; exact dist_triangle _ _ _
  rw [dist_comm (a₁ ⟨t, ht0, ht1⟩)] at htri
  linarith

/-! ### Section 3: Strictness of `φ` and `φ₀`, and unique strict linear extension -/

private lemma eventually_norm_lt_algB (b : AlgB) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N < n → ‖b n‖ < ε := by
  have hb := (Metric.tendsto_nhds.mp (zero_at_infty b)) ε hε
  rw [Filter.Eventually, Filter.mem_cocompact] at hb
  obtain ⟨K, hK, hsub⟩ := hb
  have hfin : K.Finite := hK.finite_of_discrete
  refine ⟨hfin.toFinset.sup id, fun n hn => ?_⟩
  have hnotin : n ∉ K := fun hmem =>
    not_le_of_gt hn (Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hmem))
  have hlt : dist (b n) 0 < ε := hsub hnotin
  rwa [dist_zero_right] at hlt

private lemma isStrictMap_phi : OMA.S_mo_377373.IsStrictMap phiLin := by
  refine ⟨continuous_phi, fun E hE => ?_⟩
  rw [Metric.isBounded_iff_subset_closedBall 0] at hE
  obtain ⟨R, hR⟩ := hE
  let M : ℝ := max R 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hbound : ∀ x : E, ‖x.val‖ ≤ M := fun x => by
    have hx : dist x.val 0 ≤ R := hR x.2
    rw [dist_zero_right] at hx
    exact hx.trans (le_max_left R 1)
  let _ : TopologicalSpace 𝓜(ℂ, AlgA) := strictTopology AlgA
  rw [continuous_induced_rng, continuous_pi_iff]
  intro b
  rw [continuous_iff_continuousAt]
  intro x₀
  have hfst : ContinuousAt (fun x : E => (phi x.val).fst b) x₀ := by
    rw [Metric.continuousAt_iff']
    intro ε hε
    have hden : 0 < 4 * M := by positivity
    obtain ⟨N, hN⟩ := eventually_norm_lt_algB b (div_pos hε hden)
    let S : Finset ℕ := Finset.range (N + 1)
    have hSne : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    let img : Finset ℝ := S.image (fun n => (qPt n).val)
    let c : ℝ := img.min' (hSne.image _)
    have hc_pos : 0 < c := by
      obtain ⟨n, _, hcn⟩ := Finset.mem_image.mp (img.min'_mem (hSne.image _))
      change (qPt n).val = c at hcn
      exact hcn ▸ (qPt n).2.1
    have hc_le : ∀ n ≤ N, c ≤ (qPt n).val := fun n hn =>
      img.min'_le _ (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), rfl⟩)
    let a : AlgA := cutoffA c hc_pos
    let η : ℝ := ε / (2 * (‖b‖ + 1))
    have hη : 0 < η := div_pos hε (mul_pos zero_lt_two
      (add_pos_of_nonneg_of_pos (norm_nonneg b) zero_lt_one))
    have hdom : @Continuous 𝓜(ℂ, AlgA) (AlgA → AlgA × AlgA) (strictTopology AlgA) _
        (strictEval AlgA) := continuous_induced_dom
    have hproj : @Continuous E AlgA
        (@instTopologicalSpaceSubtype 𝓜(ℂ, AlgA) (· ∈ E) (strictTopology AlgA)) _
        (fun x : E => x.val.fst a) :=
      continuous_fst.comp ((continuous_apply a).comp
        (@Continuous.comp E 𝓜(ℂ, AlgA) (AlgA → AlgA × AlgA)
          (@instTopologicalSpaceSubtype 𝓜(ℂ, AlgA) (· ∈ E) (strictTopology AlgA))
          (strictTopology AlgA) _ _ _ hdom
          (@continuous_subtype_val 𝓜(ℂ, AlgA) (strictTopology AlgA) (· ∈ E))))
    have hmem : {x : E | dist (x.val.fst a) (x₀.val.fst a) < η} ∈ 𝓝 x₀ :=
      hproj.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hη)
    refine Filter.mem_of_superset hmem fun x hx => ?_
    change dist ((phi x.val).fst b) ((phi x₀.val).fst b) < ε
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (c0_norm_le (half_pos hε).le fun n => ?_) (half_lt_self hε)
    change ‖multAToBdd x.val (qPt n) * b n - multAToBdd x₀.val (qPt n) * b n‖ ≤ ε / 2
    rw [← sub_mul, norm_mul]
    by_cases hn : n ≤ N
    · have h1 : a (qPt n) = 1 := cutoffA_eq_one hc_pos (hc_le n hn)
      have hev : (x.val.fst a - x₀.val.fst a) (qPt n) =
          multAToBdd x.val (qPt n) - multAToBdd x₀.val (qPt n) := by
        change x.val.fst a (qPt n) - x₀.val.fst a (qPt n) =
          (x.val.fst idA (qPt n) / idA (qPt n)) - (x₀.val.fst idA (qPt n) / idA (qPt n))
        rw [multA_fst_eq x.val a (qPt n), multA_fst_eq x₀.val a (qPt n), h1, mul_one, mul_one]
      have hdist_lt : dist (x.val.fst a) (x₀.val.fst a) < η := hx
      rw [dist_eq_norm] at hdist_lt
      have hpt : ‖multAToBdd x.val (qPt n) - multAToBdd x₀.val (qPt n)‖ ≤ η := by
        rw [← hev]
        exact (c0_norm_apply_le (x.val.fst a - x₀.val.fst a) (qPt n)).trans hdist_lt.le
      calc ‖multAToBdd x.val (qPt n) - multAToBdd x₀.val (qPt n)‖ * ‖b n‖
          ≤ η * (‖b‖ + 1) := mul_le_mul hpt
              ((c0_norm_apply_le b n).trans (lt_add_one ‖b‖).le)
              (norm_nonneg _) hη.le
        _ = ε / 2 := by
            have hb1 : ‖b‖ + 1 ≠ 0 := ne_of_gt
              (add_pos_of_nonneg_of_pos (norm_nonneg b) zero_lt_one)
            dsimp [η]; field_simp
    · have hbn : ‖b n‖ ≤ ε / (4 * M) := (hN n (Nat.gt_of_not_le hn)).le
      have hfg : ‖multAToBdd x.val (qPt n) - multAToBdd x₀.val (qPt n)‖ ≤ 2 * M := by
        calc ‖multAToBdd x.val (qPt n) - multAToBdd x₀.val (qPt n)‖
            ≤ ‖multAToBdd x.val (qPt n)‖ + ‖multAToBdd x₀.val (qPt n)‖ := norm_sub_le _ _
          _ ≤ ‖x.val‖ + ‖x₀.val‖ := add_le_add
              ((norm_coe_le_norm _ _).trans (norm_multAToBdd_le x.val))
              ((norm_coe_le_norm _ _).trans (norm_multAToBdd_le x₀.val))
          _ ≤ M + M := add_le_add (hbound x) (hbound x₀)
          _ = 2 * M := (two_mul M).symm
      calc ‖multAToBdd x.val (qPt n) - multAToBdd x₀.val (qPt n)‖ * ‖b n‖
          ≤ (2 * M) * (ε / (4 * M)) :=
            mul_le_mul hfg hbn (norm_nonneg _) (by positivity)
        _ = ε / 2 := by
            have hMne : M ≠ 0 := ne_of_gt hM_pos
            field_simp; ring
  exact hfst.prodMk hfst

private lemma isStrictBaseMap_phi0 : IsStrictBaseMap phi0 := by
  have hcoe_cont : Continuous coeLinA :=
    AddMonoidHomClass.continuous_of_bound coeLinA 1 fun a => by
      rw [one_mul]
      exact norm_coe_dc_le a
  refine ⟨continuous_phi.comp hcoe_cont, fun E hE => ?_⟩
  let E' : Set 𝓜(ℂ, AlgA) := (DoubleCentralizer.coe ℂ : AlgA → 𝓜(ℂ, AlgA)) '' E
  have hE' : Bornology.IsBounded E' := by
    rw [Metric.isBounded_iff_subset_closedBall 0] at hE ⊢
    obtain ⟨R, hR⟩ := hE
    refine ⟨R, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have haR : dist a 0 ≤ R := hR ha
    rw [dist_zero_right] at haR
    exact (norm_coe_dc_le a).trans haR
  let τE : TopologicalSpace E :=
    @instTopologicalSpaceSubtype AlgA (· ∈ E) (strictTopologyBase AlgA)
  have hopen : ∀ s : Set 𝓜(ℂ, AlgB), @IsOpen 𝓜(ℂ, AlgB) (strictTopology AlgB) s →
      @IsOpen E τE ((fun x : E => phi0 x.val) ⁻¹' s) := by
    rcases isStrictMap_phi.2 E' hE' with ⟨h1⟩
    intro s hs
    rcases h1 s hs with ⟨u, hu, hpre⟩
    have hpreE : (fun x : E => phi0 x.val) ⁻¹' s =
        (fun x : E => (x.val : 𝓜(ℂ, AlgA))) ⁻¹' u := by
      ext x
      exact (Set.ext_iff.mp hpre ⟨(x.val : 𝓜(ℂ, AlgA)), ⟨x.val, x.2, rfl⟩⟩).symm
    rw [hpreE]
    exact ⟨(DoubleCentralizer.coe ℂ : AlgA → 𝓜(ℂ, AlgA)) ⁻¹' u, ⟨u, hu, rfl⟩, rfl⟩
  exact @Continuous.mk E 𝓜(ℂ, AlgB) τE (strictTopology AlgB) _ hopen

private lemma t2_strictTopology (C : Type 0) [NonUnitalCStarAlgebra C] :
    @T2Space 𝓜(ℂ, C) (strictTopology C) := by
  have hinj : Function.Injective (strictEval C) := fun _ _ h =>
    dc_ext (fun a => congrArg Prod.fst (congrFun h a))
      (fun a => congrArg Prod.snd (congrFun h a))
  let _ : TopologicalSpace 𝓜(ℂ, C) := strictTopology C
  exact T2Space.of_injective_continuous hinj continuous_induced_dom

private def approxSeq (T : 𝓜(ℂ, AlgA)) (k : ℕ) : AlgA :=
  T.fst (cutoffA (1 / ((k : ℝ) + 1)) (by positivity))

private lemma norm_approxSeq_le (T : 𝓜(ℂ, AlgA)) (k : ℕ) :
    ‖approxSeq T k‖ ≤ ‖T‖ := by
  dsimp [approxSeq]
  calc ‖T.fst (cutoffA _ _)‖
      ≤ ‖T.fst‖ * ‖cutoffA _ _‖ := T.fst.le_opNorm _
    _ ≤ ‖T.fst‖ * 1 := mul_le_mul_of_nonneg_left (cutoffA_norm_le _ _) (norm_nonneg _)
    _ = ‖T‖ := by rw [mul_one, DoubleCentralizer.norm_fst]

private lemma tendsto_approxSeq_strict (T : 𝓜(ℂ, AlgA)) :
    Tendsto (fun k : ℕ => (approxSeq T k : 𝓜(ℂ, AlgA)))
      atTop (@nhds 𝓜(ℂ, AlgA) (strictTopology AlgA) T) := by
  let _ : TopologicalSpace 𝓜(ℂ, AlgA) := strictTopology AlgA
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  intro a
  have hnorm : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
      (∀ t : I, t.val < 1 / ((k : ℝ) + 1) → ‖a t‖ < ε / (‖T‖ + 1)) →
      ‖approxSeq T k * a - T.fst a‖ < ε ∧ ‖a * approxSeq T k - T.snd a‖ < ε := by
    intro k ε hε hsmall
    have hbound_pt : ∀ t : I, ‖(approxSeq T k t - multAToBdd T t) * a t‖ ≤
        (‖T‖ / (‖T‖ + 1)) * ε := by
      intro t
      have hc : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hap : approxSeq T k t = multAToBdd T t * cutoffA (1 / ((k : ℝ) + 1)) hc t :=
        multA_fst_eq T (cutoffA _ hc) t
      rw [hap]
      by_cases hlt : t.val < 1 / ((k : ℝ) + 1)
      · have h0 : 0 ≤ min (1 : ℝ) (t.val / (1 / ((k : ℝ) + 1))) :=
          le_min zero_le_one (div_pos t.2.1 hc).le
        have h1 : min (1 : ℝ) (t.val / (1 / ((k : ℝ) + 1))) ≤ 1 := min_le_left _ _
        have hcm1 : ‖cutoffA (1 / ((k : ℝ) + 1)) hc t - 1‖ ≤ 1 := by
          have hsub : cutoffA (1 / ((k : ℝ) + 1)) hc t - 1 =
              ((min (1 : ℝ) (t.val / (1 / ((k : ℝ) + 1))) - 1 : ℝ) : ℂ) := by
            change ((min (1 : ℝ) (t.val / (1 / ((k : ℝ) + 1))) : ℝ) : ℂ) - ((1 : ℝ) : ℂ) = _
            rw [← Complex.ofReal_sub]
          rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_le]
          exact ⟨by linarith, by linarith⟩
        calc ‖(multAToBdd T t * cutoffA _ hc t - multAToBdd T t) * a t‖
            = ‖multAToBdd T t‖ * ‖cutoffA _ hc t - 1‖ * ‖a t‖ := by
                rw [← mul_sub_one, norm_mul, norm_mul]
          _ ≤ ‖T‖ * 1 * (ε / (‖T‖ + 1)) :=
                mul_le_mul (mul_le_mul (multA_fn_norm_le T t) hcm1
                  (norm_nonneg _) (norm_nonneg T)) (hsmall t hlt).le
                  (norm_nonneg _) (mul_nonneg (norm_nonneg T) zero_le_one)
          _ = (‖T‖ / (‖T‖ + 1)) * ε := by ring
      · rw [cutoffA_eq_one hc (le_of_not_gt hlt), mul_one, sub_self, zero_mul, norm_zero]
        exact mul_nonneg (div_nonneg (norm_nonneg T) (by positivity)) hε.le
    have hfrac : (‖T‖ / (‖T‖ + 1)) * ε < ε := by
      have h1 : ‖T‖ / (‖T‖ + 1) < 1 :=
        (div_lt_one (add_pos_of_nonneg_of_pos (norm_nonneg T) zero_lt_one)).mpr (lt_add_one ‖T‖)
      simpa only [one_mul] using mul_lt_mul_of_pos_right h1 hε
    have hc_nonneg : 0 ≤ (‖T‖ / (‖T‖ + 1)) * ε :=
      mul_nonneg (div_nonneg (norm_nonneg T) (by positivity)) hε.le
    constructor
    · refine lt_of_le_of_lt (c0_norm_le hc_nonneg fun t => ?_) hfrac
      change ‖approxSeq T k t * a t - T.fst a t‖ ≤ _
      rw [multA_fst_eq T a t]
      have hbt := hbound_pt t
      rw [sub_mul] at hbt
      exact hbt
    · refine lt_of_le_of_lt (c0_norm_le hc_nonneg fun t => ?_) hfrac
      change ‖a t * approxSeq T k t - T.snd a t‖ ≤ _
      rw [multA_snd_eq T a t, mul_comm (a t)]
      have hbt := hbound_pt t
      rw [sub_mul] at hbt
      exact hbt
  have hpos_of_a : ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ k ≥ N, ∀ t : I, t.val < 1 / ((k : ℝ) + 1) → ‖a t‖ < ε / (‖T‖ + 1) := by
    intro ε hε
    have hden : 0 < ‖T‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg T) zero_lt_one
    have ha := (Metric.tendsto_nhds.mp (zero_at_infty a)) (ε / (‖T‖ + 1)) (div_pos hε hden)
    rw [Filter.Eventually, Filter.mem_cocompact] at ha
    obtain ⟨K, hK, hsub⟩ := ha
    have hpos_c : ∃ c : ℝ, 0 < c ∧ ∀ t : I, t.val < c → t ∉ K := by
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · exact ⟨1, zero_lt_one, fun _ _ h => h⟩
      · obtain ⟨t₀, _, hmin⟩ := hK.exists_isMinOn hKne continuous_subtype_val.continuousOn
        exact ⟨t₀.val, t₀.2.1, fun t ht hmem => not_le_of_gt ht (hmin hmem)⟩
    obtain ⟨c, hc, hnotK⟩ := hpos_c
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / c)
    refine ⟨N, fun k hk t ht => ?_⟩
    have hklt : 1 / ((k : ℝ) + 1) < c := by
      rw [div_lt_comm₀ (by positivity) hc]
      exact hN.trans (by exact_mod_cast Nat.lt_succ_of_le hk)
    have hlt : dist (a t) 0 < ε / (‖T‖ + 1) := hsub (hnotK t (ht.trans hklt))
    rwa [dist_zero_right] at hlt
  refine Tendsto.prodMk_nhds (Metric.tendsto_atTop.mpr fun ε hε => ?_)
    (Metric.tendsto_atTop.mpr fun ε hε => ?_)
  · obtain ⟨N, hN⟩ := hpos_of_a ε hε
    refine ⟨N, fun k hk => ?_⟩
    rw [dist_eq_norm]
    exact (hnorm k ε hε (hN k hk)).1
  · obtain ⟨N, hN⟩ := hpos_of_a ε hε
    refine ⟨N, fun k hk => ?_⟩
    rw [dist_eq_norm]
    exact (hnorm k ε hε (hN k hk)).2

private lemma isUniqueStrictExtension_phi :
    IsUniqueStrictExtension phi0 phiLin := by
  refine ⟨isStrictMap_phi, fun _ => rfl, fun ψ hψ hext => ?_⟩
  refine LinearMap.ext fun T => ?_
  let E : Set 𝓜(ℂ, AlgA) :=
    insert T (Set.range fun k : ℕ => (approxSeq T k : 𝓜(ℂ, AlgA)))
  have hE : Bornology.IsBounded E := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨‖T‖, ?_⟩
    rintro x (rfl | ⟨k, rfl⟩)
    · simp
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_coe_dc_le (approxSeq T k)).trans (norm_approxSeq_le T k)
  let seqE : ℕ → E := fun k => ⟨(approxSeq T k : 𝓜(ℂ, AlgA)), Or.inr ⟨k, rfl⟩⟩
  let ptE : E := ⟨T, Or.inl rfl⟩
  let τE : TopologicalSpace E :=
    @instTopologicalSpaceSubtype 𝓜(ℂ, AlgA) (· ∈ E) (strictTopology AlgA)
  have htendE : Tendsto seqE atTop (@nhds E τE ptE) :=
    (@tendsto_subtype_rng 𝓜(ℂ, AlgA) (strictTopology AlgA) ℕ (· ∈ E) atTop seqE ptE).mpr
      (tendsto_approxSeq_strict T)
  have hcψ : Tendsto (fun x : E => ψ x.val) (@nhds E τE ptE)
      (@nhds 𝓜(ℂ, AlgB) (strictTopology AlgB) (ψ T)) :=
    @Continuous.continuousAt E 𝓜(ℂ, AlgB) τE (strictTopology AlgB)
      (fun x : E => ψ x.val) ptE (hψ.2 E hE)
  have hcφ : Tendsto (fun x : E => phiLin x.val) (@nhds E τE ptE)
      (@nhds 𝓜(ℂ, AlgB) (strictTopology AlgB) (phiLin T)) :=
    @Continuous.continuousAt E 𝓜(ℂ, AlgB) τE (strictTopology AlgB)
      (fun x : E => phiLin x.val) ptE (isStrictMap_phi.2 E hE)
  have htψ : Tendsto ((fun x : E => ψ x.val) ∘ seqE) atTop
      (@nhds 𝓜(ℂ, AlgB) (strictTopology AlgB) (ψ T)) := hcψ.comp htendE
  have htφ : Tendsto ((fun x : E => phiLin x.val) ∘ seqE) atTop
      (@nhds 𝓜(ℂ, AlgB) (strictTopology AlgB) (phiLin T)) := hcφ.comp htendE
  have heq : ((fun x : E => ψ x.val) ∘ seqE) = ((fun x : E => phiLin x.val) ∘ seqE) :=
    funext fun k => hext (approxSeq T k)
  rw [heq] at htψ
  exact @tendsto_nhds_unique 𝓜(ℂ, AlgB) ℕ (strictTopology AlgB) (t2_strictTopology AlgB)
    _ _ _ _ _ htψ htφ

/-! ### Section 4: The image of `φ` is not strictly closed -/

private def targetSeq : ℕ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun n : ℕ => if (1 : ℝ) < 2 * (qPt n).val ^ 2 then (1 : ℂ) else 0)
    continuous_of_discreteTopology
    1
    (fun _ => by split_ifs <;> simp)

private lemma norm_targetSeq_apply_le (n : ℕ) : ‖targetSeq n‖ ≤ 1 := by
  change ‖if (1 : ℝ) < 2 * (qPt n).val ^ 2 then (1 : ℂ) else 0‖ ≤ 1
  split_ifs <;> simp

private def targetMult : 𝓜(ℂ, AlgB) :=
  bddToMult targetSeq

private lemma exists_interp (N : ℕ) :
    ∃ f : I →ᵇ ℂ, (∀ t : I, ‖f t‖ ≤ 1) ∧
      ∀ n ≤ N, f (qPt n) = targetSeq n := by
  let S : Finset ℕ := Finset.range (N + 1)
  let S₁ : Finset ℕ := S.filter (fun n => (1 : ℝ) < 2 * (qPt n).val ^ 2)
  let S₀ : Finset ℕ := S.filter (fun n => ¬ (1 : ℝ) < 2 * (qPt n).val ^ 2)
  let K₁ : Set ℝ := (S₁.image (fun n => (qPt n).val) : Set ℝ)
  let K₀ : Set ℝ := (S₀.image (fun n => (qPt n).val) : Set ℝ)
  have hK₀ : IsClosed K₀ := (S₀.image _).finite_toSet.isClosed
  have hK₁ : IsClosed K₁ := (S₁.image _).finite_toSet.isClosed
  have hdisj : Disjoint K₀ K₁ := by
    rw [Set.disjoint_left]
    intro _ hx0 hx1
    obtain ⟨n₀, hn₀, rfl⟩ := Finset.mem_image.mp hx0
    obtain ⟨n₁, hn₁, heq⟩ := Finset.mem_image.mp hx1
    have hmn : n₁ = n₀ := qPt_injective (Subtype.ext heq)
    subst hmn
    exact (Finset.mem_filter.mp hn₀).2 (Finset.mem_filter.mp hn₁).2
  obtain ⟨g, hg0, hg1, hgrange⟩ := exists_continuous_zero_one_of_isClosed hK₀ hK₁ hdisj
  let f : I →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : I => (g t.val : ℂ))
    (Complex.continuous_ofReal.comp (g.continuous.comp continuous_subtype_val))
    1
    (fun t => by
      rw [Complex.norm_real, Real.norm_of_nonneg (hgrange t.val).1]
      exact (hgrange t.val).2)
  refine ⟨f, fun t => ?_, fun n hn => ?_⟩
  · change ‖(g t.val : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg (hgrange t.val).1]
    exact (hgrange t.val).2
  · have hmem : n ∈ S := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
    change (g (qPt n).val : ℂ) = if (1 : ℝ) < 2 * (qPt n).val ^ 2 then 1 else 0
    by_cases hcond : (1 : ℝ) < 2 * (qPt n).val ^ 2
    · rw [if_pos hcond]
      have hmem1 : (qPt n).val ∈ K₁ :=
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨hmem, hcond⟩, rfl⟩)
      simp [hg1 hmem1]
    · rw [if_neg hcond]
      have hmem0 : (qPt n).val ∈ K₀ :=
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨hmem, hcond⟩, rfl⟩)
      simp [hg0 hmem0]

private lemma targetMult_in_strictClosure :
    targetMult ∈ @closure 𝓜(ℂ, AlgB) (strictTopology AlgB) (Set.range phi) := by
  choose f hf_norm hf_eq using exists_interp
  let _ : TopologicalSpace 𝓜(ℂ, AlgB) := strictTopology AlgB
  have htend : Tendsto (fun N : ℕ => phi (bddToMult (f N))) atTop (𝓝 targetMult) := by
    rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
    intro b
    have hcomp : Tendsto (fun N : ℕ => (phi (bddToMult (f N))).fst b)
        atTop (𝓝 (targetMult.fst b)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := eventually_norm_lt_algB b (div_pos hε (by norm_num : (0 : ℝ) < 4))
      refine ⟨N₀, fun N hN => ?_⟩
      rw [dist_eq_norm]
      refine lt_of_le_of_lt (c0_norm_le (half_pos hε).le fun n => ?_) (half_lt_self hε)
      have hsimpl : ((phi (bddToMult (f N))).fst b - targetMult.fst b) n =
          (f N (qPt n) - targetSeq n) * b n := by
        change multAToBdd (bddToMult (f N)) (qPt n) * b n - targetSeq n * b n = _
        rw [multAToBdd_bddToMult, sub_mul]
      rw [hsimpl, norm_mul]
      by_cases hle : n ≤ N
      · rw [hf_eq N n hle, sub_self, norm_zero, zero_mul]
        exact (half_pos hε).le
      · have hbn : ‖b n‖ ≤ ε / 4 := (hN₀ n (lt_of_le_of_lt hN (Nat.gt_of_not_le hle))).le
        have hdiff : ‖f N (qPt n) - targetSeq n‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by linarith [hf_norm N (qPt n), norm_targetSeq_apply_le n])
        calc ‖f N (qPt n) - targetSeq n‖ * ‖b n‖
            ≤ 2 * (ε / 4) := mul_le_mul hdiff hbn (norm_nonneg _) zero_le_two
          _ = ε / 2 := by ring
    exact hcomp.prodMk_nhds hcomp
  exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall fun N => ⟨bddToMult (f N), rfl⟩)

private lemma targetMult_not_mem_range : targetMult ∉ Set.range phi := by
  rintro ⟨T, hT⟩
  let g : I →ᵇ ℂ := multAToBdd T
  have hval : ∀ n : ℕ, g (qPt n) = targetSeq n := by
    intro n
    have hev := congrArg (fun S : 𝓜(ℂ, AlgB) => S.fst (deltaB n) n) hT
    change g (qPt n) * deltaB n n = targetSeq n * deltaB n n at hev
    have hd1 : deltaB n n = 1 := if_pos rfl
    rwa [hd1, mul_one, mul_one] at hev
  have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := zero_lt_one.trans hsqrt_gt
  let t₀ : ℝ := 1 / Real.sqrt 2
  have ht₀_pos : 0 < t₀ := div_pos zero_lt_one hsqrt_pos
  have ht₀_lt : t₀ < 1 := (div_lt_one hsqrt_pos).mpr hsqrt_gt
  have ht₀_sq : 2 * t₀ ^ 2 = 1 := by
    dsimp [t₀]
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
    norm_num
  let p₀ : I := ⟨t₀, ht₀_pos, ht₀_lt.le⟩
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.continuousAt_iff.mp (g.continuous.continuousAt (x := p₀)) (1 / 2) (by norm_num)
  obtain ⟨r₁, hr₁a, hr₁b⟩ := exists_rat_btwn (max_lt ht₀_pos (sub_lt_self t₀ hδ))
  have hr₁_pos : (0 : ℝ) < r₁ := (le_max_left _ _).trans_lt hr₁a
  obtain ⟨n₁, hn₁⟩ := exists_qPt_of_rat r₁ hr₁_pos (hr₁b.le.trans ht₀_lt.le)
  have hd₁ : dist (qPt n₁) p₀ < δ := by
    change |(qPt n₁).val - t₀| < δ
    rw [hn₁, abs_lt]
    exact ⟨by linarith [(le_max_right 0 (t₀ - δ)).trans_lt hr₁a], by linarith⟩
  have hsq₁ : ¬ (1 : ℝ) < 2 * (qPt n₁).val ^ 2 := by
    rw [hn₁, not_lt, ← ht₀_sq]
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hr₁b.le) zero_le_two
  have hg₁ : g (qPt n₁) = 0 := by
    rw [hval n₁]
    change (if (1 : ℝ) < 2 * (qPt n₁).val ^ 2 then (1 : ℂ) else 0) = 0
    exact if_neg hsq₁
  have hlt₁ : ‖g p₀‖ < 1 / 2 := by
    have h1 := hcont hd₁
    rwa [hg₁, dist_zero_left] at h1
  obtain ⟨r₂, hr₂a, hr₂b⟩ := exists_rat_btwn (lt_min ht₀_lt (lt_add_of_pos_right t₀ hδ))
  have hr₂_pos : (0 : ℝ) < r₂ := ht₀_pos.trans hr₂a
  have hr₂_le : (r₂ : ℝ) ≤ 1 := hr₂b.le.trans (min_le_left _ _)
  obtain ⟨n₂, hn₂⟩ := exists_qPt_of_rat r₂ hr₂_pos hr₂_le
  have hd₂ : dist (qPt n₂) p₀ < δ := by
    change |(qPt n₂).val - t₀| < δ
    rw [hn₂, abs_lt]
    exact ⟨by linarith, by linarith [hr₂b.trans_le (min_le_right 1 (t₀ + δ))]⟩
  have hsq₂ : (1 : ℝ) < 2 * (qPt n₂).val ^ 2 := by
    rw [hn₂, ← ht₀_sq]
    exact mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith) hr₂a) zero_lt_two
  have hg₂ : g (qPt n₂) = 1 := by
    rw [hval n₂]
    change (if (1 : ℝ) < 2 * (qPt n₂).val ^ 2 then (1 : ℂ) else 0) = 1
    exact if_pos hsq₂
  have hlt₂ : ‖(1 : ℂ) - g p₀‖ < 1 / 2 := by
    have h2 := hcont hd₂
    rwa [hg₂, dist_eq_norm] at h2
  have hone : (1 : ℝ) ≤ ‖(1 : ℂ) - g p₀‖ + ‖g p₀‖ := by
    simpa only [sub_add_cancel, norm_one] using norm_add_le ((1 : ℂ) - g p₀) (g p₀)
  linarith

private lemma not_isStrictlyClosed_range_phi :
    ¬ IsStrictlyClosed (Set.range phi) := by
  intro hcl
  let _ : TopologicalSpace 𝓜(ℂ, AlgB) := strictTopology AlgB
  exact targetMult_not_mem_range (hcl.closure_eq ▸ targetMult_in_strictClosure)

private lemma not_isStrictlyClosed_range_phiLin :
    ¬ IsStrictlyClosed (Set.range phiLin) :=
  not_isStrictlyClosed_range_phi

theorem disproof : ¬ (type_of% @OMA.S_mo_377373.main) := by
  rintro (h1 | h2 | h3)
  · exact not_isStrictlyClosed_range_phi (h1 AlgA AlgB phi isStrictMap_phi)
  · exact not_isStrictlyClosed_range_phiLin
      (h2 AlgA AlgB phi0 phiLin isStrictBaseMap_phi0 isUniqueStrictExtension_phi)
  · exact not_isStrictlyClosed_range_phiLin
      (h3 AlgA AlgB phi0 phiLin phi0_injective isStrictBaseMap_phi0 isUniqueStrictExtension_phi)

end

end Mo377373Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377373.main) := Mo377373Disproof.disproof
