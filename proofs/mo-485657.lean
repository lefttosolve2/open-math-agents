import OMAStatements.S_mo_485657
import Mathlib

/-!
Disproof. A finite field is a Dedekind domain of finite type over the integers; take a copy of
the field with two elements. Its only closed point is the zero ideal, so the factorial ideal is
the unit ideal and the Bhargava factorial is `1`; the class group and the unit group are trivial,
so the rank difference is `0`; the Dirichlet coefficient is nonnegative. The zeta function agrees
with `(1 - 2^(-s))⁻¹` for `Re s > 1`, hence (identity principle for meromorphic functions) on a
punctured neighbourhood of every point, so it has no zero with positive real part and the sums
over zeros vanish. The ratio is then `1 / (n^n * exp (-c n + (B n + C)/2))` with `B n ≥ 0`,
whose norm tends to `0`, not `1`.
-/

open OMA.S_mo_485657 Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485657.main) := by
  intro h
  obtain ⟨Z, S, γD, CD, hZ, hS, hT⟩ := h (ULift (ZMod 2))
  -- closed points
  have hbot : ∀ P : ClosedPoint (ULift (ZMod 2)), P.val = ⊥ := fun P =>
    (Ideal.eq_bot_or_top P.val).resolve_right P.2.ne_top
  have hres : ∀ P : ClosedPoint (ULift (ZMod 2)), residueSize P = 2 := by
    intro P
    unfold residueSize
    rw [hbot P,
      Nat.card_congr ((RingEquiv.quotientBot (ULift (ZMod 2))).toEquiv.trans Equiv.ulift),
      Nat.card_zmod]
  -- the factorial is one
  have hfact : ∀ n, bhargavaFactorial (ULift (ZMod 2)) n = 1 := by
    intro n
    have hI : factorialIdeal (ULift (ZMod 2)) n = ⊤ := by
      unfold factorialIdeal
      rw [← Ideal.one_eq_top]
      apply finprod_eq_one_of_forall_eq_one
      intro P
      rw [if_pos (hbot P)]
    unfold bhargavaFactorial
    rw [hI]
    have hsub : Subsingleton (ULift (ZMod 2) ⧸ (⊤ : Ideal (ULift (ZMod 2)))) :=
      Ideal.Quotient.subsingleton_iff.2 rfl
    exact Nat.card_of_subsingleton 0
  -- the rank difference is zero
  have hunit : Subsingleton (ULift (ZMod 2))ˣ := by
    have h01 : ∀ y : ZMod 2, y ≠ 0 → y = 1 := by decide
    have h1 : ∀ a : (ULift (ZMod 2))ˣ, a = 1 := fun a =>
      Units.ext (ULift.ext _ _ (h01 a.val.down (fun h0 => a.ne_zero (ULift.ext _ _ h0))))
    exact ⟨fun a b => (h1 a).trans (h1 b).symm⟩
  have hcl : Subsingleton (ClassGroup (ULift (ZMod 2))) :=
    Fintype.card_le_one_iff_subsingleton.1 (card_classGroup_eq_one (R := ULift (ZMod 2))).le
  have hrank : rankDifference (ULift (ZMod 2)) = 0 := by
    unfold rankDifference
    rw [rank_subsingleton', rank_subsingleton']
    exact sub_self _
  -- the Dirichlet coefficient is nonnegative
  have hdC : ∀ n, 0 ≤ dirichletCoefficient (ULift (ZMod 2)) n := by
    intro n
    unfold dirichletCoefficient
    apply finsum_nonneg
    intro P
    apply Finset.sum_nonneg
    intro k _
    split_ifs
    · exact Real.log_natCast_nonneg _
    · exact le_refl _
  -- the zeta function on the half-plane of convergence
  have hZG : ∀ s : ℂ, 1 < s.re → Z s = (1 - (2 : ℂ) ^ (-s))⁻¹ := by
    intro s hs
    have h1 := (hZ.2 s hs).unique
      (hasProd_single (⟨⊥, Ideal.bot_isMaximal⟩ : ClosedPoint (ULift (ZMod 2)))
        (fun b' hb' => (hb' (Subtype.ext (hbot b'))).elim))
    rw [h1, hres, Nat.cast_ofNat]
  have hdiff : Differentiable ℂ (fun s : ℂ => 1 - (2 : ℂ) ^ (-s)) := fun s =>
    ((differentiableAt_id.neg).const_cpow (Or.inl two_ne_zero)).const_sub 1
  have hGm : ∀ x : ℂ, MeromorphicAt (fun s : ℂ => (1 - (2 : ℂ) ^ (-s))⁻¹) x := fun x =>
    (hdiff.analyticAt x).meromorphicAt.inv
  have hne : ∀ ρ : ℂ, 0 < ρ.re → 1 - (2 : ℂ) ^ (-ρ) ≠ 0 := by
    intro ρ hρ h0
    have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    have hn : ‖(2 : ℂ) ^ (-ρ)‖ = (2 : ℝ) ^ (-ρ).re := by
      rw [h2]
      exact Complex.norm_cpow_eq_rpow_re_of_pos two_pos _
    have hlt : (2 : ℝ) ^ (-ρ).re < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by rw [Complex.neg_re]; linarith)
    have h1 : (2 : ℂ) ^ (-ρ) = 1 := (sub_eq_zero.1 h0).symm
    rw [h1, norm_one] at hn
    linarith
  -- identity principle
  have hF : MeromorphicOn (fun s : ℂ => Z s - (1 - (2 : ℂ) ^ (-s))⁻¹) Set.univ :=
    fun x _ => (hZ.1 x).sub (hGm x)
  have htop2 : meromorphicOrderAt (fun s : ℂ => Z s - (1 - (2 : ℂ) ^ (-s))⁻¹) 2 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have hre : (1 : ℝ) < (2 : ℂ).re := by norm_num
    have hev : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
      (Complex.continuous_re.tendsto 2).eventually_const_lt hre
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with z hz
    show Z z - (1 - (2 : ℂ) ^ (-z))⁻¹ = 0
    rw [hZG z hz, sub_self]
  have htop : ∀ ρ : ℂ,
      meromorphicOrderAt (fun s : ℂ => Z s - (1 - (2 : ℂ) ^ (-s))⁻¹) ρ = ⊤ := by
    intro ρ
    by_contra hcon
    exact hF.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ ρ) (Set.mem_univ 2) hcon htop2
  have hkey : ∀ ρ : ℂ, 0 < ρ.re → ¬ 0 < meromorphicOrderAt Z ρ := by
    intro ρ hρ ho
    have hev : Z =ᶠ[𝓝[≠] ρ] (fun s : ℂ => (1 - (2 : ℂ) ^ (-s))⁻¹) := by
      filter_upwards [meromorphicOrderAt_eq_top_iff.1 (htop ρ)] with z hz
      exact sub_eq_zero.1 hz
    have hcont : Tendsto (fun s : ℂ => (1 - (2 : ℂ) ^ (-s))⁻¹) (𝓝[≠] ρ)
        (𝓝 (1 - (2 : ℂ) ^ (-ρ))⁻¹) :=
      ((hdiff.continuous.continuousAt).inv₀ (hne ρ hρ)).tendsto.mono_left nhdsWithin_le_nhds
    have h0 := tendsto_nhds_unique (hcont.congr' hev.symm)
      (tendsto_zero_of_meromorphicOrderAt_pos ho)
    exact hne ρ hρ (inv_eq_zero.1 h0)
  -- the sums over zeros vanish
  have hzero : ∀ (n : ℕ) (T : ℝ), zerosUpTo Z n T = 0 := by
    intro n T
    unfold zerosUpTo
    apply finsum_eq_zero_of_forall_eq_zero
    intro ρ
    refine if_neg ?_
    rintro ⟨h0, -, -, ho⟩
    cases horder : meromorphicOrderAt Z ρ with
    | top =>
      rw [horder] at ho
      exact lt_irrefl (0 : ℤ) ho
    | coe m =>
      rw [horder] at ho
      have ho' : (0 : ℤ) < m := ho
      have hpos : (0 : WithTop ℤ) < meromorphicOrderAt Z ρ := by
        rw [horder]
        exact_mod_cast ho'
      exact hkey ρ h0 hpos
  have hS0 : ∀ n : ℕ, 0 < n → S n = 0 := by
    intro n hn
    have h1 := hS n hn
    rw [show zerosUpTo Z n = fun _ => 0 from funext (hzero n)] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  -- the ratio does not tend to one
  have hhalf : (1 / 2 : ℝ) < ‖(1 : ℂ)‖ := by
    rw [norm_one]
    norm_num
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hT.norm.eventually_const_lt hhalf)
  obtain ⟨n, hn⟩ := exists_nat_ge
    (max (max (N : ℝ) (Real.exp (1 + γD - Real.eulerMascheroniConstant + 1)))
      (max (1 - CD / 2) 1))
  have hnN : N ≤ n := by
    exact_mod_cast (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
  have hnexp : Real.exp (1 + γD - Real.eulerMascheroniConstant + 1) ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnCD : 1 - CD / 2 ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hnpos : 0 < n := by
    exact_mod_cast (lt_of_lt_of_le one_pos hn1)
  have hN' := hN n hnN
  rw [hfact n, hrank, hS0 n hnpos, Nat.cast_one, Real.rpow_zero, Complex.ofReal_one, one_mul,
    sub_zero, norm_div, norm_one, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_exp,
    Complex.ofReal_re] at hN'
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = -(1 + γD - Real.eulerMascheroniConstant) * (n : ℝ) +
      (dirichletCoefficient (ULift (ZMod 2)) n + CD) / 2 := ⟨_, rfl⟩
  rw [← hE] at hN'
  have hE1 : (1 : ℝ) ≤ (n : ℝ) * (1 + γD - Real.eulerMascheroniConstant + 1) + E := by
    have hd := hdC n
    rw [hE]
    nlinarith
  have h1 : Real.exp ((n : ℝ) * (1 + γD - Real.eulerMascheroniConstant + 1)) ≤ (n : ℝ) ^ n := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hnexp n
  have h2 : (2 : ℝ) ≤ (n : ℝ) ^ n * Real.exp E := by
    calc (2 : ℝ) ≤ Real.exp 1 := by
          have := Real.add_one_le_exp 1
          linarith
      _ ≤ Real.exp ((n : ℝ) * (1 + γD - Real.eulerMascheroniConstant + 1) + E) :=
          Real.exp_le_exp.2 hE1
      _ = Real.exp ((n : ℝ) * (1 + γD - Real.eulerMascheroniConstant + 1)) * Real.exp E :=
          Real.exp_add _ _
      _ ≤ (n : ℝ) ^ n * Real.exp E := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have h3 : 1 / ((n : ℝ) ^ n * Real.exp E) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos h2
  linarith
