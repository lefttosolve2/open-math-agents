import OMAStatements.S_mo_185585
import Mathlib

/-!
Parts 1 to 4 are formal consequences of the axioms of the abstract Dolbeault calculus (Hodge
decomposition, orthogonality of harmonic and exact forms, constancy of holomorphic and of real
pluriharmonic functions).  Part 5 is witnessed by a small algebraic model: functions are pairs
`(a, b)` of complex numbers (constant part and coefficient of one non-constant function),
`(0,1)`-forms are pairs (harmonic part, exact part), `(1,1)`-forms are complex numbers.
-/

open OMA.S_mo_185585 in
theorem OMA.solution : type_of% @OMA.S_mo_185585.main := by
  have HF : ∀ K : CompactKahlerDolbeault,
      (∀ f g : K.Fun, K.negFun (K.addFun f (K.negFun g)) = K.addFun g (K.negFun f)) ∧
      (∀ φ ψ A B : K.Fun, K.addFun φ (K.negFun ψ) = K.addFun A A →
        K.addFun A B = K.zeroFun → K.addFun ψ A = K.addFun φ B) := by
    intro K
    let _ : AddCommGroup K.Fun :=
      { add := K.addFun
        zero := K.zeroFun
        neg := K.negFun
        add_assoc := K.addFun_assoc
        zero_add := K.zeroFun_add
        add_zero := fun a => (K.addFun_comm a K.zeroFun).trans (K.zeroFun_add a)
        neg_add_cancel := fun a => (K.addFun_comm (K.negFun a) a).trans (K.addFun_neg a)
        add_comm := K.addFun_comm
        nsmul := @nsmulRec _ ⟨K.zeroFun⟩ ⟨K.addFun⟩
        zsmul := @zsmulRec _ ⟨K.zeroFun⟩ ⟨K.addFun⟩ ⟨K.negFun⟩ (@nsmulRec _ ⟨K.zeroFun⟩ ⟨K.addFun⟩)
        nsmul_zero := fun _ => rfl
        nsmul_succ := fun _ _ => rfl
        zsmul_zero' := fun _ => rfl
        zsmul_succ' := fun _ _ => rfl
        zsmul_neg' := fun _ _ => rfl }
    constructor
    · intro f g
      show -(f + -g) = g + -f
      abel
    · intro φ ψ A B h1 h2
      have h1' : φ + -ψ = A + A := h1
      have h2' : A + B = 0 := h2
      show ψ + A = φ + B
      have hB : B = -A := eq_neg_of_add_eq_zero_right h2'
      have hφ : φ = A + A + ψ := by
        rw [← h1']
        abel
      rw [hB, hφ]
      abel
  have H11 : ∀ K : CompactKahlerDolbeault,
      (∀ D E : K.Form11, K.add11 (K.neg11 D) (K.neg11 (K.neg11 E)) =
        K.neg11 (K.add11 D (K.neg11 E))) ∧
      (∀ x : K.Form11, x = K.add11 x x → x = K.zero11) := by
    intro K
    let _ : AddCommGroup K.Form11 :=
      { add := K.add11
        zero := K.zero11
        neg := K.neg11
        add_assoc := K.add11_assoc
        zero_add := K.zero11_add
        add_zero := fun a => (K.add11_comm a K.zero11).trans (K.zero11_add a)
        neg_add_cancel := fun a => (K.add11_comm (K.neg11 a) a).trans (K.add11_neg a)
        add_comm := K.add11_comm
        nsmul := @nsmulRec _ ⟨K.zero11⟩ ⟨K.add11⟩
        zsmul := @zsmulRec _ ⟨K.zero11⟩ ⟨K.add11⟩ ⟨K.neg11⟩ (@nsmulRec _ ⟨K.zero11⟩ ⟨K.add11⟩)
        nsmul_zero := fun _ => rfl
        nsmul_succ := fun _ _ => rfl
        zsmul_zero' := fun _ => rfl
        zsmul_succ' := fun _ _ => rfl
        zsmul_neg' := fun _ _ => rfl }
    constructor
    · intro D E
      show -D + - -E = -(D + -E)
      abel
    · intro x h
      have h' : x = x + x := h
      show x = 0
      have h3 : x + x = x + 0 := by
        rw [add_zero]
        exact h'.symm
      exact add_left_cancel h3
  have hbeta : ∀ (K : CompactKahlerDolbeault) (X : HolVecField K) (φ : K.Fun),
      K.dbar φ = K.smul01 (-(1 / 2 : ℂ)) X.contractOmega →
      X.contractOmega = K.dbar (K.smulFun (-2) φ) := by
    intro K X φ hφ
    rw [K.dbar_smul, hφ, K.smul01_smul, show (-2 : ℂ) * (-(1 / 2)) = 1 by norm_num,
      K.one_smul01]
  have P1 : ∀ (K : CompactKahlerDolbeault) (X : HolVecField K),
      (∃ p : K.Pt, X.vanishesAt p) → HasComplexPotential K X := by
    rintro K X ⟨p, hp⟩
    obtain ⟨α, f, hα, hβ⟩ := K.hodge_decomp_01 X.contractOmega X.contractOmega_closed
    obtain ⟨c, hc⟩ := K.holomorphic_const _
      (X.pair10_holomorphic (K.conj01 α) (K.kahler_conj_harmonic α hα))
    have hc0 : c = 0 := by
      have h := X.pair10_vanish (K.conj01 α) p hp
      rw [hc, K.eval_constFun] at h
      exact h
    have hint : K.l2Inner α X.contractOmega = 0 := by
      rw [X.l2_contract_identity, hc, hc0, K.constFun_zero, K.intFun_zero]
    have hαα : K.l2Inner α α = 0 := by
      have h := hint
      rw [hβ, K.l2Inner_add_right, K.l2Inner_harmonic_exact α f hα, add_zero] at h
      exact h
    have hα0 := K.l2Inner_self_eq_zero α hαα
    refine ⟨K.smulFun (-(1 / 2 : ℂ)) f, ?_⟩
    rw [K.dbar_smul, hβ, hα0, K.zero01_add]
  have P3 : ∀ (K : CompactKahlerDolbeault) (X : HolVecField K) (φ : K.Fun),
      K.dbar φ = K.smul01 (-(1 / 2 : ℂ)) X.contractOmega →
      lieReOmega K X = K.smul11 (-(2 : ℂ) * Complex.I) (K.ddbar (imPart K φ)) := by
    intro K X φ hφ
    have hdel : K.del01 X.contractOmega = K.smul11 (-2) (K.ddbar φ) := by
      rw [hbeta K X φ hφ, K.del01_dbar, K.ddbar_smul]
    have hm1 : ∀ η, K.smul11 (-1) η = K.neg11 η := fun η => by
      rw [K.neg_smul11, K.one_smul11]
    have s1 : (1 / 2 : ℂ) * -2 = -1 := by norm_num
    have s2 : (1 / 2 : ℂ) * (starRingEnd ℂ) (-2) = -1 := by
      have e : (starRingEnd ℂ) (-2 : ℂ) = -2 := by rw [map_neg, Complex.conj_ofNat]
      rw [e]
      norm_num
    have s3 : -(2 : ℂ) * Complex.I * -(Complex.I / 2) = -1 := by
      linear_combination Complex.I_mul_I
    show K.add11 (K.smul11 (1 / 2) (K.del01 X.contractOmega))
        (K.smul11 (1 / 2) (K.conj11 (K.del01 X.contractOmega))) =
      K.smul11 (-(2 : ℂ) * Complex.I)
        (K.ddbar (K.smulFun (-(Complex.I / 2)) (K.addFun φ (K.negFun (K.conjFun φ)))))
    rw [hdel, K.conj11_smul, K.conj11_ddbar, K.smul11_smul, K.smul11_smul, K.ddbar_smul,
      K.smul11_smul, K.ddbar_add, K.ddbar_neg, s1, s2, s3]
    simp only [hm1]
    exact (H11 K).1 _ _
  refine ⟨P1, ?_, P3, ?_, ?_⟩
  · rintro K X ⟨φ, hφ⟩ α hα
    have hβ := hbeta K X φ hφ
    obtain ⟨c, hc⟩ := K.holomorphic_const _
      (X.pair10_holomorphic _ (K.kahler_conj_harmonic α hα))
    have h := X.l2_contract_identity α
    rw [hβ, K.l2Inner_harmonic_exact α _ hα, hc] at h
    have hc0 := K.intFun_const_eq_zero c h.symm
    rw [hc, hc0, K.constFun_zero]
  · intro K X hv
    constructor
    · rintro ⟨φ, hreal, hφ⟩
      have hdd0 : K.ddbar K.zeroFun = K.zero11 := by
        apply (H11 K).2
        rw [← K.ddbar_add, K.zeroFun_add]
      rw [P3 K X φ hφ]
      show K.smul11 (-(2 : ℂ) * Complex.I)
        (K.ddbar (K.smulFun (-(Complex.I / 2)) (K.addFun φ (K.negFun (K.conjFun φ))))) =
        K.zero11
      rw [hreal, K.addFun_neg, K.ddbar_smul, hdd0, K.smul11_zero, K.smul11_zero]
    · intro hlie
      obtain ⟨φ, hφ⟩ := P1 K X hv
      have h3 := P3 K X φ hφ
      rw [hlie] at h3
      have hne : -(2 : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr two_ne_zero) Complex.I_ne_zero
      have hdd : K.ddbar (imPart K φ) = K.zero11 := by
        have h4 := congrArg (K.smul11 (-(2 : ℂ) * Complex.I)⁻¹) h3
        rw [K.smul11_zero, K.smul11_smul, inv_mul_cancel₀ hne, K.one_smul11] at h4
        exact h4.symm
      have hs : (starRingEnd ℂ) (-(Complex.I / 2)) = Complex.I / 2 := by
        rw [map_neg, map_div₀, Complex.conj_I, Complex.conj_ofNat, neg_div, neg_neg]
      have hreal : K.conjFun (imPart K φ) = imPart K φ := by
        show K.conjFun (K.smulFun (-(Complex.I / 2)) (K.addFun φ (K.negFun (K.conjFun φ)))) =
          K.smulFun (-(Complex.I / 2)) (K.addFun φ (K.negFun (K.conjFun φ)))
        rw [K.conjFun_smul, K.conjFun_add, K.conjFun_neg, K.conjFun_conjFun, hs,
          K.neg_smulFun, ← K.smulFun_neg, (HF K).1]
      obtain ⟨c, hc⟩ := K.pluriharmonic_real_const _ hreal hdd
      have hw : K.addFun φ (K.negFun (K.conjFun φ)) = K.constFun (2 * Complex.I * c) := by
        have h5 := congrArg (K.smulFun (2 * Complex.I)) hc
        have e : K.smulFun (2 * Complex.I) (imPart K φ) =
            K.addFun φ (K.negFun (K.conjFun φ)) := by
          show K.smulFun (2 * Complex.I)
            (K.smulFun (-(Complex.I / 2)) (K.addFun φ (K.negFun (K.conjFun φ)))) = _
          rw [K.smulFun_smul,
            show (2 * Complex.I) * (-(Complex.I / 2)) = (1 : ℂ) by
              linear_combination (-1 : ℂ) * Complex.I_mul_I,
            K.one_smulFun]
        rw [e, K.smulFun_const] at h5
        exact h5
      have hAA : K.constFun (2 * Complex.I * c) =
          K.addFun (K.constFun (Complex.I * c)) (K.constFun (Complex.I * c)) := by
        rw [← K.constFun_add]
        congr 1
        ring
      have hAB : K.addFun (K.constFun (Complex.I * c)) (K.constFun (-(Complex.I * c))) =
          K.zeroFun := by
        rw [← K.constFun_add, add_neg_cancel, K.constFun_zero]
      have key := (HF K).2 φ (K.conjFun φ) _ _ (hw.trans hAA) hAB
      refine ⟨K.addFun φ (K.constFun (-(Complex.I * c))), ?_, ?_⟩
      · rw [K.conjFun_add, K.conjFun_const,
          show (starRingEnd ℂ) (-(Complex.I * (c : ℂ))) = Complex.I * c by
            rw [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg]]
        exact key
      · rw [K.dbar_add, K.dbar_const, K.add01_zero]
        exact hφ
  · let K0 : CompactKahlerDolbeault :=
      { Pt := Unit
        Fun := ℂ × ℂ
        zeroFun := 0
        addFun := fun f g => f + g
        negFun := fun f => -f
        addFun_comm := fun f g => add_comm f g
        addFun_assoc := fun f g h => add_assoc f g h
        zeroFun_add := fun f => zero_add f
        addFun_neg := fun f => add_neg_cancel f
        smulFun := fun c f => c • f
        smulFun_add := fun c f g => smul_add c f g
        smulFun_neg := fun c f => smul_neg c f
        neg_smulFun := fun c f => neg_smul c f
        smulFun_smul := fun a b f => smul_smul a b f
        one_smulFun := fun f => one_smul ℂ f
        Form01 := ℂ × ℂ
        zero01 := 0
        add01 := fun f g => f + g
        neg01 := fun f => -f
        zero01_add := fun f => zero_add f
        add01_zero := fun f => add_zero f
        smul01 := fun c f => c • f
        smul01_smul := fun a b f => smul_smul a b f
        one_smul01 := fun f => one_smul ℂ f
        Form10 := ℂ × ℂ
        Form11 := ℂ
        zero11 := 0
        add11 := fun f g => f + g
        neg11 := fun f => -f
        add11_comm := fun f g => add_comm f g
        add11_assoc := fun f g h => add_assoc f g h
        zero11_add := fun f => zero_add f
        add11_neg := fun f => add_neg_cancel f
        smul11 := fun c f => c * f
        smul11_add := fun c f g => mul_add c f g
        smul11_neg := fun c f => mul_neg c f
        neg_smul11 := fun c f => neg_mul c f
        smul11_smul := fun a b f => (mul_assoc a b f).symm
        one_smul11 := fun f => one_mul f
        smul11_zero := fun c => mul_zero c
        eval := fun f _ => f.1
        constFun := fun c => (c, 0)
        eval_constFun := fun _ _ => rfl
        constFun_add := fun a b => Prod.ext rfl (add_zero (0 : ℂ)).symm
        constFun_zero := rfl
        smulFun_const := fun a b => Prod.ext rfl (mul_zero a)
        conjFun := fun f => (starRingEnd ℂ f.1, starRingEnd ℂ f.2)
        conjFun_conjFun := fun f => Prod.ext (Complex.conj_conj f.1) (Complex.conj_conj f.2)
        conjFun_add := fun f g => Prod.ext (map_add (starRingEnd ℂ) f.1 g.1)
          (map_add (starRingEnd ℂ) f.2 g.2)
        conjFun_neg := fun f => Prod.ext (map_neg (starRingEnd ℂ) f.1)
          (map_neg (starRingEnd ℂ) f.2)
        conjFun_smul := fun c f => Prod.ext (map_mul (starRingEnd ℂ) c f.1)
          (map_mul (starRingEnd ℂ) c f.2)
        conjFun_const := fun c => Prod.ext rfl (map_zero (starRingEnd ℂ))
        dbar := fun f => (0, f.2)
        dbar_add := fun f g => Prod.ext (add_zero (0 : ℂ)).symm rfl
        dbar_neg := fun f => Prod.ext (neg_zero (G := ℂ)).symm rfl
        dbar_smul := fun c f => Prod.ext (mul_zero c).symm rfl
        dbar_const := fun _ => rfl
        del01 := fun α => α.2
        del01_smul := fun _ _ => rfl
        ddbar := fun f => f.2
        del01_dbar := fun _ => rfl
        ddbar_add := fun _ _ => rfl
        ddbar_neg := fun _ => rfl
        ddbar_smul := fun _ _ => rfl
        conj11 := fun η => -(starRingEnd ℂ η)
        conj11_smul := fun c η => by
          show -(starRingEnd ℂ (c * η)) = starRingEnd ℂ c * -(starRingEnd ℂ η)
          rw [map_mul, mul_neg]
        conj11_ddbar := fun _ => rfl
        isDbarClosed01 := fun _ => True
        isHarmonic01 := fun α => α.2 = 0
        isHolomorphic10 := fun β => β.2 = 0
        conj01 := fun α => (starRingEnd ℂ α.1, starRingEnd ℂ α.2)
        kahler_conj_harmonic := fun α (h : α.2 = 0) => by
          show starRingEnd ℂ α.2 = 0
          rw [h, map_zero]
        hodge_decomp_01 := fun β _ =>
          ⟨(β.1, 0), (0, β.2), rfl, Prod.ext (add_zero β.1).symm (zero_add β.2).symm⟩
        l2Inner := fun α β => starRingEnd ℂ α.1 * β.1 + starRingEnd ℂ α.2 * β.2
        l2Inner_add_right := fun α β γ => by
          show starRingEnd ℂ α.1 * (β.1 + γ.1) + starRingEnd ℂ α.2 * (β.2 + γ.2) =
            (starRingEnd ℂ α.1 * β.1 + starRingEnd ℂ α.2 * β.2) +
              (starRingEnd ℂ α.1 * γ.1 + starRingEnd ℂ α.2 * γ.2)
          ring
        l2Inner_smul_right := fun α c β => by
          show starRingEnd ℂ α.1 * (c * β.1) + starRingEnd ℂ α.2 * (c * β.2) =
            c * (starRingEnd ℂ α.1 * β.1 + starRingEnd ℂ α.2 * β.2)
          ring
        l2Inner_harmonic_exact := fun α f (h : α.2 = 0) => by
          show starRingEnd ℂ α.1 * 0 + starRingEnd ℂ α.2 * f.2 = 0
          rw [mul_zero, zero_add, h, map_zero, zero_mul]
        l2Inner_self_eq_zero := fun α
            (h : starRingEnd ℂ α.1 * α.1 + starRingEnd ℂ α.2 * α.2 = 0) => by
          have h' : ((Complex.normSq α.1 + Complex.normSq α.2 : ℝ) : ℂ) = 0 := by
            rw [Complex.ofReal_add, Complex.normSq_eq_conj_mul_self,
              Complex.normSq_eq_conj_mul_self]
            exact h
          have h'' : Complex.normSq α.1 + Complex.normSq α.2 = 0 := by exact_mod_cast h'
          have a1 := Complex.normSq_nonneg α.1
          have a2 := Complex.normSq_nonneg α.2
          exact Prod.ext (Complex.normSq_eq_zero.mp (by linarith))
            (Complex.normSq_eq_zero.mp (by linarith))
        intFun := fun f => f.1 + f.2
        intFun_zero := add_zero (0 : ℂ)
        intFun_const_eq_zero := fun c (h : c + 0 = 0) => by rwa [add_zero] at h
        holomorphic_const := fun f (h : ((0, f.2) : ℂ × ℂ) = 0) => ⟨f.1, Prod.ext rfl (by
          have h2 : f.2 = 0 := congrArg Prod.snd h
          exact h2)⟩
        pluriharmonic_real_const := fun f hc hd =>
          ⟨f.1.re, Prod.ext (Complex.conj_eq_iff_re.mp (congrArg Prod.fst hc)).symm hd⟩ }
    let mk : ∀ (van : Prop) (ω : ℂ × ℂ), (van → ω.1 = 0) → HolVecField K0 :=
      fun van ω hω =>
      { vanishesAt := fun _ => van
        contractOmega := ω
        contractOmega_closed := trivial
        pair10 := fun β => (β.1 * ω.1, β.2 * ω.2)
        pair10_holomorphic := fun β (h : β.2 = 0) => Prod.ext rfl (by
          show β.2 * ω.2 = 0
          rw [h, zero_mul])
        pair10_vanish := fun β _ hv => by
          show β.1 * ω.1 = 0
          rw [hω hv, mul_zero]
        l2_contract_identity := fun _ => rfl }
    refine ⟨K0, ((1, 0) : ℂ × ℂ), mk True (0, 0) (fun _ => rfl),
      mk True (0, Complex.I) (fun _ => rfl), mk False (1, 0) (fun h => h.elim),
      rfl, ?_, ⟨(), trivial⟩, ?_, ?_, ⟨(), trivial⟩, ?_, ?_, ?_, fun _ h => h, ?_⟩
    · intro h
      have h' : (1 : ℂ) = 0 := congrArg Prod.fst h
      exact one_ne_zero h'
    · show (1 / 2 : ℂ) * (0 : ℂ) + (1 / 2) * -(starRingEnd ℂ 0) = 0
      simp
    · refine ⟨(0 : ℂ × ℂ), Prod.ext (map_zero (starRingEnd ℂ)) (map_zero (starRingEnd ℂ)), ?_⟩
      refine Prod.ext ?_ ?_
      · show (0 : ℂ) = -(1 / 2 : ℂ) * 0
        rw [mul_zero]
      · show (0 : ℂ) = -(1 / 2 : ℂ) * 0
        rw [mul_zero]
    · show (1 / 2 : ℂ) * Complex.I + (1 / 2) * -(starRingEnd ℂ Complex.I) ≠ 0
      rw [Complex.conj_I, neg_neg]
      intro h
      have h' : Complex.I = 0 := by linear_combination h
      exact Complex.I_ne_zero h'
    · refine ⟨((0, -(Complex.I / 2)) : ℂ × ℂ), ?_⟩
      refine Prod.ext ?_ ?_
      · show (0 : ℂ) = -(1 / 2 : ℂ) * 0
        rw [mul_zero]
      · show -(Complex.I / 2) = -(1 / 2 : ℂ) * Complex.I
        ring
    · rintro ⟨φ, hr, hφ⟩
      have h2 : φ.2 = -(1 / 2 : ℂ) * Complex.I := congrArg Prod.snd hφ
      have h3 : starRingEnd ℂ φ.2 = φ.2 := congrArg Prod.snd hr
      rw [h2] at h3
      have h4 : (-(1 / 2 : ℂ) * Complex.I).im = 0 := Complex.conj_eq_iff_im.mp h3
      rw [Complex.mul_I_im] at h4
      norm_num at h4
    · rintro ⟨φ, hφ⟩
      have h1 : (0 : ℂ) = -(1 / 2 : ℂ) * 1 := congrArg Prod.fst hφ
      norm_num at h1
