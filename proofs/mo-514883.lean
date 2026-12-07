import OMAStatements.S_mo_514883

/-!
# Counterexample to Qualitative Inheritance on Characteristic Subgroups (MO 514883)

Disproves `OMA.S_mo_514883.main` using `n = 3`, `φ = T3.trans T1 ∈ IA(F₃)` (`φ^ab = id`),
and the index-8 characteristic subgroup `N = ker(F₃ → (ZMod 2)³)`.
On `N^ab`, `φ|_N` has real eigenvalue `3 + 2√2 > 1` (witnessed by a wreath-product
cocycle into `ℤ[√2]`), so `φ|_N^ab` neither has finite order nor has eigenvalues in `[-1, 1]`.
-/

namespace OMA.P_mo_514883

abbrev F3 := FreeGroup (Fin 3)

private def ga : F3 := FreeGroup.of 0
private def gb : F3 := FreeGroup.of 1
private def gc : F3 := FreeGroup.of 2

private noncomputable def T1_to : F3 →* F3 :=
  FreeGroup.lift fun i => match i with
    | 0 => ga
    | 1 => gb
    | 2 => gc * (ga * gb * ga⁻¹ * gb⁻¹)

private noncomputable def T1_inv : F3 →* F3 :=
  FreeGroup.lift fun i => match i with
    | 0 => ga
    | 1 => gb
    | 2 => gc * (gb * ga * gb⁻¹ * ga⁻¹)

private noncomputable def T1 : F3 ≃* F3 where
  toFun := T1_to
  invFun := T1_inv
  left_inv x := by
    change (T1_inv.comp T1_to) x = (MonoidHom.id F3) x
    congr 1
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> simp [T1_to, T1_inv, ga, gb, gc, mul_assoc]
  right_inv x := by
    change (T1_to.comp T1_inv) x = (MonoidHom.id F3) x
    congr 1
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> simp [T1_to, T1_inv, ga, gb, gc, mul_assoc]
  map_mul' := T1_to.map_mul

private noncomputable def T3_to : F3 →* F3 :=
  FreeGroup.lift fun i => match i with
    | 0 => gc * ga * gc⁻¹
    | 1 => gb
    | 2 => gc

private noncomputable def T3_inv : F3 →* F3 :=
  FreeGroup.lift fun i => match i with
    | 0 => gc⁻¹ * ga * gc
    | 1 => gb
    | 2 => gc

private noncomputable def T3 : F3 ≃* F3 where
  toFun := T3_to
  invFun := T3_inv
  left_inv x := by
    change (T3_inv.comp T3_to) x = (MonoidHom.id F3) x
    congr 1
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> simp [T3_to, T3_inv, ga, gb, gc, mul_assoc]
  right_inv x := by
    change (T3_to.comp T3_inv) x = (MonoidHom.id F3) x
    congr 1
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> simp [T3_to, T3_inv, ga, gb, gc, mul_assoc]
  map_mul' := T3_to.map_mul

private noncomputable def phi : F3 ≃* F3 := T3.trans T1

private lemma fg_lift_of {α G : Type*} [Group G] (f : α → G) (i : α) :
    FreeGroup.lift f (FreeGroup.of i) = f i := by simp

private lemma phi_ab_eq_id : Abelianization.map phi.toMonoidHom = MonoidHom.id _ := by
  apply Abelianization.hom_ext
  apply FreeGroup.ext_hom
  intro i
  fin_cases i
  · change Abelianization.of (T1_to (T3_to ga)) = Abelianization.of ga
    apply Additive.ofMul.injective
    simp only [T3_to, T1_to, ga, gb, gc, fg_lift_of, map_mul, map_inv, ofMul_mul, ofMul_inv]
    abel
  · change Abelianization.of (T1_to (T3_to gb)) = Abelianization.of gb
    simp [T3_to, T1_to, ga, gb, gc]
  · change Abelianization.of (T1_to (T3_to gc)) = Abelianization.of gc
    apply Additive.ofMul.injective
    simp only [T3_to, T1_to, ga, gb, gc, fg_lift_of, map_mul, map_inv, ofMul_mul, ofMul_inv]
    abel

/-! ### Finite-index characteristic subgroup `N = ker(F₃ → (ZMod 2)³)` -/

private noncomputable def piQ : F3 →* Multiplicative (Fin 3 → ZMod 2) :=
  FreeGroup.lift fun i => Multiplicative.ofAdd fun j => if j = i then 1 else 0

private noncomputable def N : Subgroup F3 := MonoidHom.ker piQ

private lemma mem_N_iff (w : F3) : w ∈ N ↔ ∀ ρ : F3 →* Multiplicative (ZMod 2), ρ w = 1 := by
  constructor
  · intro hw ρ
    let e : Multiplicative (Fin 3 → ZMod 2) →* Multiplicative (ZMod 2) :=
      AddMonoidHom.toMultiplicative
        { toFun := fun f =>
            f 0 * Multiplicative.toAdd (ρ ga) +
            f 1 * Multiplicative.toAdd (ρ gb) +
            f 2 * Multiplicative.toAdd (ρ gc)
          map_zero' := by simp
          map_add' := fun x y => by simp; ring }
    have hcomp : ρ = e.comp piQ := by
      apply FreeGroup.ext_hom
      intro i
      fin_cases i <;> simp [e, piQ, ga, gb, gc]
    rw [hcomp, MonoidHom.comp_apply, (MonoidHom.mem_ker.mp hw), map_one]
  · intro h
    rw [N, MonoidHom.mem_ker]
    apply Multiplicative.toAdd.injective
    ext j
    let evalJ : Multiplicative (Fin 3 → ZMod 2) →* Multiplicative (ZMod 2) :=
      AddMonoidHom.toMultiplicative
        { toFun := fun f => f j
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
    have hj := h (evalJ.comp piQ)
    simpa [evalJ] using congrArg Multiplicative.toAdd hj

private instance : N.Characteristic := by
  rw [Subgroup.characteristic_iff_comap_le]
  intro e w hw
  rw [Subgroup.mem_comap, mem_N_iff] at hw
  rw [mem_N_iff]
  intro ρ
  simpa using hw (ρ.comp e.symm.toMonoidHom)

private instance : N.FiniteIndex :=
  letI : Finite (F3 ⧸ N) := Finite.of_injective _ (QuotientGroup.kerLift_injective piQ)
  ⟨Nat.card_pos.ne'⟩

private noncomputable def phiN : N →* N where
  toFun x := ⟨phi x.1, (mem_N_iff _).mpr fun ρ => (mem_N_iff x.1).mp x.2 (ρ.comp phi.toMonoidHom)⟩
  map_one' := Subtype.ext phi.map_one
  map_mul' x y := Subtype.ext (phi.map_mul x.1 y.1)

/-! ### Decidable `ℤ[√2]` arithmetic and `Fin 8` wreath product -/

abbrev ZSqrt2 := ℤ × ℤ

private def zadd (x y : ZSqrt2) : ZSqrt2 := (x.1 + y.1, x.2 + y.2)
private def zneg (x : ZSqrt2) : ZSqrt2 := (-x.1, -x.2)
private def zsub (x y : ZSqrt2) : ZSqrt2 := (x.1 - y.1, x.2 - y.2)
private def zmul (x y : ZSqrt2) : ZSqrt2 := (x.1 * y.1 + 2 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
private def zlam : ZSqrt2 := (3, 2)

private noncomputable def toReal (x : ZSqrt2) : ℝ := (x.1 : ℝ) + (x.2 : ℝ) * Real.sqrt 2

private lemma toReal_zero : toReal (0, 0) = 0 := by simp [toReal]

private lemma toReal_zadd (x y : ZSqrt2) : toReal (zadd x y) = toReal x + toReal y := by
  dsimp [toReal, zadd]
  push_cast
  ring

private lemma toReal_zsub (x y : ZSqrt2) : toReal (zsub x y) = toReal x - toReal y := by
  dsimp [toReal, zsub]
  push_cast
  ring

private lemma toReal_zmul (x y : ZSqrt2) : toReal (zmul x y) = toReal x * toReal y := by
  dsimp [toReal, zmul]
  push_cast
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc
    (x.1 : ℝ) * (y.1 : ℝ) + 2 * (x.2 : ℝ) * (y.2 : ℝ) +
        ((x.1 : ℝ) * (y.2 : ℝ) + (x.2 : ℝ) * (y.1 : ℝ)) * Real.sqrt 2
        = (x.1 : ℝ) * (y.1 : ℝ) + (Real.sqrt 2 * Real.sqrt 2) * (x.2 : ℝ) * (y.2 : ℝ) +
            ((x.1 : ℝ) * (y.2 : ℝ) + (x.2 : ℝ) * (y.1 : ℝ)) * Real.sqrt 2 := by rw [hs]
    _ = ((x.1 : ℝ) + (x.2 : ℝ) * Real.sqrt 2) * ((y.1 : ℝ) + (y.2 : ℝ) * Real.sqrt 2) := by ring

private def qXor (x y : Fin 8) : Fin 8 :=
  ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow (n := 3) x.isLt y.isLt⟩

private lemma qXor_assoc : ∀ x y z : Fin 8, qXor (qXor x y) z = qXor x (qXor y z) := by decide
private lemma qXor_zero : ∀ x : Fin 8, qXor x 0 = x := by decide
private lemma qZero_xor : ∀ x : Fin 8, qXor 0 x = x := by decide
private lemma qXor_self : ∀ x : Fin 8, qXor x x = 0 := by decide

private def qBit : Fin 3 → Fin 8
  | 0 => 1
  | 1 => 2
  | 2 => 4

private structure Wreath where
  coset : Fin 8
  fn : Fin 8 → ZSqrt2

private lemma wreath_ext {x y : Wreath} (h1 : x.coset = y.coset) (h2 : x.fn = y.fn) : x = y := by
  cases x; cases y; cases h1; cases h2; rfl

private def wOne : Wreath := ⟨0, fun _ => (0, 0)⟩
private def wMul (x y : Wreath) : Wreath :=
  ⟨qXor x.coset y.coset, fun q => zadd (x.fn q) (y.fn (qXor q x.coset))⟩
private def wInv (x : Wreath) : Wreath :=
  ⟨x.coset, fun q => zneg (x.fn (qXor q x.coset))⟩

private lemma wMul_assoc (x y z : Wreath) : wMul (wMul x y) z = wMul x (wMul y z) := by
  apply wreath_ext (qXor_assoc _ _ _)
  funext q
  dsimp [wMul, zadd]
  ext <;> simp [qXor_assoc, add_assoc]

private instance : Group Wreath where
  one := wOne
  mul := wMul
  inv := wInv
  mul_assoc := wMul_assoc
  one_mul x := by
    apply wreath_ext (qZero_xor _)
    funext q
    change zadd (0, 0) (x.fn (qXor q 0)) = x.fn q
    simp [zadd, qXor_zero]
  mul_one x := by
    apply wreath_ext (qXor_zero _)
    funext q
    change zadd (x.fn q) (0, 0) = x.fn q
    simp [zadd]
  inv_mul_cancel x := by
    apply wreath_ext (qXor_self _)
    funext q
    change zadd (zneg (x.fn (qXor q x.coset))) (x.fn (qXor q x.coset)) = (0, 0)
    simp [zadd, zneg]

private def wEdge (q : Fin 8) (g : Fin 3) : ZSqrt2 :=
  match q.val, g.val with
  | 2, 0 => (1, 0)
  | 3, 0 => (-1, 0)
  | 4, _ => (1, -1)
  | 5, _ => (-1, 1)
  | 6, 0 => (0, 1)
  | 6, 1 => (-1, 1)
  | 6, 2 => (-1, 1)
  | 7, 0 => (0, -1)
  | 7, 1 => (1, -1)
  | 7, 2 => (1, -1)
  | _, _ => (0, 0)

private def hCob (q : Fin 8) : ZSqrt2 :=
  match q.val with
  | 1 => (-1, -1)
  | 3 => (-1, -1)
  | 4 => (-1, 0)
  | 5 => (0, -1)
  | 6 => (1, 0)
  | 7 => (-2, -1)
  | _ => (0, 0)

private def Φ : F3 →* Wreath :=
  FreeGroup.lift fun g => ⟨qBit g, fun q => wEdge q g⟩

private def Λ_scale : Wreath →* Wreath where
  toFun x := ⟨x.coset, fun q => zmul zlam (x.fn q)⟩
  map_one' := by
    apply wreath_ext
    · rfl
    · funext q
      change zmul zlam (0, 0) = (0, 0)
      simp [zmul]
  map_mul' x y := by
    apply wreath_ext
    · rfl
    · funext q
      change zmul zlam (zadd (x.fn q) (y.fn (qXor q x.coset))) =
        zadd (zmul zlam (x.fn q)) (zmul zlam (y.fn (qXor q x.coset)))
      dsimp [zmul, zadd]
      ext <;> ring

private def conj_h : Wreath →* Wreath where
  toFun x := ⟨0, hCob⟩⁻¹ * x * ⟨0, hCob⟩
  map_one' := by simp
  map_mul' x y := by simp [mul_assoc]

private lemma coboundary_gen : ∀ g : Fin 3, ∀ q : Fin 8,
    (Φ (phi (FreeGroup.of g))).coset = (conj_h (Λ_scale (Φ (FreeGroup.of g)))).coset ∧
      (Φ (phi (FreeGroup.of g))).fn q = (conj_h (Λ_scale (Φ (FreeGroup.of g)))).fn q := by
  intro g q
  fin_cases g
  · simp only [phi, MulEquiv.coe_trans, Function.comp_apply, T3, T1, MulEquiv.coe_mk,
      Equiv.coe_fn_mk, T3_to, T1_to, ga, gb, gc, fg_lift_of, map_mul, map_inv, Φ,
      Λ_scale, conj_h, MonoidHom.coe_mk, OneHom.coe_mk]
    revert q
    decide
  · simp only [phi, MulEquiv.coe_trans, Function.comp_apply, T3, T1, MulEquiv.coe_mk,
      Equiv.coe_fn_mk, T3_to, T1_to, ga, gb, gc, fg_lift_of, Φ,
      Λ_scale, conj_h, MonoidHom.coe_mk, OneHom.coe_mk]
    revert q
    decide
  · simp only [phi, MulEquiv.coe_trans, Function.comp_apply, T3, T1, MulEquiv.coe_mk,
      Equiv.coe_fn_mk, T3_to, T1_to, ga, gb, gc, fg_lift_of, map_mul, map_inv, Φ,
      Λ_scale, conj_h, MonoidHom.coe_mk, OneHom.coe_mk]
    revert q
    decide

private lemma coboundary_hom : Φ.comp phi.toMonoidHom = conj_h.comp (Λ_scale.comp Φ) := by
  apply FreeGroup.ext_hom
  intro g
  have hc := coboundary_gen g
  apply wreath_ext (hc 0).1
  funext q
  exact (hc q).2

private lemma qToBits_eq_one_iff (q : Fin 8) :
    Multiplicative.ofAdd (fun j : Fin 3 => if (q.val >>> j.val) % 2 = 1 then (1 : ZMod 2) else 0) = 1 ↔ q = 0 := by
  constructor
  · intro h
    have h1 := congrArg Multiplicative.toAdd h
    have h2 : ∀ j : Fin 3, (if (q.val >>> j.val) % 2 = 1 then (1 : ZMod 2) else 0) = 0 :=
      congrFun h1
    revert q h2
    decide
  · intro h
    subst h
    apply Multiplicative.toAdd.injective
    ext j
    fin_cases j <;> decide

private def wreathToBits : Wreath →* Multiplicative (Fin 3 → ZMod 2) where
  toFun w := Multiplicative.ofAdd fun j => if (w.coset.val >>> j.val) % 2 = 1 then 1 else 0
  map_one' := (qToBits_eq_one_iff 0).mpr rfl
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    ext j
    have hxy : ∀ a b : Fin 8, ∀ j : Fin 3,
        (if ((qXor a b).val >>> j.val) % 2 = 1 then (1 : ZMod 2) else 0) =
          (if (a.val >>> j.val) % 2 = 1 then 1 else 0) +
          (if (b.val >>> j.val) % 2 = 1 then 1 else 0) := by decide
    exact hxy x.coset y.coset j

private lemma piQ_eq_wreathToBits : piQ = wreathToBits.comp Φ := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;>
  · apply Multiplicative.toAdd.injective
    ext j
    simp only [MonoidHom.comp_apply, piQ, wreathToBits, Φ, fg_lift_of,
      MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    fin_cases j <;> decide

private lemma coset_eq_zero_of_mem_N {w : F3} (hw : w ∈ N) : (Φ w).coset = 0 := by
  have h1 : piQ w = 1 := MonoidHom.mem_ker.mp hw
  rw [piQ_eq_wreathToBits, MonoidHom.comp_apply] at h1
  exact (qToBits_eq_one_iff (Φ w).coset).mp h1

private noncomputable def psiN : N →* Multiplicative ℝ where
  toFun x := Multiplicative.ofAdd (toReal ((Φ x.1).fn 0))
  map_one' := by
    change Multiplicative.ofAdd (toReal ((Φ 1).fn 0)) = 1
    rw [Φ.map_one]
    exact congrArg Multiplicative.ofAdd toReal_zero
  map_mul' x y := by
    change Multiplicative.ofAdd (toReal ((Φ (x.1 * y.1)).fn 0)) =
      Multiplicative.ofAdd (toReal ((Φ x.1).fn 0)) * Multiplicative.ofAdd (toReal ((Φ y.1).fn 0))
    have hc : (Φ x.1).coset = 0 := coset_eq_zero_of_mem_N x.2
    rw [Φ.map_mul]
    change Multiplicative.ofAdd (toReal (zadd ((Φ x.1).fn 0) ((Φ y.1).fn (qXor 0 (Φ x.1).coset)))) = _
    rw [hc, qXor_zero, toReal_zadd]
    rfl

private noncomputable def v_eig : Additive (Abelianization N) →+ ℝ where
  toFun x := Multiplicative.toAdd (Abelianization.lift psiN (Additive.toMul x))
  map_zero' := by simp
  map_add' x y := by
    change Multiplicative.toAdd (Abelianization.lift psiN (Additive.toMul x * Additive.toMul y)) = _
    rw [map_mul, toAdd_mul]

private lemma v_eig_of (x : N) :
    v_eig (Additive.ofMul (Abelianization.of x)) = toReal ((Φ x.1).fn 0) := by
  change Multiplicative.toAdd (Abelianization.lift psiN (Abelianization.of x)) = _
  simp [psiN]

private lemma conj_h_zero (x : Wreath) (hx : x.coset = 0) :
    (conj_h x).fn 0 = x.fn 0 := by
  dsimp [conj_h]
  change zadd (zadd (zneg (hCob (qXor 0 0))) (x.fn (qXor 0 0))) (hCob (qXor 0 (qXor 0 x.coset))) = x.fn 0
  rw [hx]
  have h0 : hCob 0 = (0, 0) := rfl
  simp [qXor_zero, h0, zadd, zneg]

private lemma v_eig_phiN_hom :
    v_eig.comp (Abelianization.map phiN).toAdditive =
      ({ toFun := fun r => toReal zlam * r
         map_zero' := mul_zero _
         map_add' := mul_add _ } : ℝ →+ ℝ).comp v_eig := by
  have hmul :
      AddMonoidHom.toMultiplicative (v_eig.comp (Abelianization.map phiN).toAdditive) =
        AddMonoidHom.toMultiplicative
          (({ toFun := fun r => toReal zlam * r
              map_zero' := mul_zero _
              map_add' := mul_add _ } : ℝ →+ ℝ).comp v_eig) := by
    apply Abelianization.hom_ext
    ext x
    change Multiplicative.ofAdd (v_eig (Additive.ofMul (Abelianization.of (phiN x)))) =
      Multiplicative.ofAdd (toReal zlam * v_eig (Additive.ofMul (Abelianization.of x)))
    rw [v_eig_of, v_eig_of]
    have hc : (Φ (phiN x).1).fn 0 = zmul zlam ((Φ x.1).fn 0) := by
      change (Φ (phi x.1)).fn 0 = _
      have hcomp := congrFun (congrArg DFunLike.coe coboundary_hom) x.1
      have hfn := congrArg (fun u : Wreath => u.fn 0) hcomp
      change (Φ (phi x.1)).fn 0 = (conj_h (Λ_scale (Φ x.1))).fn 0 at hfn
      rw [hfn, conj_h_zero (Λ_scale (Φ x.1)) (coset_eq_zero_of_mem_N x.2)]
      rfl
    rw [hc, toReal_zmul]
  exact AddMonoidHom.toMultiplicative.injective hmul

private lemma v_eig_phiN (y : Additive (Abelianization N)) :
    v_eig ((Abelianization.map phiN).toAdditive y) = toReal zlam * v_eig y :=
  DFunLike.congr_fun v_eig_phiN_hom y

private def wComm : F3 := ga * gb * ga⁻¹ * gb⁻¹

private lemma wComm_mem_N : wComm ∈ N := by
  rw [N, MonoidHom.mem_ker, wComm]
  simp only [map_mul, map_inv]
  rw [mul_comm (piQ ga) (piQ gb)]
  simp [mul_assoc]

private lemma wComm_val : (Φ wComm).fn 0 = (-1, 0) := by
  dsimp [wComm, Φ, ga, gb]
  simp only [map_mul, map_inv, fg_lift_of]
  decide

end OMA.P_mo_514883

open OMA.P_mo_514883 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_514883.main) := by
  intro hmain
  have hres := hmain 3 phi phi_ab_eq_id N phiN (fun x => rfl)
  let y0 : Additive (Abelianization N) := Additive.ofMul (Abelianization.of ⟨wComm, wComm_mem_N⟩)
  have hy0_val : v_eig y0 = -1 := by
    dsimp [y0]
    rw [v_eig_of, wComm_val]
    simp [toReal]
  have hv_ne : v_eig ≠ 0 := by
    intro h0
    have := DFunLike.congr_fun h0 y0
    rw [hy0_val] at this
    norm_num at this
  have hlam_gt1 : 1 < toReal zlam := by
    dsimp [toReal, zlam]
    push_cast
    have hs : 1 < Real.sqrt 2 := by
      have : (1 : ℝ) < 2 := by norm_num
      simpa using Real.sqrt_lt_sqrt (by norm_num) this
    linarith
  rcases hres with ⟨m, hm_pos, hm_id⟩ | heig
  · have hpow : ∀ k : ℕ, v_eig (Additive.ofMul ((Abelianization.map phiN)^[k] (Abelianization.of ⟨wComm, wComm_mem_N⟩))) =
        (toReal zlam) ^ k * (-1) := by
      intro k
      induction k with
      | zero => simpa using hy0_val
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have hstep := v_eig_phiN (Additive.ofMul ((Abelianization.map phiN)^[k] (Abelianization.of ⟨wComm, wComm_mem_N⟩)))
        change v_eig (Additive.ofMul ((Abelianization.map phiN) ((Abelianization.map phiN)^[k] (Abelianization.of ⟨wComm, wComm_mem_N⟩)))) =
          toReal zlam * v_eig (Additive.ofMul ((Abelianization.map phiN)^[k] (Abelianization.of ⟨wComm, wComm_mem_N⟩))) at hstep
        rw [hstep, ih, pow_succ]
        ring
    have hm1 := congrArg (fun g => v_eig (Additive.ofMul g)) (hm_id (Abelianization.of ⟨wComm, wComm_mem_N⟩))
    rw [hpow m] at hm1
    change _ = v_eig y0 at hm1
    rw [hy0_val] at hm1
    have hpow_eq : (toReal zlam) ^ m = 1 := by linarith
    have hgt : 1 < (toReal zlam) ^ m := one_lt_pow₀ hlam_gt1 hm_pos.ne'
    linarith
  · have hle := heig v_eig (toReal zlam) hv_ne v_eig_phiN
    have habs : |toReal zlam| = toReal zlam := abs_of_pos (by linarith)
    linarith
