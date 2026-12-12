import OMAStatements.S_mo_423834

namespace OMA.P_mo_423834

open OMA.S_mo_423834

/-! ### Part 1: Exact sequence `1 → T_D → J_D → J(X) → 0` -/

private lemma divMap_inv {n : ℕ} {k X Div0 RegUnits : Type*}
    [CommRing k] [AddCommGroup Div0] [CommGroup RegUnits]
    (C : CurveModulusData n k X Div0 RegUnits) (f : RegUnits) :
    C.divMap f⁻¹ = -C.divMap f := by
  have h0 : C.divMap (f * f⁻¹) = 0 := by rw [mul_inv_cancel, C.divMap_one]
  rw [C.divMap_mul] at h0
  exact eq_neg_of_add_eq_zero_right h0

private lemma evalAt_inv {n : ℕ} {k X Div0 RegUnits : Type*}
    [CommRing k] [AddCommGroup Div0] [CommGroup RegUnits]
    (C : CurveModulusData n k X Div0 RegUnits) (f : RegUnits) (i : Fin n) :
    C.evalAt f⁻¹ i = (C.evalAt f i)⁻¹ := by
  have h0 : C.evalAt (f * f⁻¹) i = 1 := by rw [mul_inv_cancel, C.evalAt_one]
  rw [C.evalAt_mul] at h0
  exact eq_inv_of_mul_eq_one_right h0

private lemma genJacIota_inj {n : ℕ} {k X Div0 RegUnits : Type*}
    [CommRing k] [AddCommGroup Div0] [CommGroup RegUnits]
    (C : CurveModulusData n k X Div0 RegUnits) :
    Function.Injective (genJacIota C) := by
  intro t₁ t₂ h
  refine Quotient.inductionOn₂ t₁ t₂ (fun u₁ u₂ h => ?_) h
  have hrel := Quotient.exact h
  rcases hrel with ⟨g, hg, c, hc⟩
  let f₁ := Classical.choose (C.weak_approx u₁)
  let f₂ := Classical.choose (C.weak_approx u₂)
  have hf₁ : C.evalAt f₁ = u₁ := Classical.choose_spec (C.weak_approx u₁)
  have hf₂ : C.evalAt f₂ = u₂ := Classical.choose_spec (C.weak_approx u₂)
  have hzero : C.divMap (f₁ * f₂⁻¹ * g⁻¹) = 0 := by
    rw [C.divMap_mul, C.divMap_mul, divMap_inv, divMap_inv, ← sub_eq_add_neg, ← sub_eq_add_neg]
    exact sub_eq_zero.mpr hg
  rcases C.ker_div_const _ hzero with ⟨c', hc'⟩
  apply Quotient.sound
  refine ⟨c' * c, fun i => ?_⟩
  have hi := hc' i
  rw [C.evalAt_mul, C.evalAt_mul, evalAt_inv, evalAt_inv, hf₁, hf₂, hc i] at hi
  calc
    u₁ i = (u₁ i * (u₂ i)⁻¹ * c⁻¹) * (c * u₂ i) := by
      rw [mul_assoc (u₁ i * (u₂ i)⁻¹) c⁻¹ (c * u₂ i), ← mul_assoc c⁻¹ c (u₂ i),
        inv_mul_cancel, one_mul, mul_assoc, inv_mul_cancel, mul_one]
    _ = c' * (c * u₂ i) := by rw [hi]
    _ = c' * c * u₂ i := (mul_assoc c' c (u₂ i)).symm

private lemma genJacIota_mul {n : ℕ} {k X Div0 RegUnits : Type*}
    [CommRing k] [AddCommGroup Div0] [CommGroup RegUnits]
    (C : CurveModulusData n k X Div0 RegUnits) (t₁ t₂ : Torus n k) :
    genJacIota C (torusMul t₁ t₂) = genJacAdd C (genJacIota C t₁) (genJacIota C t₂) := by
  refine Quotient.inductionOn₂ t₁ t₂ (fun u₁ u₂ => ?_)
  apply Quotient.sound
  let f₁ := Classical.choose (C.weak_approx u₁)
  let f₂ := Classical.choose (C.weak_approx u₂)
  let f₁₂ := Classical.choose (C.weak_approx (fun i => u₁ i * u₂ i))
  have hf₁ : C.evalAt f₁ = u₁ := Classical.choose_spec (C.weak_approx u₁)
  have hf₂ : C.evalAt f₂ = u₂ := Classical.choose_spec (C.weak_approx u₂)
  have hf₁₂ : C.evalAt f₁₂ = fun i => u₁ i * u₂ i :=
    Classical.choose_spec (C.weak_approx (fun i => u₁ i * u₂ i))
  refine ⟨f₁₂ * (f₁ * f₂)⁻¹, ?_, 1, ?_⟩
  · rw [C.divMap_mul, divMap_inv, C.divMap_mul, sub_eq_add_neg]
  · intro i
    rw [C.evalAt_mul, evalAt_inv, C.evalAt_mul, hf₁₂, hf₁, hf₂, mul_inv_cancel]

private lemma genJacIota_one {n : ℕ} {k X Div0 RegUnits : Type*}
    [CommRing k] [AddCommGroup Div0] [CommGroup RegUnits]
    (C : CurveModulusData n k X Div0 RegUnits) :
    genJacIota C (torusOne n k) = genJacZero C := by
  apply Quotient.sound
  let f := Classical.choose (C.weak_approx (fun _ : Fin n => (1 : Units k)))
  have hf : C.evalAt f = fun _ => 1 :=
    Classical.choose_spec (C.weak_approx (fun _ : Fin n => (1 : Units k)))
  refine ⟨f, by rw [sub_zero], 1, fun i => by rw [hf]⟩

private lemma genJacPi_surj {n : ℕ} {k X Div0 RegUnits : Type*}
    [CommRing k] [AddCommGroup Div0] [CommGroup RegUnits]
    (C : CurveModulusData n k X Div0 RegUnits) :
    Function.Surjective (genJacPi C) := by
  intro y
  exact Quotient.inductionOn y (fun d => ⟨Quotient.mk (genJacSetoid C) d, rfl⟩)

private lemma genJac_exact {n : ℕ} {k X Div0 RegUnits : Type*}
    [CommRing k] [AddCommGroup Div0] [CommGroup RegUnits]
    (C : CurveModulusData n k X Div0 RegUnits) (x : GenJac C) :
    genJacPi C x = ordJacZero C ↔ ∃ t : Torus n k, genJacIota C t = x := by
  constructor
  · refine Quotient.inductionOn x (fun d hd => ?_)
    rcases Quotient.exact hd with ⟨f, hf⟩
    rw [sub_zero] at hf
    refine ⟨Quotient.mk (torusSetoid n k) (C.evalAt f), ?_⟩
    apply Quotient.sound
    let g := Classical.choose (C.weak_approx (C.evalAt f))
    have hg : C.evalAt g = C.evalAt f := Classical.choose_spec (C.weak_approx (C.evalAt f))
    refine ⟨g * f⁻¹, ?_, 1, ?_⟩
    · rw [C.divMap_mul, divMap_inv, hf, sub_eq_add_neg]
    · intro i
      rw [C.evalAt_mul, evalAt_inv, hg, mul_inv_cancel]
  · rintro ⟨t, rfl⟩
    refine Quotient.inductionOn t (fun u => ?_)
    apply Quotient.sound
    exact ⟨Classical.choose (C.weak_approx u), by rw [sub_zero]⟩

/-! ### Part 2: Torus and `Div0Supported` coordinate isomorphisms -/

private lemma torus_coords {m : ℕ} {k : Type*} [CommRing k] :
    (∀ t : Torus (m + 1) k, coordToTorus (torusToCoord t) = t) ∧
    (∀ w : Fin m → Units k, torusToCoord (coordToTorus w) = w) := by
  constructor
  · intro t
    refine Quotient.inductionOn t (fun u => ?_)
    apply Quotient.sound
    refine ⟨(u (Fin.last m))⁻¹, fun i => ?_⟩
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc_last, inv_mul_cancel]
    · intro j
      simp [torusToCoord, Fin.snoc_castSucc, mul_comm]
  · intro w
    funext i
    simp [torusToCoord, coordToTorus, Fin.snoc_castSucc, Fin.snoc_last]

private lemma div0_coords {m : ℕ} :
    (∀ a : Div0Supported (m + 1), coordToDiv0 (div0ToCoord a) = a) ∧
    (∀ v : Fin m → ℤ, div0ToCoord (coordToDiv0 v) = v) := by
  constructor
  · intro a
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp only [coordToDiv0, div0ToCoord, Fin.snoc_last]
      have hsum := a.2
      rw [Fin.sum_univ_castSucc] at hsum
      exact eq_neg_of_add_eq_zero_right hsum |>.symm
    · intro j
      simp [coordToDiv0, div0ToCoord, Fin.snoc_castSucc]
  · intro v
    funext i
    simp [div0ToCoord, coordToDiv0, Fin.snoc_castSucc]

/-! ### Part 3: Lifting and injectivity of the generalized Abel-Jacobi map -/

private lemma genAJ_lift {n : ℕ} {k X Div0 RegUnits : Type*}
    [CommRing k] [AddCommGroup Div0] [CommGroup RegUnits]
    (C : CurveModulusData n k X Div0 RegUnits)
    (x : {x : X // ∀ i : Fin n, x ≠ C.p i}) :
    genJacPi C (genAJ C x) = ordAJ C x.1 :=
  Quotient.sound (C.classicalAJ_compat x)

private lemma genAJ_inj {n : ℕ} {k X Div0 RegUnits : Type*}
    [CommRing k] [AddCommGroup Div0] [CommGroup RegUnits]
    (C : CurveModulusData n k X Div0 RegUnits)
    (hord : Function.Injective (ordAJ C)) :
    Function.Injective (genAJ C) := by
  intro x₁ x₂ h
  have hpi : ordAJ C x₁.1 = ordAJ C x₂.1 := by
    rw [← genAJ_lift C x₁, ← genAJ_lift C x₂, h]
  exact Subtype.ext (hord hpi)

/-! ### Part 4: Dichotomy between `n = 1` and `n ≥ 2` -/

private lemma n1_dichotomy {k X Div0 RegUnits : Type*}
    [CommRing k] [AddCommGroup Div0] [CommGroup RegUnits]
    (C : CurveModulusData 1 k X Div0 RegUnits) :
    Function.Bijective (genJacPi C) ∧
    (Function.Bijective (ordAJ C) →
      ∃ y : GenJac C, genJacPi C y = ordAJ C (C.p 0) ∧
        ∀ x : {x : X // ∀ i : Fin 1, x ≠ C.p i}, genAJ C x ≠ y) := by
  have hbij : Function.Bijective (genJacPi C) := by
    refine ⟨?_, genJacPi_surj C⟩
    intro x₁ x₂ h
    refine Quotient.inductionOn₂ x₁ x₂ (fun d₁ d₂ h => ?_) h
    rcases Quotient.exact h with ⟨f, hf⟩
    apply Quotient.sound
    refine ⟨f, hf, C.evalAt f 0, fun i => ?_⟩
    rw [Fin.eq_zero i]
  refine ⟨hbij, ?_⟩
  intro hord
  rcases hbij.2 (ordAJ C (C.p 0)) with ⟨y, hy⟩
  refine ⟨y, hy, fun x hx => ?_⟩
  have hpi : ordAJ C x.1 = ordAJ C (C.p 0) := by
    rw [← genAJ_lift C x, hx, hy]
  exact x.2 0 (hord.1 hpi)

private lemma n2_valuative_obstruction (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    ∃ j : Fin n, j ≠ i ∧
      ∀ (v : Fin n → ℤ) (s : ℤ), v i = 1 → v j = 0 → v i - s ≠ v j - s := by
  by_cases hi : i.val = 0
  · refine ⟨⟨1, by omega⟩, ?_, fun v s hvi hvj => by omega⟩
    intro heq
    have hval : (1 : ℕ) = i.val := congrArg Fin.val heq
    omega
  · refine ⟨⟨0, by omega⟩, ?_, fun v s hvi hvj => by omega⟩
    intro heq
    have hval : (0 : ℕ) = i.val := congrArg Fin.val heq
    omega

/-! ### Part 5: Harari-Voloch genus-0 embedding -/

private lemma harariVoloch_props {m : ℕ} {k : Type*} [Field k]
    (p : Fin (m + 2) → k) (hp : Function.Injective p) :
    (∀ z : k, (∀ j : Fin (m + 2), z ≠ p j) →
      ∀ i : Fin (m + 1), harariVolochMap p z i ≠ 0) ∧
    (∀ z₁ z₂ : k, (∀ j : Fin (m + 2), z₁ ≠ p j) → (∀ j : Fin (m + 2), z₂ ≠ p j) →
      harariVolochMap p z₁ = harariVolochMap p z₂ → z₁ = z₂) ∧
    (∀ z : k, (∀ j : Fin (m + 2), z ≠ p j) → ∀ i j : Fin (m + 1),
      (p j.castSucc - p (Fin.last (m + 1))) * harariVolochMap p z i -
      (p i.castSucc - p (Fin.last (m + 1))) * harariVolochMap p z j =
      p j.castSucc - p i.castSucc) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz i
    exact div_ne_zero (sub_ne_zero.mpr (hz i.castSucc))
      (sub_ne_zero.mpr (hz (Fin.last (m + 1))))
  · intro z₁ z₂ hz₁ hz₂ heq
    let i0 : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
    have hi0 : harariVolochMap p z₁ i0 = harariVolochMap p z₂ i0 := congrFun heq i0
    unfold harariVolochMap at hi0
    have hd₁ : z₁ - p (Fin.last (m + 1)) ≠ 0 := sub_ne_zero.mpr (hz₁ (Fin.last (m + 1)))
    have hd₂ : z₂ - p (Fin.last (m + 1)) ≠ 0 := sub_ne_zero.mpr (hz₂ (Fin.last (m + 1)))
    have hcross := (div_eq_div_iff hd₁ hd₂).mp hi0
    have hprod : (z₁ - z₂) * (p i0.castSucc - p (Fin.last (m + 1))) = 0 := by
      calc
        (z₁ - z₂) * (p i0.castSucc - p (Fin.last (m + 1))) =
            (z₁ - p i0.castSucc) * (z₂ - p (Fin.last (m + 1))) -
            (z₂ - p i0.castSucc) * (z₁ - p (Fin.last (m + 1))) := by ring
        _ = 0 := sub_eq_zero.mpr hcross
    have hne : i0.castSucc ≠ Fin.last (m + 1) := by
      intro h
      have hval : (0 : ℕ) = m + 1 := congrArg Fin.val h
      omega
    have hpne : p i0.castSucc - p (Fin.last (m + 1)) ≠ 0 :=
      sub_ne_zero.mpr (fun h => hne (hp h))
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hpne)
  · intro z hz i j
    unfold harariVolochMap
    have hd : z - p (Fin.last (m + 1)) ≠ 0 := sub_ne_zero.mpr (hz (Fin.last (m + 1)))
    rw [mul_div_assoc', mul_div_assoc', ← sub_div]
    have hnum :
        (p j.castSucc - p (Fin.last (m + 1))) * (z - p i.castSucc) -
        (p i.castSucc - p (Fin.last (m + 1))) * (z - p j.castSucc) =
        (p j.castSucc - p i.castSucc) * (z - p (Fin.last (m + 1))) := by
      ring
    rw [hnum, mul_div_cancel_right₀ _ hd]

end OMA.P_mo_423834

theorem OMA.solution : type_of% @OMA.S_mo_423834.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n k X Div0 RegUnits _ _ _ C
    exact ⟨OMA.P_mo_423834.genJacIota_inj C,
      OMA.P_mo_423834.genJacIota_mul C,
      OMA.P_mo_423834.genJacIota_one C,
      OMA.P_mo_423834.genJacPi_surj C,
      OMA.P_mo_423834.genJac_exact C⟩
  · intro m k _
    exact ⟨OMA.P_mo_423834.torus_coords.1,
      OMA.P_mo_423834.torus_coords.2,
      OMA.P_mo_423834.div0_coords.1,
      OMA.P_mo_423834.div0_coords.2⟩
  · intro n k X Div0 RegUnits _ _ _ C
    exact ⟨OMA.P_mo_423834.genAJ_lift C, OMA.P_mo_423834.genAJ_inj C⟩
  · intro k X Div0 RegUnits _ _ _ C
    exact OMA.P_mo_423834.n1_dichotomy C
  · exact OMA.P_mo_423834.n2_valuative_obstruction
  · intro m k _ p hp
    exact OMA.P_mo_423834.harariVoloch_props p hp
