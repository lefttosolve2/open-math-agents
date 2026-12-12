import OMAStatements.S_mo_127953

-- Crux: ∀ {A : Type*} [Group A] (g : A) (a : Coc g) (n : ℤ),
--   a.val n * g^n = (a.val 1 * g)^n.

open OMA.S_mo_127953

variable {A : Type*} [Group A]

private theorem coc_mul_zpow (g : A) (a : Coc g) (n : ℤ) :
    a.val n * g^n = (a.val 1 * g)^n := by
  let f : Multiplicative ℤ →* A :=
    MonoidHom.mk' (fun m => a.val m.toAdd * g^m.toAdd) (fun m k => by
      change a.val (m.toAdd + k.toAdd) * g^(m.toAdd + k.toAdd) =
        (a.val m.toAdd * g^m.toAdd) * (a.val k.toAdd * g^k.toAdd)
      rw [a.property m.toAdd k.toAdd, zpow_add]
      simp only [mul_assoc, inv_mul_cancel_left])
  have h := congrArg (fun F : Multiplicative ℤ →* A => F (Multiplicative.ofAdd n))
    ((zpowersHom A).apply_symm_apply f)
  change (a.val 1 * g^(1 : ℤ))^n = a.val n * g^n at h
  simpa only [zpow_one] using h.symm

private def cocFromElement (g x : A) : Coc g :=
  ⟨fun n => x^n * (g^n)⁻¹, fun m n => by
    simp only [zpow_add, mul_inv_rev, mul_assoc, inv_mul_cancel_left]⟩

private theorem cocFromElement_generator (g x : A) :
    (cocFromElement g x).val 1 * g = x := by
  simp [cocFromElement]

private theorem cohom_quotient_eq (g : A) (a b : Coc g) :
    Quotient.mk (cohom g) a = Quotient.mk _ b ↔
      ∃ k : A, k * (a.val 1 * g) = (b.val 1 * g) * k := by
  rw [Quotient.eq]
  change (∃ k : A, ∀ n : ℤ, k * (a.val n * g^n) = (b.val n * g^n) * k) ↔ _
  simp only [coc_mul_zpow]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by simpa only [zpow_one] using hk 1⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, SemiconjBy.zpow_right hk⟩

variable {H : Type*} [Group H] (K : Subgroup H) (g : K)

private theorem comparison_mk_eq_neutral (a : Coc g) :
    comparison K g (Quotient.mk _ a) = neutral (g : H) ↔
      ∃ t : H, t * ((a.val 1 * g : K) : H) = (g : H) * t := by
  let b : Coc (g : H) := ⟨fun _ => 1, by simp⟩
  refine (cohom_quotient_eq (g : H) (extendCoc K g a) b).trans ?_
  change (∃ t : H, t * ((a.val 1 : H) * (g : H)) = (1 * (g : H)) * t) ↔ _
  simp only [one_mul, Subgroup.coe_mul]

private theorem integral_quotient_eq (x y : Integral K g) :
    Quotient.mk (integralRel K g) x = Quotient.mk _ y ↔
      ∃ k : K, k * x.val = y.val * k := by
  rw [Quotient.eq]
  change (∃ k : K, ∀ _ : ℤ, k * x.val = y.val * k) ↔ _
  exact ⟨fun ⟨k, hk⟩ => ⟨k, hk 0⟩, fun ⟨k, hk⟩ => ⟨k, fun _ => hk⟩⟩

private def kernelRepresentative (x : Integral K g) : KernelSet K g :=
  ⟨Quotient.mk _ (cocFromElement g x.val),
    (comparison_mk_eq_neutral K g _).2
      (by simpa only [cocFromElement_generator] using x.property)⟩

private def kernelMap : Classes K g → KernelSet K g :=
  Quotient.lift (kernelRepresentative K g) (by
    intro x y h
    apply Subtype.ext
    change Quotient.mk (cohom g) (cocFromElement g x.val) =
      Quotient.mk _ (cocFromElement g y.val)
    have hxy := (integral_quotient_eq K g x y).1 (Quotient.sound h)
    simpa only [cohom_quotient_eq, cocFromElement_generator] using hxy)

private theorem kernelMap_injective : Function.Injective (kernelMap K g) := by
  intro p q
  refine Quotient.inductionOn₂ p q ?_
  intro x y h
  have hxy : Quotient.mk (cohom g) (cocFromElement g x.val) =
      Quotient.mk _ (cocFromElement g y.val) := congrArg Subtype.val h
  apply (integral_quotient_eq K g x y).2
  simpa only [cohom_quotient_eq, cocFromElement_generator] using hxy

private theorem kernelMap_surjective : Function.Surjective (kernelMap K g) := by
  rintro ⟨q, hq⟩
  revert hq
  refine Quotient.inductionOn q ?_
  intro a ha
  let x : Integral K g := ⟨a.val 1 * g, (comparison_mk_eq_neutral K g a).1 ha⟩
  refine ⟨Quotient.mk _ x, Subtype.ext ?_⟩
  change Quotient.mk (cohom g) (cocFromElement g (a.val 1 * g)) = Quotient.mk _ a
  rw [cohom_quotient_eq, cocFromElement_generator]
  exact ⟨1, by simp⟩

theorem OMA.solution : type_of% @OMA.S_mo_127953.main := by
  intro H _ K g
  constructor
  · let e := Equiv.ofBijective (kernelMap K g)
      ⟨kernelMap_injective K g, kernelMap_surjective K g⟩
    exact ⟨e, fun x => ⟨cocFromElement g x.val, fun _ => rfl, rfl⟩⟩
  · intro x y
    rw [integral_quotient_eq]
    refine ⟨fun h => ⟨h, ?_⟩, And.left⟩
    intro k l hk hl
    have hki : k⁻¹ * y.val = x.val * k⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hk, mul_inv_cancel_right]
    refine ⟨k⁻¹ * l, ⟨?_, by simp⟩, ?_⟩
    · rw [mul_assoc, hl, ← mul_assoc, hki, mul_assoc]
    · intro c hc
      calc
        c = k⁻¹ * (k * c) := by simp
        _ = k⁻¹ * l := by rw [hc.2]
