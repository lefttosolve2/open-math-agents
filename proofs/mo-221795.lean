import OMAStatements.S_mo_221795

/-!
# Disproof of mo-221795 (Finite rank ring)

We disprove the claim that for every commutative ring `R` which is free of finite rank over `ℤ`,
`Der_ℤ(R / pR) = {0}` for all sufficiently large primes `p`.

Counterexample: the ring of dual numbers `R = TrivSqZeroExt ℤ ℤ` (`ℤ[ε]/(ε²)`), which is free of
rank `2` over `ℤ`. For every prime `p`, the `ℤ`-derivation `d(a + bε) = bε` on `R` preserves the
ideal `pR` and descends to a nonzero `ℤ`-derivation on `R / pR`, since `d(ε) = ε ∉ pR`.
-/

namespace OMA.S_mo_221795

private abbrev DualInt := TrivSqZeroExt ℤ ℤ

private def dualEquiv : DualInt ≃ₗ[ℤ] ℤ × ℤ where
  toFun x := (TrivSqZeroExt.fst x, TrivSqZeroExt.snd x)
  map_add' x y := by simp
  map_smul' c x := by simp
  invFun p := TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
  left_inv x := by ext <;> simp
  right_inv p := by ext <;> simp

private def dualDerMap : DualInt →ₗ[ℤ] DualInt where
  toFun x := TrivSqZeroExt.inr (TrivSqZeroExt.snd x)
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

private lemma dualDerMap_mul (x y : DualInt) :
    dualDerMap (x * y) = x * dualDerMap y + y * dualDerMap x := by
  ext
  · simp [dualDerMap]
  · simp [dualDerMap]
    ring

private lemma dualDerMap_mem_span (p : ℕ) {x : DualInt}
    (hx : x ∈ Ideal.span {(p : DualInt)}) :
    dualDerMap x ∈ Ideal.span {(p : DualInt)} := by
  rw [Ideal.mem_span_singleton] at hx ⊢
  rcases hx with ⟨r, rfl⟩
  refine ⟨dualDerMap r, ?_⟩
  have hmul : (p : DualInt) * r = (p : ℤ) • r := by
    rw [zsmul_eq_mul, Int.cast_natCast]
  have hmul' : (p : DualInt) * dualDerMap r = (p : ℤ) • dualDerMap r := by
    rw [zsmul_eq_mul, Int.cast_natCast]
  rw [hmul, map_smul, ← hmul']

private def quotDerMap (p : ℕ) :
    (DualInt ⧸ Ideal.span {(p : DualInt)}) →ₗ[ℤ]
      (DualInt ⧸ Ideal.span {(p : DualInt)}) where
  toFun := Quotient.lift (fun x => Ideal.Quotient.mk _ (dualDerMap x)) (by
    intro x y h
    change Ideal.Quotient.mk _ (dualDerMap x) = Ideal.Quotient.mk _ (dualDerMap y)
    rw [Ideal.Quotient.eq]
    have hxy : x - y ∈ Ideal.span {(p : DualInt)} :=
      Ideal.Quotient.eq.mp (Quotient.sound h)
    rw [← map_sub]
    exact dualDerMap_mem_span p hxy)
  map_add' x y := Quotient.inductionOn₂ x y fun a b => by
    change Ideal.Quotient.mk _ (dualDerMap (a + b)) =
      Ideal.Quotient.mk _ (dualDerMap a) + Ideal.Quotient.mk _ (dualDerMap b)
    rw [map_add, map_add]
  map_smul' c x := Quotient.inductionOn x fun a => by
    change Ideal.Quotient.mk _ (dualDerMap (c • a)) =
      c • Ideal.Quotient.mk _ (dualDerMap a)
    rw [map_smul, map_zsmul]

private def quotDer (p : ℕ) :
    Derivation ℤ (DualInt ⧸ Ideal.span {(p : DualInt)})
      (DualInt ⧸ Ideal.span {(p : DualInt)}) where
  toLinearMap := quotDerMap p
  map_one_eq_zero' := by
    change Ideal.Quotient.mk _ (dualDerMap 1) = 0
    simp [dualDerMap]
  leibniz' x y := Quotient.inductionOn₂ x y fun a b => by
    change Ideal.Quotient.mk _ (dualDerMap (a * b)) =
      Ideal.Quotient.mk _ a • Ideal.Quotient.mk _ (dualDerMap b) +
        Ideal.Quotient.mk _ b • Ideal.Quotient.mk _ (dualDerMap a)
    rw [dualDerMap_mul, map_add, map_mul, map_mul]
    rfl

private lemma quotDer_ne_zero {p : ℕ} (hp : p.Prime) : quotDer p ≠ 0 := by
  intro h
  have h0 : quotDer p (Ideal.Quotient.mk _ (TrivSqZeroExt.inr 1)) = 0 := by
    simp [h]
  change Ideal.Quotient.mk _ (dualDerMap (TrivSqZeroExt.inr 1)) = 0 at h0
  simp only [dualDerMap, LinearMap.coe_mk, AddHom.coe_mk, TrivSqZeroExt.snd_inr] at h0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
  rcases h0 with ⟨r, hr⟩
  have hsnd := congrArg TrivSqZeroExt.snd hr
  simp only [TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_natCast,
    TrivSqZeroExt.snd_natCast, smul_eq_mul, smul_zero, add_zero] at hsnd
  have hdvd : (p : ℤ) ∣ (1 : ℤ) := ⟨TrivSqZeroExt.snd r, hsnd⟩
  have hdvdNat : p ∣ 1 := Int.natCast_dvd_natCast.mp hdvd
  exact hp.not_dvd_one hdvdNat

end OMA.S_mo_221795

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_221795.main) := by
  intro h
  have : Module.Free ℤ OMA.S_mo_221795.DualInt :=
    Module.Free.of_equiv OMA.S_mo_221795.dualEquiv.symm
  have : Module.Finite ℤ OMA.S_mo_221795.DualInt :=
    Module.Finite.equiv OMA.S_mo_221795.dualEquiv.symm
  rcases h OMA.S_mo_221795.DualInt with ⟨N, hN⟩
  rcases Nat.exists_infinite_primes N with ⟨p, hNp, hp⟩
  exact OMA.S_mo_221795.quotDer_ne_zero hp (hN p hp hNp (OMA.S_mo_221795.quotDer p))
