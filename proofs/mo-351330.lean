import OMAStatements.S_mo_351330

open WithConv
open scoped TensorProduct

namespace OMA.P_mo_351330

section base

variable {R : Type*} [CommRing R] {H : Type*} [CommRing H] [HopfAlgebra R H]
  {S : Type*} [CommRing S] [Algebra R S]

/-- Convolution is compatible with base change along `ι : H → S ⊗ H`. -/
theorem conv_base (F G : WithConv (S ⊗[R] H →ₐ[S] S ⊗[R] H)) :
    ((F * G).ofConv.restrictScalars R).comp
        (Algebra.TensorProduct.includeRight : H →ₐ[R] S ⊗[R] H) =
      (toConv ((F.ofConv.restrictScalars R).comp
          (Algebra.TensorProduct.includeRight : H →ₐ[R] S ⊗[R] H)) *
        toConv ((G.ofConv.restrictScalars R).comp
          (Algebra.TensorProduct.includeRight : H →ₐ[R] S ⊗[R] H))).ofConv := by
  ext h
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgHom.convMul_apply]
  rw [Algebra.TensorProduct.includeRight_apply, TensorProduct.comul_tmul, Bialgebra.comul_one]
  generalize Coalgebra.comul (R := R) h = y
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Algebra.TensorProduct.one_def,
      TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul]
    simp
  | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]

/-- The identity of the base change, restricted along `ι`, has convolution powers
`ι ^ n`. -/
theorem pow_base (n : ℕ) :
    (((toConv (AlgHom.id S (S ⊗[R] H))) ^ n).ofConv.restrictScalars R).comp
        (Algebra.TensorProduct.includeRight : H →ₐ[R] S ⊗[R] H) =
      ((toConv (Algebra.TensorProduct.includeRight : H →ₐ[R] S ⊗[R] H)) ^ n).ofConv := by
  induction n with
  | zero =>
    ext h
    simp only [pow_zero, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      AlgHom.convOne_apply, Algebra.TensorProduct.includeRight_apply, TensorProduct.counit_tmul]
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R S (S ⊗[R] H)]
    simp
  | succ n ih =>
    rw [pow_succ, conv_base, ih, pow_succ]
    rfl

/-- `ι` composed with the convolution powers of the identity of `H`. -/
theorem pow_comp (n : ℕ) :
    ((toConv (Algebra.TensorProduct.includeRight : H →ₐ[R] S ⊗[R] H)) ^ n).ofConv =
      (Algebra.TensorProduct.includeRight : H →ₐ[R] S ⊗[R] H).comp
        ((toConv (AlgHom.id R H)) ^ n).ofConv := by
  induction n with
  | zero =>
    ext h
    simp
  | succ n ih =>
    rw [pow_succ, pow_succ, AlgHom.comp_convMul_distrib, ← ih]
    rfl

/-- If the base change to `S` is killed by `n`, then `1 ⊗ x = 0` for
`x = id^{*n}(h) - η ε (h)`. -/
theorem base_killed (n : ℕ) (hS : toConv (AlgHom.id S (S ⊗[R] H)) ^ n = 1) (h : H) :
    (1 : S) ⊗ₜ[R] (((toConv (AlgHom.id R H)) ^ n).ofConv h -
      (1 : WithConv (H →ₐ[R] H)).ofConv h) = 0 := by
  have e1 := pow_comp (R := R) (S := S) (H := H) n
  have e2 := pow_base (R := R) (S := S) (H := H) n
  have e0 := pow_base (R := R) (S := S) (H := H) 0
  have e00 := pow_comp (R := R) (S := S) (H := H) 0
  rw [hS] at e2
  rw [pow_zero] at e0
  have key : (Algebra.TensorProduct.includeRight : H →ₐ[R] S ⊗[R] H).comp
      ((toConv (AlgHom.id R H)) ^ n).ofConv =
      (Algebra.TensorProduct.includeRight : H →ₐ[R] S ⊗[R] H).comp
        (1 : WithConv (H →ₐ[R] H)).ofConv := by
    rw [← e1, ← e2, e0, e00, pow_zero]
  have := congrArg (fun φ : H →ₐ[R] S ⊗[R] H => φ h) key
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply] at this
  rw [TensorProduct.tmul_sub, this, sub_self]

/-- Being killed by `n` is preserved by base change. -/
theorem base_of_killed (n : ℕ) (hR : toConv (AlgHom.id R H) ^ n = 1) :
    toConv (AlgHom.id S (S ⊗[R] H)) ^ n = 1 := by
  apply WithConv.ext
  apply Algebra.TensorProduct.ext
  · exact Subsingleton.elim _ _
  · have e1 := pow_comp (R := R) (S := S) (H := H) n
    have e2 := pow_base (R := R) (S := S) (H := H) n
    have e0 := pow_base (R := R) (S := S) (H := H) 0
    have e00 := pow_comp (R := R) (S := S) (H := H) 0
    rw [pow_zero] at e0
    rw [e2, e1, hR, e0, e00, pow_zero]

end base

open OMA.P_mo_351330 in
theorem final_aux (R : Type) [CommRing R] [IsNoetherianRing R] (H : Type) [CommRing H]
    [HopfAlgebra R H] [Module.Finite R H] (x : H)
    (hx : ∀ (m : Ideal R), m.IsMaximal → ∀ k : ℕ, 0 < k →
      (1 : R ⧸ m ^ k) ⊗ₜ[R] x = 0) : x = 0 := by
  have key : ∀ m : Ideal R, m.IsMaximal → ∃ r ∈ m, r • x = x := by
    intro m hm
    have hmem : x ∈ (⨅ i : ℕ, m ^ i • ⊤ : Submodule R H) := by
      rw [Submodule.mem_iInf]
      intro k
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
        exact Submodule.mem_top
      · have h1 := hx m hm k hk
        have h2 := congrArg (TensorProduct.quotTensorEquivQuotSMul H (m ^ k)) h1
        rw [map_zero, ← map_one (Ideal.Quotient.mk (m ^ k)),
          TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul,
          Submodule.Quotient.mk_eq_zero] at h2
        exact h2
    obtain ⟨⟨r, hr⟩, hrx⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff m x).1 hmem
    exact ⟨r, hr, hrx⟩
  let J : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R H x)
  have hJ : J = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hne
    obtain ⟨r, hr, hrx⟩ := key m hm
    have h1 : (1 - r) ∈ J := by
      show LinearMap.toSpanSingleton R H x (1 - r) = 0
      rw [LinearMap.toSpanSingleton_apply, sub_smul, one_smul, hrx, sub_self]
    have h2 : (1 : R) ∈ m := by
      have := m.add_mem (hJm h1) hr
      rwa [sub_add_cancel] at this
    exact hm.ne_top ((Ideal.eq_top_iff_one m).2 h2)
  have h1 : (1 : R) ∈ J := by rw [hJ]; exact Submodule.mem_top
  have h2 : LinearMap.toSpanSingleton R H x 1 = 0 := h1
  rwa [LinearMap.toSpanSingleton_apply, one_smul] at h2

end OMA.P_mo_351330

open OMA.P_mo_351330 in
theorem OMA.solution : type_of% @OMA.S_mo_351330.main := by
  intro R _ _ H _ _ _ n
  constructor
  · intro hR m _ k _
    exact base_of_killed (S := R ⧸ m ^ k) n hR
  intro hyp
  apply WithConv.ext
  apply AlgHom.ext
  intro h
  rw [← sub_eq_zero]
  apply final_aux R H
  intro m hm k hk
  exact base_killed (S := R ⧸ m ^ k) n (hyp m hm k hk) h
