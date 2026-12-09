import OMAStatements.S_mo_350950

open OMA.S_mo_350950

namespace OMA.P_mo_350950

variable {K : Type*} [Field K]

/-- A space is finite-dimensional when the kernel and the range of a map out of it are. -/
theorem fd_of_ker_range {X Y : Type*} [AddCommGroup X] [Module K X] [AddCommGroup Y]
    [Module K Y] (f : X →ₗ[K] Y) (h1 : FiniteDimensional K (LinearMap.ker f))
    (h2 : FiniteDimensional K (LinearMap.range f)) : FiniteDimensional K X :=
  Module.Finite.of_exact (f := (LinearMap.ker f).subtype) (g := f.rangeRestrict)
    (LinearMap.exact_iff.2 (by rw [LinearMap.ker_rangeRestrict, Submodule.range_subtype]))
    (LinearMap.surjective_rangeRestrict f)

/-- The middle term of an exact sequence with finite-dimensional ends is finite-dimensional. -/
theorem fd_mid {X Y Z : Type*} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] (f : X →ₗ[K] Y) (g : Y →ₗ[K] Z) (h : Function.Exact f g)
    [FiniteDimensional K X] [FiniteDimensional K Z] : FiniteDimensional K Y := by
  refine fd_of_ker_range g ?_ inferInstance
  rw [LinearMap.exact_iff.1 h]
  infer_instance

/-- Conjugate maps have the same Fredholm property and the same index. -/
theorem conj {X Y : Type*} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    (e : X ≃ₗ[K] Y) (S : X →ₗ[K] X) (R : Y →ₗ[K] Y) (h : ∀ x, R (e x) = e (S x)) :
    (IsFredholm S ↔ IsFredholm R) ∧ S.index = R.index := by
  have hk : LinearMap.ker R = (LinearMap.ker S).map (e : X →ₗ[K] Y) := by
    ext y
    rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro hy
      apply e.injective
      rw [← h, e.apply_symm_apply, hy, map_zero]
    · intro hy
      rw [← e.apply_symm_apply y, h, hy, map_zero]
  have hr : LinearMap.range R = (LinearMap.range S).map (e : X →ₗ[K] Y) := by
    ext y
    rw [Submodule.mem_map_equiv, LinearMap.mem_range, LinearMap.mem_range]
    constructor
    · rintro ⟨y', rfl⟩
      refine ⟨e.symm y', ?_⟩
      apply e.injective
      rw [e.apply_symm_apply, ← h, e.apply_symm_apply]
    · rintro ⟨x, hx⟩
      refine ⟨e x, ?_⟩
      rw [h, hx, e.apply_symm_apply]
  let ek : LinearMap.ker S ≃ₗ[K] LinearMap.ker R :=
    (e.submoduleMap (LinearMap.ker S)).trans (LinearEquiv.ofEq _ _ hk.symm)
  let eq : (X ⧸ LinearMap.range S) ≃ₗ[K] (Y ⧸ LinearMap.range R) :=
    Submodule.Quotient.equiv _ _ e hr.symm
  refine ⟨⟨fun hS => ⟨?_, ?_⟩, fun hR => ⟨?_, ?_⟩⟩, ?_⟩
  · have := hS.1
    exact ek.finiteDimensional
  · have := hS.2
    exact eq.finiteDimensional
  · have := hR.1
    exact ek.symm.finiteDimensional
  · have := hR.2
    exact eq.symm.finiteDimensional
  · rw [LinearMap.index, LinearMap.index, ek.finrank_eq, eq.finrank_eq]

section snake

variable {V : Type*} [AddCommGroup V] [Module K V] (W : Submodule K V) (T : V →ₗ[K] V)
  (hW : ∀ x ∈ W, T x ∈ W)

/-- The restriction of `T` to the invariant subspace `W`. -/
noncomputable def rA : W →ₗ[K] W := T.restrict hW

/-- The operator induced by `T` on the quotient `V ⧸ W`. -/
noncomputable def qC : (V ⧸ W) →ₗ[K] (V ⧸ W) := W.mapQ W T (fun x hx => hW x hx)

theorem rA_coe (x : W) : ((rA W T hW x : W) : V) = T x := rfl

theorem qC_mk (v : V) :
    qC W T hW (Submodule.Quotient.mk v) = Submodule.Quotient.mk (T v) := rfl

/-- `T` maps `T⁻¹ W` into `W`. -/
noncomputable def rU : W.comap T →ₗ[K] W := T.restrict (p := W.comap T) (q := W) (fun _ hx => hx)

theorem rU_coe (x : W.comap T) : ((rU W T x : W) : V) = T x := rfl

/-- `ker A → ker T`. -/
noncomputable def iM : LinearMap.ker (rA W T hW) →ₗ[K] LinearMap.ker T :=
  LinearMap.codRestrict (LinearMap.ker T) (W.subtype ∘ₗ (LinearMap.ker (rA W T hW)).subtype)
    (fun c => by
      have h0 := congrArg Subtype.val (LinearMap.mem_ker.1 c.2)
      rw [rA_coe] at h0
      exact LinearMap.mem_ker.2 h0)

/-- `ker T → ker C`. -/
noncomputable def pM : LinearMap.ker T →ₗ[K] LinearMap.ker (qC W T hW) :=
  LinearMap.codRestrict (LinearMap.ker (qC W T hW)) (W.mkQ ∘ₗ (LinearMap.ker T).subtype)
    (fun x => by
      rw [LinearMap.mem_ker]
      have hx : T x = 0 := LinearMap.mem_ker.1 x.2
      simp [qC_mk, hx])

/-- `T⁻¹ W → ker C`, surjective. -/
noncomputable def phi : W.comap T →ₗ[K] LinearMap.ker (qC W T hW) :=
  LinearMap.codRestrict (LinearMap.ker (qC W T hW)) (W.mkQ ∘ₗ (W.comap T).subtype)
    (fun u => by
      rw [LinearMap.mem_ker]
      have hu : T u ∈ W := u.2
      simp [qC_mk, (Submodule.Quotient.mk_eq_zero _).2 hu])

theorem phi_surj : Function.Surjective (phi W T hW) := by
  rintro ⟨c, hc⟩
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W c
  have hv : T v ∈ W := by
    rw [LinearMap.mem_ker, qC_mk, Submodule.Quotient.mk_eq_zero] at hc
    exact hc
  exact ⟨⟨v, hv⟩, Subtype.ext rfl⟩

/-- `T⁻¹ W → coker A`, `u ↦ [T u]`. -/
noncomputable def psi : W.comap T →ₗ[K] W ⧸ LinearMap.range (rA W T hW) :=
  (LinearMap.range (rA W T hW)).mkQ ∘ₗ rU W T

theorem ker_phi_le : LinearMap.ker (phi W T hW) ≤ LinearMap.ker (psi W T hW) := by
  intro u hu
  rw [LinearMap.mem_ker] at hu ⊢
  have h1 : (u : V) ∈ W := by
    have := congrArg Subtype.val hu
    simpa [phi] using this
  rw [psi, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact LinearMap.mem_range.2 ⟨⟨u, h1⟩, Subtype.ext rfl⟩

/-- The connecting map `ker C → coker A`. -/
noncomputable def dM : LinearMap.ker (qC W T hW) →ₗ[K] W ⧸ LinearMap.range (rA W T hW) :=
  (LinearMap.ker (phi W T hW)).liftQ (psi W T hW) (ker_phi_le W T hW) ∘ₗ
    ((phi W T hW).quotKerEquivOfSurjective (phi_surj W T hW)).symm.toLinearMap

theorem dM_phi (u : W.comap T) : dM W T hW (phi W T hW u) = psi W T hW u := by
  simp only [dM, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]

/-- `coker A → coker T`. -/
noncomputable def jM : W ⧸ LinearMap.range (rA W T hW) →ₗ[K] V ⧸ LinearMap.range T :=
  (LinearMap.range (rA W T hW)).mapQ (LinearMap.range T) W.subtype (by
    intro z hz
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 hz
    rw [Submodule.mem_comap]
    exact LinearMap.mem_range.2 ⟨(y : V), rfl⟩)

/-- `coker T → coker C`. -/
noncomputable def qM : V ⧸ LinearMap.range T →ₗ[K] (V ⧸ W) ⧸ LinearMap.range (qC W T hW) :=
  (LinearMap.range T).mapQ (LinearMap.range (qC W T hW)) W.mkQ (by
    intro z hz
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hz
    rw [Submodule.mem_comap]
    exact LinearMap.mem_range.2 ⟨Submodule.Quotient.mk v, qC_mk W T hW v⟩)

theorem iM_inj : Function.Injective (iM W T hW) := by
  intro x y h
  have := congrArg (fun z : LinearMap.ker T => (z : V)) h
  simp only [iM, LinearMap.codRestrict_apply, LinearMap.comp_apply,
    Submodule.subtype_apply] at this
  exact Subtype.ext (Subtype.ext this)

theorem exact_iM_pM : Function.Exact (iM W T hW) (pM W T hW) := by
  intro x
  constructor
  · intro hx
    have h1 : (x : V) ∈ W := by
      have := congrArg Subtype.val hx
      simpa [pM] using this
    have h2 : (⟨(x : V), h1⟩ : W) ∈ LinearMap.ker (rA W T hW) := by
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      simp [rA_coe, LinearMap.mem_ker.1 x.2]
    exact ⟨⟨⟨x, h1⟩, h2⟩, Subtype.ext rfl⟩
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    simp [pM, iM]

theorem exact_pM_dM : Function.Exact (pM W T hW) (dM W T hW) := by
  intro c
  obtain ⟨u, rfl⟩ := phi_surj W T hW c
  constructor
  · intro hc
    rw [dM_phi, psi, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hc
    obtain ⟨w, hw⟩ := LinearMap.mem_range.1 hc
    have hw' : T (w : V) = T (u : V) := congrArg Subtype.val hw
    have hker : (u : V) - (w : V) ∈ LinearMap.ker T := by
      rw [LinearMap.mem_ker, map_sub, hw', sub_self]
    refine ⟨⟨(u : V) - w, hker⟩, ?_⟩
    apply Subtype.ext
    simp only [pM, phi, LinearMap.codRestrict_apply, LinearMap.comp_apply,
      Submodule.subtype_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_sub]
    rw [(Submodule.Quotient.mk_eq_zero W).2 w.2, sub_zero]
  · rintro ⟨x, hx⟩
    rw [← hx]
    have hx0 : T (x : V) = 0 := LinearMap.mem_ker.1 x.2
    have hxU : (x : V) ∈ W.comap T := by
      rw [Submodule.mem_comap, hx0]
      exact W.zero_mem
    have e1 : pM W T hW x = phi W T hW ⟨x, hxU⟩ := Subtype.ext rfl
    have e2 : rU W T ⟨x, hxU⟩ = 0 := Subtype.ext (by rw [rU_coe]; exact hx0)
    rw [e1, dM_phi, psi, LinearMap.comp_apply, e2, map_zero]

theorem exact_dM_jM : Function.Exact (dM W T hW) (jM W T hW) := by
  intro z
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  constructor
  · intro hz
    have h1 : (w : V) ∈ LinearMap.range T := by
      simpa [jM] using hz
    obtain ⟨v, hv⟩ := LinearMap.mem_range.1 h1
    have hvU : v ∈ W.comap T := by
      rw [Submodule.mem_comap, hv]
      exact w.2
    refine ⟨phi W T hW ⟨v, hvU⟩, ?_⟩
    have e2 : rU W T ⟨v, hvU⟩ = w := Subtype.ext (by rw [rU_coe]; exact hv)
    rw [dM_phi, psi, LinearMap.comp_apply, e2, Submodule.mkQ_apply]
  · rintro ⟨c, hc⟩
    obtain ⟨u, rfl⟩ := phi_surj W T hW c
    rw [← hc, dM_phi]
    simp [psi, jM, rU_coe]

theorem exact_jM_qM : Function.Exact (jM W T hW) (qM W T hW) := by
  intro y
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  constructor
  · intro hy
    have h1 : W.mkQ v ∈ LinearMap.range (qC W T hW) := by
      simpa [qM] using hy
    obtain ⟨c, hc⟩ := LinearMap.mem_range.1 h1
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [qC_mk, Submodule.mkQ_apply, Submodule.Quotient.eq] at hc
    have hmem : v - T u ∈ W := by
      have := W.neg_mem hc
      rwa [neg_sub] at this
    refine ⟨Submodule.Quotient.mk ⟨v - T u, hmem⟩, ?_⟩
    simp only [jM, Submodule.mapQ_apply, Submodule.subtype_apply]
    rw [Submodule.Quotient.eq]
    have : v - T u - v = T (-u) := by rw [map_neg]; abel
    rw [this]
    exact LinearMap.mem_range_self T _
  · rintro ⟨z, hz⟩
    rw [← hz]
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    simp only [jM, qM, Submodule.mapQ_apply, Submodule.subtype_apply, Submodule.mkQ_apply]
    rw [(Submodule.Quotient.mk_eq_zero W).2 w.2, Submodule.Quotient.mk_zero]

theorem qM_surj : Function.Surjective (qM W T hW) := by
  intro y
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact ⟨Submodule.Quotient.mk v, rfl⟩

/-- Two out of three, and additivity of the index, for an invariant subspace. -/
theorem snake_main
    (h : (IsFredholm (rA W T hW) ∧ IsFredholm T) ∨ (IsFredholm (rA W T hW) ∧
      IsFredholm (qC W T hW)) ∨ (IsFredholm T ∧ IsFredholm (qC W T hW))) :
    IsFredholm (rA W T hW) ∧ IsFredholm T ∧ IsFredholm (qC W T hW) ∧
      T.index = (rA W T hW).index + (qC W T hW).index := by
  have e1 := iM_inj W T hW
  have e2 := exact_iM_pM W T hW
  have e3 := exact_pM_dM W T hW
  have e4 := exact_dM_jM W T hW
  have e5 := exact_jM_qM W T hW
  have e6 := qM_surj W T hW
  have hall : IsFredholm (rA W T hW) ∧ IsFredholm T ∧ IsFredholm (qC W T hW) := by
    rcases h with ⟨⟨a1, a2⟩, ⟨t1, t2⟩⟩ | ⟨⟨a1, a2⟩, ⟨c1, c2⟩⟩ | ⟨⟨t1, t2⟩, ⟨c1, c2⟩⟩
    · have c1 : FiniteDimensional K (LinearMap.ker (qC W T hW)) := fd_mid _ _ e3
      have c2 : FiniteDimensional K ((V ⧸ W) ⧸ LinearMap.range (qC W T hW)) :=
        Module.Finite.of_surjective _ e6
      exact ⟨⟨a1, a2⟩, ⟨t1, t2⟩, ⟨c1, c2⟩⟩
    · have t1 : FiniteDimensional K (LinearMap.ker T) := fd_mid _ _ e2
      have t2 : FiniteDimensional K (V ⧸ LinearMap.range T) := fd_mid _ _ e5
      exact ⟨⟨a1, a2⟩, ⟨t1, t2⟩, ⟨c1, c2⟩⟩
    · have a1 : FiniteDimensional K (LinearMap.ker (rA W T hW)) :=
        FiniteDimensional.of_injective _ e1
      have a2 : FiniteDimensional K (W ⧸ LinearMap.range (rA W T hW)) := fd_mid _ _ e4
      exact ⟨⟨a1, a2⟩, ⟨t1, t2⟩, ⟨c1, c2⟩⟩
  obtain ⟨⟨a1, a2⟩, ⟨t1, t2⟩, ⟨c1, c2⟩⟩ := hall
  refine ⟨⟨a1, a2⟩, ⟨t1, t2⟩, ⟨c1, c2⟩, ?_⟩
  have hsum := Module.sum_neg_one_pow_finrank_eq_zero_of_exact_six (iM W T hW) (pM W T hW)
    (dM W T hW) (jM W T hW) (qM W T hW) e1 e2 e3 e4 e5 e6
  rw [LinearMap.index, LinearMap.index, LinearMap.index]
  linarith

end snake

end OMA.P_mo_350950

namespace OMA.P_mo_350950

/-- The general statement, for an arbitrary embedding `lam`. -/
theorem general :
    ∀ (K Γ₁ Γ : Type) [Field K] [AddCommGroup Γ₁] [Module K Γ₁] [AddCommGroup Γ] [Module K Γ]
      (lam : Γ₁ →ₗ[K] Γ) (D₁ : Γ₁ →ₗ[K] Γ₁) (D₂ : Γ →ₗ[K] Γ),
      Function.Injective lam → D₂ ∘ₗ lam = lam ∘ₗ D₁ →
      ∃ Dbar : (Γ ⧸ LinearMap.range lam) →ₗ[K] (Γ ⧸ LinearMap.range lam),
        Dbar ∘ₗ (LinearMap.range lam).mkQ = (LinearMap.range lam).mkQ ∘ₗ D₂ ∧
        ((IsFredholm D₁ ∧ IsFredholm D₂) ∨ (IsFredholm D₁ ∧ IsFredholm Dbar) ∨
            (IsFredholm D₂ ∧ IsFredholm Dbar) →
          IsFredholm D₁ ∧ IsFredholm D₂ ∧ IsFredholm Dbar ∧
            D₂.index = D₁.index + Dbar.index) := by
  intro K Γ₁ Γ _ _ _ _ _ lam D₁ D₂ hinj hlift
  have hW : ∀ x ∈ LinearMap.range lam, D₂ x ∈ LinearMap.range lam := by
    intro x hx
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 hx
    have : D₂ (lam y) = lam (D₁ y) := LinearMap.congr_fun hlift y
    rw [this]
    exact LinearMap.mem_range_self lam _
  refine ⟨qC (LinearMap.range lam) D₂ hW, LinearMap.ext fun x => qC_mk _ _ hW x, ?_⟩
  intro h
  obtain ⟨hiff, hidx⟩ := conj (LinearEquiv.ofInjective lam hinj) D₁
    (rA (LinearMap.range lam) D₂ hW) (fun x => by
      apply Subtype.ext
      rw [rA_coe, LinearEquiv.ofInjective_apply, LinearEquiv.ofInjective_apply]
      exact LinearMap.congr_fun hlift x)
  have h' : (IsFredholm (rA (LinearMap.range lam) D₂ hW) ∧ IsFredholm D₂) ∨
      (IsFredholm (rA (LinearMap.range lam) D₂ hW) ∧ IsFredholm (qC (LinearMap.range lam) D₂ hW)) ∨
      (IsFredholm D₂ ∧ IsFredholm (qC (LinearMap.range lam) D₂ hW)) := by
    rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨hiff.1 a, b⟩
    · exact Or.inr (Or.inl ⟨hiff.1 a, b⟩)
    · exact Or.inr (Or.inr ⟨a, b⟩)
  obtain ⟨f1, f2, f3, f4⟩ := snake_main _ _ hW h'
  exact ⟨hiff.2 f1, f2, f3, by rw [f4, hidx]⟩

/-- The standard embedding `s ↦ (s, 0)`: the induced operator is the `E₂ → E₂` block. -/
theorem block :
    ∀ (K Γ₁ Γ₂ : Type) [Field K] [AddCommGroup Γ₁] [Module K Γ₁] [AddCommGroup Γ₂]
      [Module K Γ₂] (D₁ : Γ₁ →ₗ[K] Γ₁) (D₂ : Γ₁ × Γ₂ →ₗ[K] Γ₁ × Γ₂),
      D₂ ∘ₗ LinearMap.inl K Γ₁ Γ₂ = LinearMap.inl K Γ₁ Γ₂ ∘ₗ D₁ →
      ((IsFredholm D₁ ∧ IsFredholm D₂) ∨
          (IsFredholm D₁ ∧ IsFredholm (LinearMap.snd K Γ₁ Γ₂ ∘ₗ D₂ ∘ₗ LinearMap.inr K Γ₁ Γ₂)) ∨
          (IsFredholm D₂ ∧ IsFredholm (LinearMap.snd K Γ₁ Γ₂ ∘ₗ D₂ ∘ₗ LinearMap.inr K Γ₁ Γ₂)) →
        IsFredholm D₁ ∧ IsFredholm D₂ ∧
          IsFredholm (LinearMap.snd K Γ₁ Γ₂ ∘ₗ D₂ ∘ₗ LinearMap.inr K Γ₁ Γ₂) ∧
          D₂.index = D₁.index + (LinearMap.snd K Γ₁ Γ₂ ∘ₗ D₂ ∘ₗ LinearMap.inr K Γ₁ Γ₂).index) := by
  intro K Γ₁ Γ₂ _ _ _ _ _ D₁ D₂ hlift h
  obtain ⟨Dbar, hDbar, hmain⟩ :=
    general K Γ₁ (Γ₁ × Γ₂) (LinearMap.inl K Γ₁ Γ₂) D₁ D₂ LinearMap.inl_injective hlift
  have hker : LinearMap.range (LinearMap.inl K Γ₁ Γ₂) = LinearMap.ker (LinearMap.snd K Γ₁ Γ₂) :=
    (LinearMap.ker_snd K Γ₁ Γ₂).symm
  let e : ((Γ₁ × Γ₂) ⧸ LinearMap.range (LinearMap.inl K Γ₁ Γ₂)) ≃ₗ[K] Γ₂ :=
    (Submodule.quotEquivOfEq _ _ hker).trans
      ((LinearMap.snd K Γ₁ Γ₂).quotKerEquivOfSurjective LinearMap.snd_surjective)
  have he : ∀ p : Γ₁ × Γ₂, e (Submodule.Quotient.mk p) = p.2 := fun _ => rfl
  obtain ⟨hiff, hidx⟩ := conj e Dbar (LinearMap.snd K Γ₁ Γ₂ ∘ₗ D₂ ∘ₗ LinearMap.inr K Γ₁ Γ₂)
    (by
      intro q
      obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have h1 : Dbar (Submodule.Quotient.mk p) = Submodule.Quotient.mk (D₂ p) :=
        LinearMap.congr_fun hDbar p
      rw [h1, he, he]
      have hl : D₂ (LinearMap.inl K Γ₁ Γ₂ p.1) = LinearMap.inl K Γ₁ Γ₂ (D₁ p.1) :=
        LinearMap.congr_fun hlift p.1
      have hp : p = LinearMap.inl K Γ₁ Γ₂ p.1 + LinearMap.inr K Γ₁ Γ₂ p.2 := by
        ext <;> simp
      show (D₂ (LinearMap.inr K Γ₁ Γ₂ p.2)).2 = (D₂ p).2
      conv_rhs => rw [hp, map_add, hl]
      simp)
  have h' : (IsFredholm D₁ ∧ IsFredholm D₂) ∨ (IsFredholm D₁ ∧ IsFredholm Dbar) ∨
      (IsFredholm D₂ ∧ IsFredholm Dbar) := by
    rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨a, b⟩
    · exact Or.inr (Or.inl ⟨a, hiff.2 b⟩)
    · exact Or.inr (Or.inr ⟨a, hiff.2 b⟩)
  obtain ⟨f1, f2, f3, f4⟩ := hmain h'
  exact ⟨f1, f2, hiff.1 f3, by rw [f4, hidx]⟩

end OMA.P_mo_350950

theorem OMA.solution : type_of% @OMA.S_mo_350950.main :=
  ⟨OMA.P_mo_350950.general, OMA.P_mo_350950.block⟩
