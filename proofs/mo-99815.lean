import OMAStatements.S_mo_99815
import Mathlib

namespace OMAX

section LinAlg
variable {K : Type*} [Field K] {M : Type*} [AddCommGroup M] [Module K M]

theorem idx_oneSub (H : M →ₗ[K] M) (hH : Module.Finite K (LinearMap.range H)) :
    Module.Finite K (LinearMap.ker (LinearMap.id - H)) ∧
    Module.Finite K (M ⧸ LinearMap.range (LinearMap.id - H)) ∧
    Module.finrank K (LinearMap.ker (LinearMap.id - H)) =
      Module.finrank K (M ⧸ LinearMap.range (LinearMap.id - H)) := by
  set N := LinearMap.range H with hN
  set Y : M →ₗ[K] M := LinearMap.id - H with hY
  have hmaps : ∀ x ∈ N, Y x ∈ N := by
    intro x hx
    rcases hx with ⟨w, rfl⟩
    simp only [hY, LinearMap.sub_apply, LinearMap.id_apply]
    exact N.sub_mem (LinearMap.mem_range_self H w) (LinearMap.mem_range_self H _)
  set y : N →ₗ[K] N := Y.restrict hmaps with hy
  have hker_le : LinearMap.ker Y ≤ N := by
    intro x hx
    have : x - H x = 0 := by simpa [hY] using hx
    have : x = H x := sub_eq_zero.mp this
    rw [this]; exact LinearMap.mem_range_self H x
  have ekey : LinearMap.ker y ≃ₗ[K] LinearMap.ker Y := by
    rw [hy, LinearMap.ker_restrict]
    exact Submodule.comapSubtypeEquivOfLe hker_le
  -- cokernel
  set φ : N →ₗ[K] M ⧸ LinearMap.range Y := (LinearMap.range Y).mkQ ∘ₗ N.subtype with hφ
  have hφs : Function.Surjective φ := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | H m =>
      refine ⟨⟨H m, LinearMap.mem_range_self H m⟩, ?_⟩
      simp only [hφ, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
        Submodule.mkQ_apply]
      rw [Submodule.Quotient.eq]
      have : H m - m = - Y m := by simp [hY]
      rw [this]
      exact (LinearMap.range Y).neg_mem (LinearMap.mem_range_self Y m)
  have hφk : LinearMap.ker φ = LinearMap.range y := by
    ext ⟨x, hx⟩
    simp only [hφ, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨w, hw⟩
      have hwN : w ∈ N := by
        have : w = x + H w := by
          have h2 : w - H w = x := by simpa [hY] using hw
          rw [← h2]; abel
        rw [this]; exact N.add_mem hx (LinearMap.mem_range_self H w)
      refine ⟨⟨w, hwN⟩, ?_⟩
      apply Subtype.ext
      simp [hy, LinearMap.restrict_apply, hw]
    · rintro ⟨⟨w, hwN⟩, hw⟩
      refine ⟨w, ?_⟩
      have := congrArg Subtype.val hw
      simpa [hy, LinearMap.restrict_apply] using this
  have ecok : (N ⧸ LinearMap.range y) ≃ₗ[K] (M ⧸ LinearMap.range Y) :=
    (Submodule.quotEquivOfEq _ _ hφk.symm).trans (φ.quotKerEquivOfSurjective hφs)
  have hrn := LinearMap.finrank_range_add_finrank_ker y
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range y)
  refine ⟨Module.Finite.equiv ekey, Module.Finite.equiv ecok, ?_⟩
  rw [← ekey.finrank_eq, ← ecok.finrank_eq]
  omega

theorem idx_zero (X F : M →ₗ[K] M) (hF : Module.Finite K (LinearMap.range F))
    (hb : Function.Bijective (X + F)) :
    Module.Finite K (LinearMap.ker X) ∧
    Module.Finite K (M ⧸ LinearMap.range X) ∧
    Module.finrank K (LinearMap.ker X) = Module.finrank K (M ⧸ LinearMap.range X) := by
  set e := LinearEquiv.ofBijective (X + F) hb with he
  set H : M →ₗ[K] M := (e.symm : M →ₗ[K] M) ∘ₗ F with hH
  have hHf : Module.Finite K (LinearMap.range H) := by
    rw [hH, LinearMap.range_comp]; infer_instance
  have hX : X = (e : M →ₗ[K] M) ∘ₗ (LinearMap.id - H) := by
    ext x
    simp only [hH, LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, LinearEquiv.coe_coe, map_sub]
    have : e (e.symm (F x)) = F x := e.apply_symm_apply _
    rw [this, he, LinearEquiv.ofBijective_apply]
    simp
  obtain ⟨h1, h2, h3⟩ := idx_oneSub H hHf
  have hk : LinearMap.ker X = LinearMap.ker (LinearMap.id - H) := by
    rw [hX, LinearEquiv.ker_comp]
  have hr : LinearMap.range X = (LinearMap.range (LinearMap.id - H)).map (e : M →ₗ[K] M) := by
    rw [hX, LinearMap.range_comp]
  have eq : (M ⧸ LinearMap.range (LinearMap.id - H)) ≃ₗ[K] (M ⧸ LinearMap.range X) :=
    Submodule.Quotient.equiv _ _ e hr.symm
  rw [hk]
  exact ⟨h1, Module.Finite.equiv eq, h3.trans eq.finrank_eq⟩

end LinAlg


section Prod
variable {K : Type*} [Field K] {M₁ : Type*} [AddCommGroup M₁] [Module K M₁]
  {M₂ : Type*} [AddCommGroup M₂] [Module K M₂]

def kerProdEquiv (X₁ : M₁ →ₗ[K] M₁) (X₂ : M₂ →ₗ[K] M₂) :
    LinearMap.ker (X₁.prodMap X₂) ≃ₗ[K] LinearMap.ker X₁ × LinearMap.ker X₂ where
  toFun x := (⟨x.1.1, by
      have := x.2; simp only [LinearMap.mem_ker, LinearMap.prodMap_apply, Prod.mk_eq_zero] at this
      exact this.1⟩, ⟨x.1.2, by
      have := x.2; simp only [LinearMap.mem_ker, LinearMap.prodMap_apply, Prod.mk_eq_zero] at this
      exact this.2⟩)
  invFun y := ⟨(y.1.1, y.2.1), by
      simp only [LinearMap.mem_ker, LinearMap.prodMap_apply, Prod.mk_eq_zero]
      exact ⟨y.1.2, y.2.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem range_prodMap' (X₁ : M₁ →ₗ[K] M₁) (X₂ : M₂ →ₗ[K] M₂) :
    LinearMap.range (X₁.prodMap X₂) = (LinearMap.range X₁).prod (LinearMap.range X₂) := by
  ext ⟨y₁, y₂⟩
  simp only [LinearMap.mem_range, LinearMap.prodMap_apply, Submodule.mem_prod, Prod.exists,
    Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, h1, h2⟩; exact ⟨⟨a, h1⟩, ⟨b, h2⟩⟩
  · rintro ⟨⟨a, h1⟩, ⟨b, h2⟩⟩; exact ⟨a, b, h1, h2⟩

noncomputable def cokProdEquiv (X₁ : M₁ →ₗ[K] M₁) (X₂ : M₂ →ₗ[K] M₂) :
    ((M₁ × M₂) ⧸ LinearMap.range (X₁.prodMap X₂)) ≃ₗ[K]
      (M₁ ⧸ LinearMap.range X₁) × (M₂ ⧸ LinearMap.range X₂) := by
  let φ := (LinearMap.range X₁).mkQ.prodMap (LinearMap.range X₂).mkQ
  have hs : Function.Surjective φ := by
    rintro ⟨q₁, q₂⟩
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ q₁
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ q₂
    exact ⟨(a, b), rfl⟩
  have hk : LinearMap.ker φ = LinearMap.range (X₁.prodMap X₂) := by
    rw [range_prodMap', LinearMap.ker_prodMap, Submodule.ker_mkQ, Submodule.ker_mkQ]
  exact (Submodule.quotEquivOfEq _ _ hk.symm).trans (φ.quotKerEquivOfSurjective hs)

end Prod

section Parity
variable {K : Type*} [Field K] {M : Type*} [AddCommGroup M] [Module K M]

theorem parity_false (a c : M →ₗ[K] M) (F : M × (M × M) →ₗ[K] M × (M × M))
    (hF : Module.Finite K (LinearMap.range F))
    (hb : Function.Bijective (a.prodMap (a.prodMap c) + F))
    (hc : LinearMap.ker c = ⊥) (hc1 : Module.Finite K (M ⧸ LinearMap.range c))
    (hc2 : Module.finrank K (M ⧸ LinearMap.range c) = 1) : False := by
  obtain ⟨h1, h2, h3⟩ := idx_zero _ F hF hb
  have ek := (kerProdEquiv a (a.prodMap c)).trans
    (LinearEquiv.prodCongr (LinearEquiv.refl K _) (kerProdEquiv a c))
  have ec := (cokProdEquiv a (a.prodMap c)).trans
    (LinearEquiv.prodCongr (LinearEquiv.refl K _) (cokProdEquiv a c))
  have := h1; have := h2
  have hk1 : Module.Finite K (LinearMap.ker a × (LinearMap.ker a × LinearMap.ker c)) :=
    Module.Finite.equiv ek
  have hq1 : Module.Finite K ((M ⧸ LinearMap.range a) ×
      ((M ⧸ LinearMap.range a) × (M ⧸ LinearMap.range c))) := Module.Finite.equiv ec
  have : Module.Finite K (LinearMap.ker a) :=
    Module.Finite.of_surjective (LinearMap.fst K (LinearMap.ker a)
      (LinearMap.ker a × LinearMap.ker c)) LinearMap.fst_surjective
  have : Module.Finite K (M ⧸ LinearMap.range a) :=
    Module.Finite.of_surjective (LinearMap.fst K (M ⧸ LinearMap.range a)
      ((M ⧸ LinearMap.range a) × (M ⧸ LinearMap.range c))) LinearMap.fst_surjective
  have : Module.Finite K (LinearMap.ker c) := by rw [hc]; infer_instance
  have e1 := ek.finrank_eq
  have e2 := ec.finrank_eq
  simp only [Module.finrank_prod] at e1 e2
  have : Module.finrank K (LinearMap.ker c) = 0 := by rw [hc]; simp
  omega

end Parity

section Space
open scoped BoundedContinuousFunction

abbrev V := ℕ →ᵇ ℂ

noncomputable def Sh : V →L[ℂ] V :=
  BoundedContinuousFunction.compContinuousCLM ℂ ℂ ⟨Nat.pred, continuous_of_discreteTopology⟩
noncomputable def Bk : V →L[ℂ] V :=
  BoundedContinuousFunction.compContinuousCLM ℂ ℂ ⟨Nat.succ, continuous_of_discreteTopology⟩

theorem Sh_apply (f : V) (n : ℕ) : Sh f n = f n.pred := rfl
theorem Bk_apply (f : V) (n : ℕ) : Bk f n = f n.succ := rfl

theorem Bk_Sh (f : V) : Bk (Sh f) = f := by
  ext n; simp [Bk_apply, Sh_apply]

theorem Bk_mul_Sh : Bk * Sh = 1 := by
  ext1 f; exact Bk_Sh f

theorem norm_Bk_le : ‖Bk‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun f => ?_)
  rw [one_mul]
  exact BoundedContinuousFunction.norm_compContinuous_le f _

noncomputable def delta0 : V :=
  BoundedContinuousFunction.mkOfDiscrete (fun n => if n = 0 then (1:ℂ) else 0) 1 (by
    intro x y
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy])

theorem kerBk_finite : Module.Finite ℂ (LinearMap.ker (Bk : V →ₗ[ℂ] V)) ∧
    Module.finrank ℂ (LinearMap.ker (Bk : V →ₗ[ℂ] V)) = 1 := by
  let ev : LinearMap.ker (Bk : V →ₗ[ℂ] V) →ₗ[ℂ] ℂ :=
    { toFun := fun f => (f : V) 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ⟨f, hf⟩ h0
    have h0' : f 0 = 0 := h0
    have hf' : Bk f = 0 := hf
    apply Subtype.ext
    ext n
    cases n with
    | zero => simpa using h0'
    | succ m =>
      have := congrArg (fun g : V => g m) hf'
      simpa [Bk_apply] using this
  have hfin : Module.Finite ℂ (LinearMap.ker (Bk : V →ₗ[ℂ] V)) :=
    Module.Finite.of_injective ev hinj
  refine ⟨hfin, le_antisymm ?_ ?_⟩
  · have := LinearMap.finrank_le_finrank_of_injective hinj
    simpa using this
  · have hmem : delta0 ∈ LinearMap.ker (Bk : V →ₗ[ℂ] V) := by
      rw [LinearMap.mem_ker]
      ext n
      simp [Bk_apply, delta0]
    have hne : (⟨delta0, hmem⟩ : LinearMap.ker (Bk : V →ₗ[ℂ] V)) ≠ 0 := by
      intro h
      have := congrArg (fun g : LinearMap.ker (Bk : V →ₗ[ℂ] V) => (g : V) 0) h
      simp [delta0] at this
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, hne⟩

end Space

section LeftInv
variable {K : Type*} [Field K] {M : Type*} [AddCommGroup M] [Module K M]

theorem cok_leftInv (L c : M →ₗ[K] M) (h : ∀ x, L (c x) = x) :
    LinearMap.ker c = ⊥ ∧ Nonempty ((M ⧸ LinearMap.range c) ≃ₗ[K] LinearMap.ker L) := by
  refine ⟨?_, ?_⟩
  · rw [LinearMap.ker_eq_bot']
    intro x hx
    have := h x
    rw [hx, map_zero] at this
    exact this.symm
  · let ψ : M →ₗ[K] LinearMap.ker L :=
      (LinearMap.id - c ∘ₗ L).codRestrict (LinearMap.ker L) (fun v => by
        simp [LinearMap.mem_ker, h])
    have hs : Function.Surjective ψ := by
      intro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      apply Subtype.ext
      have hk' : L k = 0 := hk
      simp [ψ, hk']
    have hk : LinearMap.ker ψ = LinearMap.range c := by
      ext v
      simp only [LinearMap.mem_ker, LinearMap.mem_range]
      constructor
      · intro hv
        have := congrArg Subtype.val hv
        simp only [ψ, LinearMap.codRestrict_apply, LinearMap.sub_apply, LinearMap.id_apply,
          LinearMap.coe_comp, Function.comp_apply, ZeroMemClass.coe_zero] at this
        exact ⟨L v, (sub_eq_zero.mp this).symm⟩
      · rintro ⟨w, rfl⟩
        apply Subtype.ext
        simp [ψ, h]
    exact ⟨(Submodule.quotEquivOfEq _ _ hk.symm).trans (ψ.quotKerEquivOfSurjective hs)⟩

end LeftInv

section Alg

abbrev W := V × (V × V)
abbrev EE := W →L[ℂ] W

noncomputable def diag (a c : V →L[ℂ] V) : EE := a.prodMap (a.prodMap c)

theorem diag_apply (a c : V →L[ℂ] V) (x : W) : diag a c x = (a x.1, (a x.2.1, c x.2.2)) := rfl

theorem diag_mul (a c a' c' : V →L[ℂ] V) : diag a c * diag a' c' = diag (a * a') (c * c') := by
  exact ContinuousLinearMap.ext fun x => rfl

theorem diag_add (a c a' c' : V →L[ℂ] V) : diag a c + diag a' c' = diag (a + a') (c + c') := by
  exact ContinuousLinearMap.ext fun x => rfl

theorem diag_one : diag 1 1 = 1 := ContinuousLinearMap.ext fun _ => rfl

def FR (f : EE) : Prop := ∃ N : Submodule ℂ W, FiniteDimensional ℂ N ∧ ∀ x, f x ∈ N

theorem FR_zero : FR 0 := ⟨⊥, inferInstance, fun x => by simp⟩

theorem FR_add {f g : EE} (hf : FR f) (hg : FR g) : FR (f + g) := by
  obtain ⟨N, hN, hfN⟩ := hf
  obtain ⟨N', hN', hgN⟩ := hg
  exact ⟨N ⊔ N', inferInstance, fun x =>
    Submodule.add_mem _ (Submodule.mem_sup_left (hfN x)) (Submodule.mem_sup_right (hgN x))⟩

theorem FR_neg {f : EE} (hf : FR f) : FR (-f) := by
  obtain ⟨N, hN, hfN⟩ := hf
  exact ⟨N, hN, fun x => by simpa using N.neg_mem (hfN x)⟩

theorem FR_sub {f g : EE} (hf : FR f) (hg : FR g) : FR (f - g) := by
  rw [sub_eq_add_neg]; exact FR_add hf (FR_neg hg)

theorem FR_mul_right {f : EE} (hf : FR f) (g : EE) : FR (f * g) := by
  obtain ⟨N, hN, hfN⟩ := hf
  exact ⟨N, hN, fun x => hfN (g x)⟩

theorem FR_mul_left {f : EE} (hf : FR f) (g : EE) : FR (g * f) := by
  obtain ⟨N, hN, hfN⟩ := hf
  exact ⟨N.map (g : W →ₗ[ℂ] W), inferInstance, fun x => Submodule.mem_map_of_mem (hfN x)⟩

noncomputable def A0 : Subalgebra ℂ EE where
  carrier := {M | ∃ a c, FR (M - diag a c)}
  mul_mem' := by
    rintro M N ⟨a, c, hM⟩ ⟨a', c', hN⟩
    refine ⟨a * a', c * c', ?_⟩
    have : M * N - diag (a * a') (c * c') = (M - diag a c) * N + diag a c * (N - diag a' c') := by
      rw [← diag_mul, sub_mul, mul_sub]; abel
    rw [this]
    exact FR_add (FR_mul_right hM N) (FR_mul_left hN _)
  add_mem' := by
    rintro M N ⟨a, c, hM⟩ ⟨a', c', hN⟩
    refine ⟨a + a', c + c', ?_⟩
    have : M + N - diag (a + a') (c + c') = (M - diag a c) + (N - diag a' c') := by
      rw [← diag_add]; abel
    rw [this]
    exact FR_add hM hN
  algebraMap_mem' := by
    intro r
    refine ⟨algebraMap ℂ (V →L[ℂ] V) r, algebraMap ℂ (V →L[ℂ] V) r, ?_⟩
    have : algebraMap ℂ EE r - diag (algebraMap ℂ (V →L[ℂ] V) r) (algebraMap ℂ (V →L[ℂ] V) r)
        = 0 := by
      refine ContinuousLinearMap.ext fun x => ?_
      simp [diag_apply, Algebra.algebraMap_eq_smul_one]
      rw [sub_eq_zero]; rfl
    rw [this]; exact FR_zero

theorem diag_mem (a c : V →L[ℂ] V) : diag a c ∈ A0 := ⟨a, c, by simpa using FR_zero⟩

end Alg

section Key

noncomputable def π3 : W →L[ℂ] V :=
  ContinuousLinearMap.snd ℂ V V ∘L ContinuousLinearMap.snd ℂ V (V × V)
noncomputable def ι3 : V →L[ℂ] W :=
  ContinuousLinearMap.inr ℂ V (V × V) ∘L ContinuousLinearMap.inr ℂ V V

theorem π3_apply (x : W) : π3 x = x.2.2 := rfl
theorem ι3_apply (z : V) : ι3 z = (0, (0, z)) := rfl

theorem bij_of_isUnit {U : EE} (h : IsUnit U) : Function.Bijective U := by
  obtain ⟨u, rfl⟩ := h
  constructor
  · intro x y hxy
    have hx : ((u⁻¹ : EEˣ) : EE) ((u : EE) x) = x :=
      congrArg (fun f : EE => f x) (Units.inv_mul u)
    have hy : ((u⁻¹ : EEˣ) : EE) ((u : EE) y) = y :=
      congrArg (fun f : EE => f y) (Units.inv_mul u)
    rw [← hx, ← hy, hxy]
  · intro y
    refine ⟨((u⁻¹ : EEˣ) : EE) y, ?_⟩
    exact congrArg (fun f : EE => f y) (Units.mul_inv u)

theorem key (U : EE) (hU : U ∈ A0) (hunit : IsUnit U) (hnear : ‖U - diag 0 Sh‖ < 1 / 2) :
    False := by
  obtain ⟨a, c, hF⟩ := hU
  set c' : V →L[ℂ] V := π3 ∘L U ∘L ι3 with hc'
  set E3 : V →L[ℂ] V := c' - Sh with hE3
  have hE3n : ‖E3‖ ≤ ‖U - diag 0 Sh‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun z => ?_)
    have h1 : E3 z = ((U - diag 0 Sh) (ι3 z)).2.2 := by
      simp [hE3, hc', π3_apply, ι3_apply, diag_apply]
    have h2 : ‖((U - diag 0 Sh) (ι3 z)).2.2‖ ≤ ‖(U - diag 0 Sh) (ι3 z)‖ :=
      (norm_snd_le _).trans (norm_snd_le _)
    have h3 : ‖ι3 z‖ = ‖z‖ := by simp [ι3_apply]
    rw [h1]
    calc _ ≤ _ := h2
      _ ≤ ‖U - diag 0 Sh‖ * ‖ι3 z‖ := ContinuousLinearMap.le_opNorm _ _
      _ = _ := by rw [h3]
  have ht : ‖-(Bk * E3)‖ < 1 := by
    rw [norm_neg]
    calc ‖Bk * E3‖ ≤ ‖Bk‖ * ‖E3‖ := norm_mul_le _ _
      _ ≤ 1 * ‖E3‖ := by gcongr; exact norm_Bk_le
      _ < 1 := by linarith
  set G := Units.oneSub (-(Bk * E3)) ht with hG
  have hGv : (G : V →L[ℂ] V) = 1 + Bk * E3 := by
    rw [hG, Units.val_oneSub, sub_neg_eq_add]
  set L : V →L[ℂ] V := ((G⁻¹ : (V →L[ℂ] V)ˣ) : V →L[ℂ] V) * Bk with hL
  have hLc : L * c' = 1 := by
    have : c' = Sh + E3 := by rw [hE3]; abel
    rw [hL, this, mul_assoc, mul_add, Bk_mul_Sh, ← hGv, Units.inv_mul]
  have hLc' : ∀ x, (L : V →ₗ[ℂ] V) ((c' : V →ₗ[ℂ] V) x) = x := by
    intro x
    have := congrArg (fun f : V →L[ℂ] V => f x) hLc
    simpa using this
  obtain ⟨hker, ⟨eq⟩⟩ := cok_leftInv _ _ hLc'
  have hkerL : LinearMap.ker (L : V →ₗ[ℂ] V) = LinearMap.ker (Bk : V →ₗ[ℂ] V) := by
    ext x
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hL]
    change ((G⁻¹ : (V →L[ℂ] V)ˣ) : V →L[ℂ] V) (Bk x) = 0 ↔ Bk x = 0
    constructor
    · intro h
      have := congrArg (fun y => (G : V →L[ℂ] V) y) h
      simp only [map_zero] at this
      rw [← this]
      exact (congrArg (fun f : V →L[ℂ] V => f (Bk x)) (Units.mul_inv G)).symm
    · intro h; rw [h, map_zero]
  have eq2 := eq.trans (LinearEquiv.ofEq _ _ hkerL)
  obtain ⟨hfin, hrank⟩ := kerBk_finite
  have hq1 : Module.Finite ℂ (V ⧸ LinearMap.range (c' : V →ₗ[ℂ] V)) := Module.Finite.equiv eq2.symm
  have hq2 : Module.finrank ℂ (V ⧸ LinearMap.range (c' : V →ₗ[ℂ] V)) = 1 := by
    rw [eq2.finrank_eq, hrank]
  -- finite rank part
  have hdc : diag a c' - diag a c = diag 0 1 * (U - diag a c) * diag 0 1 := by
    refine ContinuousLinearMap.ext fun x => ?_
    simp [diag_apply, hc', π3_apply, ι3_apply]
  have hF' : FR (U - diag a c') := by
    have : U - diag a c' = (U - diag a c) - (diag a c' - diag a c) := by abel
    rw [this, hdc]
    exact FR_sub hF (FR_mul_right (FR_mul_left hF _) _)
  obtain ⟨N, hN, hFN⟩ := hF'
  have hFfin : Module.Finite ℂ (LinearMap.range ((U - diag a c' : EE) : W →ₗ[ℂ] W)) := by
    apply Submodule.finiteDimensional_of_le (S₂ := N)
    rintro _ ⟨x, rfl⟩
    exact hFN x
  have hbij : Function.Bijective ((a : V →ₗ[ℂ] V).prodMap ((a : V →ₗ[ℂ] V).prodMap (c' : V →ₗ[ℂ] V))
      + ((U - diag a c' : EE) : W →ₗ[ℂ] W)) := by
    have : ⇑((a : V →ₗ[ℂ] V).prodMap ((a : V →ₗ[ℂ] V).prodMap (c' : V →ₗ[ℂ] V))
      + ((U - diag a c' : EE) : W →ₗ[ℂ] W)) = ⇑U := by
      funext x
      simp [diag_apply]
    rw [this]; exact bij_of_isUnit hunit
  exact parity_false _ _ _ hFfin hbij hker hq1 hq2

end Key

section Approx

theorem Sh_norm (f : V) : ‖Sh f‖ ≤ ‖f‖ := BoundedContinuousFunction.norm_compContinuous_le f _
theorem Bk_norm (f : V) : ‖Bk f‖ ≤ ‖f‖ := BoundedContinuousFunction.norm_compContinuous_le f _

theorem normW_le (w : W) (C : ℝ) (h1 : ‖w.1‖ ≤ C) (h2 : ‖w.2.1‖ ≤ C) (h3 : ‖w.2.2‖ ≤ C) :
    ‖w‖ ≤ C := by
  rw [Prod.norm_def, Prod.norm_def]
  exact max_le h1 (max_le h2 h3)

theorem normW_ge (w : W) : ‖w.1‖ ≤ ‖w‖ ∧ ‖w.2.1‖ ≤ ‖w‖ ∧ ‖w.2.2‖ ≤ ‖w‖ :=
  ⟨norm_fst_le w, (norm_fst_le _).trans (norm_snd_le w),
    (norm_snd_le _).trans (norm_snd_le w)⟩

noncomputable def Lt (t : ℂ) : EE := diag (t • 1) Sh
noncomputable def Jt (t : ℂ) : EE :=
  ι3 ∘L (t • (1 - Sh ∘L Bk)) ∘L ContinuousLinearMap.fst ℂ V (V × V)
noncomputable def Jt' (t : ℂ) : EE :=
  ContinuousLinearMap.inl ℂ V (V × V) ∘L (t • (1 - Sh ∘L Bk)) ∘L π3
noncomputable def Rt (t : ℂ) : EE := diag (t • Bk) Sh + Jt t
noncomputable def Rt' (t : ℂ) : EE := diag (t⁻¹ • Sh) Bk + Jt' t⁻¹

theorem FR_of (f : EE) (N : Submodule ℂ V) [FiniteDimensional ℂ N] (g : W →L[ℂ] V)
    (i : V →L[ℂ] W) (hf : ∀ x, f x = i (g x)) (hg : ∀ x, g x ∈ N) : FR f :=
  ⟨N.map (i : V →ₗ[ℂ] W), inferInstance, fun x => by
    rw [hf]; exact Submodule.mem_map_of_mem (hg x)⟩

theorem P_ker (t : ℂ) (z : V) : (t • (1 - Sh ∘L Bk)) z ∈ LinearMap.ker (Bk : V →ₗ[ℂ] V) := by
  rw [LinearMap.mem_ker]
  change Bk ((t • (1 - Sh ∘L Bk)) z) = 0
  simp [Bk_Sh]

theorem Rt_mem (t : ℂ) : Rt t ∈ A0 := by
  have := kerBk_finite.1
  refine ⟨t • Bk, Sh, ?_⟩
  rw [Rt, add_sub_cancel_left]
  exact FR_of _ (LinearMap.ker (Bk : V →ₗ[ℂ] V)) ((t • (1 - Sh ∘L Bk)) ∘L
    ContinuousLinearMap.fst ℂ V (V × V)) ι3 (fun x => rfl) (fun x => P_ker t _)

theorem Rt'_mem (t : ℂ) : Rt' t ∈ A0 := by
  have := kerBk_finite.1
  refine ⟨t⁻¹ • Sh, Bk, ?_⟩
  rw [Rt', add_sub_cancel_left]
  exact FR_of _ (LinearMap.ker (Bk : V →ₗ[ℂ] V)) ((t⁻¹ • (1 - Sh ∘L Bk)) ∘L π3)
    (ContinuousLinearMap.inl ℂ V (V × V)) (fun x => rfl) (fun x => P_ker _ _)

theorem Rt'_apply (t : ℂ) (x y z : V) : Rt' t (x, (y, z)) =
    (t⁻¹ • Sh x + t⁻¹ • (z - Sh (Bk z)), (t⁻¹ • Sh y, Bk z)) := by
  simp [Rt', Jt', diag_apply, π3_apply]

theorem Rt_apply (t : ℂ) (x y z : V) : Rt t (x, (y, z)) =
    (t • Bk x, (t • Bk y, Sh z + t • (x - Sh (Bk x)))) := by
  simp [Rt, Jt, diag_apply, ι3_apply]

theorem Rt_mul (t : ℂ) (ht : t ≠ 0) : Rt t * Rt' t = 1 := by
  refine ContinuousLinearMap.ext fun w => ?_
  obtain ⟨x, y, z⟩ := w
  change Rt t (Rt' t (x, (y, z))) = (x, (y, z))
  rw [Rt'_apply, Rt_apply]
  simp only [map_add, map_smul, map_sub, Bk_Sh, sub_self, smul_zero, add_zero, smul_smul,
    mul_inv_cancel₀ ht, one_smul, Prod.mk.injEq, true_and]
  simp only [smul_add, smul_sub, smul_neg, smul_smul, mul_inv_cancel₀ ht, one_smul]
  abel

theorem Lt_mul (t : ℂ) (ht : t ≠ 0) : diag (t⁻¹ • 1) Bk * Lt t = 1 := by
  have : (t⁻¹ • (1 : V →L[ℂ] V)) * (t • 1) = 1 := by
    refine ContinuousLinearMap.ext fun f => ?_
    change t⁻¹ • (t • f) = f
    rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
  rw [Lt, diag_mul, Bk_mul_Sh, this, diag_one]

end Approx

section Final

theorem Lt_near (t : ℝ) (ht : 0 ≤ t) : ‖diag 0 Sh - Lt (t : ℂ)‖ ≤ t := by
  refine ContinuousLinearMap.opNorm_le_bound _ ht (fun w => ?_)
  have hw : (diag 0 Sh - Lt (t : ℂ)) w = (-((t : ℂ) • w.1), (-((t : ℂ) • w.2.1), 0)) := by
    simp [Lt, diag_apply]
  obtain ⟨h1, h2, h3⟩ := normW_ge w
  have hn : ‖(t : ℂ)‖ = t := by simp [abs_of_nonneg ht]
  rw [hw]
  apply normW_le
  · simp only [norm_neg, norm_smul, hn]; exact mul_le_mul_of_nonneg_left h1 ht
  · simp only [norm_neg, norm_smul, hn]; exact mul_le_mul_of_nonneg_left h2 ht
  · simp only [norm_zero]; positivity

theorem Rt_near (t : ℝ) (ht : 0 ≤ t) : ‖diag 0 Sh - Rt (t : ℂ)‖ ≤ 2 * t := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun w => ?_)
  obtain ⟨x, y, z⟩ := w
  have hw : (diag 0 Sh - Rt (t : ℂ)) (x, (y, z)) =
      (-((t : ℂ) • Bk x), (-((t : ℂ) • Bk y), -((t : ℂ) • (x - Sh (Bk x))))) := by
    rw [ContinuousLinearMap.sub_apply, Rt_apply]
    simp [diag_apply]
  obtain ⟨h1, h2, h3⟩ := normW_ge (x, (y, z))
  have hn : ‖(t : ℂ)‖ = t := by simp [abs_of_nonneg ht]
  have hx := Bk_norm x
  have hy := Bk_norm y
  have hsx : ‖Sh (Bk x)‖ ≤ ‖x‖ := (Sh_norm _).trans hx
  have hnn : 0 ≤ ‖(x, (y, z))‖ := norm_nonneg _
  simp only at h1 h2 h3
  rw [hw]
  apply normW_le
  · simp only [norm_neg, norm_smul, hn]; nlinarith
  · simp only [norm_neg, norm_smul, hn]; nlinarith
  · simp only [norm_neg, norm_smul, hn]
    have := norm_sub_le x (Sh (Bk x))
    nlinarith

end Final

end OMAX

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_99815.main) := by
  intro h
  have hcl := OMAX.A0.isClosed_topologicalClosure
  have : CompleteSpace (OMAX.A0.topologicalClosure) := hcl.completeSpace_coe
  have hmain := h (OMAX.A0.topologicalClosure)
  have hTmem : OMAX.diag 0 OMAX.Sh ∈ OMAX.A0.topologicalClosure :=
    OMAX.A0.le_topologicalClosure (OMAX.diag_mem 0 OMAX.Sh)
  set T : OMAX.A0.topologicalClosure := ⟨OMAX.diag 0 OMAX.Sh, hTmem⟩ with hT
  have hL : T ∈ closure {a : OMAX.A0.topologicalClosure | ∃ b, b * a = 1} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have ht : ((ε / 2 : ℝ) : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero]; positivity
    refine ⟨⟨OMAX.Lt ((ε / 2 : ℝ) : ℂ), OMAX.A0.le_topologicalClosure (OMAX.diag_mem _ _)⟩,
      ⟨⟨OMAX.diag (((ε / 2 : ℝ) : ℂ)⁻¹ • 1) OMAX.Bk,
        OMAX.A0.le_topologicalClosure (OMAX.diag_mem _ _)⟩, ?_⟩, ?_⟩
    · apply Subtype.ext
      exact OMAX.Lt_mul _ ht
    · rw [Subtype.dist_eq, dist_eq_norm]
      have := OMAX.Lt_near (ε / 2) (by positivity)
      simp only [hT]
      linarith
  have hR : T ∈ closure {a : OMAX.A0.topologicalClosure | ∃ b, a * b = 1} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have ht : ((ε / 4 : ℝ) : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero]; positivity
    refine ⟨⟨OMAX.Rt ((ε / 4 : ℝ) : ℂ), OMAX.A0.le_topologicalClosure (OMAX.Rt_mem _)⟩,
      ⟨⟨OMAX.Rt' ((ε / 4 : ℝ) : ℂ), OMAX.A0.le_topologicalClosure (OMAX.Rt'_mem _)⟩, ?_⟩, ?_⟩
    · apply Subtype.ext
      exact OMAX.Rt_mul _ ht
    · rw [Subtype.dist_eq, dist_eq_norm]
      have := OMAX.Rt_near (ε / 4) (by positivity)
      simp only [hT]
      linarith
  have hU : T ∈ closure {a : OMAX.A0.topologicalClosure | IsUnit a} := by
    rw [← hmain]; exact ⟨hL, hR⟩
  rw [Metric.mem_closure_iff] at hU
  obtain ⟨U, hU1, hU2⟩ := hU (1 / 2) (by norm_num)
  have hUunit : IsUnit (U : OMAX.EE) := hU1.map (OMAX.A0.topologicalClosure).val
  have hUcl : (U : OMAX.EE) ∈ closure (OMAX.A0 : Set OMAX.EE) := by
    rw [← Subalgebra.topologicalClosure_coe]; exact U.2
  obtain ⟨U', ⟨hV1, hV2⟩, hV3⟩ := mem_closure_iff.mp hUcl
    ({x : OMAX.EE | IsUnit x} ∩ Metric.ball (OMAX.diag 0 OMAX.Sh) (1 / 2))
    ((Units.isOpen (R := OMAX.EE)).inter Metric.isOpen_ball) ⟨hUunit, by
      rw [Metric.mem_ball, dist_comm]
      rw [Subtype.dist_eq] at hU2
      exact hU2⟩
  rw [Metric.mem_ball, dist_eq_norm] at hV2
  exact OMAX.key U' hV3 hV1 hV2
