import OMAStatements.S_mo_320728

/-!
# Disproof of MO 320728: Restriction of Ext sheaves on closed subschemes

We take `k = ℂ`, `C = Spec(ℂ[X])`, `R = ℂ[X][x, y]` (smooth affine 3-fold `A^3_ℂ -> A^1_ℂ`),
closed point `a = 0` with fiber `Ra = R / (t) ≅ ℂ[x, y]`, and the coherent ideal sheaf
`M = (x, y, t) ⊂ R`, which is torsion-free and hence flat over the PID `ℂ[X]`.

By covariant/contravariant long exact sequences of `Ext` along the regular sequences `(t, y, x)`
in `R` and `(y, x)` in `Ra`:
1. `Ext^1_R(M, R) ≅ Ext^2_R(R/I, R) = 0`, so `Ra ⊗[R] Ext^1_R(M, R)` is subsingleton.
2. `Ext^1_Ra((x, y), Ra) ≅ Ext^2_Ra(Ra/(x, y), Ra) ≠ 0`, and the natural surjection
   `piMap : Ra ⊗[R] M -> (x, y)` has kernel annihilated by `x0`, hence `Hom_Ra(ker piMap, Ra) = 0`,
   so `Ext^1_Ra((x, y), Ra) -> Ext^1_Ra(Ra ⊗[R] M, Ra)` is injective and `Ext^1_Ra(Ra ⊗[R] M, Ra)`
   is nontrivial.
-/

open CategoryTheory Abelian Polynomial TensorProduct

namespace Mo320728Proof

section GenericExt

variable {S : Type} [CommRing S]

private lemma ext0_subsingleton_of_ann_regular
    (X Y : Type) [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y]
    (r : S) (hX : ∀ x : X, r • x = 0)
    (hY : Function.Injective (fun y : Y => r • y)) :
    Subsingleton (Ext (ModuleCat.of S X) (ModuleCat.of S Y) 0) := by
  refine ⟨fun a b => ?_⟩
  apply Ext.addEquiv₀.injective
  ext x
  have ha : r • (Ext.addEquiv₀ a).hom x = 0 := by
    rw [← map_smul, hX x, map_zero]
  have hb : r • (Ext.addEquiv₀ b).hom x = 0 := by
    rw [← map_smul, hX x, map_zero]
  exact hY (ha.trans hb.symm)

private lemma ext_postcomp_smul_eq_zero
    {X Y : ModuleCat.{0} S} {n : ℕ} (r : S) (hX : ∀ x : X, r • x = 0)
    (α : Ext X Y n) :
    α.comp (Ext.mk₀ (r • 𝟙 Y)) (add_zero n) = 0 := by
  have h1 : r • 𝟙 X = 0 := by
    ext x
    exact hX x
  have h2 : r • α = (Ext.mk₀ (r • 𝟙 X)).comp α (zero_add n) := by
    simp [Ext.mk₀_smul]
  rw [← Ext.smul_eq_comp_mk₀, h2, h1, Ext.mk₀_zero, Ext.zero_comp]

private lemma ext_subsingleton_of_smul_ses
    (X Y Z : Type) [AddCommGroup X] [Module S X]
    [AddCommGroup Y] [Module S Y] [AddCommGroup Z] [Module S Z]
    (r : S) (g : Y →ₗ[S] Z)
    (hr_inj : Function.Injective (fun y : Y => r • y))
    (hg_surj : Function.Surjective g)
    (hex : Function.Exact (r • LinearMap.id : Y →ₗ[S] Y) g)
    (hX : ∀ x : X, r • x = 0)
    {n : ℕ} (hZ : Subsingleton (Ext (ModuleCat.of S X) (ModuleCat.of S Z) n)) :
    Subsingleton (Ext (ModuleCat.of S X) (ModuleCat.of S Y) (n + 1)) := by
  let f : Y →ₗ[S] Y := r • LinearMap.id
  have hgf : g.comp f = 0 := hex.linearMap_comp_eq_zero
  let sc : ShortComplex (ModuleCat.{0} S) := ShortComplex.moduleCatMk f g hgf
  have hsc : sc.ShortExact :=
    ModuleCat.shortComplex_shortExact sc hex hr_inj hg_surj
  refine ⟨fun a b => ?_⟩
  have hzero : ∀ α : Ext (ModuleCat.of S X) (ModuleCat.of S Y) (n + 1), α = 0 := by
    intro α
    have hcomp : α.comp (Ext.mk₀ sc.f) (add_zero (n + 1)) = 0 := by
      have hf : sc.f = r • 𝟙 (ModuleCat.of S Y) :=
        ModuleCat.hom_ext (by ext y; rfl)
      rw [hf]
      exact ext_postcomp_smul_eq_zero r hX α
    obtain ⟨β, hβ⟩ := Ext.covariant_sequence_exact₁ (X := ModuleCat.of S X) hsc α hcomp rfl
    have hβ0 : β = 0 := @Subsingleton.elim _ hZ β 0
    exact hβ.symm.trans (by rw [hβ0, Ext.zero_comp]; rfl)
  rw [hzero a, hzero b]

private lemma ext_ne_zero_of_smul_ses
    (X Y Z : Type) [AddCommGroup X] [Module S X]
    [AddCommGroup Y] [Module S Y] [AddCommGroup Z] [Module S Z]
    (r : S) (g : Y →ₗ[S] Z)
    (hr_inj : Function.Injective (fun y : Y => r • y))
    (hg_surj : Function.Surjective g)
    (hex : Function.Exact (r • LinearMap.id : Y →ₗ[S] Y) g)
    {n : ℕ} (hY : Subsingleton (Ext (ModuleCat.of S X) (ModuleCat.of S Y) n))
    (α : Ext (ModuleCat.of S X) (ModuleCat.of S Z) n) (hα : α ≠ 0) :
    ∃ β : Ext (ModuleCat.of S X) (ModuleCat.of S Y) (n + 1), β ≠ 0 := by
  let f : Y →ₗ[S] Y := r • LinearMap.id
  have hgf : g.comp f = 0 := hex.linearMap_comp_eq_zero
  let sc : ShortComplex (ModuleCat.{0} S) := ShortComplex.moduleCatMk f g hgf
  have hsc : sc.ShortExact :=
    ModuleCat.shortComplex_shortExact sc hex hr_inj hg_surj
  refine ⟨α.comp hsc.extClass rfl, fun h0 => hα ?_⟩
  obtain ⟨γ, hγ⟩ := Ext.covariant_sequence_exact₃ (X := ModuleCat.of S X) hsc α rfl h0
  have hγ0 : γ = 0 := @Subsingleton.elim _ hY γ 0
  exact hγ.symm.trans (by rw [hγ0, Ext.zero_comp]; rfl)

private lemma ext1_ideal_subsingleton_of_ext2_quot (K : Ideal S)
    (h2 : Subsingleton (Ext (ModuleCat.of S (S ⧸ K)) (ModuleCat.of S S) 2)) :
    Subsingleton (Ext (ModuleCat.of S ↥K) (ModuleCat.of S S) 1) := by
  let gK : S →ₗ[S] (S ⧸ K) := (Ideal.Quotient.mkₐ S K).toLinearMap
  let scK : ShortComplex (ModuleCat.{0} S) :=
    ShortComplex.moduleCatMk K.subtype gK
      (by ext x; exact (Ideal.Quotient.eq_zero_iff_mem).mpr x.2)
  have hscK : scK.ShortExact := by
    refine ModuleCat.shortComplex_shortExact scK ?_ K.injective_subtype
      (@Ideal.Quotient.mk_surjective S _ K _)
    intro (p : S)
    constructor
    · intro hp
      exact ⟨⟨p, (Ideal.Quotient.eq_zero_iff_mem).mp hp⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr x.2
  have hproj : Projective scK.X₂ := inferInstanceAs (Projective (ModuleCat.of S S))
  refine ⟨fun a b => ?_⟩
  have hzero : ∀ α : Ext (ModuleCat.of S ↥K) (ModuleCat.of S S) 1, α = 0 := by
    intro α
    have hcomp : hscK.extClass.comp α (by norm_num : 1 + 1 = 2) = 0 :=
      @Subsingleton.elim _ h2 _ 0
    obtain ⟨β, hβ⟩ :=
      Ext.contravariant_sequence_exact₁ hscK (ModuleCat.of S S) α (by norm_num : 1 + 1 = 2) hcomp
    have hβ0 : β = 0 := Ext.eq_zero_of_projective β
    exact hβ.symm.trans (by rw [hβ0, Ext.comp_zero]; rfl)
  rw [hzero a, hzero b]

private lemma ext1_ideal_ne_zero_of_ext2_quot (K : Ideal S)
    (β : Ext (ModuleCat.of S (S ⧸ K)) (ModuleCat.of S S) 2) (hβ : β ≠ 0) :
    ∃ γ : Ext (ModuleCat.of S ↥K) (ModuleCat.of S S) 1, γ ≠ 0 := by
  let gK : S →ₗ[S] (S ⧸ K) := (Ideal.Quotient.mkₐ S K).toLinearMap
  let scK : ShortComplex (ModuleCat.{0} S) :=
    ShortComplex.moduleCatMk K.subtype gK
      (by ext x; exact (Ideal.Quotient.eq_zero_iff_mem).mpr x.2)
  have hscK : scK.ShortExact := by
    refine ModuleCat.shortComplex_shortExact scK ?_ K.injective_subtype
      (@Ideal.Quotient.mk_surjective S _ K _)
    intro (p : S)
    constructor
    · intro hp
      exact ⟨⟨p, (Ideal.Quotient.eq_zero_iff_mem).mp hp⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr x.2
  have hproj : Projective scK.X₂ := inferInstanceAs (Projective (ModuleCat.of S S))
  have hβ_proj : (Ext.mk₀ scK.g).comp β (zero_add 2) = 0 := Ext.eq_zero_of_projective _
  obtain ⟨γ, hγ⟩ := Ext.contravariant_sequence_exact₃ hscK (ModuleCat.of S S) β hβ_proj
    (by norm_num : 1 + 1 = 2)
  refine ⟨γ, fun hγ0 => hβ ?_⟩
  have hγ0' : γ = (0 : Ext scK.X₁ (ModuleCat.of S S) 1) := hγ0
  exact hγ.symm.trans (by rw [hγ0', Ext.comp_zero]; rfl)

private lemma ext0_id_ne_zero (X : Type) [AddCommGroup X] [Module S X] [Nontrivial X] :
    Ext.mk₀ (𝟙 (ModuleCat.of S X)) ≠ 0 := by
  intro h0
  have h1 : (𝟙 (ModuleCat.of S X) : ModuleCat.of S X ⟶ ModuleCat.of S X) = 0 :=
    (Ext.mk₀_eq_zero_iff _).mp h0
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have h2 : ModuleCat.Hom.hom (𝟙 (ModuleCat.of S X)) x = 0 := by
    rw [h1]
    rfl
  exact hx h2

private lemma quotient_factor_exact (K : Ideal S) (r : S) :
    let g : (S ⧸ K) →ₗ[S] (S ⧸ (K ⊔ Ideal.span {r})) :=
      Submodule.factor (le_sup_left : K ≤ K ⊔ Ideal.span {r})
    Function.Exact (r • LinearMap.id : (S ⧸ K) →ₗ[S] (S ⧸ K)) g := by
  intro g y
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
  constructor
  · intro hs
    change Submodule.Quotient.mk (p := K ⊔ Ideal.span {r}) s = 0 at hs
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_sup] at hs
    obtain ⟨k, hk, u, hu, rfl⟩ := hs
    rw [Ideal.mem_span_singleton] at hu
    obtain ⟨a, rfl⟩ := hu
    refine ⟨Ideal.Quotient.mk K a, ?_⟩
    change Ideal.Quotient.mk K (r * a) = Ideal.Quotient.mk K (k + r * a)
    rw [Ideal.Quotient.eq]
    have hsub : r * a - (k + r * a) = -k := by ring
    rw [hsub]
    exact K.neg_mem hk
  · rintro ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk K (r * a) = Ideal.Quotient.mk K s at hx
    rw [Ideal.Quotient.eq] at hx
    change Submodule.Quotient.mk (p := K ⊔ Ideal.span {r}) s = 0
    rw [Submodule.Quotient.mk_eq_zero]
    have hs : s = r * a - (r * a - s) := by ring
    rw [hs]
    refine Submodule.sub_mem _ ?_ (Ideal.mem_sup_left hx)
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨a, rfl⟩)

private lemma quotient_factor_exact_of_eq (K L : Ideal S) (r : S) (hKL : K ⊔ Ideal.span {r} = L) :
    Function.Exact (r • LinearMap.id : (S ⧸ K) →ₗ[S] (S ⧸ K))
      (Submodule.factor (by rw [← hKL]; exact le_sup_left : K ≤ L) :
        (S ⧸ K) →ₗ[S] (S ⧸ L)) := by
  subst hKL
  exact quotient_factor_exact K r

private lemma quotient_factor_surjective (K : Ideal S) (r : S) :
    Function.Surjective
      (Submodule.factor (le_sup_left : K ≤ K ⊔ Ideal.span {r}) :
        (S ⧸ K) →ₗ[S] (S ⧸ (K ⊔ Ideal.span {r}))) := by
  intro z
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨Ideal.Quotient.mk K s, rfl⟩

private lemma mul_quot_exact (r : S) :
    Function.Exact (r • LinearMap.id : S →ₗ[S] S)
      (Ideal.Quotient.mkₐ S (Ideal.span {r})).toLinearMap := by
  intro p
  constructor
  · intro hp
    change Ideal.Quotient.mk (Ideal.span {r}) p = 0 at hp
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hp
    obtain ⟨a, rfl⟩ := hp
    exact ⟨a, by simp [smul_eq_mul]⟩
  · rintro ⟨a, rfl⟩
    change Ideal.Quotient.mk (Ideal.span {r}) (r * a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨a, rfl⟩

private lemma smul_ann_quot (K : Ideal S) (r : S) (hr : r ∈ K) (u : S ⧸ K) : r • u = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
  change Ideal.Quotient.mk K (r * p) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact K.mul_mem_right p hr

private lemma smul_regular_quot_of_ker {T : Type} [CommRing T] [IsDomain T]
    (K : Ideal S) (φ : S →+* T) (hker : RingHom.ker φ = K) (r : S) (hr : φ r ≠ 0) :
    Function.Injective (fun u : S ⧸ K => r • u) := by
  intro u v huv
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective v
  change Ideal.Quotient.mk K (r * p) = Ideal.Quotient.mk K (r * q) at huv
  rw [Ideal.Quotient.eq, ← hker, RingHom.mem_ker] at huv ⊢
  rw [map_sub, map_mul, map_mul, ← mul_sub] at huv
  rcases mul_eq_zero.mp huv with h0 | hsub
  · exact absurd h0 hr
  · simpa [map_sub] using hsub

private lemma nontrivial_quot_of_hom {K : Type} [CommRing K] [Nontrivial K]
    (I0 : Ideal S) (φ : S →+* K) (hI0 : I0 ≤ RingHom.ker φ) :
    Nontrivial (S ⧸ I0) := by
  let ψ : (S ⧸ I0) →+* K := Ideal.Quotient.lift I0 φ hI0
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have h1 : ψ 1 = ψ 0 := congr_arg ψ h
  rw [map_one, map_zero] at h1
  exact one_ne_zero h1

private lemma ext1_span2_ne_zero_of_regular {T K : Type} [IsDomain S] [CommRing T] [IsDomain T]
    [CommRing K] [Nontrivial K]
    (x y : S) (hy : y ≠ 0) (φ : S →+* T) (hker : RingHom.ker φ = Ideal.span {y})
    (hx : φ x ≠ 0) (ψ : S →+* K) (hψx : ψ x = 0) (hψy : ψ y = 0) :
    ∃ γ : Ext (ModuleCat.of S ↥(Ideal.span {x, y})) (ModuleCat.of S S) 1, γ ≠ 0 := by
  let Iy : Ideal S := Ideal.span {y}
  let J : Ideal S := Ideal.span {x, y}
  have hIyJ : Iy ⊔ Ideal.span {x} = J := by
    dsimp [Iy, J]
    rw [Ideal.span_insert, sup_comm]
  have hJψ : J ≤ RingHom.ker ψ := by
    rw [Ideal.span_le]
    intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl | h
    · exact hψx
    · rw [Set.mem_singleton_iff] at h
      subst h
      exact hψy
  have hnontriv : Nontrivial (S ⧸ J) := nontrivial_quot_of_hom J ψ hJψ
  have hid_ne : Ext.mk₀ (𝟙 (ModuleCat.of S (S ⧸ J))) ≠ 0 := ext0_id_ne_zero (S ⧸ J)
  have hx_ann : ∀ u : S ⧸ J, x • u = 0 := smul_ann_quot J x (Ideal.subset_span (by simp))
  have hy_ann : ∀ u : S ⧸ J, y • u = 0 := smul_ann_quot J y (Ideal.subset_span (by simp))
  have hx_reg_Qy : Function.Injective (fun u : S ⧸ Iy => x • u) :=
    smul_regular_quot_of_ker Iy φ hker x hx
  have hy_reg_S : Function.Injective (fun u : S => y • u) := by
    intro u v huv
    exact mul_left_cancel₀ hy (by simpa [smul_eq_mul] using huv)
  have h0_Qy : Subsingleton (Ext (ModuleCat.of S (S ⧸ J)) (ModuleCat.of S (S ⧸ Iy)) 0) :=
    ext0_subsingleton_of_ann_regular (S ⧸ J) (S ⧸ Iy) x hx_ann hx_reg_Qy
  let g_x : (S ⧸ Iy) →ₗ[S] (S ⧸ J) :=
    Submodule.factor (by rw [← hIyJ]; exact le_sup_left : Iy ≤ J)
  have hg_x_surj : Function.Surjective g_x := by
    intro z
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨Ideal.Quotient.mk Iy s, rfl⟩
  have hg_x_ex : Function.Exact (x • LinearMap.id : (S ⧸ Iy) →ₗ[S] (S ⧸ Iy)) g_x :=
    quotient_factor_exact_of_eq Iy J x hIyJ
  obtain ⟨α, hα⟩ := ext_ne_zero_of_smul_ses (S ⧸ J) (S ⧸ Iy) (S ⧸ J)
    x g_x hx_reg_Qy hg_x_surj hg_x_ex h0_Qy
    (Ext.mk₀ (𝟙 (ModuleCat.of S (S ⧸ J)))) hid_ne
  let g_y : S →ₗ[S] (S ⧸ Iy) := (Ideal.Quotient.mkₐ S Iy).toLinearMap
  have h1_S : Subsingleton (Ext (ModuleCat.of S (S ⧸ J)) (ModuleCat.of S S) 1) :=
    ext_subsingleton_of_smul_ses (S ⧸ J) S (S ⧸ Iy)
      y g_y hy_reg_S Ideal.Quotient.mk_surjective (mul_quot_exact y) hy_ann h0_Qy
  obtain ⟨β, hβ⟩ := ext_ne_zero_of_smul_ses (S ⧸ J) S (S ⧸ Iy)
    y g_y hy_reg_S Ideal.Quotient.mk_surjective (mul_quot_exact y) h1_S α hα
  exact ext1_ideal_ne_zero_of_ext2_quot J β hβ

private lemma ext1_pullback_ne_zero {N P : Type} [AddCommGroup N] [Module S N]
    [AddCommGroup P] [Module S P] (π : N →ₗ[S] P) (hπ : Function.Surjective π)
    (r : S) (hker : ∀ u : LinearMap.ker π, r • u = 0)
    (hreg : Function.Injective (fun s : S => r • s))
    (γ : Ext (ModuleCat.of S P) (ModuleCat.of S S) 1) (hγ : γ ≠ 0) :
    ∃ δ : Ext (ModuleCat.of S N) (ModuleCat.of S S) 1, δ ≠ 0 := by
  have hker0 : Subsingleton (Ext (ModuleCat.of S (LinearMap.ker π)) (ModuleCat.of S S) 0) :=
    ext0_subsingleton_of_ann_regular (LinearMap.ker π) S r hker hreg
  let hsc := LinearMap.shortExact_shortComplexKer hπ
  refine ⟨(Ext.mk₀ π.shortComplexKer.g).comp γ (zero_add 1), fun h0 => hγ ?_⟩
  obtain ⟨η, hη⟩ := Ext.contravariant_sequence_exact₃ hsc (ModuleCat.of S S) γ h0 (add_zero 1)
  have hη0 : η = 0 := @Subsingleton.elim _ hker0 η 0
  rw [← hη, hη0, Ext.comp_zero]

private lemma tensor_subsingleton_of_subsingleton {R0 : Type} [CommSemiring R0]
    {T : Type} [AddCommMonoid T] [Module R0 T]
    {N : Type} [AddCommMonoid N] [Module R0 N] (hN : Subsingleton N) :
    Subsingleton (T ⊗[R0] N) := by
  refine ⟨fun a b => ?_⟩
  have h0 : ∀ u : T ⊗[R0] N, u = 0 := by
    intro u
    refine TensorProduct.induction_on u rfl ?_ ?_
    · intro t n
      rw [@Subsingleton.elim _ hN n 0, TensorProduct.tmul_zero]
    · intro x y hx hy
      rw [hx, hy, add_zero]
  rw [h0 a, h0 b]

private lemma flat_ideal_of_bezout_domain {B : Type} [CommRing B] [IsDomain B] [IsBezout B]
    [IsDomain S] [Algebra B S] (hinj : Function.Injective (algebraMap B S))
    (K : Ideal S) : Module.Flat B ↥K := by
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
    ← Submodule.isTorsionFree_iff_torsion_eq_bot]
  constructor
  intro b hb m1 m2 h
  have h1 : algebraMap B S b * m1.1 = algebraMap B S b * m2.1 := by
    have hval := congr_arg Subtype.val h
    simpa [Algebra.smul_def] using hval
  have hb0 : algebraMap B S b ≠ 0 := by
    intro hc
    have h0 : b = 0 := hinj (hc.trans (map_zero _).symm)
    exact hb.ne_zero h0
  exact Subtype.ext (mul_left_cancel₀ hb0 h1)

end GenericExt

section Counterexample

private abbrev A : Type := Polynomial ℂ
private abbrev R : Type := MvPolynomial (Fin 2) A

private noncomputable def xR : R := MvPolynomial.X 0
private noncomputable def yR : R := MvPolynomial.X 1
private noncomputable def tR : R := MvPolynomial.C Polynomial.X

private lemma alg_X_sub_zero :
    algebraMap A R (Polynomial.X - Polynomial.C (0 : ℂ)) = tR := by
  simp [tR]

private noncomputable abbrev It : Ideal R :=
  Ideal.span {algebraMap A R (Polynomial.X - Polynomial.C (0 : ℂ))}

private lemma It_eq : It = Ideal.span {tR} := by
  rw [It, alg_X_sub_zero]

private abbrev Ra : Type := R ⧸ It

private noncomputable abbrev I : Ideal R := Ideal.span {xR, yR, tR}

private abbrev M : Type := ↥I

private noncomputable def evalT0 : R →+* MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.map (Polynomial.evalRingHom (0 : ℂ))

private lemma evalT0_surjective : Function.Surjective evalT0 := by
  intro q
  refine ⟨MvPolynomial.map Polynomial.C q, ?_⟩
  rw [evalT0, MvPolynomial.map_map]
  have hid : (Polynomial.evalRingHom (0 : ℂ)).comp Polynomial.C = RingHom.id ℂ := by
    ext c
    simp
  rw [hid, MvPolynomial.map_id]

private lemma ker_evalT0 : RingHom.ker evalT0 = It := by
  rw [It_eq]
  apply le_antisymm
  · intro p hp
    rw [RingHom.mem_ker] at hp
    have hdvd : ∀ d : Fin 2 →₀ ℕ, Polynomial.X ∣ MvPolynomial.coeff d p := by
      intro d
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
      have hcoeff := congr_arg (MvPolynomial.coeff d) hp
      simpa [evalT0, MvPolynomial.coeff_map] using hcoeff
    classical
    choose c hc using hdvd
    let q : R := ∑ d ∈ p.support, MvPolynomial.monomial d (c d)
    rw [Ideal.mem_span_singleton]
    refine ⟨q, ?_⟩
    apply MvPolynomial.ext
    intro d
    rw [tR, MvPolynomial.coeff_C_mul]
    have hqd : MvPolynomial.coeff d q = if d ∈ p.support then c d else 0 := by
      dsimp [q]
      rw [MvPolynomial.coeff_sum]
      simp [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    rw [hqd]
    by_cases hmem : d ∈ p.support
    · simp [hmem, hc d]
    · simp [hmem, MvPolynomial.notMem_support_iff.mp hmem]
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, evalT0, tR, MvPolynomial.map_C]
    simp

private noncomputable def e0 : Ra ≃+* MvPolynomial (Fin 2) ℂ :=
  (Ideal.quotEquivOfEq ker_evalT0.symm).trans
    (RingHom.quotientKerEquivOfSurjective evalT0_surjective)

private lemma e0_mk (p : R) : e0 (Ideal.Quotient.mk It p) = evalT0 p := rfl

private lemma isDomain_Ra : IsDomain Ra := e0.toMulEquiv.isDomain

private noncomputable def x0 : Ra := Ideal.Quotient.mk It xR
private noncomputable def y0 : Ra := Ideal.Quotient.mk It yR

private lemma e0_x0 : e0 x0 = MvPolynomial.X 0 := by
  simp [x0, xR, e0_mk, evalT0]

private lemma e0_y0 : e0 y0 = MvPolynomial.X 1 := by
  simp [y0, yR, e0_mk, evalT0]

private lemma x0_ne_zero : x0 ≠ 0 := by
  intro h
  have h1 := congr_arg e0 h
  rw [e0_x0, map_zero] at h1
  exact MvPolynomial.X_ne_zero 0 h1

private lemma y0_ne_zero : y0 ≠ 0 := by
  intro h
  have h1 := congr_arg e0 h
  rw [e0_y0, map_zero] at h1
  exact MvPolynomial.X_ne_zero 1 h1

private noncomputable def evalY0 : MvPolynomial (Fin 2) ℂ →+* Polynomial ℂ :=
  (MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then Polynomial.X else 0)).toRingHom

private lemma evalY0_X0 : evalY0 (MvPolynomial.X 0) = Polynomial.X := by
  simp [evalY0]

private lemma evalY0_X1 : evalY0 (MvPolynomial.X 1) = 0 := by
  simp [evalY0]

private lemma evalY0_monomial (d : Fin 2 →₀ ℕ) (c : ℂ) :
    evalY0 (MvPolynomial.monomial d c) =
      if d 1 = 0 then Polynomial.monomial (d 0) c else 0 := by
  change MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then (Polynomial.X : Polynomial ℂ) else 0)
      (MvPolynomial.monomial d c) = _
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, map_finsuppProd]
  have hprod :
      (d.prod fun (i : Fin 2) (k : ℕ) =>
        (MvPolynomial.aeval (fun j : Fin 2 => if j = 0 then (Polynomial.X : Polynomial ℂ) else 0)
          ((MvPolynomial.X i : MvPolynomial (Fin 2) ℂ) ^ k) : Polynomial ℂ)) =
        Polynomial.X ^ (d 0) * (0 : Polynomial ℂ) ^ (d 1) := by
    rw [Finsupp.prod_of_support_subset d (Finset.subset_univ d.support)
      (fun (i : Fin 2) (k : ℕ) =>
        (MvPolynomial.aeval (fun j : Fin 2 => if j = 0 then (Polynomial.X : Polynomial ℂ) else 0)
          ((MvPolynomial.X i : MvPolynomial (Fin 2) ℂ) ^ k) : Polynomial ℂ))
      (fun (i : Fin 2) _ => by simp)]
    rw [Fin.prod_univ_two]
    simp
  rw [hprod]
  by_cases h : d 1 = 0
  · simp [h, Polynomial.C_mul_X_pow_eq_monomial]
  · simp [h, zero_pow h]

private lemma ker_evalY0 : RingHom.ker evalY0 = Ideal.span {MvPolynomial.X (1 : Fin 2)} := by
  apply le_antisymm
  · intro q hq
    rw [RingHom.mem_ker] at hq
    classical
    have hzero : ∀ d : Fin 2 →₀ ℕ, d 1 = 0 → MvPolynomial.coeff d q = 0 := by
      intro d hd1
      have hcoeff : Polynomial.coeff (evalY0 q) (d 0) = 0 := by rw [hq]; simp
      have hsum : evalY0 q =
          ∑ e ∈ q.support, if e 1 = 0 then Polynomial.monomial (e 0) (MvPolynomial.coeff e q)
            else 0 := by
        conv_lhs => rw [q.as_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun e _ => evalY0_monomial e _
      rw [hsum, Polynomial.finsetSum_coeff] at hcoeff
      have huniq : ∀ e ∈ q.support,
          Polynomial.coeff (if e 1 = 0 then Polynomial.monomial (e 0) (MvPolynomial.coeff e q)
            else 0) (d 0) = if e = d then MvPolynomial.coeff d q else 0 := by
        intro e _
        by_cases he1 : e 1 = 0
        · simp only [he1, ↓reduceIte, Polynomial.coeff_monomial]
          by_cases he0 : e 0 = d 0
          · have hed : e = d := by
              ext i
              fin_cases i
              · exact he0
              · exact he1.trans hd1.symm
            simp [hed]
          · have hed : e ≠ d := fun h => he0 (by rw [h])
            simp [he0, hed]
        · have hed : e ≠ d := fun h => he1 (by rw [h]; exact hd1)
          simp [he1, hed]
      rw [Finset.sum_congr rfl huniq, Finset.sum_ite_eq'] at hcoeff
      by_cases hmem : d ∈ q.support
      · simpa [hmem] using hcoeff
      · exact MvPolynomial.notMem_support_iff.mp hmem
    rw [q.as_sum]
    refine Ideal.sum_mem _ fun d hd => ?_
    have hd1 : d 1 ≠ 0 := fun h => MvPolynomial.mem_support_iff.mp hd (hzero d h)
    have hsplit : Finsupp.single (1 : Fin 2) 1 + (d - Finsupp.single 1 1) = d := by
      ext i
      fin_cases i
      · simp
      · simp [Nat.add_sub_cancel' (Nat.pos_of_ne_zero hd1)]
    have hmul : MvPolynomial.monomial d (MvPolynomial.coeff d q) =
        MvPolynomial.X 1 * MvPolynomial.monomial (d - Finsupp.single 1 1)
          (MvPolynomial.coeff d q) := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, hsplit]
    rw [hmul]
    exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, evalY0_X1]

private noncomputable def evalTY0 : R →+* Polynomial ℂ := evalY0.comp evalT0

private lemma ker_evalTY0 : RingHom.ker evalTY0 = It ⊔ Ideal.span {yR} := by
  apply le_antisymm
  · intro p hp
    rw [RingHom.mem_ker] at hp
    have h1 : evalT0 p ∈ RingHom.ker evalY0 := hp
    rw [ker_evalY0, Ideal.mem_span_singleton] at h1
    obtain ⟨q, hq⟩ := h1
    obtain ⟨b, hb⟩ := evalT0_surjective q
    have hdiff : p - b * yR ∈ RingHom.ker evalT0 := by
      rw [RingHom.mem_ker, map_sub, map_mul, hb, hq]
      have hy : evalT0 yR = MvPolynomial.X 1 := by simp [evalT0, yR]
      rw [hy, mul_comm, sub_self]
    rw [ker_evalT0] at hdiff
    have hp_eq : p = (p - b * yR) + b * yR := by ring
    rw [hp_eq]
    exact Submodule.add_mem _ (Ideal.mem_sup_left hdiff)
      (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨b, mul_comm b yR⟩))
  · rw [sup_le_iff]
    refine ⟨?_, ?_⟩
    · rw [← ker_evalT0]
      intro p hp
      rw [RingHom.mem_ker] at hp ⊢
      simp [evalTY0, hp]
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, evalTY0]
      simp [evalT0, yR, evalY0_X1]

private lemma evalTY0_xR : evalTY0 xR = Polynomial.X := by
  simp [evalTY0, evalT0, xR, evalY0_X0]

private lemma ext1_M_R_subsingleton :
    Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R R) 1) := by
  have hxR_ann : ∀ u : R ⧸ I, xR • u = 0 :=
    smul_ann_quot I xR (Ideal.subset_span (by simp))
  have hyR_ann : ∀ u : R ⧸ I, yR • u = 0 :=
    smul_ann_quot I yR (Ideal.subset_span (by simp))
  have htR_ann : ∀ u : R ⧸ I, tR • u = 0 :=
    smul_ann_quot I tR (Ideal.subset_span (by simp))
  have hxR_reg : Function.Injective (fun u : R ⧸ (It ⊔ Ideal.span {yR}) => xR • u) :=
    smul_regular_quot_of_ker (It ⊔ Ideal.span {yR}) evalTY0 ker_evalTY0 xR
      (by rw [evalTY0_xR]; exact Polynomial.X_ne_zero)
  have hyR_reg : Function.Injective (fun u : Ra => yR • u) :=
    smul_regular_quot_of_ker It evalT0 ker_evalT0 yR
      (by simp [evalT0, yR, MvPolynomial.X_ne_zero])
  have htR_reg : Function.Injective (fun u : R => tR • u) := by
    intro u v huv
    have ht0 : tR ≠ 0 := by
      intro h
      exact Polynomial.X_ne_zero (MvPolynomial.C_injective (Fin 2) A (h.trans (map_zero _).symm))
    exact mul_left_cancel₀ ht0 (by simpa [smul_eq_mul] using huv)
  have h0 : Subsingleton (Ext (ModuleCat.of R (R ⧸ I))
      (ModuleCat.of R (R ⧸ (It ⊔ Ideal.span {yR}))) 0) :=
    ext0_subsingleton_of_ann_regular (R ⧸ I) (R ⧸ (It ⊔ Ideal.span {yR})) xR hxR_ann hxR_reg
  have h1 : Subsingleton (Ext (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R Ra) 1) :=
    ext_subsingleton_of_smul_ses (R ⧸ I) Ra (R ⧸ (It ⊔ Ideal.span {yR}))
      yR (Submodule.factor le_sup_left) hyR_reg (quotient_factor_surjective It yR)
      (quotient_factor_exact It yR) hyR_ann h0
  have h2 : Subsingleton (Ext (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R R) 2) := by
    have hex : Function.Exact (tR • LinearMap.id : R →ₗ[R] R)
        (Ideal.Quotient.mkₐ R It).toLinearMap := by
      intro p
      constructor
      · intro hp
        change Ideal.Quotient.mk It p = 0 at hp
        rw [Ideal.Quotient.eq_zero_iff_mem, It_eq, Ideal.mem_span_singleton] at hp
        obtain ⟨a, rfl⟩ := hp
        exact ⟨a, by simp [smul_eq_mul]⟩
      · rintro ⟨a, rfl⟩
        change Ideal.Quotient.mk It (tR * a) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, It_eq, Ideal.mem_span_singleton]
        exact ⟨a, rfl⟩
    exact ext_subsingleton_of_smul_ses (R ⧸ I) R Ra
      tR (Ideal.Quotient.mkₐ R It).toLinearMap htR_reg Ideal.Quotient.mk_surjective
      hex htR_ann h1
  exact ext1_ideal_subsingleton_of_ext2_quot I h2

private noncomputable abbrev J : Ideal Ra := Ideal.span {x0, y0}

private noncomputable def evalY0_Ra : Ra →+* Polynomial ℂ := evalY0.comp e0.toRingHom

private lemma ker_evalY0_Ra : RingHom.ker evalY0_Ra = Ideal.span {y0} := by
  apply le_antisymm
  · intro u hu
    rw [RingHom.mem_ker] at hu
    have h1 : e0 u ∈ RingHom.ker evalY0 := hu
    rw [ker_evalY0, Ideal.mem_span_singleton] at h1
    obtain ⟨q, hq⟩ := h1
    refine Ideal.mem_span_singleton.mpr ⟨e0.symm q, ?_⟩
    apply e0.injective
    rw [map_mul, e0_y0, e0.apply_symm_apply, hq]
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, evalY0_Ra]
    simp [e0_y0, evalY0_X1]

private lemma ext1_J_Ra_ne_zero :
    ∃ γ : Ext (ModuleCat.of Ra ↥J) (ModuleCat.of Ra Ra) 1, γ ≠ 0 := by
  have : IsDomain Ra := isDomain_Ra
  let ψ : Ra →+* ℂ := (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℂ))).comp e0.toRingHom
  exact ext1_span2_ne_zero_of_regular x0 y0 y0_ne_zero evalY0_Ra ker_evalY0_Ra
    (by simp [evalY0_Ra, e0_x0, evalY0_X0, Polynomial.X_ne_zero])
    ψ (by simp [ψ, e0_x0]) (by simp [ψ, e0_y0])

private lemma mk_It_mem_J (m : M) : Ideal.Quotient.mk It m.1 ∈ J := by
  have hm : m.1 ∈ Ideal.span {xR, yR, tR} := m.2
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
  · intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl | h1
    · exact Ideal.subset_span (by simp [x0])
    · rcases Set.mem_insert_iff.mp h1 with rfl | h2
      · exact Ideal.subset_span (by simp [y0])
      · rw [Set.mem_singleton_iff] at h2
        subst h2
        have ht : Ideal.Quotient.mk It tR = 0 := by
          rw [Ideal.Quotient.eq_zero_iff_mem, It_eq]
          exact Ideal.subset_span (Set.mem_singleton tR)
        rw [ht]
        exact J.zero_mem
  · simp
  · intro u v _ _ hu hv
    rw [map_add]
    exact J.add_mem hu hv
  · intro r u _ hu
    rw [smul_eq_mul, map_mul]
    exact J.mul_mem_left _ hu

private noncomputable def piMap : (Ra ⊗[R] M) →ₗ[Ra] ↥J :=
  AlgebraTensorModule.lift
    { toFun := fun r =>
        { toFun := fun m => r • ⟨Ideal.Quotient.mk It m.1, mk_It_mem_J m⟩
          map_add' := fun m1 m2 => by
            apply Subtype.ext
            change r * Ideal.Quotient.mk It (m1.1 + m2.1) =
              r * Ideal.Quotient.mk It m1.1 + r * Ideal.Quotient.mk It m2.1
            rw [map_add]
            ring
          map_smul' := fun s m => by
            apply Subtype.ext
            change r * Ideal.Quotient.mk It (s * m.1) =
              Ideal.Quotient.mk It s * (r * Ideal.Quotient.mk It m.1)
            rw [map_mul]
            ring }
      map_add' := fun r1 r2 => by
        ext m
        change (r1 + r2) * Ideal.Quotient.mk It m.1 =
          r1 * Ideal.Quotient.mk It m.1 + r2 * Ideal.Quotient.mk It m.1
        ring
      map_smul' := fun s r => by
        ext m
        change (s * r) * Ideal.Quotient.mk It m.1 = s * (r * Ideal.Quotient.mk It m.1)
        ring }

private lemma piMap_tmul (r : Ra) (m : M) :
    (piMap (r ⊗ₜ[R] m)).1 = r * Ideal.Quotient.mk It m.1 := rfl

private lemma piMap_surjective : Function.Surjective piMap := by
  have hmem : ∀ u ∈ J, ∃ a : Ra ⊗[R] M, (piMap a).1 = u := by
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · intro v hv
      rcases Set.mem_insert_iff.mp hv with rfl | h
      · refine ⟨(1 : Ra) ⊗ₜ[R] ⟨xR, Ideal.subset_span (by simp)⟩, ?_⟩
        simp [piMap_tmul, x0]
      · rw [Set.mem_singleton_iff] at h
        subst h
        refine ⟨(1 : Ra) ⊗ₜ[R] ⟨yR, Ideal.subset_span (by simp)⟩, ?_⟩
        simp [piMap_tmul, y0]
    · exact ⟨0, by simp⟩
    · rintro v1 v2 _ _ ⟨a1, ha1⟩ ⟨a2, ha2⟩
      exact ⟨a1 + a2, by simp [map_add, ha1, ha2]⟩
    · rintro r v _ ⟨a, ha⟩
      exact ⟨r • a, by simp [map_smul, ha]⟩
  rintro ⟨u, hu⟩
  obtain ⟨a, ha⟩ := hmem u hu
  exact ⟨a, Subtype.ext ha⟩

private lemma tmul_eq_one_tmul (u : Ra ⊗[R] M) : ∃ m : M, u = (1 : Ra) ⊗ₜ[R] m := by
  refine TensorProduct.induction_on u ?_ ?_ ?_
  · exact ⟨0, by simp⟩
  · intro r m
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
    refine ⟨s • m, ?_⟩
    rw [← TensorProduct.smul_tmul]
    have hs : s • (1 : Ra) = Ideal.Quotient.mk It s := by
      change Ideal.Quotient.mk It (s * 1) = Ideal.Quotient.mk It s
      rw [mul_one]
    rw [hs]
  · rintro _ _ ⟨m1, rfl⟩ ⟨m2, rfl⟩
    exact ⟨m1 + m2, (TensorProduct.tmul_add (1 : Ra) m1 m2).symm⟩

private lemma x0_ann_ker_piMap (u : LinearMap.ker piMap) : x0 • u = 0 := by
  apply Subtype.ext
  obtain ⟨m, hm⟩ := tmul_eq_one_tmul u.1
  have hpi : piMap ((1 : Ra) ⊗ₜ[R] m) = 0 := by
    rw [← hm]
    exact u.2
  have hmk : Ideal.Quotient.mk It m.1 = 0 := by
    have := congr_arg Subtype.val hpi
    simpa [piMap_tmul] using this
  rw [Ideal.Quotient.eq_zero_iff_mem, It_eq, Ideal.mem_span_singleton] at hmk
  obtain ⟨s, hs⟩ := hmk
  let m' : M := ⟨s * xR, I.mul_mem_left s (Ideal.subset_span (by simp))⟩
  have hxm : xR • m = tR • m' := by
    apply Subtype.ext
    change xR * m.1 = tR * (s * xR)
    rw [hs]
    ring
  change x0 • u.1 = 0
  rw [hm]
  have h1 : x0 • ((1 : Ra) ⊗ₜ[R] m) = (1 : Ra) ⊗ₜ[R] (xR • m) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.smul_tmul]
    have hx : xR • (1 : Ra) = x0 := by
      change Ideal.Quotient.mk It (xR * 1) = x0
      rw [mul_one]
      rfl
    rw [hx]
  rw [h1, hxm, ← TensorProduct.smul_tmul]
  have ht0 : tR • (1 : Ra) = 0 := by
    change Ideal.Quotient.mk It (tR * 1) = 0
    rw [mul_one, Ideal.Quotient.eq_zero_iff_mem, It_eq]
    exact Ideal.subset_span (Set.mem_singleton tR)
  rw [ht0, TensorProduct.zero_tmul]

private lemma ext1_Ra_M_ne_zero :
    ∃ δ : Ext (ModuleCat.of Ra (Ra ⊗[R] M)) (ModuleCat.of Ra Ra) 1, δ ≠ 0 := by
  obtain ⟨γ, hγ⟩ := ext1_J_Ra_ne_zero
  have : IsDomain Ra := isDomain_Ra
  have hx0_reg : Function.Injective (fun u : Ra => x0 • u) := by
    intro a b hab
    exact mul_left_cancel₀ x0_ne_zero (by simpa [smul_eq_mul] using hab)
  exact ext1_pullback_ne_zero piMap piMap_surjective x0 x0_ann_ker_piMap hx0_reg γ hγ

end Counterexample

end Mo320728Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_320728.main) := by
  intro h
  have : Algebra.Smooth Mo320728Proof.A Mo320728Proof.R := {
    formallySmooth := inferInstance
    finitePresentation := inferInstance
  }
  have : Module.Finite Mo320728Proof.R Mo320728Proof.M :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian Mo320728Proof.I)
  have : Module.Flat Mo320728Proof.A Mo320728Proof.M :=
    Mo320728Proof.flat_ideal_of_bezout_domain
      (MvPolynomial.C_injective (Fin 2) Mo320728Proof.A) Mo320728Proof.I
  obtain ⟨e⟩ := h ℂ Mo320728Proof.R (0 : ℂ) Mo320728Proof.M
  obtain ⟨δ, hδ⟩ := Mo320728Proof.ext1_Ra_M_ne_zero
  have hlhs : Subsingleton
      (Mo320728Proof.Ra ⊗[Mo320728Proof.R]
        Ext (ModuleCat.of Mo320728Proof.R Mo320728Proof.M)
          (ModuleCat.of Mo320728Proof.R Mo320728Proof.R) 1) :=
    Mo320728Proof.tensor_subsingleton_of_subsingleton Mo320728Proof.ext1_M_R_subsingleton
  have heq : e.symm δ = e.symm 0 := @Subsingleton.elim _ hlhs _ _
  exact hδ (e.symm.injective heq)
