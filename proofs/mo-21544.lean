import OMAStatements.S_mo_21544

-- Problem: A square matrix is congruent to its transpose (MathOverflow 21544)
-- Upstream: statements/mo-21544.lean (declaration OMA.S_mo_21544.main)
-- Credit: @shanyao114

namespace MO21544_A

section Helpers

private def bilinRestrict {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (B : V →ₗ[F] V →ₗ[F] F) (W : Submodule F V) : W →ₗ[F] W →ₗ[F] F :=
  LinearMap.mk₂ F (fun u v : W => B u.1 v.1)
    (fun u₁ u₂ v => by simp) (fun c u v => by simp)
    (fun u v₁ v₂ => by simp) (fun c u v => by simp)

private def IsCongTranspose {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (B : V →ₗ[F] V →ₗ[F] F) : Prop :=
  ∃ f : V ≃ₗ[F] V, ∀ u v : V, B (f u) (f v) = B v u

private lemma surjective_dual_of_ker_flip_eq_bot
    {F X Y : Type} [Field F]
    [AddCommGroup X] [Module F X]
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    (L : X →ₗ[F] Y →ₗ[F] F)
    (hker : ∀ y : Y, (∀ x : X, L x y = 0) → y = 0) :
    Function.Surjective L := by
  by_contra hns
  have hlt : LinearMap.range L < ⊤ := by
    refine lt_of_le_of_ne le_top ?_
    intro htop
    apply hns
    intro φ
    have hmem : φ ∈ LinearMap.range L := by rw [htop]; trivial
    exact hmem
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range L)
  have hCne : C ≠ ⊥ := by
    intro hbot
    have : LinearMap.range L = ⊤ := by
      simpa [hbot] using hC.sup_eq_top
    exact hlt.ne this
  obtain ⟨g₀, hg₀C, hg₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hCne
  let eC := Submodule.prodEquivOfIsCompl (LinearMap.range L) C hC
  obtain ⟨ψ, hψ⟩ : ∃ ψ : C →ₗ[F] F, ψ ⟨g₀, hg₀C⟩ ≠ 0 := by
    let bC := Module.Basis.ofVectorSpace F C
    have hne : (⟨g₀, hg₀C⟩ : C) ≠ 0 := fun h => hg₀ne (congrArg Subtype.val h)
    have hex : ∃ i, bC.repr ⟨g₀, hg₀C⟩ i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      apply bC.repr.injective
      ext i
      simpa using hall i
    obtain ⟨i, hi⟩ := hex
    exact ⟨(Finsupp.lapply i).comp bC.repr.toLinearMap, hi⟩
  let Φ : (Y →ₗ[F] F) →ₗ[F] F :=
    (ψ.comp (LinearMap.snd F (LinearMap.range L) C)).comp eC.symm.toLinearMap
  have hΦR : ∀ x : X, Φ (L x) = 0 := by
    intro x
    have heq : eC (⟨L x, ⟨x, rfl⟩⟩, (0 : C)) = L x := by
      change (⟨L x, ⟨x, rfl⟩⟩ : LinearMap.range L).1 + (0 : C).1 = L x
      simp
    have hsymm : eC.symm (L x) = (⟨L x, ⟨x, rfl⟩⟩, 0) := by
      apply eC.injective
      simp [heq]
    simp [Φ, hsymm]
  have hΦg₀ : Φ g₀ ≠ 0 := by
    have heq : eC ((0 : LinearMap.range L), ⟨g₀, hg₀C⟩) = g₀ := by
      change (0 : LinearMap.range L).1 + (⟨g₀, hg₀C⟩ : C).1 = g₀
      simp
    have hsymm : eC.symm g₀ = (0, ⟨g₀, hg₀C⟩) := by
      apply eC.injective
      simp [heq]
    simpa [Φ, hsymm] using hψ
  let eY : Module.Basis (Fin (Module.finrank F Y)) F Y := Module.finBasis F Y
  let δ : Fin (Module.finrank F Y) → (Y →ₗ[F] F) :=
    fun i => (LinearMap.proj i).comp eY.equivFun.toLinearMap
  let y : Y := ∑ i, Φ (δ i) • eY i
  have hΦeq : ∀ φ : Y →ₗ[F] F, φ y = Φ φ := by
    intro φ
    have hφdecomp : φ = ∑ i, φ (eY i) • δ i := by
      ext v
      have hv : v = ∑ i, eY.equivFun v i • eY i := by
        simp [eY.equivFun_apply]
      conv_lhs => rw [hv]
      simp only [map_sum, map_smul, smul_eq_mul, LinearMap.sum_apply, LinearMap.smul_apply,
        δ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.proj_apply, mul_comm]
    calc
      φ y = ∑ i, Φ (δ i) * φ (eY i) := by
        simp [y, map_sum, map_smul, smul_eq_mul]
      _ = ∑ i, φ (eY i) * Φ (δ i) := by
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = Φ (∑ i, φ (eY i) • δ i) := by
        simp [map_sum, map_smul, smul_eq_mul]
      _ = Φ φ := by rw [← hφdecomp]
  have hy0 : y = 0 := hker y (fun x => by rw [hΦeq, hΦR x])
  apply hΦg₀
  rw [← hΦeq g₀, hy0, map_zero]

private structure NilpSplit {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (B : V →ₗ[F] V →ₗ[F] F) where
  r : ℕ
  hr : 1 ≤ r
  U : Submodule F V
  W : Submodule F V
  hUW : IsCompl U W
  u : Module.Basis (Fin r) F U
  hu : ∀ i j : Fin r, B (u i).1 (u j).1 = if i.val = j.val + 1 then 1 else 0
  horthL : ∀ x ∈ U, ∀ w ∈ W, B x w = 0
  horthR : ∀ w ∈ W, ∀ x ∈ U, B w x = 0

private lemma isCongTranspose_of_nilpSplit {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (B : V →ₗ[F] V →ₗ[F] F) (s : NilpSplit B)
    (hW : IsCongTranspose (bilinRestrict B s.W)) :
    IsCongTranspose B := by
  obtain ⟨fW, hfW⟩ := hW
  let revEquiv : Fin s.r ≃ Fin s.r :=
    ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  let fU : s.U ≃ₗ[F] s.U := s.u.equiv s.u revEquiv
  have hfU_basis : ∀ i j : Fin s.r, B (fU (s.u i)).1 (fU (s.u j)).1 = B (s.u j).1 (s.u i).1 := by
    intro i j
    have h1 : fU (s.u i) = s.u (Fin.rev i) := by simp [fU, revEquiv]
    have h2 : fU (s.u j) = s.u (Fin.rev j) := by simp [fU, revEquiv]
    rw [h1, h2, s.hu, s.hu]
    have hiff : (Fin.rev i).val = (Fin.rev j).val + 1 ↔ j.val = i.val + 1 := by
      simp only [Fin.val_rev]
      omega
    simp only [hiff]
  have hfU : ∀ x y : s.U, B (fU x).1 (fU y).1 = B y.1 x.1 := by
    intro x y
    have hx : x = ∑ i, s.u.repr x i • s.u i := (s.u.sum_repr x).symm
    have hy : y = ∑ j, s.u.repr y j • s.u j := (s.u.sum_repr y).symm
    conv_lhs => rw [hx, hy]
    conv_rhs => rw [hx, hy]
    simp only [map_sum, map_smul, AddSubmonoidClass.coe_finsetSum,
      SetLike.val_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hfU_basis j i]
    ring
  let e := Submodule.prodEquivOfIsCompl s.U s.W s.hUW
  let f : V ≃ₗ[F] V := e.symm.trans ((fU.prodCongr fW).trans e)
  refine ⟨f, fun x y => ?_⟩
  obtain ⟨⟨u₁, w₁⟩, rfl⟩ := e.surjective x
  obtain ⟨⟨u₂, w₂⟩, rfl⟩ := e.surjective y
  have hfx : f (e (u₁, w₁)) = (fU u₁).1 + (fW w₁).1 := by
    simp [f]; rfl
  have hfy : f (e (u₂, w₂)) = (fU u₂).1 + (fW w₂).1 := by
    simp [f]; rfl
  have hex : e (u₁, w₁) = u₁.1 + w₁.1 := rfl
  have hey : e (u₂, w₂) = u₂.1 + w₂.1 := rfl
  have hW12 : B (fW w₁).1 (fW w₂).1 = B w₂.1 w₁.1 := hfW w₁ w₂
  rw [hfx, hfy, hex, hey]
  simp only [map_add, LinearMap.add_apply]
  rw [s.horthL (fU u₁).1 (fU u₁).2 (fW w₂).1 (fW w₂).2,
      s.horthR (fW w₁).1 (fW w₁).2 (fU u₂).1 (fU u₂).2,
      s.horthL u₂.1 u₂.2 w₁.1 w₁.2,
      s.horthR w₂.1 w₂.2 u₁.1 u₁.2,
      hfU u₁ u₂, hW12]

private structure CanonFrame {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (B : V →ₗ[F] V →ₗ[F] F) (d : ℕ) where
  k : Module.Basis (Fin d) F (LinearMap.ker B)
  y : Fin d → V
  Z : Submodule F V
  hyk : ∀ i j : Fin d, B (y i) (k j).1 = if i = j then 1 else 0
  hyy : ∀ i j : Fin d, B (y i) (y j) = 0
  hyZ : ∀ i : Fin d, ∀ z ∈ Z, B (y i) z = 0
  hZk : ∀ z ∈ Z, ∀ j : Fin d, B z (k j).1 = 0
  hspan : ∀ v : V, ∃ (a c : Fin d → F) (z : Z),
    v = (∑ i, a i • (k i).1) + (∑ i, c i • y i) + z.1

private lemma CanonFrame.unique {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {B : V →ₗ[F] V →ₗ[F] F} {d : ℕ} (f : CanonFrame B d)
    {a c : Fin d → F} {z : f.Z}
    (h : (∑ i, a i • (f.k i).1) + (∑ i, c i • f.y i) + z.1 = 0) :
    a = 0 ∧ c = 0 ∧ z = 0 := by
  have hc : c = 0 := by
    funext j
    have h0 : B ((∑ i, a i • (f.k i).1) + (∑ i, c i • f.y i) + z.1) (f.k j).1 = 0 := by
      rw [h, map_zero, LinearMap.zero_apply]
    simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul] at h0
    have hZ : B z.1 (f.k j).1 = 0 := f.hZk z.1 z.2 j
    simp [f.hyk, hZ] at h0
    exact h0
  subst hc
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at h
  have ha : a = 0 := by
    funext j
    have h0 : B (f.y j) ((∑ i, a i • (f.k i).1) + z.1) = 0 := by
      rw [h, map_zero]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, f.hyk, f.hyZ j z.1 z.2, add_zero] at h0
    simpa using h0
  subst ha
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add] at h
  exact ⟨rfl, rfl, Subtype.ext h⟩

private noncomputable def CanonFrame.equiv {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {B : V →ₗ[F] V →ₗ[F] F} {d : ℕ} (f : CanonFrame B d) :
    ((Fin d → F) × (Fin d → F) × f.Z) ≃ₗ[F] V :=
  LinearEquiv.ofBijective
    { toFun := fun p => (∑ i, p.1 i • (f.k i).1) + (∑ i, p.2.1 i • f.y i) + p.2.2.1
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib,
          Submodule.coe_add]
        abel
      map_smul' := fun r p => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul,
          ← Finset.smul_sum, SetLike.val_smul, smul_add, RingHom.id_apply] }
    ⟨by
      intro p q hpq
      have hsub :
          (∑ i, (p.1 - q.1) i • (f.k i).1) + (∑ i, (p.2.1 - q.2.1) i • f.y i) +
            (p.2.2 - q.2.2).1 = 0 := by
        simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Submodule.coe_sub]
        have h' : ((∑ i, p.1 i • (f.k i).1) + (∑ i, p.2.1 i • f.y i) + p.2.2.1) -
            ((∑ i, q.1 i • (f.k i).1) + (∑ i, q.2.1 i • f.y i) + q.2.2.1) = 0 :=
          sub_eq_zero.mpr hpq
        rw [← h']
        abel
      obtain ⟨h1, h2, h3⟩ := f.unique hsub
      exact Prod.ext (sub_eq_zero.mp h1) (Prod.ext (sub_eq_zero.mp h2) (sub_eq_zero.mp h3)),
    by
      intro v
      obtain ⟨a, c, z, hv⟩ := f.hspan v
      exact ⟨(a, c, z), hv.symm⟩⟩

private lemma CanonFrame.disjoint_ker_Z {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {B : V →ₗ[F] V →ₗ[F] F} {d : ℕ} (f : CanonFrame B d) :
    Disjoint (LinearMap.ker B) f.Z := by
  rw [Submodule.disjoint_def]
  intro x hxK hxZ
  let a := f.k.repr ⟨x, hxK⟩
  have hsum : ∑ i, a i • (f.k i).1 = x := by
    calc
      ∑ i, a i • (f.k i).1 = (∑ i, a i • f.k i : LinearMap.ker B).1 := by
        simp [AddSubmonoidClass.coe_finsetSum]
      _ = x := congrArg Subtype.val (f.k.sum_repr ⟨x, hxK⟩)
  have h0 : (∑ i, a i • (f.k i).1) + (∑ i : Fin d, (0 : F) • f.y i) + (-⟨x, hxZ⟩ : f.Z).1 = 0 := by
    simp [hsum]
  obtain ⟨_, _, hz⟩ := f.unique h0
  have hneg : -x = 0 := congrArg Subtype.val hz
  exact neg_eq_zero.mp hneg

private lemma CanonFrame.finrank_Z_lt {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {B : V →ₗ[F] V →ₗ[F] F} {d : ℕ} (hd : 1 ≤ d) (f : CanonFrame B d) :
    Module.finrank F f.Z < Module.finrank F V := by
  have hcard : Module.finrank F ((Fin d → F) × (Fin d → F) × f.Z) = Module.finrank F V :=
    f.equiv.finrank_eq
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi,
    Fintype.card_fin] at hcard
  omega

private noncomputable def CanonFrame.ofPairs {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (B : V →ₗ[F] V →ₗ[F] F) {d : ℕ}
    (k : Module.Basis (Fin d) F (LinearMap.ker B))
    (y₀ : Fin d → V)
    (hy₀k : ∀ i j : Fin d, B (y₀ i) (k j).1 = if i = j then 1 else 0) :
    CanonFrame B d := by
  let P : V →ₗ[F] V :=
    LinearMap.id - ∑ i : Fin d, (B (y₀ i)).smulRight (k i).1
  have hP_apply : ∀ v, P v = v - ∑ i, B (y₀ i) v • (k i).1 := fun v => by
    simp [P]
  have hBP_left : ∀ v x, B (P v) x = B v x := by
    intro v x
    rw [hP_apply, map_sub, map_sum]
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul]
    simp
  have hByP : ∀ i v, B (y₀ i) (P v) = 0 := by
    intro i v
    rw [hP_apply, map_sub, map_sum]
    simp only [map_smul, smul_eq_mul, hy₀k]
    simp
  let Z : Submodule F V :=
    { carrier := { z | (∀ j : Fin d, B z (k j).1 = 0) ∧ (∀ i : Fin d, B (y₀ i) z = 0) }
      add_mem' := fun {z₁ z₂} h₁ h₂ =>
        ⟨fun j => by simp [h₁.1 j, h₂.1 j], fun i => by simp [h₁.2 i, h₂.2 i]⟩
      zero_mem' := ⟨fun j => by simp, fun i => by simp⟩
      smul_mem' := fun c {z} hz =>
        ⟨fun j => by simp [hz.1 j], fun i => by simp [hz.2 i]⟩ }
  refine
    { k := k
      y := fun i => P (y₀ i)
      Z := Z
      hyk := fun i j => by rw [hBP_left, hy₀k]
      hyy := fun i j => by rw [hBP_left, hByP]
      hyZ := fun i z hz => by rw [hBP_left]; exact hz.2 i
      hZk := fun z hz j => hz.1 j
      hspan := ?_ }
  intro v
  let c : Fin d → F := fun i => B v (k i).1
  let u : V := v - ∑ i, c i • P (y₀ i)
  let a : Fin d → F := fun i => B (y₀ i) u
  have hPuZ : P u ∈ Z := by
    refine ⟨fun j => ?_, fun i => hByP i u⟩
    rw [hBP_left]
    simp only [u, map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, hBP_left, hy₀k]
    simp [c]
  refine ⟨a, c, ⟨P u, hPuZ⟩, ?_⟩
  change v = (∑ i, a i • (k i).1) + (∑ i, c i • P (y₀ i)) + P u
  rw [hP_apply]
  simp only [u, a]
  abel

private lemma CanonFrame.rezero {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (B : V →ₗ[F] V →ₗ[F] F) {d : ℕ}
    (k : Module.Basis (Fin d) F (LinearMap.ker B))
    (y_new : Fin d → V)
    (Z_old : Submodule F V)
    (hyk : ∀ i j : Fin d, B (y_new i) (k j).1 = if i = j then 1 else 0)
    (hZk : ∀ z ∈ Z_old, ∀ j : Fin d, B z (k j).1 = 0)
    (hdisj : Disjoint (LinearMap.ker B) Z_old)
    (hspan : ∀ v : V, ∃ (a c : Fin d → F) (z : Z_old),
      v = (∑ i, a i • (k i).1) + (∑ i, c i • y_new i) + z.1) :
    ∃ (f' : CanonFrame B d) (eZ : Z_old ≃ₗ[F] f'.Z),
      f'.k = k ∧
      (∀ z : Z_old, ∀ j : Fin d, B (eZ z).1 (f'.y j) = B z.1 (y_new j)) ∧
      (∀ z₁ z₂ : Z_old, B (eZ z₁).1 (eZ z₂).1 = B z₁.1 z₂.1) := by
  let f' : CanonFrame B d := CanonFrame.ofPairs B k y_new hyk
  let P : V →ₗ[F] V :=
    LinearMap.id - ∑ i : Fin d, (B (y_new i)).smulRight (k i).1
  have hP_apply : ∀ v, P v = v - ∑ i, B (y_new i) v • (k i).1 := fun v => by
    simp [P]
  have hfy : ∀ j, f'.y j = P (y_new j) := fun j => by
    simp [f', CanonFrame.ofPairs, P]
  have hBP_left : ∀ v x, B (P v) x = B v x := by
    intro v x
    rw [hP_apply, map_sub, map_sum]
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul]
    simp
  have hByP : ∀ i v, B (y_new i) (P v) = 0 := by
    intro i v
    rw [hP_apply, map_sub, map_sum]
    simp only [map_smul, smul_eq_mul, hyk]
    simp
  have hP_mem : ∀ z : Z_old, P z.1 ∈ f'.Z := by
    intro z
    exact ⟨fun j => by rw [hBP_left]; exact hZk z.1 z.2 j, fun i => hByP i z.1⟩
  have hP_ker : ∀ i : Fin d, P (k i).1 = 0 := by
    intro i
    rw [hP_apply]
    simp [hyk]
  have hP_Z_right : ∀ z : Z_old, ∀ v : V, B (P z.1) (P v) = B z.1 v := by
    intro z v
    rw [hBP_left, hP_apply, map_sub, map_sum]
    simp only [map_smul, smul_eq_mul, hZk z.1 z.2]
    simp
  let toZ : Z_old →ₗ[F] f'.Z :=
    (P.comp Z_old.subtype).codRestrict f'.Z (fun z => hP_mem z)
  have hbij : Function.Bijective toZ := by
    constructor
    · intro z₁ z₂ h12
      have hsub : P (z₁ - z₂).1 = 0 := by
        have h' : P z₁.1 = P z₂.1 := congrArg Subtype.val h12
        rw [Submodule.coe_sub, map_sub, h', sub_self]
      have hmemK : (z₁ - z₂).1 ∈ LinearMap.ker B := by
        have heq : (z₁ - z₂).1 = ∑ i, B (y_new i) (z₁ - z₂).1 • (k i).1 := by
          rw [hP_apply] at hsub
          exact sub_eq_zero.mp hsub
        rw [heq]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (k i).2
      have h0 : (z₁ - z₂).1 = 0 :=
        (Submodule.disjoint_def.mp hdisj) (z₁ - z₂).1 hmemK (z₁ - z₂).2
      exact sub_eq_zero.mp (Subtype.ext h0)
    · intro z'
      obtain ⟨a, c, z₀, hv⟩ := hspan z'.1
      have hc : c = 0 := by
        funext j
        have h0 : B z'.1 (k j).1 = 0 := f'.hZk z'.1 z'.2 j
        rw [hv] at h0
        simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
          LinearMap.smul_apply, smul_eq_mul] at h0
        simp [hyk, hZk z₀.1 z₀.2 j] at h0
        exact h0
      subst hc
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at hv
      have hPz' : P z'.1 = z'.1 := by
        rw [hP_apply]
        have hy0 : ∀ i, B (y_new i) z'.1 = 0 := fun i => by
          have := f'.hyZ i z'.1 z'.2
          rw [hfy, hBP_left] at this
          exact this
        simp [hy0]
      refine ⟨z₀, Subtype.ext ?_⟩
      change P z₀.1 = z'.1
      rw [← hPz', hv, map_add, map_sum]
      simp [map_smul, hP_ker]
  let eZ : Z_old ≃ₗ[F] f'.Z := LinearEquiv.ofBijective toZ hbij
  refine ⟨f', eZ, rfl, fun z j => ?_, fun z₁ z₂ => ?_⟩
  · change B (P z.1) (P (y_new j)) = B z.1 (y_new j)
    exact hP_Z_right z (y_new j)
  · change B (P z₁.1) (P z₂.1) = B z₁.1 z₂.1
    exact hP_Z_right z₁ z₂.1

private lemma exists_nilpSplit_case2ab {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (B : V →ₗ[F] V →ₗ[F] F) {d : ℕ} (hd : 1 ≤ d)
    (f : CanonFrame B d)
    (hnondeg : LinearMap.ker (bilinRestrict B f.Z) = ⊥) :
    Nonempty (NilpSplit B) := by
  let L : f.Z →ₗ[F] f.Z →ₗ[F] F := (bilinRestrict B f.Z).flip
  have hsurj : Function.Surjective L := by
    apply surjective_dual_of_ker_flip_eq_bot L
    intro z hz
    have hmem : z ∈ LinearMap.ker (bilinRestrict B f.Z) := by
      rw [LinearMap.mem_ker]
      ext w
      exact hz w
    rw [hnondeg] at hmem
    exact hmem
  have hex : ∀ j : Fin d, ∃ z : f.Z, ∀ w : f.Z, B w.1 z.1 = -B w.1 (f.y j) := by
    intro j
    let φ : f.Z →ₗ[F] F :=
      { toFun := fun w => -B w.1 (f.y j)
        map_add' := fun w₁ w₂ => by simp [add_comm]
        map_smul' := fun c w => by simp }
    obtain ⟨z, hz⟩ := hsurj φ
    refine ⟨z, fun w => ?_⟩
    have := LinearMap.congr_fun hz w
    exact this
  choose z_shift hz_shift using hex
  let y_new : Fin d → V := fun j => f.y j + (z_shift j).1
  have hyk : ∀ i j, B (y_new i) (f.k j).1 = if i = j then 1 else 0 := fun i j => by
    simp [y_new, f.hyk, f.hZk _ (z_shift i).2 j]
  have hspan_new : ∀ v : V, ∃ (a c : Fin d → F) (z : f.Z),
      v = (∑ i, a i • (f.k i).1) + (∑ i, c i • y_new i) + z.1 := by
    intro v
    obtain ⟨a, c, z, hv⟩ := f.hspan v
    refine ⟨a, c, z - ∑ i, c i • z_shift i, ?_⟩
    rw [hv]
    simp only [y_new, smul_add, Finset.sum_add_distrib, Submodule.coe_sub,
      AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
    abel
  obtain ⟨f', eZ, hk', hBy', _⟩ :=
    CanonFrame.rezero B f.k y_new f.Z hyk f.hZk f.disjoint_ker_Z hspan_new
  have hZ_orth_y : ∀ z : f'.Z, ∀ j : Fin d, B z.1 (f'.y j) = 0 := by
    intro z j
    obtain ⟨z₀, rfl⟩ := eZ.surjective z
    rw [hBy' z₀ j]
    simp [y_new, hz_shift j z₀]
  let p0 : Fin d := ⟨0, by omega⟩
  let U_prod : Submodule F ((Fin d → F) × (Fin d → F) × f'.Z) :=
    { carrier := { p | (∀ i ≠ p0, p.1 i = 0) ∧ (∀ i ≠ p0, p.2.1 i = 0) ∧ p.2.2 = 0 }
      add_mem' := fun {p q} hp hq =>
        ⟨fun i hi => by simp [hp.1 i hi, hq.1 i hi],
         fun i hi => by simp [hp.2.1 i hi, hq.2.1 i hi],
         by simp [hp.2.2, hq.2.2]⟩
      zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩
      smul_mem' := fun c {p} hp =>
        ⟨fun i hi => by simp [hp.1 i hi],
         fun i hi => by simp [hp.2.1 i hi],
         by simp [hp.2.2]⟩ }
  let W_prod : Submodule F ((Fin d → F) × (Fin d → F) × f'.Z) :=
    { carrier := { p | p.1 p0 = 0 ∧ p.2.1 p0 = 0 }
      add_mem' := fun {p q} hp hq => ⟨by simp [hp.1, hq.1], by simp [hp.2, hq.2]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun c {p} hp => ⟨by simp [hp.1], by simp [hp.2]⟩ }
  have hUW_prod : IsCompl U_prod W_prod := by
    rw [isCompl_iff]
    constructor
    · rw [Submodule.disjoint_def]
      intro p hpU hpW
      apply Prod.ext
      · funext i
        by_cases hi : i = p0
        · subst hi; exact hpW.1
        · exact hpU.1 i hi
      · apply Prod.ext
        · funext i
          by_cases hi : i = p0
          · subst hi; exact hpW.2
          · exact hpU.2.1 i hi
        · exact hpU.2.2
    · rw [codisjoint_iff, eq_top_iff]
      intro p _
      let pU : (Fin d → F) × (Fin d → F) × f'.Z := (Pi.single p0 (p.1 p0), Pi.single p0 (p.2.1 p0), 0)
      let pW : (Fin d → F) × (Fin d → F) × f'.Z :=
        (Function.update p.1 p0 0, Function.update p.2.1 p0 0, p.2.2)
      have hpU : pU ∈ U_prod :=
        ⟨fun i hi => Pi.single_eq_of_ne hi _,
         fun i hi => Pi.single_eq_of_ne hi _, rfl⟩
      have hpW : pW ∈ W_prod := ⟨Function.update_self p0 0 p.1, Function.update_self p0 0 p.2.1⟩
      have hsum : pU + pW = p := by
        apply Prod.ext
        · funext i
          by_cases hi : i = p0
          · subst hi; simp [pU, pW]
          · simp [pU, pW, Pi.single_eq_of_ne hi, Function.update_of_ne hi]
        · apply Prod.ext
          · funext i
            by_cases hi : i = p0
            · subst hi; simp [pU, pW]
            · simp [pU, pW, Pi.single_eq_of_ne hi, Function.update_of_ne hi]
          · simp [pU, pW]
      rw [← hsum]
      exact Submodule.add_mem_sup hpU hpW
  let U : Submodule F V := U_prod.map f'.equiv.toLinearMap
  let W : Submodule F V := W_prod.map f'.equiv.toLinearMap
  have hUW : IsCompl U W := by
    rw [isCompl_iff]
    constructor
    · rw [Submodule.disjoint_def]
      intro v hvU hvW
      obtain ⟨p, hpU, rfl⟩ := hvU
      obtain ⟨q, hqW, hqp⟩ := hvW
      have hpq : q = p := f'.equiv.injective hqp
      subst hpq
      have h0 : q = 0 := Submodule.disjoint_def.mp hUW_prod.disjoint q hpU hqW
      simp [h0]
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      obtain ⟨p, rfl⟩ := f'.equiv.surjective v
      have hmem : p ∈ U_prod ⊔ W_prod := by rw [hUW_prod.sup_eq_top]; trivial
      obtain ⟨pU, hpU, pW, hpW, rfl⟩ := Submodule.mem_sup.mp hmem
      rw [map_add]
      exact Submodule.add_mem_sup ⟨pU, hpU, rfl⟩ ⟨pW, hpW, rfl⟩
  let eU_prod : (Fin 2 → F) ≃ₗ[F] U_prod :=
    { toFun := fun v =>
        ⟨(Pi.single p0 (v 0), Pi.single p0 (v 1), 0),
          ⟨fun i hi => Pi.single_eq_of_ne hi _,
           fun i hi => Pi.single_eq_of_ne hi _, rfl⟩⟩
      invFun := fun p i => if i = 0 then p.1.1 p0 else p.1.2.1 p0
      map_add' := fun v w => by
        apply Subtype.ext
        apply Prod.ext
        · funext i; by_cases hi : i = p0 <;> simp [hi, Pi.single_eq_of_ne]
        · apply Prod.ext
          · funext i; by_cases hi : i = p0 <;> simp [hi, Pi.single_eq_of_ne]
          · simp
      map_smul' := fun c v => by
        apply Subtype.ext
        apply Prod.ext
        · funext i; by_cases hi : i = p0 <;> simp [hi, Pi.single_eq_of_ne]
        · apply Prod.ext
          · funext i; by_cases hi : i = p0 <;> simp [hi, Pi.single_eq_of_ne]
          · simp
      left_inv := fun v => by
        funext i
        fin_cases i <;> simp
      right_inv := fun p => by
        apply Subtype.ext
        apply Prod.ext
        · funext i
          by_cases hi : i = p0
          · subst hi; simp
          · simp [Pi.single_eq_of_ne hi, p.2.1 i hi]
        · apply Prod.ext
          · funext i
            by_cases hi : i = p0
            · subst hi; simp
            · simp [Pi.single_eq_of_ne hi, p.2.2.1 i hi]
          · exact p.2.2.2.symm }
  let eU_map : U_prod ≃ₗ[F] U := f'.equiv.submoduleMap U_prod
  let u : Module.Basis (Fin 2) F U := (Pi.basisFun F (Fin 2)).map (eU_prod.trans eU_map)
  have hu0 : (u 0).1 = (f'.k p0).1 := by
    let v0 : Fin 2 → F := Pi.single 0 1
    have h1 : (u 0).1 = f'.equiv (eU_prod v0).1 := by
      rw [Module.Basis.map_apply, Pi.basisFun_apply, LinearEquiv.trans_apply]
      rfl
    rw [h1]
    change (∑ i, (Pi.single p0 (v0 0) : Fin d → F) i • (f'.k i).1) +
      (∑ i, (Pi.single p0 (v0 1) : Fin d → F) i • f'.y i) + 0 = (f'.k p0).1
    have hv00 : v0 0 = 1 := by simp [v0]
    have hv01 : v0 1 = 0 := by simp [v0]
    simp [hv00, hv01, Pi.single_apply]
  have hu1 : (u 1).1 = f'.y p0 := by
    let v1 : Fin 2 → F := Pi.single 1 1
    have h1 : (u 1).1 = f'.equiv (eU_prod v1).1 := by
      rw [Module.Basis.map_apply, Pi.basisFun_apply, LinearEquiv.trans_apply]
      rfl
    rw [h1]
    change (∑ i, (Pi.single p0 (v1 0) : Fin d → F) i • (f'.k i).1) +
      (∑ i, (Pi.single p0 (v1 1) : Fin d → F) i • f'.y i) + 0 = f'.y p0
    have hv10 : v1 0 = 0 := by simp [v1]
    have hv11 : v1 1 = 1 := by simp [v1]
    simp [hv10, hv11, Pi.single_apply]
  have hker0 : ∀ x : V, B (f'.k p0).1 x = 0 := fun x => by
    have hk := LinearMap.mem_ker.mp (f'.k p0).2
    simp [hk]
  refine ⟨{
    r := 2
    hr := by omega
    U := U
    W := W
    hUW := hUW
    u := u
    hu := fun i j => by
      fin_cases i <;> fin_cases j
      · simp [hu0]
      · simp [hu0, hu1]
      · simp [hu0, hu1, f'.hyk]
      · simp [hu1, f'.hyy]
    horthL := fun x hx w hw => by
      obtain ⟨p, hpU, rfl⟩ := hx
      obtain ⟨q, hqW, rfl⟩ := hw
      have hx' : f'.equiv p = p.1 p0 • (f'.k p0).1 + p.2.1 p0 • f'.y p0 := by
        change (∑ i, p.1 i • (f'.k i).1) + (∑ i, p.2.1 i • f'.y i) + p.2.2.1 = _
        rw [Finset.sum_eq_single p0 (fun i _ hi => by simp [hpU.1 i hi]) (by simp),
            Finset.sum_eq_single p0 (fun i _ hi => by simp [hpU.2.1 i hi]) (by simp),
            hpU.2.2]
        simp
      simp only [LinearEquiv.coe_coe]
      rw [hx']
      change B (p.1 p0 • (f'.k p0).1 + p.2.1 p0 • f'.y p0)
        ((∑ i, q.1 i • (f'.k i).1) + (∑ i, q.2.1 i • f'.y i) + q.2.2.1) = 0
      simp only [map_add, map_smul, map_sum, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, hker0, f'.hyk, f'.hyy, f'.hyZ p0 q.2.2.1 q.2.2.2]
      simp [hqW.1]
    horthR := fun w hw x hx => by
      obtain ⟨p, hpU, rfl⟩ := hx
      obtain ⟨q, hqW, rfl⟩ := hw
      have hx' : f'.equiv p = p.1 p0 • (f'.k p0).1 + p.2.1 p0 • f'.y p0 := by
        change (∑ i, p.1 i • (f'.k i).1) + (∑ i, p.2.1 i • f'.y i) + p.2.2.1 = _
        rw [Finset.sum_eq_single p0 (fun i _ hi => by simp [hpU.1 i hi]) (by simp),
            Finset.sum_eq_single p0 (fun i _ hi => by simp [hpU.2.1 i hi]) (by simp),
            hpU.2.2]
        simp
      simp only [LinearEquiv.coe_coe]
      rw [hx']
      change B ((∑ i, q.1 i • (f'.k i).1) + (∑ i, q.2.1 i • f'.y i) + q.2.2.1)
        (p.1 p0 • (f'.k p0).1 + p.2.1 p0 • f'.y p0) = 0
      have hkq : ∀ i x, B (f'.k i).1 x = 0 := fun i x => by
        have hk := LinearMap.mem_ker.mp (f'.k i).2
        simp [hk]
      simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul, hkq, f'.hyk, f'.hyy, f'.hZk q.2.2.1 q.2.2.2,
        hZ_orth_y q.2.2]
      simp [hqW.2]
  }⟩

set_option maxHeartbeats 1200000 in
private lemma exists_nilpSplit_case2c {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (B : V →ₗ[F] V →ₗ[F] F) {d : ℕ} (hd : 1 ≤ d)
    (f : CanonFrame B d)
    (s : NilpSplit (bilinRestrict B f.Z)) :
    Nonempty (NilpSplit B) := by
  let u_vec : Fin s.r → V := fun a => ((s.u a).1).1
  have hu_mem : ∀ a, u_vec a ∈ f.Z := fun a => (s.u a).1.2
  -- Step C1: kill B (u_vec a) (f.y j) for a >= 1
  let y1 : Fin d → V := fun j =>
    f.y j - ∑ b : Fin s.r,
      (if h : b.val + 1 < s.r then B (u_vec ⟨b.val + 1, h⟩) (f.y j) else 0) • u_vec b
  have hy1k : ∀ i j, B (y1 i) (f.k j).1 = if i = j then 1 else 0 := fun i j => by
    simp only [y1, map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, f.hyk]
    have h0 : ∀ b, B (u_vec b) (f.k j).1 = 0 := fun b => f.hZk _ (hu_mem b) j
    simp [h0]
  have hspan1 : ∀ v : V, ∃ (a c : Fin d → F) (z : f.Z),
      v = (∑ i, a i • (f.k i).1) + (∑ i, c i • y1 i) + z.1 := by
    intro v
    obtain ⟨a, c, z, hv⟩ := f.hspan v
    let corr : f.Z := ∑ i, c i • ∑ b : Fin s.r,
      (if h : b.val + 1 < s.r then B (u_vec ⟨b.val + 1, h⟩) (f.y i) else 0) • (s.u b).1
    refine ⟨a, c, z + corr, ?_⟩
    rw [hv]
    simp only [y1, corr, smul_sub, Finset.sum_sub_distrib, Submodule.coe_add,
      AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, u_vec]
    abel
  obtain ⟨f1, eZ1, hk1, hBy1, hBZ1⟩ :=
    CanonFrame.rezero B f.k y1 f.Z hy1k f.hZk f.disjoint_ker_Z hspan1
  let U1 : Submodule F f1.Z := s.U.map eZ1.toLinearMap
  let W1 : Submodule F f1.Z := s.W.map eZ1.toLinearMap
  have hUW1 : IsCompl U1 W1 := by
    rw [isCompl_iff]
    constructor
    · rw [Submodule.disjoint_def]
      intro z hzU hzW
      obtain ⟨z₁, hz₁, rfl⟩ := hzU
      obtain ⟨z₂, hz₂, h12⟩ := hzW
      have heq : z₂ = z₁ := eZ1.injective h12
      subst heq
      have h0 : z₂ = 0 := Submodule.disjoint_def.mp s.hUW.disjoint z₂ hz₁ hz₂
      simp [h0]
    · rw [codisjoint_iff, eq_top_iff]
      intro z _
      obtain ⟨z₀, rfl⟩ := eZ1.surjective z
      have hmem : z₀ ∈ s.U ⊔ s.W := by rw [s.hUW.sup_eq_top]; trivial
      obtain ⟨x, hx, w, hw, rfl⟩ := Submodule.mem_sup.mp hmem
      rw [map_add]
      exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨w, hw, rfl⟩
  let u1 : Module.Basis (Fin s.r) F U1 := s.u.map (eZ1.submoduleMap s.U)
  have hu1_val : ∀ a, (u1 a).1 = eZ1 (s.u a).1 := fun a => rfl
  have hu1_pair : ∀ a b : Fin s.r, B (u1 a).1.1 (u1 b).1.1 = if a.val = b.val + 1 then 1 else 0 :=
    fun a b => by rw [hu1_val, hu1_val, hBZ1]; exact s.hu a b
  have hUW1_orthL : ∀ x ∈ U1, ∀ w ∈ W1, B x.1 w.1 = 0 := by
    intro x hx w hw
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    obtain ⟨w₀, hw₀, rfl⟩ := hw
    simp only [LinearEquiv.coe_coe]
    rw [hBZ1]
    exact s.horthL x₀ hx₀ w₀ hw₀
  have hUW1_orthR : ∀ w ∈ W1, ∀ x ∈ U1, B w.1 x.1 = 0 := by
    intro w hw x hx
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    obtain ⟨w₀, hw₀, rfl⟩ := hw
    simp only [LinearEquiv.coe_coe]
    rw [hBZ1]
    exact s.horthR w₀ hw₀ x₀ hx₀
  have hu1_y1_ge1 : ∀ (a : Fin s.r), 1 ≤ a.val → ∀ j : Fin d, B (u1 a).1.1 (f1.y j) = 0 := by
    intro a ha j
    rw [hu1_val, hBy1]
    simp only [y1, map_sub, map_sum, map_smul, smul_eq_mul]
    have hpair : ∀ b : Fin s.r, B (s.u a).1.1 (u_vec b) = if a.val = b.val + 1 then 1 else 0 :=
      fun b => s.hu a b
    simp only [hpair]
    let a_prev : Fin s.r := ⟨a.val - 1, by omega⟩
    have hsum : ∑ b : Fin s.r,
        (if h : b.val + 1 < s.r then B (u_vec ⟨b.val + 1, h⟩) (f.y j) else 0) *
        (if a.val = b.val + 1 then (1 : F) else 0) = B (s.u a).1.1 (f.y j) := by
      rw [Finset.sum_eq_single a_prev]
      · have hlt : a_prev.val + 1 < s.r := by simp [a_prev]; omega
        have heq : a.val = a_prev.val + 1 := by simp [a_prev]; omega
        have hfin : (⟨a_prev.val + 1, hlt⟩ : Fin s.r) = a := Fin.ext (by simp [a_prev]; omega)
        simp [hlt, heq, hfin, u_vec]
      · intro b _ hne
        have hne' : a.val ≠ b.val + 1 := by
          intro h
          apply hne
          exact Fin.ext (by simp [a_prev]; omega)
        simp [hne']
      · simp
    rw [hsum, sub_self]
  -- Step C2: row 0 of B u1 y is nonzero
  let a0 : Fin s.r := ⟨0, by have := s.hr; omega⟩
  let u0 : V := (u1 a0).1.1
  have hu0_ne_zero : ∃ j0 : Fin d, B u0 (f1.y j0) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hmemK : u0 ∈ LinearMap.ker B := by
      rw [LinearMap.mem_ker]
      ext v
      obtain ⟨a, c, z, hv⟩ := f1.hspan v
      rw [hv]
      have hzmem : z ∈ U1 ⊔ W1 := by rw [hUW1.sup_eq_top]; trivial
      obtain ⟨xU, hxU, wW, hwW, rfl⟩ := Submodule.mem_sup.mp hzmem
      have hB_U : B u0 xU.1 = 0 := by
        have hxval : xU.1 = ∑ b, u1.repr ⟨xU, hxU⟩ b • (u1 b).1.1 := by
          calc
            xU.1 = (∑ b, u1.repr ⟨xU, hxU⟩ b • u1 b : U1).1.1 :=
              (congrArg (fun t : U1 => t.1.1) (u1.sum_repr ⟨xU, hxU⟩)).symm
            _ = ∑ b, u1.repr ⟨xU, hxU⟩ b • (u1 b).1.1 := by
              simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
        rw [hxval, map_sum]
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [map_smul, smul_eq_mul, hu1_pair a0 b]
        simp [a0]
      have hB_W : B u0 wW.1 = 0 := hUW1_orthL (u1 a0).1 (u1 a0).2 wW hwW
      have hB_k : ∀ i, B u0 (f1.k i).1 = 0 := fun i => f1.hZk u0 (u1 a0).1.2 i
      simp only [map_add, map_sum, map_smul, smul_eq_mul, Submodule.coe_add,
        hB_k, hall, hB_U, hB_W]
      simp
    have hu0_zero : u0 = 0 :=
      (Submodule.disjoint_def.mp f1.disjoint_ker_Z) u0 hmemK (u1 a0).1.2
    have hne : u1 a0 ≠ 0 := u1.ne_zero a0
    apply hne
    exact Subtype.ext (Subtype.ext hu0_zero)
  obtain ⟨j0, hj0⟩ := hu0_ne_zero
  -- Step C3: permute j0 to p0 = 0, scale and shear so B u0 (f2.y p0) = 1 and B u0 (f2.y j) = 0 for j != p0
  let p0 : Fin d := ⟨0, by omega⟩
  let σ : Equiv.Perm (Fin d) := Equiv.swap p0 j0
  let k_sw : Module.Basis (Fin d) F (LinearMap.ker B) := f1.k.reindex σ
  let y_sw : Fin d → V := fun i => f1.y (σ.symm i)
  have hy_sw_k : ∀ i j, B (y_sw i) (k_sw j).1 = if i = j then 1 else 0 := fun i j => by
    simp only [y_sw, k_sw, Module.Basis.reindex_apply, f1.hyk]
    simp [σ.symm.injective.eq_iff]
  have hy_sw_y : ∀ i j, B (y_sw i) (y_sw j) = 0 := fun i j => f1.hyy _ _
  have hy_sw_Z : ∀ i, ∀ z ∈ f1.Z, B (y_sw i) z = 0 := fun i z hz => f1.hyZ _ z hz
  have hZ_k_sw : ∀ z ∈ f1.Z, ∀ j, B z (k_sw j).1 = 0 := fun z hz j => by
    simpa [k_sw] using f1.hZk z hz (σ.symm j)
  have hα : B u0 (y_sw p0) ≠ 0 := by
    have hsp : σ.symm p0 = j0 := by simp [σ]
    simpa [y_sw, hsp] using hj0
  let α : F := B u0 (y_sw p0)
  have hα' : α ≠ 0 := hα
  let β : Fin d → F := fun i => B u0 (y_sw i)
  let y2 : Fin d → V := fun i =>
    if i = p0 then α⁻¹ • y_sw p0 else y_sw i - (β i * α⁻¹) • y_sw p0
  let Φ : (Fin d → F) ≃ₗ[F] (Fin d → F) :=
    { toFun := fun a i => if i = p0 then α * a p0 else a i + β i * a p0
      invFun := fun b i => if i = p0 then α⁻¹ * b p0 else b i - β i * α⁻¹ * b p0
      map_add' := fun a₁ a₂ => by
        funext i; by_cases hi : i = p0 <;> simp [hi] <;> ring
      map_smul' := fun c a => by
        funext i; by_cases hi : i = p0 <;> simp [hi] <;> ring
      left_inv := fun a => by
        funext i
        by_cases hi : i = p0
        · subst hi; simp only [↓reduceIte]; exact inv_mul_cancel_left₀ hα' _
        · simp only [hi, ↓reduceIte]
          have : β i * α⁻¹ * (α * a p0) = β i * a p0 := by
            rw [mul_assoc, inv_mul_cancel_left₀ hα']
          rw [this]; ring
      right_inv := fun b => by
        funext i
        by_cases hi : i = p0
        · subst hi; simp only [↓reduceIte]; exact mul_inv_cancel_left₀ hα' _
        · simp only [hi, ↓reduceIte]
          ring }
  let k2 : Module.Basis (Fin d) F (LinearMap.ker B) :=
    Module.Basis.ofEquivFun (k_sw.equivFun.trans Φ.symm)
  have hk2_val : ∀ j : Fin d, (k2 j).1 =
      if j = p0 then α • (k_sw p0).1 + ∑ m ∈ Finset.univ.erase p0, β m • (k_sw m).1
      else (k_sw j).1 := by
    intro j
    have heq : k_sw.equivFun (k2 j) = Φ (Pi.single j 1) := by
      have h1 : Φ.symm (k_sw.equivFun (k2 j)) = Pi.single j 1 := by
        ext m
        have hm : k2.equivFun (k2 j) m = (k_sw.equivFun.trans Φ.symm) (k2 j) m := by
          simp [k2]
        rw [← LinearEquiv.trans_apply, ← hm, k2.equivFun_apply, k2.repr_self,
          Finsupp.single_apply, Pi.single_apply]
        simp [eq_comm]
      have h2 := congrArg Φ h1
      simpa using h2
    have hsum : (k2 j).1 = ∑ m, Φ (Pi.single j 1) m • (k_sw m).1 := by
      have h := k_sw.sum_repr (k2 j)
      have h' : k2 j = ∑ m, Φ (Pi.single j 1) m • k_sw m := by
        simpa [← k_sw.equivFun_apply, heq] using h.symm
      simpa [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using congrArg Subtype.val h'
    rw [hsum]
    by_cases hj : j = p0
    · subst hj
      simp only [↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0)]
      congr 1
      · simp [Φ]
      · refine Finset.sum_congr rfl fun m hm => ?_
        have hmp : m ≠ p0 := Finset.ne_of_mem_erase hm
        simp [Φ, hmp]
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp [Φ, hj]
      · intro m _ hmj
        by_cases hmp : m = p0
        · subst hmp; simp [Φ, Pi.single_eq_of_ne (Ne.symm hj)]
        · simp [Φ, hmp, Pi.single_eq_of_ne hmj, Pi.single_eq_of_ne (Ne.symm hj)]
      · simp
  have hy2k2 : ∀ i j, B (y2 i) (k2 j).1 = if i = j then 1 else 0 := by
    intro i j
    rw [hk2_val j]
    by_cases hi : i = p0 <;> by_cases hj : j = p0
    · subst hi; subst hj
      simp only [y2, ↓reduceIte, map_smul, map_add, map_sum, LinearMap.smul_apply, smul_eq_mul,
        hy_sw_k]
      have hsum0 : ∑ m ∈ Finset.univ.erase p0, β m * (α⁻¹ * if p0 = m then (1 : F) else 0) = 0 :=
        Finset.sum_eq_zero fun m hm => by simp [Ne.symm (Finset.ne_of_mem_erase hm)]
      rw [hsum0]
      simp [mul_inv_cancel₀ hα']
    · subst hi
      simp only [y2, hj, ↓reduceIte, map_smul, LinearMap.smul_apply, smul_eq_mul, hy_sw_k]
      simp [Ne.symm hj]
    · subst hj
      simp only [y2, hi, ↓reduceIte, map_sub, map_smul, map_add, map_sum, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, hy_sw_k]
      have hsum1 : ∑ m ∈ Finset.univ.erase p0,
          β m * ((if i = m then (1 : F) else 0) - β i * α⁻¹ * if p0 = m then 1 else 0) = β i := by
        rw [Finset.sum_eq_single i]
        · simp [Ne.symm hi]
        · intro m hm hmi
          have hpm : p0 ≠ m := Ne.symm (Finset.ne_of_mem_erase hm)
          simp [Ne.symm hmi, hpm]
        · intro hi'; exact (hi' (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)).elim
      rw [hsum1]
      have hmul : α * (0 - β i * α⁻¹ * 1) = -β i := by
        have h1 : α * (β i * α⁻¹) = β i := by
          rw [mul_comm α, mul_assoc, inv_mul_cancel₀ hα', mul_one]
        linear_combination -h1
      rw [hmul, neg_add_cancel]
    · simp only [y2, hi, hj, ↓reduceIte, map_sub, map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, hy_sw_k]
      have hpj : p0 ≠ j := Ne.symm hj
      simp [hpj]
  have hy2y2 : ∀ i j, B (y2 i) (y2 j) = 0 := by
    intro i j
    by_cases hi : i = p0 <;> by_cases hj : j = p0 <;>
      simp [y2, hi, hj, hy_sw_y]
  have hy2Z : ∀ i, ∀ z ∈ f1.Z, B (y2 i) z = 0 := by
    intro i z hz
    by_cases hi : i = p0 <;> simp [y2, hi, hy_sw_Z _ z hz]
  have hZk2 : ∀ z ∈ f1.Z, ∀ j, B z (k2 j).1 = 0 := by
    intro z hz j
    rw [hk2_val j]
    by_cases hj : j = p0
    · simp only [hj, ↓reduceIte, map_add, map_smul, map_sum, smul_eq_mul, hZ_k_sw z hz]
      simp
    · simp [hj, hZ_k_sw z hz]
  have hspan2 : ∀ v : V, ∃ (a c : Fin d → F) (z : f1.Z),
      v = (∑ i, a i • (k2 i).1) + (∑ i, c i • y2 i) + z.1 := by
    intro v
    obtain ⟨a₀, c₀, z, hv⟩ := f1.hspan v
    let kvec : LinearMap.ker B := ∑ i, a₀ i • f1.k i
    let a := k2.repr kvec
    have ha : ∑ i, a i • (k2 i).1 = ∑ i, a₀ i • (f1.k i).1 := by
      have h1 := k2.sum_repr kvec
      simpa [a, kvec, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using
        congrArg Subtype.val h1
    let c_sw : Fin d → F := fun i => c₀ (σ.symm i)
    have hysum : ∑ i, c₀ i • f1.y i = ∑ i, c_sw i • y_sw i := by
      rw [← Equiv.sum_comp σ.symm (fun i => c₀ i • f1.y i)]
    let c : Fin d → F := fun i =>
      if i = p0 then α * c_sw p0 + ∑ m ∈ Finset.univ.erase p0, β m * c_sw m else c_sw i
    have hc : ∑ i, c i • y2 i = ∑ i, c_sw i • y_sw i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0),
          ← Finset.add_sum_erase Finset.univ (fun i => c_sw i • y_sw i) (Finset.mem_univ p0)]
      have hterm0 : c p0 • y2 p0 =
          c_sw p0 • y_sw p0 + (∑ m ∈ Finset.univ.erase p0, c_sw m * (β m * α⁻¹)) • y_sw p0 := by
        simp only [c, y2, ↓reduceIte, smul_smul, Finset.sum_smul]
        rw [add_mul, add_smul, Finset.sum_mul, Finset.sum_smul]
        congr 1
        · congr 1
          rw [mul_comm α, mul_assoc, mul_inv_cancel₀ hα', mul_one]
        · refine Finset.sum_congr rfl fun m _ => ?_
          congr 1; ring
      have hrest : ∑ m ∈ Finset.univ.erase p0, c m • y2 m =
          (∑ m ∈ Finset.univ.erase p0, c_sw m • y_sw m) -
          (∑ m ∈ Finset.univ.erase p0, c_sw m * (β m * α⁻¹)) • y_sw p0 := by
        rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmp : m ≠ p0 := Finset.ne_of_mem_erase hm
        simp only [c, y2, hmp, ↓reduceIte, smul_sub, smul_smul]
      rw [hterm0, hrest]
      abel
    refine ⟨a, c, z, ?_⟩
    rw [hv, ha, hysum, hc]
  let f2 : CanonFrame B d :=
    { k := k2, y := y2, Z := f1.Z, hyk := hy2k2, hyy := hy2y2, hyZ := hy2Z, hZk := hZk2,
      hspan := hspan2 }
  have hu0_y2_p0 : B u0 (f2.y p0) = 1 := by
    change B u0 (y2 p0) = 1
    simp [y2, α, inv_mul_cancel₀ hα]
  have hu0_y2_ne : ∀ j ≠ p0, B u0 (f2.y j) = 0 := by
    intro j hj
    change B u0 (y2 j) = 0
    simp only [y2, hj, ↓reduceIte, map_sub, map_smul, smul_eq_mul]
    change β j - β j * α⁻¹ * α = 0
    rw [mul_assoc, inv_mul_cancel₀ hα, mul_one, sub_self]
  have hu1_y2_ge1 : ∀ (a : Fin s.r), 1 ≤ a.val → ∀ j : Fin d, B (u1 a).1.1 (f2.y j) = 0 := by
    intro a ha j
    change B (u1 a).1.1 (y2 j) = 0
    by_cases hj : j = p0 <;> simp [y2, hj, y_sw, hu1_y1_ge1 a ha]
  -- Step C4: kill B w (f2.y p0) for all w in W1
  let IdxRest := { j : Fin d // j ≠ p0 }
  let Ψ : ((IdxRest → F) × W1) →ₗ[F] W1 →ₗ[F] F :=
    { toFun := fun p =>
        { toFun := fun w => B w.1.1 ((∑ j : IdxRest, p.1 j • f2.y j.1) + p.2.1.1)
          map_add' := fun w₁ w₂ => by simp
          map_smul' := fun c w => by simp }
      map_add' := fun p q => by
        ext w
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib,
          Submodule.coe_add, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [← map_add]
        congr 1
        abel
      map_smul' := fun c p => by
        ext w
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul,
          ← Finset.smul_sum, SetLike.val_smul, ← smul_add, map_smul, LinearMap.coe_mk,
          AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply] }
  have hΨ_surj : Function.Surjective Ψ := by
    apply surjective_dual_of_ker_flip_eq_bot Ψ
    intro w hw
    have hw_y : ∀ j : IdxRest, B w.1.1 (f2.y j.1) = 0 := by
      intro j
      have h := hw (Pi.single j 1, 0)
      simpa [Ψ, Pi.single_apply] using h
    have hw_W : ∀ w₀ : W1, B w.1.1 w₀.1.1 = 0 := by
      intro w₀
      have h := hw (0, w₀)
      simpa [Ψ] using h
    let v_cand : f1.Z := w.1 - B w.1.1 (f2.y p0) • (u1 a0).1
    have hv_ker : v_cand.1 ∈ LinearMap.ker B := by
      rw [LinearMap.mem_ker]
      ext x
      obtain ⟨a, c, z, hx⟩ := f2.hspan x
      rw [hx]
      have hzmem : z ∈ U1 ⊔ W1 := by rw [hUW1.sup_eq_top]; trivial
      obtain ⟨xU, hxU, wW, hwW, rfl⟩ := Submodule.mem_sup.mp hzmem
      have hB_k : ∀ i, B v_cand.1 (f2.k i).1 = 0 := fun i => f2.hZk v_cand.1 v_cand.2 i
      have hB_y : ∀ i, B v_cand.1 (f2.y i) = 0 := by
        intro i
        simp only [v_cand, Submodule.coe_sub, SetLike.val_smul, map_sub, map_smul,
          LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        by_cases hi : i = p0
        · subst hi
          change B w.1.1 (f2.y p0) - B w.1.1 (f2.y p0) * B u0 (f2.y p0) = 0
          rw [hu0_y2_p0, mul_one, sub_self]
        · change B w.1.1 (f2.y i) - B w.1.1 (f2.y p0) * B u0 (f2.y i) = 0
          rw [hw_y ⟨i, hi⟩, hu0_y2_ne i hi, mul_zero, sub_self]
      have hB_U : B v_cand.1 xU.1 = 0 := by
        have hxval : xU.1 = ∑ b, u1.repr ⟨xU, hxU⟩ b • (u1 b).1.1 := by
          calc
            xU.1 = (∑ b, u1.repr ⟨xU, hxU⟩ b • u1 b : U1).1.1 :=
              (congrArg (fun t : U1 => t.1.1) (u1.sum_repr ⟨xU, hxU⟩)).symm
            _ = ∑ b, u1.repr ⟨xU, hxU⟩ b • (u1 b).1.1 := by
              simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
        have hBu0 : B u0 xU.1 = 0 := by
          rw [hxval, map_sum]
          refine Finset.sum_eq_zero fun b _ => ?_
          rw [map_smul, smul_eq_mul, hu1_pair a0 b]
          simp [a0]
        simp only [v_cand, Submodule.coe_sub, SetLike.val_smul, map_sub, map_smul,
          LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [hUW1_orthR w.1 w.2 xU hxU]
        change 0 - B w.1.1 (f2.y p0) * B u0 xU.1 = 0
        rw [hBu0, mul_zero, sub_self]
      have hB_W : B v_cand.1 wW.1 = 0 := by
        simp only [v_cand, Submodule.coe_sub, SetLike.val_smul, map_sub, map_smul,
          LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [hw_W ⟨wW, hwW⟩, hUW1_orthL (u1 a0).1 (u1 a0).2 wW hwW, mul_zero, sub_self]
      simp only [map_add, map_sum, map_smul, smul_eq_mul, Submodule.coe_add, hB_k, hB_y,
        hB_U, hB_W]
      simp
    have hv0 : v_cand.1 = 0 :=
      (Submodule.disjoint_def.mp f2.disjoint_ker_Z) v_cand.1 hv_ker v_cand.2
    have hweq : w.1 = B w.1.1 (f2.y p0) • (u1 a0).1 := sub_eq_zero.mp (Subtype.ext hv0)
    have hwU : w.1 ∈ U1 := by
      rw [hweq]
      exact Submodule.smul_mem U1 _ (u1 a0).2
    have hw0 : w.1 = 0 := (Submodule.disjoint_def.mp hUW1.disjoint) w.1 hwU w.2
    exact Subtype.ext hw0
  let target : W1 →ₗ[F] F :=
    { toFun := fun w => -B w.1.1 (f2.y p0)
      map_add' := fun w₁ w₂ => by simp [add_comm]
      map_smul' := fun c w => by simp }
  obtain ⟨⟨c_rest, w0⟩, hcw⟩ := hΨ_surj target
  let c : Fin d → F := fun j => if h : j ≠ p0 then c_rest ⟨j, h⟩ else 0
  have hcp0 : c p0 = 0 := by simp [c]
  have hsum_c : ∑ j : IdxRest, c_rest j • f2.y j.1 = ∑ m : Fin d, c m • f2.y m := by
    rw [← Finset.add_sum_erase Finset.univ (fun m => c m • f2.y m) (Finset.mem_univ p0)]
    rw [hcp0, zero_smul, zero_add]
    refine Finset.sum_bij (fun j _ => j.1) (fun j _ => Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
      (fun j₁ _ j₂ _ h => Subtype.ext h)
      (fun m hm => ⟨⟨m, Finset.ne_of_mem_erase hm⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ => by simp [c, j.2])
  have hw0_kill : ∀ w : W1, B w.1.1 (f2.y p0 + (∑ m : Fin d, c m • f2.y m) + w0.1.1) = 0 := by
    intro w
    have h := LinearMap.congr_fun hcw w
    simp only [Ψ, target, LinearMap.coe_mk, AddHom.coe_mk, hsum_c] at h
    rw [map_add, map_add]
    have h' : B w.1.1 (∑ m, c m • f2.y m) + B w.1.1 w0.1.1 = -B w.1.1 (f2.y p0) := by
      simpa [map_add] using h
    linear_combination h'
  -- Step C5: apply y3, k3 and rezero
  let y3 : Fin d → V := fun i =>
    if i = p0 then f2.y p0 + (∑ m : Fin d, c m • f2.y m) + w0.1.1 else f2.y i
  let Ψk : (Fin d → F) ≃ₗ[F] (Fin d → F) :=
    { toFun := fun a i => if i = p0 then a p0 - ∑ m : Fin d, c m * a m else a i
      invFun := fun b i => if i = p0 then b p0 + ∑ m : Fin d, c m * b m else b i
      map_add' := fun a₁ a₂ => by
        funext i
        by_cases hi : i = p0
        · simp [hi, mul_add, Finset.sum_add_distrib]; ring
        · simp [hi]
      map_smul' := fun r a => by
        funext i
        by_cases hi : i = p0
        · simp only [hi, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub,
            Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun m _ => by ring
        · simp [hi]
      left_inv := fun a => by
        funext i
        by_cases hi : i = p0
        · subst hi
          simp only [↓reduceIte]
          have hsum : ∑ m : Fin d, c m * (if m = p0 then a p0 - ∑ k, c k * a k else a m) =
              ∑ m : Fin d, c m * a m := by
            refine Finset.sum_congr rfl fun m _ => ?_
            by_cases hm : m = p0
            · subst hm; simp [hcp0]
            · simp [hm]
          rw [hsum]; ring
        · simp [hi]
      right_inv := fun b => by
        funext i
        by_cases hi : i = p0
        · subst hi
          simp only [↓reduceIte]
          have hsum : ∑ m : Fin d, c m * (if m = p0 then b p0 + ∑ k, c k * b k else b m) =
              ∑ m : Fin d, c m * b m := by
            refine Finset.sum_congr rfl fun m _ => ?_
            by_cases hm : m = p0
            · subst hm; simp [hcp0]
            · simp [hm]
          rw [hsum]; ring
        · simp [hi] }
  let k3 : Module.Basis (Fin d) F (LinearMap.ker B) :=
    Module.Basis.ofEquivFun (f2.k.equivFun.trans Ψk.symm)
  have hk3_val : ∀ j : Fin d, (k3 j).1 =
      if j = p0 then (f2.k p0).1 else (f2.k j).1 - c j • (f2.k p0).1 := by
    intro j
    have heq : f2.k.equivFun (k3 j) = Ψk (Pi.single j 1) := by
      have h1 : Ψk.symm (f2.k.equivFun (k3 j)) = Pi.single j 1 := by
        ext m
        have hm : k3.equivFun (k3 j) m = (f2.k.equivFun.trans Ψk.symm) (k3 j) m := by
          simp [k3]
        rw [← LinearEquiv.trans_apply, ← hm, k3.equivFun_apply, k3.repr_self,
          Finsupp.single_apply, Pi.single_apply]
        simp [eq_comm]
      simpa using congrArg Ψk h1
    have hsum : (k3 j).1 = ∑ m, Ψk (Pi.single j 1) m • (f2.k m).1 := by
      have h := f2.k.sum_repr (k3 j)
      have h' : k3 j = ∑ m, Ψk (Pi.single j 1) m • f2.k m := by
        simpa [← f2.k.equivFun_apply, heq] using h.symm
      simpa [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using congrArg Subtype.val h'
    rw [hsum]
    by_cases hj : j = p0
    · subst hj
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single p0]
      · simp [Ψk, Pi.single_apply, hcp0]
      · intro m _ hmp
        simp [Ψk, hmp]
      · simp
    · simp only [hj, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0)]
      have h0 : Ψk (Pi.single j 1) p0 = -c j := by
        simp [Ψk, Pi.single_apply, Ne.symm hj]
      have hrest : ∑ m ∈ Finset.univ.erase p0, Ψk (Pi.single j 1) m • (f2.k m).1 = (f2.k j).1 := by
        rw [Finset.sum_eq_single j]
        · simp [Ψk, hj]
        · intro m hm hmj
          have hmp := Finset.ne_of_mem_erase hm
          simp [Ψk, hmp, Pi.single_eq_of_ne hmj]
        · intro h'; exact (h' (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).elim
      rw [h0, hrest, neg_smul, sub_eq_add_neg, add_comm]
  have hy3k3 : ∀ i j, B (y3 i) (k3 j).1 = if i = j then 1 else 0 := by
    intro i j
    rw [hk3_val j]
    by_cases hi : i = p0 <;> by_cases hj : j = p0
    · subst hi; subst hj
      simp only [y3, ↓reduceIte, map_add, map_sum, map_smul, LinearMap.add_apply,
        LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, f2.hyk, f2.hZk w0.1.1 w0.1.2]
      simp [hcp0]
    · subst hi
      simp only [y3, hj, ↓reduceIte, map_add, map_sum, map_smul, map_sub, LinearMap.add_apply,
        LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, f2.hyk, f2.hZk w0.1.1 w0.1.2]
      have hpj : p0 ≠ j := Ne.symm hj
      simp [hpj, hcp0]
    · subst hj
      simp only [y3, hi, ↓reduceIte, f2.hyk]
    · simp only [y3, hi, hj, ↓reduceIte, map_sub, map_smul, smul_eq_mul, f2.hyk]
      simp
  have hZk3 : ∀ z ∈ f2.Z, ∀ j, B z (k3 j).1 = 0 := by
    intro z hz j
    rw [hk3_val j]
    by_cases hj : j = p0 <;> simp [hj, f2.hZk z hz]
  have hspan3 : ∀ v : V, ∃ (a b : Fin d → F) (z : f2.Z),
      v = (∑ i, a i • (k3 i).1) + (∑ i, b i • y3 i) + z.1 := by
    intro v
    obtain ⟨a₀, b₀, z, hv⟩ := f2.hspan v
    let kvec : LinearMap.ker B := ∑ i, a₀ i • f2.k i
    let a := k3.repr kvec
    have ha : ∑ i, a i • (k3 i).1 = ∑ i, a₀ i • (f2.k i).1 := by
      have h1 := k3.sum_repr kvec
      simpa [a, kvec, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using
        congrArg Subtype.val h1
    let b : Fin d → F := fun i => if i = p0 then b₀ p0 else b₀ i - b₀ p0 * c i
    have hb : (∑ i, b i • y3 i) - b₀ p0 • w0.1.1 = ∑ i, b₀ i • f2.y i := by
      rw [← Finset.add_sum_erase Finset.univ (fun i => b i • y3 i) (Finset.mem_univ p0),
          ← Finset.add_sum_erase Finset.univ (fun i => b₀ i • f2.y i) (Finset.mem_univ p0)]
      have hterm0 : b p0 • y3 p0 =
          b₀ p0 • f2.y p0 + (∑ m ∈ Finset.univ.erase p0, (b₀ p0 * c m) • f2.y m) + b₀ p0 • w0.1.1 := by
        simp only [b, y3, ↓reduceIte]
        rw [← Finset.add_sum_erase Finset.univ (fun m => c m • f2.y m) (Finset.mem_univ p0),
            hcp0, zero_smul, zero_add, smul_add, smul_add, Finset.smul_sum]
        congr 1
        congr 1
        refine Finset.sum_congr rfl fun m _ => by rw [smul_smul]
      have hrest : ∑ m ∈ Finset.univ.erase p0, b m • y3 m =
          (∑ m ∈ Finset.univ.erase p0, b₀ m • f2.y m) -
          ∑ m ∈ Finset.univ.erase p0, (b₀ p0 * c m) • f2.y m := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmp := Finset.ne_of_mem_erase hm
        simp [b, y3, hmp, sub_smul]
      rw [hterm0, hrest]
      abel
    refine ⟨a, b, z - b₀ p0 • w0.1, ?_⟩
    rw [hv, ha, ← hb]
    simp only [Submodule.coe_sub, SetLike.val_smul]
    abel
  obtain ⟨f3, eZ3, hk3', hBy3, hBZ3⟩ :=
    CanonFrame.rezero B k3 y3 f2.Z hy3k3 hZk3 f2.disjoint_ker_Z hspan3
  let U3 : Submodule F f3.Z := U1.map eZ3.toLinearMap
  let W3 : Submodule F f3.Z := W1.map eZ3.toLinearMap
  have hUW3 : IsCompl U3 W3 := by
    rw [isCompl_iff]
    constructor
    · rw [Submodule.disjoint_def]
      intro z hzU hzW
      obtain ⟨z₁, hz₁, rfl⟩ := hzU
      obtain ⟨z₂, hz₂, h12⟩ := hzW
      have heq : z₂ = z₁ := eZ3.injective h12
      subst heq
      have h0 : z₂ = 0 := Submodule.disjoint_def.mp hUW1.disjoint z₂ hz₁ hz₂
      simp [h0]
    · rw [codisjoint_iff, eq_top_iff]
      intro z _
      obtain ⟨z₀, rfl⟩ := eZ3.surjective z
      have hmem : z₀ ∈ U1 ⊔ W1 := by rw [hUW1.sup_eq_top]; trivial
      obtain ⟨x, hx, w, hw, rfl⟩ := Submodule.mem_sup.mp hmem
      rw [map_add]
      exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨w, hw, rfl⟩
  let u3 : Module.Basis (Fin s.r) F U3 := u1.map (eZ3.submoduleMap U1)
  have hu3_val : ∀ a, (u3 a).1 = eZ3 (u1 a).1 := fun a => rfl
  have hu3_pair : ∀ a b : Fin s.r, B (u3 a).1.1 (u3 b).1.1 = if a.val = b.val + 1 then 1 else 0 :=
    fun a b => by rw [hu3_val, hu3_val, hBZ3]; exact hu1_pair a b
  have hUW3_orthL : ∀ x ∈ U3, ∀ w ∈ W3, B x.1 w.1 = 0 := by
    intro x hx w hw
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    obtain ⟨w₀, hw₀, rfl⟩ := hw
    simp only [LinearEquiv.coe_coe]
    rw [hBZ3]
    exact hUW1_orthL x₀ hx₀ w₀ hw₀
  have hUW3_orthR : ∀ w ∈ W3, ∀ x ∈ U3, B w.1 x.1 = 0 := by
    intro w hw x hx
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    obtain ⟨w₀, hw₀, rfl⟩ := hw
    simp only [LinearEquiv.coe_coe]
    rw [hBZ3]
    exact hUW1_orthR w₀ hw₀ x₀ hx₀
  have hu3_y3 : ∀ (a : Fin s.r) (j : Fin d),
      B (u3 a).1.1 (f3.y j) = if a.val = 0 ∧ j = p0 then 1 else 0 := by
    intro a j
    rw [hu3_val, hBy3]
    by_cases ha : a.val = 0
    · have ha0 : a = a0 := Fin.ext ha
      subst ha0
      by_cases hj : j = p0
      · subst hj
        simp only [a0, ↓reduceIte, y3, and_self, map_add, map_sum, map_smul, smul_eq_mul]
        have hsum0 : ∑ m : Fin d, c m * B u0 (f2.y m) = 0 := by
          refine Finset.sum_eq_zero fun m _ => ?_
          by_cases hm : m = p0
          · subst hm; simp [hcp0]
          · simp [hu0_y2_ne m hm]
        have hw0_0 : B u0 w0.1.1 = 0 := hUW1_orthL (u1 a0).1 (u1 a0).2 w0.1 w0.2
        change B u0 (f2.y p0) + (∑ m, c m * B u0 (f2.y m)) + B u0 w0.1.1 = 1
        rw [hu0_y2_p0, hsum0, hw0_0]
        ring
      · simp only [a0, hj, and_false, ↓reduceIte, y3]
        exact hu0_y2_ne j hj
    · have ha1 : 1 ≤ a.val := by omega
      simp only [ha, false_and, ↓reduceIte]
      by_cases hj : j = p0
      · subst hj
        simp only [y3, ↓reduceIte, map_add, map_sum, map_smul, smul_eq_mul,
          hu1_y2_ge1 a ha1, hUW1_orthL (u1 a).1 (u1 a).2 w0.1 w0.2]
        simp
      · simp only [y3, hj, ↓reduceIte]
        exact hu1_y2_ge1 a ha1 j
  have hW3_y3_p0 : ∀ w ∈ W3, B w.1 (f3.y p0) = 0 := by
    intro w hw
    obtain ⟨w₁, hw₁, rfl⟩ := hw
    simp only [LinearEquiv.coe_coe]
    rw [hBy3]
    exact hw0_kill ⟨w₁, hw₁⟩
  -- Build final NilpSplit of size s.r + 2
  let eZ3_split : ((Fin s.r → F) × W3) ≃ₗ[F] f3.Z :=
    (u3.equivFun.symm.prodCongr (LinearEquiv.refl F W3)).trans
      (Submodule.prodEquivOfIsCompl U3 W3 hUW3)
  let E : ((Fin d → F) × (Fin d → F) × (Fin s.r → F) × W3) ≃ₗ[F] V :=
    ((LinearEquiv.refl F (Fin d → F)).prodCongr
      ((LinearEquiv.refl F (Fin d → F)).prodCongr eZ3_split)).trans f3.equiv
  have hE_apply : ∀ (p : (Fin d → F) × (Fin d → F) × (Fin s.r → F) × W3), E p =
      (∑ i, p.1 i • (f3.k i).1) + (∑ i, p.2.1 i • f3.y i) +
      ((∑ m, p.2.2.1 m • (u3 m).1.1) + p.2.2.2.1.1) := by
    intro ⟨a, b, t, w⟩
    change (∑ i, a i • (f3.k i).1) + (∑ i, b i • f3.y i) +
      ((u3.equivFun.symm t).1 + w.1).1 = _
    have hu_sum : (u3.equivFun.symm t).1.1 = ∑ m, t m • (u3 m).1.1 := by
      calc
        (u3.equivFun.symm t).1.1 = (∑ m, t m • u3 m : U3).1.1 :=
          congrArg (fun x : U3 => x.1.1) (u3.equivFun_symm_apply t)
        _ = ∑ m, t m • (u3 m).1.1 := by simp [AddSubmonoidClass.coe_finsetSum]
    simp only [Submodule.coe_add, hu_sum]
  let U_prod : Submodule F ((Fin d → F) × (Fin d → F) × (Fin s.r → F) × W3) :=
    { carrier := { p | (∀ i ≠ p0, p.1 i = 0) ∧ (∀ i ≠ p0, p.2.1 i = 0) ∧ p.2.2.2 = 0 }
      add_mem' := fun {p q} hp hq =>
        ⟨fun i hi => by simp [hp.1 i hi, hq.1 i hi],
         fun i hi => by simp [hp.2.1 i hi, hq.2.1 i hi],
         by simp [hp.2.2, hq.2.2]⟩
      zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩
      smul_mem' := fun r {p} hp =>
        ⟨fun i hi => by simp [hp.1 i hi],
         fun i hi => by simp [hp.2.1 i hi],
         by simp [hp.2.2]⟩ }
  let W_prod : Submodule F ((Fin d → F) × (Fin d → F) × (Fin s.r → F) × W3) :=
    { carrier := { p | p.1 p0 = 0 ∧ p.2.1 p0 = 0 ∧ p.2.2.1 = 0 }
      add_mem' := fun {p q} hp hq =>
        ⟨by simp [hp.1, hq.1], by simp [hp.2.1, hq.2.1], by simp [hp.2.2, hq.2.2]⟩
      zero_mem' := ⟨rfl, rfl, rfl⟩
      smul_mem' := fun r {p} hp =>
        ⟨by simp [hp.1], by simp [hp.2.1], by simp [hp.2.2]⟩ }
  have hUW_prod : IsCompl U_prod W_prod := by
    rw [isCompl_iff]
    constructor
    · rw [Submodule.disjoint_def]
      intro p hpU hpW
      apply Prod.ext
      · funext i; by_cases hi : i = p0
        · subst hi; exact hpW.1
        · exact hpU.1 i hi
      · apply Prod.ext
        · funext i; by_cases hi : i = p0
          · subst hi; exact hpW.2.1
          · exact hpU.2.1 i hi
        · exact Prod.ext hpW.2.2 hpU.2.2
    · rw [codisjoint_iff, eq_top_iff]
      intro p _
      let pU : (Fin d → F) × (Fin d → F) × (Fin s.r → F) × W3 :=
        (Pi.single p0 (p.1 p0), Pi.single p0 (p.2.1 p0), p.2.2.1, 0)
      let pW : (Fin d → F) × (Fin d → F) × (Fin s.r → F) × W3 :=
        (Function.update p.1 p0 0, Function.update p.2.1 p0 0, 0, p.2.2.2)
      have hpU : pU ∈ U_prod :=
        ⟨fun i hi => Pi.single_eq_of_ne hi _,
         fun i hi => Pi.single_eq_of_ne hi _, rfl⟩
      have hpW : pW ∈ W_prod :=
        ⟨Function.update_self p0 0 p.1, Function.update_self p0 0 p.2.1, rfl⟩
      have hsum : pU + pW = p := by
        apply Prod.ext
        · funext i; by_cases hi : i = p0
          · subst hi; simp [pU, pW]
          · simp [pU, pW, Pi.single_eq_of_ne hi, Function.update_of_ne hi]
        · apply Prod.ext
          · funext i; by_cases hi : i = p0
            · subst hi; simp [pU, pW]
            · simp [pU, pW, Pi.single_eq_of_ne hi, Function.update_of_ne hi]
          · exact Prod.ext (by simp [pU, pW]) (by simp [pU, pW])
      rw [← hsum]
      exact Submodule.add_mem_sup hpU hpW
  let U_big : Submodule F V := U_prod.map E.toLinearMap
  let W_big : Submodule F V := W_prod.map E.toLinearMap
  have hUW_big : IsCompl U_big W_big := by
    rw [isCompl_iff]
    constructor
    · rw [Submodule.disjoint_def]
      intro v hvU hvW
      obtain ⟨p, hpU, rfl⟩ := hvU
      obtain ⟨q, hqW, hqp⟩ := hvW
      have hpq : q = p := E.injective hqp
      subst hpq
      have h0 : q = 0 := Submodule.disjoint_def.mp hUW_prod.disjoint q hpU hqW
      simp [h0]
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      obtain ⟨p, rfl⟩ := E.surjective v
      have hmem : p ∈ U_prod ⊔ W_prod := by rw [hUW_prod.sup_eq_top]; trivial
      obtain ⟨pU, hpU, pW, hpW, rfl⟩ := Submodule.mem_sup.mp hmem
      rw [map_add]
      exact Submodule.add_mem_sup ⟨pU, hpU, rfl⟩ ⟨pW, hpW, rfl⟩
  let eU_prod : (Fin (s.r + 2) → F) ≃ₗ[F] U_prod :=
    { toFun := fun v =>
        ⟨(Pi.single p0 (v ⟨0, by omega⟩),
          Pi.single p0 (v ⟨1, by omega⟩),
          fun m : Fin s.r => v ⟨m.val + 2, by omega⟩,
          0),
          ⟨fun i hi => Pi.single_eq_of_ne hi _,
           fun i hi => Pi.single_eq_of_ne hi _, rfl⟩⟩
      invFun := fun p i =>
        if h0 : i.val = 0 then p.1.1 p0
        else if h1 : i.val = 1 then p.1.2.1 p0
        else p.1.2.2.1 ⟨i.val - 2, by omega⟩
      map_add' := fun v w => by
        apply Subtype.ext
        apply Prod.ext
        · funext i; by_cases hi : i = p0 <;> simp [hi, Pi.single_eq_of_ne]
        · apply Prod.ext
          · funext i; by_cases hi : i = p0 <;> simp [hi, Pi.single_eq_of_ne]
          · exact Prod.ext (funext fun m => rfl) (by simp)
      map_smul' := fun r v => by
        apply Subtype.ext
        apply Prod.ext
        · funext i; by_cases hi : i = p0 <;> simp [hi, Pi.single_eq_of_ne]
        · apply Prod.ext
          · funext i; by_cases hi : i = p0 <;> simp [hi, Pi.single_eq_of_ne]
          · exact Prod.ext (funext fun m => rfl) (by simp)
      left_inv := fun v => by
        funext i
        by_cases h0 : i.val = 0
        · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
          rw [hi]; simp
        · by_cases h1 : i.val = 1
          · have hi : i = ⟨1, by omega⟩ := Fin.ext h1
            rw [hi]; simp
          · simp only [h0, h1, ↓reduceDIte]
            congr 1; exact Fin.ext (by simp; omega)
      right_inv := fun p => by
        apply Subtype.ext
        apply Prod.ext
        · funext i; by_cases hi : i = p0
          · subst hi; simp
          · simp [Pi.single_eq_of_ne hi, p.2.1 i hi]
        · apply Prod.ext
          · funext i; by_cases hi : i = p0
            · subst hi; simp
            · simp [Pi.single_eq_of_ne hi, p.2.2.1 i hi]
          · apply Prod.ext
            · funext m; simp
            · exact p.2.2.2.symm }
  let u_big : Module.Basis (Fin (s.r + 2)) F U_big :=
    (Pi.basisFun F (Fin (s.r + 2))).map (eU_prod.trans (E.submoduleMap U_prod))
  have hu_big_0 : (u_big ⟨0, by omega⟩).1 = (f3.k p0).1 := by
    let v0 : Fin (s.r + 2) → F := Pi.single ⟨0, by omega⟩ 1
    have hval : (u_big ⟨0, by omega⟩).1 = E (eU_prod v0).1 := by
      rw [Module.Basis.map_apply, Pi.basisFun_apply, LinearEquiv.trans_apply]
      rfl
    rw [hval, hE_apply]
    have hv0 : v0 0 = 1 := by simp [v0]
    have hv1 : v0 1 = 0 := by simp [v0]
    have hvm : ∀ m : Fin s.r, v0 ⟨m.val + 2, by omega⟩ = 0 := fun m => by
      simp [v0, Fin.ext_iff]
    simp [eU_prod, hv0, hv1, hvm, Pi.single_apply]
  have hu_big_1 : (u_big ⟨1, by omega⟩).1 = f3.y p0 := by
    let v1 : Fin (s.r + 2) → F := Pi.single ⟨1, by omega⟩ 1
    have hval : (u_big ⟨1, by omega⟩).1 = E (eU_prod v1).1 := by
      rw [Module.Basis.map_apply, Pi.basisFun_apply, LinearEquiv.trans_apply]
      rfl
    rw [hval, hE_apply]
    have hv0 : v1 0 = 0 := by simp [v1]
    have hv1 : v1 1 = 1 := by simp [v1]
    have hvm : ∀ m : Fin s.r, v1 ⟨m.val + 2, by omega⟩ = 0 := fun m => by
      simp [v1, Fin.ext_iff]
    simp [eU_prod, hv0, hv1, hvm, Pi.single_apply]
  have hu_big_ge2 : ∀ (m : Fin s.r), (u_big ⟨m.val + 2, by omega⟩).1 = (u3 m).1.1 := by
    intro m
    let vm : Fin (s.r + 2) → F := Pi.single ⟨m.val + 2, by omega⟩ 1
    have hval : (u_big ⟨m.val + 2, by omega⟩).1 = E (eU_prod vm).1 := by
      rw [Module.Basis.map_apply, Pi.basisFun_apply, LinearEquiv.trans_apply]
      rfl
    rw [hval, hE_apply]
    have hv0 : vm 0 = 0 := by simp [vm, Fin.ext_iff]
    have hv1 : vm 1 = 0 := by simp [vm, Fin.ext_iff]
    have hvn : ∀ n : Fin s.r, vm ⟨n.val + 2, by omega⟩ = if n = m then 1 else 0 := fun n => by
      simp [vm, Pi.single_apply, Fin.ext_iff]
    simp [eU_prod, hv0, hv1, hvn]
  have hker3 : ∀ i : Fin d, ∀ x : V, B (f3.k i).1 x = 0 := fun i x => by
    have hk := LinearMap.mem_ker.mp (f3.k i).2
    simp [hk]
  refine ⟨{
    r := s.r + 2
    hr := by omega
    U := U_big
    W := W_big
    hUW := hUW_big
    u := u_big
    hu := fun i j => by
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi, hu_big_0, hker3]
        simp
      · by_cases hi1 : i.val = 1
        · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
          rw [hi, hu_big_1]
          by_cases hj0 : j.val = 0
          · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
            rw [hj, hu_big_0, f3.hyk]
            simp
          · by_cases hj1 : j.val = 1
            · have hj : j = ⟨1, by omega⟩ := Fin.ext hj1
              rw [hj, hu_big_1, f3.hyy]
              simp
            · let m : Fin s.r := ⟨j.val - 2, by omega⟩
              have hj : j = ⟨m.val + 2, by omega⟩ := Fin.ext (by simp [m]; omega)
              rw [hj, hu_big_ge2 m, f3.hyZ p0 (u3 m).1.1 (u3 m).1.2]
              simp
        · let mi : Fin s.r := ⟨i.val - 2, by omega⟩
          have hi : i = ⟨mi.val + 2, by omega⟩ := Fin.ext (by simp [mi]; omega)
          rw [hi, hu_big_ge2 mi]
          by_cases hj0 : j.val = 0
          · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
            rw [hj, hu_big_0, f3.hZk (u3 mi).1.1 (u3 mi).1.2 p0]
            have hne : mi.val + 2 ≠ 0 + 1 := by omega
            simp [hne]
          · by_cases hj1 : j.val = 1
            · have hj : j = ⟨1, by omega⟩ := Fin.ext hj1
              rw [hj, hu_big_1, hu3_y3 mi p0]
              simp
            · let mj : Fin s.r := ⟨j.val - 2, by omega⟩
              have hj : j = ⟨mj.val + 2, by omega⟩ := Fin.ext (by simp [mj]; omega)
              rw [hj, hu_big_ge2 mj, hu3_pair mi mj]
              simp
    horthL := fun x hx w hw => by
      obtain ⟨p, hpU, rfl⟩ := hx
      obtain ⟨q, hqW, rfl⟩ := hw
      have hx' : E p = p.1 p0 • (f3.k p0).1 + p.2.1 p0 • f3.y p0 + ∑ m, p.2.2.1 m • (u3 m).1.1 := by
        rw [hE_apply,
            Finset.sum_eq_single p0 (fun i _ hi => by simp [hpU.1 i hi]) (by simp),
            Finset.sum_eq_single p0 (fun i _ hi => by simp [hpU.2.1 i hi]) (by simp),
            hpU.2.2]
        simp
      have hw' : E q = (∑ i, q.1 i • (f3.k i).1) + (∑ i, q.2.1 i • f3.y i) + q.2.2.2.1.1 := by
        rw [hE_apply, hqW.2.2]
        simp
      simp only [LinearEquiv.coe_coe]
      rw [hx', hw']
      set qv : V := (∑ i, q.1 i • (f3.k i).1) + (∑ i, q.2.1 i • f3.y i) + q.2.2.2.1.1
      have hu3_q : ∀ m : Fin s.r, B (u3 m).1.1 qv = 0 := by
        intro m
        simp only [qv, map_add, map_sum, map_smul, smul_eq_mul, f3.hZk _ (u3 m).1.2, hu3_y3,
          hUW3_orthL (u3 m).1 (u3 m).2 q.2.2.2.1 q.2.2.2.2]
        have hsum0 : ∑ i : Fin d, (if m.val = 0 ∧ i = p0 then q.2.1 i else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hi : i = p0
          · subst hi; simp [hqW.2.1]
          · simp [hi]
        simpa using hsum0
      have hy_q : B (f3.y p0) qv = 0 := by
        simp only [qv, map_add, map_sum, map_smul, smul_eq_mul, f3.hyk, f3.hyy,
          f3.hyZ p0 q.2.2.2.1.1 q.2.2.2.1.2]
        simp [hqW.1]
      rw [B.map_add, B.map_add, LinearMap.add_apply, LinearMap.add_apply,
          B.map_smul, B.map_smul, map_sum, LinearMap.smul_apply, LinearMap.smul_apply,
          LinearMap.sum_apply]
      simp [hy_q, hu3_q]
    horthR := fun w hw x hx => by
      obtain ⟨p, hpU, rfl⟩ := hx
      obtain ⟨q, hqW, rfl⟩ := hw
      have hx' : E p = p.1 p0 • (f3.k p0).1 + p.2.1 p0 • f3.y p0 + ∑ m, p.2.2.1 m • (u3 m).1.1 := by
        rw [hE_apply,
            Finset.sum_eq_single p0 (fun i _ hi => by simp [hpU.1 i hi]) (by simp),
            Finset.sum_eq_single p0 (fun i _ hi => by simp [hpU.2.1 i hi]) (by simp),
            hpU.2.2]
        simp
      have hw' : E q = (∑ i, q.1 i • (f3.k i).1) + (∑ i, q.2.1 i • f3.y i) + q.2.2.2.1.1 := by
        rw [hE_apply, hqW.2.2]
        simp
      simp only [LinearEquiv.coe_coe]
      rw [hx', hw']
      set pv : V := p.1 p0 • (f3.k p0).1 + p.2.1 p0 • f3.y p0 + ∑ m, p.2.2.1 m • (u3 m).1.1
      have hy_x : ∀ i : Fin d, q.2.1 i * B (f3.y i) pv = 0 := by
        intro i
        simp only [pv, map_add, map_sum, map_smul, smul_eq_mul, f3.hyk, f3.hyy,
          f3.hyZ i _ (u3 _).1.2]
        by_cases hi : i = p0
        · subst hi; simp [hqW.2.1]
        · simp [hi]
      have hw3_x : B q.2.2.2.1.1 pv = 0 := by
        simp only [pv, map_add, map_sum, map_smul, smul_eq_mul, f3.hZk _ q.2.2.2.1.2,
          hW3_y3_p0 q.2.2.2.1 q.2.2.2.2, hUW3_orthR q.2.2.2.1 q.2.2.2.2 _ (u3 _).2]
        simp
      rw [B.map_add, B.map_add, LinearMap.add_apply, LinearMap.add_apply,
          map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
      simp [hy_x, hw3_x]
  }⟩

private theorem exists_nilpSplit {F : Type} [Field F] :
    ∀ (n : ℕ) {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V],
      Module.finrank F V = n →
      ∀ (B : V →ₗ[F] V →ₗ[F] F),
        LinearMap.ker B ≠ ⊥ →
        Nonempty (NilpSplit B) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ hdim B hker
    let K := LinearMap.ker B
    -- Case 1: K ⊓ ker(B.flip) ≠ ⊥
    by_cases hcase1 : K ⊓ LinearMap.ker B.flip ≠ ⊥
    · obtain ⟨v, hv, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hcase1
      have hvL : ∀ x : V, B v x = 0 := fun x => by
        have h := LinearMap.mem_ker.mp hv.1
        simp [h]
      have hvR : ∀ x : V, B x v = 0 := fun x => by
        have h := LinearMap.mem_ker.mp hv.2
        have h' := LinearMap.congr_fun h x
        simpa using h'
      let U : Submodule F V := Submodule.span F {v}
      obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U
      let eU : F ≃ₗ[F] U := LinearEquiv.ofBijective
        ((LinearMap.toSpanSingleton F V v).codRestrict U
          (fun c => Submodule.smul_mem U c (Submodule.subset_span rfl)))
        ⟨by
          intro a b hab
          have h1 : a • v = b • v := congrArg Subtype.val hab
          have h2 : (a - b) • v = 0 := by rw [sub_smul, h1, sub_self]
          rcases smul_eq_zero.mp h2 with hsub | h0
          · exact sub_eq_zero.mp hsub
          · exact (hvne h0).elim,
        by
          rintro ⟨x, hx⟩
          rw [Submodule.mem_span_singleton] at hx
          obtain ⟨c, rfl⟩ := hx
          exact ⟨c, rfl⟩⟩
      let u : Module.Basis (Fin 1) F U := (Module.Basis.singleton (Fin 1) F).map eU
      have hu0 : (u 0).1 = v := by
        have h1 : u 0 = eU 1 := by simp [u]
        rw [h1]
        change (LinearMap.toSpanSingleton F V v) (1 : F) = v
        simp
      exact ⟨{
        r := 1
        hr := le_rfl
        U := U
        W := W
        hUW := hUW
        u := u
        hu := fun i j => by
          fin_cases i; fin_cases j
          simp [hu0, hvL]
        horthL := fun x hx w _ => by
          rw [Submodule.mem_span_singleton] at hx
          obtain ⟨c, rfl⟩ := hx
          simp [hvL]
        horthR := fun w _ x hx => by
          rw [Submodule.mem_span_singleton] at hx
          obtain ⟨c, rfl⟩ := hx
          simp [hvR]
      }⟩
    · -- Case 2: K ⊓ ker(B.flip) = ⊥
      push Not at hcase1
      let d := Module.finrank F K
      have hd : 1 ≤ d := by
        have hpos : 0 < Module.finrank F K := Module.finrank_pos_iff_exists_ne_zero.mpr
          (by
            obtain ⟨v, hv, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
            exact ⟨⟨v, hv⟩, fun h => hvne (congrArg Subtype.val h)⟩)
        omega
      let k : Module.Basis (Fin d) F K := Module.finBasis F K
      let φ : V →ₗ[F] K →ₗ[F] F :=
        { toFun := fun x => (B x).comp K.subtype
          map_add' := fun x₁ x₂ => by ext z; simp
          map_smul' := fun c x => by ext z; simp }
      have hφ_surj : Function.Surjective φ := by
        apply surjective_dual_of_ker_flip_eq_bot φ
        intro z hz
        have hzR : z.1 ∈ LinearMap.ker B.flip := by
          rw [LinearMap.mem_ker]
          ext x
          exact hz x
        have hz_inf : z.1 ∈ K ⊓ LinearMap.ker B.flip := ⟨z.2, hzR⟩
        rw [hcase1] at hz_inf
        exact Subtype.ext hz_inf
      have hex_y : ∀ i : Fin d, ∃ y : V, ∀ j : Fin d, B y (k j).1 = if i = j then 1 else 0 := by
        intro i
        let δi : K →ₗ[F] F := (LinearMap.proj i).comp k.equivFun.toLinearMap
        obtain ⟨y, hy⟩ := hφ_surj δi
        refine ⟨y, fun j => ?_⟩
        have h := LinearMap.congr_fun hy (k j)
        change B y (k j).1 = (k.equivFun (k j)) i at h
        rw [h, k.equivFun_apply, k.repr_self, Finsupp.single_apply]
        simp [eq_comm]
      choose y₀ hy₀ using hex_y
      let f : CanonFrame B d := CanonFrame.ofPairs B k y₀ hy₀
      by_cases hZker : LinearMap.ker (bilinRestrict B f.Z) = ⊥
      · exact exists_nilpSplit_case2ab B hd f hZker
      · have hdimZ_lt : Module.finrank F f.Z < n := by
          rw [← hdim]
          exact f.finrank_Z_lt hd
        obtain ⟨s⟩ := ih (Module.finrank F f.Z) hdimZ_lt rfl (bilinRestrict B f.Z) hZker
        exact exists_nilpSplit_case2c B hd f s

private lemma isCongTranspose_of_nondeg {F V : Type} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (h_nonsing : ∀ (m : ℕ) (M : Matrix (Fin m) (Fin m) F), IsUnit M →
      ∃ P : Matrix (Fin m) (Fin m) F, IsUnit P ∧ P.transpose * M * P = M.transpose)
    (B : V →ₗ[F] V →ₗ[F] F)
    (hker : LinearMap.ker B = ⊥) :
    IsCongTranspose B := by
  let m := Module.finrank F V
  let e : Module.Basis (Fin m) F V := Module.finBasis F V
  let M : Matrix (Fin m) (Fin m) F := Matrix.of fun i j => B (e i) (e j)
  have hMT_inj : Function.Injective M.transpose.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    let x : V := ∑ i, u i • e i
    have hxK : x ∈ LinearMap.ker B := by
      rw [LinearMap.mem_ker]
      ext v
      have hv : v = ∑ j, e.repr v j • e j := (e.sum_repr v).symm
      rw [hv, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul, smul_eq_mul]
      have h0 : (M.transpose.mulVec u) j = 0 := congrFun hu j
      have hBxj : B x (e j) = (M.transpose.mulVec u) j := by
        simp only [x, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
          Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply]
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hBxj, h0, mul_zero]
    rw [hker] at hxK
    have hx0 : x = 0 := hxK
    funext i
    have hrep : e.repr x i = u i := by
      simp [x, Finsupp.single_apply]
    rw [← hrep, hx0, map_zero, Finsupp.zero_apply]
    rfl
  have hMT_bij : Function.Bijective M.transpose.mulVecLin :=
    ⟨hMT_inj, LinearMap.injective_iff_surjective.mp hMT_inj⟩
  let eMT : (Fin m → F) ≃ₗ[F] (Fin m → F) := LinearEquiv.ofBijective M.transpose.mulVecLin hMT_bij
  let N : Matrix (Fin m) (Fin m) F := LinearMap.toMatrix' eMT.symm.toLinearMap
  have hMN1 : M.transpose * N = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    apply LinearMap.ext
    intro v
    change M.transpose.mulVecLin (Matrix.toLin' N v) = v
    have hN : Matrix.toLin' N v = eMT.symm v := by
      simp [N]
    rw [hN]
    exact eMT.apply_symm_apply v
  have hNM1 : N * M.transpose = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    apply LinearMap.ext
    intro v
    change Matrix.toLin' N (eMT v) = v
    have hN : Matrix.toLin' N (eMT v) = eMT.symm (eMT v) := by
      simp [N]
    exact hN.trans (eMT.symm_apply_apply v)
  have hM_unit : IsUnit M := by
    refine ⟨⟨M, N.transpose, ?_, ?_⟩, rfl⟩
    · calc
        M * N.transpose = (N * M.transpose).transpose := by simp [Matrix.transpose_mul]
        _ = (1 : Matrix (Fin m) (Fin m) F).transpose := by rw [hNM1]
        _ = 1 := Matrix.transpose_one
    · calc
        N.transpose * M = (M.transpose * N).transpose := by simp [Matrix.transpose_mul]
        _ = (1 : Matrix (Fin m) (Fin m) F).transpose := by rw [hMN1]
        _ = 1 := Matrix.transpose_one
  obtain ⟨P, hP_unit, hP_eq⟩ := h_nonsing m M hM_unit
  obtain ⟨uP, rfl⟩ := hP_unit
  let f_fun : (Fin m → F) ≃ₗ[F] (Fin m → F) :=
    { toFun := uP.val.mulVec
      invFun := uP.inv.mulVec
      map_add' := fun x y => Matrix.mulVec_add _ _ _
      map_smul' := fun c x => by simp [Matrix.mulVec_smul]
      left_inv := fun x => by rw [Matrix.mulVec_mulVec, uP.inv_val, Matrix.one_mulVec]
      right_inv := fun x => by rw [Matrix.mulVec_mulVec, uP.val_inv, Matrix.one_mulVec] }
  let f : V ≃ₗ[F] V := e.equivFun.trans (f_fun.trans e.equivFun.symm)
  have hfe : ∀ j : Fin m, f (e j) = ∑ k, uP.val k j • e k := by
    intro j
    have h1 : f_fun (e.equivFun (e j)) = fun k => uP.val k j := by
      funext k
      simp [f_fun, Matrix.mulVec, dotProduct, Finsupp.single_apply]
    change e.equivFun.symm (f_fun (e.equivFun (e j))) = _
    rw [h1, e.equivFun_symm_apply]
  have hB_basis : ∀ i j : Fin m, B (f (e i)) (f (e j)) = B (e j) (e i) := by
    intro i j
    rw [hfe i, hfe j]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    have hEntry : (uP.val.transpose * M * uP.val) i j = M.transpose i j := by
      rw [hP_eq]
    have hLHS : (uP.val.transpose * M * uP.val) i j =
        ∑ l, uP.val l j * ∑ k, uP.val k i * B (e k) (e l) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [← hLHS, hEntry]
    rfl
  refine ⟨f, fun u v => ?_⟩
  have hu : u = ∑ i, e.repr u i • e i := (e.sum_repr u).symm
  have hv : v = ∑ j, e.repr v j • e j := (e.sum_repr v).symm
  conv_lhs => rw [hu, hv]
  conv_rhs => rw [hu, hv]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hB_basis j i]
  ring

private theorem isCongTranspose_all {F : Type} [Field F]
    (h_nonsing : ∀ (m : ℕ) (M : Matrix (Fin m) (Fin m) F), IsUnit M →
      ∃ P : Matrix (Fin m) (Fin m) F, IsUnit P ∧ P.transpose * M * P = M.transpose) :
    ∀ (n : ℕ) {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V],
      Module.finrank F V = n →
      ∀ (B : V →ₗ[F] V →ₗ[F] F), IsCongTranspose B := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ hdim B
    by_cases hker : LinearMap.ker B = ⊥
    · exact isCongTranspose_of_nondeg h_nonsing B hker
    · obtain ⟨s⟩ := exists_nilpSplit n hdim B hker
      have hdimU : Module.finrank F s.U = s.r := by
        rw [Module.finrank_eq_card_basis s.u, Fintype.card_fin]
      have hsum : Module.finrank F s.U + Module.finrank F s.W = Module.finrank F V :=
        Submodule.finrank_add_eq_of_isCompl s.hUW
      have hlt : Module.finrank F s.W < n := by
        have hr := s.hr
        omega
      have hW : IsCongTranspose (bilinRestrict B s.W) :=
        ih (Module.finrank F s.W) hlt rfl (bilinRestrict B s.W)
      exact isCongTranspose_of_nilpSplit B s hW

end Helpers

theorem singular_reduction {F : Type} [Field F]
    (h_nonsing : ∀ (m : ℕ) (M : Matrix (Fin m) (Fin m) F), IsUnit M →
      ∃ P : Matrix (Fin m) (Fin m) F, IsUnit P ∧ P.transpose * M * P = M.transpose) :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) F),
      ∃ P : Matrix (Fin n) (Fin n) F, IsUnit P ∧ P.transpose * A * P = A.transpose := by
  intro n A
  let B : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F :=
    LinearMap.mk₂ F (fun u v => dotProduct u (A.mulVec v))
      (fun u₁ u₂ v => by simp [add_dotProduct])
      (fun c u v => by simp [smul_dotProduct])
      (fun u v₁ v₂ => by simp [Matrix.mulVec_add, dotProduct_add])
      (fun c u v => by simp [Matrix.mulVec_smul, dotProduct_smul])
  have hdim : Module.finrank F (Fin n → F) = n := by
    rw [Module.finrank_pi, Fintype.card_fin]
  obtain ⟨f, hf⟩ := isCongTranspose_all h_nonsing n hdim B
  let P : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' f.toLinearMap
  let Q : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' f.symm.toLinearMap
  have hPQ : P * Q = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    apply LinearMap.ext
    intro v
    change Matrix.toLin' P (Matrix.toLin' Q v) = v
    simp [P, Q]
  have hQP : Q * P = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    apply LinearMap.ext
    intro v
    change Matrix.toLin' Q (Matrix.toLin' P v) = v
    simp [P, Q]
  refine ⟨P, ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩, ?_⟩
  ext i j
  have hcol_i : ∀ k, P k i = (f (Pi.single i (1 : F))) k := fun k => by
    simp [P, LinearMap.toMatrix'_apply]
  have hcol_j : ∀ l, P l j = (f (Pi.single j (1 : F))) l := fun l => by
    simp [P, LinearMap.toMatrix'_apply]
  have hB_eq := hf (Pi.single i (1 : F)) (Pi.single j (1 : F))
  have hRHS : B (Pi.single j (1 : F)) (Pi.single i (1 : F)) = A.transpose i j := by
    change dotProduct (Pi.single j (1 : F)) (A.mulVec (Pi.single i (1 : F))) = A j i
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hLHS : (P.transpose * A * P) i j = B (f (Pi.single i (1 : F))) (f (Pi.single j (1 : F))) := by
    change (P.transpose * A * P) i j =
      dotProduct (f (Pi.single i (1 : F))) (A.mulVec (f (Pi.single j (1 : F))))
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
      Finset.sum_mul, Finset.mul_sum, hcol_i, hcol_j]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hLHS, hB_eq, hRHS]

end MO21544_A

namespace MO21544_B

private def HasSymSelfAdj (F V : Type) [Field F] [AddCommGroup V] [Module F V]
    (f : V →ₗ[F] V) : Prop :=
  ∃ Φ : V →ₗ[F] V →ₗ[F] F,
    (∀ x y, Φ x y = Φ y x) ∧
    (∀ x, (∀ y, Φ x y = 0) → x = 0) ∧
    (∀ x y, Φ (f x) y = Φ x (f y))

private lemma factor_prime_pow {F : Type} [Field F] {p : Polynomial F} (hp : Irreducible p) :
    ∀ (n : ℕ) (q : Polynomial F), q ≠ 0 → q.natDegree ≤ n →
      ∃ (k : ℕ) (r : Polynomial F), q = p ^ k * r ∧ ¬ p ∣ r := by
  intro n
  induction n with
  | zero =>
    intro q hq hdeg
    refine ⟨0, q, by simp, ?_⟩
    rintro ⟨s, rfl⟩
    have hp0 : p ≠ 0 := hp.ne_zero
    have hs0 : s ≠ 0 := right_ne_zero_of_mul hq
    have hpdeg : 0 < p.natDegree := hp.natDegree_pos
    have hmul : (p * s).natDegree = p.natDegree + s.natDegree := Polynomial.natDegree_mul hp0 hs0
    omega
  | succ n ih =>
    intro q hq hdeg
    by_cases hdvd : p ∣ q
    · rcases hdvd with ⟨s, rfl⟩
      have hp0 : p ≠ 0 := hp.ne_zero
      have hs0 : s ≠ 0 := right_ne_zero_of_mul hq
      have hpdeg : 0 < p.natDegree := hp.natDegree_pos
      have hmul : (p * s).natDegree = p.natDegree + s.natDegree := Polynomial.natDegree_mul hp0 hs0
      have hsdeg : s.natDegree ≤ n := by omega
      rcases ih s hs0 hsdeg with ⟨k, r, hr, hnr⟩
      refine ⟨k + 1, r, ?_, hnr⟩
      rw [hr, pow_succ']
      ring
    · exact ⟨0, q, by simp, hdvd⟩

private lemma bezout_pow_pred {F : Type} [Field F] {p : Polynomial F} (hp : Irreducible p)
    {k : ℕ} (hk : 1 ≤ k) {q : Polynomial F} (hndvd : ¬ p ^ k ∣ q) :
    ∃ a b : Polynomial F, a * q + b * p ^ k = p ^ (k - 1) := by
  have hq : q ≠ 0 := by
    intro h0
    apply hndvd
    rw [h0]
    exact dvd_zero _
  rcases factor_prime_pow hp q.natDegree q hq le_rfl with ⟨j, s, rfl, hns⟩
  have hjk : j < k := by
    by_contra hle
    exact hndvd (dvd_mul_of_dvd_left (pow_dvd_pow p (not_lt.mp hle)) s)
  have hcop : IsCoprime s (p ^ (k - j)) := by
    have h1 : IsCoprime p s := hp.coprime_iff_not_dvd.mpr hns
    exact h1.pow_left.symm
  rcases hcop with ⟨a₀, b₀, hab⟩
  refine ⟨p ^ (k - 1 - j) * a₀, p ^ (k - 1 - j) * b₀, ?_⟩
  have hkj : k - j + j = k := Nat.sub_add_cancel (le_of_lt hjk)
  have hkj1 : k - 1 - j + j = k - 1 := Nat.sub_add_cancel (by omega)
  calc
    p ^ (k - 1 - j) * a₀ * (p ^ j * s) + p ^ (k - 1 - j) * b₀ * p ^ k
      = p ^ (k - 1 - j) * (a₀ * s * p ^ j + b₀ * (p ^ (k - j) * p ^ j)) := by
          rw [← pow_add, hkj]; ring
    _ = p ^ (k - 1 - j) * ((a₀ * s + b₀ * p ^ (k - j)) * p ^ j) := by ring
    _ = p ^ (k - 1 - j) * (1 * p ^ j) := by rw [hab]
    _ = p ^ (k - 1 - j + j) := by rw [one_mul, ← pow_add]
    _ = p ^ (k - 1) := by rw [hkj1]

private lemma aeval_comm_f {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (f : V →ₗ[F] V) (q : Polynomial F) (x : V) :
    Polynomial.aeval f q (f x) = f (Polynomial.aeval f q x) := by
  have h1 : Polynomial.aeval f (q * Polynomial.X) x = Polynomial.aeval f q (f x) := by
    rw [map_mul, Module.End.mul_apply, Polynomial.aeval_X]
  have h2 : Polynomial.aeval f (Polynomial.X * q) x = f (Polynomial.aeval f q x) := by
    rw [map_mul, Module.End.mul_apply, Polynomial.aeval_X]
  rw [← h1, mul_comm, h2]

private lemma ker_aeval_invariant {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (f : V →ₗ[F] V) (q : Polynomial F) :
    ∀ x ∈ LinearMap.ker (Polynomial.aeval f q), f x ∈ LinearMap.ker (Polynomial.aeval f q) := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [aeval_comm_f, hx, map_zero]

private lemma combine_compl {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {f : V →ₗ[F] V} {U W : Submodule F V}
    (hUW : IsCompl U W)
    (hU : ∀ x ∈ U, f x ∈ U) (hW : ∀ x ∈ W, f x ∈ W)
    (hΦU : HasSymSelfAdj F U (f.restrict hU))
    (hΦW : HasSymSelfAdj F W (f.restrict hW)) :
    HasSymSelfAdj F V f := by
  rcases hΦU with ⟨ΦU, hUsym, hUnd, hUsa⟩
  rcases hΦW with ⟨ΦW, hWsym, hWnd, hWsa⟩
  let e : V ≃ₗ[F] U × W := (Submodule.prodEquivOfIsCompl U W hUW).symm
  have he_symm : ∀ p : U × W, e.symm p = (p.1 : V) + (p.2 : V) := fun ⟨_, _⟩ => rfl
  have hef : ∀ x : V, e (f x) = (f.restrict hU (e x).1, f.restrict hW (e x).2) := by
    intro x
    apply e.symm.injective
    rw [e.symm_apply_apply, he_symm]
    have hx : x = ((e x).1 : V) + ((e x).2 : V) := (e.symm_apply_apply x).symm
    conv_lhs => rw [hx]
    rw [map_add]
    rfl
  let Φ : V →ₗ[F] V →ₗ[F] F :=
    LinearMap.mk₂ F (fun x y => ΦU (e x).1 (e y).1 + ΦW (e x).2 (e y).2)
      (fun x₁ x₂ y => by simp [map_add]; ring)
      (fun c x y => by simp [map_smul]; ring)
      (fun x y₁ y₂ => by simp [map_add]; ring)
      (fun c x y => by simp [map_smul]; ring)
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro x y
    change ΦU (e x).1 (e y).1 + ΦW (e x).2 (e y).2 = ΦU (e y).1 (e x).1 + ΦW (e y).2 (e x).2
    rw [hUsym, hWsym]
  · intro x hx
    have h1 : (e x).1 = 0 := by
      apply hUnd
      intro u
      have := hx (e.symm (u, 0))
      change ΦU (e x).1 (e (e.symm (u, 0))).1 + ΦW (e x).2 (e (e.symm (u, 0))).2 = 0 at this
      simpa using this
    have h2 : (e x).2 = 0 := by
      apply hWnd
      intro w
      have := hx (e.symm (0, w))
      change ΦU (e x).1 (e (e.symm (0, w))).1 + ΦW (e x).2 (e (e.symm (0, w))).2 = 0 at this
      simpa using this
    apply e.injective
    rw [map_zero]
    exact Prod.ext h1 h2
  · intro x y
    change ΦU (e (f x)).1 (e y).1 + ΦW (e (f x)).2 (e y).2 =
      ΦU (e x).1 (e (f y)).1 + ΦW (e x).2 (e (f y)).2
    rw [hef x, hef y]
    dsimp only
    rw [hUsa, hWsa]

private lemma exists_dual_ne_zero {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {w : V} (hw : w ≠ 0) : ∃ μ : V →ₗ[F] F, μ w ≠ 0 := by
  let S : Submodule F V := Submodule.span F {w}
  obtain ⟨H, hSH⟩ := Submodule.exists_isCompl S
  let e : V ≃ₗ[F] S × H := (Submodule.prodEquivOfIsCompl S H hSH).symm
  let g : S ≃ₗ[F] F := (LinearEquiv.toSpanNonzeroSingleton F V w hw).symm
  let μ : V →ₗ[F] F := g.toLinearMap.comp ((LinearMap.fst F S H).comp e.toLinearMap)
  refine ⟨μ, ?_⟩
  have hwS : w ∈ S := Submodule.subset_span (Set.mem_singleton w)
  have hew : e w = (⟨w, hwS⟩, 0) := by
    apply e.symm.injective
    rw [e.symm_apply_apply]
    change w = w + 0
    rw [add_zero]
  have hgw : g ⟨w, hwS⟩ = 1 := by
    apply g.symm.injective
    rw [g.symm_apply_apply]
    apply Subtype.ext
    change w = (1 : F) • w
    rw [one_smul]
  change g (e w).1 ≠ 0
  rw [hew, hgw]
  exact one_ne_zero

private lemma exists_sym_self_adj_aux {F : Type} [Field F] :
    ∀ (d : ℕ) (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (f : V →ₗ[F] V), Module.finrank F V = d → HasSymSelfAdj F V f := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro V _ _ _ f hdim
    by_cases hd : d = 0
    · subst hd
      have : Subsingleton V := Module.finrank_zero_iff.mp hdim
      exact ⟨0, fun _ _ => rfl, fun x _ => Subsingleton.elim x 0, fun _ _ => rfl⟩
    have hVnt : Nontrivial V := by
      by_contra hnt
      rw [not_nontrivial_iff_subsingleton] at hnt
      have := Module.finrank_zero_of_subsingleton (R := F) (M := V)
      omega
    let m : Polynomial F := minpoly F f
    have hint : IsIntegral F f := IsIntegral.of_finite F f
    have hm_monic : m.Monic := minpoly.monic hint
    have hm0 : m ≠ 0 := hm_monic.ne_zero
    have hm_aeval : Polynomial.aeval f m = 0 := minpoly.aeval F f
    have hm_pos : 0 < m.natDegree := by
      by_contra h0
      have hdeg0 : m.natDegree = 0 := by omega
      have hm1 : m = 1 := Polynomial.eq_one_of_monic_natDegree_zero hm_monic hdeg0
      have h10 : (1 : Module.End F V) = 0 := by
        rw [hm1, map_one] at hm_aeval
        exact hm_aeval
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      have : v = 0 := by
        have := LinearMap.congr_fun h10 v
        simpa using this
      exact hv this
    have hm_deg_pos : 0 < m.degree := by
      rw [Polynomial.degree_eq_natDegree hm0]
      exact_mod_cast hm_pos
    obtain ⟨p₀, hp₀_irr, hp₀_dvd⟩ := Polynomial.exists_irreducible_of_degree_pos hm_deg_pos
    let p : Polynomial F := Polynomial.C (p₀.leadingCoeff⁻¹) * p₀
    have hp₀_lc : p₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp₀_irr.ne_zero
    have hCunit : IsUnit (Polynomial.C (p₀.leadingCoeff⁻¹)) :=
      Polynomial.isUnit_C.mpr (inv_ne_zero hp₀_lc).isUnit
    have hp_assoc : Associated p₀ p := by
      refine ⟨hCunit.unit, ?_⟩
      simp [p, mul_comm]
    have hp_irr : Irreducible p := hp_assoc.irreducible hp₀_irr
    have hp_monic : p.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      exact inv_mul_cancel₀ hp₀_lc
    have hp_dvd : p ∣ m := hp_assoc.dvd_iff_dvd_left.mp hp₀_dvd
    have hp_pos : 0 < p.natDegree := hp_irr.natDegree_pos
    rcases factor_prime_pow hp_irr m.natDegree m hm0 le_rfl with ⟨k, r, hmr, hnr⟩
    have hk : 1 ≤ k := by
      by_contra hk0
      have hkz : k = 0 := by omega
      rw [hkz, pow_zero, one_mul] at hmr
      rw [hmr] at hp_dvd
      exact hnr hp_dvd
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmr
      exact hm0 hmr
    have hpk0 : p ^ k ≠ 0 := pow_ne_zero k hp_irr.ne_zero
    by_cases hrdeg : r.natDegree = 0
    · -- Subcase B: m = p ^ k
      have hr1 : r = 1 := by
        have hlc : r.leadingCoeff = 1 := by
          have := congrArg Polynomial.leadingCoeff hmr
          rw [hm_monic.leadingCoeff, Polynomial.leadingCoeff_mul,
            (hp_monic.pow k).leadingCoeff, one_mul] at this
          exact this.symm
        rw [Polynomial.leadingCoeff, hrdeg] at hlc
        rw [Polynomial.eq_C_of_natDegree_eq_zero hrdeg, hlc, map_one]
      have hmpk : m = p ^ k := by simpa [hr1] using hmr
      have haeval_pred_ne : Polynomial.aeval f (p ^ (k - 1)) ≠ 0 := by
        intro h0
        have hdvd : m ∣ p ^ (k - 1) := minpoly.dvd F f h0
        rw [hmpk] at hdvd
        have hle := Polynomial.natDegree_le_of_dvd hdvd (pow_ne_zero (k - 1) hp_irr.ne_zero)
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow] at hle
        have : k ≤ k - 1 := Nat.le_of_mul_le_mul_right hle hp_pos
        omega
      have hv_exists : ∃ v : V, Polynomial.aeval f (p ^ (k - 1)) v ≠ 0 := by
        by_contra hall
        apply haeval_pred_ne
        ext v
        exact not_ne_iff.mp (fun h => hall ⟨v, h⟩)
      rcases hv_exists with ⟨v, hw₀⟩
      let w₀ : V := Polynomial.aeval f (p ^ (k - 1)) v
      obtain ⟨μ, hμw₀⟩ := exists_dual_ne_zero (F := F) hw₀
      let φ : Polynomial F →ₗ[F] V :=
        { toFun := fun q => Polynomial.aeval f q v
          map_add' := fun q₁ q₂ => by simp
          map_smul' := fun c q => by simp }
      let W : Submodule F V := LinearMap.range φ
      have hφ_ker_dvd : ∀ q : Polynomial F, φ q = 0 ↔ p ^ k ∣ q := by
        intro q
        constructor
        · intro hq0
          by_contra hndvd
          rcases bezout_pow_pred hp_irr hk hndvd with ⟨a, b, hab⟩
          have h1 : w₀ = Polynomial.aeval f (a * q + b * p ^ k) v := by
            simp [w₀, hab]
          rw [map_add, LinearMap.add_apply, map_mul, map_mul,
            Module.End.mul_apply, Module.End.mul_apply] at h1
          have hq0' : Polynomial.aeval f q v = 0 := hq0
          have hpk_aeval : Polynomial.aeval f (p ^ k) = 0 := by rw [← hmpk]; exact hm_aeval
          rw [hq0', hpk_aeval, LinearMap.zero_apply, map_zero, map_zero, add_zero] at h1
          exact hw₀ h1
        · rintro ⟨s, rfl⟩
          change Polynomial.aeval f (p ^ k * s) v = 0
          rw [map_mul, ← hmpk, hm_aeval, zero_mul, LinearMap.zero_apply]
      let Ψ : Polynomial F →ₗ[F] (V →ₗ[F] F) :=
        LinearMap.mk₂ F (fun q x => μ (Polynomial.aeval f q x))
          (fun q₁ q₂ x => by simp)
          (fun c q x => by simp)
          (fun q x₁ x₂ => by simp)
          (fun c q x => by simp)
      have hker_le : LinearMap.ker φ ≤ LinearMap.ker Ψ := by
        intro q hq
        rw [LinearMap.mem_ker] at hq ⊢
        rcases (hφ_ker_dvd q).mp hq with ⟨s, rfl⟩
        ext x
        change μ (Polynomial.aeval f (p ^ k * s) x) = 0
        rw [map_mul, ← hmpk, hm_aeval, zero_mul, LinearMap.zero_apply, map_zero]
      let eW : (Polynomial F ⧸ LinearMap.ker φ) ≃ₗ[F] W := φ.quotKerEquivRange
      let Ψbar : (Polynomial F ⧸ LinearMap.ker φ) →ₗ[F] (V →ₗ[F] F) :=
        (LinearMap.ker φ).liftQ Ψ hker_le
      let π : V →ₗ[F] (W →ₗ[F] F) := (Ψbar.comp eW.symm.toLinearMap).flip
      have hπ_apply : ∀ (x : V) (q : Polynomial F),
          π x ⟨φ q, ⟨q, rfl⟩⟩ = μ (Polynomial.aeval f q x) := by
        intro x q
        have hmk : eW (Submodule.Quotient.mk q) = ⟨φ q, ⟨q, rfl⟩⟩ :=
          Subtype.ext (LinearMap.quotKerEquivRange_apply_mk φ q)
        have hsymm : eW.symm ⟨φ q, ⟨q, rfl⟩⟩ = Submodule.Quotient.mk q := by
          rw [← hmk, eW.symm_apply_apply]
        change Ψbar (eW.symm ⟨φ q, ⟨q, rfl⟩⟩) x = μ (Polynomial.aeval f q x)
        rw [hsymm]
        rfl
      have hW_inv : ∀ u ∈ W, f u ∈ W := by
        rintro _ ⟨q, rfl⟩
        refine ⟨Polynomial.X * q, ?_⟩
        change Polynomial.aeval f (Polynomial.X * q) v = f (Polynomial.aeval f q v)
        rw [map_mul, Module.End.mul_apply, Polynomial.aeval_X]
      have hπ_sa : ∀ (x : V) (u : W), π (f x) u = π x (f.restrict hW_inv u) := by
        intro x u
        rcases u with ⟨u, q, rfl⟩
        have hfu : f.restrict hW_inv ⟨φ q, ⟨q, rfl⟩⟩ = ⟨φ (Polynomial.X * q), ⟨Polynomial.X * q, rfl⟩⟩ := by
          apply Subtype.ext
          change f (Polynomial.aeval f q v) = Polynomial.aeval f (Polynomial.X * q) v
          rw [map_mul, Module.End.mul_apply, Polynomial.aeval_X]
        rw [hfu, hπ_apply, hπ_apply]
        congr 1
        rw [aeval_comm_f, map_mul, Module.End.mul_apply, Polynomial.aeval_X]
      let K : Submodule F V := LinearMap.ker π
      have hK_inv : ∀ x ∈ K, f x ∈ K := by
        intro x hx
        rw [LinearMap.mem_ker] at hx ⊢
        ext u
        rw [hπ_sa, hx]
        rfl
      have hWK_inf : W ⊓ K = ⊥ := by
        rw [eq_bot_iff]
        intro u hu
        rcases hu with ⟨⟨q, rfl⟩, huK⟩
        rw [Submodule.mem_bot]
        by_contra hne
        have hndvd : ¬ p ^ k ∣ q := fun hdvd => hne ((hφ_ker_dvd q).mpr hdvd)
        rcases bezout_pow_pred hp_irr hk hndvd with ⟨a, b, hab⟩
        have h0 : π (φ q) ⟨φ a, ⟨a, rfl⟩⟩ = 0 := by
          rw [LinearMap.mem_ker.mp huK]
          rfl
        rw [hπ_apply] at h0
        have heq : Polynomial.aeval f a (φ q) = w₀ := by
          change Polynomial.aeval f a (Polynomial.aeval f q v) = Polynomial.aeval f (p ^ (k - 1)) v
          rw [← hab, map_add, LinearMap.add_apply, map_mul, map_mul,
            Module.End.mul_apply, Module.End.mul_apply]
          have hpk_aeval : Polynomial.aeval f (p ^ k) = 0 := by rw [← hmpk]; exact hm_aeval
          rw [hpk_aeval, LinearMap.zero_apply, map_zero, add_zero]
        rw [heq] at h0
        exact hμw₀ h0
      have hWK_sup : W ⊔ K = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq W K
        rw [hWK_inf, finrank_bot, add_zero] at h1
        have h2 : Module.finrank F (LinearMap.range π) + Module.finrank F K = Module.finrank F V :=
          LinearMap.finrank_range_add_finrank_ker π
        have h3 : Module.finrank F (LinearMap.range π) ≤ Module.finrank F (W →ₗ[F] F) :=
          Submodule.finrank_le (LinearMap.range π)
        have h4 : Module.finrank F (W →ₗ[F] F) = Module.finrank F W := by
          rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
        have h5 : Module.finrank F ↥(W ⊔ K) ≤ Module.finrank F V := Submodule.finrank_le (W ⊔ K)
        omega
      have hWK_compl : IsCompl W K := isCompl_iff.mpr ⟨disjoint_iff.mpr hWK_inf, codisjoint_iff.mpr hWK_sup⟩
      have hΦW : HasSymSelfAdj F W (f.restrict hW_inv) := by
        refine ⟨π.comp W.subtype, ?_, ?_, ?_⟩
        · rintro ⟨_, q₁, rfl⟩ ⟨_, q₂, rfl⟩
          change π (φ q₁) ⟨φ q₂, ⟨q₂, rfl⟩⟩ = π (φ q₂) ⟨φ q₁, ⟨q₁, rfl⟩⟩
          rw [hπ_apply, hπ_apply]
          congr 1
          change Polynomial.aeval f q₂ (Polynomial.aeval f q₁ v) =
            Polynomial.aeval f q₁ (Polynomial.aeval f q₂ v)
          rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]
        · intro u hu
          have huK : (u : V) ∈ K := by
            rw [LinearMap.mem_ker]
            ext w
            exact hu w
          have huWK : (u : V) ∈ W ⊓ K := ⟨u.2, huK⟩
          rw [hWK_inf, Submodule.mem_bot] at huWK
          exact Subtype.ext huWK
        · intro u₁ u₂
          change π (f (u₁ : V)) u₂ = π (u₁ : V) (f.restrict hW_inv u₂)
          exact hπ_sa u₁ u₂
      have hv_ne : v ≠ 0 := by
        intro hv0
        apply hw₀
        rw [hv0, map_zero]
      have hvW : v ∈ W := ⟨1, by change Polynomial.aeval f 1 v = v; simp⟩
      have hW_pos : 0 < Module.finrank F W := by
        by_contra h0
        have hW0 : Module.finrank F W = 0 := by omega
        have : Subsingleton W := Module.finrank_zero_iff.mp hW0
        have : (⟨v, hvW⟩ : W) = 0 := Subsingleton.elim _ _
        exact hv_ne (congrArg Subtype.val this)
      have hK_lt : Module.finrank F K < d := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq W K
        rw [hWK_inf, hWK_sup, finrank_bot, finrank_top, add_zero] at h1
        omega
      have hΦK : HasSymSelfAdj F K (f.restrict hK_inv) :=
        ih (Module.finrank F K) hK_lt K (f.restrict hK_inv) rfl
      exact combine_compl hWK_compl hW_inv hK_inv hΦW hΦK
    · -- Subcase A: 1 ≤ r.natDegree
      have hr_pos : 0 < r.natDegree := Nat.pos_of_ne_zero hrdeg
      have hcop : IsCoprime (p ^ k) r := (hp_irr.coprime_iff_not_dvd.mpr hnr).pow_left
      let U : Submodule F V := LinearMap.ker (Polynomial.aeval f (p ^ k))
      let W : Submodule F V := LinearMap.ker (Polynomial.aeval f r)
      rcases hcop with ⟨a, b, hab⟩
      have hUW_inf : U ⊓ W = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        rcases Submodule.mem_inf.mp hx with ⟨hxU, hxW⟩
        rw [Submodule.mem_bot]
        rw [LinearMap.mem_ker] at hxU hxW
        calc
          x = Polynomial.aeval f (1 : Polynomial F) x := by simp
          _ = Polynomial.aeval f (a * p ^ k + b * r) x := by rw [hab]
          _ = Polynomial.aeval f a (Polynomial.aeval f (p ^ k) x) +
              Polynomial.aeval f b (Polynomial.aeval f r x) := by
                rw [map_add, LinearMap.add_apply, map_mul, map_mul,
                  Module.End.mul_apply, Module.End.mul_apply]
          _ = 0 := by rw [hxU, hxW, map_zero, map_zero, add_zero]
      have hUW_sup : U ⊔ W = ⊤ := by
        rw [eq_top_iff]
        intro x _
        let u : V := Polynomial.aeval f (b * r) x
        let w : V := Polynomial.aeval f (a * p ^ k) x
        have huU : u ∈ U := by
          rw [LinearMap.mem_ker]
          change Polynomial.aeval f (p ^ k) (Polynomial.aeval f (b * r) x) = 0
          rw [← Module.End.mul_apply, ← map_mul]
          have heq : p ^ k * (b * r) = b * m := by rw [hmr]; ring
          rw [heq, map_mul, hm_aeval, mul_zero, LinearMap.zero_apply]
        have hwW : w ∈ W := by
          rw [LinearMap.mem_ker]
          change Polynomial.aeval f r (Polynomial.aeval f (a * p ^ k) x) = 0
          rw [← Module.End.mul_apply, ← map_mul]
          have heq : r * (a * p ^ k) = a * m := by rw [hmr]; ring
          rw [heq, map_mul, hm_aeval, mul_zero, LinearMap.zero_apply]
        have hxw : x = u + w := by
          calc
            x = Polynomial.aeval f (1 : Polynomial F) x := by simp
            _ = Polynomial.aeval f (b * r + a * p ^ k) x := by rw [add_comm, hab]
            _ = u + w := by rw [map_add, LinearMap.add_apply]
        rw [hxw]
        exact Submodule.add_mem_sup huU hwW
      have hUW_compl : IsCompl U W := isCompl_iff.mpr ⟨disjoint_iff.mpr hUW_inf, codisjoint_iff.mpr hUW_sup⟩
      have hU_inv : ∀ x ∈ U, f x ∈ U := ker_aeval_invariant f (p ^ k)
      have hW_inv : ∀ x ∈ W, f x ∈ W := ker_aeval_invariant f r
      have hdeg_sum : m.natDegree = (p ^ k).natDegree + r.natDegree := by
        rw [hmr, Polynomial.natDegree_mul hpk0 hr0]
      have hpk_pos : 0 < (p ^ k).natDegree := by
        rw [Polynomial.natDegree_pow]
        exact Nat.mul_pos (by omega) hp_pos
      have hU_ne : U ≠ ⊥ := by
        intro hUbot
        rw [hUbot, bot_sup_eq] at hUW_sup
        have hfr : Polynomial.aeval f r = 0 := by
          ext x
          have hxW : x ∈ W := by rw [hUW_sup]; trivial
          exact LinearMap.mem_ker.mp hxW
        have hdvd : m ∣ r := minpoly.dvd F f hfr
        have hle := Polynomial.natDegree_le_of_dvd hdvd hr0
        omega
      have hW_ne : W ≠ ⊥ := by
        intro hWbot
        rw [hWbot, sup_bot_eq] at hUW_sup
        have hfpk : Polynomial.aeval f (p ^ k) = 0 := by
          ext x
          have hxU : x ∈ U := by rw [hUW_sup]; trivial
          exact LinearMap.mem_ker.mp hxU
        have hdvd : m ∣ p ^ k := minpoly.dvd F f hfpk
        have hle := Polynomial.natDegree_le_of_dvd hdvd hpk0
        omega
      have hU_pos : 0 < Module.finrank F U := by
        by_contra h0
        have hU0 : Module.finrank F U = 0 := by omega
        have : Subsingleton U := Module.finrank_zero_iff.mp hU0
        apply hU_ne
        rw [eq_bot_iff]
        intro x hx
        rw [Submodule.mem_bot]
        exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : U) 0)
      have hW_pos : 0 < Module.finrank F W := by
        by_contra h0
        have hW0 : Module.finrank F W = 0 := by omega
        have : Subsingleton W := Module.finrank_zero_iff.mp hW0
        apply hW_ne
        rw [eq_bot_iff]
        intro x hx
        rw [Submodule.mem_bot]
        exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : W) 0)
      have hdim_sum : Module.finrank F U + Module.finrank F W = d := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq U W
        rw [hUW_inf, hUW_sup, finrank_bot, finrank_top, add_zero] at h1
        omega
      have hU_lt : Module.finrank F U < d := by omega
      have hW_lt : Module.finrank F W < d := by omega
      have hΦU : HasSymSelfAdj F U (f.restrict hU_inv) :=
        ih (Module.finrank F U) hU_lt U (f.restrict hU_inv) rfl
      have hΦW : HasSymSelfAdj F W (f.restrict hW_inv) :=
        ih (Module.finrank F W) hW_lt W (f.restrict hW_inv) rfl
      exact combine_compl hUW_compl hU_inv hW_inv hΦU hΦW

theorem matrix_similar_transpose {F : Type} [Field F] (n : ℕ) (C : Matrix (Fin n) (Fin n) F) :
    ∃ Q : Matrix (Fin n) (Fin n) F, IsUnit Q ∧ Q * C = C.transpose * Q := by
  obtain ⟨Φ, hsym, hnd, hsa⟩ :=
    exists_sym_self_adj_aux (Module.finrank F (Fin n → F)) (Fin n → F) C.mulVecLin rfl
  let Q : Matrix (Fin n) (Fin n) F := fun i j => Φ (Pi.single i 1) (Pi.single j 1)
  have hpi_sum : ∀ x : Fin n → F, x = ∑ j : Fin n, x j • Pi.single j (1 : F) := by
    intro x
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hQmulVec : ∀ (y : Fin n → F) (i : Fin n), Q.mulVec y i = Φ (Pi.single i 1) y := by
    intro y i
    conv_rhs => rw [hpi_sum y]
    rw [map_sum]
    simp only [Matrix.mulVec, dotProduct, Q, map_smul, smul_eq_mul, mul_comm]
  have hQ_inj : Function.Injective Q.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    apply hnd
    intro x
    rw [hsym, hpi_sum x, map_sum]
    simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    apply Finset.sum_eq_zero
    intro i _
    have hi : Φ (Pi.single i 1) y = 0 := by
      rw [← hQmulVec]
      exact congrFun hy i
    rw [hi, mul_zero]
  let e : (Fin n → F) ≃ₗ[F] (Fin n → F) := LinearEquiv.ofInjectiveEndo Q.mulVecLin hQ_inj
  let Qinv : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' e.symm.toLinearMap
  have hQ_unit : IsUnit Q := by
    rw [isUnit_iff_exists]
    refine ⟨Qinv, ?_, ?_⟩
    · apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one]
      have hQinv : Matrix.toLin' Qinv = e.symm.toLinearMap := Matrix.toLin'_toMatrix' _
      rw [hQinv]
      apply LinearMap.ext
      intro x
      change e (e.symm x) = x
      exact e.apply_symm_apply x
    · apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one]
      have hQinv : Matrix.toLin' Qinv = e.symm.toLinearMap := Matrix.toLin'_toMatrix' _
      rw [hQinv]
      apply LinearMap.ext
      intro x
      change e.symm (e x) = x
      exact e.symm_apply_apply x
  refine ⟨Q, hQ_unit, ?_⟩
  ext i j
  have hCcol : ∀ k, C.mulVec (Pi.single j 1) k = C k j := by
    intro k
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hCcol_i : ∀ k, C.mulVec (Pi.single i 1) k = C k i := by
    intro k
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hLHS : (Q * C) i j = Φ (Pi.single i 1) (C.mulVec (Pi.single j 1)) := by
    rw [← hQmulVec, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hCcol]
  have hRHS : (C.transpose * Q) i j = Φ (C.mulVec (Pi.single i 1)) (Pi.single j 1) := by
    rw [Matrix.mul_apply]
    conv_rhs => rw [hpi_sum (C.mulVec (Pi.single i 1))]
    rw [map_sum]
    simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Matrix.transpose_apply, hCcol_i, Q]
  rw [hLHS, hRHS]
  exact (hsa (Pi.single i 1) (Pi.single j 1)).symm

end MO21544_B

namespace MO21544_C

open Polynomial

private lemma exists_linearMap_vanish_of_not_mem {F : Type} [Field F] {M : Type}
    [AddCommGroup M] [Module F M] (S : Submodule F M) {v : M} (hv : v ∉ S) :
    ∃ ν : M →ₗ[F] F, (∀ s ∈ S, ν s = 0) ∧ ν v ≠ 0 := by
  let w : M ⧸ S := S.mkQ v
  have hw : w ≠ 0 := by
    intro h
    exact hv ((Submodule.Quotient.mk_eq_zero S).mp h)
  let b := Module.Basis.ofVectorSpace F (M ⧸ S)
  have hrepr : b.repr w ≠ 0 := by
    intro h
    exact hw (b.repr.map_eq_zero_iff.mp h)
  obtain ⟨i, hi⟩ : ∃ i, b.repr w i ≠ 0 := by
    by_contra h
    push Not at h
    exact hrepr (Finsupp.ext h)
  refine ⟨(b.coord i).comp S.mkQ, ?_, ?_⟩
  · intro s hs
    simp [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hs]
  · simpa [w, Module.Basis.coord_apply] using hi

private lemma reverse_eq_pow_mul_aeval {F : Type} [Field F] {R : Type} [CommRing R]
    [Algebra F R] {t ti : R} (ht : t * ti = 1) (q : F[X]) :
    t ^ q.natDegree * aeval ti q = aeval t q.reverse := by
  set d := q.natDegree
  have h1 : aeval ti q = ∑ i ∈ Finset.range (d + 1), q.coeff i • ti ^ i :=
    aeval_eq_sum_range ti
  have h2 : aeval t q.reverse = ∑ i ∈ Finset.range (d + 1), q.reverse.coeff i • t ^ i := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le q.reverse_natDegree_le)]
  rw [h1, h2, Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun i => q.reverse.coeff i • t ^ i) (d + 1)]
  apply Finset.sum_congr rfl
  intro i hi
  have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub_eq : d + 1 - 1 - i = d - i := by omega
  rw [hsub_eq, q.coeff_reverse, revAt_le (Nat.sub_le d i), Nat.sub_sub_self hi_le]
  rw [mul_smul_comm]
  congr 1
  have hpow : t ^ d = t ^ (d - i) * t ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi_le]
  rw [hpow, mul_assoc, ← mul_pow, ht, one_pow, mul_one]

private lemma eq_X_add_one_of_dvd {F : Type} [Field F] {p : F[X]}
    (hp_monic : p.Monic) (hp_irred : Irreducible p) (hdvd : p ∣ X + 1) :
    p = X + 1 := by
  rcases hdvd with ⟨q, hq⟩
  have hX1_monic : (X + 1 : F[X]).Monic := monic_X_add_C 1
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact hX1_monic.ne_zero hq
  have hp_deg : p.natDegree ≠ 0 := by
    intro h0
    have h1 : p = 1 := by
      have hC := eq_C_of_natDegree_eq_zero h0
      have hlc : p.coeff 0 = 1 := by
        simpa [leadingCoeff, h0] using hp_monic.leadingCoeff
      rw [hC, hlc, map_one]
    exact hp_irred.not_isUnit (h1 ▸ isUnit_one)
  have hdeg : (X + 1 : F[X]).natDegree = p.natDegree + q.natDegree := by
    rw [hq, natDegree_mul hp_monic.ne_zero hq0]
  have hX1_deg : (X + 1 : F[X]).natDegree = 1 := natDegree_X_add_C 1
  have hq_deg : q.natDegree = 0 := by omega
  have hq_lc : q.leadingCoeff = 1 := by
    have h1 := hX1_monic.leadingCoeff
    rw [hq, leadingCoeff_mul, hp_monic.leadingCoeff, one_mul] at h1
    exact h1
  have hq1 : q = 1 := by
    have hC := eq_C_of_natDegree_eq_zero hq_deg
    have hc : q.coeff 0 = 1 := by
      simpa [leadingCoeff, hq_deg] using hq_lc
    rw [hC, hc, map_one]
  rw [hq, hq1, mul_one]

private lemma nilpotent_parity_ne_aeval {F : Type} [Field F] {R : Type} [CommRing R]
    [Algebra F R] {t ti N x : R} {k s : ℕ}
    (hk : 1 ≤ k) (ht : t * ti = 1) (hx : x = ti * N ^ 2)
    (hNk : N ^ k = 0) (hNk1 : N ^ (k - 1) ≠ 0)
    (hpar : ∀ j : ℕ, 2 * j + s ≠ k - 1) (q : F[X]) :
    N ^ (k - 1) ≠ N ^ s * aeval x q := by
  classical
  intro heq
  have hNge : ∀ r : ℕ, k ≤ r → N ^ r = 0 := by
    intro r hr
    have hsplit : r = k + (r - k) := by omega
    rw [hsplit, pow_add, hNk, zero_mul]
  have hterm : ∀ j : ℕ, N ^ s * x ^ j = ti ^ j * N ^ (2 * j + s) := by
    intro j
    rw [hx, mul_pow, ← pow_mul]
    ring
  have hsum : N ^ (k - 1) =
      ∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j • (ti ^ j * N ^ (2 * j + s)) := by
    rw [heq, aeval_eq_sum_range, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_smul_comm, hterm]
  let S := (Finset.range (q.natDegree + 1)).filter (fun j => q.coeff j ≠ 0 ∧ 2 * j + s < k)
  have hsumS : N ^ (k - 1) = ∑ j ∈ S, q.coeff j • (ti ^ j * N ^ (2 * j + s)) := by
    rw [hsum]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj hjS
    simp only [Finset.mem_filter, hj, true_and, not_and, not_lt] at hjS
    by_cases hc : q.coeff j = 0
    · rw [hc, zero_smul]
    · rw [hNge (2 * j + s) (hjS hc), mul_zero, smul_zero]
  by_cases hSne : S.Nonempty
  · let j₀ := S.min' hSne
    have hj₀ : j₀ ∈ S := Finset.min'_mem S hSne
    have hj₀_props : q.coeff j₀ ≠ 0 ∧ 2 * j₀ + s < k := (Finset.mem_filter.mp hj₀).2
    have hlt : 2 * j₀ + s < k - 1 := by
      have hne := hpar j₀
      omega
    let e := (k - 1) - (2 * j₀ + s)
    have he1 : 1 ≤ e := by omega
    have he_add : 2 * j₀ + s + e = k - 1 := by omega
    have hmul : N ^ (k - 1) * N ^ e =
        ∑ j ∈ S, q.coeff j • (ti ^ j * N ^ (2 * j + s + e)) := by
      rw [hsumS, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_mul_assoc, mul_assoc, ← pow_add]
    have hlhs : N ^ (k - 1) * N ^ e = 0 := by
      rw [← pow_add]
      exact hNge (k - 1 + e) (by omega)
    have hrhs : (∑ j ∈ S, q.coeff j • (ti ^ j * N ^ (2 * j + s + e))) =
        q.coeff j₀ • (ti ^ j₀ * N ^ (k - 1)) := by
      rw [Finset.sum_eq_single_of_mem j₀ hj₀]
      · rw [he_add]
      · intro j hj hne
        have hle : j₀ ≤ j := Finset.min'_le S j hj
        have hge : k ≤ 2 * j + s + e := by omega
        rw [hNge (2 * j + s + e) hge, mul_zero, smul_zero]
    have hzero : q.coeff j₀ • (ti ^ j₀ * N ^ (k - 1)) = 0 := by
      rw [← hrhs, ← hmul, hlhs]
    have hti_zero : ti ^ j₀ * N ^ (k - 1) = 0 := by
      have := congrArg (fun u => (q.coeff j₀)⁻¹ • u) hzero
      simpa [smul_smul, inv_mul_cancel₀ hj₀_props.1] using this
    have hcontr : N ^ (k - 1) = 0 := by
      calc N ^ (k - 1) = 1 ^ j₀ * N ^ (k - 1) := by rw [one_pow, one_mul]
        _ = (t * ti) ^ j₀ * N ^ (k - 1) := by rw [ht]
        _ = t ^ j₀ * (ti ^ j₀ * N ^ (k - 1)) := by rw [mul_pow, mul_assoc]
        _ = t ^ j₀ * 0 := by rw [hti_zero]
        _ = 0 := mul_zero _
    exact hNk1 hcontr
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.sum_empty] at hsumS
    exact hNk1 hsumS

theorem exists_involution_functional
    {F : Type} [Field F] (p : F[X]) (k : ℕ)
    (hp_monic : p.Monic) (hp_irred : Irreducible p) (hp0 : p.eval 0 ≠ 0)
    (hp_rec : p.reverse = C (p.eval 0) * p) (hk : 1 ≤ k)
    (t_inv : F[X]) (ht_inv : p ^ k ∣ X * t_inv - 1) :
    ∃ (ε : F) (δ : F[X]) (μ : F[X] →ₗ[F] F),
      (ε = 1 ∨ ε = -1) ∧
      (δ = 1 ∨ δ = X) ∧
      (∀ q : F[X], p ^ k ∣ q → μ q = 0) ∧
      (∀ z : F[X], μ (ε • (δ * z)) = μ (X * z.comp t_inv)) ∧
      (∃ c : F[X], μ (c * p ^ (k - 1)) ≠ 0) := by
  have _ := hp0
  let I : Ideal F[X] := Ideal.span ({p ^ k} : Set F[X])
  let R := F[X] ⧸ I
  let mk : F[X] →ₐ[F] R := Ideal.Quotient.mkₐ F I
  have hmk_zero_iff : ∀ q : F[X], mk q = 0 ↔ p ^ k ∣ q := by
    intro q
    change Ideal.Quotient.mk I q = 0 ↔ p ^ k ∣ q
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  let t : R := mk X
  let ti : R := mk t_inv
  let pk1 : R := mk (p ^ (k - 1))
  have ht_ti : t * ti = 1 := by
    have h0 : mk (X * t_inv - 1) = 0 := (hmk_zero_iff _).mpr ht_inv
    rw [map_sub, map_mul, map_one] at h0
    exact sub_eq_zero.mp h0
  have hti_t : ti * t = 1 := by
    rw [mul_comm, ht_ti]
  have hpk1_ne : pk1 ≠ 0 := by
    intro h0
    have hdvd : p ^ k ∣ p ^ (k - 1) := (hmk_zero_iff _).mp h0
    have hpow : p ^ k = p ^ (k - 1) * p := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [hpow] at hdvd
    rcases hdvd with ⟨q, hq⟩
    have h1 : p ^ (k - 1) * 1 = p ^ (k - 1) * (p * q) := by
      rw [mul_one, ← mul_assoc]
      exact hq
    have hpq : 1 = p * q := mul_left_cancel₀ (pow_ne_zero _ hp_monic.ne_zero) h1
    exact hp_irred.not_isUnit (isUnit_iff_exists_inv.mpr ⟨q, hpq.symm⟩)
  have haeval_ti : ∀ q : F[X], aeval ti q = mk (q.comp t_inv) := by
    have hhom : aeval ti = mk.comp (aeval t_inv) := by
      apply Polynomial.algHom_ext
      simp [ti]
    intro q
    have h := AlgHom.congr_fun hhom q
    change aeval ti q = mk (q.eval₂ C t_inv)
    simpa [AlgHom.comp_apply, aeval_def] using h
  have hker : ∀ q ∈ I, aeval ti q = 0 := by
    intro q hq
    rw [Ideal.mem_span_singleton] at hq
    rcases hq with ⟨r, rfl⟩
    rw [map_mul, map_pow]
    have hrev : t ^ p.natDegree * aeval ti p = aeval t p.reverse :=
      reverse_eq_pow_mul_aeval ht_ti p
    have haeval_t : ∀ s : F[X], aeval t s = mk s := by
      have hhom : aeval t = mk := by
        apply Polynomial.algHom_ext
        simp [t]
      exact AlgHom.congr_fun hhom
    rw [haeval_t, hp_rec, map_mul] at hrev
    have hp_ti : aeval ti p = ti ^ p.natDegree * mk (C (p.eval 0)) * mk p := by
      calc aeval ti p = 1 ^ p.natDegree * aeval ti p := by rw [one_pow, one_mul]
        _ = (ti * t) ^ p.natDegree * aeval ti p := by rw [hti_t]
        _ = ti ^ p.natDegree * (t ^ p.natDegree * aeval ti p) := by rw [mul_pow, mul_assoc]
        _ = ti ^ p.natDegree * (mk (C (p.eval 0)) * mk p) := by rw [hrev]
        _ = ti ^ p.natDegree * mk (C (p.eval 0)) * mk p := by rw [mul_assoc]
    have hpk_zero : (mk p) ^ k = 0 := by
      rw [← map_pow]
      exact (hmk_zero_iff _).mpr dvd_rfl
    rw [hp_ti, mul_pow, hpk_zero, mul_zero, zero_mul]
  let σ : R →ₐ[F] R := Ideal.Quotient.liftₐ I (aeval ti) hker
  have hσ_mk : ∀ q : F[X], σ (mk q) = mk (q.comp t_inv) := by
    intro q
    change aeval ti q = mk (q.comp t_inv)
    exact haeval_ti q
  have hσ_t : σ t = ti := by
    change aeval ti X = ti
    simp
  have hσ_ti : σ ti = t := by
    have h1 : σ ti * σ t = 1 := by
      rw [← map_mul, hti_t, map_one]
    rw [hσ_t] at h1
    calc σ ti = σ ti * (ti * t) := by rw [hti_t, mul_one]
      _ = (σ ti * ti) * t := by rw [mul_assoc]
      _ = 1 * t := by rw [h1]
      _ = t := one_mul t
  have hσ_invol : ∀ x : R, σ (σ x) = x := by
    have hhom : (σ.comp σ).comp mk = mk := by
      apply Polynomial.algHom_ext
      simp [t, hσ_t, hσ_ti]
    intro x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact AlgHom.congr_fun hhom q
  let L_minus : R →ₗ[F] R := LinearMap.id - σ.toLinearMap
  let L_plus : R →ₗ[F] R := LinearMap.id + σ.toLinearMap
  let L_one : R →ₗ[F] R := LinearMap.id - (LinearMap.mulLeft F t).comp σ.toLinearMap
  let S_minus : Submodule F R := LinearMap.range L_minus
  let S_plus : Submodule F R := LinearMap.range L_plus
  let S_one : Submodule F R := LinearMap.range L_one
  have from_not_mem_minus : pk1 ∉ S_minus →
      ∃ (ε : F) (δ : F[X]) (μ : F[X] →ₗ[F] F),
        (ε = 1 ∨ ε = -1) ∧ (δ = 1 ∨ δ = X) ∧
        (∀ q : F[X], p ^ k ∣ q → μ q = 0) ∧
        (∀ z : F[X], μ (ε • (δ * z)) = μ (X * z.comp t_inv)) ∧
        (∃ c : F[X], μ (c * p ^ (k - 1)) ≠ 0) := by
    intro hnot
    obtain ⟨ν, hν0, hν1⟩ := exists_linearMap_vanish_of_not_mem S_minus hnot
    have hν_inv : ∀ x : R, ν (σ x) = ν x := by
      intro x
      have hx : ν (x - σ x) = 0 := hν0 (x - σ x) ⟨x, rfl⟩
      rw [map_sub] at hx
      exact (sub_eq_zero.mp hx).symm
    let μ : F[X] →ₗ[F] F := (ν.comp (LinearMap.mulLeft F ti)).comp mk.toLinearMap
    refine ⟨1, X, μ, Or.inl rfl, Or.inr rfl, ?_, ?_, ⟨X, ?_⟩⟩
    · intro q hq
      change ν (ti * mk q) = 0
      rw [(hmk_zero_iff q).mpr hq, mul_zero, map_zero]
    · intro z
      change ν (ti * mk ((1 : F) • (X * z))) = ν (ti * mk (X * z.comp t_inv))
      rw [one_smul, map_mul mk, map_mul mk, ← mul_assoc, ← mul_assoc]
      change ν ((ti * t) * mk z) = ν ((ti * t) * mk (z.comp t_inv))
      rw [hti_t, one_mul, one_mul, ← hσ_mk z, hν_inv]
    · change ν (ti * mk (X * p ^ (k - 1))) ≠ 0
      rw [map_mul mk, ← mul_assoc]
      change ν ((ti * t) * pk1) ≠ 0
      rw [hti_t, one_mul]
      exact hν1
  have from_not_mem_plus : pk1 ∉ S_plus →
      ∃ (ε : F) (δ : F[X]) (μ : F[X] →ₗ[F] F),
        (ε = 1 ∨ ε = -1) ∧ (δ = 1 ∨ δ = X) ∧
        (∀ q : F[X], p ^ k ∣ q → μ q = 0) ∧
        (∀ z : F[X], μ (ε • (δ * z)) = μ (X * z.comp t_inv)) ∧
        (∃ c : F[X], μ (c * p ^ (k - 1)) ≠ 0) := by
    intro hnot
    obtain ⟨ν, hν0, hν1⟩ := exists_linearMap_vanish_of_not_mem S_plus hnot
    have hν_inv : ∀ x : R, ν (σ x) = -ν x := by
      intro x
      have hx : ν (x + σ x) = 0 := hν0 (x + σ x) ⟨x, rfl⟩
      rw [map_add] at hx
      exact eq_neg_of_add_eq_zero_right hx
    let μ : F[X] →ₗ[F] F := (ν.comp (LinearMap.mulLeft F ti)).comp mk.toLinearMap
    refine ⟨-1, X, μ, Or.inr rfl, Or.inr rfl, ?_, ?_, ⟨X, ?_⟩⟩
    · intro q hq
      change ν (ti * mk q) = 0
      rw [(hmk_zero_iff q).mpr hq, mul_zero, map_zero]
    · intro z
      rw [map_smul, neg_one_smul]
      change -ν (ti * mk (X * z)) = ν (ti * mk (X * z.comp t_inv))
      rw [map_mul mk, map_mul mk, ← mul_assoc, ← mul_assoc]
      change -ν ((ti * t) * mk z) = ν ((ti * t) * mk (z.comp t_inv))
      rw [hti_t, one_mul, one_mul, ← hσ_mk z, hν_inv]
    · change ν (ti * mk (X * p ^ (k - 1))) ≠ 0
      rw [map_mul mk, ← mul_assoc]
      change ν ((ti * t) * pk1) ≠ 0
      rw [hti_t, one_mul]
      exact hν1
  have from_not_mem_one : pk1 ∉ S_one →
      ∃ (ε : F) (δ : F[X]) (μ : F[X] →ₗ[F] F),
        (ε = 1 ∨ ε = -1) ∧ (δ = 1 ∨ δ = X) ∧
        (∀ q : F[X], p ^ k ∣ q → μ q = 0) ∧
        (∀ z : F[X], μ (ε • (δ * z)) = μ (X * z.comp t_inv)) ∧
        (∃ c : F[X], μ (c * p ^ (k - 1)) ≠ 0) := by
    intro hnot
    obtain ⟨ν, hν0, hν1⟩ := exists_linearMap_vanish_of_not_mem S_one hnot
    have hν_inv : ∀ x : R, ν (t * σ x) = ν x := by
      intro x
      have hx : ν (x - t * σ x) = 0 := hν0 (x - t * σ x) ⟨x, rfl⟩
      rw [map_sub] at hx
      exact (sub_eq_zero.mp hx).symm
    let μ : F[X] →ₗ[F] F := ν.comp mk.toLinearMap
    refine ⟨1, 1, μ, Or.inl rfl, Or.inl rfl, ?_, ?_, ⟨1, ?_⟩⟩
    · intro q hq
      change ν (mk q) = 0
      rw [(hmk_zero_iff q).mpr hq, map_zero]
    · intro z
      change ν (mk ((1 : F) • (1 * z))) = ν (mk (X * z.comp t_inv))
      rw [one_smul, one_mul, map_mul]
      change ν (mk z) = ν (t * mk (z.comp t_inv))
      rw [← hσ_mk z, hν_inv]
    · change ν (mk (1 * p ^ (k - 1))) ≠ 0
      rw [one_mul]
      exact hν1
  by_cases h2 : (2 : F) ≠ 0
  · by_cases hm : pk1 ∈ S_minus
    · apply from_not_mem_plus
      intro hp
      rcases hm with ⟨a, ha⟩
      rcases hp with ⟨b, hb⟩
      have ha' : a - σ a = pk1 := ha
      have hb' : b + σ b = pk1 := hb
      have hσ1 : σ pk1 = -pk1 := by
        rw [← ha', map_sub, hσ_invol, neg_sub]
      have hσ2 : σ pk1 = pk1 := by
        rw [← hb', map_add, hσ_invol, add_comm]
      have h2pk1 : (2 : F) • pk1 = 0 := by
        rw [two_smul]
        have hneg : pk1 = -pk1 := hσ2.symm.trans hσ1
        calc pk1 + pk1 = pk1 + -pk1 := by nth_rw 2 [hneg]
          _ = 0 := add_neg_cancel pk1
      have h0 : pk1 = 0 := by
        have := congrArg (fun u => (2 : F)⁻¹ • u) h2pk1
        simpa [smul_smul, inv_mul_cancel₀ h2] using this
      exact hpk1_ne h0
    · exact from_not_mem_minus hm
  · push Not at h2
    have hadd_self : ∀ y : R, y + y = 0 := by
      intro y
      rw [← two_smul F y, h2, zero_smul]
    have hneg : ∀ y : R, -y = y := by
      intro y
      exact (neg_eq_iff_add_eq_zero.mpr (hadd_self y))
    have hsub : ∀ y z : R, y - z = y + z := by
      intro y z
      rw [sub_eq_add_neg, hneg]
    by_cases hdiv : p ∣ X + 1
    · have hp_eq : p = X + 1 := eq_X_add_one_of_dvd hp_monic hp_irred hdiv
      let N : R := t + 1
      have hmkp : mk p = N := by
        rw [hp_eq, map_add, map_one]
      have hNk : N ^ k = 0 := by
        rw [← hmkp, ← map_pow]
        exact (hmk_zero_iff _).mpr dvd_rfl
      have hpk1_eq : pk1 = N ^ (k - 1) := by
        change mk (p ^ (k - 1)) = N ^ (k - 1)
        rw [map_pow, hmkp]
      have hNk1 : N ^ (k - 1) ≠ 0 := hpk1_eq ▸ hpk1_ne
      let x : R := t + ti
      have hσx : σ x = x := by
        change σ (t + ti) = t + ti
        rw [map_add, hσ_t, hσ_ti, add_comm]
      have hσ_aeval_x : ∀ a : F[X], σ (aeval x a) = aeval x a := by
        have hhom : σ.comp (aeval x) = aeval x := by
          apply Polynomial.algHom_ext
          simp [hσx]
        exact AlgHom.congr_fun hhom
      have hx_eq : x = ti * N ^ 2 := by
        have hN2 : N ^ 2 = t ^ 2 + 1 := by
          change (t + 1) ^ 2 = t ^ 2 + 1
          calc (t + 1) ^ 2 = t ^ 2 + (t + t) + 1 := by ring
            _ = t ^ 2 + 0 + 1 := by rw [hadd_self t]
            _ = t ^ 2 + 1 := by ring
        rw [hN2, mul_add, mul_one, sq, ← mul_assoc, hti_t, one_mul]
      have ht2 : t ^ 2 = x * t + 1 := by
        symm
        calc x * t + 1 = (t + ti) * t + 1 := rfl
          _ = t ^ 2 + ti * t + 1 := by ring
          _ = t ^ 2 + (1 + 1) := by rw [hti_t, add_assoc]
          _ = t ^ 2 + 0 := by rw [hadd_self 1]
          _ = t ^ 2 := add_zero _
      have hdecomp : ∀ z : R, ∃ a b : F[X], z = aeval x a + t * aeval x b := by
        have hmk_surj : Function.Surjective mk := Ideal.Quotient.mk_surjective
        intro z
        obtain ⟨q, rfl⟩ := hmk_surj z
        induction q using Polynomial.induction_on with
        | C c =>
          refine ⟨C c, 0, ?_⟩
          rw [aeval_C, map_zero, mul_zero, add_zero]
          exact mk.commutes c
        | add q₁ q₂ ih₁ ih₂ =>
          rcases ih₁ with ⟨a₁, b₁, h₁⟩
          rcases ih₂ with ⟨a₂, b₂, h₂⟩
          refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
          rw [map_add, h₁, h₂, map_add, map_add]
          ring
        | monomial n c ih =>
          rcases ih with ⟨a, b, hab⟩
          refine ⟨b, a + X * b, ?_⟩
          have hstep : mk (C c * X ^ (n + 1)) = t * mk (C c * X ^ n) := by
            rw [pow_succ, ← mul_assoc, mul_comm (C c * X ^ n) X, map_mul]
          rw [hstep, hab, map_add, map_mul, aeval_X]
          calc t * (aeval x a + t * aeval x b)
              = t * aeval x a + t ^ 2 * aeval x b := by ring
            _ = t * aeval x a + (x * t + 1) * aeval x b := by rw [ht2]
            _ = aeval x b + t * (aeval x a + x * aeval x b) := by ring
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · apply from_not_mem_minus
        intro hmem
        rcases hmem with ⟨z, hz⟩
        rcases hdecomp z with ⟨a, b, rfl⟩
        have hL : L_minus (aeval x a + t * aeval x b) = N ^ 0 * aeval x (X * b) := by
          change (aeval x a + t * aeval x b) - σ (aeval x a + t * aeval x b) =
            N ^ 0 * aeval x (X * b)
          rw [hsub, map_add, map_mul, hσ_aeval_x, hσ_aeval_x, hσ_t, pow_zero, one_mul,
            map_mul, aeval_X]
          calc (aeval x a + t * aeval x b) + (aeval x a + ti * aeval x b)
              = (aeval x a + aeval x a) + (t + ti) * aeval x b := by ring
            _ = 0 + x * aeval x b := by rw [hadd_self]
            _ = x * aeval x b := zero_add _
        rw [hL, hpk1_eq] at hz
        exact nilpotent_parity_ne_aeval hk ht_ti hx_eq hNk hNk1 (by intro j; omega) (X * b) hz.symm
      · apply from_not_mem_one
        intro hmem
        rcases hmem with ⟨z, hz⟩
        rcases hdecomp z with ⟨a, b, rfl⟩
        have hL : L_one (aeval x a + t * aeval x b) = N ^ 1 * aeval x (a + b) := by
          change (aeval x a + t * aeval x b) - t * σ (aeval x a + t * aeval x b) =
            N ^ 1 * aeval x (a + b)
          rw [hsub, map_add, map_mul, hσ_aeval_x, hσ_aeval_x, hσ_t, pow_one, map_add]
          calc (aeval x a + t * aeval x b) + t * (aeval x a + ti * aeval x b)
              = (t + 1) * aeval x a + (t + t * ti) * aeval x b := by ring
            _ = N * (aeval x a + aeval x b) := by rw [ht_ti]; ring
        rw [hL, hpk1_eq] at hz
        exact nilpotent_parity_ne_aeval hk ht_ti hx_eq hNk hNk1 (by intro j; omega) (a + b) hz.symm
    · by_cases hm : pk1 ∈ S_minus
      · apply from_not_mem_one
        intro ho
        have hcop : IsCoprime p (X + 1) := hp_irred.coprime_iff_not_dvd.mpr hdiv
        have hcopk : IsCoprime (p ^ k) (X + 1) := hcop.pow_left
        rcases hcopk with ⟨u, v, huv⟩
        have hv : mk v * (t + 1) = 1 := by
          have h1 := congrArg mk huv
          rw [map_add, map_mul, map_mul, map_add, map_one, (hmk_zero_iff _).mpr dvd_rfl,
            mul_zero, zero_add] at h1
          exact h1
        rcases hm with ⟨a, ha⟩
        rcases ho with ⟨b, hb⟩
        have ha' : a + σ a = pk1 := by
          have : a - σ a = pk1 := ha
          rwa [hsub] at this
        have hb' : b + t * σ b = pk1 := by
          have : b - t * σ b = pk1 := hb
          rwa [hsub] at this
        have hσ1 : σ pk1 = pk1 := by
          rw [← ha', map_add, hσ_invol, add_comm]
        have hσ2 : t * σ pk1 = pk1 := by
          calc t * σ pk1 = t * σ (b + t * σ b) := by rw [hb']
            _ = t * (σ b + ti * b) := by rw [map_add, map_mul, hσ_t, hσ_invol]
            _ = t * σ b + (t * ti) * b := by ring
            _ = b + t * σ b := by rw [ht_ti, one_mul, add_comm]
            _ = pk1 := hb'
        have hmul0 : (t + 1) * pk1 = 0 := by
          calc (t + 1) * pk1 = t * pk1 + pk1 := by ring
            _ = t * σ pk1 + pk1 := by rw [hσ1]
            _ = pk1 + pk1 := by rw [hσ2]
            _ = 0 := hadd_self pk1
        have h0 : pk1 = 0 := by
          calc pk1 = 1 * pk1 := (one_mul pk1).symm
            _ = (mk v * (t + 1)) * pk1 := by rw [hv]
            _ = mk v * ((t + 1) * pk1) := by rw [mul_assoc]
            _ = mk v * 0 := by rw [hmul0]
            _ = 0 := mul_zero _
        exact hpk1_ne h0
      · exact from_not_mem_minus hm

end MO21544_C

namespace MO21544_D

open Polynomial

section Reciprocal

variable {F : Type} [Field F]

private noncomputable def recip (p : F[X]) : F[X] :=
  C (p.eval 0)⁻¹ * p.reverse

private lemma eval_zero_eq_coeff_zero (p : F[X]) : p.eval 0 = p.coeff 0 :=
  (Polynomial.coeff_zero_eq_eval_zero p).symm

private lemma natDegree_reverse_le_self (p : F[X]) : p.reverse.natDegree ≤ p.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [Polynomial.reverse, Polynomial.coeff_reflect]
  have hrev : Polynomial.revAt p.natDegree m = m := by
    change (if m ≤ p.natDegree then p.natDegree - m else m) = m
    rw [if_neg (not_le.mpr hm)]
  rw [hrev]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt hm

private lemma reverse_coeff_of_le (p : F[X]) {i : ℕ} (hi : i ≤ p.natDegree) :
    p.reverse.coeff i = p.coeff (p.natDegree - i) := by
  rw [Polynomial.reverse, Polynomial.coeff_reflect]
  simp [Polynomial.revAt_le hi]

private lemma natDegree_reverse_eq_of_eval_zero_ne {p : F[X]} (hp0 : p.eval 0 ≠ 0) :
    p.reverse.natDegree = p.natDegree := by
  refine le_antisymm (natDegree_reverse_le_self p) (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [reverse_coeff_of_le p le_rfl, Nat.sub_self, ← eval_zero_eq_coeff_zero]
  exact hp0

private lemma reverse_leadingCoeff_of_eval_zero_ne {p : F[X]} (hp0 : p.eval 0 ≠ 0) :
    p.reverse.leadingCoeff = p.eval 0 := by
  rw [Polynomial.leadingCoeff, natDegree_reverse_eq_of_eval_zero_ne hp0,
    reverse_coeff_of_le p le_rfl, Nat.sub_self, eval_zero_eq_coeff_zero]

private lemma reverse_eval_zero (p : F[X]) : p.reverse.eval 0 = p.leadingCoeff := by
  rw [eval_zero_eq_coeff_zero, reverse_coeff_of_le p (Nat.zero_le _), Nat.sub_zero,
    Polynomial.leadingCoeff]

private lemma reverse_reverse_of_eval_zero_ne {p : F[X]} (hp0 : p.eval 0 ≠ 0) :
    p.reverse.reverse = p := by
  ext i
  by_cases hi : i ≤ p.natDegree
  · rw [reverse_coeff_of_le p.reverse (by rwa [natDegree_reverse_eq_of_eval_zero_ne hp0]),
      natDegree_reverse_eq_of_eval_zero_ne hp0, reverse_coeff_of_le p (Nat.sub_le _ _),
      Nat.sub_sub_self hi]
  · have hne : p.reverse.eval 0 ≠ 0 := by
      rw [reverse_eval_zero]
      exact Polynomial.leadingCoeff_ne_zero.mpr fun h => hp0 (by simp [h])
    have h1 : p.reverse.reverse.natDegree < i := by
      rw [natDegree_reverse_eq_of_eval_zero_ne hne, natDegree_reverse_eq_of_eval_zero_ne hp0]
      exact lt_of_not_ge hi
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1,
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hi)]

private lemma natDegree_recip {p : F[X]} (hp0 : p.eval 0 ≠ 0) :
    (recip p).natDegree = p.natDegree := by
  unfold recip
  rw [Polynomial.natDegree_C_mul (inv_ne_zero hp0), natDegree_reverse_eq_of_eval_zero_ne hp0]

private lemma recip_monic {p : F[X]} (hp0 : p.eval 0 ≠ 0) : (recip p).Monic := by
  unfold recip
  rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    reverse_leadingCoeff_of_eval_zero_ne hp0, inv_mul_cancel₀ hp0]

private lemma recip_eval_zero_ne {p : F[X]} (hp0 : p.eval 0 ≠ 0) : (recip p).eval 0 ≠ 0 := by
  unfold recip
  rw [Polynomial.eval_mul, Polynomial.eval_C, reverse_eval_zero]
  exact mul_ne_zero (inv_ne_zero hp0) (Polynomial.leadingCoeff_ne_zero.mpr fun h => hp0 (by simp [h]))

private lemma recip_mul {p q : F[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    recip (p * q) = recip p * recip q := by
  unfold recip
  have hlc : p.leadingCoeff * q.leadingCoeff ≠ 0 :=
    mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp) (Polynomial.leadingCoeff_ne_zero.mpr hq)
  rw [Polynomial.eval_mul, mul_inv, Polynomial.reverse_mul hlc, map_mul]
  ring

private lemma recip_one : recip (1 : F[X]) = 1 := by
  unfold recip
  rw [Polynomial.eval_one, inv_one, map_one, one_mul, ← map_one C, Polynomial.reverse_C, map_one]

private lemma recip_pow {p : F[X]} (hp : p ≠ 0) (k : ℕ) : recip (p ^ k) = (recip p) ^ k := by
  induction k with
  | zero => simp [recip_one]
  | succ n ih => rw [pow_succ, pow_succ, recip_mul (pow_ne_zero n hp) hp, ih]

private lemma recip_recip {p : F[X]} (hp : p.Monic) (hp0 : p.eval 0 ≠ 0) :
    recip (recip p) = p := by
  unfold recip
  have h1 : (C (p.eval 0)⁻¹ * p.reverse).eval 0 = (p.eval 0)⁻¹ := by
    rw [Polynomial.eval_mul, Polynomial.eval_C, reverse_eval_zero, hp.leadingCoeff, mul_one]
  have hlc : (C (p.eval 0)⁻¹).leadingCoeff * p.reverse.leadingCoeff ≠ 0 := by
    rw [Polynomial.leadingCoeff_C, reverse_leadingCoeff_of_eval_zero_ne hp0]
    exact mul_ne_zero (inv_ne_zero hp0) hp0
  rw [h1, inv_inv, Polynomial.reverse_mul hlc, Polynomial.reverse_C,
    reverse_reverse_of_eval_zero_ne hp0, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hp0, map_one,
    one_mul]

private lemma recip_dvd_recip {p q : F[X]} (hq : q ≠ 0) (h : p ∣ q) : recip p ∣ recip q := by
  rcases h with ⟨r, rfl⟩
  exact ⟨recip r, recip_mul (left_ne_zero_of_mul hq) (right_ne_zero_of_mul hq)⟩

private lemma isUnit_iff_natDegree_eq_zero {p : F[X]} (hp : p ≠ 0) :
    IsUnit p ↔ p.natDegree = 0 := by
  rw [Polynomial.isUnit_iff_degree_eq_zero]
  exact ⟨fun h => Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h),
    fun h => by rw [Polynomial.degree_eq_natDegree hp, h]; rfl⟩

private lemma irreducible_recip {p : F[X]} (hp : p.Monic) (hp_irr : Irreducible p)
    (hp0 : p.eval 0 ≠ 0) : Irreducible (recip p) := by
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have hdeg := (isUnit_iff_natDegree_eq_zero (recip_monic hp0).ne_zero).mp hu
    rw [natDegree_recip hp0] at hdeg
    exact hp_irr.not_isUnit ((isUnit_iff_natDegree_eq_zero hp.ne_zero).mpr hdeg)
  · have hab0 : (a * b).eval 0 ≠ 0 := hab ▸ recip_eval_zero_ne hp0
    have ha0 : a.eval 0 ≠ 0 := left_ne_zero_of_mul (by rwa [← Polynomial.eval_mul])
    have hb0 : b.eval 0 ≠ 0 := right_ne_zero_of_mul (by rwa [← Polynomial.eval_mul])
    have ha_ne : a ≠ 0 := fun h => ha0 (by simp [h])
    have hb_ne : b ≠ 0 := fun h => hb0 (by simp [h])
    have hp_eq : p = recip a * recip b := by rw [← recip_mul ha_ne hb_ne, ← hab, recip_recip hp hp0]
    rcases hp_irr.isUnit_or_isUnit hp_eq with hua | hub
    · left
      have hdeg := (isUnit_iff_natDegree_eq_zero (recip_monic ha0).ne_zero).mp hua
      rw [natDegree_recip ha0] at hdeg
      exact (isUnit_iff_natDegree_eq_zero ha_ne).mpr hdeg
    · right
      have hdeg := (isUnit_iff_natDegree_eq_zero (recip_monic hb0).ne_zero).mp hub
      rw [natDegree_recip hb0] at hdeg
      exact (isUnit_iff_natDegree_eq_zero hb_ne).mpr hdeg

private lemma recip_eq_self_iff {p : F[X]} (hp0 : p.eval 0 ≠ 0) :
    recip p = p ↔ p.reverse = C (p.eval 0) * p := by
  unfold recip
  refine ⟨fun h => ?_, fun h => ?_⟩
  · calc p.reverse = C (p.eval 0) * (C (p.eval 0)⁻¹ * p.reverse) := by
          rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hp0, map_one, one_mul]
      _ = C (p.eval 0) * p := by rw [h]
  · rw [h, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hp0, map_one, one_mul]

private lemma aeval_reverse_eq {R : Type} [Ring R] [Algebra F R]
    {a b : R} (hab : a * b = 1) (hba : b * a = 1) (p : F[X]) :
    aeval a p.reverse = a ^ p.natDegree * aeval b p := by
  have hcomm : Commute a b := hab.trans hba.symm
  have hpow : ∀ {n j : ℕ}, j ≤ n → a ^ n * b ^ j = a ^ (n - j) := fun {n j} hj => by
    calc a ^ n * b ^ j = a ^ (n - j + j) * b ^ j := by rw [Nat.sub_add_cancel hj]
      _ = a ^ (n - j) * (a * b) ^ j := by rw [pow_add, mul_assoc, hcomm.mul_pow]
      _ = a ^ (n - j) := by rw [hab, one_pow, mul_one]
  set n := p.natDegree
  have h1 : aeval a p.reverse = ∑ i ∈ Finset.range (n + 1), p.reverse.coeff i • a ^ i := by
    conv_lhs => rw [Polynomial.as_sum_range' p.reverse (n + 1) (Nat.lt_succ_of_le (natDegree_reverse_le_self p))]
    simp [map_sum, aeval_monomial, Algebra.smul_def]
  have h2 : aeval b p = ∑ j ∈ Finset.range (n + 1), p.coeff j • b ^ j := by
    conv_lhs => rw [Polynomial.as_sum_range' p (n + 1) (Nat.lt_succ_self n)]
    simp [map_sum, aeval_monomial, Algebra.smul_def]
  rw [h1, h2, Finset.mul_sum]
  have h3 : ∑ i ∈ Finset.range (n + 1), p.reverse.coeff i • a ^ i =
      ∑ j ∈ Finset.range (n + 1), p.coeff j • a ^ (n - j) := by
    rw [← Finset.sum_range_reflect (fun j => p.coeff j • a ^ (n - j)) (n + 1)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [reverse_coeff_of_le p hi']
    simp [Nat.sub_sub_self hi']
    rfl
  rw [h3]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mul_smul_comm, hpow (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

private lemma exists_pow_mul_not_dvd {p f : F[X]} (hp : Irreducible p) (hf : f ≠ 0) :
    ∃ (k : ℕ) (s : F[X]), f = p ^ k * s ∧ ¬ (p ∣ s) := by
  have hp_pos : 0 < p.natDegree := by
    by_contra h0
    exact hp.not_isUnit ((isUnit_iff_natDegree_eq_zero hp.ne_zero).mpr (Nat.eq_zero_of_not_pos h0))
  suffices h : ∀ (d : ℕ) (g : F[X]), g.natDegree ≤ d → g ≠ 0 →
      ∃ (k : ℕ) (s : F[X]), g = p ^ k * s ∧ ¬ (p ∣ s) from h f.natDegree f le_rfl hf
  intro d
  induction d with
  | zero =>
    intro g hg hg0
    exact ⟨0, g, by simp, fun hdvd => by
      have := Polynomial.natDegree_le_of_dvd hdvd hg0; omega⟩
  | succ d ih =>
    intro g hg hg0
    by_cases hdvd : p ∣ g
    · rcases hdvd with ⟨g', rfl⟩
      have hg'0 : g' ≠ 0 := right_ne_zero_of_mul hg0
      have hmul := Polynomial.natDegree_mul hp.ne_zero hg'0
      rcases ih g' (by omega) hg'0 with ⟨k, s, rfl, hns⟩
      exact ⟨k + 1, s, by rw [pow_succ', mul_assoc], hns⟩
    · exact ⟨0, g, by simp, hdvd⟩

private lemma exists_coprime_mul_pow_pred {p a : F[X]} {k : ℕ}
    (hp : Irreducible p) (hk : 1 ≤ k) (hna : ¬ (p ∣ a)) :
    ∃ c : F[X], p ^ k ∣ c * a * p ^ (k - 1) - p ^ (k - 1) := by
  rcases (hp.coprime_iff_not_dvd).mpr hna with ⟨d, c, hdc⟩
  refine ⟨c, -d, ?_⟩
  have h3 : p ^ (k - 1) * p = p ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]
  have h4 : c * a - 1 = -(d * p) := by linear_combination hdc
  calc c * a * p ^ (k - 1) - p ^ (k - 1) = p ^ (k - 1) * (c * a - 1) := by ring
    _ = (p ^ (k - 1) * p) * (-d) := by rw [h4]; ring
    _ = p ^ k * (-d) := by rw [h3]

private lemma exists_mul_sub_pow_pred {p q : F[X]} {k : ℕ}
    (hp : Irreducible p) (hk : 1 ≤ k) (hnd : ¬ (p ^ k ∣ q)) :
    ∃ c : F[X], p ^ k ∣ c * q - p ^ (k - 1) := by
  by_cases hq0 : q = 0
  · exact absurd (by simp [hq0]) hnd
  · rcases exists_pow_mul_not_dvd hp hq0 with ⟨r, q', rfl, hnq'⟩
    have hr : r < k := by
      by_contra hge
      push Not at hge
      exact hnd (dvd_mul_of_dvd_left (pow_dvd_pow p hge) q')
    have hr' : r ≤ k - 1 := Nat.le_sub_one_of_lt hr
    rcases exists_coprime_mul_pow_pred hp hk hnq' with ⟨v, hv⟩
    refine ⟨v * p ^ (k - 1 - r), ?_⟩
    have hpow : p ^ (k - 1 - r) * p ^ r = p ^ (k - 1) := by rw [← pow_add, Nat.sub_add_cancel hr']
    have heq : v * p ^ (k - 1 - r) * (p ^ r * q') - p ^ (k - 1) =
        v * q' * p ^ (k - 1) - p ^ (k - 1) := by
      calc v * p ^ (k - 1 - r) * (p ^ r * q') - p ^ (k - 1)
          = (p ^ (k - 1 - r) * p ^ r) * (v * q') - p ^ (k - 1) := by ring
        _ = v * q' * p ^ (k - 1) - p ^ (k - 1) := by rw [hpow]; ring
    rwa [heq]

end Reciprocal

section BilinearForms

variable {F : Type} [Field F]

private abbrev Nondeg {V : Type} [AddCommGroup V] [Module F V] (B : V →ₗ[F] V →ₗ[F] F) : Prop :=
  ∀ x, (∀ y, B x y = 0) → x = 0

private abbrev HasCongr {V : Type} [AddCommGroup V] [Module F V] (B : V →ₗ[F] V →ₗ[F] F) : Prop :=
  ∃ P : V ≃ₗ[F] V, ∀ x y, B (P x) (P y) = B y x

private abbrev SimHyp (F : Type) [Field F] : Prop :=
  ∀ (n : ℕ) (C : Matrix (Fin n) (Fin n) F),
    ∃ Q : Matrix (Fin n) (Fin n) F, IsUnit Q ∧ Q * C = C.transpose * Q

private abbrev InvHyp (F : Type) [Field F] : Prop :=
  ∀ (p : F[X]) (k : ℕ),
    p.Monic → Irreducible p → p.eval 0 ≠ 0 →
    p.reverse = C (p.eval 0) * p → 1 ≤ k →
    ∀ (t_inv : F[X]), p ^ k ∣ X * t_inv - 1 →
    ∃ (ε : F) (δ : F[X]) (μ : F[X] →ₗ[F] F),
      (ε = 1 ∨ ε = -1) ∧
      (δ = 1 ∨ δ = X) ∧
      (∀ q : F[X], p ^ k ∣ q → μ q = 0) ∧
      (∀ z : F[X], μ (ε • (δ * z)) = μ (X * z.comp t_inv)) ∧
      (∃ c : F[X], μ (c * p ^ (k - 1)) ≠ 0)

private noncomputable def liftSurj {M₁ M₂ M₃ : Type} [AddCommGroup M₁] [AddCommGroup M₂]
    [AddCommGroup M₃] [Module F M₁] [Module F M₂] [Module F M₃]
    (f : M₁ →ₗ[F] M₂) (hf : Function.Surjective f) (g : M₁ →ₗ[F] M₃)
    (hle : LinearMap.ker f ≤ LinearMap.ker g) : M₂ →ₗ[F] M₃ :=
  ((LinearMap.ker f).liftQ g hle).comp (f.quotKerEquivOfSurjective hf).symm.toLinearMap

private lemma liftSurj_apply {M₁ M₂ M₃ : Type} [AddCommGroup M₁] [AddCommGroup M₂]
    [AddCommGroup M₃] [Module F M₁] [Module F M₂] [Module F M₃]
    (f : M₁ →ₗ[F] M₂) (hf : Function.Surjective f) (g : M₁ →ₗ[F] M₃)
    (hle : LinearMap.ker f ≤ LinearMap.ker g) (x : M₁) :
    liftSurj f hf g hle (f x) = g x := by
  have h1 : (f.quotKerEquivOfSurjective hf).symm (f x) = Submodule.Quotient.mk x :=
    (f.quotKerEquivOfSurjective hf).injective (by simp)
  change ((LinearMap.ker f).liftQ g hle) ((f.quotKerEquivOfSurjective hf).symm (f x)) = g x
  rw [h1]
  rfl

private noncomputable def basisMatMap {n : ℕ} {U W : Type} [AddCommGroup U] [AddCommGroup W]
    [Module F U] [Module F W] (bU : Module.Basis (Fin n) F U) (bW : Module.Basis (Fin n) F W)
    (A : Matrix (Fin n) (Fin n) F) : U →ₗ[F] W :=
  bU.constr F fun j => ∑ i : Fin n, A i j • bW i

private lemma basisMatMap_comp {n : ℕ} {U W Z : Type} [AddCommGroup U] [AddCommGroup W]
    [AddCommGroup Z] [Module F U] [Module F W] [Module F Z]
    (bU : Module.Basis (Fin n) F U) (bW : Module.Basis (Fin n) F W)
    (bZ : Module.Basis (Fin n) F Z) (A B : Matrix (Fin n) (Fin n) F) :
    (basisMatMap bW bZ A).comp (basisMatMap bU bW B) = basisMatMap bU bZ (A * B) := by
  apply bU.ext
  intro j
  simp only [LinearMap.comp_apply, basisMatMap, Module.Basis.constr_basis, map_sum, map_smul]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [smul_smul, ← Finset.sum_smul, Matrix.mul_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma basisMatMap_one {n : ℕ} {U : Type} [AddCommGroup U] [Module F U]
    (bU : Module.Basis (Fin n) F U) :
    basisMatMap bU bU 1 = LinearMap.id := by
  apply bU.ext
  intro j
  simp [basisMatMap, Matrix.one_apply]

variable {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private lemma eq_zero_of_forall_dual_eq_zero {y : V}
    (hy : ∀ φ : Module.Dual F V, φ y = 0) : y = 0 := by
  let b := Module.finBasis F V
  apply b.repr.injective
  ext i
  simpa using hy (b.coord i)

private lemma right_nondeg {B : V →ₗ[F] V →ₗ[F] F} (hB : Nondeg B) :
    ∀ y, (∀ x, B x y = 0) → y = 0 := by
  have hinj : Function.Injective B := fun x₁ x₂ hx => sub_eq_zero.mp <| hB _ fun y => by
    simpa [sub_eq_zero] using congrArg (fun φ => φ y) hx
  have hsurj : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp hinj
  intro y hy
  refine eq_zero_of_forall_dual_eq_zero (F := F) fun φ => ?_
  rcases hsurj φ with ⟨x, rfl⟩
  exact hy x

private noncomputable def asymmEquiv (B : V →ₗ[F] V →ₗ[F] F) (hB : Nondeg B) : V ≃ₗ[F] V :=
  let hfin : Module.finrank F V = Module.finrank F (Module.Dual F V) := Subspace.dual_finrank_eq.symm
  have hLinj : Function.Injective B := fun x₁ x₂ hx => sub_eq_zero.mp <| hB _ fun y => by
    simpa [sub_eq_zero] using congrArg (fun φ => φ y) hx
  have hRinj : Function.Injective B.flip := fun y₁ y₂ hy =>
    sub_eq_zero.mp <| right_nondeg hB _ fun x => by
      simpa [sub_eq_zero] using congrArg (fun φ => φ x) hy
  (LinearEquiv.ofBijective B
    ⟨hLinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hLinj⟩).trans
  (LinearEquiv.ofBijective B.flip
    ⟨hRinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hRinj⟩).symm

private lemma asymmEquiv_spec (B : V →ₗ[F] V →ₗ[F] F) (hB : Nondeg B) (x y : V) :
    B x (asymmEquiv B hB y) = B y x := by
  unfold asymmEquiv
  simp only [LinearEquiv.trans_apply]
  have h := LinearEquiv.apply_symm_apply
    (LinearEquiv.ofBijective B.flip (by
      have hRinj : Function.Injective B.flip := fun y₁ y₂ hy =>
        sub_eq_zero.mp <| right_nondeg hB _ fun z => by
          simpa [sub_eq_zero] using congrArg (fun φ => φ z) hy
      exact ⟨hRinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        Subspace.dual_finrank_eq.symm).mp hRinj⟩))
    (B y)
  exact congrArg (fun φ => φ x) h

private lemma asymm_adj_left (B : V →ₗ[F] V →ₗ[F] F) (hB : Nondeg B) (x y : V) :
    B (asymmEquiv B hB x) y = B x ((asymmEquiv B hB).symm y) := by
  set S := asymmEquiv B hB
  calc B (S x) y = B (S x) (S (S.symm y)) := by simp
    _ = B (S.symm y) (S x) := asymmEquiv_spec B hB (S x) (S.symm y)
    _ = B x (S.symm y) := asymmEquiv_spec B hB (S.symm y) x

private lemma asymm_adj_inv_left (B : V →ₗ[F] V →ₗ[F] F) (hB : Nondeg B) (x y : V) :
    B ((asymmEquiv B hB).symm x) y = B x (asymmEquiv B hB y) := by
  simpa using (asymm_adj_left B hB ((asymmEquiv B hB).symm x) (asymmEquiv B hB y)).symm

private lemma asymm_isometry (B : V →ₗ[F] V →ₗ[F] F) (hB : Nondeg B) (x y : V) :
    B (asymmEquiv B hB x) (asymmEquiv B hB y) = B x y := by
  rw [asymm_adj_left]; simp

private lemma asymm_aeval_adj (B : V →ₗ[F] V →ₗ[F] F) (hB : Nondeg B) (q : F[X]) (x y : V) :
    B (aeval (asymmEquiv B hB).toLinearMap q x) y =
      B x (aeval (asymmEquiv B hB).symm.toLinearMap q y) := by
  refine Polynomial.induction_on' q (fun p₁ p₂ h₁ h₂ => by simp [map_add, h₁, h₂]) fun n a => ?_
  have hpow : ∀ (m : ℕ) (u v : V),
      B (((asymmEquiv B hB).toLinearMap ^ m) u) v =
        B u (((asymmEquiv B hB).symm.toLinearMap ^ m) v) := by
    intro m
    induction m with
    | zero => intro u v; simp
    | succ m ih =>
      intro u v
      rw [pow_succ', pow_succ]
      simp only [Module.End.mul_apply, LinearEquiv.coe_coe]
      rw [asymm_adj_left, ih]
  simp [aeval_monomial, hpow]

private lemma asymm_aeval_inv_adj (B : V →ₗ[F] V →ₗ[F] F) (hB : Nondeg B) (q : F[X]) (x y : V) :
    B (aeval (asymmEquiv B hB).symm.toLinearMap q x) y =
      B x (aeval (asymmEquiv B hB).toLinearMap q y) := by
  refine Polynomial.induction_on' q (fun p₁ p₂ h₁ h₂ => by simp [map_add, h₁, h₂]) fun n a => ?_
  have hpow : ∀ (m : ℕ) (u v : V),
      B (((asymmEquiv B hB).symm.toLinearMap ^ m) u) v =
        B u (((asymmEquiv B hB).toLinearMap ^ m) v) := by
    intro m
    induction m with
    | zero => intro u v; simp
    | succ m ih =>
      intro u v
      rw [pow_succ', pow_succ]
      simp only [Module.End.mul_apply, LinearEquiv.coe_coe]
      rw [asymm_adj_inv_left, ih]
  simp [aeval_monomial, hpow]

private lemma asymm_aeval_comm (B : V →ₗ[F] V →ₗ[F] F) (hB : Nondeg B) (p q : F[X]) :
    Commute (aeval (asymmEquiv B hB).toLinearMap p)
      (aeval (asymmEquiv B hB).symm.toLinearMap q) := by
  set sL : Module.End F V := (asymmEquiv B hB).toLinearMap
  set sI : Module.End F V := (asymmEquiv B hB).symm.toLinearMap
  have hs : Commute sL sI := by ext x; simp [sL, sI]
  have halg : ∀ (a : F) (g : Module.End F V), Commute ((algebraMap F (Module.End F V)) a) g := by
    intro a g; ext x; simp [Module.End.mul_apply, Module.algebraMap_end_apply]
  have h1 : ∀ r : F[X], Commute sL (aeval sI r) := fun r =>
    Polynomial.induction_on' r (fun _ _ h₁ h₂ => by rw [map_add]; exact h₁.add_right h₂)
      fun n a => by rw [aeval_monomial]; exact (halg a sL).symm.mul_right (hs.pow_right n)
  exact Polynomial.induction_on' p (fun _ _ h₁ h₂ => by rw [map_add]; exact h₁.add_left h₂)
    fun n a => by rw [aeval_monomial]; exact (halg a _).mul_left ((h1 q).pow_left n)

private lemma asymm_aeval_swap (B : V →ₗ[F] V →ₗ[F] F) (hB : Nondeg B) (a b : F[X]) (v : V) :
    B (aeval (asymmEquiv B hB).symm.toLinearMap a v)
      (aeval (asymmEquiv B hB).symm.toLinearMap b v) =
    B (aeval (asymmEquiv B hB).toLinearMap b v)
      (aeval (asymmEquiv B hB).toLinearMap a v) := by
  rw [asymm_aeval_inv_adj]
  have hcomm := congrArg (fun f : Module.End F V => f v) (asymm_aeval_comm B hB a b)
  simp only [Module.End.mul_apply] at hcomm
  rw [hcomm, ← asymm_aeval_adj]

private lemma asymm_aeval_eq_zero_iff (B : V →ₗ[F] V →ₗ[F] F) (hB : Nondeg B) (q : F[X]) :
    aeval (asymmEquiv B hB).toLinearMap q = 0 ↔
      aeval (asymmEquiv B hB).symm.toLinearMap q = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · ext y; exact right_nondeg hB _ fun x => by rw [← asymm_aeval_adj, h]; simp
  · ext x; exact hB _ fun y => by rw [asymm_aeval_adj, h]; simp

private lemma asymm_sL_mul_sI (B : V →ₗ[F] V →ₗ[F] F) (hB : Nondeg B) :
    (asymmEquiv B hB).toLinearMap * (asymmEquiv B hB).symm.toLinearMap = 1 := by
  ext x; simp

private lemma asymm_sI_mul_sL (B : V →ₗ[F] V →ₗ[F] F) (hB : Nondeg B) :
    (asymmEquiv B hB).symm.toLinearMap * (asymmEquiv B hB).toLinearMap = 1 := by
  ext x; simp

private lemma aeval_sI_recip_eq_zero (B : V →ₗ[F] V →ₗ[F] F) (hB : Nondeg B)
    {g : F[X]} {x : V} (hx : aeval (asymmEquiv B hB).toLinearMap g x = 0) :
    aeval (asymmEquiv B hB).symm.toLinearMap (recip g) x = 0 := by
  unfold recip
  rw [map_mul, aeval_C, aeval_reverse_eq (asymm_sI_mul_sL B hB) (asymm_sL_mul_sI B hB)]
  simp [Module.End.mul_apply, hx]

private def orthSubmodule (B : V →ₗ[F] V →ₗ[F] F) (W : Submodule F V) : Submodule F V :=
  LinearMap.ker ((W.subtype.dualMap).comp B.flip)

omit [FiniteDimensional F V] in
private lemma mem_orthSubmodule (B : V →ₗ[F] V →ₗ[F] F) (W : Submodule F V) (y : V) :
    y ∈ orthSubmodule B W ↔ ∀ x ∈ W, B x y = 0 := by
  unfold orthSubmodule
  rw [LinearMap.mem_ker]
  exact ⟨fun h x hx => by simpa using congrArg (fun φ => φ ⟨x, hx⟩) h,
    fun h => by ext ⟨x, hx⟩; simpa using h x hx⟩

private lemma isCompl_orthSubmodule_of_disjoint (B : V →ₗ[F] V →ₗ[F] F) (W : Submodule F V)
    (hdisj : Disjoint W (orthSubmodule B W)) : IsCompl W (orthSubmodule B W) := by
  refine ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
  set L : V →ₗ[F] Module.Dual F W := (W.subtype.dualMap).comp B.flip
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  have hrle : Module.finrank F (LinearMap.range L) ≤ Module.finrank F W :=
    (Submodule.finrank_le _).trans Subspace.dual_finrank_eq.le
  have hsum : Module.finrank F ↥(W ⊔ orthSubmodule B W) =
      Module.finrank F W + Module.finrank F (orthSubmodule B W) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W (orthSubmodule B W)
    rw [hdisj.eq_bot] at h
    simpa using h
  have hker : orthSubmodule B W = LinearMap.ker L := rfl
  exact le_antisymm (Submodule.finrank_le _) (by rw [hsum, hker]; omega)

private lemma orthSubmodule_invariant_and_twosided (B : V →ₗ[F] V →ₗ[F] F) (hB : Nondeg B)
    (W : Submodule F V) (hW_sI : ∀ x ∈ W, (asymmEquiv B hB).symm x ∈ W) :
    (∀ y ∈ orthSubmodule B W, asymmEquiv B hB y ∈ orthSubmodule B W) ∧
    (∀ x ∈ W, ∀ y ∈ orthSubmodule B W, B x y = 0 ∧ B y x = 0) := by
  have hS : ∀ y ∈ orthSubmodule B W, asymmEquiv B hB y ∈ orthSubmodule B W := fun y hy => by
    rw [mem_orthSubmodule] at hy ⊢
    intro x hx
    rw [← asymm_adj_inv_left]
    exact hy _ (hW_sI x hx)
  refine ⟨hS, fun x hx y hy => ⟨(mem_orthSubmodule B W y).mp hy x hx, ?_⟩⟩
  rw [← asymmEquiv_spec B hB x y]
  exact (mem_orthSubmodule B W _).mp (hS y hy) x hx

omit [FiniteDimensional F V] in
private lemma aeval_mem_of_invariant (s : Module.End F V) (W : Submodule F V)
    (hW : ∀ y ∈ W, s y ∈ W) (q : F[X]) {y : V} (hy : y ∈ W) : aeval s q y ∈ W := by
  refine Polynomial.induction_on' q (fun _ _ h₁ h₂ => by rw [map_add, LinearMap.add_apply]; exact W.add_mem h₁ h₂)
    fun n a => ?_
  rw [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
  apply W.smul_mem
  induction n with
  | zero => simpa using hy
  | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact hW _ ih

omit [FiniteDimensional F V] in
private lemma prodEquivOfIsCompl_apply' (U W : Submodule F V) (hUW : IsCompl U W) (u : U) (w : W) :
    Submodule.prodEquivOfIsCompl U W hUW (u, w) = u.1 + w.1 := rfl

private def restrictBilin (B : V →ₗ[F] V →ₗ[F] F) (U : Submodule F V) : U →ₗ[F] U →ₗ[F] F :=
  LinearMap.mk₂ F (fun u₁ u₂ => B u₁.1 u₂.1)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)

private lemma finrank_pos_of_ne_bot (U : Submodule F V) (hU : U ≠ ⊥) :
    0 < Module.finrank F U := by
  by_contra h0
  have hsub : Subsingleton U := Module.finrank_zero_iff.mp (Nat.eq_zero_of_not_pos h0)
  apply hU
  rw [Submodule.eq_bot_iff]
  exact fun u hu => congrArg Subtype.val (Subsingleton.elim (⟨u, hu⟩ : U) 0)

private lemma of_orth_compl (B : V →ₗ[F] V →ₗ[F] F) (hB : Nondeg B)
    (ih : ∀ {W : Type} [AddCommGroup W] [Module F W] [FiniteDimensional F W],
      Module.finrank F W < Module.finrank F V → ∀ B' : W →ₗ[F] W →ₗ[F] F, Nondeg B' → HasCongr B')
    (U W : Submodule F V) (hUW : IsCompl U W) (hU_ne : U ≠ ⊥) (hW_ne : W ≠ ⊥)
    (h_orth : ∀ u ∈ U, ∀ w ∈ W, B u w = 0 ∧ B w u = 0) : HasCongr B := by
  have hsum : Module.finrank F U + Module.finrank F W = Module.finrank F V := by
    rw [← (Submodule.prodEquivOfIsCompl U W hUW).finrank_eq, Module.finrank_prod]
  have hU_pos := finrank_pos_of_ne_bot U hU_ne
  have hW_pos := finrank_pos_of_ne_bot W hW_ne
  have hBU : Nondeg (restrictBilin B U) := fun u hu => Subtype.ext <| hB u.1 fun y => by
    rcases Submodule.mem_sup.mp (hUW.sup_eq_top.symm ▸ Submodule.mem_top (x := y)) with
      ⟨u', hu', w', hw', rfl⟩
    have hu'0 : B u.1 u' = 0 := hu ⟨u', hu'⟩
    rw [map_add, hu'0, (h_orth u.1 u.2 w' hw').1, add_zero]
  have hBW : Nondeg (restrictBilin B W) := fun w hw => Subtype.ext <| hB w.1 fun y => by
    rcases Submodule.mem_sup.mp (hUW.sup_eq_top.symm ▸ Submodule.mem_top (x := y)) with
      ⟨u', hu', w', hw', rfl⟩
    have hw'0 : B w.1 w' = 0 := hw ⟨w', hw'⟩
    rw [map_add, (h_orth u' hu' w.1 w.2).2, hw'0, add_zero]
  rcases ih (by omega) (restrictBilin B U) hBU with ⟨PU, hPU⟩
  rcases ih (by omega) (restrictBilin B W) hBW with ⟨PW, hPW⟩
  let e := Submodule.prodEquivOfIsCompl U W hUW
  refine ⟨e.symm.trans ((PU.prodCongr PW).trans e), fun x y => ?_⟩
  rcases e.surjective x with ⟨⟨u₁, w₁⟩, rfl⟩
  rcases e.surjective y with ⟨⟨u₂, w₂⟩, rfl⟩
  have h1 : B (PU u₁).1 (PU u₂).1 = B u₂.1 u₁.1 := hPU u₁ u₂
  have h2 : B (PW w₁).1 (PW w₂).1 = B w₂.1 w₁.1 := hPW w₁ w₂
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.prodCongr_apply]
  simp only [e, prodEquivOfIsCompl_apply', map_add, LinearMap.add_apply]
  rw [h1, h2, (h_orth (PU u₁).1 (PU u₁).2 (PW w₂).1 (PW w₂).2).1,
    (h_orth (PU u₂).1 (PU u₂).2 (PW w₁).1 (PW w₁).2).2,
    (h_orth u₂.1 u₂.2 w₁.1 w₁.2).1, (h_orth u₁.1 u₁.2 w₂.1 w₂.2).2]

omit [FiniteDimensional F V] in
private lemma isCompl_ker_aeval {s : Module.End F V} {q r : F[X]}
    (hqr : aeval s (q * r) = 0) (hcop : IsCoprime q r) :
    IsCompl (LinearMap.ker (aeval s q)) (LinearMap.ker (aeval s r)) := by
  rcases hcop with ⟨a, b, hab⟩
  refine ⟨?_, codisjoint_iff.mpr (eq_top_iff.mpr fun x _ => ?_)⟩
  · rw [Submodule.disjoint_def]
    intro x hxq hxr
    rw [LinearMap.mem_ker] at hxq hxr
    calc x = aeval s (a * q + b * r) x := by rw [hab]; simp
      _ = aeval s a (aeval s q x) + aeval s b (aeval s r x) := by
        rw [map_add, LinearMap.add_apply, map_mul, map_mul, Module.End.mul_apply,
          Module.End.mul_apply]
      _ = 0 := by rw [hxq, hxr, map_zero, map_zero, add_zero]
  · have h1 : x = aeval s (b * r) x + aeval s (a * q) x := by
      calc x = aeval s (a * q + b * r) x := by rw [hab]; simp
        _ = aeval s (a * q) x + aeval s (b * r) x := by rw [map_add, LinearMap.add_apply]
        _ = aeval s (b * r) x + aeval s (a * q) x := add_comm _ _
    rw [h1]
    refine Submodule.add_mem_sup ?_ ?_
    · rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← map_mul,
        show q * (b * r) = b * (q * r) by ring, map_mul, hqr, mul_zero]; rfl
    · rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← map_mul,
        show r * (a * q) = a * (q * r) by ring, map_mul, hqr, mul_zero]; rfl

private lemma bilin_eq_zero_of_ker_coprime (B : V →ₗ[F] V →ₗ[F] F) (hB : Nondeg B)
    {q r : F[X]} (hcop : IsCoprime q r) {u w : V}
    (hu : aeval (asymmEquiv B hB).symm.toLinearMap q u = 0)
    (hw : aeval (asymmEquiv B hB).toLinearMap r w = 0) : B u w = 0 := by
  rcases hcop with ⟨a, b, hab⟩
  set sL : Module.End F V := (asymmEquiv B hB).toLinearMap
  have hbr : aeval sL (b * r) w = 0 := by rw [map_mul, Module.End.mul_apply, hw, map_zero]
  have hw' : w = aeval sL (a * q) w := by
    calc w = aeval sL (a * q + b * r) w := by rw [hab]; simp
      _ = aeval sL (a * q) w + aeval sL (b * r) w := by rw [map_add, LinearMap.add_apply]
      _ = aeval sL (a * q) w := by rw [hbr, add_zero]
  rw [hw', ← asymm_aeval_inv_adj, map_mul, Module.End.mul_apply, hu, map_zero, map_zero,
    LinearMap.zero_apply]

private lemma case_non_self_recip (B : V →ₗ[F] V →ₗ[F] F) (hB : Nondeg B) (h_sim : SimHyp F)
    (U W : Submodule F V) (hUW : IsCompl U W)
    (hU_iso : ∀ u₁ ∈ U, ∀ u₂ ∈ U, B u₁ u₂ = 0)
    (hW_iso : ∀ w₁ ∈ W, ∀ w₂ ∈ W, B w₁ w₂ = 0) : HasCongr B := by
  let Φ : U →ₗ[F] Module.Dual F W := LinearMap.mk₂ F (fun u w => B u.1 w.1)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
  let Ψ : W →ₗ[F] Module.Dual F U := LinearMap.mk₂ F (fun w u => B u.1 w.1)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
  have hΦ_inj : Function.Injective Φ := fun u₁ u₂ h =>
    Subtype.ext <| sub_eq_zero.mp <| hB _ fun y => by
      rcases Submodule.mem_sup.mp (hUW.sup_eq_top.symm ▸ Submodule.mem_top (x := y)) with
        ⟨u', hu', w', hw', rfl⟩
      have hw : B (u₁.1 - u₂.1) w' = 0 := by
        simpa [Φ, sub_eq_zero] using congrArg (fun φ => φ ⟨w', hw'⟩) h
      rw [map_add, hU_iso _ (U.sub_mem u₁.2 u₂.2) u' hu', hw, add_zero]
  have hΨ_inj : Function.Injective Ψ := fun w₁ w₂ h =>
    Subtype.ext <| sub_eq_zero.mp <| right_nondeg hB _ fun x => by
      rcases Submodule.mem_sup.mp (hUW.sup_eq_top.symm ▸ Submodule.mem_top (x := x)) with
        ⟨u', hu', w', hw', rfl⟩
      have hu : B u' (w₁.1 - w₂.1) = 0 := by
        simpa [Ψ, sub_eq_zero] using congrArg (fun φ => φ ⟨u', hu'⟩) h
      rw [map_add, LinearMap.add_apply, hu, hW_iso w' hw' _ (W.sub_mem w₁.2 w₂.2), add_zero]
  have hle1 : Module.finrank F U ≤ Module.finrank F W :=
    (LinearMap.finrank_le_finrank_of_injective hΦ_inj).trans Subspace.dual_finrank_eq.le
  have hle2 : Module.finrank F W ≤ Module.finrank F U :=
    (LinearMap.finrank_le_finrank_of_injective hΨ_inj).trans Subspace.dual_finrank_eq.le
  have hfin_eq : Module.finrank F U = Module.finrank F (Module.Dual F W) := by
    rw [le_antisymm hle1 hle2, Subspace.dual_finrank_eq]
  let eΦ : U ≃ₗ[F] Module.Dual F W := LinearEquiv.ofBijective Φ
    ⟨hΦ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hΦ_inj⟩
  let n := Module.finrank F W
  let bW : Module.Basis (Fin n) F W := Module.finBasis F W
  let bU : Module.Basis (Fin n) F U := bW.dualBasis.map eΦ.symm
  have hbUbW : ∀ i j : Fin n, B (bU i).1 (bW j).1 = if i = j then 1 else 0 := fun i j => by
    change eΦ (bU i) (bW j) = _
    simp only [bU, Module.Basis.map_apply, LinearEquiv.apply_symm_apply]
    by_cases hij : i = j <;> simp [hij]
  let C : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => B (bW i).1 (bU j).1
  rcases h_sim n C with ⟨Q, hQ, hQC⟩
  let uQ : (Matrix (Fin n) (Fin n) F)ˣ := hQ.unit
  have huQ : (uQ : Matrix (Fin n) (Fin n) F) = Q := hQ.unit_spec
  let R : Matrix (Fin n) (Fin n) F := ((uQ⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ) : Matrix (Fin n) (Fin n) F)
  let Rinv : Matrix (Fin n) (Fin n) F := Q
  have hRinvR : Rinv * R = 1 := by dsimp only [Rinv, R]; rw [← huQ, Units.mul_inv]
  have hRRinv : R * Rinv = 1 := by dsimp only [Rinv, R]; rw [← huQ, Units.inv_mul]
  let RT := R.transpose
  let RTinv := Rinv.transpose
  have hRT_mul : RT * RTinv = 1 := by rw [← Matrix.transpose_mul, hRinvR, Matrix.transpose_one]
  have hRTinv_mul : RTinv * RT = 1 := by rw [← Matrix.transpose_mul, hRRinv, Matrix.transpose_one]
  have hconj : Rinv * C * R = C.transpose := by
    calc Rinv * C * R = (C.transpose * Q) * R := by rw [← hQC]
      _ = C.transpose * (Rinv * R) := Matrix.mul_assoc _ _ _
      _ = C.transpose := by rw [hRinvR, Matrix.mul_one]
  let eUW : U ≃ₗ[F] W := LinearEquiv.ofLinearMap (basisMatMap bU bW RTinv) (basisMatMap bW bU RT)
    (by rw [basisMatMap_comp, hRTinv_mul, basisMatMap_one])
    (by rw [basisMatMap_comp, hRT_mul, basisMatMap_one])
  let eWU : W ≃ₗ[F] U := LinearEquiv.ofLinearMap (basisMatMap bW bU R) (basisMatMap bU bW Rinv)
    (by rw [basisMatMap_comp, hRRinv, basisMatMap_one])
    (by rw [basisMatMap_comp, hRinvR, basisMatMap_one])
  let eSwap : (U × W) ≃ₗ[F] (U × W) :=
    { toFun := fun p => (eWU p.2, eUW p.1), invFun := fun p => (eUW.symm p.2, eWU.symm p.1),
      map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp,
      left_inv := fun _ => by simp, right_inv := fun _ => by simp }
  let e := Submodule.prodEquivOfIsCompl U W hUW
  refine ⟨e.symm.trans (eSwap.trans e), ?_⟩
  have hpair1 : ∀ (w₁ : W) (u₂ : U), B (eWU w₁).1 (eUW u₂).1 = B u₂.1 w₁.1 := by
    have hlin : ∀ l j : Fin n, B (eWU (bW l)).1 (eUW (bU j)).1 = B (bU j).1 (bW l).1 := fun l j => by
      have h1 : eWU (bW l) = ∑ k : Fin n, R k l • bU k := by simp [eWU, basisMatMap]
      have h2 : eUW (bU j) = ∑ i : Fin n, RTinv i j • bW i := by simp [eUW, basisMatMap]
      rw [h1, h2, Submodule.coe_sum, Submodule.coe_sum]
      simp only [Submodule.coe_smul_of_tower, map_sum, LinearMap.sum_apply, map_smul,
        LinearMap.smul_apply, smul_eq_mul, hbUbW]
      have hinner : ∀ i : Fin n, ∑ k : Fin n, R k l * (if k = i then (1 : F) else 0) = R i l :=
        fun i => by simp
      simp_rw [hinner]
      have hmat : ∑ i : Fin n, RTinv i j * R i l = (RT * RTinv) l j := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        change RTinv i j * RT l i = RT l i * RTinv i j; ring
      rw [hmat, hRT_mul, Matrix.one_apply]
      by_cases hlj : l = j
      · subst hlj; simp
      · simp [hlj, Ne.symm hlj]
    intro w₁ u₂
    rw [← bW.sum_repr w₁, ← bU.sum_repr u₂]
    simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hlin l j]; ring
  have hpair2 : ∀ (u₁ : U) (w₂ : W), B (eUW u₁).1 (eWU w₂).1 = B w₂.1 u₁.1 := by
    have hlin : ∀ j l : Fin n, B (eUW (bU j)).1 (eWU (bW l)).1 = B (bW l).1 (bU j).1 := fun j l => by
      have h1 : eUW (bU j) = ∑ i : Fin n, RTinv i j • bW i := by simp [eUW, basisMatMap]
      have h2 : eWU (bW l) = ∑ k : Fin n, R k l • bU k := by simp [eWU, basisMatMap]
      rw [h1, h2, Submodule.coe_sum, Submodule.coe_sum]
      simp only [Submodule.coe_smul_of_tower, map_sum, LinearMap.sum_apply, map_smul,
        LinearMap.smul_apply, smul_eq_mul]
      have hmat : ∑ k : Fin n, R k l * ∑ i : Fin n, RTinv i j * B (bW i).1 (bU k).1 =
          (Rinv * C * R) j l := by
        rw [Matrix.mul_apply]
        simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
        change R k l * (Rinv j i * C i k) = Rinv j i * C i k * R k l; ring
      rw [hmat, hconj, Matrix.transpose_apply]; rfl
    intro u₁ w₂
    rw [← bU.sum_repr u₁, ← bW.sum_repr w₂]
    simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hlin j l]; ring
  intro x y
  rcases e.surjective x with ⟨⟨u₁, w₁⟩, rfl⟩
  rcases e.surjective y with ⟨⟨u₂, w₂⟩, rfl⟩
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  simp only [eSwap, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, e,
    prodEquivOfIsCompl_apply', map_add, LinearMap.add_apply]
  rw [hU_iso (eWU w₁).1 (eWU w₁).2 (eWU w₂).1 (eWU w₂).2,
    hW_iso (eUW u₁).1 (eUW u₁).2 (eUW u₂).1 (eUW u₂).2,
    hU_iso u₂.1 u₂.2 u₁.1 u₁.2, hW_iso w₂.1 w₂.2 w₁.1 w₁.2,
    hpair1 w₁ u₂, hpair2 u₁ w₂]

private noncomputable def cycEval (s : Module.End F V) (v : V) : F[X] →ₗ[F] V where
  toFun q := aeval s q v
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private lemma cyc_sI_invariant (B : V →ₗ[F] V →ₗ[F] F) (hB : Nondeg B)
    {t_inv : F[X]} (ht : aeval (asymmEquiv B hB).toLinearMap t_inv =
      (asymmEquiv B hB).symm.toLinearMap) (v : V) :
    ∀ x ∈ LinearMap.range (cycEval (asymmEquiv B hB).toLinearMap v),
      (asymmEquiv B hB).symm x ∈ LinearMap.range (cycEval (asymmEquiv B hB).toLinearMap v) := by
  rintro x ⟨q, rfl⟩
  refine ⟨t_inv * q, ?_⟩
  change aeval (asymmEquiv B hB).toLinearMap (t_inv * q) v = _
  rw [map_mul, Module.End.mul_apply, ht]; rfl

private lemma case_self_recip (B : V →ₗ[F] V →ₗ[F] F) (hB : Nondeg B) (h_inv : InvHyp F)
    (ih : ∀ {W : Type} [AddCommGroup W] [Module F W] [FiniteDimensional F W],
      Module.finrank F W < Module.finrank F V → ∀ B' : W →ₗ[F] W →ₗ[F] F, Nondeg B' → HasCongr B')
    {p : F[X]} {k : ℕ} (hp_mon : p.Monic) (hp_irr : Irreducible p) (hp0 : p.eval 0 ≠ 0)
    (hp_rec : recip p = p) (hk : 1 ≤ k)
    (hmin : minpoly F (asymmEquiv B hB).toLinearMap = p ^ k) : HasCongr B := by
  set S := asymmEquiv B hB
  set sL : Module.End F V := S.toLinearMap
  set sI : Module.End F V := S.symm.toLinearMap
  have haeval_zero_iff : ∀ q : F[X], aeval sL q = 0 ↔ p ^ k ∣ q := fun q => by
    rw [← hmin]
    exact ⟨minpoly.dvd F sL, fun ⟨r, hr⟩ => by rw [hr, map_mul, minpoly.aeval, zero_mul]⟩
  have hX_ndvd : ¬ (X ∣ p) := fun ⟨r, hr⟩ => hp0 (by rw [hr]; simp)
  rcases ((Polynomial.irreducible_X.coprime_iff_not_dvd).mpr hX_ndvd).pow_right (n := k) with
    ⟨t_inv, b_inv, htb⟩
  have ht_dvd : p ^ k ∣ X * t_inv - 1 := ⟨-b_inv, by linear_combination htb⟩
  have ht_sL : aeval sL t_inv = sI := by
    have hmul : sL * aeval sL t_inv = 1 := by
      have h0 := (haeval_zero_iff _).mpr ht_dvd
      have h1 : aeval sL (X * t_inv) = aeval sL (1 : F[X]) :=
        sub_eq_zero.mp (by simpa [map_sub] using h0)
      simpa [map_mul, aeval_X, map_one] using h1
    calc aeval sL t_inv = (sI * sL) * aeval sL t_inv := by rw [asymm_sI_mul_sL B hB, one_mul]
      _ = sI := by rw [mul_assoc, hmul, mul_one]
  have ht_sI : aeval sI t_inv = sL := by
    have hmul : sI * aeval sI t_inv = 1 := by
      have h0 := (asymm_aeval_eq_zero_iff B hB _).mp ((haeval_zero_iff _).mpr ht_dvd)
      have h1 : aeval sI (X * t_inv) = aeval sI (1 : F[X]) :=
        sub_eq_zero.mp (by simpa [map_sub] using h0)
      simpa [map_mul, aeval_X, map_one] using h1
    calc aeval sI t_inv = (sL * sI) * aeval sI t_inv := by rw [asymm_sL_mul_sI B hB, one_mul]
      _ = sL := by rw [mul_assoc, hmul, mul_one]
  have hcomp_sL : ∀ a : F[X], aeval sL (a.comp t_inv) = aeval sI a := fun a => by
    rw [Polynomial.aeval_comp, ht_sL]
  have hcomp_sI : ∀ a : F[X], aeval sI (a.comp t_inv) = aeval sL a := fun a => by
    rw [Polynomial.aeval_comp, ht_sI]
  have hdvd_comp : ∀ a : F[X], p ^ k ∣ a → p ^ k ∣ a.comp t_inv := fun a ha => by
    rw [← haeval_zero_iff, hcomp_sL]
    exact (asymm_aeval_eq_zero_iff B hB a).mp ((haeval_zero_iff a).mpr ha)
  by_cases h3a : ∃ v : V, ∃ a : F[X], B v (aeval sL (a * p ^ (k - 1)) v) ≠ 0
  · rcases h3a with ⟨v, a, hva⟩
    let φ := cycEval sL v
    let W := LinearMap.range φ
    let Worth := orthSubmodule B W
    have ⟨hWorth_sL, h_twosided⟩ :=
      orthSubmodule_invariant_and_twosided B hB W (cyc_sI_invariant B hB ht_sL v)
    have hdisj : Disjoint W Worth := by
      rw [Submodule.disjoint_def]
      rintro u ⟨q, rfl⟩ hu_orth
      by_contra hu0
      have hnd : ¬ (p ^ k ∣ q) := fun hdvd => hu0 (by
        change aeval sL q v = 0; rw [(haeval_zero_iff q).mpr hdvd]; simp)
      rcases exists_mul_sub_pow_pred hp_irr hk hnd with ⟨c, hc⟩
      have hcq : aeval sL (c * q) = aeval sL (p ^ (k - 1)) :=
        sub_eq_zero.mp (by simpa [map_sub] using (haeval_zero_iff _).mpr hc)
      have hmem : aeval sL (a * p ^ (k - 1)) v ∈ Worth := by
        have heq : aeval sL (a * p ^ (k - 1)) v = aeval sL (a * c) (φ q) := by
          change aeval sL (a * p ^ (k - 1)) v = aeval sL (a * c) (aeval sL q v)
          rw [map_mul, ← hcq, map_mul, map_mul]; simp [Module.End.mul_apply]
        rw [heq]
        exact aeval_mem_of_invariant sL Worth hWorth_sL (a * c) hu_orth
      exact hva ((mem_orthSubmodule B W _).mp hmem v ⟨1, by simp [φ, cycEval]⟩)
    have hcompl : IsCompl W Worth := isCompl_orthSubmodule_of_disjoint B W hdisj
    have hW_ne : W ≠ ⊥ := fun hbot => hva (by
      have hvW : v ∈ W := ⟨1, by simp [φ, cycEval]⟩
      rw [hbot] at hvW
      simp [show v = 0 from hvW])
    by_cases hWorth_bot : Worth = ⊥
    · have hφ_surj : Function.Surjective φ := LinearMap.range_eq_top.mp (by
        have h := hcompl.sup_eq_top; rwa [hWorth_bot, sup_bot_eq] at h)
      let φI := cycEval sI v
      have hker_le : LinearMap.ker φ ≤ LinearMap.ker φI := fun q hq => by
        rw [LinearMap.mem_ker] at hq ⊢
        have hq0 : aeval sL q = 0 := by
          ext x
          rcases hφ_surj x with ⟨r, rfl⟩
          change aeval sL q (aeval sL r v) = 0
          have h1 : aeval sL q (aeval sL r v) = aeval sL r (aeval sL q v) := by
            rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_comm]
          rw [h1, show aeval sL q v = 0 from hq, map_zero]
        change aeval sI q v = 0
        rw [(asymm_aeval_eq_zero_iff B hB q).mp hq0]; simp
      let Pmap := liftSurj φ hφ_surj φI hker_le
      have hP_eval : ∀ q : F[X], Pmap (aeval sL q v) = aeval sI q v := liftSurj_apply φ hφ_surj φI hker_le
      have hPP : Pmap.comp Pmap = LinearMap.id := by
        ext x
        rcases hφ_surj x with ⟨q, rfl⟩
        change Pmap (Pmap (aeval sL q v)) = aeval sL q v
        rw [hP_eval, ← hcomp_sL, hP_eval, hcomp_sI]
      refine ⟨LinearEquiv.ofLinearMap Pmap Pmap hPP hPP, fun x y => ?_⟩
      rcases hφ_surj x with ⟨q₁, rfl⟩
      rcases hφ_surj y with ⟨q₂, rfl⟩
      change B (Pmap (aeval sL q₁ v)) (Pmap (aeval sL q₂ v)) = B (aeval sL q₂ v) (aeval sL q₁ v)
      rw [hP_eval, hP_eval, asymm_aeval_swap]
    · exact of_orth_compl B hB ih W Worth hcompl hW_ne hWorth_bot h_twosided
  · push Not at h3a
    have hpol : ∀ (u w : V) (a : F[X]),
        B w (aeval sL (a * p ^ (k - 1)) u) = - B u (aeval sL (a * p ^ (k - 1)) w) := fun u w a => by
      have h0 := h3a (u + w) a
      simp only [map_add, LinearMap.add_apply] at h0
      rw [h3a u a, h3a w a, zero_add, add_zero] at h0
      exact eq_neg_of_add_eq_zero_left h0
    have hne_pk1 : aeval sL (p ^ (k - 1)) ≠ 0 := fun h0 => by
      have hdvd := (haeval_zero_iff _).mp h0
      have hp_pos : 0 < p.natDegree := by
        by_contra h
        exact hp_irr.not_isUnit
          ((isUnit_iff_natDegree_eq_zero hp_irr.ne_zero).mpr (Nat.eq_zero_of_not_pos h))
      have hle := Polynomial.natDegree_le_of_dvd hdvd (pow_ne_zero _ hp_irr.ne_zero)
      rw [hp_mon.natDegree_pow, hp_mon.natDegree_pow] at hle
      have := Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hk Nat.zero_lt_one) hp_pos
      omega
    have hex_uw : ∃ u w : V, B u (aeval sL (p ^ (k - 1)) w) ≠ 0 := by
      have hw : ∃ w : V, aeval sL (p ^ (k - 1)) w ≠ 0 := by
        by_contra h; push Not at h; exact hne_pk1 (LinearMap.ext h)
      rcases hw with ⟨w, hw⟩
      by_contra h; push Not at h
      exact hw (right_nondeg hB _ fun u => h u w)
    rcases hex_uw with ⟨u, w, huw⟩
    let φu := cycEval sL u
    let φw := cycEval sL w
    let Wu := LinearMap.range φu
    let Ww := LinearMap.range φw
    let W := Wu ⊔ Ww
    let Worth := orthSubmodule B W
    have hW_sI : ∀ x ∈ W, S.symm x ∈ W := fun x hx => by
      rcases Submodule.mem_sup.mp hx with ⟨xu, hxu, xw, hxw, rfl⟩
      rw [map_add]
      exact Submodule.add_mem_sup (cyc_sI_invariant B hB ht_sL u xu hxu)
        (cyc_sI_invariant B hB ht_sL w xw hxw)
    have ⟨hWorth_sL, h_twosided⟩ := orthSubmodule_invariant_and_twosided B hB W hW_sI
    have hkey : ∀ a b : F[X], aeval sL a u + aeval sL b w ∈ Worth →
        p ^ k ∣ a ∧ p ^ k ∣ b := by
      intro a b hz
      by_contra hnot
      have hex_r : ∃ r : ℕ, ¬ (p ^ (r + 1) ∣ a ∧ p ^ (r + 1) ∣ b) :=
        ⟨k - 1, by rwa [Nat.sub_add_cancel hk]⟩
      classical
      let r := Nat.find hex_r
      have hr_spec := Nat.find_spec hex_r
      have hr_le : r ≤ k - 1 := Nat.find_min' hex_r (by rwa [Nat.sub_add_cancel hk])
      have hr_dvd : p ^ r ∣ a ∧ p ^ r ∣ b := by
        cases hrz : r with
        | zero => simp
        | succ m => have hnm := Nat.find_min hex_r (show m < r by omega); push Not at hnm; exact hnm
      rcases hr_dvd.1 with ⟨a', ha'⟩
      rcases hr_dvd.2 with ⟨b', hb'⟩
      have hnot_ab' : ¬ (p ∣ a') ∨ ¬ (p ∣ b') := by
        by_contra hboth; push Not at hboth
        rcases hboth.1 with ⟨a'', rfl⟩
        rcases hboth.2 with ⟨b'', rfl⟩
        exact hr_spec ⟨⟨a'', calc a = p ^ r * (p * a'') := ha'
            _ = p ^ (r + 1) * a'' := by rw [pow_succ, mul_assoc]⟩,
          ⟨b'', calc b = p ^ r * (p * b'') := hb'
            _ = p ^ (r + 1) * b'' := by rw [pow_succ, mul_assoc]⟩⟩
      set z' := aeval sL (p ^ (k - 1 - r)) (aeval sL a u + aeval sL b w)
      have hz' : z' ∈ Worth := aeval_mem_of_invariant sL Worth hWorth_sL _ hz
      have hz'_eq : z' = aeval sL (a' * p ^ (k - 1)) u + aeval sL (b' * p ^ (k - 1)) w := by
        have hpow : p ^ (k - 1 - r) * p ^ r = p ^ (k - 1) := by rw [← pow_add, Nat.sub_add_cancel hr_le]
        dsimp [z']
        rw [map_add, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, ha', hb',
          show p ^ (k - 1 - r) * (p ^ r * a') = a' * p ^ (k - 1) by rw [← mul_assoc, hpow, mul_comm],
          show p ^ (k - 1 - r) * (p ^ r * b') = b' * p ^ (k - 1) by rw [← mul_assoc, hpow, mul_comm]]
      rcases hnot_ab' with hna' | hnb'
      · rcases exists_coprime_mul_pow_pred hp_irr hk hna' with ⟨c, hc⟩
        have hca : aeval sL (c * a' * p ^ (k - 1)) = aeval sL (p ^ (k - 1)) :=
          sub_eq_zero.mp (by simpa [map_sub] using (haeval_zero_iff _).mpr hc)
        have h0 : B w (aeval sL c z') = 0 :=
          (mem_orthSubmodule B W _).mp (aeval_mem_of_invariant sL Worth hWorth_sL c hz')
            w (Submodule.mem_sup_right ⟨1, by simp [φw, cycEval]⟩)
        rw [hz'_eq, map_add, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
          ← mul_assoc, ← mul_assoc, hca, map_add, h3a w (c * b'), add_zero] at h0
        have hneg : B w (aeval sL (p ^ (k - 1)) u) = - B u (aeval sL (p ^ (k - 1)) w) := by
          simpa using hpol u w 1
        rw [hneg, neg_eq_zero] at h0
        exact huw h0
      · rcases exists_coprime_mul_pow_pred hp_irr hk hnb' with ⟨c, hc⟩
        have hcb : aeval sL (c * b' * p ^ (k - 1)) = aeval sL (p ^ (k - 1)) :=
          sub_eq_zero.mp (by simpa [map_sub] using (haeval_zero_iff _).mpr hc)
        have h0 : B u (aeval sL c z') = 0 :=
          (mem_orthSubmodule B W _).mp (aeval_mem_of_invariant sL Worth hWorth_sL c hz')
            u (Submodule.mem_sup_left ⟨1, by simp [φu, cycEval]⟩)
        rw [hz'_eq, map_add, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
          ← mul_assoc, ← mul_assoc, hcb, map_add, h3a u (c * a'), zero_add] at h0
        exact huw h0
    have hdisj : Disjoint W Worth := by
      rw [Submodule.disjoint_def]
      intro z hzW hzO
      rcases Submodule.mem_sup.mp hzW with ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      rcases hkey a b hzO with ⟨ha, hb⟩
      change aeval sL a u + aeval sL b w = 0
      rw [(haeval_zero_iff a).mpr ha, (haeval_zero_iff b).mpr hb]; simp
    have hcompl : IsCompl W Worth := isCompl_orthSubmodule_of_disjoint B W hdisj
    have hW_ne : W ≠ ⊥ := fun hbot => huw (by
      have huW : u ∈ W := Submodule.mem_sup_left ⟨1, by simp [φu, cycEval]⟩
      rw [hbot] at huW
      simp [show u = 0 from huW])
    by_cases hWorth_bot : Worth = ⊥
    · have hW_top : W = ⊤ := by
        have h := hcompl.sup_eq_top; rwa [hWorth_bot, sup_bot_eq] at h
      have hWuWw_compl : IsCompl Wu Ww := ⟨by
        rw [Submodule.disjoint_def]
        rintro z ⟨a, rfl⟩ ⟨b, hb⟩
        have hz : aeval sL a u + aeval sL (-b) w = 0 := by
          have hb' : aeval sL b w = aeval sL a u := hb
          rw [map_neg, LinearMap.neg_apply, hb', add_neg_cancel]
        change aeval sL a u = 0
        rw [(haeval_zero_iff a).mpr (hkey a (-b) (by rw [hz]; exact Worth.zero_mem)).1]; simp,
        codisjoint_iff.mpr hW_top⟩
      have hker_u : ∀ a : F[X], aeval sL a u = 0 ↔ p ^ k ∣ a := fun a =>
        ⟨fun ha => (hkey a 0 (by rw [ha, map_zero, LinearMap.zero_apply, add_zero]; exact Worth.zero_mem)).1,
         fun ha => by rw [(haeval_zero_iff a).mpr ha]; simp⟩
      have hker_w : ∀ b : F[X], aeval sL b w = 0 ↔ p ^ k ∣ b := fun b =>
        ⟨fun hb => (hkey 0 b (by rw [hb, map_zero, LinearMap.zero_apply, add_zero]; exact Worth.zero_mem)).2,
         fun hb => by rw [(haeval_zero_iff b).mpr hb]; simp⟩
      rcases h_inv p k hp_mon hp_irr hp0 ((recip_eq_self_iff hp0).mp hp_rec) hk t_inv ht_dvd with
        ⟨ε, δ, μ, hε, hδ, hμ_ker, hμ_inv, c_mu, hc_mu⟩
      have hμ_eq : ∀ q₁ q₂ : F[X], aeval sL q₁ = aeval sL q₂ → μ q₁ = μ q₂ := fun q₁ q₂ hq =>
        sub_eq_zero.mp (by
          rw [← map_sub]
          exact hμ_ker _ ((haeval_zero_iff _).mp (by rw [map_sub, hq, sub_self])))
      let ψw : F[X] →ₗ[F] Ww := φw.rangeRestrict
      have hψw_surj : Function.Surjective ψw := fun ⟨_, q, hq⟩ => ⟨q, Subtype.ext hq⟩
      have hker_ψw : ∀ q : F[X], q ∈ LinearMap.ker ψw ↔ p ^ k ∣ q := fun q => by
        rw [LinearMap.mem_ker, Subtype.ext_iff]; exact hker_w q
      have hμ_le : LinearMap.ker ψw ≤ LinearMap.ker μ := fun q hq => hμ_ker q ((hker_ψw q).mp hq)
      let μW : Module.Dual F Ww := liftSurj ψw hψw_surj μ hμ_le
      let Θraw : F[X] →ₗ[F] Module.Dual F Ww := LinearMap.mk₂ F (fun z x => B u (aeval sL z x.1))
        (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
      have hΘ_le : LinearMap.ker ψw ≤ LinearMap.ker Θraw := fun z hz => by
        rw [LinearMap.mem_ker]; ext x
        change B u (aeval sL z x.1) = 0
        rw [(haeval_zero_iff z).mpr ((hker_ψw z).mp hz)]; simp
      let Θ : Ww →ₗ[F] Module.Dual F Ww := liftSurj ψw hψw_surj Θraw hΘ_le
      have hΘ_eval : ∀ g z : F[X], Θ (ψw g) (ψw z) = B u (aeval sL (g * z) w) := fun g z => by
        rw [liftSurj_apply]
        change B u (aeval sL g (aeval sL z w)) = B u (aeval sL (g * z) w)
        rw [map_mul, Module.End.mul_apply]
      have hΘ_inj : Function.Injective Θ := fun x₁ x₂ hx => sub_eq_zero.mp <| by
        rcases hψw_surj (x₁ - x₂) with ⟨g, hg⟩
        rw [← hg]
        by_contra hne
        have hnd : ¬ (p ^ k ∣ g) := fun hdvd => hne ((hker_ψw g).mpr hdvd)
        rcases exists_mul_sub_pow_pred hp_irr hk hnd with ⟨h, hh⟩
        have hgh : aeval sL (g * h) = aeval sL (p ^ (k - 1)) := by
          rw [mul_comm]
          exact sub_eq_zero.mp (by simpa [map_sub] using (haeval_zero_iff _).mpr hh)
        have h0 : Θ (ψw g) (ψw h) = 0 := by rw [hg, map_sub, hx, sub_self]; rfl
        rw [hΘ_eval g h, hgh] at h0
        exact huw h0
      have hΘ_surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        Subspace.dual_finrank_eq.symm).mp hΘ_inj
      rcases hΘ_surj μW with ⟨xg, hxg⟩
      rcases hψw_surj xg with ⟨g, rfl⟩
      have hg_spec : ∀ z : F[X], B u (aeval sL (g * z) w) = μ z := fun z => by
        rw [← hΘ_eval g z, hxg, liftSurj_apply]
      have hg_ndvd : ¬ (p ∣ g) := fun ⟨g', hg'⟩ => hc_mu <| by
        rw [← hg_spec (c_mu * p ^ (k - 1))]
        have hdvd_k : p ^ k ∣ g * (c_mu * p ^ (k - 1)) := ⟨g' * c_mu, by
          have h3 : p * p ^ (k - 1) = p ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
          rw [hg']
          calc p * g' * (c_mu * p ^ (k - 1)) = (p * p ^ (k - 1)) * (g' * c_mu) := by ring
            _ = p ^ k * (g' * c_mu) := by rw [h3]⟩
        rw [(haeval_zero_iff _).mpr hdvd_k]; simp
      have hcop_g : IsCoprime g (p ^ k) :=
        ((hp_irr.coprime_iff_not_dvd).mpr hg_ndvd).symm.pow_right
      have ⟨g_inv, d_g, hgd⟩ := hcop_g
      set w' : V := aeval sL g w
      have hw'_mem : ∀ q : F[X], aeval sL q w' ∈ Ww := fun q =>
        ⟨q * g, by change aeval sL (q * g) w = aeval sL q (aeval sL g w); rw [map_mul, Module.End.mul_apply]⟩
      have hw'_spec : ∀ z : F[X], B u (aeval sL z w') = μ z := fun z => by
        rw [← hg_spec z]
        change B u (aeval sL z (aeval sL g w)) = B u (aeval sL (g * z) w)
        rw [← Module.End.mul_apply, ← map_mul, mul_comm]
      let ψu : F[X] →ₗ[F] Wu := φu.rangeRestrict
      have hψu_surj : Function.Surjective ψu := fun ⟨_, q, hq⟩ => ⟨q, Subtype.ext hq⟩
      let ψuI : F[X] →ₗ[F] Wu :=
        { toFun := fun a => ⟨aeval sI a u, by rw [← hcomp_sL]; exact ⟨a.comp t_inv, rfl⟩⟩,
          map_add' := fun _ _ => Subtype.ext (by simp),
          map_smul' := fun _ _ => Subtype.ext (by simp) }
      have hker_u_le : LinearMap.ker ψu ≤ LinearMap.ker ψuI := fun a ha => by
        rw [LinearMap.mem_ker] at ha ⊢
        apply Subtype.ext
        have ha0 := (haeval_zero_iff a).mpr ((hker_u a).mp (congrArg Subtype.val ha))
        change aeval sI a u = 0
        rw [(asymm_aeval_eq_zero_iff B hB a).mp ha0]; simp
      let Pu := liftSurj ψu hψu_surj ψuI hker_u_le
      have hPu_eval : ∀ a : F[X], (Pu (ψu a)).1 = aeval sI a u := fun a =>
        congrArg Subtype.val (liftSurj_apply ψu hψu_surj ψuI hker_u_le a)
      have hPu_inv : Pu.comp Pu = LinearMap.id := by
        ext x
        rcases hψu_surj x with ⟨a, rfl⟩
        have hstep : Pu (ψu a) = ψu (a.comp t_inv) := Subtype.ext (by rw [hPu_eval, ← hcomp_sL]; rfl)
        change (Pu (Pu (ψu a))).1 = (ψu a).1
        rw [hstep, hPu_eval, hcomp_sI]; rfl
      let ψw' : F[X] →ₗ[F] Ww :=
        { toFun := fun b => ⟨aeval sL b w', hw'_mem b⟩,
          map_add' := fun _ _ => Subtype.ext (by simp),
          map_smul' := fun _ _ => Subtype.ext (by simp) }
      have hψw'_surj : Function.Surjective ψw' := fun x => by
        rcases hψw_surj x with ⟨q, rfl⟩
        refine ⟨q * g_inv, Subtype.ext ?_⟩
        change aeval sL (q * g_inv) (aeval sL g w) = aeval sL q w
        have hgg : aeval sL (g_inv * g) = 1 :=
          sub_eq_zero.mp (by
            simpa [map_sub, map_one] using
              (haeval_zero_iff (g_inv * g - 1)).mpr ⟨-d_g, by linear_combination hgd⟩)
        rw [← Module.End.mul_apply, ← map_mul, mul_assoc, map_mul, hgg, mul_one]
      have hker_ψw' : ∀ b : F[X], b ∈ LinearMap.ker ψw' ↔ p ^ k ∣ b := fun b => by
        rw [LinearMap.mem_ker, Subtype.ext_iff]
        change aeval sL b (aeval sL g w) = 0 ↔ p ^ k ∣ b
        rw [← Module.End.mul_apply, ← map_mul, hker_w]
        exact ⟨hcop_g.symm.dvd_of_dvd_mul_right, fun h => dvd_mul_of_dvd_left h g⟩
      let ψw'P : F[X] →ₗ[F] Ww :=
        { toFun := fun b => ⟨ε • aeval sL (δ * b.comp t_inv) w', Ww.smul_mem ε (hw'_mem _)⟩,
          map_add' := fun _ _ => Subtype.ext (by simp [Polynomial.add_comp, mul_add]),
          map_smul' := fun c b => Subtype.ext <| by
            have hsc : (c • b).comp t_inv = c • (b.comp t_inv) := by
              rw [Polynomial.smul_eq_C_mul, Polynomial.mul_comp, Polynomial.C_comp,
                Polynomial.smul_eq_C_mul]
            change ε • aeval sL (δ * (c • b).comp t_inv) w' =
              c • (ε • aeval sL (δ * b.comp t_inv) w')
            rw [hsc, mul_smul_comm, map_smul, LinearMap.smul_apply, smul_comm] }
      have hker_w'_le : LinearMap.ker ψw' ≤ LinearMap.ker ψw'P := fun b hb => by
        rw [LinearMap.mem_ker]; apply Subtype.ext
        change ε • aeval sL (δ * b.comp t_inv) w' = 0
        rw [(haeval_zero_iff _).mpr (dvd_mul_of_dvd_right (hdvd_comp b ((hker_ψw' b).mp hb)) δ)]; simp
      let Pw := liftSurj ψw' hψw'_surj ψw'P hker_w'_le
      have hPw_eval : ∀ b : F[X], (Pw (ψw' b)).1 = ε • aeval sL (δ * b.comp t_inv) w' := fun b =>
        congrArg Subtype.val (liftSurj_apply ψw' hψw'_surj ψw'P hker_w'_le b)
      have hε_sq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
      have hδ_mul : aeval sL (δ * δ.comp t_inv) = 1 := by
        rcases hδ with rfl | rfl
        · simp
        · rw [Polynomial.X_comp, map_mul, aeval_X, ht_sL]; exact asymm_sL_mul_sI B hB
      have hδ_iso : ∀ x y : V, B (aeval sL δ x) (aeval sL δ y) = B x y := by
        rcases hδ with rfl | rfl
        · intro _ _; simp
        · intro x y; rw [aeval_X]; exact asymm_isometry B hB x y
      have hPw_inv : Pw.comp Pw = LinearMap.id := by
        ext x
        rcases hψw'_surj x with ⟨b, rfl⟩
        have hstep : Pw (ψw' b) = ψw' (C ε * (δ * b.comp t_inv)) := Subtype.ext <| by
          rw [hPw_eval]
          change ε • aeval sL (δ * b.comp t_inv) w' = aeval sL (C ε * (δ * b.comp t_inv)) w'
          symm
          rw [map_mul, aeval_C, Module.End.mul_apply, Module.algebraMap_end_apply]
        change (Pw (Pw (ψw' b))).1 = (ψw' b).1
        rw [hstep, hPw_eval]
        have hcomp_eq : (C ε * (δ * b.comp t_inv)).comp t_inv =
            C ε * (δ.comp t_inv * (b.comp t_inv).comp t_inv) := by
          simp [Polynomial.mul_comp, Polynomial.C_comp]
        rw [hcomp_eq,
          show δ * (C ε * (δ.comp t_inv * (b.comp t_inv).comp t_inv)) =
            C ε * ((δ * δ.comp t_inv) * (b.comp t_inv).comp t_inv) by ring,
          map_mul, map_mul, aeval_C, hδ_mul, one_mul, hcomp_sL, hcomp_sI,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          LinearMap.smul_apply, smul_smul, hε_sq, one_smul]
        rfl
      let ePu : Wu ≃ₗ[F] Wu := LinearEquiv.ofLinearMap Pu Pu hPu_inv hPu_inv
      let ePw : Ww ≃ₗ[F] Ww := LinearEquiv.ofLinearMap Pw Pw hPw_inv hPw_inv
      let e := Submodule.prodEquivOfIsCompl Wu Ww hWuWw_compl
      refine ⟨e.symm.trans ((ePu.prodCongr ePw).trans e), fun x y => ?_⟩
      rcases e.surjective x with ⟨⟨xu₁, xw₁⟩, rfl⟩
      rcases e.surjective y with ⟨⟨xu₂, xw₂⟩, rfl⟩
      rcases hψu_surj xu₁ with ⟨a₁, rfl⟩
      rcases hψu_surj xu₂ with ⟨a₂, rfl⟩
      rcases hψw'_surj xw₁ with ⟨b₁, rfl⟩
      rcases hψw'_surj xw₂ with ⟨b₂, rfl⟩
      simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.prodCongr_apply]
      simp only [e, prodEquivOfIsCompl_apply', map_add, LinearMap.add_apply]
      change B (Pu (ψu a₁)).1 (Pu (ψu a₂)).1 + B (Pw (ψw' b₁)).1 (Pu (ψu a₂)).1 +
          (B (Pu (ψu a₁)).1 (Pw (ψw' b₂)).1 + B (Pw (ψw' b₁)).1 (Pw (ψw' b₂)).1) =
        B (aeval sL a₂ u) (aeval sL a₁ u) + B (aeval sL b₂ w') (aeval sL a₁ u) +
          (B (aeval sL a₂ u) (aeval sL b₁ w') + B (aeval sL b₂ w') (aeval sL b₁ w'))
      rw [hPu_eval, hPu_eval, hPw_eval, hPw_eval]
      have h_uu := asymm_aeval_swap B hB a₁ a₂ u
      have h_ww : B (ε • aeval sL (δ * b₁.comp t_inv) w') (ε • aeval sL (δ * b₂.comp t_inv) w') =
          B (aeval sL b₂ w') (aeval sL b₁ w') := by
        rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
          hε_sq, one_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
          hδ_iso, hcomp_sL, hcomp_sL, asymm_aeval_swap]
      have h_uw : B (aeval sI a₁ u) (ε • aeval sL (δ * b₂.comp t_inv) w') =
          B (aeval sL b₂ w') (aeval sL a₁ u) := by
        have hlhs : B (aeval sI a₁ u) (ε • aeval sL (δ * b₂.comp t_inv) w') =
            μ (ε • (δ * (a₁ * b₂.comp t_inv))) := by
          rw [asymm_aeval_inv_adj]
          change B u (aeval sL a₁ (ε • aeval sL (δ * b₂.comp t_inv) w')) = _
          rw [map_smul, ← hw'_spec]
          congr 1
          rw [map_smul, LinearMap.smul_apply, ← Module.End.mul_apply, ← map_mul,
            show a₁ * (δ * b₂.comp t_inv) = δ * (a₁ * b₂.comp t_inv) by ring]
        have hrhs : B (aeval sL b₂ w') (aeval sL a₁ u) = μ (X * a₁.comp t_inv * b₂) := by
          rw [← asymmEquiv_spec B hB (aeval sL a₁ u) _, asymm_aeval_adj, ← hw'_spec]
          congr 1
          change aeval sI a₁ (sL (aeval sL b₂ w')) = aeval sL (X * a₁.comp t_inv * b₂) w'
          rw [← hcomp_sL]
          have heq : aeval sL (a₁.comp t_inv) * sL * aeval sL b₂ =
              aeval sL (X * a₁.comp t_inv * b₂) := by
            calc aeval sL (a₁.comp t_inv) * sL * aeval sL b₂
                = aeval sL (a₁.comp t_inv) * aeval sL (X : F[X]) * aeval sL b₂ := by rw [aeval_X]
              _ = aeval sL (a₁.comp t_inv * X * b₂) := by rw [← map_mul, ← map_mul]
              _ = aeval sL (X * a₁.comp t_inv * b₂) := by congr 1; ring
          exact congrArg (fun g : Module.End F V => g w') heq
        rw [hlhs, hμ_inv, hrhs]
        exact hμ_eq _ _ (by
          rw [map_mul, map_mul, map_mul, hcomp_sL, map_mul, hcomp_sI, ← hcomp_sL, mul_assoc])
      have h_wu : B (ε • aeval sL (δ * b₁.comp t_inv) w') (aeval sI a₂ u) =
          B (aeval sL a₂ u) (aeval sL b₁ w') := by
        have hlhs : B (ε • aeval sL (δ * b₁.comp t_inv) w') (aeval sI a₂ u) =
            μ (ε • (δ * (X * a₂ * b₁.comp t_inv))) := by
          rw [← asymmEquiv_spec B hB (aeval sI a₂ u) _, asymm_aeval_inv_adj]
          change B u (aeval sL a₂ (sL (ε • aeval sL (δ * b₁.comp t_inv) w'))) = _
          rw [map_smul, map_smul, ← hw'_spec]
          congr 1
          rw [map_smul, LinearMap.smul_apply]
          congr 1
          have heq : aeval sL a₂ * sL * aeval sL (δ * b₁.comp t_inv) =
              aeval sL (δ * (X * a₂ * b₁.comp t_inv)) := by
            calc aeval sL a₂ * sL * aeval sL (δ * b₁.comp t_inv)
                = aeval sL a₂ * aeval sL (X : F[X]) * aeval sL (δ * b₁.comp t_inv) := by rw [aeval_X]
              _ = aeval sL (a₂ * X * (δ * b₁.comp t_inv)) := by rw [← map_mul, ← map_mul]
              _ = aeval sL (δ * (X * a₂ * b₁.comp t_inv)) := by congr 1; ring
          exact congrArg (fun g : Module.End F V => g w') heq
        have hrhs : B (aeval sL a₂ u) (aeval sL b₁ w') = μ (a₂.comp t_inv * b₁) := by
          rw [asymm_aeval_adj, ← hcomp_sL, ← hw'_spec]
          congr 1; rw [← Module.End.mul_apply, ← map_mul]
        rw [hlhs, hμ_inv, hrhs]
        exact hμ_eq _ _ (by
          rw [map_mul, hcomp_sL, map_mul, map_mul, aeval_X, aeval_X, hcomp_sI, ← hcomp_sL,
            ← mul_assoc, ← mul_assoc, asymm_sL_mul_sI B hB, one_mul, map_mul])
      rw [h_uu, h_ww, h_uw, h_wu]
      ring
    · exact of_orth_compl B hB ih W Worth hcompl hW_ne hWorth_bot h_twosided

private theorem bilin_congruent_transpose_aux (h_sim : SimHyp F) (h_inv : InvHyp F) :
    ∀ (d : ℕ) {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V],
      Module.finrank F V = d → ∀ B : V →ₗ[F] V →ₗ[F] F, Nondeg B → HasCongr B := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro V _ _ _ hd B hB
    by_cases hd0 : d = 0
    · subst hd0
      have : Subsingleton V := Module.finrank_zero_iff.mp hd
      exact ⟨LinearEquiv.refl F V, fun x y => by rw [Subsingleton.elim x y]; rfl⟩
    · have ih' : ∀ {W : Type} [AddCommGroup W] [Module F W] [FiniteDimensional F W],
          Module.finrank F W < Module.finrank F V →
          ∀ B' : W →ₗ[F] W →ₗ[F] F, Nondeg B' → HasCongr B' := fun hlt B' hB' =>
        ih _ (hd ▸ hlt) rfl B' hB'
      set S := asymmEquiv B hB
      set sL : Module.End F V := S.toLinearMap
      set sI : Module.End F V := S.symm.toLinearMap
      set f : F[X] := minpoly F sL
      have hf_mon : f.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral sL)
      have hf_ne : f ≠ 0 := hf_mon.ne_zero
      have haeval_f : aeval sL f = 0 := minpoly.aeval F sL
      have hV_nontriv : Nontrivial V :=
        Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero (hd.symm ▸ hd0))
      have hf_deg_pos : 1 ≤ f.natDegree := by
        by_contra h0
        have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf_mon (by omega)
        have h10 : (1 : Module.End F V) = 0 := by rw [hf1, map_one] at haeval_f; exact haeval_f
        rcases exists_pair_ne V with ⟨x, y, hxy⟩
        have hx : x = 0 := by simpa using congrArg (fun g : Module.End F V => g x) h10
        have hy : y = 0 := by simpa using congrArg (fun g : Module.End F V => g y) h10
        exact hxy (hx.trans hy.symm)
      have hf0 : f.eval 0 ≠ 0 := fun h0 => by
        have hdvd : X ∣ f := Polynomial.X_dvd_iff.mpr (by rwa [← eval_zero_eq_coeff_zero])
        rcases hdvd with ⟨g, hfg⟩
        have hg0 : g ≠ 0 := right_ne_zero_of_mul (hfg ▸ hf_ne)
        have hag : aeval sL g = 0 := by
          have hmul : sL * aeval sL g = 0 := by
            have := haeval_f; rwa [hfg, map_mul, aeval_X] at this
          calc aeval sL g = (sI * sL) * aeval sL g := by rw [asymm_sI_mul_sL B hB, one_mul]
            _ = 0 := by rw [mul_assoc, hmul, mul_zero]
        have hle : f.natDegree ≤ g.natDegree := Polynomial.natDegree_le_of_dvd (minpoly.dvd F sL hag) hg0
        have hdeg : f.natDegree = g.natDegree + 1 := by rw [hfg, Polynomial.natDegree_X_mul hg0]
        omega
      have hf_rec : recip f = f := by
        have hrev : aeval sL (recip f) = 0 := by
          unfold recip
          rw [map_mul, aeval_C, aeval_reverse_eq (asymm_sL_mul_sI B hB) (asymm_sI_mul_sL B hB),
            (asymm_aeval_eq_zero_iff B hB f).mp haeval_f, mul_zero, mul_zero]
        rcases minpoly.dvd F sL hrev with ⟨c, hc⟩
        have hc_ne : c ≠ 0 := right_ne_zero_of_mul (hc ▸ (recip_monic hf0).ne_zero)
        have hdeg : (recip f).natDegree = f.natDegree + c.natDegree := by
          rw [hc, Polynomial.natDegree_mul hf_ne hc_ne]
        rw [natDegree_recip hf0] at hdeg
        have hc_mon : c.Monic := by
          have hlc : (recip f).leadingCoeff = f.leadingCoeff * c.leadingCoeff := by
            rw [hc, Polynomial.leadingCoeff_mul]
          rw [(recip_monic hf0).leadingCoeff, hf_mon.leadingCoeff, one_mul] at hlc
          exact hlc.symm
        rw [hc, Polynomial.eq_one_of_monic_natDegree_zero hc_mon (by omega), mul_one]
      have hf_not_unit : ¬ IsUnit f := fun hu => by
        have := (isUnit_iff_natDegree_eq_zero hf_ne).mp hu; omega
      rcases WfDvdMonoid.exists_irreducible_factor hf_not_unit hf_ne with ⟨p₀, hp₀_irr, hp₀_dvd⟩
      let p : F[X] := C p₀.leadingCoeff⁻¹ * p₀
      have hp₀_lc : p₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp₀_irr.ne_zero
      have hp_mon : p.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          inv_mul_cancel₀ hp₀_lc]
      have hp_irr : Irreducible p :=
        (associated_unit_mul_left p₀ _ (Polynomial.isUnit_C.mpr
          (isUnit_iff_ne_zero.mpr (inv_ne_zero hp₀_lc)))).symm.irreducible hp₀_irr
      have hp_dvd : p ∣ f := by
        rcases hp₀_dvd with ⟨t, ht⟩
        refine ⟨C p₀.leadingCoeff * t, ?_⟩
        rw [ht]
        calc p₀ * t = (C p₀.leadingCoeff⁻¹ * C p₀.leadingCoeff) * (p₀ * t) := by
              rw [← map_mul, inv_mul_cancel₀ hp₀_lc, map_one, one_mul]
          _ = p * (C p₀.leadingCoeff * t) := by dsimp [p]; ring
      have hp0 : p.eval 0 ≠ 0 := fun h0 => by
        rcases hp_dvd with ⟨t, ht⟩
        exact hf0 (by rw [ht, Polynomial.eval_mul, h0, zero_mul])
      let p' := recip p
      have hp'_mon : p'.Monic := recip_monic hp0
      have hp'_irr : Irreducible p' := irreducible_recip hp_mon hp_irr hp0
      have hp'_rec : recip p' = p := recip_recip hp_mon hp0
      have hp_deg : 1 ≤ p.natDegree := by
        by_contra h0
        exact hp_irr.not_isUnit ((isUnit_iff_natDegree_eq_zero hp_irr.ne_zero).mpr (by omega))
      rcases exists_pow_mul_not_dvd hp_irr hf_ne with ⟨k, s, hfs, hns⟩
      have hk : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, pow_zero, one_mul] at hfs
        exact hns (hfs ▸ hp_dvd)
      have hsplit : ∀ (q r : F[X]), f = q * r → IsCoprime q r → recip q = q →
          1 ≤ q.natDegree → 1 ≤ r.natDegree → HasCongr B := fun q r hqr hcop hq_rec hq_deg hr_deg => by
        let U := LinearMap.ker (aeval sL q)
        let W := LinearMap.ker (aeval sL r)
        have hUW : IsCompl U W := isCompl_ker_aeval (hqr ▸ haeval_f) hcop
        have hq_ne : q ≠ 0 := left_ne_zero_of_mul (hqr ▸ hf_ne)
        have hr_ne : r ≠ 0 := right_ne_zero_of_mul (hqr ▸ hf_ne)
        have hdeg_qr : f.natDegree = q.natDegree + r.natDegree := by
          rw [hqr, Polynomial.natDegree_mul hq_ne hr_ne]
        have hU_ne : U ≠ ⊥ := fun hbot => by
          have hW_top : W = ⊤ := by rw [← bot_sup_eq W, ← hbot, hUW.sup_eq_top]
          have har : aeval sL r = 0 := by ext x; exact (hW_top ▸ Submodule.mem_top : x ∈ W)
          have hle : f.natDegree ≤ r.natDegree := Polynomial.natDegree_le_of_dvd (minpoly.dvd F sL har) hr_ne
          omega
        have hW_ne : W ≠ ⊥ := fun hbot => by
          have hU_top : U = ⊤ := by rw [← sup_bot_eq U, ← hbot, hUW.sup_eq_top]
          have haq : aeval sL q = 0 := by ext x; exact (hU_top ▸ Submodule.mem_top : x ∈ U)
          have hle : f.natDegree ≤ q.natDegree := Polynomial.natDegree_le_of_dvd (minpoly.dvd F sL haq) hq_ne
          omega
        have hBuw : ∀ u ∈ U, ∀ w ∈ W, B u w = 0 := fun u hu w hw =>
          bilin_eq_zero_of_ker_coprime B hB hcop (hq_rec ▸ aeval_sI_recip_eq_zero B hB hu) hw
        refine of_orth_compl B hB ih' U W hUW hU_ne hW_ne fun u hu w hw =>
          ⟨hBuw u hu w hw, ?_⟩
        rw [← asymmEquiv_spec B hB u w]
        refine hBuw u hu (S w) ?_
        rw [LinearMap.mem_ker] at hw ⊢
        have hcomm : aeval sL r * sL = sL * aeval sL r := by
          calc aeval sL r * sL = aeval sL r * aeval sL (X : F[X]) := by rw [aeval_X]
            _ = aeval sL (r * X) := (map_mul _ _ _).symm
            _ = aeval sL (X * r) := by rw [mul_comm]
            _ = sL * aeval sL r := by rw [map_mul, aeval_X]
        have h1 := congrArg (fun g : Module.End F V => g w) hcomm
        simp only [Module.End.mul_apply] at h1
        change aeval sL r (sL w) = 0
        rw [h1, hw, map_zero]
      by_cases hpp' : p' = p
      · have hs_mon : s.Monic := by
          have hlc : f.leadingCoeff = (p ^ k).leadingCoeff * s.leadingCoeff := by
            rw [hfs, Polynomial.leadingCoeff_mul]
          rw [hf_mon.leadingCoeff, (hp_mon.pow k).leadingCoeff, one_mul] at hlc
          exact hlc.symm
        by_cases hs_deg : 1 ≤ s.natDegree
        · exact hsplit (p ^ k) s hfs (((hp_irr.coprime_iff_not_dvd).mpr hns).pow_left)
            (by rw [recip_pow hp_irr.ne_zero]; exact congrArg (· ^ k) hpp')
            (by rw [hp_mon.natDegree_pow]; exact Nat.mul_pos hk hp_deg) hs_deg
        · rw [Polynomial.eq_one_of_monic_natDegree_zero hs_mon (by omega), mul_one] at hfs
          exact case_self_recip B hB h_inv ih' hp_mon hp_irr hp0 hpp' hk hfs
      · have hndvd_p'p : ¬ (p' ∣ p) := fun ⟨u, hu⟩ => hpp' <|
          Polynomial.eq_of_monic_of_associated hp'_mon hp_mon
            ⟨((hp_irr.isUnit_or_isUnit hu).resolve_left hp'_irr.not_isUnit).unit,
              by rw [IsUnit.unit_spec, ← hu]⟩
        have hcop_pp' : IsCoprime (p' ^ k) (p ^ k) :=
          (((hp'_irr.coprime_iff_not_dvd).mpr hndvd_p'p).pow_left).pow_right
        have hp'k_dvd_f : p' ^ k ∣ f := by
          have h1 := recip_dvd_recip hf_ne ⟨s, hfs⟩
          rwa [recip_pow hp_irr.ne_zero, hf_rec] at h1
        rcases hcop_pp'.dvd_of_dvd_mul_left (hfs ▸ hp'k_dvd_f) with ⟨r, hsr⟩
        have hfr : f = (p * p') ^ k * r := by rw [hfs, hsr, mul_pow]; ring
        have hr_mon : r.Monic := by
          have hlc : f.leadingCoeff = ((p * p') ^ k).leadingCoeff * r.leadingCoeff := by
            rw [hfr, Polynomial.leadingCoeff_mul]
          rw [hf_mon.leadingCoeff, ((hp_mon.mul hp'_mon).pow k).leadingCoeff, one_mul] at hlc
          exact hlc.symm
        have hnr_p : ¬ (p ∣ r) := fun h => hns ((dvd_mul_of_dvd_right h (p' ^ k)).trans (by rw [hsr]))
        have hnr_p' : ¬ (p' ∣ r) := fun ⟨t, ht⟩ => by
          have hdvd1 : p' ^ (k + 1) ∣ f := ⟨p ^ k * t, by rw [hfs, hsr, ht, pow_succ]; ring⟩
          have hdvd2 : p ^ (k + 1) ∣ f := by
            have := recip_dvd_recip hf_ne hdvd1
            rwa [recip_pow hp'_irr.ne_zero, hp'_rec, hf_rec] at this
          rw [hfs, pow_succ] at hdvd2
          rcases hdvd2 with ⟨t', ht'⟩
          exact hns ⟨t', mul_left_cancel₀ (pow_ne_zero k hp_irr.ne_zero) (by linear_combination ht')⟩
        by_cases hr_deg : 1 ≤ r.natDegree
        · exact hsplit ((p * p') ^ k) r hfr
            ((((hp_irr.coprime_iff_not_dvd).mpr hnr_p).mul_left
              ((hp'_irr.coprime_iff_not_dvd).mpr hnr_p')).pow_left)
            (by rw [recip_pow (mul_ne_zero hp_irr.ne_zero hp'_irr.ne_zero),
              recip_mul hp_irr.ne_zero hp'_irr.ne_zero, hp'_rec, mul_comm])
            (by rw [(hp_mon.mul hp'_mon).natDegree_pow,
              Polynomial.natDegree_mul hp_irr.ne_zero hp'_irr.ne_zero]
                exact Nat.mul_pos hk (by omega))
            hr_deg
        · rw [Polynomial.eq_one_of_monic_natDegree_zero hr_mon (by omega), mul_one, mul_pow] at hfr
          let U := LinearMap.ker (aeval sL (p ^ k))
          let W := LinearMap.ker (aeval sL (p' ^ k))
          have hUW : IsCompl U W := isCompl_ker_aeval (hfr ▸ haeval_f) hcop_pp'.symm
          have hU_iso : ∀ u₁ ∈ U, ∀ u₂ ∈ U, B u₁ u₂ = 0 := fun u₁ hu₁ u₂ hu₂ =>
            bilin_eq_zero_of_ker_coprime B hB hcop_pp'
              (by have := aeval_sI_recip_eq_zero B hB hu₁; rwa [recip_pow hp_irr.ne_zero] at this) hu₂
          have hW_iso : ∀ w₁ ∈ W, ∀ w₂ ∈ W, B w₁ w₂ = 0 := fun w₁ hw₁ w₂ hw₂ =>
            bilin_eq_zero_of_ker_coprime B hB hcop_pp'.symm
              (by have := aeval_sI_recip_eq_zero B hB hw₁
                  rwa [recip_pow hp'_irr.ne_zero, hp'_rec] at this) hw₂
          exact case_non_self_recip B hB h_sim U W hUW hU_iso hW_iso

end BilinearForms

theorem nonsingular_congruent_transpose {F : Type} [Field F]
    (h_sim : ∀ (n : ℕ) (C : Matrix (Fin n) (Fin n) F),
      ∃ Q : Matrix (Fin n) (Fin n) F, IsUnit Q ∧ Q * C = C.transpose * Q)
    (h_inv : ∀ (p : F[X]) (k : ℕ),
      p.Monic → Irreducible p → p.eval 0 ≠ 0 →
      p.reverse = C (p.eval 0) * p → 1 ≤ k →
      ∀ (t_inv : F[X]), p ^ k ∣ X * t_inv - 1 →
      ∃ (ε : F) (δ : F[X]) (μ : F[X] →ₗ[F] F),
        (ε = 1 ∨ ε = -1) ∧
        (δ = 1 ∨ δ = X) ∧
        (∀ q : F[X], p ^ k ∣ q → μ q = 0) ∧
        (∀ z : F[X], μ (ε • (δ * z)) = μ (X * z.comp t_inv)) ∧
        (∃ c : F[X], μ (c * p ^ (k - 1)) ≠ 0))
    (m : ℕ) (M : Matrix (Fin m) (Fin m) F) (hM : IsUnit M) :
    ∃ P : Matrix (Fin m) (Fin m) F, IsUnit P ∧ P.transpose * M * P = M.transpose := by
  let B : (Fin m → F) →ₗ[F] (Fin m → F) →ₗ[F] F :=
    LinearMap.mk₂ F (fun x y => dotProduct x (M.mulVec y))
      (fun _ _ _ => by simp [add_dotProduct]) (fun _ _ _ => by simp [smul_dotProduct])
      (fun _ _ _ => by simp [Matrix.mulVec_add, dotProduct_add])
      (fun _ _ _ => by simp [Matrix.mulVec_smul, dotProduct_smul])
  have hB : Nondeg B := fun x hx => by
    have hvec : Matrix.vecMul x M = 0 := by
      ext i
      have h := hx (Pi.single i 1)
      change dotProduct x (M.mulVec (Pi.single i 1)) = 0 at h
      rw [Matrix.dotProduct_mulVec] at h
      simpa [dotProduct_single] using h
    let uM : (Matrix (Fin m) (Fin m) F)ˣ := hM.unit
    calc x = Matrix.vecMul x 1 := by simp
      _ = Matrix.vecMul x (M * ↑uM⁻¹) := by rw [← hM.unit_spec, Units.mul_inv]
      _ = Matrix.vecMul (Matrix.vecMul x M) ↑uM⁻¹ := by rw [Matrix.vecMul_vecMul]
      _ = 0 := by rw [hvec, Matrix.zero_vecMul]
  rcases bilin_congruent_transpose_aux h_sim h_inv (Module.finrank F (Fin m → F)) rfl B hB with
    ⟨Plin, hPlin⟩
  let P : Matrix (Fin m) (Fin m) F := LinearMap.toMatrix' Plin.toLinearMap
  let Pinv : Matrix (Fin m) (Fin m) F := LinearMap.toMatrix' Plin.symm.toLinearMap
  have hP1 : P * Pinv = 1 := by
    dsimp [P, Pinv]
    rw [← LinearMap.toMatrix'_comp, show Plin.toLinearMap.comp Plin.symm.toLinearMap = LinearMap.id
      by ext x; simp, LinearMap.toMatrix'_id]
  have hP2 : Pinv * P = 1 := by
    dsimp [P, Pinv]
    rw [← LinearMap.toMatrix'_comp, show Plin.symm.toLinearMap.comp Plin.toLinearMap = LinearMap.id
      by ext x; simp, LinearMap.toMatrix'_id]
  refine ⟨P, ⟨⟨P, Pinv, hP1, hP2⟩, rfl⟩, ?_⟩
  ext i j
  have hmulVec : ∀ x : Fin m → F, P.mulVec x = Plin x := LinearMap.toMatrix'_mulVec Plin.toLinearMap
  have h1 : (P.transpose * M * P) i j =
      dotProduct (Pi.single i 1) ((P.transpose * M * P).mulVec (Pi.single j 1)) := by
    simp [Matrix.mulVec_single, single_dotProduct]
  have h2 : dotProduct (Pi.single i 1) ((P.transpose * M * P).mulVec (Pi.single j 1)) =
      dotProduct (P.mulVec (Pi.single i 1)) (M.mulVec (P.mulVec (Pi.single j 1))) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [h1, h2, hmulVec, hmulVec]
  have h3 := hPlin (Pi.single i 1) (Pi.single j 1)
  change dotProduct (Plin (Pi.single i 1)) (M.mulVec (Plin (Pi.single j 1))) =
      dotProduct (Pi.single j 1) (M.mulVec (Pi.single i 1)) at h3
  rw [h3]
  simp [Matrix.mulVec_single, single_dotProduct]

end MO21544_D
theorem OMA.solution : type_of% @OMA.S_mo_21544.main := by
  intro F _ n A
  exact MO21544_A.singular_reduction
    (MO21544_D.nonsingular_congruent_transpose
      MO21544_B.matrix_similar_transpose
      MO21544_C.exists_involution_functional)
    n A
