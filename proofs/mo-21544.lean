import OMAStatements.S_mo_21544

open Matrix Polynomial LinearMap

namespace OMA.P_mo_21544

section BilinFramework

variable {F : Type} [Field F]

/-- A bilinear form `B` on `V` is congruent to its transpose (`flip`). -/
private def BilinCongToFlip {V : Type} [AddCommGroup V] [Module F V]
    (B : LinearMap.BilinForm F V) : Prop :=
  ∃ e : V ≃ₗ[F] V, ∀ x y : V, B (e x) (e y) = B y x

private lemma bilinCongToFlip_of_equiv {V W : Type} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]
    {BV : LinearMap.BilinForm F V} {BW : LinearMap.BilinForm F W}
    (φ : V ≃ₗ[F] W) (hφ : ∀ x y : V, BW (φ x) (φ y) = BV x y)
    (hW : BilinCongToFlip BW) : BilinCongToFlip BV := by
  obtain ⟨eW, heW⟩ := hW
  refine ⟨φ.trans (eW.trans φ.symm), fun x y => ?_⟩
  simp only [LinearEquiv.trans_apply]
  have h1 := hφ (φ.symm (eW (φ x))) (φ.symm (eW (φ y)))
  simp only [LinearEquiv.apply_symm_apply] at h1
  rw [← h1, heW, hφ]

private lemma bilinCongToFlip_of_ortho_split {V : Type} [AddCommGroup V] [Module F V]
    {B : LinearMap.BilinForm F V} {U W : Submodule F V}
    (hcompl : IsCompl U W)
    (hortho : ∀ u ∈ U, ∀ w ∈ W, B u w = 0 ∧ B w u = 0)
    (hU : BilinCongToFlip (B.restrict U))
    (hW : BilinCongToFlip (B.restrict W)) :
    BilinCongToFlip B := by
  obtain ⟨eU, heU⟩ := hU
  obtain ⟨eW, heW⟩ := hW
  let equiv := Submodule.prodEquivOfIsCompl U W hcompl
  let e : V ≃ₗ[F] V := equiv.symm.trans ((eU.prodCongr eW).trans equiv)
  refine ⟨e, fun x y => ?_⟩
  obtain ⟨⟨ux, wx⟩, rfl⟩ := equiv.surjective x
  obtain ⟨⟨uy, wy⟩, rfl⟩ := equiv.surjective y
  have hxe : equiv (ux, wx) = (ux : V) + (wx : V) := rfl
  have hye : equiv (uy, wy) = (uy : V) + (wy : V) := rfl
  have hux : e (equiv (ux, wx)) = (eU ux : V) + (eW wx : V) := by
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.prodCongr_apply]
    rfl
  have huy : e (equiv (uy, wy)) = (eU uy : V) + (eW wy : V) := by
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.prodCongr_apply]
    rfl
  rw [hux, huy, hxe, hye]
  simp only [map_add, LinearMap.add_apply]
  have h1 := hortho (eU ux) (eU ux).2 (eW wy) (eW wy).2
  have h2 := hortho (eU uy) (eU uy).2 (eW wx) (eW wx).2
  have h3 := hortho uy uy.2 wx wx.2
  have h4 := hortho ux ux.2 wy wy.2
  have hUeq : B (eU ux) (eU uy) = B uy ux := heU ux uy
  have hWeq : B (eW wx) (eW wy) = B wy wx := heW wx wy
  rw [h1.1, h2.2, h3.1, h4.2, hUeq, hWeq]

private lemma bilinCongToFlip_of_symm {V : Type} [AddCommGroup V] [Module F V]
    {B : LinearMap.BilinForm F V} (hsymm : ∀ x y : V, B x y = B y x) :
    BilinCongToFlip B :=
  ⟨LinearEquiv.refl F V, fun x y => hsymm x y⟩

private lemma bilinCongToFlip_of_rev_basis {V : Type} [AddCommGroup V] [Module F V]
    {m : ℕ} {B : LinearMap.BilinForm F V} (b : Module.Basis (Fin m) F V)
    (hrev : ∀ i j : Fin m, B (b (Fin.rev i)) (b (Fin.rev j)) = B (b j) (b i)) :
    BilinCongToFlip B := by
  let e : V ≃ₗ[F] V := b.equiv b (Equiv.permCongr (Equiv.refl _) (Fin.revPerm))
  refine ⟨e, fun x y => ?_⟩
  rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hei : e (b i) = b (Fin.rev i) := by
    simp [e, Module.Basis.equiv_apply]
  have hej : e (b j) = b (Fin.rev j) := by
    simp [e, Module.Basis.equiv_apply]
  rw [hei, hej, hrev]
  ring

/-- A single `r × r` lower-triangular 0-Jordan bilinear form `N_r` satisfies `BilinCongToFlip`. -/
private lemma bilinCongToFlip_of_jordan0 {V : Type} [AddCommGroup V] [Module F V]
    {r : ℕ} {B : LinearMap.BilinForm F V} (b : Module.Basis (Fin r) F V)
    (hJ : ∀ i j : Fin r, B (b i) (b j) = if i.1 = j.1 + 1 then 1 else 0) :
    BilinCongToFlip B := by
  apply bilinCongToFlip_of_rev_basis b
  intro i j
  rw [hJ (Fin.rev i) (Fin.rev j), hJ j i]
  have hi : (Fin.rev i).1 = r - (i.1 + 1) := Fin.val_rev i
  have hj : (Fin.rev j).1 = r - (j.1 + 1) := Fin.val_rev j
  have hiff : (Fin.rev i).1 = (Fin.rev j).1 + 1 ↔ j.1 = i.1 + 1 := by omega
  exact if_congr hiff rfl rfl

end BilinFramework

section SingularSplitting

variable {F : Type} [Field F]

/-- Left radical of a bilinear form `B`. -/
private def leftRad {V : Type} [AddCommGroup V] [Module F V]
    (B : LinearMap.BilinForm F V) : Submodule F V :=
  LinearMap.ker B

/-- Right radical of a bilinear form `B`. -/
private def rightRad {V : Type} [AddCommGroup V] [Module F V]
    (B : LinearMap.BilinForm F V) : Submodule F V :=
  LinearMap.ker B.flip

private lemma mem_leftRad_iff {V : Type} [AddCommGroup V] [Module F V]
    {B : LinearMap.BilinForm F V} {v : V} :
    v ∈ leftRad B ↔ ∀ y, B v y = 0 := by
  simp [leftRad, LinearMap.mem_ker, LinearMap.ext_iff]

private lemma mem_rightRad_iff {V : Type} [AddCommGroup V] [Module F V]
    {B : LinearMap.BilinForm F V} {v : V} :
    v ∈ rightRad B ↔ ∀ y, B y v = 0 := by
  simp [rightRad, LinearMap.mem_ker, LinearMap.ext_iff]

/-- `IsJordan0Block B U` means `U` has a finite basis `b : Fin r → U` (`r ≥ 1`)
on which `B` has matrix `N_r`: `B (b i) (b j) = if i = j + 1 then 1 else 0`. -/
private def IsJordan0Block {V : Type} [AddCommGroup V] [Module F V]
    (B : LinearMap.BilinForm F V) (U : Submodule F V) : Prop :=
  ∃ (r : ℕ) (_ : 0 < r) (b : Module.Basis (Fin r) F U),
    ∀ i j : Fin r, B (b i) (b j) = if i.1 = j.1 + 1 then 1 else 0

private lemma bilinCongToFlip_of_isJordan0Block {V : Type} [AddCommGroup V] [Module F V]
    {B : LinearMap.BilinForm F V} {U : Submodule F V}
    (h : IsJordan0Block B U) : BilinCongToFlip (B.restrict U) := by
  obtain ⟨r, _, b, hJ⟩ := h
  exact bilinCongToFlip_of_jordan0 b hJ

/-- Given subspaces `L, M` of a finite-dimensional space `V` such that `L ≤ leftRad B`
and `B` induces an injective map `M → L*` (with `finrank M = finrank L`), there exists
a linear clearing map `c : V →ₗ[F] V` such that `c x - x ∈ L` and `∀ m ∈ M, B m (c x) = 0`. -/
private lemma exists_clearL_map {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (B : LinearMap.BilinForm F V) (L M : Submodule F V)
    (hpair : ∀ l ∈ L, (∀ m ∈ M, B m l = 0) → l = 0)
    (hdim : Module.finrank F M = Module.finrank F L) :
    ∃ c : V →ₗ[F] V,
      (∀ x, c x - x ∈ L) ∧
      (∀ m ∈ M, ∀ x, B m (c x) = 0) := by
  -- The linear map Φ : L →ₗ[F] Module.Dual F M given by l ↦ (m ↦ B m l) is injective.
  let Φ : L →ₗ[F] Module.Dual F M :=
    { toFun := fun l =>
        { toFun := fun m => B m.1 l.1
          map_add' := fun m₁ m₂ => by simp
          map_smul' := fun a m => by simp }
      map_add' := fun l₁ l₂ => by ext m; simp
      map_smul' := fun a l => by ext m; simp }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro l hl
    ext
    exact hpair l.1 l.2 (fun m hm => LinearMap.congr_fun hl ⟨m, hm⟩)
  have hΦ_bij : Function.Bijective Φ := by
    refine ⟨hΦ_inj, ?_⟩
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hΦ_inj, Subspace.dual_finrank_eq, hdim]
  let eΦ : L ≃ₗ[F] Module.Dual F M := LinearEquiv.ofBijective Φ hΦ_bij
  let rhs : V →ₗ[F] Module.Dual F M :=
    { toFun := fun x =>
        { toFun := fun m => B m.1 x
          map_add' := fun m₁ m₂ => by simp
          map_smul' := fun a m => by simp }
      map_add' := fun x₁ x₂ => by ext m; simp
      map_smul' := fun a x => by ext m; simp }
  let c : V →ₗ[F] V := LinearMap.id - L.subtype.comp (eΦ.symm.toLinearMap.comp rhs)
  refine ⟨c, ?_, ?_⟩
  · intro x
    have hsub : c x - x = -((eΦ.symm (rhs x) : L) : V) := by
      simp [c]
    rw [hsub]
    exact L.neg_mem (eΦ.symm (rhs x)).2
  · intro m hm x
    have hev : B m ((eΦ.symm (rhs x) : L) : V) = B m x := by
      have h1 : Φ (eΦ.symm (rhs x)) = rhs x := eΦ.apply_symm_apply (rhs x)
      exact LinearMap.congr_fun h1 ⟨m, hm⟩
    simp [c, hev]

/-- Helper: if `c : V →ₗ[F] V` satisfies `∀ x, c x - x ∈ L`, then for any `S`, `L ⊔ S.map c = L ⊔ S`. -/
private lemma sup_map_eq_sup_of_sub_mem {V : Type} [AddCommGroup V] [Module F V]
    {L S : Submodule F V} {c : V →ₗ[F] V} (hc : ∀ x, c x - x ∈ L) :
    L ⊔ S.map c = L ⊔ S := by
  apply le_antisymm
  · refine sup_le le_sup_left ?_
    rintro _ ⟨x, hx, rfl⟩
    have h1 : c x = (c x - x) + x := by abel
    rw [h1]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hc x)) (Submodule.mem_sup_right hx)
  · refine sup_le le_sup_left ?_
    intro x hx
    have h1 : x = -(c x - x) + c x := by abel
    rw [h1]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (L.neg_mem (hc x)))
      (Submodule.mem_sup_right ⟨x, hx, rfl⟩)

/-- Helper: if `c : V →ₗ[F] V` satisfies `∀ x, c x - x ∈ L` and `Disjoint L S`,
then `Disjoint L (S.map c)` and `c` is injective on `S`. -/
private lemma disjoint_map_of_sub_mem {V : Type} [AddCommGroup V] [Module F V]
    {L S : Submodule F V} {c : V →ₗ[F] V} (hc : ∀ x, c x - x ∈ L)
    (hdisj : Disjoint L S) :
    Disjoint L (S.map c) ∧ (∀ x ∈ S, c x = 0 → x = 0) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro y hyL ⟨x, hxS, rfl⟩
    have hxL : x ∈ L := by
      have h1 : x = c x - (c x - x) := by abel
      rw [h1]; exact L.sub_mem hyL (hc x)
    have hx0 : x = 0 := Submodule.disjoint_def.mp hdisj x hxL hxS
    rw [hx0, map_zero]
  · intro x hxS hcx
    have hxL : x ∈ L := by
      have h1 : x = -(c x - x) := by rw [hcx]; abel
      rw [h1]; exact L.neg_mem (hc x)
    exact Submodule.disjoint_def.mp hdisj x hxL hxS

/-- Helper: a 2×2 Jordan-0 split when `V = L ⊕ M` with `L ≤ leftRad B`, `B M M = 0`,
and `B` pairs `M` nondegenerately with `L` (`L ≠ ⊥`). -/
private lemma exists_jordan0_split_of_two_block {V : Type} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V]
    (B : LinearMap.BilinForm F V) (L M : Submodule F V)
    (hcompl : IsCompl L M) (hL_ne : L ≠ ⊥)
    (hL_rad : L ≤ leftRad B)
    (hMM : ∀ m₁ ∈ M, ∀ m₂ ∈ M, B m₁ m₂ = 0)
    (hpairL : ∀ l ∈ L, (∀ m ∈ M, B m l = 0) → l = 0) :
    ∃ U W : Submodule F V,
      IsCompl U W ∧
      (∀ u ∈ U, ∀ w ∈ W, B u w = 0 ∧ B w u = 0) ∧
      IsJordan0Block B U := by
  obtain ⟨l₀, hl₀L, hl₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL_ne
  have hex_m : ∃ m ∈ M, B m l₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hl₀_ne (hpairL l₀ hl₀L h)
  obtain ⟨m₁, hm₁M, hm₁_ne⟩ := hex_m
  let m₀ : V := (B m₁ l₀)⁻¹ • m₁
  have hm₀M : m₀ ∈ M := M.smul_mem _ hm₁M
  have hBm₀l₀ : B m₀ l₀ = 1 := by
    simp [m₀, hm₁_ne]
  let L₂ : Submodule F V := L ⊓ LinearMap.ker (B m₀)
  let M₂ : Submodule F V := M ⊓ LinearMap.ker (B.flip l₀)
  let U : Submodule F V := Submodule.span F {l₀, m₀}
  let W : Submodule F V := L₂ ⊔ M₂
  have hl₀_rad : ∀ y, B l₀ y = 0 := mem_leftRad_iff.mp (hL_rad hl₀L)
  have hBm₀m₀ : B m₀ m₀ = 0 := hMM m₀ hm₀M m₀ hm₀M
  have hU_ortho : ∀ u ∈ U, ∀ w ∈ W, B u w = 0 ∧ B w u = 0 := by
    intro u hu w hw
    rw [Submodule.mem_span_pair] at hu
    obtain ⟨a, b, rfl⟩ := hu
    rw [Submodule.mem_sup] at hw
    obtain ⟨l, hl, m, hm, rfl⟩ := hw
    have hlL : l ∈ L := hl.1
    have hBm₀l : B m₀ l = 0 := hl.2
    have hmM : m ∈ M := hm.1
    have hBml₀ : B m l₀ = 0 := hm.2
    have hl_rad : ∀ y, B l y = 0 := mem_leftRad_iff.mp (hL_rad hlL)
    constructor
    · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hl₀_rad, hBm₀l, hMM m₀ hm₀M m hmM, mul_zero, add_zero]
    · simp only [map_add, map_smul, LinearMap.add_apply, smul_eq_mul,
        hl_rad, hBml₀, hMM m hmM m₀ hm₀M, mul_zero, add_zero]
  have hcomplUW : IsCompl U W := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxU hxW
      rw [Submodule.mem_span_pair] at hxU
      obtain ⟨a, b, rfl⟩ := hxU
      rw [Submodule.mem_sup] at hxW
      obtain ⟨l, hl, m, hm, hlm⟩ := hxW
      have hLpart : a • l₀ - l = m - b • m₀ := by
        have : a • l₀ + b • m₀ = l + m := hlm.symm
        calc a • l₀ - l = (a • l₀ + b • m₀) - l - b • m₀ := by abel
          _ = (l + m) - l - b • m₀ := by rw [this]
          _ = m - b • m₀ := by abel
      have hLmem : a • l₀ - l ∈ L := L.sub_mem (L.smul_mem a hl₀L) hl.1
      have hMmem : m - b • m₀ ∈ M := M.sub_mem hm.1 (M.smul_mem b hm₀M)
      have h0 : a • l₀ - l = 0 :=
        Submodule.disjoint_def.mp hcompl.disjoint _ hLmem (hLpart ▸ hMmem)
      have hal : a • l₀ = l := sub_eq_zero.mp h0
      have hbm : b • m₀ = m := by
        have : m - b • m₀ = 0 := hLpart ▸ h0
        exact (sub_eq_zero.mp this).symm
      have hBm₀l : B m₀ l = 0 := hl.2
      have hBml₀ : B m l₀ = 0 := hm.2
      have ha0 : a = 0 := by
        have h1 : B m₀ (a • l₀) = B m₀ l := congrArg (B m₀) hal
        simp [hBm₀l₀, hBm₀l] at h1
        exact h1
      have hb0 : b = 0 := by
        have h1 : B (b • m₀) l₀ = B m l₀ := congrArg (fun z => B z l₀) hbm
        simp [hBm₀l₀, hBml₀] at h1
        exact h1
      simp [ha0, hb0]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hxLM : x ∈ L ⊔ M := by rw [hcompl.sup_eq_top]; trivial
      rw [Submodule.mem_sup] at hxLM
      obtain ⟨l, hlL, m, hmM, rfl⟩ := hxLM
      let a := B m₀ l
      let b := B m l₀
      have hl' : l - a • l₀ ∈ L₂ := ⟨L.sub_mem hlL (L.smul_mem a hl₀L),
        LinearMap.mem_ker.mpr (by simp [a, hBm₀l₀])⟩
      have hm' : m - b • m₀ ∈ M₂ := ⟨M.sub_mem hmM (M.smul_mem b hm₀M),
        LinearMap.mem_ker.mpr (by simp [b, hBm₀l₀])⟩
      have hu : a • l₀ + b • m₀ ∈ U := Submodule.mem_span_pair.mpr ⟨a, b, rfl⟩
      have hw : (l - a • l₀) + (m - b • m₀) ∈ W := Submodule.add_mem_sup hl' hm'
      have heq : l + m = (a • l₀ + b • m₀) + ((l - a • l₀) + (m - b • m₀)) := by abel
      rw [heq]
      exact Submodule.add_mem_sup hu hw
  refine ⟨U, W, hcomplUW, hU_ortho, ?_⟩
  let vU : Fin 2 → U := fun i =>
    if i = 0 then ⟨l₀, Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩⟩
    else ⟨m₀, Submodule.mem_span_pair.mpr ⟨0, 1, by simp⟩⟩
  have hvU_li : LinearIndependent F vU := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hgV : g 0 • l₀ + g 1 • m₀ = 0 := by
      have := congrArg Subtype.val hg
      simpa [Fin.sum_univ_two, vU] using this
    have h0 : g 0 • l₀ = 0 := by
      have hm : -(g 1 • m₀) ∈ M := M.neg_mem (M.smul_mem _ hm₀M)
      have hl : g 0 • l₀ ∈ L := L.smul_mem _ hl₀L
      have heq : g 0 • l₀ = -(g 1 • m₀) := eq_neg_of_add_eq_zero_left hgV
      exact Submodule.disjoint_def.mp hcompl.disjoint _ hl (heq ▸ hm)
    have h1 : g 1 • m₀ = 0 := by rw [h0, zero_add] at hgV; exact hgV
    have hm₀_ne : m₀ ≠ 0 := by intro h; rw [h, map_zero, LinearMap.zero_apply] at hBm₀l₀; exact zero_ne_one hBm₀l₀
    intro i; fin_cases i
    · exact (smul_eq_zero.mp h0).resolve_right hl₀_ne
    · exact (smul_eq_zero.mp h1).resolve_right hm₀_ne
  have hvU_sp : ⊤ ≤ Submodule.span F (Set.range vU) := by
    intro x _
    obtain ⟨a, b, hx⟩ := Submodule.mem_span_pair.mp x.2
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![a, b], ?_⟩
    ext
    simpa [Fin.sum_univ_two, vU] using hx
  refine ⟨2, by omega, Module.Basis.mk hvU_li hvU_sp, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [vU, hl₀_rad, hBm₀l₀, hBm₀m₀]

private lemma exists_dual_eq_one (F : Type) [Field F] {W : Type} [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {w : W} (hw : w ≠ 0) :
    ∃ φ : Module.Dual F W, φ w = 1 := by
  let b := Module.finBasis F W
  have hne : ∃ i, b.repr w i ≠ 0 := by
    by_contra h
    push Not at h
    apply hw
    rw [← b.sum_repr w]
    exact Finset.sum_eq_zero fun i _ => by simp [h i]
  obtain ⟨i, hi⟩ := hne
  refine ⟨(b.repr w i)⁻¹ • b.coord i, ?_⟩
  simp [hi]

private lemma surjective_dual_of_no_annihilator {A W : Type}
    [AddCommGroup A] [Module F A] [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (Ψ : A →ₗ[F] Module.Dual F W)
    (hann : ∀ w : W, (∀ a : A, Ψ a w = 0) → w = 0) :
    Function.Surjective Ψ := by
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl (LinearMap.range Ψ)
  have hT_ne : T ≠ ⊥ := fun h => hne (by rw [← sup_bot_eq (LinearMap.range Ψ), ← h, hT.sup_eq_top])
  obtain ⟨t, htT, ht_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT_ne
  have htT_ne : (⟨t, htT⟩ : T) ≠ 0 := fun h => ht_ne (congrArg Subtype.val h)
  obtain ⟨φT, hφT⟩ := exists_dual_eq_one F (W := T) htT_ne
  let e := Submodule.prodEquivOfIsCompl (LinearMap.range Ψ) T hT
  let φ : Module.Dual F (Module.Dual F W) :=
    φT.comp ((LinearMap.snd F (LinearMap.range Ψ) T).comp e.symm.toLinearMap)
  have hφ_t : φ t = 1 := by
    have ht_eq : e.symm t = (0, ⟨t, htT⟩) := by
      apply e.injective
      simp only [LinearEquiv.apply_symm_apply]
      change t = (0 : Module.Dual F W) + t
      simp
    simp [φ, ht_eq, hφT]
  have hφ_range : ∀ a : A, φ (Ψ a) = 0 := fun a => by
    have ha_eq : e.symm (Ψ a) = (⟨Ψ a, LinearMap.mem_range_self Ψ a⟩, 0) := by
      apply e.injective
      simp only [LinearEquiv.apply_symm_apply]
      change Ψ a = Ψ a + 0
      simp
    simp [φ, ha_eq]
  let w : W := (Module.evalEquiv F W).symm φ
  have hw0 : w = 0 := hann w fun a => by
    have h1 := LinearMap.congr_fun ((Module.evalEquiv F W).apply_symm_apply φ) (Ψ a)
    simpa [w] using h1.trans (hφ_range a)
  have hφ0 : φ = 0 := by
    have h1 := (Module.evalEquiv F W).apply_symm_apply φ
    rw [← h1]; change Module.evalEquiv F W w = 0; rw [hw0, map_zero]
  rw [hφ0, LinearMap.zero_apply] at hφ_t
  exact zero_ne_one hφ_t

set_option maxHeartbeats 800000 in
/-- For a degenerate bilinear form on a finite-dimensional space `V`, we can split off
an orthogonal direct summand `U` which is a 0-Jordan block `N_r` (`r ≥ 1`). -/
private lemma exists_jordan0_split :
    ∀ (n : ℕ) {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (B : LinearMap.BilinForm F V),
      Module.finrank F V = n → leftRad B ≠ ⊥ →
      ∃ U W : Submodule F V,
        IsCompl U W ∧
        (∀ u ∈ U, ∀ w ∈ W, B u w = 0 ∧ B w u = 0) ∧
        IsJordan0Block B U := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ B hn hdeg
    by_cases hLR : leftRad B ⊓ rightRad B ≠ ⊥
    · obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hLR
      have hvL : ∀ y, B v y = 0 := mem_leftRad_iff.mp hv_mem.1
      have hvR : ∀ y, B y v = 0 := mem_rightRad_iff.mp hv_mem.2
      let U : Submodule F V := Submodule.span F {v}
      obtain ⟨W, hW⟩ := Submodule.exists_isCompl U
      refine ⟨U, W, hW, ?_, ?_⟩
      · intro u hu w _
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
        simp [hvL, hvR]
      · refine ⟨1, Nat.one_pos, ?_, ?_⟩
        · have hvU : (⟨v, Submodule.subset_span (Set.mem_singleton v)⟩ : U) ≠ 0 := by
            intro h0; exact hv_ne (congrArg Subtype.val h0)
          exact Module.Basis.mk (v := fun _ : Fin 1 => (⟨v, Submodule.subset_span (Set.mem_singleton v)⟩ : U))
            (by
              rw [Fintype.linearIndependent_iff]
              intro g hg i
              fin_cases i
              simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
                Finset.sum_singleton, smul_eq_zero] at hg
              exact hg.resolve_right hvU)
            (by
              intro x _
              obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.2
              rw [Submodule.mem_span_range_iff_exists_fun]
              exact ⟨fun _ => c, by ext; simpa using hc⟩)
        · intro i j
          fin_cases i; fin_cases j
          simp [hvL]
    · push Not at hLR
      let L : Submodule F V := leftRad B
      let ΨL : V →ₗ[F] Module.Dual F L :=
        { toFun := fun y =>
            { toFun := fun l => B y l.1
              map_add' := fun l₁ l₂ => by simp
              map_smul' := fun a l => by simp }
          map_add' := fun y₁ y₂ => by ext l; simp
          map_smul' := fun a y => by ext l; simp }
      let K : Submodule F V := LinearMap.ker ΨL
      have hmemK : ∀ y, y ∈ K ↔ ∀ l ∈ L, B y l = 0 := by
        intro y; simp [K, ΨL, LinearMap.mem_ker, LinearMap.ext_iff]
      have hLK : L ≤ K := by
        intro l hl; rw [hmemK]; intro l' _; exact mem_leftRad_iff.mp hl l'
      have hΨL_surj : Function.Surjective ΨL := by
        apply surjective_dual_of_no_annihilator ΨL
        intro l hl
        have hlR : l.1 ∈ rightRad B := mem_rightRad_iff.mpr hl
        have hmem : l.1 ∈ leftRad B ⊓ rightRad B := ⟨l.2, hlR⟩
        rw [hLR] at hmem
        exact Subtype.ext hmem
      obtain ⟨M₀, hM₀⟩ := Submodule.exists_isCompl K
      let L_in_K : Submodule F K := L.comap K.subtype
      obtain ⟨Z_in_K, hZ_in_K⟩ := Submodule.exists_isCompl L_in_K
      let Z₀ : Submodule F V := Z_in_K.map K.subtype
      have hZ₀K : Z₀ ≤ K := Submodule.map_subtype_le K Z_in_K
      have hLZ₀_sup : L ⊔ Z₀ = K := by
        apply le_antisymm (sup_le hLK hZ₀K)
        intro x hxK
        have hmem : (⟨x, hxK⟩ : K) ∈ L_in_K ⊔ Z_in_K := by rw [hZ_in_K.sup_eq_top]; trivial
        obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hmem
        have hx : x = a.1 + b.1 := (congrArg Subtype.val hab).symm
        rw [hx]
        exact Submodule.add_mem_sup ha ⟨b, hb, rfl⟩
      have hLZ₀_disj : Disjoint L Z₀ := by
        rw [Submodule.disjoint_def]
        rintro x hxL ⟨b, hb, rfl⟩
        have hb0 : b = 0 := Submodule.disjoint_def.mp hZ_in_K.disjoint b hxL hb
        rw [hb0]; rfl
      have hM₀_dim : Module.finrank F M₀ = Module.finrank F L := by
        have h1 : Module.finrank F K + Module.finrank F M₀ = Module.finrank F V :=
          Submodule.finrank_add_eq_of_isCompl hM₀
        have h2 : Module.finrank F (LinearMap.range ΨL) + Module.finrank F K = Module.finrank F V :=
          LinearMap.finrank_range_add_finrank_ker ΨL
        rw [LinearMap.range_eq_top.mpr hΨL_surj, finrank_top, Subspace.dual_finrank_eq] at h2
        omega
      have hpairM₀L : ∀ l ∈ L, (∀ m ∈ M₀, B m l = 0) → l = 0 := by
        intro l hlL hm0
        have hlR : l ∈ rightRad B := by
          rw [mem_rightRad_iff]
          intro y
          have hy : y ∈ K ⊔ M₀ := by rw [hM₀.sup_eq_top]; trivial
          obtain ⟨k, hk, m, hm, rfl⟩ := Submodule.mem_sup.mp hy
          simp [(hmemK k).mp hk l hlL, hm0 m hm]
        have hmem : l ∈ leftRad B ⊓ rightRad B := ⟨hlL, hlR⟩
        rw [hLR] at hmem
        exact hmem
      obtain ⟨c₀, hc₀L, hc₀B⟩ := exists_clearL_map B L M₀ hpairM₀L hM₀_dim
      let M : Submodule F V := M₀.map c₀
      let Z : Submodule F V := Z₀.map c₀
      have hZK : Z ≤ K := by
        rintro _ ⟨z, hz, rfl⟩
        have h1 : c₀ z = (c₀ z - z) + z := by abel
        rw [h1]; exact K.add_mem (hLK (hc₀L z)) (hZ₀K hz)
      have hLZ_sup : L ⊔ Z = K := by
        rw [sup_map_eq_sup_of_sub_mem hc₀L, hLZ₀_sup]
      have hLZ_disj : Disjoint L Z := (disjoint_map_of_sub_mem hc₀L hLZ₀_disj).1
      have hKM_compl : IsCompl K M := by
        constructor
        · rw [Submodule.disjoint_def]
          rintro x hxK ⟨m, hm, rfl⟩
          have hmK : m ∈ K := by
            have h1 : m = c₀ m - (c₀ m - m) := by abel
            rw [h1]; exact K.sub_mem hxK (hLK (hc₀L m))
          have hm0 : m = 0 := Submodule.disjoint_def.mp hM₀.disjoint m hmK hm
          rw [hm0, map_zero]
        · rw [codisjoint_iff, ← hLZ_sup, sup_assoc, sup_comm Z, ← sup_assoc,
            sup_map_eq_sup_of_sub_mem hc₀L, sup_assoc, sup_comm M₀, ← sup_assoc,
            hLZ_sup, hM₀.sup_eq_top]
      have hB_MZ : ∀ m ∈ M, ∀ z ∈ Z, B m z = 0 := by
        rintro _ ⟨m, hm, rfl⟩ _ ⟨z, hz, rfl⟩
        have hsub : c₀ m = (c₀ m - m) + m := by abel
        rw [hsub, map_add, LinearMap.add_apply, mem_leftRad_iff.mp (hc₀L m), zero_add]
        exact hc₀B m hm z
      have hB_MM : ∀ m₁ ∈ M, ∀ m₂ ∈ M, B m₁ m₂ = 0 := by
        rintro _ ⟨m₁, hm₁, rfl⟩ _ ⟨m₂, hm₂, rfl⟩
        have hsub : c₀ m₁ = (c₀ m₁ - m₁) + m₁ := by abel
        rw [hsub, map_add, LinearMap.add_apply, mem_leftRad_iff.mp (hc₀L m₁), zero_add]
        exact hc₀B m₁ hm₁ m₂
      have hB_ZL : ∀ z ∈ Z, ∀ l ∈ L, B z l = 0 := fun z hz l hl => (hmemK z).mp (hZK hz) l hl
      have hpairML : ∀ l ∈ L, (∀ m ∈ M, B m l = 0) → l = 0 := by
        intro l hlL hm
        apply hpairM₀L l hlL
        intro m hm₀
        have h1 := hm (c₀ m) ⟨m, hm₀, rfl⟩
        have hsub : c₀ m = (c₀ m - m) + m := by abel
        rw [hsub, map_add, LinearMap.add_apply, mem_leftRad_iff.mp (hc₀L m), zero_add] at h1
        exact h1
      have hM_dim : Module.finrank F M = Module.finrank F L := by
        have h1 : Module.finrank F K + Module.finrank F M = Module.finrank F V :=
          Submodule.finrank_add_eq_of_isCompl hKM_compl
        have h2 : Module.finrank F K + Module.finrank F M₀ = Module.finrank F V :=
          Submodule.finrank_add_eq_of_isCompl hM₀
        omega
      have hL_pos : 0 < Module.finrank F L :=
        Nat.pos_of_ne_zero fun h => hdeg (Submodule.finrank_eq_zero.mp h)
      have hZ_lt : Module.finrank F Z < n := by
        have h1 : Module.finrank F L + Module.finrank F Z = Module.finrank F K := by
          have := Submodule.finrank_sup_add_finrank_inf_eq L Z
          rw [hLZ_sup, hLZ_disj.eq_bot, finrank_bot, add_zero] at this
          exact this.symm
        have h2 : Module.finrank F K + Module.finrank F M = n := by
          rw [← hn]; exact Submodule.finrank_add_eq_of_isCompl hKM_compl
        omega
      by_cases hZ_bot : Z = ⊥
      · have hLM : IsCompl L M := by
          have hLK_eq : L = K := by rw [← hLZ_sup, hZ_bot, sup_bot_eq]
          rwa [hLK_eq]
        exact exists_jordan0_split_of_two_block B L M hLM hdeg le_rfl hB_MM hpairML
      · by_cases hZ_rad : leftRad (B.restrict Z) = ⊥
        · have hBZ_inj : Function.Injective (B.restrict Z) := LinearMap.ker_eq_bot.mp hZ_rad
          have hBZ_bij : Function.Bijective (B.restrict Z) := by
            refine ⟨hBZ_inj, ?_⟩
            rw [← LinearMap.range_eq_top]
            apply Submodule.eq_top_of_finrank_eq
            rw [LinearMap.finrank_range_of_inj hBZ_inj, Subspace.dual_finrank_eq]
          have hBZ_flip_bij : Function.Bijective (B.restrict Z).flip := by
            have hker : LinearMap.ker (B.restrict Z).flip = ⊥ := by
              rw [eq_bot_iff]
              intro z hz
              have hz0 : ∀ z' : Z, B z'.1 z.1 = 0 :=
                fun z' => LinearMap.congr_fun (LinearMap.mem_ker.mp hz) z'
              by_contra hne
              obtain ⟨φ, hφ⟩ := exists_dual_eq_one F hne
              obtain ⟨z', hz'⟩ := hBZ_bij.2 φ
              have h1 : B z'.1 z.1 = φ z := LinearMap.congr_fun hz' z
              rw [hz0 z', hφ] at h1
              exact zero_ne_one h1
            have hinj := LinearMap.ker_eq_bot.mp hker
            refine ⟨hinj, ?_⟩
            rw [← LinearMap.range_eq_top]
            apply Submodule.eq_top_of_finrank_eq
            rw [LinearMap.finrank_range_of_inj hinj, Subspace.dual_finrank_eq]
          let eZ : Z ≃ₗ[F] Module.Dual F Z := LinearEquiv.ofBijective (B.restrict Z).flip hBZ_flip_bij
          let zRhs : M →ₗ[F] Module.Dual F Z :=
            { toFun := fun m =>
                { toFun := fun z => B z.1 m.1
                  map_add' := fun z₁ z₂ => by simp
                  map_smul' := fun a z => by simp }
              map_add' := fun m₁ m₂ => by ext z; simp
              map_smul' := fun a m => by ext z; simp }
          let zMap : M →ₗ[F] Z := eZ.symm.toLinearMap.comp zRhs
          have hzMap : ∀ (m : M) (z : Z), B z.1 (zMap m).1 = B z.1 m.1 := fun m z => by
            have h1 := eZ.apply_symm_apply
              ({ toFun := fun z : Z => B z.1 m.1, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp } : Module.Dual F Z)
            exact LinearMap.congr_fun h1 z
          let M₁ : Submodule F V := LinearMap.range (M.subtype - Z.subtype.comp zMap)
          have hpairM₁L : ∀ l ∈ L, (∀ m ∈ M₁, B m l = 0) → l = 0 := by
            intro l hlL hm₁
            apply hpairML l hlL
            intro m hm
            have h1 := hm₁ (m - (zMap ⟨m, hm⟩).1) ⟨⟨m, hm⟩, rfl⟩
            simp [hB_ZL _ (zMap ⟨m, hm⟩).2 l hlL] at h1
            exact h1
          have hKM₁_compl : IsCompl K M₁ := by
            constructor
            · rw [Submodule.disjoint_def]
              rintro x hxK ⟨m, rfl⟩
              have hmK : m.1 ∈ K := by
                have h1 : m.1 = (m.1 - (zMap m).1) + (zMap m).1 := by abel
                rw [h1]; exact K.add_mem hxK (hZK (zMap m).2)
              have hm0 : m.1 = 0 := Submodule.disjoint_def.mp hKM_compl.disjoint m.1 hmK m.2
              have hm' : m = 0 := Subtype.ext hm0
              rw [hm', map_zero]
            · rw [codisjoint_iff, eq_top_iff]
              intro x _
              have hx : x ∈ K ⊔ M := by rw [hKM_compl.sup_eq_top]; trivial
              obtain ⟨k, hk, m, hm, rfl⟩ := Submodule.mem_sup.mp hx
              have heq : k + m = (k + (zMap ⟨m, hm⟩).1) + (m - (zMap ⟨m, hm⟩).1) := by abel
              rw [heq]
              exact Submodule.add_mem_sup (K.add_mem hk (hZK (zMap ⟨m, hm⟩).2)) ⟨⟨m, hm⟩, rfl⟩
          have hM₁_dim : Module.finrank F M₁ = Module.finrank F L := by
            have h1 := Submodule.finrank_add_eq_of_isCompl hKM₁_compl
            have h2 := Submodule.finrank_add_eq_of_isCompl hKM_compl
            omega
          obtain ⟨c₁, hc₁L, hc₁B⟩ := exists_clearL_map B L M₁ hpairM₁L hM₁_dim
          let M₂ : Submodule F V := M₁.map c₁
          let Z₂ : Submodule F V := Z.map c₁
          have hB_M₂Z₂ : ∀ m ∈ M₂, ∀ z ∈ Z₂, B m z = 0 := by
            rintro _ ⟨m, hm, rfl⟩ _ ⟨z, hz, rfl⟩
            have hsub : c₁ m = (c₁ m - m) + m := by abel
            rw [hsub, map_add, LinearMap.add_apply, mem_leftRad_iff.mp (hc₁L m), zero_add]
            exact hc₁B m hm z
          have hB_Z₂M₂ : ∀ z ∈ Z₂, ∀ m ∈ M₂, B z m = 0 := by
            rintro _ ⟨z, hz, rfl⟩ _ ⟨_, ⟨m, rfl⟩, rfl⟩
            have hsubz : c₁ z = (c₁ z - z) + z := by abel
            rw [hsubz, map_add, LinearMap.add_apply, mem_leftRad_iff.mp (hc₁L z), zero_add]
            change B z (c₁ (m.1 - (zMap m).1)) = 0
            have hsubm : c₁ (m.1 - (zMap m).1) = (c₁ (m.1 - (zMap m).1) - (m.1 - (zMap m).1)) + (m.1 - (zMap m).1) := by abel
            rw [hsubm, map_add, hB_ZL z hz _ (hc₁L _), zero_add, map_sub, hzMap m ⟨z, hz⟩, sub_self]
          have hB_M₂M₂ : ∀ m₁ ∈ M₂, ∀ m₂ ∈ M₂, B m₁ m₂ = 0 := by
            rintro _ ⟨m₁, hm₁, rfl⟩ _ ⟨m₂, hm₂, rfl⟩
            have hsub : c₁ m₁ = (c₁ m₁ - m₁) + m₁ := by abel
            rw [hsub, map_add, LinearMap.add_apply, mem_leftRad_iff.mp (hc₁L m₁), zero_add]
            exact hc₁B m₁ hm₁ m₂
          have hB_Z₂L : ∀ z ∈ Z₂, ∀ l ∈ L, B z l = 0 := by
            rintro _ ⟨z, hz, rfl⟩ l hl
            have hsub : c₁ z = (c₁ z - z) + z := by abel
            rw [hsub, map_add, LinearMap.add_apply, mem_leftRad_iff.mp (hc₁L z), zero_add]
            exact hB_ZL z hz l hl
          have hpairM₂L : ∀ l ∈ L, (∀ m ∈ M₂, B m l = 0) → l = 0 := by
            intro l hlL hm
            apply hpairM₁L l hlL
            intro m hm₁
            have h1 := hm (c₁ m) ⟨m, hm₁, rfl⟩
            have hsub : c₁ m = (c₁ m - m) + m := by abel
            rw [hsub, map_add, LinearMap.add_apply, mem_leftRad_iff.mp (hc₁L m), zero_add] at h1
            exact h1
          have hLM₂Z₂_compl : IsCompl (L ⊔ M₂) Z₂ := by
            have hLZ₂_sup : L ⊔ Z₂ = K := by rw [sup_map_eq_sup_of_sub_mem hc₁L, hLZ_sup]
            have hLZ₂_disj : Disjoint L Z₂ := (disjoint_map_of_sub_mem hc₁L hLZ_disj).1
            have hKM₂_compl : IsCompl K M₂ := by
              constructor
              · rw [Submodule.disjoint_def]
                rintro x hxK ⟨m, hm, rfl⟩
                have hmK : m ∈ K := by
                  have h1 : m = c₁ m - (c₁ m - m) := by abel
                  rw [h1]; exact K.sub_mem hxK (hLK (hc₁L m))
                have hm0 : m = 0 := Submodule.disjoint_def.mp hKM₁_compl.disjoint m hmK hm
                rw [hm0, map_zero]
              · rw [codisjoint_iff, ← hLZ₂_sup, sup_assoc, sup_comm Z₂, ← sup_assoc,
                  sup_map_eq_sup_of_sub_mem hc₁L, sup_assoc, sup_comm M₁, ← sup_assoc,
                  hLZ₂_sup, hKM₁_compl.sup_eq_top]
            constructor
            · rw [Submodule.disjoint_def]
              intro x hxLM₂ hxZ₂
              obtain ⟨l, hl, m, hm, rfl⟩ := Submodule.mem_sup.mp hxLM₂
              have hmK : m ∈ K := by
                have h1 : m = (l + m) - l := by abel
                rw [h1]; exact K.sub_mem (hLZ₂_sup ▸ Submodule.mem_sup_right hxZ₂) (hLK hl)
              have hm0 : m = 0 := Submodule.disjoint_def.mp hKM₂_compl.disjoint m hmK hm
              rw [hm0, add_zero] at hxZ₂ ⊢
              exact Submodule.disjoint_def.mp hLZ₂_disj l hl hxZ₂
            · rw [codisjoint_iff, sup_comm (L ⊔ M₂), ← sup_assoc, sup_comm Z₂ L, hLZ₂_sup,
                hKM₂_compl.sup_eq_top]
          let P : Submodule F V := L ⊔ M₂
          have hLP_disj : Disjoint L M₂ := by
            rw [Submodule.disjoint_def]
            intro x hxL hxM₂
            have hxK : x ∈ K := hLK hxL
            obtain ⟨m, hm, rfl⟩ := hxM₂
            have hmK : m ∈ K := by
              have h1 : m = c₁ m - (c₁ m - m) := by abel
              rw [h1]; exact K.sub_mem hxK (hLK (hc₁L m))
            have hm0 : m = 0 := Submodule.disjoint_def.mp hKM₁_compl.disjoint m hmK hm
            rw [hm0, map_zero]
          let L_P : Submodule F P := L.comap P.subtype
          let M_P : Submodule F P := M₂.comap P.subtype
          have hLM_P : IsCompl L_P M_P := by
            constructor
            · rw [Submodule.disjoint_def]
              intro x hxL hxM; ext; exact Submodule.disjoint_def.mp hLP_disj x.1 hxL hxM
            · rw [codisjoint_iff, eq_top_iff]
              intro x _
              obtain ⟨l, hl, m, hm, hlm⟩ := Submodule.mem_sup.mp x.2
              have heq : x = ⟨l, Submodule.mem_sup_left hl⟩ + ⟨m, Submodule.mem_sup_right hm⟩ := by
                ext; exact hlm.symm
              rw [heq]
              exact Submodule.add_mem_sup hl hm
          have hL_P_ne : L_P ≠ ⊥ := by
            intro hbot
            apply hdeg
            rw [eq_bot_iff]; intro l hl
            have h0 : (⟨l, Submodule.mem_sup_left hl⟩ : P) = 0 := by
              have : (⟨l, Submodule.mem_sup_left hl⟩ : P) ∈ L_P := hl
              rw [hbot] at this; exact this
            exact congrArg Subtype.val h0
          obtain ⟨U_P, W_P, hUWP, hUWP_ortho, hUWP_J⟩ :=
            exists_jordan0_split_of_two_block (B.restrict P) L_P M_P hLM_P hL_P_ne
              (fun l hl => by rw [mem_leftRad_iff]; intro y; exact mem_leftRad_iff.mp hl y.1)
              (fun m₁ hm₁ m₂ hm₂ => hB_M₂M₂ m₁.1 hm₁ m₂.1 hm₂)
              (fun l hl hm => by
                ext; exact hpairM₂L l.1 hl (fun m hm' => hm ⟨m, Submodule.mem_sup_right hm'⟩ hm'))
          let U : Submodule F V := U_P.map P.subtype
          let W : Submodule F V := W_P.map P.subtype ⊔ Z₂
          have hUW_compl : IsCompl U W := by
            have hUW_P_sup : U ⊔ W_P.map P.subtype = P := by
              apply le_antisymm (sup_le (Submodule.map_subtype_le P U_P) (Submodule.map_subtype_le P W_P))
              intro x hxP
              have hm : (⟨x, hxP⟩ : P) ∈ U_P ⊔ W_P := by rw [hUWP.sup_eq_top]; trivial
              obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hm
              have hx : x = a.1 + b.1 := (congrArg Subtype.val hab).symm
              rw [hx]
              exact Submodule.add_mem_sup ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
            constructor
            · rw [Submodule.disjoint_def]
              rintro x ⟨u, hu, rfl⟩ hxW
              obtain ⟨_, ⟨w, hw, rfl⟩, z, hz, hwz⟩ := Submodule.mem_sup.mp hxW
              simp only [Submodule.coe_subtype] at hwz
              have hzP : z ∈ P := by
                have h1 : z = u.1 - w.1 := by rw [← hwz]; abel
                rw [h1]; exact P.sub_mem u.2 w.2
              have hz0 : z = 0 := Submodule.disjoint_def.mp hLM₂Z₂_compl.disjoint z hzP hz
              rw [hz0, add_zero] at hwz
              have huw : u = w := Subtype.ext hwz.symm
              have hu0 : u = 0 := Submodule.disjoint_def.mp hUWP.disjoint u hu (huw ▸ hw)
              rw [hu0]; rfl
            · rw [codisjoint_iff, ← sup_assoc, hUW_P_sup, hLM₂Z₂_compl.sup_eq_top]
          refine ⟨U, W, hUW_compl, ?_, ?_⟩
          · rintro _ ⟨u, hu, rfl⟩ w hw
            obtain ⟨_, ⟨w₁, hw₁, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.mp hw
            have hPZ : B u.1 z = 0 ∧ B z u.1 = 0 := by
              obtain ⟨l, hl, m, hm, hlm⟩ := Submodule.mem_sup.mp u.2
              rw [← hlm]
              exact ⟨by simp [mem_leftRad_iff.mp hl, hB_M₂Z₂ m hm z hz],
                     by simp [hB_Z₂L z hz l hl, hB_Z₂M₂ z hz m hm]⟩
            have hPW := hUWP_ortho u hu w₁ hw₁
            have hPW1 : B u.1 w₁.1 = 0 := hPW.1
            have hPW2 : B w₁.1 u.1 = 0 := hPW.2
            exact ⟨by simp only [Submodule.coe_subtype, map_add, hPW1, hPZ.1, add_zero],
                   by simp only [Submodule.coe_subtype, map_add, LinearMap.add_apply, hPW2, hPZ.2, add_zero]⟩
          · obtain ⟨r, hr, b, hJ⟩ := hUWP_J
            let eU : U_P ≃ₗ[F] U := (LinearEquiv.ofInjective (P.subtype.comp U_P.subtype)
              (Subtype.val_injective.comp Subtype.val_injective)).trans (LinearEquiv.ofEq _ _ (by
                ext x; simp [U, LinearMap.mem_range]))
            refine ⟨r, hr, b.map eU, fun i j => ?_⟩
            have hval : ∀ k, (eU (b k) : V) = ((b k : U_P) : P).1 := fun k => rfl
            simpa [hval] using hJ i j
        · obtain ⟨J_Z, Z₂_Z, hJZ_compl, hJZ_ortho, ⟨s, hs_pos, bJ, hJ⟩⟩ :=
            ih (Module.finrank F Z) hZ_lt (B.restrict Z) rfl hZ_rad
          let J : Submodule F V := J_Z.map Z.subtype
          let Z₂ : Submodule F V := Z₂_Z.map Z.subtype
          let u : Fin s → V := fun i => ((bJ i : J_Z) : Z).1
          have huJ : ∀ i, u i ∈ J := fun i => ⟨bJ i, (bJ i).2, rfl⟩
          have huZ : ∀ i, u i ∈ Z := fun i => (bJ i).1.2
          have hBu : ∀ i j : Fin s, B (u i) (u j) = if i.1 = j.1 + 1 then 1 else 0 := hJ
          have hJZ₂_sup : J ⊔ Z₂ = Z := by
            apply le_antisymm (sup_le (Submodule.map_subtype_le Z J_Z) (Submodule.map_subtype_le Z Z₂_Z))
            intro z hzZ
            have hm : (⟨z, hzZ⟩ : Z) ∈ J_Z ⊔ Z₂_Z := by rw [hJZ_compl.sup_eq_top]; trivial
            obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hm
            have hz : z = a.1 + b.1 := (congrArg Subtype.val hab).symm
            rw [hz]
            exact Submodule.add_mem_sup ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          have hJZ₂_disj : Disjoint J Z₂ := by
            rw [Submodule.disjoint_def]
            rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
            have heq : a = b := Subtype.ext hab.symm
            have ha0 : a = 0 := Submodule.disjoint_def.mp hJZ_compl.disjoint a ha (heq ▸ hb)
            rw [ha0]; rfl
          have hJZ₂_ortho : ∀ x ∈ J, ∀ y ∈ Z₂, B x y = 0 ∧ B y x = 0 := by
            rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
            exact hJZ_ortho a ha b hb
          have hZ₂Z : Z₂ ≤ Z := Submodule.map_subtype_le Z Z₂_Z
          let corrJ : V →ₗ[F] V :=
            { toFun := fun m =>
                m - ∑ k : Fin (s - 1), B (u ⟨k.1 + 1, by omega⟩) m • u ⟨k.1, by omega⟩
              map_add' := fun m₁ m₂ => by
                simp only [map_add, add_smul, Finset.sum_add_distrib]; abel
              map_smul' := fun a m => by
                simp only [map_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply, smul_sub] }
          have hcorrJ_sub : ∀ x, corrJ x - x ∈ J := by
            intro x
            have h1 : corrJ x - x = -(∑ k : Fin (s - 1), B (u ⟨k.1 + 1, by omega⟩) x • u ⟨k.1, by omega⟩) := by
              simp [corrJ]
            rw [h1]
            exact J.neg_mem (Submodule.sum_mem J fun k _ => J.smul_mem _ (huJ _))
          have hcorrJ_u : ∀ (i : Fin s) (x : V), 0 < i.1 → B (u i) (corrJ x) = 0 := by
            intro i x hi
            simp only [corrJ, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_sum, map_smul,
              smul_eq_mul, hBu]
            have hsum : ∑ k : Fin (s - 1), B (u ⟨k.1 + 1, by omega⟩) x *
                (if i.1 = k.1 + 1 then (1 : F) else 0) = B (u i) x := by
              let k₀ : Fin (s - 1) := ⟨i.1 - 1, by omega⟩
              rw [Finset.sum_eq_single k₀]
              · have hk₀ : (⟨k₀.1 + 1, by omega⟩ : Fin s) = i := Fin.ext (by dsimp [k₀]; omega)
                have hcond : i.1 = k₀.1 + 1 := by dsimp [k₀]; omega
                simp [hk₀, hcond]
              · intro k _ hk
                have hne : i.1 ≠ k.1 + 1 := by
                  intro heq; apply hk; exact Fin.ext (by dsimp [k₀]; omega)
                simp [hne]
              · intro hk; exact (hk (Finset.mem_univ k₀)).elim
            rw [hsum, sub_self]
          have hcorrJ_L : ∀ x, ∀ l ∈ L, B (corrJ x) l = B x l := by
            intro x l hl
            have h1 : corrJ x = (corrJ x - x) + x := by abel
            rw [h1, map_add, LinearMap.add_apply,
              hB_ZL _ (hJZ₂_sup ▸ Submodule.mem_sup_left (hcorrJ_sub x)) l hl, zero_add]
          let M₁ : Submodule F V := M.map corrJ
          have hKM₁_compl : IsCompl K M₁ := by
            constructor
            · rw [Submodule.disjoint_def]
              rintro x hxK ⟨m, hm, rfl⟩
              have hmK : m ∈ K := by
                have h1 : m = corrJ m - (corrJ m - m) := by abel
                rw [h1]; exact K.sub_mem hxK (hZK (hJZ₂_sup ▸ Submodule.mem_sup_left (hcorrJ_sub m)))
              have hm0 : m = 0 := Submodule.disjoint_def.mp hKM_compl.disjoint m hmK hm
              rw [hm0, map_zero]
            · rw [codisjoint_iff, eq_top_iff]
              intro x _
              have hx : x ∈ K ⊔ M := by rw [hKM_compl.sup_eq_top]; trivial
              obtain ⟨k, hk, m, hm, rfl⟩ := Submodule.mem_sup.mp hx
              have heq : k + m = (k - (corrJ m - m)) + corrJ m := by abel
              rw [heq]
              exact Submodule.add_mem_sup
                (K.sub_mem hk (hZK (hJZ₂_sup ▸ Submodule.mem_sup_left (hcorrJ_sub m))))
                ⟨m, hm, rfl⟩
          have hM₁_dim : Module.finrank F M₁ = Module.finrank F L := by
            have h1 := Submodule.finrank_add_eq_of_isCompl hKM₁_compl
            have h2 := Submodule.finrank_add_eq_of_isCompl hKM_compl
            omega
          have hpairM₁L : ∀ l ∈ L, (∀ m ∈ M₁, B m l = 0) → l = 0 := by
            intro l hlL hm₁
            apply hpairML l hlL
            intro m hm
            have h1 := hm₁ (corrJ m) ⟨m, hm, rfl⟩
            rwa [hcorrJ_L m l hlL] at h1
          obtain ⟨c₁, hc₁L, hc₁B⟩ := exists_clearL_map B L M₁ hpairM₁L hM₁_dim
          let M' : Submodule F V := M₁.map c₁
          let J' : Submodule F V := J.map c₁
          let Z₂' : Submodule F V := Z₂.map c₁
          let u' : Fin s → V := fun i => c₁ (u i)
          have hBc₁_left : ∀ x y, B (c₁ x) y = B x y := fun x y => by
            have h1 : c₁ x = (c₁ x - x) + x := by abel
            rw [h1, map_add, LinearMap.add_apply, mem_leftRad_iff.mp (hc₁L x), zero_add]
          have hBc₁_right_Z : ∀ z ∈ Z, ∀ y, B z (c₁ y) = B z y := fun z hz y => by
            have h1 : c₁ y = (c₁ y - y) + y := by abel
            rw [h1, map_add, hB_ZL z hz _ (hc₁L y), zero_add]
          have hBu' : ∀ i j : Fin s, B (u' i) (u' j) = if i.1 = j.1 + 1 then 1 else 0 := fun i j => by
            rw [hBc₁_left, hBc₁_right_Z _ (huZ i), hBu]
          have hBu'_M' : ∀ (i : Fin s) (m : V), m ∈ M' → 0 < i.1 → B (u' i) m = 0 := by
            rintro i _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩ hi
            rw [hBc₁_left, hBc₁_right_Z _ (huZ i)]
            exact hcorrJ_u i m hi
          have hB_M'M' : ∀ m₁ ∈ M', ∀ m₂ ∈ M', B m₁ m₂ = 0 := by
            rintro _ ⟨m₁, hm₁, rfl⟩ _ ⟨m₂, hm₂, rfl⟩
            rw [hBc₁_left]; exact hc₁B m₁ hm₁ m₂
          have hB_M'J' : ∀ m ∈ M', ∀ x ∈ J', B m x = 0 := by
            rintro _ ⟨m, hm, rfl⟩ _ ⟨x, hx, rfl⟩
            rw [hBc₁_left]; exact hc₁B m hm x
          have hB_M'Z₂' : ∀ m ∈ M', ∀ z ∈ Z₂', B m z = 0 := by
            rintro _ ⟨m, hm, rfl⟩ _ ⟨z, hz, rfl⟩
            rw [hBc₁_left]; exact hc₁B m hm z
          have hB_J'Z₂' : ∀ x ∈ J', ∀ z ∈ Z₂', B x z = 0 ∧ B z x = 0 := by
            rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩
            have hxZ : x ∈ Z := hJZ₂_sup ▸ Submodule.mem_sup_left hx
            have hzZ : z ∈ Z := hZ₂Z hz
            rw [hBc₁_left, hBc₁_right_Z x hxZ, hBc₁_left, hBc₁_right_Z z hzZ]
            exact hJZ₂_ortho x hx z hz
          have hB_J'L : ∀ x ∈ J', ∀ l ∈ L, B x l = 0 := by
            rintro _ ⟨x, hx, rfl⟩ l hl
            rw [hBc₁_left]; exact hB_ZL x (hJZ₂_sup ▸ Submodule.mem_sup_left hx) l hl
          have hB_Z₂'L : ∀ z ∈ Z₂', ∀ l ∈ L, B z l = 0 := by
            rintro _ ⟨z, hz, rfl⟩ l hl
            rw [hBc₁_left]; exact hB_ZL z (hZ₂Z hz) l hl
          have hLZ'_sup : L ⊔ (J' ⊔ Z₂') = K := by
            have h1 : J' ⊔ Z₂' = Z.map c₁ := by rw [← Submodule.map_sup, hJZ₂_sup]
            rw [h1, sup_map_eq_sup_of_sub_mem hc₁L, hLZ_sup]
          have hKM'_compl : IsCompl K M' := by
            constructor
            · rw [Submodule.disjoint_def]
              rintro x hxK ⟨m, hm, rfl⟩
              have hmK : m ∈ K := by
                have h1 : m = c₁ m - (c₁ m - m) := by abel
                rw [h1]; exact K.sub_mem hxK (hLK (hc₁L m))
              have hm0 : m = 0 := Submodule.disjoint_def.mp hKM₁_compl.disjoint m hmK hm
              rw [hm0, map_zero]
            · rw [codisjoint_iff, ← hLZ'_sup, sup_assoc, sup_comm (J' ⊔ Z₂'), ← sup_assoc,
                sup_map_eq_sup_of_sub_mem hc₁L, sup_assoc, sup_comm M₁, ← sup_assoc,
                hLZ'_sup, hKM₁_compl.sup_eq_top]
          have hL_J'Z₂'_disj : Disjoint L (J' ⊔ Z₂') := by
            have h1 : J' ⊔ Z₂' = Z.map c₁ := by rw [← Submodule.map_sup, hJZ₂_sup]
            rw [h1]; exact (disjoint_map_of_sub_mem hc₁L hLZ_disj).1
          have hJ'Z₂'_disj : Disjoint J' Z₂' := by
            rw [Submodule.disjoint_def]
            rintro _ ⟨x, hx, rfl⟩ ⟨z, hz, hxz⟩
            have hxz0 : x - z = 0 := (disjoint_map_of_sub_mem hc₁L hLZ_disj).2 (x - z)
              (Z.sub_mem (hJZ₂_sup ▸ Submodule.mem_sup_left hx) (hZ₂Z hz))
              (by rw [map_sub, hxz, sub_self])
            have hxeq : x = z := sub_eq_zero.mp hxz0
            have hx0 : x = 0 := Submodule.disjoint_def.mp hJZ₂_disj x hx (hxeq ▸ hz)
            rw [hx0, map_zero]
          have hu'J' : ∀ i : Fin s, u' i ∈ J' := fun i => ⟨u i, huJ i, rfl⟩
          have hu'_basis : ∀ x ∈ J', ∃! g : Fin s → F, x = ∑ i : Fin s, g i • u' i := by
            rintro _ ⟨x, hx, rfl⟩
            obtain ⟨a, ha, rfl⟩ := hx
            refine ⟨fun i => bJ.repr ⟨a, ha⟩ i, ?_, ?_⟩
            · have ha_sum : (⟨a, ha⟩ : J_Z) = ∑ i : Fin s, bJ.repr ⟨a, ha⟩ i • bJ i :=
                (bJ.sum_repr ⟨a, ha⟩).symm
              let emb : J_Z →ₗ[F] V := Z.subtype.comp J_Z.subtype
              have hval : (a : V) = ∑ i : Fin s, bJ.repr ⟨a, ha⟩ i • u i := by
                conv_lhs => rw [← show emb ⟨a, ha⟩ = a.1 from rfl, ha_sum]
                rw [map_sum]
                exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
              change c₁ a.1 = ∑ i : Fin s, bJ.repr ⟨a, ha⟩ i • u' i
              rw [hval, map_sum]
              exact Finset.sum_congr rfl fun i _ => by rw [map_smul]
            · intro g hg
              have hdiff : c₁ (a.1 - ∑ i : Fin s, g i • u i) = 0 := by
                rw [map_sub, map_sum]
                have hsum : ∑ i : Fin s, c₁ (g i • u i) = ∑ i : Fin s, g i • u' i :=
                  Finset.sum_congr rfl fun i _ => by rw [map_smul]
                rw [hsum]
                exact sub_eq_zero.mpr hg
              have hmemZ : a.1 - ∑ i : Fin s, g i • u i ∈ Z :=
                Z.sub_mem a.2 (Submodule.sum_mem Z fun i _ => Z.smul_mem _ (huZ i))
              have h0 := (disjoint_map_of_sub_mem hc₁L hLZ_disj).2 _ hmemZ hdiff
              have ha_eq : (⟨a, ha⟩ : J_Z) = ∑ i : Fin s, g i • bJ i := by
                ext; simpa [u] using sub_eq_zero.mp h0
              funext i
              have := congrArg (fun t => bJ.repr t i) ha_eq
              simpa [Finsupp.single_apply] using this.symm
          by_cases hlam : ∀ m ∈ M', B (u' ⟨0, hs_pos⟩) m = 0
          · let W : Submodule F V := L ⊔ M' ⊔ Z₂'
            have hJW_compl : IsCompl J' W := by
              constructor
              · rw [Submodule.disjoint_def]
                intro x hxJ' hxW
                obtain ⟨lm, hlm, z, hz, hlmz⟩ := Submodule.mem_sup.mp hxW
                obtain ⟨l, hl, m, hm, rfl⟩ := Submodule.mem_sup.mp hlm
                have hmK : m ∈ K := by
                  have h1 : m = x - l - z := by rw [← hlmz]; abel
                  rw [h1]
                  exact K.sub_mem (K.sub_mem (hLZ'_sup ▸ Submodule.mem_sup_right (Submodule.mem_sup_left hxJ')) (hLK hl))
                    (hLZ'_sup ▸ Submodule.mem_sup_right (Submodule.mem_sup_right hz))
                have hm0 : m = 0 := Submodule.disjoint_def.mp hKM'_compl.disjoint m hmK hm
                rw [hm0, add_zero] at hlmz
                have hl0 : l = 0 := by
                  have hlJZ : l ∈ J' ⊔ Z₂' := by
                    have h1 : l = x - z := by rw [← hlmz]; abel
                    rw [h1]; exact Submodule.sub_mem _ (Submodule.mem_sup_left hxJ') (Submodule.mem_sup_right hz)
                  exact Submodule.disjoint_def.mp hL_J'Z₂'_disj l hl hlJZ
                rw [hl0, zero_add] at hlmz
                exact Submodule.disjoint_def.mp hJ'Z₂'_disj x hxJ' (hlmz ▸ hz)
              · rw [codisjoint_iff]
                have h1 : J' ⊔ (L ⊔ M' ⊔ Z₂') = (L ⊔ (J' ⊔ Z₂')) ⊔ M' := by ac_rfl
                rw [h1, hLZ'_sup, hKM'_compl.sup_eq_top]
            refine ⟨J', W, hJW_compl, ?_, ?_⟩
            · intro x hxJ' w hw
              obtain ⟨g, rfl, _⟩ := hu'_basis x hxJ'
              obtain ⟨lm, hlm, z, hz, rfl⟩ := Submodule.mem_sup.mp hw
              obtain ⟨l, hl, m, hm, rfl⟩ := Submodule.mem_sup.mp hlm
              have hxJ'_orig : ∑ i : Fin s, g i • u' i ∈ J' :=
                Submodule.sum_mem J' fun i _ => J'.smul_mem _ (hu'J' i)
              have hBu'M : ∀ i : Fin s, B (u' i) m = 0 := fun i => by
                by_cases hi : i.1 = 0
                · have : i = ⟨0, hs_pos⟩ := Fin.ext hi
                  rw [this]; exact hlam m hm
                · exact hBu'_M' i m hm (by omega)
              constructor
              · simp only [map_add, map_sum, map_smul, LinearMap.sum_apply,
                  LinearMap.smul_apply, smul_eq_mul, hB_J'L _ (hu'J' _) l hl,
                  hBu'M, (hB_J'Z₂' _ (hu'J' _) z hz).1, mul_zero, Finset.sum_const_zero, add_zero]
              · simp only [map_add, LinearMap.add_apply, mem_leftRad_iff.mp hl,
                  hB_M'J' m hm _ hxJ'_orig, (hB_J'Z₂' _ hxJ'_orig z hz).2, add_zero]
            · let b' : Fin s → J' := fun i => ⟨u' i, hu'J' i⟩
              have hb'_li : LinearIndependent F b' := by
                rw [Fintype.linearIndependent_iff]
                intro g hg i
                have h0 : (0 : V) = ∑ j : Fin s, g j • u' j := by
                  simpa [b'] using (congrArg Subtype.val hg).symm
                obtain ⟨g₀, _, huniq⟩ := hu'_basis 0 J'.zero_mem
                have h1 : g = g₀ := huniq g h0
                have h2 : (0 : Fin s → F) = g₀ := huniq 0 (by simp)
                rw [h1, ← h2]; rfl
              have hb'_sp : ⊤ ≤ Submodule.span F (Set.range b') := by
                intro x _
                obtain ⟨g, hg, _⟩ := hu'_basis x.1 x.2
                rw [Submodule.mem_span_range_iff_exists_fun]
                exact ⟨g, by ext; simpa [b'] using hg.symm⟩
              exact ⟨s, hs_pos, Module.Basis.mk hb'_li hb'_sp, fun i j => by simpa [b'] using hBu' i j⟩
          · push Not at hlam
            obtain ⟨m₁, hm₁M', hm₁_ne⟩ := hlam
            let m₀ : V := (B (u' ⟨0, hs_pos⟩) m₁)⁻¹ • m₁
            have hm₀M' : m₀ ∈ M' := M'.smul_mem _ hm₁M'
            have hBu'0m₀ : B (u' ⟨0, hs_pos⟩) m₀ = 1 := by simp [m₀, hm₁_ne]
            let M₂ : Submodule F V := M' ⊓ LinearMap.ker (B (u' ⟨0, hs_pos⟩))
            have hpairM'L : ∀ l ∈ L, (∀ m ∈ M', B m l = 0) → l = 0 := by
              intro l hlL hm
              apply hpairM₁L l hlL
              intro m hm₁
              have h1 := hm (c₁ m) ⟨m, hm₁, rfl⟩
              rwa [hBc₁_left] at h1
            have hM'_dim : Module.finrank F M' = Module.finrank F L := by
              have h1 := Submodule.finrank_add_eq_of_isCompl hKM'_compl
              have h2 := Submodule.finrank_add_eq_of_isCompl hKM_compl
              omega
            let ΦL : L →ₗ[F] Module.Dual F M' :=
              { toFun := fun l =>
                  { toFun := fun m => B m.1 l.1
                    map_add' := fun _ _ => by simp
                    map_smul' := fun _ _ => by simp }
                map_add' := fun _ _ => by ext; simp
                map_smul' := fun _ _ => by ext; simp }
            have hΦL_inj : Function.Injective ΦL := by
              rw [injective_iff_map_eq_zero]
              intro l hl; ext
              exact hpairM'L l.1 l.2 (fun m hm => LinearMap.congr_fun hl ⟨m, hm⟩)
            have hΦL_surj : Function.Surjective ΦL := by
              rw [← LinearMap.range_eq_top]
              apply Submodule.eq_top_of_finrank_eq
              rw [LinearMap.finrank_range_of_inj hΦL_inj, Subspace.dual_finrank_eq, hM'_dim]
            let φ₀ : Module.Dual F M' :=
              { toFun := fun m => B (u' ⟨0, hs_pos⟩) m.1
                map_add' := fun _ _ => by simp
                map_smul' := fun _ _ => by simp }
            obtain ⟨⟨l₀, hl₀L⟩, hl₀_eq⟩ := hΦL_surj φ₀
            have hBml₀ : ∀ m ∈ M', B m l₀ = B (u' ⟨0, hs_pos⟩) m :=
              fun m hm => LinearMap.congr_fun hl₀_eq ⟨m, hm⟩
            have hBm₀l₀ : B m₀ l₀ = 1 := by rw [hBml₀ m₀ hm₀M', hBu'0m₀]
            have hBM₂l₀ : ∀ m ∈ M₂, B m l₀ = 0 := fun m hm => by
              rw [hBml₀ m hm.1]; exact LinearMap.mem_ker.mp hm.2
            let L₂ : Submodule F V := L ⊓ LinearMap.ker (B m₀)
            let S₂ : Submodule F V := M₂ ⊔ Z₂'
            let ΨZ : S₂ →ₗ[F] Module.Dual F Z₂' :=
              { toFun := fun y =>
                  { toFun := fun z => B z.1 y.1
                    map_add' := fun _ _ => by simp
                    map_smul' := fun _ _ => by simp }
                map_add' := fun _ _ => by ext; simp
                map_smul' := fun _ _ => by ext; simp }
            have hΨZ_surj : Function.Surjective ΨZ := by
              apply surjective_dual_of_no_annihilator ΨZ
              intro z hz_ann
              have hzS₂ : ∀ y ∈ S₂, B z.1 y = 0 := fun y hy => hz_ann ⟨y, hy⟩
              let z' : V := z.1 - B z.1 m₀ • u' ⟨0, hs_pos⟩
              have hz'_L : z' ∈ L := by
                rw [mem_leftRad_iff]
                intro x
                have hx : x ∈ K ⊔ M' := by rw [hKM'_compl.sup_eq_top]; trivial
                obtain ⟨k, hk, m, hm, rfl⟩ := Submodule.mem_sup.mp hx
                have hk' : k ∈ L ⊔ (J' ⊔ Z₂') := hLZ'_sup.symm ▸ hk
                obtain ⟨l, hl, jz, hjz, rfl⟩ := Submodule.mem_sup.mp hk'
                obtain ⟨j, hj, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp hjz
                let a := B (u' ⟨0, hs_pos⟩) m
                let m₂ := m - a • m₀
                have hm₂ : m₂ ∈ M₂ := ⟨M'.sub_mem hm (M'.smul_mem a hm₀M'),
                  LinearMap.mem_ker.mpr (by
                    simp only [m₂, a, map_sub, map_smul, smul_eq_mul, hBu'0m₀, mul_one, sub_self])⟩
                have hm_eq : m = a • m₀ + m₂ := by simp only [m₂]; abel
                have hBu'0_j : B (u' ⟨0, hs_pos⟩) j = 0 := by
                  obtain ⟨g, rfl, _⟩ := hu'_basis j hj
                  simp only [map_sum, map_smul, smul_eq_mul, hBu']
                  exact Finset.sum_eq_zero fun i _ => by simp
                have hz'_l : B z' l = 0 := by
                  simp only [z', map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
                    smul_eq_mul, hB_Z₂'L z.1 z.2 l hl, hB_J'L _ (hu'J' _) l hl,
                    mul_zero, sub_self]
                have hz'_j : B z' j = 0 := by
                  simp only [z', map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
                    smul_eq_mul, (hB_J'Z₂' j hj z.1 z.2).2, hBu'0_j, mul_zero, sub_self]
                have hz'_z₂ : B z' z₂ = 0 := by
                  simp only [z', map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
                    smul_eq_mul, hzS₂ z₂ (Submodule.mem_sup_right hz₂),
                    (hB_J'Z₂' _ (hu'J' _) z₂ hz₂).1, mul_zero, sub_self]
                have hz'_m₀ : B z' m₀ = 0 := by
                  simp only [z', map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
                    smul_eq_mul, hBu'0m₀, mul_one, sub_self]
                have hm₂_ker : B (u' ⟨0, hs_pos⟩) m₂ = 0 := LinearMap.mem_ker.mp hm₂.2
                have hz'_m₂ : B z' m₂ = 0 := by
                  simp only [z', map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
                    smul_eq_mul, hzS₂ m₂ (Submodule.mem_sup_left hm₂), hm₂_ker, mul_zero, sub_self]
                rw [hm_eq]
                simp only [map_add, map_smul, smul_eq_mul, hz'_l, hz'_j, hz'_z₂, hz'_m₀, hz'_m₂,
                  mul_zero, add_zero]
              have hz'_JZ : z' ∈ J' ⊔ Z₂' :=
                Submodule.sub_mem _ (Submodule.mem_sup_right z.2)
                  (Submodule.smul_mem _ _ (Submodule.mem_sup_left (hu'J' _)))
              have hz'0 : z' = 0 := Submodule.disjoint_def.mp hL_J'Z₂'_disj z' hz'_L hz'_JZ
              have hzJ' : z.1 ∈ J' := by
                have h1 : z.1 = B z.1 m₀ • u' ⟨0, hs_pos⟩ := sub_eq_zero.mp hz'0
                rw [h1]; exact J'.smul_mem _ (hu'J' _)
              have hz0 : z.1 = 0 := Submodule.disjoint_def.mp hJ'Z₂'_disj z.1 hzJ' z.2
              exact Subtype.ext hz0
            let targetZ : Module.Dual F Z₂' :=
              { toFun := fun z => B z.1 m₀
                map_add' := fun _ _ => by simp
                map_smul' := fun _ _ => by simp }
            obtain ⟨⟨y, hyS₂⟩, hy_eq⟩ := hΨZ_surj targetZ
            have hBzy : ∀ z ∈ Z₂', B z y = B z m₀ := fun z hz => LinearMap.congr_fun hy_eq ⟨z, hz⟩
            let m₀' : V := m₀ - y
            obtain ⟨ym, hymM₂, yz, hyzZ₂', hy_eq'⟩ := Submodule.mem_sup.mp hyS₂
            have hBm₀'l₀ : B m₀' l₀ = 1 := by
              simp only [m₀', ← hy_eq', map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
                hBm₀l₀, hBM₂l₀ ym hymM₂, hB_Z₂'L yz hyzZ₂' l₀ hl₀L, add_zero, sub_zero]
            have hymM₂_ker : B (u' ⟨0, hs_pos⟩) ym = 0 := LinearMap.mem_ker.mp hymM₂.2
            have hBu'0m₀' : B (u' ⟨0, hs_pos⟩) m₀' = 1 := by
              simp only [m₀', ← hy_eq', map_sub, map_add, hBu'0m₀, hymM₂_ker,
                (hB_J'Z₂' _ (hu'J' _) yz hyzZ₂').1, add_zero, sub_zero]
            have hBu'im₀' : ∀ i : Fin s, 0 < i.1 → B (u' i) m₀' = 0 := fun i hi => by
              simp only [m₀', ← hy_eq', map_sub, map_add, hBu'_M' i m₀ hm₀M' hi,
                hBu'_M' i ym hymM₂.1 hi, (hB_J'Z₂' _ (hu'J' i) yz hyzZ₂').1,
                add_zero, sub_zero]
            have hBZ₂'m₀' : ∀ z ∈ Z₂', B z m₀' = 0 := fun z hz => by
              simp only [m₀', map_sub, hBzy z hz, sub_self]
            let clear0 : V →ₗ[F] V :=
              { toFun := fun x => x - B m₀' x • l₀
                map_add' := fun x₁ x₂ => by simp only [map_add, add_smul]; abel
                map_smul' := fun a x => by simp only [map_smul, smul_eq_mul, mul_smul, RingHom.id_apply, smul_sub] }
            have hclear0_m₀' : ∀ x, B m₀' (clear0 x) = 0 := fun x => by
              simp [clear0, hBm₀'l₀]
            have hclear0_left : ∀ x y, B (clear0 x) y = B x y := fun x y => by
              simp [clear0, mem_leftRad_iff.mp hl₀L]
            have hclear0_right : ∀ x y, B x l₀ = 0 → B x (clear0 y) = B x y := fun x y hxl₀ => by
              simp [clear0, hxl₀]
            let bVec : Fin (s + 2) → V := fun i =>
              if h0 : i.1 = 0 then l₀
              else if h1 : i.1 = 1 then clear0 m₀'
              else clear0 (u' ⟨i.1 - 2, by omega⟩)
            have hbVec0 : ∀ i : Fin (s + 2), i.1 = 0 → bVec i = l₀ := fun i hi => by
              simp only [bVec, dif_pos hi]
            have hbVec1 : ∀ i : Fin (s + 2), i.1 = 1 → bVec i = clear0 m₀' := fun i hi => by
              have h0 : i.1 ≠ 0 := by omega
              simp only [bVec, dif_neg h0, dif_pos hi]
            have hbVec2 : ∀ (i : Fin (s + 2)) (hi : 1 < i.1),
                bVec i = clear0 (u' ⟨i.1 - 2, by have := i.2; omega⟩) := fun i hi => by
              have h0 : i.1 ≠ 0 := by omega
              have h1 : i.1 ≠ 1 := by omega
              simp only [bVec, dif_neg h0, dif_neg h1]
            let U : Submodule F V := Submodule.span F (Set.range bVec)
            let W : Submodule F V := (L₂ ⊔ M₂ ⊔ Z₂').map clear0
            have hBbVec : ∀ i j : Fin (s + 2), B (bVec i) (bVec j) = if i.1 = j.1 + 1 then 1 else 0 := by
              intro i j
              by_cases hi0 : i.1 = 0
              · rw [hbVec0 i hi0, mem_leftRad_iff.mp hl₀L]
                have hne : i.1 ≠ j.1 + 1 := by omega
                rw [if_neg hne]
              · by_cases hi1 : i.1 = 1
                · rw [hbVec1 i hi1]
                  by_cases hj0 : j.1 = 0
                  · rw [hbVec0 j hj0, hclear0_left, hBm₀'l₀]
                    have heq : i.1 = j.1 + 1 := by omega
                    rw [if_pos heq]
                  · have hne : i.1 ≠ j.1 + 1 := by omega
                    rw [if_neg hne]
                    by_cases hj1 : j.1 = 1
                    · rw [hbVec1 j hj1, hclear0_left, hclear0_m₀']
                    · rw [hbVec2 j (by omega), hclear0_left, hclear0_m₀']
                · have hi2_gt : 1 < i.1 := by omega
                  rw [hbVec2 i hi2_gt]
                  have hu'l₀ : B (u' ⟨i.1 - 2, by have := i.2; omega⟩) l₀ = 0 :=
                    hB_J'L _ (hu'J' _) l₀ hl₀L
                  by_cases hj0 : j.1 = 0
                  · have hne : i.1 ≠ j.1 + 1 := by omega
                    rw [hbVec0 j hj0, hclear0_left, hu'l₀, if_neg hne]
                  · by_cases hj1 : j.1 = 1
                    · rw [hbVec1 j hj1, hclear0_left, hclear0_right _ _ hu'l₀]
                      by_cases hi2 : i.1 = 2
                      · have hsub0 : (⟨i.1 - 2, by have := i.2; omega⟩ : Fin s) = ⟨0, hs_pos⟩ :=
                          Fin.ext (by dsimp only; omega)
                        have heq : i.1 = j.1 + 1 := by omega
                        rw [hsub0, hBu'0m₀', if_pos heq]
                      · have hne : i.1 ≠ j.1 + 1 := by omega
                        rw [hBu'im₀' ⟨i.1 - 2, by have := i.2; omega⟩ (by dsimp only; omega), if_neg hne]
                    · have hj2_gt : 1 < j.1 := by omega
                      rw [hbVec2 j hj2_gt, hclear0_left, hclear0_right _ _ hu'l₀, hBu']
                      have hiff : i.1 - 2 = j.1 - 2 + 1 ↔ i.1 = j.1 + 1 := by omega
                      exact if_congr hiff rfl rfl
            have hB_l₀_clear0_L₂M₂Z₂ : ∀ w ∈ L₂ ⊔ M₂ ⊔ Z₂', B w l₀ = 0 := by
              intro w hw
              obtain ⟨lm, hlm, z, hz, rfl⟩ := Submodule.mem_sup.mp hw
              obtain ⟨l, hl, m, hm, rfl⟩ := Submodule.mem_sup.mp hlm
              simp [mem_leftRad_iff.mp hl.1, hBM₂l₀ m hm, hB_Z₂'L z hz l₀ hl₀L]
            have hUW_ortho : ∀ x ∈ U, ∀ w ∈ W, B x w = 0 ∧ B w x = 0 := by
              intro x hxU w hwW
              obtain ⟨w₀, hw₀, rfl⟩ := hwW
              have hw₀l₀ : B w₀ l₀ = 0 := hB_l₀_clear0_L₂M₂Z₂ w₀ hw₀
              induction hxU using Submodule.span_induction with
              | mem x hx =>
                obtain ⟨i, rfl⟩ := hx
                obtain ⟨lm, hlm, z, hz, rfl⟩ := Submodule.mem_sup.mp hw₀
                obtain ⟨l, hl, m, hm, rfl⟩ := Submodule.mem_sup.mp hlm
                have hMl : B m m₀' = 0 := by
                  simp only [m₀', ← hy_eq', map_sub, map_add, hB_M'M' m hm.1 m₀ hm₀M',
                    hB_M'M' m hm.1 ym hymM₂.1, hB_M'Z₂' m hm.1 yz hyzZ₂', add_zero, sub_self]
                by_cases hi0 : i.1 = 0
                · rw [hbVec0 i hi0]
                  exact ⟨mem_leftRad_iff.mp hl₀L _, by rw [hclear0_left, hw₀l₀]⟩
                · by_cases hi1 : i.1 = 1
                  · rw [hbVec1 i hi1]
                    constructor
                    · rw [hclear0_left, hclear0_m₀']
                    · rw [hclear0_left, hclear0_right _ _ hw₀l₀]
                      simp only [map_add, LinearMap.add_apply, mem_leftRad_iff.mp hl.1, hMl,
                        hBZ₂'m₀' z hz, add_zero]
                  · have hi2_gt : 1 < i.1 := by omega
                    rw [hbVec2 i hi2_gt]
                    have hu'l₀ : B (u' ⟨i.1 - 2, by have := i.2; omega⟩) l₀ = 0 :=
                      hB_J'L _ (hu'J' _) l₀ hl₀L
                    have hBu'm : B (u' ⟨i.1 - 2, by have := i.2; omega⟩) m = 0 := by
                      by_cases hi2 : i.1 = 2
                      · have : (⟨i.1 - 2, by have := i.2; omega⟩ : Fin s) = ⟨0, hs_pos⟩ :=
                          Fin.ext (by dsimp only; omega)
                        rw [this]; exact LinearMap.mem_ker.mp hm.2
                      · exact hBu'_M' _ m hm.1 (by dsimp only; omega)
                    constructor
                    · rw [hclear0_left, hclear0_right _ _ hu'l₀]
                      simp only [map_add, hB_J'L _ (hu'J' _) l hl.1, hBu'm,
                        (hB_J'Z₂' _ (hu'J' _) z hz).1, add_zero]
                    · rw [hclear0_left, hclear0_right _ _ hw₀l₀]
                      simp only [map_add, LinearMap.add_apply, mem_leftRad_iff.mp hl.1,
                        hB_M'J' m hm.1 _ (hu'J' _), (hB_J'Z₂' _ (hu'J' _) z hz).2, add_zero]
              | zero => simp
              | add _ _ _ _ ih₁ ih₂ => exact ⟨by simp [ih₁.1, ih₂.1], by simp [ih₁.2, ih₂.2]⟩
              | smul a _ _ ih => exact ⟨by simp [ih.1], by simp [ih.2]⟩
            have hL_split : ∀ l ∈ L, ∃ c : F, ∃ l₂ ∈ L₂, l = c • l₀ + l₂ := fun l hl =>
              ⟨B m₀ l, l - B m₀ l • l₀, ⟨L.sub_mem hl (L.smul_mem _ hl₀L),
                LinearMap.mem_ker.mpr (by simp [hBm₀l₀])⟩, by abel⟩
            have hM'_split : ∀ m ∈ M', ∃ c : F, ∃ m₂ ∈ M₂, m = c • m₀ + m₂ := fun m hm =>
              ⟨B (u' ⟨0, hs_pos⟩) m, m - B (u' ⟨0, hs_pos⟩) m • m₀,
                ⟨M'.sub_mem hm (M'.smul_mem _ hm₀M'),
                 LinearMap.mem_ker.mpr (by simp [hBu'0m₀])⟩, by abel⟩
            have hUW_codisj : U ⊔ W = ⊤ := by
              rw [eq_top_iff]
              intro x _
              have hx : x ∈ K ⊔ M' := by rw [hKM'_compl.sup_eq_top]; trivial
              obtain ⟨k, hk, m, hm, rfl⟩ := Submodule.mem_sup.mp hx
              obtain ⟨l, hl, jz, hjz, rfl⟩ := Submodule.mem_sup.mp (hLZ'_sup.symm ▸ hk)
              obtain ⟨j, hj, z, hz, rfl⟩ := Submodule.mem_sup.mp hjz
              obtain ⟨cl, l₂, hl₂, rfl⟩ := hL_split l hl
              obtain ⟨cm, m₂, hm₂, rfl⟩ := hM'_split m hm
              obtain ⟨g, rfl, _⟩ := hu'_basis j hj
              have hl₀_mem : l₀ ∈ U :=
                Submodule.subset_span ⟨⟨0, by omega⟩, hbVec0 ⟨0, by omega⟩ rfl⟩
              have hm₀'_mem : clear0 m₀' ∈ U :=
                Submodule.subset_span ⟨⟨1, by omega⟩, hbVec1 ⟨1, by omega⟩ rfl⟩
              have hu'_mem : ∀ i : Fin s, clear0 (u' i) ∈ U := fun i =>
                Submodule.subset_span ⟨⟨i.1 + 2, by have := i.2; omega⟩, by
                  rw [hbVec2 ⟨i.1 + 2, by have := i.2; omega⟩ (by dsimp only; omega)]
                  congr 2⟩
              have hU_sub : ∀ v, clear0 v ∈ U ⊔ W → v ∈ U ⊔ W := fun v hv => by
                have h1 : v = clear0 v + B m₀' v • l₀ := by simp [clear0]
                rw [h1]; exact Submodule.add_mem _ hv (Submodule.mem_sup_left (U.smul_mem _ hl₀_mem))
              have hW_mem : ∀ v ∈ L₂ ⊔ M₂ ⊔ Z₂', v ∈ U ⊔ W := fun v hv =>
                hU_sub v (Submodule.mem_sup_right ⟨v, hv, rfl⟩)
              have hm₀_mem : m₀ ∈ U ⊔ W := by
                have h1 : m₀ = m₀' + (ym + yz) := by simp [m₀', ← hy_eq']
                rw [h1]
                exact Submodule.add_mem _ (hU_sub m₀' (Submodule.mem_sup_left hm₀'_mem))
                  (hW_mem (ym + yz) (Submodule.add_mem _
                    (Submodule.mem_sup_left (Submodule.mem_sup_right hymM₂))
                    (Submodule.mem_sup_right hyzZ₂')))
              refine Submodule.add_mem _ (Submodule.add_mem _ ?_ (Submodule.add_mem _ ?_ ?_)) ?_
              · exact Submodule.add_mem _ (Submodule.mem_sup_left (U.smul_mem _ hl₀_mem))
                  (hW_mem l₂ (Submodule.mem_sup_left (Submodule.mem_sup_left hl₂)))
              · exact Submodule.sum_mem _ fun i _ =>
                  Submodule.smul_mem _ _ (hU_sub (u' i) (Submodule.mem_sup_left (hu'_mem i)))
              · exact hW_mem z (Submodule.mem_sup_right hz)
              · exact Submodule.add_mem _ (Submodule.smul_mem _ _ hm₀_mem)
                  (hW_mem m₂ (Submodule.mem_sup_left (Submodule.mem_sup_right hm₂)))
            have hdisj_and_li :
                ∀ (g : Fin (s + 2) → F) (w₀ : V), w₀ ∈ L₂ ⊔ M₂ ⊔ Z₂' →
                  (∑ i : Fin (s + 2), g i • bVec i) + clear0 w₀ = 0 →
                  (∀ i, g i = 0) ∧ clear0 w₀ = 0 := by
              intro g w₀ hw₀ hsum
              have hgi : ∀ i : Fin (s + 2), i.1 < s + 1 → g i = 0 := by
                intro i hi
                have h0 := congrArg (B (bVec ⟨i.1 + 1, by omega⟩)) hsum
                rw [map_add, map_zero, map_sum] at h0
                have hbw : B (bVec ⟨i.1 + 1, by omega⟩) (clear0 w₀) = 0 :=
                  (hUW_ortho _ (Submodule.subset_span ⟨⟨i.1 + 1, by omega⟩, rfl⟩)
                    _ ⟨w₀, hw₀, rfl⟩).1
                rw [hbw, add_zero] at h0
                have hterm : ∑ j : Fin (s + 2), B (bVec ⟨i.1 + 1, by omega⟩) (g j • bVec j) = g i := by
                  rw [Finset.sum_eq_single i]
                  · simp [hBbVec]
                  · intro j _ hji
                    have hne : i.1 + 1 ≠ j.1 + 1 := fun h => hji (Fin.ext (by omega))
                    rw [map_smul, smul_eq_mul, hBbVec, if_neg hne, mul_zero]
                  · intro hi'; exact (hi' (Finset.mem_univ i)).elim
                rw [hterm] at h0
                exact h0
              have hrem : g ⟨s + 1, by omega⟩ • bVec ⟨s + 1, by omega⟩ + clear0 w₀ = 0 := by
                rw [← hsum]
                congr 1
                rw [Finset.sum_eq_single ⟨s + 1, by omega⟩]
                · intro j _ hj
                  have hlt : j.1 < s + 1 := by
                    have := j.2
                    have hne : j.1 ≠ s + 1 := fun h => hj (Fin.ext h)
                    omega
                  rw [hgi j hlt, zero_smul]
                · intro h; exact (h (Finset.mem_univ _)).elim
              have hbs1 : bVec ⟨s + 1, by omega⟩ = clear0 (u' ⟨s - 1, by omega⟩) := by
                rw [hbVec2 ⟨s + 1, by omega⟩ (by dsimp only; omega)]
                congr 2
              rw [hbs1, ← map_smul, ← map_add] at hrem
              have hmem_l₀ : g ⟨s + 1, by omega⟩ • u' ⟨s - 1, by omega⟩ + w₀ =
                  B m₀' (g ⟨s + 1, by omega⟩ • u' ⟨s - 1, by omega⟩ + w₀) • l₀ :=
                sub_eq_zero.mp hrem
              obtain ⟨lm, hlm, z, hz, rfl⟩ := Submodule.mem_sup.mp hw₀
              obtain ⟨l, hl, m, hm, rfl⟩ := Submodule.mem_sup.mp hlm
              have hmK : m ∈ K := by
                have h1 : m = B m₀' (g ⟨s + 1, by omega⟩ • u' ⟨s - 1, by omega⟩ + (l + m + z)) • l₀
                    - g ⟨s + 1, by omega⟩ • u' ⟨s - 1, by omega⟩ - l - z := by
                  rw [← hmem_l₀]; abel
                rw [h1]
                exact K.sub_mem (K.sub_mem (K.sub_mem (K.smul_mem _ (hLK hl₀L))
                  (K.smul_mem _ (hLZ'_sup ▸ Submodule.mem_sup_right (Submodule.mem_sup_left (hu'J' _)))))
                  (hLK hl.1))
                  (hLZ'_sup ▸ Submodule.mem_sup_right (Submodule.mem_sup_right hz))
              have hm0 : m = 0 := Submodule.disjoint_def.mp hKM'_compl.disjoint m hmK hm.1
              rw [hm0, add_zero] at hmem_l₀
              have hJZ_in_L : g ⟨s + 1, by omega⟩ • u' ⟨s - 1, by omega⟩ + z ∈ L := by
                have h1 : g ⟨s + 1, by omega⟩ • u' ⟨s - 1, by omega⟩ + z =
                    B m₀' (g ⟨s + 1, by omega⟩ • u' ⟨s - 1, by omega⟩ + (l + z)) • l₀ - l := by
                  rw [← hmem_l₀]; abel
                rw [h1]; exact L.sub_mem (L.smul_mem _ hl₀L) hl.1
              have hJZ_mem : g ⟨s + 1, by omega⟩ • u' ⟨s - 1, by omega⟩ + z ∈ J' ⊔ Z₂' :=
                Submodule.add_mem_sup (J'.smul_mem _ (hu'J' _)) hz
              have hJZ0 : g ⟨s + 1, by omega⟩ • u' ⟨s - 1, by omega⟩ + z = 0 :=
                Submodule.disjoint_def.mp hL_J'Z₂'_disj _ hJZ_in_L hJZ_mem
              have hgu0 : g ⟨s + 1, by omega⟩ • u' ⟨s - 1, by omega⟩ = 0 := by
                have h1 : g ⟨s + 1, by omega⟩ • u' ⟨s - 1, by omega⟩ = -z := eq_neg_of_add_eq_zero_left hJZ0
                exact Submodule.disjoint_def.mp hJ'Z₂'_disj _ (J'.smul_mem _ (hu'J' _))
                  (h1 ▸ Z₂'.neg_mem hz)
              have hu'_ne : u' ⟨s - 1, by omega⟩ ≠ 0 := by
                intro hu0
                have h0 := (disjoint_map_of_sub_mem hc₁L hLZ_disj).2 _ (huZ ⟨s - 1, by omega⟩) hu0
                have hb0 : bJ ⟨s - 1, by omega⟩ = 0 := Subtype.ext (Subtype.ext h0)
                exact bJ.ne_zero ⟨s - 1, by omega⟩ hb0
              have hgs1 : g ⟨s + 1, by omega⟩ = 0 := (smul_eq_zero.mp hgu0).resolve_right hu'_ne
              have hall : ∀ i, g i = 0 := fun i => by
                by_cases hlt : i.1 < s + 1
                · exact hgi i hlt
                · have heq : i = ⟨s + 1, by omega⟩ := Fin.ext (by have := i.2; dsimp only; omega)
                  rw [heq]; exact hgs1
              refine ⟨hall, ?_⟩
              have hsum0 : ∑ i : Fin (s + 2), g i • bVec i = 0 :=
                Finset.sum_eq_zero fun i _ => by rw [hall i, zero_smul]
              rw [hsum0, zero_add] at hsum
              exact hsum
            have hUW_compl : IsCompl U W := by
              refine ⟨?_, codisjoint_iff.mpr hUW_codisj⟩
              rw [Submodule.disjoint_def]
              intro x hxU hxW
              rw [Submodule.mem_span_range_iff_exists_fun] at hxU
              obtain ⟨g, rfl⟩ := hxU
              obtain ⟨w₀, hw₀, hw_eq⟩ := hxW
              have h0 : (∑ i : Fin (s + 2), g i • bVec i) + clear0 (-w₀) = 0 := by
                rw [map_neg, hw_eq]; abel
              obtain ⟨hg0, _⟩ := hdisj_and_li g (-w₀) (Submodule.neg_mem _ hw₀) h0
              exact Finset.sum_eq_zero fun i _ => by rw [hg0 i, zero_smul]
            let bU : Fin (s + 2) → U := fun i => ⟨bVec i, Submodule.subset_span ⟨i, rfl⟩⟩
            have hbU_li : LinearIndependent F bU := by
              rw [Fintype.linearIndependent_iff]
              intro g hg
              have h0 : (∑ i : Fin (s + 2), g i • bVec i) + clear0 0 = 0 := by
                rw [map_zero, add_zero]
                simpa [bU] using congrArg Subtype.val hg
              exact (hdisj_and_li g 0 (Submodule.zero_mem _) h0).1
            have hbU_sp : ⊤ ≤ Submodule.span F (Set.range bU) := by
              intro x _
              have hxU : x.1 ∈ U := x.2
              rw [Submodule.mem_span_range_iff_exists_fun] at hxU
              obtain ⟨g, hg⟩ := hxU
              rw [Submodule.mem_span_range_iff_exists_fun]
              exact ⟨g, by ext; simpa [bU] using hg⟩
            exact ⟨U, W, hUW_compl, hUW_ortho,
              ⟨s + 2, by omega, Module.Basis.mk hbU_li hbU_sp, fun i j => by simpa [bU] using hBbVec i j⟩⟩

end SingularSplitting

section ReciprocalPolys

variable {F : Type} [Field F]

/-- The monic reciprocal polynomial `f*(X) = f(0)⁻¹ · X^(deg f) · f(X⁻¹)`. -/
private noncomputable def recip (f : F[X]) : F[X] :=
  C (f.coeff 0)⁻¹ * f.reverse

private lemma natTrailingDegree_eq_zero_of_coeff_zero_ne {f : F[X]} (h0 : f.coeff 0 ≠ 0) :
    f.natTrailingDegree = 0 :=
  Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr h0)

private lemma trailingCoeff_eq_coeff_zero {f : F[X]} (h0 : f.coeff 0 ≠ 0) :
    f.trailingCoeff = f.coeff 0 := by
  rw [Polynomial.trailingCoeff, natTrailingDegree_eq_zero_of_coeff_zero_ne h0]

private lemma recip_natDegree {f : F[X]} (h0 : f.coeff 0 ≠ 0) :
    (recip f).natDegree = f.natDegree := by
  have hrev_deg : f.reverse.natDegree = f.natDegree := by
    rw [Polynomial.reverse_natDegree, natTrailingDegree_eq_zero_of_coeff_zero_ne h0, Nat.sub_zero]
  have hrev_ne : f.reverse ≠ 0 := by
    intro h; exact h0 (by rw [Polynomial.reverse_eq_zero.mp h]; simp)
  rw [recip, Polynomial.natDegree_C_mul (inv_ne_zero h0), hrev_deg]

private lemma recip_monic {f : F[X]} (h0 : f.coeff 0 ≠ 0) : (recip f).Monic := by
  rw [Polynomial.Monic, recip, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    Polynomial.reverse_leadingCoeff, trailingCoeff_eq_coeff_zero h0, inv_mul_cancel₀ h0]

private lemma recip_coeff_zero {f : F[X]} (hf : f.Monic) :
    (recip f).coeff 0 = (f.coeff 0)⁻¹ := by
  rw [recip, Polynomial.coeff_C_mul, Polynomial.coeff_zero_reverse, hf.leadingCoeff, mul_one]

private lemma recip_mul {f g : F[X]} :
    recip (f * g) = recip f * recip g := by
  simp only [recip, Polynomial.mul_coeff_zero, _root_.mul_inv_rev, Polynomial.C_mul,
    Polynomial.reverse_mul_of_domain]
  ring

private lemma recip_pow (f : F[X]) : ∀ k : ℕ, recip (f ^ k) = (recip f) ^ k
  | 0 => by ext n; cases n <;> simp [recip, Polynomial.coeff_reverse, Polynomial.revAt]
  | k + 1 => by rw [pow_succ, pow_succ, recip_mul, recip_pow f k]

private lemma recip_recip {f : F[X]} (hf : f.Monic) (h0 : f.coeff 0 ≠ 0) :
    recip (recip f) = f := by
  have h0' : (recip f).coeff 0 ≠ 0 := by rw [recip_coeff_zero hf]; exact inv_ne_zero h0
  have hdeg : (recip f).natDegree = f.natDegree := recip_natDegree h0
  ext k
  rw [recip, Polynomial.coeff_C_mul, recip_coeff_zero hf, inv_inv, Polynomial.coeff_reverse, hdeg,
    recip, Polynomial.coeff_C_mul, Polynomial.coeff_reverse]
  by_cases hk : k ≤ f.natDegree
  · have hrev : Polynomial.revAt f.natDegree (Polynomial.revAt f.natDegree k) = k :=
      Polynomial.revAt_invol
    rw [hrev, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
  · have hk' : f.natDegree < k := Nat.lt_of_not_ge hk
    have hrev1 : Polynomial.revAt f.natDegree k = k := Polynomial.revAt_eq_self_of_lt hk'
    rw [hrev1, hrev1, Polynomial.coeff_eq_zero_of_natDegree_lt hk', mul_zero, mul_zero]

private lemma recip_dvd_recip {a b : F[X]} (hab : a ∣ b) : recip a ∣ recip b := by
  obtain ⟨c, rfl⟩ := hab
  exact ⟨recip c, recip_mul⟩

private lemma recip_irreducible {p : F[X]} (hp : Irreducible p) (hmon : p.Monic) (h0 : p.coeff 0 ≠ 0) :
    Irreducible (recip p) := by
  have hmon' : (recip p).Monic := recip_monic h0
  have h0' : (recip p).coeff 0 ≠ 0 := by rw [recip_coeff_zero hmon]; exact inv_ne_zero h0
  have hdeg_pos : 0 < (recip p).natDegree := by
    rw [recip_natDegree h0]
    by_contra h0d
    have hd0 : p.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hp
    exact hp.not_isUnit (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr h0))
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have ha0 : a.coeff 0 ≠ 0 := fun h => h0' (by rw [hab, Polynomial.mul_coeff_zero, h, zero_mul])
    have hb0 : b.coeff 0 ≠ 0 := fun h => h0' (by rw [hab, Polynomial.mul_coeff_zero, h, mul_zero])
    have hmul : p = C (a.leadingCoeff * b.leadingCoeff) * (recip a * recip b) := by
      have h1 : recip (recip p) = recip (a * b) := congrArg recip hab
      rw [recip_recip hmon h0, recip_mul] at h1
      have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, ← hab, hmon'.leadingCoeff]
      rw [hlc, map_one, one_mul, h1]
    have h1 : p = recip a * recip b := by
      have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, ← hab, hmon'.leadingCoeff]
      simpa [hlc] using hmul
    rcases hp.isUnit_or_isUnit h1 with hua | hub
    · left
      have hd : (recip a).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hua
      rw [recip_natDegree ha0] at hd
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha0)
    · right
      have hd : (recip b).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hub
      rw [recip_natDegree hb0] at hd
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hb0)

private lemma isCoprime_recip {a b : F[X]} (hcop : IsCoprime a b)
    (ha : a.Monic) (hb : b.Monic) (ha0 : a.coeff 0 ≠ 0) (hb0 : b.coeff 0 ≠ 0) :
    IsCoprime (recip a) (recip b) := by
  classical
  by_contra hnot
  let d := EuclideanDomain.gcd (recip a) (recip b)
  have hda : d ∣ recip a := EuclideanDomain.gcd_dvd_left _ _
  have hdb : d ∣ recip b := EuclideanDomain.gcd_dvd_right _ _
  have hd_not_unit : ¬ IsUnit d := by
    intro hu
    apply hnot
    obtain ⟨u, hu'⟩ := hu
    refine ⟨(u⁻¹ : F[X]ˣ) * EuclideanDomain.gcdA (recip a) (recip b),
            (u⁻¹ : F[X]ˣ) * EuclideanDomain.gcdB (recip a) (recip b), ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab (recip a) (recip b)
    calc ((u⁻¹ : F[X]ˣ) : F[X]) * EuclideanDomain.gcdA (recip a) (recip b) * recip a +
           ((u⁻¹ : F[X]ˣ) : F[X]) * EuclideanDomain.gcdB (recip a) (recip b) * recip b
        = ((u⁻¹ : F[X]ˣ) : F[X]) * (recip a * EuclideanDomain.gcdA (recip a) (recip b) +
            recip b * EuclideanDomain.gcdB (recip a) (recip b)) := by ring
      _ = ((u⁻¹ : F[X]ˣ) : F[X]) * d := by rw [← hbez]
      _ = ((u⁻¹ : F[X]ˣ) : F[X]) * (u : F[X]) := by rw [hu']
      _ = 1 := by exact_mod_cast Units.inv_mul u
  have hda0 : (recip a).coeff 0 ≠ 0 := by rw [recip_coeff_zero ha]; exact inv_ne_zero ha0
  have hd0 : d.coeff 0 ≠ 0 := by
    obtain ⟨c, hc⟩ := hda
    intro h; exact hda0 (by rw [hc, Polynomial.mul_coeff_zero, h, zero_mul])
  have hda' : recip d ∣ a := by
    rw [← recip_recip ha ha0]; exact recip_dvd_recip hda
  have hdb' : recip d ∣ b := by
    rw [← recip_recip hb hb0]; exact recip_dvd_recip hdb
  have hdu' : IsUnit (recip d) := hcop.isUnit_of_dvd' hda' hdb'
  have hdeg : d.natDegree = 0 := by
    rw [← recip_natDegree hd0]
    exact Polynomial.natDegree_eq_zero_of_isUnit hdu'
  apply hd_not_unit
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
  exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hd0)

private lemma aeval_symm_eq_recip {V : Type} [AddCommGroup V] [Module F V]
    (σ : V ≃ₗ[F] V) {f : F[X]} (h0 : f.coeff 0 ≠ 0) :
    Polynomial.aeval σ.symm.toLinearMap f =
      f.coeff 0 • ((σ.symm.toLinearMap ^ f.natDegree) * Polynomial.aeval σ.toLinearMap (recip f)) := by
  have hmul : (σ.toLinearMap ^ f.natDegree) * Polynomial.aeval σ.symm.toLinearMap f =
      f.coeff 0 • Polynomial.aeval σ.toLinearMap (recip f) := by
    have hσ_mul : σ.toLinearMap * σ.symm.toLinearMap = 1 := by
      ext v; simp
    have hpow_mul : ∀ a b : ℕ, b ≤ a →
        (σ.toLinearMap ^ a) * (σ.symm.toLinearMap ^ b) = σ.toLinearMap ^ (a - b) := by
      intro a b hab
      induction b generalizing a with
      | zero => simp
      | succ b ih =>
        cases a with
        | zero => omega
        | succ a =>
          calc (σ.toLinearMap ^ (a + 1)) * (σ.symm.toLinearMap ^ (b + 1))
              = (σ.toLinearMap ^ a) * (σ.toLinearMap * σ.symm.toLinearMap) * (σ.symm.toLinearMap ^ b) := by
                rw [pow_succ, pow_succ']; simp [mul_assoc]
            _ = (σ.toLinearMap ^ a) * (σ.symm.toLinearMap ^ b) := by rw [hσ_mul, mul_one]
            _ = σ.toLinearMap ^ (a - b) := ih a (by omega)
            _ = σ.toLinearMap ^ (a + 1 - (b + 1)) := by congr 1; omega
    conv_lhs => arg 2; rw [f.as_sum_range_C_mul_X_pow]
    rw [map_sum, Finset.mul_sum]
    have hrev_sum : Polynomial.aeval σ.toLinearMap f.reverse =
        ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i • (σ.toLinearMap ^ (f.natDegree - i)) := by
      have hdeg_le : f.reverse.natDegree < f.natDegree + 1 :=
        Nat.lt_succ_of_le f.reverse_natDegree_le
      rw [f.reverse.as_sum_range_C_mul_X_pow' hdeg_le, map_sum]
      rw [← Finset.sum_range_reflect (fun i => f.coeff i • (σ.toLinearMap ^ (f.natDegree - i))) (f.natDegree + 1)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, Polynomial.coeff_reverse,
        Polynomial.revAt_le hi', Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      have hsub : f.natDegree + 1 - 1 - i = f.natDegree - i := by omega
      have hsub2 : f.natDegree - (f.natDegree - i) = i := by omega
      rw [hsub, hsub2]
    rw [recip, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_smul, mul_inv_cancel₀ h0, one_smul, hrev_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, mul_smul_comm, hpow_mul f.natDegree i hi']
  have hinv_mul : (σ.symm.toLinearMap ^ f.natDegree) * (σ.toLinearMap ^ f.natDegree) = 1 := by
    have h1 : σ.symm.toLinearMap * σ.toLinearMap = 1 := by ext v; simp
    induction f.natDegree with
    | zero => simp
    | succ d ih =>
      calc (σ.symm.toLinearMap ^ (d + 1)) * (σ.toLinearMap ^ (d + 1))
          = (σ.symm.toLinearMap ^ d) * (σ.symm.toLinearMap * σ.toLinearMap) * (σ.toLinearMap ^ d) := by
            rw [pow_succ, pow_succ']; simp [mul_assoc]
        _ = (σ.symm.toLinearMap ^ d) * (σ.toLinearMap ^ d) := by rw [h1, mul_one]
        _ = 1 := ih
  calc Polynomial.aeval σ.symm.toLinearMap f
      = ((σ.symm.toLinearMap ^ f.natDegree) * (σ.toLinearMap ^ f.natDegree)) *
          Polynomial.aeval σ.symm.toLinearMap f := by rw [hinv_mul, one_mul]
    _ = (σ.symm.toLinearMap ^ f.natDegree) *
          ((σ.toLinearMap ^ f.natDegree) * Polynomial.aeval σ.symm.toLinearMap f) := by rw [mul_assoc]
    _ = (σ.symm.toLinearMap ^ f.natDegree) *
          (f.coeff 0 • Polynomial.aeval σ.toLinearMap (recip f)) := by rw [hmul]
    _ = f.coeff 0 • ((σ.symm.toLinearMap ^ f.natDegree) * Polynomial.aeval σ.toLinearMap (recip f)) := by
      rw [mul_smul_comm]

end ReciprocalPolys

section AsymmetryAndCaseA

variable {F : Type} [Field F]

/-- For a nondegenerate bilinear form `B` on finite-dimensional `V`, build its asymmetry
automorphism `σ : V ≃ₗ[F] V` satisfying `B x (σ y) = B y x`. -/
private lemma exists_asymmetry {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (B : LinearMap.BilinForm F V) (hnd : leftRad B = ⊥) :
    ∃ σ : V ≃ₗ[F] V, ∀ x y : V, B x (σ y) = B y x := by
  have hB_inj : Function.Injective B := LinearMap.ker_eq_bot.mp hnd
  have hB_bij : Function.Bijective B := by
    refine ⟨hB_inj, ?_⟩
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hB_inj, Subspace.dual_finrank_eq]
  have hBf_inj : Function.Injective B.flip := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    by_contra hne
    obtain ⟨φ, hφ⟩ := exists_dual_eq_one F hne
    obtain ⟨x, hx⟩ := hB_bij.2 φ
    have h1 : B x y = φ y := LinearMap.congr_fun hx y
    have h2 : B x y = 0 := LinearMap.congr_fun hy x
    rw [h2, hφ] at h1
    exact zero_ne_one h1
  have hBf_bij : Function.Bijective B.flip := by
    refine ⟨hBf_inj, ?_⟩
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hBf_inj, Subspace.dual_finrank_eq]
  let eB : V ≃ₗ[F] Module.Dual F V := LinearEquiv.ofBijective B hB_bij
  let eBf : V ≃ₗ[F] Module.Dual F V := LinearEquiv.ofBijective B.flip hBf_bij
  refine ⟨eB.trans eBf.symm, fun x y => ?_⟩
  have h1 : eBf (eBf.symm (eB y)) = eB y := eBf.apply_symm_apply (eB y)
  exact LinearMap.congr_fun h1 x

private lemma bilin_sigma_sigma {V : Type} [AddCommGroup V] [Module F V]
    {B : LinearMap.BilinForm F V} {σ : V ≃ₗ[F] V}
    (hσ : ∀ x y : V, B x (σ y) = B y x) (x y : V) :
    B (σ x) (σ y) = B x y := by
  rw [hσ, hσ]

private lemma bilin_sigma_left {V : Type} [AddCommGroup V] [Module F V]
    {B : LinearMap.BilinForm F V} {σ : V ≃ₗ[F] V}
    (hσ : ∀ x y : V, B x (σ y) = B y x) (x y : V) :
    B (σ x) y = B x (σ.symm y) := by
  have h1 := bilin_sigma_sigma hσ x (σ.symm y)
  simpa using h1

private lemma bilin_aeval_left {V : Type} [AddCommGroup V] [Module F V]
    {B : LinearMap.BilinForm F V} {σ : V ≃ₗ[F] V}
    (hσ : ∀ x y : V, B x (σ y) = B y x) (q : F[X]) (x y : V) :
    B (Polynomial.aeval σ.toLinearMap q x) y = B x (Polynomial.aeval σ.symm.toLinearMap q y) := by
  induction q using Polynomial.induction_on' generalizing x y with
  | add p q ihp ihq =>
    simp only [map_add, LinearMap.add_apply, ihp, ihq]
  | monomial k c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, map_smul, smul_eq_mul]
    congr 1
    induction k generalizing x y with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ, Module.End.mul_apply, Module.End.mul_apply]
      change B (σ ((σ.toLinearMap ^ k) x)) y = B x ((σ.symm.toLinearMap ^ k) (σ.symm y))
      rw [bilin_sigma_left hσ, ih]

private lemma bilin_pow_shift {V : Type} [AddCommGroup V] [Module F V]
    {B : LinearMap.BilinForm F V} {σ : V ≃ₗ[F] V}
    (hσ : ∀ x y : V, B x (σ y) = B y x) (a b k : ℕ) (x y : V) :
    B ((σ.toLinearMap ^ (a + k)) x) ((σ.toLinearMap ^ (b + k)) y) =
      B ((σ.toLinearMap ^ a) x) ((σ.toLinearMap ^ b) y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, pow_succ', pow_succ',
      Module.End.mul_apply, Module.End.mul_apply]
    change B (σ ((σ.toLinearMap ^ (a + k)) x)) (σ ((σ.toLinearMap ^ (b + k)) y)) = _
    rw [bilin_sigma_sigma hσ, ih]

private lemma ortho_split_of_sigma_inv {V : Type} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V]
    {B : LinearMap.BilinForm F V} {σ : V ≃ₗ[F] V}
    (hσ : ∀ x y : V, B x (σ y) = B y x) (hnd : leftRad B = ⊥)
    {U : Submodule F V} (hUinv : ∀ u ∈ U, σ u ∈ U) (hUnd : leftRad (B.restrict U) = ⊥) :
    ∃ W : Submodule F V,
      IsCompl U W ∧
      (∀ u ∈ U, ∀ w ∈ W, B u w = 0 ∧ B w u = 0) ∧
      leftRad (B.restrict W) = ⊥ := by
  -- σ maps U bijectively onto U, so σ.symm also preserves U.
  have hUsymm : ∀ u ∈ U, σ.symm u ∈ U := by
    let fU : U →ₗ[F] U :=
      { toFun := fun u => ⟨σ u.1, hUinv u.1 u.2⟩
        map_add' := fun _ _ => by ext; simp
        map_smul' := fun _ _ => by ext; simp }
    have hfU_inj : Function.Injective fU := fun u₁ u₂ h =>
      Subtype.ext (σ.injective (congrArg Subtype.val h))
    have hfU_surj : Function.Surjective fU := by
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      exact LinearMap.finrank_range_of_inj hfU_inj
    intro u hu
    obtain ⟨u', hu'⟩ := hfU_surj ⟨u, hu⟩
    have hval : σ u'.1 = u := congrArg Subtype.val hu'
    rw [← hval, LinearEquiv.symm_apply_apply]
    exact u'.2
  let Ψ : V →ₗ[F] Module.Dual F U :=
    { toFun := fun w =>
        { toFun := fun u => B u.1 w
          map_add' := fun _ _ => by simp
          map_smul' := fun _ _ => by simp }
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  let W : Submodule F V := LinearMap.ker Ψ
  have hmemW : ∀ w, w ∈ W ↔ ∀ u ∈ U, B u w = 0 := by
    intro w; simp [W, Ψ, LinearMap.mem_ker, LinearMap.ext_iff]
  have hBU_inj : Function.Injective (B.restrict U) := LinearMap.ker_eq_bot.mp hUnd
  have hBU_bij : Function.Bijective (B.restrict U) := by
    refine ⟨hBU_inj, ?_⟩
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hBU_inj, Subspace.dual_finrank_eq]
  have hBU_flip_inj : Function.Injective (B.restrict U).flip := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    by_contra hne
    obtain ⟨φ, hφ⟩ := exists_dual_eq_one F hne
    obtain ⟨u', hu'⟩ := hBU_bij.2 φ
    have h1 : B u'.1 u.1 = φ u := LinearMap.congr_fun hu' u
    have h2 : B u'.1 u.1 = 0 := LinearMap.congr_fun hu u'
    rw [h2, hφ] at h1
    exact zero_ne_one h1
  have hΨ_surj : Function.Surjective Ψ := by
    intro φ
    have hBU_flip_bij : Function.Bijective (B.restrict U).flip := by
      refine ⟨hBU_flip_inj, ?_⟩
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj hBU_flip_inj, Subspace.dual_finrank_eq]
    obtain ⟨u, hu⟩ := hBU_flip_bij.2 φ
    exact ⟨u.1, by ext u'; exact LinearMap.congr_fun hu u'⟩
  have hUW_disj : Disjoint U W := by
    rw [Submodule.disjoint_def]
    intro u huU huW
    have h0 : (B.restrict U).flip ⟨u, huU⟩ = 0 := by
      ext u'; exact (hmemW u).mp huW u'.1 u'.2
    exact congrArg Subtype.val (hBU_flip_inj (h0.trans (map_zero _).symm))
  have hUW_compl : IsCompl U W := by
    refine ⟨hUW_disj, codisjoint_iff.mpr ?_⟩
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq U W
    rw [hUW_disj.eq_bot, finrank_bot, add_zero] at h1
    have h2 := LinearMap.finrank_range_add_finrank_ker Ψ
    rw [LinearMap.range_eq_top.mpr hΨ_surj, finrank_top F (Module.Dual F U), Subspace.dual_finrank_eq] at h2
    have hW_eq : Module.finrank F W = Module.finrank F (LinearMap.ker Ψ) := rfl
    omega
  have hortho : ∀ u ∈ U, ∀ w ∈ W, B u w = 0 ∧ B w u = 0 := by
    intro u hu w hw
    refine ⟨(hmemW w).mp hw u hu, ?_⟩
    have h1 : B w u = B (σ.symm u) w := by
      have := hσ w (σ.symm u)
      simpa using this
    rw [h1]
    exact (hmemW w).mp hw (σ.symm u) (hUsymm u hu)
  refine ⟨W, hUW_compl, hortho, ?_⟩
  rw [eq_bot_iff]
  intro w hw
  have hwW : ∀ w' : W, B w.1 w'.1 = 0 := mem_leftRad_iff.mp hw
  have hwV : w.1 ∈ leftRad B := by
    rw [mem_leftRad_iff]
    intro y
    have hy : y ∈ U ⊔ W := by rw [hUW_compl.sup_eq_top]; trivial
    obtain ⟨u, hu, w', hw', rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add, (hortho u hu w.1 w.2).2, hwW ⟨w', hw'⟩, add_zero]
  rw [hnd] at hwV
  exact Subtype.ext hwV

private lemma ker_aeval_ortho {V : Type} [AddCommGroup V] [Module F V]
    {B : LinearMap.BilinForm F V} {σ : V ≃ₗ[F] V}
    (hσ : ∀ x y : V, B x (σ y) = B y x)
    {f g : F[X]} (hf : f.Monic) (hg : g.Monic) (hf0 : f.coeff 0 ≠ 0) (hg0 : g.coeff 0 ≠ 0)
    (hcop : IsCoprime f (recip g))
    {x y : V} (hx : Polynomial.aeval σ.toLinearMap f x = 0)
    (hy : Polynomial.aeval σ.toLinearMap g y = 0) :
    B x y = 0 ∧ B y x = 0 := by
  have hrg0 : (recip g).coeff 0 ≠ 0 := by rw [recip_coeff_zero hg]; exact inv_ne_zero hg0
  have hrf0 : (recip f).coeff 0 ≠ 0 := by rw [recip_coeff_zero hf]; exact inv_ne_zero hf0
  have h1 : B x y = 0 := by
    obtain ⟨u, v, huv⟩ := hcop
    have hx_eq : x = Polynomial.aeval σ.toLinearMap (recip g) (Polynomial.aeval σ.toLinearMap v x) := by
      have h := LinearMap.congr_fun (congrArg (Polynomial.aeval σ.toLinearMap) huv) x
      simp only [map_add, map_mul, map_one, LinearMap.add_apply, Module.End.mul_apply,
        Module.End.one_apply, hx, map_zero, zero_add] at h
      have hcomm : v * recip g = recip g * v := mul_comm _ _
      have h2 := LinearMap.congr_fun (congrArg (Polynomial.aeval σ.toLinearMap) hcomm) x
      simp only [map_mul, Module.End.mul_apply] at h2
      exact h.symm.trans h2
    rw [hx_eq, bilin_aeval_left hσ, aeval_symm_eq_recip σ hrg0, recip_recip hg hg0]
    simp only [LinearMap.smul_apply, Module.End.mul_apply, hy, map_zero, smul_zero]
  have h2 : B y x = 0 := by
    have hcop' : IsCoprime g (recip f) := by
      have := isCoprime_recip hcop hf (recip_monic hg0) hf0 hrg0
      rw [recip_recip hg hg0] at this
      exact this.symm
    obtain ⟨u, v, huv⟩ := hcop'
    have hy_eq : y = Polynomial.aeval σ.toLinearMap (recip f) (Polynomial.aeval σ.toLinearMap v y) := by
      have h := LinearMap.congr_fun (congrArg (Polynomial.aeval σ.toLinearMap) huv) y
      simp only [map_add, map_mul, map_one, LinearMap.add_apply, Module.End.mul_apply,
        Module.End.one_apply, hy, map_zero, zero_add] at h
      have hcomm : v * recip f = recip f * v := mul_comm _ _
      have h2 := LinearMap.congr_fun (congrArg (Polynomial.aeval σ.toLinearMap) hcomm) y
      simp only [map_mul, Module.End.mul_apply] at h2
      exact h.symm.trans h2
    rw [hy_eq, bilin_aeval_left hσ, aeval_symm_eq_recip σ hrf0, recip_recip hf hf0]
    simp only [LinearMap.smul_apply, Module.End.mul_apply, hx, map_zero, smul_zero]
  exact ⟨h1, h2⟩

private lemma ker_aeval_isCompl {V : Type} [AddCommGroup V] [Module F V]
    (T : V →ₗ[F] V) {f g : F[X]} (hcop : IsCoprime f g)
    (hfg : Polynomial.aeval T (f * g) = 0) :
    IsCompl (LinearMap.ker (Polynomial.aeval T f)) (LinearMap.ker (Polynomial.aeval T g)) := by
  obtain ⟨u, v, huv⟩ := hcop
  constructor
  · rw [Submodule.disjoint_def]
    intro x hxf hxg
    have h := LinearMap.congr_fun (congrArg (Polynomial.aeval T) huv) x
    simp only [map_add, map_mul, map_one, LinearMap.add_apply, Module.End.mul_apply,
      Module.End.one_apply, LinearMap.mem_ker.mp hxf, LinearMap.mem_ker.mp hxg,
      map_zero, add_zero] at h
    exact h.symm
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have h := LinearMap.congr_fun (congrArg (Polynomial.aeval T) huv) x
    simp only [map_add, map_mul, map_one, LinearMap.add_apply, Module.End.mul_apply,
      Module.End.one_apply] at h
    rw [← h, add_comm]
    refine Submodule.add_mem_sup ?_ ?_
    · rw [LinearMap.mem_ker]
      have h1 : f * (v * g) = v * (f * g) := by ring
      have h2 := LinearMap.congr_fun (congrArg (Polynomial.aeval T) h1) x
      simp only [map_mul, Module.End.mul_apply, hfg, LinearMap.zero_apply, map_zero] at h2
      exact h2
    · rw [LinearMap.mem_ker]
      have h1 : g * (u * f) = u * (f * g) := by ring
      have h2 := LinearMap.congr_fun (congrArg (Polynomial.aeval T) h1) x
      simp only [map_mul, Module.End.mul_apply, hfg, LinearMap.zero_apply, map_zero] at h2
      exact h2

/-- Recursive Hankel sequence associated with a monic polynomial `q` of degree `m ≥ 1`. -/
private noncomputable def hankelSeq (q : F[X]) (m : ℕ) : ℕ → F
  | k =>
    if k + 1 < m then 0
    else if k + 1 = m then 1
    else - ∑ r : Fin m, q.coeff r.1 * hankelSeq q m (k - m + r.1)
termination_by k => k
decreasing_by
  have hr := r.2
  omega

private lemma hankelSeq_lt {q : F[X]} {m k : ℕ} (hk : k + 1 < m) :
    hankelSeq q m k = 0 := by
  rw [hankelSeq]; simp [hk]

private lemma hankelSeq_eq {q : F[X]} {m k : ℕ} (hk : k + 1 = m) :
    hankelSeq q m k = 1 := by
  rw [hankelSeq]; simp [hk]

private lemma hankelSeq_ge {q : F[X]} {m k : ℕ} (hk : m ≤ k) :
    hankelSeq q m k = - ∑ r : Fin m, q.coeff r.1 * hankelSeq q m (k - m + r.1) := by
  have h1 : ¬ (k + 1 < m) := by omega
  have h2 : ¬ (k + 1 = m) := by omega
  rw [hankelSeq]; simp [h1, h2]

private lemma bilin_sum_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    {V : Type} [AddCommGroup V] [Module F V]
    (B : LinearMap.BilinForm F V) (a : ι → F) (b : κ → F) (u : ι → V) (v : κ → V) :
    B (∑ i, a i • u i) (∑ j, b j • v j) = ∑ i, ∑ j, a i * (b j * B (u i) (v j)) := by
  have hleft : B (∑ i, a i • u i) = ∑ i, a i • B (u i) := by simp only [map_sum, map_smul]
  rw [hleft, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]

/-- Case A explicit congruence: if `V = U₁ ⊕ U₂` with `B U₁ U₁ = 0`, `B U₂ U₂ = 0`,
`v` a cyclic basis of `U₁` for a monic polynomial `q` of degree `m ≥ 1` (`σ (v i) = v (i+1)`
and `σ (v (m-1)) = - ∑ q_k v_k`), and `w` the dual basis of `U₂` (`B (w i) (v j) = δ_{ij}`),
then `BilinCongToFlip B`. -/
private lemma bilinCongToFlip_companion_pair {V : Type} [AddCommGroup V] [Module F V]
    {m : ℕ} (hm : 0 < m) {B : LinearMap.BilinForm F V} {σ : V ≃ₗ[F] V}
    (hσ : ∀ x y : V, B x (σ y) = B y x)
    (q : F[X])
    (U₁ U₂ : Submodule F V) (hcompl : IsCompl U₁ U₂)
    (hU₁ : ∀ x ∈ U₁, ∀ y ∈ U₁, B x y = 0)
    (hU₂ : ∀ x ∈ U₂, ∀ y ∈ U₂, B x y = 0)
    (bv : Module.Basis (Fin m) F U₁) (bw : Module.Basis (Fin m) F U₂)
    (hdual : ∀ i j : Fin m, B (bw i : V) (bv j : V) = if i = j then 1 else 0)
    (hstep : ∀ i : Fin m, (h : i.1 + 1 < m) → σ (bv i : V) = (bv ⟨i.1 + 1, h⟩ : V))
    (hlast : σ (bv ⟨m - 1, by omega⟩ : V) = - ∑ r : Fin m, q.coeff r.1 • (bv r : V)) :
    BilinCongToFlip B := by
  let Q : Matrix (Fin m) (Fin m) F := Matrix.of fun i j => hankelSeq q m (i.1 + j.1)
  have hQ_symm : ∀ i j : Fin m, Q i j = Q j i := fun i j => by
    simp only [Q, Matrix.of_apply, add_comm]
  -- Q is invertible via anti-triangularity: Q i j = 0 if i + j < m - 1, Q i j = 1 if i + j = m - 1.
  have hQ_inj : Function.Injective Q.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hzero : ∀ d : ℕ, ∀ j : Fin m, j.1 = d → x ⟨m - 1 - d, by have := j.2; omega⟩ = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro j hjd
        have hd : d < m := by have := j.2; omega
        let i : Fin m := ⟨d, hd⟩
        have hrow : ∑ k : Fin m, Q i k * x k = 0 := by
          have := congrFun hx i
          simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using this
        let k₀ : Fin m := ⟨m - 1 - d, by omega⟩
        have hsum : ∑ k : Fin m, Q i k * x k = x k₀ := by
          rw [Finset.sum_eq_single k₀]
          · have h1 : i.1 + k₀.1 + 1 = m := by dsimp [i, k₀]; omega
            simp only [Q, Matrix.of_apply, hankelSeq_eq h1, one_mul]
          · intro k _ hk
            by_cases hlt : k.1 < m - 1 - d
            · have h1 : i.1 + k.1 + 1 < m := by dsimp [i]; omega
              simp only [Q, Matrix.of_apply, hankelSeq_lt h1, zero_mul]
            · have hgt : m - 1 - d < k.1 := by
                have hne : k.1 ≠ m - 1 - d := fun h => hk (Fin.ext h)
                omega
              let d' := m - 1 - k.1
              have hd'_lt : d' < d := by have := k.2; omega
              have hk_eq : k = ⟨m - 1 - d', by have := k.2; omega⟩ := Fin.ext (by have := k.2; dsimp [d']; omega)
              have hxk : x k = 0 := by
                rw [hk_eq]
                exact ih d' hd'_lt ⟨d', by omega⟩ rfl
              rw [hxk, mul_zero]
          · intro hk₀; exact (hk₀ (Finset.mem_univ k₀)).elim
        rw [hsum] at hrow
        exact hrow
    funext k
    have hk_eq : k = ⟨m - 1 - (m - 1 - k.1), by have := k.2; omega⟩ :=
      Fin.ext (by have := k.2; dsimp only; omega)
    rw [hk_eq]
    exact hzero (m - 1 - k.1) ⟨m - 1 - k.1, by have := k.2; omega⟩ rfl
  have hQ_bij : Function.Bijective Q.mulVecLin := by
    refine ⟨hQ_inj, ?_⟩
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    exact LinearMap.finrank_range_of_inj hQ_inj
  let eQ : (Fin m → F) ≃ₗ[F] (Fin m → F) := LinearEquiv.ofBijective Q.mulVecLin hQ_bij
  let Qinv : Matrix (Fin m) (Fin m) F := LinearMap.toMatrix' eQ.symm.toLinearMap
  have hQ_Qinv' : ∀ i j : Fin m, ∑ k : Fin m, Q i k * Qinv k j = if i = j then 1 else 0 := by
    intro i j
    have h1 : Q.mulVecLin (eQ.symm (Pi.single j (1 : F))) i = (Pi.single j (1 : F) : Fin m → F) i := by
      exact congrFun (eQ.apply_symm_apply (Pi.single j (1 : F))) i
    have hQinv_col : ∀ k, Qinv k j = eQ.symm (Pi.single j (1 : F)) k := fun k => by
      simp [Qinv, LinearMap.toMatrix'_apply]
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at h1
    calc ∑ k : Fin m, Q i k * Qinv k j
        = ∑ k : Fin m, Q i k * eQ.symm (Pi.single j (1 : F)) k :=
          Finset.sum_congr rfl fun k _ => by rw [hQinv_col k]
      _ = (Pi.single j (1 : F) : Fin m → F) i := h1
      _ = if i = j then 1 else 0 := by simp [Pi.single_apply]
  -- Companion matrix C of q: B (bv j) (bw i) = B (bw i) (σ (bv j)) = C i j
  let Cmat : Matrix (Fin m) (Fin m) F := Matrix.of fun i j => B (bv j : V) (bw i : V)
  have hCmat_step : ∀ (i j : Fin m) (hj : j.1 + 1 < m),
      Cmat i j = if i.1 = j.1 + 1 then 1 else 0 := fun i j hj => by
    simp only [Cmat, Matrix.of_apply]
    rw [← hσ (bw i : V) (bv j : V), hstep j hj, hdual]
    exact if_congr Fin.ext_iff rfl rfl
  have hCmat_last : ∀ i : Fin m, Cmat i ⟨m - 1, by omega⟩ = - q.coeff i.1 := fun i => by
    simp only [Cmat, Matrix.of_apply]
    rw [← hσ (bw i : V) (bv ⟨m - 1, by omega⟩ : V), hlast, map_neg, map_sum]
    have hsum : ∑ r : Fin m, B (bw i : V) (q.coeff r.1 • (bv r : V)) = q.coeff i.1 := by
      rw [Finset.sum_eq_single i]
      · simp [hdual]
      · intro r _ hri
        rw [map_smul, smul_eq_mul, hdual, if_neg (Ne.symm hri), mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hsum]
  have hQC : ∀ i j : Fin m, ∑ k : Fin m, Q i k * Cmat k j = hankelSeq q m (i.1 + j.1 + 1) := by
    intro i j
    by_cases hj : j.1 + 1 < m
    · let k₀ : Fin m := ⟨j.1 + 1, hj⟩
      rw [Finset.sum_eq_single k₀]
      · simp only [hCmat_step k₀ j hj, k₀, ite_true, mul_one, Q, Matrix.of_apply]
        congr 1
      · intro k _ hk
        have hne : k.1 ≠ j.1 + 1 := fun h => hk (Fin.ext h)
        rw [hCmat_step k j hj, if_neg hne, mul_zero]
      · intro hk₀; exact (hk₀ (Finset.mem_univ k₀)).elim
    · have hj_eq : j = ⟨m - 1, by omega⟩ := Fin.ext (by have := j.2; dsimp only; omega)
      rw [hj_eq]
      have hge : m ≤ i.1 + (m - 1) + 1 := by omega
      have hval : (⟨m - 1, by omega⟩ : Fin m).1 = m - 1 := rfl
      rw [hval, hankelSeq_ge hge]
      simp only [hCmat_last, mul_neg, Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have hidx : i.1 + (m - 1) + 1 - m + k.1 = i.1 + k.1 := by omega
      rw [hidx, mul_comm]; rfl
  have hQC_symm : ∀ i j : Fin m, ∑ k : Fin m, Q i k * Cmat k j = ∑ k : Fin m, Cmat k i * Q k j := by
    intro i j
    calc ∑ k : Fin m, Q i k * Cmat k j
        = hankelSeq q m (i.1 + j.1 + 1) := hQC i j
      _ = hankelSeq q m (j.1 + i.1 + 1) := by congr 1; omega
      _ = ∑ k : Fin m, Q j k * Cmat k i := (hQC j i).symm
      _ = ∑ k : Fin m, Cmat k i * Q k j :=
        Finset.sum_congr rfl fun k _ => by rw [mul_comm, hQ_symm]
  -- Build e : V ≃ₗ[F] V via U₁ ⊕ U₂: e(v_j) = ∑_k Q_{kj} w_k, e(w_j) = ∑_k Qinv_{kj} v_k.
  let f₁ : U₁ ≃ₗ[F] U₂ := bv.equivFun.trans (eQ.trans bw.equivFun.symm)
  let f₂ : U₂ ≃ₗ[F] U₁ := bw.equivFun.trans (eQ.symm.trans bv.equivFun.symm)
  let equiv := Submodule.prodEquivOfIsCompl U₁ U₂ hcompl
  let swapE : (U₁ × U₂) ≃ₗ[F] (U₁ × U₂) :=
    { toFun := fun p => (f₂ p.2, f₁ p.1)
      invFun := fun p => (f₁.symm p.2, f₂.symm p.1)
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp
      left_inv := fun ⟨u, w⟩ => by simp
      right_inv := fun ⟨u, w⟩ => by simp }
  let e : V ≃ₗ[F] V := equiv.symm.trans (swapE.trans equiv)
  have hev : ∀ j : Fin m, e (bv j : V) = ∑ k : Fin m, Q k j • (bw k : V) := fun j => by
    have h1 : e (equiv (bv j, 0)) = equiv (0, f₁ (bv j)) := by
      simp only [e, swapE, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, map_zero]
    have hleft : equiv (bv j, 0) = (bv j : V) := by
      change (bv j : V) + 0 = _; simp
    have hright : equiv (0, f₁ (bv j)) = (f₁ (bv j) : V) := by
      change 0 + (f₁ (bv j) : V) = _; simp
    rw [hleft, hright] at h1
    rw [h1]
    have hf1 : f₁ (bv j) = ∑ k : Fin m, Q k j • bw k := by
      rw [← bw.sum_repr (f₁ (bv j))]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      have hsingle : bv.equivFun (bv j) = Pi.single j (1 : F) := by
        funext l; simp [Pi.single_apply, eq_comm]
      have hrep : bw.repr (f₁ (bv j)) k = eQ (Pi.single j (1 : F)) k := by
        change bw.equivFun (f₁ (bv j)) k = _
        simp only [f₁, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, hsingle]
      rw [hrep]
      change Q.mulVec (Pi.single j (1 : F)) k = Q k j
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hf1, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun k _ => rfl
  have hew : ∀ j : Fin m, e (bw j : V) = ∑ k : Fin m, Qinv k j • (bv k : V) := fun j => by
    have h1 : e (equiv (0, bw j)) = equiv (f₂ (bw j), 0) := by
      simp only [e, swapE, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, map_zero]
    have hleft : equiv (0, bw j) = (bw j : V) := by
      change 0 + (bw j : V) = _; simp
    have hright : equiv (f₂ (bw j), 0) = (f₂ (bw j) : V) := by
      change (f₂ (bw j) : V) + 0 = _; simp
    rw [hleft, hright] at h1
    rw [h1]
    have hf2 : f₂ (bw j) = ∑ k : Fin m, Qinv k j • bv k := by
      rw [← bv.sum_repr (f₂ (bw j))]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      have hsingle : bw.equivFun (bw j) = Pi.single j (1 : F) := by
        funext l; simp [Pi.single_apply, eq_comm]
      have hrep : bv.repr (f₂ (bw j)) k = eQ.symm (Pi.single j (1 : F)) k := by
        change bv.equivFun (f₂ (bw j)) k = _
        simp only [f₂, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, hsingle]
      rw [hrep]
      simp [Qinv, LinearMap.toMatrix'_apply]
    rw [hf2, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun k _ => rfl
  -- Check B (e x) (e y) = B y x on all 4 basis blocks!
  have hvv : ∀ i j : Fin m, B (e (bv i : V)) (e (bv j : V)) = B (bv j : V) (bv i : V) := fun i j => by
    rw [hev i, hev j, hU₁ _ (bv j).2 _ (bv i).2]
    exact hU₂ _ (Submodule.sum_mem U₂ fun k _ => U₂.smul_mem _ (bw k).2)
              _ (Submodule.sum_mem U₂ fun k _ => U₂.smul_mem _ (bw k).2)
  have hww : ∀ i j : Fin m, B (e (bw i : V)) (e (bw j : V)) = B (bw j : V) (bw i : V) := fun i j => by
    rw [hew i, hew j, hU₂ _ (bw j).2 _ (bw i).2]
    exact hU₁ _ (Submodule.sum_mem U₁ fun k _ => U₁.smul_mem _ (bv k).2)
              _ (Submodule.sum_mem U₁ fun k _ => U₁.smul_mem _ (bv k).2)
  have hvw : ∀ i j : Fin m, B (e (bv i : V)) (e (bw j : V)) = B (bw j : V) (bv i : V) := fun i j => by
    rw [hev i, hew j, hdual j i, bilin_sum_sum]
    calc ∑ k : Fin m, ∑ l : Fin m, Q k i * (Qinv l j * B (bw k : V) (bv l : V))
        = ∑ k : Fin m, Q k i * Qinv k j := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single k]
          · simp [hdual]
          · intro l _ hlk; simp [hdual, Ne.symm hlk]
          · intro h; exact (h (Finset.mem_univ k)).elim
      _ = ∑ k : Fin m, Q i k * Qinv k j :=
          Finset.sum_congr rfl fun k _ => by rw [hQ_symm]
      _ = if i = j then 1 else 0 := hQ_Qinv' i j
      _ = if j = i then 1 else 0 := by simp [eq_comm]
  have hwv : ∀ i j : Fin m, B (e (bw i : V)) (e (bv j : V)) = B (bv j : V) (bw i : V) := fun i j => by
    rw [hew i, hev j, bilin_sum_sum]
    have hB : ∀ k l : Fin m, B (bv k : V) (bw l : V) = Cmat l k := fun _ _ => rfl
    simp only [hB]
    calc ∑ k : Fin m, ∑ l : Fin m, Qinv k i * (Q l j * Cmat l k)
        = ∑ k : Fin m, Qinv k i * ∑ l : Fin m, Q j l * Cmat l k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun l _ => by rw [hQ_symm]
      _ = ∑ k : Fin m, Qinv k i * ∑ l : Fin m, Cmat l j * Q l k := by
          refine Finset.sum_congr rfl fun k _ => by rw [hQC_symm j k]
      _ = ∑ k : Fin m, ∑ l : Fin m, Cmat l j * (Q l k * Qinv k i) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ l : Fin m, Cmat l j * ∑ k : Fin m, Q l k * Qinv k i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => by rw [← Finset.mul_sum]
      _ = ∑ l : Fin m, Cmat l j * (if l = i then 1 else 0) :=
          Finset.sum_congr rfl fun l _ => by rw [hQ_Qinv' l i]
      _ = Cmat i j := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro l _ hli; simp [hli]
          · intro h; exact (h (Finset.mem_univ i)).elim
  refine ⟨e, fun x y => ?_⟩
  obtain ⟨⟨ux, wx⟩, rfl⟩ := equiv.surjective x
  obtain ⟨⟨uy, wy⟩, rfl⟩ := equiv.surjective y
  have hx_eq : equiv (ux, wx) = (∑ i : Fin m, bv.repr ux i • (bv i : V)) +
      (∑ i : Fin m, bw.repr wx i • (bw i : V)) := by
    change (ux : V) + (wx : V) = _
    conv_lhs => rw [← bv.sum_repr ux, ← bw.sum_repr wx]
    rw [Submodule.coe_sum, Submodule.coe_sum]
    rfl
  have hy_eq : equiv (uy, wy) = (∑ j : Fin m, bv.repr uy j • (bv j : V)) +
      (∑ j : Fin m, bw.repr wy j • (bw j : V)) := by
    change (uy : V) + (wy : V) = _
    conv_lhs => rw [← bv.sum_repr uy, ← bw.sum_repr wy]
    rw [Submodule.coe_sum, Submodule.coe_sum]
    rfl
  have hadd : ∀ a b c d : V, B (a + b) (c + d) = B a c + B a d + B b c + B b d := fun a b c d => by
    simp only [map_add, LinearMap.add_apply]; ring
  have hesum₁ : ∀ f : Fin m → F,
      e (∑ i : Fin m, f i • (bv i : V)) = ∑ i : Fin m, f i • e (bv i : V) :=
    fun f => by simp only [map_sum, map_smul]
  have hesum₂ : ∀ f : Fin m → F,
      e (∑ i : Fin m, f i • (bw i : V)) = ∑ i : Fin m, f i • e (bw i : V) :=
    fun f => by simp only [map_sum, map_smul]
  rw [hx_eq, hy_eq, map_add e, map_add e, hadd, hadd,
    hesum₁, hesum₁, hesum₂, hesum₂,
    bilin_sum_sum, bilin_sum_sum, bilin_sum_sum, bilin_sum_sum,
    bilin_sum_sum, bilin_sum_sum, bilin_sum_sum, bilin_sum_sum]
  have h1 : ∑ i : Fin m, ∑ j : Fin m, bv.repr ux i * (bv.repr uy j * B (e (bv i : V)) (e (bv j : V))) =
      ∑ j : Fin m, ∑ i : Fin m, bv.repr uy j * (bv.repr ux i * B (bv j : V) (bv i : V)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hvv i j]; ring
  have h2 : ∑ i : Fin m, ∑ j : Fin m, bv.repr ux i * (bw.repr wy j * B (e (bv i : V)) (e (bw j : V))) =
      ∑ j : Fin m, ∑ i : Fin m, bw.repr wy j * (bv.repr ux i * B (bw j : V) (bv i : V)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hvw i j]; ring
  have h3 : ∑ i : Fin m, ∑ j : Fin m, bw.repr wx i * (bv.repr uy j * B (e (bw i : V)) (e (bv j : V))) =
      ∑ j : Fin m, ∑ i : Fin m, bv.repr uy j * (bw.repr wx i * B (bv j : V) (bw i : V)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hwv i j]; ring
  have h4 : ∑ i : Fin m, ∑ j : Fin m, bw.repr wx i * (bw.repr wy j * B (e (bw i : V)) (e (bw j : V))) =
      ∑ j : Fin m, ∑ i : Fin m, bw.repr wy j * (bw.repr wx i * B (bw j : V) (bw i : V)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hww i j]; ring
  rw [h1, h2, h3, h4]; ring

end AsymmetryAndCaseA


section CaseB2Generator

variable {F : Type} [Field F]

/-- Sum regrouping helper: `∑ d ∈ range (2 * k), f d = ∑ j ∈ range k, (f (2*j) + f (2*j+1))`. -/
private lemma sum_range_two_mul {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∀ k : ℕ, ∑ d ∈ Finset.range (2 * k), f d = ∑ j ∈ Finset.range k, (f (2 * j) + f (2 * j + 1))
  | 0 => by simp
  | k + 1 => by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, sum_range_two_mul f k, add_assoc]

/-- Branch 3 (char 2, `p = X + 1`) for the Generator Lemma. -/
private lemma generator_char2_X_add_one
    (h2 : (2 : F) = 0) {e : ℕ} (he : 0 < e)
    {xInv : AdjoinRoot ((X + 1 : F[X]) ^ e)}
    {bar : AdjoinRoot ((X + 1 : F[X]) ^ e) →ₐ[F] AdjoinRoot ((X + 1 : F[X]) ^ e)}
    (hx_mul_inv : AdjoinRoot.root ((X + 1 : F[X]) ^ e) * xInv = 1)
    (hbar_x : bar (AdjoinRoot.root ((X + 1 : F[X]) ^ e)) = xInv)
    (hbar_xInv : bar xInv = AdjoinRoot.root ((X + 1 : F[X]) ^ e)) :
    let q : F[X] := (X + 1 : F[X]) ^ e
    let R := AdjoinRoot q
    ∃ (ψ : Module.Dual F R) (δ : F),
      δ * δ = 1 ∧
      (∃ s : R, ψ (s * AdjoinRoot.mk q ((X + 1 : F[X]) ^ (e - 1))) ≠ 0) ∧
      ((∀ r : R, ψ (xInv * bar r) = δ * ψ r) ∨ (∀ r : R, ψ (bar r) = δ * ψ r)) := by
  intro q R
  let x : R := AdjoinRoot.root q
  let pe1 : R := AdjoinRoot.mk q ((X + 1 : F[X]) ^ (e - 1))
  have hX1_mon : (X + 1 : F[X]).Monic := by
    simpa only [map_one] using Polynomial.monic_X_add_C (1 : F)
  have hX1_deg : (X + 1 : F[X]).natDegree = 1 := by
    simpa only [map_one] using Polynomial.natDegree_X_add_C (1 : F)
  have hq_mon : q.Monic := hX1_mon.pow e
  have hq_deg : q.natDegree = e := by
    change ((X + 1 : F[X]) ^ e).natDegree = e
    rw [Polynomial.natDegree_pow, hX1_deg, mul_one]
  let pb : PowerBasis F R := AdjoinRoot.powerBasis' hq_mon
  have : FiniteDimensional F R := Module.Finite.of_basis pb.basis
  have hR_dim : Module.finrank F R = e := by rw [pb.finrank]; exact hq_deg
  have hpe1_ne : pe1 ≠ 0 := by
    intro h0
    have hdvd : (X + 1 : F[X]) ^ e ∣ (X + 1 : F[X]) ^ (e - 1) := AdjoinRoot.mk_eq_zero.mp h0
    have hle := Polynomial.natDegree_le_of_dvd hdvd (pow_ne_zero _ hX1_mon.ne_zero)
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow, hX1_deg, mul_one, mul_one] at hle
    omega
  have h2R : (2 : R) = 0 := by
    have : (2 : R) = algebraMap F R (2 : F) := by rw [map_ofNat]
    rw [this, h2, map_zero]
  have hadd_self_R : ∀ a : R, a + a = 0 := fun a => by
    have : a + a = (2 : R) * a := by ring
    rw [this, h2R, zero_mul]
  let u : R := x + 1
  have hu_eq : u = AdjoinRoot.mk q (X + 1) := by
    change AdjoinRoot.mk q X + AdjoinRoot.mk q 1 = AdjoinRoot.mk q (X + 1)
    rw [map_add]
  have hu_pow_e : u ^ e = 0 := by
    rw [hu_eq, ← map_pow]; exact AdjoinRoot.mk_self
  have hu_pow_ge : ∀ n : ℕ, e ≤ n → u ^ n = 0 := fun n hn => by
    have : n = e + (n - e) := by omega
    rw [this, pow_add, hu_pow_e, zero_mul]
  have hu_pe1 : u ^ (e - 1) = pe1 := by
    rw [hu_eq, ← map_pow]
  have hxu_pe1 : x * pe1 = pe1 := by
    have h1 : (x + 1) * pe1 = 0 := by
      rw [← hu_pe1]
      change u * u ^ (e - 1) = 0
      rw [← pow_succ', show e - 1 + 1 = e by omega, hu_pow_e]
    linear_combination h1 - hadd_self_R pe1
  have hxInv_pe1 : xInv * pe1 = pe1 := by
    calc xInv * pe1 = xInv * (x * pe1) := by rw [hxu_pe1]
      _ = (x * xInv) * pe1 := by ring
      _ = pe1 := by rw [hx_mul_inv, one_mul]
  have hxInv_pow_pe1 : ∀ k : ℕ, xInv ^ k * pe1 = pe1 := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_assoc, ih, hxInv_pe1]
  have hbar_x' : bar x = xInv := hbar_x
  have hbar_xInv' : bar xInv = x := hbar_xInv
  let t : R := x + xInv
  have hbar_t : bar t = t := by
    simp only [t, map_add, hbar_x', hbar_xInv', add_comm]
  have ht_eq : t = xInv * u ^ 2 := by
    have h1 : xInv * (x * x) = x := by
      calc xInv * (x * x) = (x * xInv) * x := by ring
        _ = x := by rw [hx_mul_inv, one_mul]
    have h2' : x ^ 2 + 1 = u ^ 2 := by
      change x ^ 2 + 1 = (x + 1) ^ 2
      linear_combination - (h2R * x)
    calc t = xInv * (x * x) + xInv * 1 := by rw [h1, mul_one]
      _ = xInv * (x ^ 2 + 1) := by ring
      _ = xInv * u ^ 2 := by rw [h2']
  have ht_pow : ∀ j : ℕ, t ^ j = xInv ^ j * u ^ (2 * j) := fun j => by
    rw [ht_eq, mul_pow, ← pow_mul]
  have h1_add_xInv : 1 + xInv = xInv * u := by
    calc 1 + xInv = xInv * x + xInv * 1 := by rw [mul_comm xInv x, hx_mul_inv, mul_one]
      _ = xInv * u := by simp only [u]; ring
  have : Nonempty (Fin e) := ⟨⟨0, he⟩⟩
  rcases Nat.even_or_odd e with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- Subbranch 3b: e = 2k even (k ≥ 1)
    have hk_pos : 0 < k := by omega
    have he2k : e = 2 * k := by omega
    let v : Fin e → R := fun i =>
      if i.1 < k then t ^ i.1 else x * t ^ (i.1 - k)
    have hv_li : LinearIndependent F v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      let c : ℕ → F := fun d =>
        if h : d < e then
          if d % 2 = 0 then g ⟨d / 2, by omega⟩ + g ⟨d / 2 + k, by omega⟩
          else g ⟨d / 2 + k, by omega⟩
        else 0
      have hsum_eq : ∑ i : Fin e, g i • v i =
          ∑ d ∈ Finset.range e, c d • (xInv ^ (d / 2) * u ^ d) := by
        have h1 : ∑ i : Fin e, g i • v i =
            ∑ j : Fin k,
              (g ⟨j.1, by have := j.2; omega⟩ • t ^ j.1 + g ⟨j.1 + k, by have := j.2; omega⟩ • (x * t ^ j.1)) := by
          let f₁ : Fin k → Fin e := fun j => ⟨j.1, by have := j.2; omega⟩
          let f₂ : Fin k → Fin e := fun j => ⟨j.1 + k, by have := j.2; omega⟩
          have hf₁_inj : Function.Injective f₁ := fun a b h => Fin.ext (by simpa [f₁] using congrArg Fin.val h)
          have hf₂_inj : Function.Injective f₂ := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [f₂] at this; omega)
          have hsplit : (Finset.univ : Finset (Fin e)) =
              Finset.univ.image f₁ ∪ Finset.univ.image f₂ := by
            ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
            by_cases hi : i.1 < k
            · left; exact ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
            · right; exact ⟨⟨i.1 - k, by have := i.2; omega⟩, Fin.ext (by dsimp [f₂]; omega)⟩
          have hdisj : Disjoint (Finset.univ.image f₁) (Finset.univ.image f₂) := by
            rw [Finset.disjoint_left]
            rintro _ h1 h2
            rw [Finset.mem_image] at h1 h2
            obtain ⟨a, _, rfl⟩ := h1
            obtain ⟨b, _, hab⟩ := h2
            have ha := a.2
            have := congrArg Fin.val hab; dsimp [f₁, f₂] at this; omega
          rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => hf₁_inj h),
            Finset.sum_image (fun a _ b _ h => hf₂_inj h), ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj := j.2
          have hlt : (f₁ j).1 < k := hj
          have hge : ¬ ((f₂ j).1 < k) := by dsimp [f₂]; omega
          have hsub : (f₂ j).1 - k = j.1 := by dsimp [f₂]; omega
          simp only [v, if_pos hlt, if_neg hge, hsub]; rfl
        have h2' : ∑ d ∈ Finset.range e, c d • (xInv ^ (d / 2) * u ^ d) =
            ∑ j : Fin k,
              (c (2 * j.1) • (xInv ^ j.1 * u ^ (2 * j.1)) + c (2 * j.1 + 1) • (xInv ^ j.1 * u ^ (2 * j.1 + 1))) := by
          rw [show Finset.range e = Finset.range (2 * k) by rw [he2k], sum_range_two_mul,
            ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [show (2 * j.1) / 2 = j.1 by omega, show (2 * j.1 + 1) / 2 = j.1 by omega]
        rw [h1, h2']
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj' : j.1 < k := j.2
        have h2j_lt : 2 * j.1 < e := by omega
        have h2j1_lt : 2 * j.1 + 1 < e := by omega
        simp only [c, dif_pos h2j_lt, dif_pos h2j1_lt,
          if_pos (show (2 * j.1) % 2 = 0 by omega), if_neg (show (2 * j.1 + 1) % 2 ≠ 0 by omega),
          show (2 * j.1) / 2 = j.1 by omega, show (2 * j.1 + 1) / 2 = j.1 by omega]
        rw [ht_pow j.1, add_smul, pow_succ]
        have hx_eq : x = 1 + u := by
          simp only [u]; linear_combination -hadd_self_R (1 : R)
        rw [hx_eq]
        simp only [Algebra.smul_def]
        ring
      rw [hsum_eq] at hg
      have hc_zero : ∀ d < e, c d = 0 := by
        intro d
        induction d using Nat.strong_induction_on with
        | _ d ih =>
          intro hd
          have hmul := congrArg (· * u ^ (e - 1 - d)) hg
          rw [zero_mul, Finset.sum_mul] at hmul
          have hterm : ∑ m ∈ Finset.range e, c m • (xInv ^ (m / 2) * u ^ m) * u ^ (e - 1 - d) =
              c d • pe1 := by
            rw [Finset.sum_eq_single d]
            · rw [smul_mul_assoc, mul_assoc, ← pow_add, show d + (e - 1 - d) = e - 1 by omega,
                hu_pe1, hxInv_pow_pe1]
            · intro m hm hmd
              have hm' := Finset.mem_range.mp hm
              by_cases hlt : m < d
              · rw [ih m hlt (by omega), zero_smul, zero_mul]
              · have hge : e ≤ m + (e - 1 - d) := by omega
                rw [smul_mul_assoc, mul_assoc, ← pow_add, hu_pow_ge _ hge, mul_zero, smul_zero]
            · intro h; exact (h (Finset.mem_range.mpr hd)).elim
          rw [hterm] at hmul
          exact (smul_eq_zero.mp hmul).resolve_right hpe1_ne
      intro i
      by_cases hi : i.1 < k
      · have h1 := hc_zero (2 * i.1) (by omega)
        have h2' := hc_zero (2 * i.1 + 1) (by omega)
        simp only [c, dif_pos (show 2 * i.1 < e by omega), dif_pos (show 2 * i.1 + 1 < e by omega),
          if_pos (show (2 * i.1) % 2 = 0 by omega), if_neg (show (2 * i.1 + 1) % 2 ≠ 0 by omega),
          show (2 * i.1) / 2 = i.1 by omega, show (2 * i.1 + 1) / 2 = i.1 by omega] at h1 h2'
        rw [h2', add_zero] at h1
        exact h1
      · have hlt : i.1 - k < k := by have := i.2; omega
        have h2' := hc_zero (2 * (i.1 - k) + 1) (by omega)
        simp only [c, dif_pos (show 2 * (i.1 - k) + 1 < e by omega),
          if_neg (show (2 * (i.1 - k) + 1) % 2 ≠ 0 by omega),
          show (2 * (i.1 - k) + 1) / 2 = i.1 - k by omega] at h2'
        have hi_eq : (⟨i.1 - k + k, by omega⟩ : Fin e) = i := Fin.ext (by dsimp only; omega)
        rwa [hi_eq] at h2'
    let bv : Module.Basis (Fin e) F R :=
      basisOfLinearIndependentOfCardEqFinrank hv_li (by rw [Fintype.card_fin, hR_dim])
    let idxTop : Fin e := ⟨2 * k - 1, by omega⟩
    let ψ : Module.Dual F R := bv.coord idxTop
    have hbv_eq : ∀ i : Fin e, bv i = v i := fun i => by
      simp [bv]
    have hψ_v : ∀ i : Fin e, ψ (v i) = if i = idxTop then 1 else 0 := fun i => by
      rw [← hbv_eq i]
      simp [ψ, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    have hψ_bar_v : ∀ i : Fin e, ψ (bar (v i)) = ψ (v i) := fun i => by
      by_cases hi : i.1 < k
      · simp only [v, if_pos hi, map_pow, hbar_t]
      · simp only [v, if_neg hi, map_mul, map_pow, hbar_x', hbar_t]
        have hxInv_eq : xInv = x + t := by
          simp only [t]; linear_combination -hadd_self_R x
        rw [hxInv_eq, add_mul, map_add]
        have ht_next : ψ (t * t ^ (i.1 - k)) = 0 := by
          rw [← pow_succ']
          by_cases hlast : i.1 - k + 1 < k
          · have h1 : t ^ (i.1 - k + 1) = v ⟨i.1 - k + 1, by omega⟩ := by
              simp only [v, if_pos (show (⟨i.1 - k + 1, by omega⟩ : Fin e).1 < k by dsimp only; omega)]
            rw [h1, hψ_v]
            have hne : (⟨i.1 - k + 1, by omega⟩ : Fin e) ≠ idxTop := fun h => by
              have := congrArg Fin.val h; dsimp only [idxTop] at this; omega
            rw [if_neg hne]
          · have heq_k : i.1 - k + 1 = k := by have := i.2; omega
            rw [heq_k, ht_pow k, show 2 * k = e by omega, hu_pow_e, mul_zero, map_zero]
        rw [ht_next, add_zero]
    refine ⟨ψ, 1, by simp, ⟨xInv ^ (k - 1), ?_⟩, Or.inr fun r => ?_⟩
    · have hpe1_eq : xInv ^ (k - 1) * pe1 = v idxTop + v ⟨k - 1, by omega⟩ := by
        have h1 : v idxTop = x * t ^ (k - 1) := by
          have hge : ¬ (idxTop.1 < k) := by dsimp [idxTop]; omega
          simp only [v, if_neg hge, show idxTop.1 - k = k - 1 by dsimp [idxTop]; omega]
        have h2' : v ⟨k - 1, by omega⟩ = t ^ (k - 1) := by
          simp only [v, if_pos (show (⟨k - 1, by omega⟩ : Fin e).1 < k by dsimp only; omega)]
        rw [h1, h2', ht_pow (k - 1), ← hu_pe1]
        have hpow : u ^ (e - 1) = u * u ^ (2 * (k - 1)) := by
          rw [← pow_succ']; congr 1; omega
        rw [hpow]
        change xInv ^ (k - 1) * ((x + 1) * u ^ (2 * (k - 1))) =
          x * (xInv ^ (k - 1) * u ^ (2 * (k - 1))) + xInv ^ (k - 1) * u ^ (2 * (k - 1))
        ring
      rw [hpe1_eq, map_add, hψ_v idxTop, hψ_v ⟨k - 1, by omega⟩]
      have hne : (⟨k - 1, by omega⟩ : Fin e) ≠ idxTop := fun h => by
        have := congrArg Fin.val h; dsimp [idxTop] at this; omega
      simp [hne]
    · rw [one_mul, ← bv.sum_repr r, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, map_smul, hbv_eq i, hψ_bar_v i]
  · -- Subbranch 3a: e = 2k + 1 odd
    have he2k1 : e = 2 * k + 1 := by omega
    let v : Fin e → R := fun i =>
      if i.1 ≤ k then t ^ i.1 else xInv * t ^ (i.1 - (k + 1))
    have hv_li : LinearIndependent F v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      let c : ℕ → F := fun d =>
        if h : d < e then
          if hlast : d = 2 * k then g ⟨k, by omega⟩
          else if d % 2 = 0 then g ⟨d / 2, by omega⟩ + g ⟨d / 2 + (k + 1), by omega⟩
          else g ⟨d / 2 + (k + 1), by omega⟩
        else 0
      have hsum_eq : ∑ i : Fin e, g i • v i =
          ∑ d ∈ Finset.range e, c d • (xInv ^ ((d + 1) / 2) * u ^ d) := by
        have h1 : ∑ i : Fin e, g i • v i =
            g ⟨k, by omega⟩ • t ^ k +
            ∑ j : Fin k,
              (g ⟨j.1, by have := j.2; omega⟩ • t ^ j.1 + g ⟨j.1 + (k + 1), by have := j.2; omega⟩ • (xInv * t ^ j.1)) := by
          let f₁ : Fin k → Fin e := fun j => ⟨j.1, by have := j.2; omega⟩
          let f₂ : Fin k → Fin e := fun j => ⟨j.1 + (k + 1), by have := j.2; omega⟩
          have hf₁_inj : Function.Injective f₁ := fun a b h => Fin.ext (by simpa [f₁] using congrArg Fin.val h)
          have hf₂_inj : Function.Injective f₂ := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [f₂] at this; omega)
          have hsplit : (Finset.univ : Finset (Fin e)) =
              insert (⟨k, by omega⟩ : Fin e) (Finset.univ.image f₁ ∪ Finset.univ.image f₂) := by
            ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_image, true_and, true_iff]
            by_cases hik : i.1 = k
            · left; exact Fin.ext hik
            · right
              by_cases hi : i.1 < k
              · left; exact ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
              · right; exact ⟨⟨i.1 - (k + 1), by have := i.2; omega⟩, Fin.ext (by dsimp [f₂]; omega)⟩
          have hnotmem : (⟨k, by omega⟩ : Fin e) ∉ (Finset.univ.image f₁ ∪ Finset.univ.image f₂) := by
            simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
            constructor
            · intro j hj; have hv := congrArg Fin.val hj; have := j.2; dsimp [f₁] at hv; omega
            · intro j hj; have hv := congrArg Fin.val hj; dsimp [f₂] at hv; omega
          have hdisj : Disjoint (Finset.univ.image f₁) (Finset.univ.image f₂) := by
            rw [Finset.disjoint_left]
            rintro _ h1 h2
            rw [Finset.mem_image] at h1 h2
            obtain ⟨a, _, rfl⟩ := h1
            obtain ⟨b, _, hab⟩ := h2
            have ha := a.2
            have := congrArg Fin.val hab; dsimp [f₁, f₂] at this; omega
          rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_union hdisj,
            Finset.sum_image (fun a _ b _ h => hf₁_inj h),
            Finset.sum_image (fun a _ b _ h => hf₂_inj h),
            ← Finset.sum_add_distrib]
          congr 1
          · simp only [v, if_pos (show (⟨k, by omega⟩ : Fin e).1 ≤ k by dsimp only; omega)]
          · refine Finset.sum_congr rfl fun j _ => ?_
            have hj := j.2
            have hle : (f₁ j).1 ≤ k := by dsimp [f₁]; omega
            have hgt : ¬ ((f₂ j).1 ≤ k) := by dsimp [f₂]; omega
            have hsub : (f₂ j).1 - (k + 1) = j.1 := by dsimp [f₂]; omega
            simp only [v, if_pos hle, if_neg hgt, hsub]; rfl
        have h2' : ∑ d ∈ Finset.range e, c d • (xInv ^ ((d + 1) / 2) * u ^ d) =
            c (2 * k) • (xInv ^ k * u ^ (2 * k)) +
            ∑ j : Fin k,
              (c (2 * j.1) • (xInv ^ j.1 * u ^ (2 * j.1)) + c (2 * j.1 + 1) • (xInv ^ (j.1 + 1) * u ^ (2 * j.1 + 1))) := by
          rw [show Finset.range e = Finset.range (2 * k + 1) by rw [he2k1], Finset.sum_range_succ,
            sum_range_two_mul, ← Fin.sum_univ_eq_sum_range]
          conv_lhs => rw [add_comm]
          congr 1
          · rw [show (2 * k + 1) / 2 = k by omega]
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [show (2 * j.1 + 1) / 2 = j.1 by omega, show (2 * j.1 + 1 + 1) / 2 = j.1 + 1 by omega]
        rw [h1, h2']
        congr 1
        · simp only [c, dif_pos (show 2 * k < e by omega), dite_true, ht_pow k]
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hj' : j.1 < k := j.2
          have h2j_lt : 2 * j.1 < e := by omega
          have h2j1_lt : 2 * j.1 + 1 < e := by omega
          simp only [c, dif_pos h2j_lt, dif_pos h2j1_lt,
            dif_neg (show 2 * j.1 ≠ 2 * k by omega), dif_neg (show 2 * j.1 + 1 ≠ 2 * k by omega),
            if_pos (show (2 * j.1) % 2 = 0 by omega), if_neg (show (2 * j.1 + 1) % 2 ≠ 0 by omega),
            show (2 * j.1) / 2 = j.1 by omega, show (2 * j.1 + 1) / 2 = j.1 by omega]
          rw [ht_pow j.1, add_smul, pow_succ, pow_succ]
          have h1x : (1 : R) + xInv * u = xInv := by
            linear_combination hadd_self_R (1 : R) - h1_add_xInv
          simp only [Algebra.smul_def]
          linear_combination (algebraMap F R (g ⟨j.1 + (k + 1), by omega⟩) * xInv ^ j.1 * u ^ (2 * j.1)) * h1x.symm
      rw [hsum_eq] at hg
      have hc_zero : ∀ d < e, c d = 0 := by
        intro d
        induction d using Nat.strong_induction_on with
        | _ d ih =>
          intro hd
          have hmul := congrArg (· * u ^ (e - 1 - d)) hg
          rw [zero_mul, Finset.sum_mul] at hmul
          have hterm : ∑ m ∈ Finset.range e, c m • (xInv ^ ((m + 1) / 2) * u ^ m) * u ^ (e - 1 - d) =
              c d • pe1 := by
            rw [Finset.sum_eq_single d]
            · rw [smul_mul_assoc, mul_assoc, ← pow_add, show d + (e - 1 - d) = e - 1 by omega,
                hu_pe1, hxInv_pow_pe1]
            · intro m hm hmd
              have hm' := Finset.mem_range.mp hm
              by_cases hlt : m < d
              · rw [ih m hlt (by omega), zero_smul, zero_mul]
              · have hge : e ≤ m + (e - 1 - d) := by omega
                rw [smul_mul_assoc, mul_assoc, ← pow_add, hu_pow_ge _ hge, mul_zero, smul_zero]
            · intro h; exact (h (Finset.mem_range.mpr hd)).elim
          rw [hterm] at hmul
          exact (smul_eq_zero.mp hmul).resolve_right hpe1_ne
      intro i
      by_cases hik : i.1 = k
      · have h1 := hc_zero (2 * k) (by omega)
        simp only [c, dif_pos (show 2 * k < e by omega)] at h1
        have hi_eq : (⟨k, by omega⟩ : Fin e) = i := Fin.ext hik.symm
        rwa [hi_eq] at h1
      · by_cases hi : i.1 < k
        · have h1 := hc_zero (2 * i.1) (by omega)
          have h2' := hc_zero (2 * i.1 + 1) (by omega)
          simp only [c, dif_pos (show 2 * i.1 < e by omega), dif_pos (show 2 * i.1 + 1 < e by omega),
            dif_neg (show 2 * i.1 ≠ 2 * k by omega), dif_neg (show 2 * i.1 + 1 ≠ 2 * k by omega),
            if_pos (show (2 * i.1) % 2 = 0 by omega), if_neg (show (2 * i.1 + 1) % 2 ≠ 0 by omega),
            show (2 * i.1) / 2 = i.1 by omega, show (2 * i.1 + 1) / 2 = i.1 by omega] at h1 h2'
          rw [h2', add_zero] at h1
          exact h1
        · have h2' := hc_zero (2 * (i.1 - (k + 1)) + 1) (by have := i.2; omega)
          simp only [c, dif_pos (show 2 * (i.1 - (k + 1)) + 1 < e by have := i.2; omega),
            dif_neg (show 2 * (i.1 - (k + 1)) + 1 ≠ 2 * k by omega),
            if_neg (show (2 * (i.1 - (k + 1)) + 1) % 2 ≠ 0 by omega),
            show (2 * (i.1 - (k + 1)) + 1) / 2 = i.1 - (k + 1) by omega] at h2'
          have hi_eq : (⟨i.1 - (k + 1) + (k + 1), by have := i.2; omega⟩ : Fin e) = i :=
            Fin.ext (by dsimp only; omega)
          rwa [hi_eq] at h2'
    let bv : Module.Basis (Fin e) F R :=
      basisOfLinearIndependentOfCardEqFinrank hv_li (by rw [Fintype.card_fin, hR_dim])
    let idxK : Fin e := ⟨k, by omega⟩
    let ψ : Module.Dual F R := bv.coord idxK
    have hbv_eq : ∀ i : Fin e, bv i = v i := fun i => by simp [bv]
    have hψ_v : ∀ i : Fin e, ψ (v i) = if i = idxK then 1 else 0 := fun i => by
      rw [← hbv_eq i]
      simp [ψ, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    have hψ_τ₁_v : ∀ i : Fin e, ψ (xInv * bar (v i)) = ψ (v i) := fun i => by
      by_cases hik : i.1 = k
      · have hi_eq : i = idxK := Fin.ext hik
        subst hi_eq
        have hvk : v idxK = t ^ k := by
          simp only [v, if_pos (show idxK.1 ≤ k by dsimp [idxK]; omega)]
          rfl
        rw [hvk, map_pow, hbar_t, ht_pow k, show 2 * k = e - 1 by omega, hu_pe1,
          ← mul_assoc, ← pow_succ', hxInv_pow_pe1, hxInv_pow_pe1]
      · by_cases hi : i.1 ≤ k
        · have hlt : i.1 < k := by omega
          have h1 : v i = t ^ i.1 := by simp only [v, if_pos hi]
          have h2' : xInv * t ^ i.1 = v ⟨i.1 + (k + 1), by omega⟩ := by
            have hgt : ¬ ((⟨i.1 + (k + 1), by omega⟩ : Fin e).1 ≤ k) := by dsimp only; omega
            simp only [v, if_neg hgt, show (⟨i.1 + (k + 1), by omega⟩ : Fin e).1 - (k + 1) = i.1 by dsimp only; omega]
          rw [h1, map_pow, hbar_t, h2', hψ_v, ← h1, hψ_v]
          have hne1 : (⟨i.1 + (k + 1), by omega⟩ : Fin e) ≠ idxK := fun h => by
            have := congrArg Fin.val h; dsimp [idxK] at this; omega
          have hne2 : i ≠ idxK := fun h => hik (congrArg Fin.val h)
          rw [if_neg hne1, if_neg hne2]
        · have h1 : v i = xInv * t ^ (i.1 - (k + 1)) := by simp only [v, if_neg hi]
          have h2' : xInv * bar (v i) = t ^ (i.1 - (k + 1)) := by
            rw [h1, map_mul, map_pow, hbar_xInv, hbar_t, ← mul_assoc, mul_comm xInv x, hx_mul_inv, one_mul]
          have h3 : t ^ (i.1 - (k + 1)) = v ⟨i.1 - (k + 1), by have := i.2; omega⟩ := by
            have hle : (⟨i.1 - (k + 1), by have := i.2; omega⟩ : Fin e).1 ≤ k := by have := i.2; dsimp only; omega
            simp only [v, if_pos hle]
          rw [h2', h3, hψ_v, hψ_v]
          have hne1 : (⟨i.1 - (k + 1), by have := i.2; omega⟩ : Fin e) ≠ idxK := fun h => by
            have hv := congrArg Fin.val h; have hi2 := i.2; dsimp [idxK] at hv; omega
          have hne2 : i ≠ idxK := fun h => hik (congrArg Fin.val h)
          rw [if_neg hne1, if_neg hne2]
    refine ⟨ψ, 1, by simp, ⟨1, ?_⟩, Or.inl fun r => ?_⟩
    · have hpe1_eq : 1 * pe1 = v idxK := by
        rw [one_mul]
        have hvk : v idxK = t ^ k := by
          simp only [v, if_pos (show idxK.1 ≤ k by dsimp [idxK]; omega)]
          rfl
        rw [hvk, ht_pow k, show 2 * k = e - 1 by omega, hu_pe1, hxInv_pow_pe1]
      rw [hpe1_eq, hψ_v idxK]
      simp
    · rw [one_mul, ← bv.sum_repr r, map_sum, Finset.mul_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, mul_smul_comm, map_smul, map_smul, hbv_eq i, hψ_τ₁_v i]

/-- The Generator Lemma for Case B2: on `R = AdjoinRoot (p ^ e)` with `p` monic irreducible
and `recip p = p`, there exists `ψ ∈ R*` nonvanishing on the minimal ideal `p^(e-1) R` and
`δ ∈ {±1}` such that either `ψ(x⁻¹ r̄) = δ ψ(r)` or `ψ(r̄) = δ ψ(r)` for all `r ∈ R`. -/
private lemma generator_lemma
    {p : F[X]} (hp_irr : Irreducible p) (hp_mon : p.Monic) (hp0 : p.coeff 0 ≠ 0)
    (hp_rec : recip p = p) {e : ℕ} (he : 0 < e) :
    let q : F[X] := p ^ e
    let R := AdjoinRoot q
    let x : R := AdjoinRoot.root q
    ∃ (xInv : R) (bar : R →ₐ[F] R),
      x * xInv = 1 ∧
      bar x = xInv ∧
      (∀ r : R, bar (bar r) = r) ∧
      ∃ (ψ : Module.Dual F R) (δ : F),
        δ * δ = 1 ∧
        (∃ s : R, ψ (s * AdjoinRoot.mk q (p ^ (e - 1))) ≠ 0) ∧
        ((∀ r : R, ψ (xInv * bar r) = δ * ψ r) ∨ (∀ r : R, ψ (bar r) = δ * ψ r)) := by
  intro q R x
  have hq_mon : q.Monic := hp_mon.pow e
  have hq0 : q.coeff 0 ≠ 0 := by
    change (p ^ e).coeff 0 ≠ 0
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero]
    exact pow_ne_zero e hp0
  have hq_rec : recip q = q := by
    change recip (p ^ e) = p ^ e
    rw [recip_pow, hp_rec]
  have hp_deg_pos : 0 < p.natDegree := by
    by_contra h
    have hd : p.natDegree = 0 := by omega
    apply hp_irr.not_isUnit
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hp0)
  let pb : PowerBasis F R := AdjoinRoot.powerBasis' hq_mon
  have : FiniteDimensional F R := Module.Finite.of_basis pb.basis
  let xInv : R := AdjoinRoot.mk q (C (-(q.coeff 0)⁻¹) * q.divX)
  have hx_mul_inv : x * xInv = 1 := by
    have hq_split : X * q.divX + C (q.coeff 0) = q := Polynomial.X_mul_divX_add q
    have hmk : AdjoinRoot.mk q q = 0 := AdjoinRoot.mk_self
    have h1 : x * AdjoinRoot.mk q q.divX + AdjoinRoot.mk q (C (q.coeff 0)) = 0 := by
      have h0 := congrArg (AdjoinRoot.mk q) hq_split
      rw [map_add, map_mul, hmk] at h0
      exact h0
    have h2 : x * AdjoinRoot.mk q q.divX = - AdjoinRoot.mk q (C (q.coeff 0)) :=
      eq_neg_of_add_eq_zero_left h1
    calc x * xInv
        = AdjoinRoot.mk q (C (-(q.coeff 0)⁻¹)) * (x * AdjoinRoot.mk q q.divX) := by
          simp only [xInv, map_mul]; ring
      _ = AdjoinRoot.mk q (C (-(q.coeff 0)⁻¹)) * (- AdjoinRoot.mk q (C (q.coeff 0))) := by rw [h2]
      _ = AdjoinRoot.mk q (C (-(q.coeff 0)⁻¹ * -(q.coeff 0))) := by
          rw [← map_neg, ← map_mul, ← map_neg, ← map_mul]
      _ = AdjoinRoot.mk q (C 1) := by rw [neg_mul_neg, inv_mul_cancel₀ hq0]
      _ = 1 := by simp
  have hq_eval_xInv : q.eval₂ (algebraMap F R) xInv = 0 := by
    have hrev_eq : q.reverse = C (q.coeff 0) * q := by
      have h1 : C (q.coeff 0) * recip q = C (q.coeff 0) * q := congrArg (C (q.coeff 0) * ·) hq_rec
      simpa [recip, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hq0] using h1
    have hmul_pow : x ^ q.natDegree * q.eval₂ (algebraMap F R) xInv =
        q.reverse.eval₂ (algebraMap F R) x := by
      have hpow_mul : ∀ a b : ℕ, b ≤ a → x ^ a * xInv ^ b = x ^ (a - b) := by
        intro a b hab
        induction b generalizing a with
        | zero => simp
        | succ b ih =>
          cases a with
          | zero => omega
          | succ a =>
            calc x ^ (a + 1) * xInv ^ (b + 1)
                = x ^ a * (x * xInv) * xInv ^ b := by ring
              _ = x ^ a * xInv ^ b := by rw [hx_mul_inv, mul_one]
              _ = x ^ (a - b) := ih a (by omega)
              _ = x ^ (a + 1 - (b + 1)) := by congr 1; omega
      have hq_sum : q.eval₂ (algebraMap F R) xInv =
          ∑ i ∈ Finset.range (q.natDegree + 1), algebraMap F R (q.coeff i) * xInv ^ i := by
        refine (congrArg (Polynomial.eval₂ (algebraMap F R) xInv) q.as_sum_range_C_mul_X_pow).trans ?_
        rw [Polynomial.eval₂_finsetSum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
      have hrev_sum : q.reverse.eval₂ (algebraMap F R) x =
          ∑ i ∈ Finset.range (q.natDegree + 1), algebraMap F R (q.coeff i) * x ^ (q.natDegree - i) := by
        have hdeg_lt : q.reverse.natDegree < q.natDegree + 1 := Nat.lt_succ_of_le q.reverse_natDegree_le
        refine (congrArg (Polynomial.eval₂ (algebraMap F R) x) (q.reverse.as_sum_range_C_mul_X_pow' hdeg_lt)).trans ?_
        rw [Polynomial.eval₂_finsetSum]
        rw [← Finset.sum_range_reflect (fun i => algebraMap F R (q.coeff i) * x ^ (q.natDegree - i)) (q.natDegree + 1)]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
          Polynomial.coeff_reverse, Polynomial.revAt_le hi']
        have hsub : q.natDegree + 1 - 1 - i = q.natDegree - i := by omega
        have hsub2 : q.natDegree - (q.natDegree - i) = i := by omega
        rw [hsub, hsub2]
      rw [hq_sum, hrev_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [← mul_assoc, mul_comm (x ^ q.natDegree), mul_assoc, hpow_mul q.natDegree i hi']
    have hrev_zero : q.reverse.eval₂ (algebraMap F R) x = 0 := by
      have hq_root : q.eval₂ (algebraMap F R) x = 0 := AdjoinRoot.eval₂_root q
      rw [hrev_eq, Polynomial.eval₂_mul, hq_root, mul_zero]
    rw [hrev_zero] at hmul_pow
    have hinv_pow : xInv ^ q.natDegree * x ^ q.natDegree = 1 := by
      rw [← mul_pow, mul_comm, hx_mul_inv, one_pow]
    calc q.eval₂ (algebraMap F R) xInv
        = (xInv ^ q.natDegree * x ^ q.natDegree) * q.eval₂ (algebraMap F R) xInv := by
          rw [hinv_pow, one_mul]
      _ = xInv ^ q.natDegree * (x ^ q.natDegree * q.eval₂ (algebraMap F R) xInv) := by ring
      _ = 0 := by rw [hmul_pow, mul_zero]
  let bar : R →ₐ[F] R := AdjoinRoot.liftAlgHom q (Algebra.ofId F R) xInv hq_eval_xInv
  have hbar_x : bar x = xInv := AdjoinRoot.liftAlgHom_root q (Algebra.ofId F R) xInv hq_eval_xInv
  have hbar_xInv : bar xInv = x := by
    have h1 : bar x * bar xInv = 1 := by rw [← map_mul, hx_mul_inv, map_one]
    rw [hbar_x] at h1
    calc bar xInv = (x * xInv) * bar xInv := by rw [hx_mul_inv, one_mul]
      _ = x * (xInv * bar xInv) := by ring
      _ = x := by rw [h1, mul_one]
  have hbar_invol : ∀ r : R, bar (bar r) = r := by
    intro r
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective r
    induction g using Polynomial.induction_on' with
    | add a b iha ihb => simp only [map_add, iha, ihb]
    | monomial k c =>
      have hmk : AdjoinRoot.mk q (Polynomial.monomial k c) = algebraMap F R c * x ^ k := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        rfl
      rw [hmk]
      simp only [map_mul, map_pow, AlgHom.commutes, hbar_x, hbar_xInv]
  refine ⟨xInv, bar, hx_mul_inv, hbar_x, hbar_invol, ?_⟩
  let pe1 : R := AdjoinRoot.mk q (p ^ (e - 1))
  have hpe1_ne : pe1 ≠ 0 := by
    intro h0
    have hdvd : p ^ e ∣ p ^ (e - 1) := AdjoinRoot.mk_eq_zero.mp h0
    have hle : (p ^ e).natDegree ≤ (p ^ (e - 1)).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd (pow_ne_zero _ hp_mon.ne_zero)
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow] at hle
    have : e ≤ e - 1 := Nat.le_of_mul_le_mul_right hle hp_deg_pos
    omega
  have hpe1_dvd_of_ne_zero : ∀ r : R, r ≠ 0 → ∃ s : R, s * r = pe1 := by
    intro r hr
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective r
    have hndvd : ¬ (p ^ e ∣ g) := fun hd => hr (AdjoinRoot.mk_eq_zero.mpr hd)
    have hex_k : ∃ k < e, p ^ k ∣ g ∧ ¬ (p ^ (k + 1) ∣ g) := by
      have hmax : ∀ m ≤ e, ¬ (p ^ m ∣ g) → ∃ k < m, p ^ k ∣ g ∧ ¬ (p ^ (k + 1) ∣ g) := by
        intro m
        induction m with
        | zero => intro _ h; exact (h (by simp)).elim
        | succ m ih =>
          intro hm hnd
          by_cases hpm : p ^ m ∣ g
          · exact ⟨m, Nat.lt_succ_self m, hpm, hnd⟩
          · obtain ⟨k, hk, h1, h2⟩ := ih (by omega) hpm
            exact ⟨k, by omega, h1, h2⟩
      exact hmax e le_rfl hndvd
    obtain ⟨k, hk, ⟨g₀, hg₀⟩, hndvd'⟩ := hex_k
    have hp_ndvd_g₀ : ¬ (p ∣ g₀) := fun ⟨c, hc⟩ =>
      hndvd' ⟨c, by rw [hg₀, hc, pow_succ]; ring⟩
    have hcop : IsCoprime p g₀ := (hp_irr.coprime_iff_not_dvd).mpr hp_ndvd_g₀
    have hcop_pow : IsCoprime (p ^ (e - k)) g₀ := hcop.pow_left
    obtain ⟨u, v, huv⟩ := hcop_pow
    refine ⟨AdjoinRoot.mk q (p ^ (e - 1 - k) * v), ?_⟩
    have hpow1 : p ^ (e - 1 - k) * p ^ k = p ^ (e - 1) := by
      rw [← pow_add]; congr 1; omega
    have h1 : p ^ (e - 1 - k) * v * g - p ^ (e - 1) = - (p ^ (e - 1 - k) * u * p ^ (e - k) * p ^ k) := by
      have hv1 : v * g₀ - 1 = -(u * p ^ (e - k)) := by linear_combination huv
      calc p ^ (e - 1 - k) * v * g - p ^ (e - 1)
          = (p ^ (e - 1 - k) * p ^ k) * (v * g₀) - p ^ (e - 1) := by rw [hg₀]; ring
        _ = p ^ (e - 1) * (v * g₀ - 1) := by rw [hpow1]; ring
        _ = (p ^ (e - 1 - k) * p ^ k) * (-(u * p ^ (e - k))) := by rw [← hpow1, hv1]
        _ = - (p ^ (e - 1 - k) * u * p ^ (e - k) * p ^ k) := by ring
    have hdvd_q : q ∣ p ^ (e - 1 - k) * v * g - p ^ (e - 1) := by
      rw [h1]
      refine ⟨-(p ^ (e - 1 - k) * u), ?_⟩
      change - (p ^ (e - 1 - k) * u * p ^ (e - k) * p ^ k) = p ^ e * -(p ^ (e - 1 - k) * u)
      have hpow2 : p ^ (e - k) * p ^ k = p ^ e := by rw [← pow_add]; congr 1; omega
      calc - (p ^ (e - 1 - k) * u * p ^ (e - k) * p ^ k)
          = - (p ^ (e - 1 - k) * u * (p ^ (e - k) * p ^ k)) := by ring
        _ = p ^ e * -(p ^ (e - 1 - k) * u) := by rw [hpow2]; ring
    have hzero : AdjoinRoot.mk q (p ^ (e - 1 - k) * v * g - p ^ (e - 1)) = 0 :=
      AdjoinRoot.mk_eq_zero.mpr hdvd_q
    rw [map_sub, map_mul] at hzero
    exact sub_eq_zero.mp hzero
  -- Branch 1: char F ≠ 2
  by_cases h2 : (2 : F) ≠ 0
  · obtain ⟨ψ₀, hψ₀⟩ := exists_dual_eq_one F hpe1_ne
    let τ₁ : R →ₗ[F] R :=
      { toFun := fun r => xInv * bar r
        map_add' := fun _ _ => by simp [mul_add]
        map_smul' := fun a r => by
          rw [map_smul, mul_smul_comm]; rfl }
    have hτ₁_invol : ∀ r : R, τ₁ (τ₁ r) = r := fun r => by
      simp only [τ₁, LinearMap.coe_mk, AddHom.coe_mk, map_mul, hbar_xInv, hbar_invol]
      rw [← mul_assoc, mul_comm xInv x, hx_mul_inv, one_mul]
    let ψp : Module.Dual F R := ψ₀ + ψ₀.comp τ₁
    let ψm : Module.Dual F R := ψ₀ - ψ₀.comp τ₁
    have hsum : ψp pe1 + ψm pe1 = 2 := by
      simp only [ψp, ψm, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, hψ₀]
      ring
    by_cases hp_ne : ψp pe1 ≠ 0
    · refine ⟨ψp, 1, by simp, ⟨1, by rw [one_mul]; exact hp_ne⟩, Or.inl fun r => ?_⟩
      simp only [ψp, LinearMap.add_apply, LinearMap.comp_apply, one_mul]
      change ψ₀ (τ₁ r) + ψ₀ (τ₁ (τ₁ r)) = ψ₀ r + ψ₀ (τ₁ r)
      rw [hτ₁_invol, add_comm]
    · push Not at hp_ne
      have hm_ne : ψm pe1 ≠ 0 := by
        rw [hp_ne, zero_add] at hsum
        rw [hsum]; exact h2
      refine ⟨ψm, -1, by ring, ⟨1, by rw [one_mul]; exact hm_ne⟩, Or.inl fun r => ?_⟩
      simp only [ψm, LinearMap.sub_apply, LinearMap.comp_apply]
      change ψ₀ (τ₁ r) - ψ₀ (τ₁ (τ₁ r)) = -1 * (ψ₀ r - ψ₀ (τ₁ r))
      rw [hτ₁_invol]; ring
  · push Not at h2
    have h2R : (2 : R) = 0 := by
      have : (2 : R) = algebraMap F R (2 : F) := by rw [map_ofNat]
      rw [this, h2, map_zero]
    have hadd_self_R : ∀ a : R, a + a = 0 := fun a => by
      have : a + a = (2 : R) * a := by ring
      rw [this, h2R, zero_mul]
    -- Branch 2: char F = 2 and p ≠ X + 1
    by_cases hpX1 : p ≠ X + 1
    · obtain ⟨ψ₀, hψ₀⟩ := exists_dual_eq_one F hpe1_ne
      let Φ : R →ₗ[F] Module.Dual F R :=
        { toFun := fun d =>
            { toFun := fun r => ψ₀ (r * d)
              map_add' := fun _ _ => by simp [add_mul]
              map_smul' := fun a r => by
                rw [smul_mul_assoc, map_smul]; rfl }
          map_add' := fun _ _ => by ext; simp [mul_add]
          map_smul' := fun a d => by
            ext r
            change ψ₀ (r * (a • d)) = a * ψ₀ (r * d)
            rw [mul_smul_comm, map_smul]; rfl }
      have hΦ_inj : Function.Injective Φ := by
        rw [injective_iff_map_eq_zero]
        intro d hd
        by_contra hd_ne
        obtain ⟨s, hs⟩ := hpe1_dvd_of_ne_zero d hd_ne
        have h1 : ψ₀ (s * d) = 0 := LinearMap.congr_fun hd s
        rw [hs, hψ₀] at h1
        exact one_ne_zero h1
      have hΦ_bij : Function.Bijective Φ := by
        refine ⟨hΦ_inj, ?_⟩
        rw [← LinearMap.range_eq_top]
        apply Submodule.eq_top_of_finrank_eq
        rw [LinearMap.finrank_range_of_inj hΦ_inj, Subspace.dual_finrank_eq]
      let φτ : Module.Dual F R :=
        { toFun := fun r => ψ₀ (xInv * bar r)
          map_add' := fun _ _ => by simp [mul_add]
          map_smul' := fun a r => by
            rw [map_smul, mul_smul_comm, map_smul]; rfl }
      obtain ⟨ε, hε⟩ := hΦ_bij.2 φτ
      have hε_eq : ∀ r : R, ψ₀ (xInv * bar r) = ψ₀ (r * ε) := fun r =>
        (LinearMap.congr_fun hε r).symm
      have hε_norm : ε * bar ε = 1 := by
        apply hΦ_inj
        ext s
        change ψ₀ (s * (ε * bar ε)) = ψ₀ (s * 1)
        have h1 : ψ₀ (s * (ε * bar ε)) = ψ₀ ((s * bar ε) * ε) := by
          rw [mul_assoc, mul_comm ε (bar ε), ← mul_assoc]
        rw [h1, ← hε_eq (s * bar ε)]
        have h2' : xInv * bar (s * bar ε) = (xInv * bar s) * ε := by
          rw [map_mul, hbar_invol]; ring
        rw [h2', ← hε_eq (xInv * bar s)]
        have h3 : xInv * bar (xInv * bar s) = s := by
          rw [map_mul, hbar_xInv, hbar_invol, ← mul_assoc, mul_comm xInv x, hx_mul_inv, one_mul]
        rw [h3, mul_one]
      have hex_y : ∃ y : R, (bar y + ε * y) * pe1 ≠ 0 := by
        by_contra hall
        push Not at hall
        have h1 : (1 + ε) * pe1 = 0 := by simpa using hall 1
        have hε_pe1 : ε * pe1 = pe1 := by
          have h1' : pe1 + ε * pe1 = 0 := by simpa [add_mul] using h1
          linear_combination h1' - hadd_self_R pe1
        have hx_y : (xInv + ε * x) * pe1 = 0 := by
          have := hall x
          rwa [hbar_x] at this
        have hx2 : (xInv + x) * pe1 = 0 := by
          have h1' : xInv * pe1 + x * (ε * pe1) = 0 := by linear_combination hx_y
          rw [hε_pe1] at h1'
          linear_combination h1'
        have hx_sq : (x ^ 2 + 1) * pe1 = 0 := by
          have h1' := congrArg (x * ·) hx2
          simp only [mul_zero] at h1'
          have h2' : x * ((xInv + x) * pe1) = (x * xInv + x ^ 2) * pe1 := by ring
          rw [h2', hx_mul_inv, add_comm] at h1'
          exact h1'
        have hdvd_p : p ∣ X ^ 2 + 1 := by
          have hmk0 : AdjoinRoot.mk q ((X ^ 2 + 1) * p ^ (e - 1)) = 0 := by
            rw [map_mul, map_add, map_pow, map_one]
            exact hx_sq
          have hdvd_q : p ^ e ∣ (X ^ 2 + 1) * p ^ (e - 1) := AdjoinRoot.mk_eq_zero.mp hmk0
          obtain ⟨c, hc⟩ := hdvd_q
          have heq : p ^ (e - 1) * (X ^ 2 + 1) = p ^ (e - 1) * (p * c) := by
            have hp_split : p ^ e = p ^ (e - 1) * p := by
              rw [← pow_succ]; congr 1; omega
            rw [hp_split] at hc
            linear_combination hc
          exact ⟨c, mul_left_cancel₀ (pow_ne_zero _ hp_mon.ne_zero) heq⟩
        have hX1_sq : (X + 1 : F[X]) ^ 2 = X ^ 2 + 1 := by
          have h2P : (2 : F[X]) = 0 := by
            have : (2 : F[X]) = C (2 : F) := by rw [map_ofNat]
            rw [this, h2, map_zero]
          calc (X + 1 : F[X]) ^ 2 = X ^ 2 + 2 * X + 1 := by ring
            _ = X ^ 2 + 1 := by rw [h2P, zero_mul, add_zero]
        rw [← hX1_sq] at hdvd_p
        have hdvd_X1 : p ∣ X + 1 := hp_irr.prime.dvd_of_dvd_pow hdvd_p
        have hX1_mon : (X + 1 : F[X]).Monic := by
          simpa only [map_one] using Polynomial.monic_X_add_C (1 : F)
        have hX1_deg : (X + 1 : F[X]).natDegree = 1 := by
          simpa only [map_one] using Polynomial.natDegree_X_add_C (1 : F)
        have hp_deg_le : p.natDegree ≤ 1 := by
          rw [← hX1_deg]
          exact Polynomial.natDegree_le_of_dvd hdvd_X1 hX1_mon.ne_zero
        have hp_deg1 : p.natDegree = 1 := by omega
        obtain ⟨c, hc⟩ := hdvd_X1
        have hc_deg : c.natDegree = 0 := by
          have hc_ne : c ≠ 0 := fun h => hX1_mon.ne_zero (by rw [hc, h, mul_zero])
          have := Polynomial.natDegree_mul hp_mon.ne_zero hc_ne
          rw [← hc, hX1_deg, hp_deg1] at this
          omega
        have hc_mon : c.Monic := by
          rw [Polynomial.Monic]
          have := Polynomial.leadingCoeff_mul p c
          rw [← hc, hX1_mon.leadingCoeff, hp_mon.leadingCoeff, one_mul] at this
          exact this.symm
        have hc1 : c = 1 := Polynomial.eq_one_of_monic_natDegree_zero hc_mon hc_deg
        rw [hc1, mul_one] at hc
        exact hpX1 hc.symm
      obtain ⟨y, hy⟩ := hex_y
      let u : R := bar y + ε * y
      have hbar_u : bar u = bar ε * u := by
        simp only [u, map_add, map_mul, hbar_invol]
        calc y + bar ε * bar y
            = (bar ε * ε) * y + bar ε * bar y := by rw [mul_comm (bar ε) ε, hε_norm, one_mul]
          _ = bar ε * (bar y + ε * y) := by ring
      have hu_unit : ∃ uInv : R, u * uInv = 1 := by
        obtain ⟨g, hg⟩ := AdjoinRoot.mk_surjective u
        have hndvd_p : ¬ (p ∣ g) := by
          rintro ⟨c, rfl⟩
          apply hy
          change u * pe1 = 0
          rw [← hg]
          have h1 : AdjoinRoot.mk q (p * c) * pe1 = AdjoinRoot.mk q (c * p ^ e) := by
            simp only [pe1, ← map_mul]
            congr 1
            have : p * p ^ (e - 1) = p ^ e := by rw [← pow_succ']; congr 1; omega
            calc p * c * p ^ (e - 1) = c * (p * p ^ (e - 1)) := by ring
              _ = c * p ^ e := by rw [this]
          rw [h1, AdjoinRoot.mk_eq_zero]
          exact dvd_mul_left _ _
        have hcop : IsCoprime g (p ^ e) := ((hp_irr.coprime_iff_not_dvd).mpr hndvd_p).symm.pow_right
        obtain ⟨a, b, hab⟩ := hcop
        refine ⟨AdjoinRoot.mk q a, ?_⟩
        have h1 := congrArg (AdjoinRoot.mk q) hab
        have hq0' : AdjoinRoot.mk q (p ^ e) = 0 := AdjoinRoot.mk_self
        rw [map_add, map_mul, map_mul, map_one, hg, hq0', mul_zero, add_zero] at h1
        rw [mul_comm]; exact h1
      obtain ⟨uInv, huInv⟩ := hu_unit
      let ψ : Module.Dual F R :=
        { toFun := fun r => ψ₀ (r * u)
          map_add' := fun _ _ => by simp [add_mul]
          map_smul' := fun a r => by
            rw [smul_mul_assoc, map_smul]; rfl }
      refine ⟨ψ, 1, by simp, ⟨uInv, ?_⟩, Or.inl fun r => ?_⟩
      · change ψ₀ ((uInv * pe1) * u) ≠ 0
        have : (uInv * pe1) * u = pe1 := by
          calc (uInv * pe1) * u = (u * uInv) * pe1 := by ring
            _ = pe1 := by rw [huInv, one_mul]
        rw [this, hψ₀]
        exact one_ne_zero
      · change ψ₀ ((xInv * bar r) * u) = 1 * ψ₀ (r * u)
        rw [one_mul]
        have h1 : (xInv * bar r) * u = xInv * bar (bar u * r) := by
          rw [map_mul, hbar_invol]; ring
        rw [h1, hε_eq (bar u * r)]
        congr 1
        rw [hbar_u]
        calc bar ε * u * r * ε = (ε * bar ε) * (r * u) := by ring
          _ = r * u := by rw [hε_norm, one_mul]
    · push Not at hpX1
      subst hpX1
      exact generator_char2_X_add_one h2 he hx_mul_inv hbar_x hbar_xInv


end CaseB2Generator

section NonsingularMain

variable {F : Type} [Field F]

private lemma finrank_pos_of_ne_bot {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {U : Submodule F V} (h : U ≠ ⊥) : 0 < Module.finrank F U := by
  by_contra h0
  exact h (Submodule.finrank_eq_zero.mp (by omega))

private lemma poly_pos_deg_of_irred {p : F[X]} (hp : Irreducible p) : 0 < p.natDegree := by
  by_contra h
  have hd : p.natDegree = 0 := by omega
  apply hp.not_isUnit
  rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
  have hc : p.coeff 0 ≠ 0 := fun h0 =>
    hp.ne_zero (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd, h0, map_zero])
  exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)

private lemma monic_normalize_mul {d : F[X]} (hd : d ≠ 0) :
    (C d.leadingCoeff⁻¹ * d).Monic ∧
    (C d.leadingCoeff⁻¹ * d) * C d.leadingCoeff = d := by
  have hlc : d.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hd
  refine ⟨?_, ?_⟩
  · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc]
  · calc (C d.leadingCoeff⁻¹ * d) * C d.leadingCoeff
        = (C d.leadingCoeff⁻¹ * C d.leadingCoeff) * d := by ring
      _ = C (d.leadingCoeff⁻¹ * d.leadingCoeff) * d := by rw [← map_mul]
      _ = d := by rw [inv_mul_cancel₀ hlc, map_one, one_mul]

/-- Extract the exact multiplicity of a monic irreducible `p` dividing a monic polynomial `f`. -/
private lemma extract_pow_factor {p : F[X]} (hp_irr : Irreducible p) (hp_mon : p.Monic) :
    ∀ (d : ℕ) (f : F[X]), f.natDegree = d → f.Monic →
      ∃ (e : ℕ) (h : F[X]), h.Monic ∧ f = p ^ e * h ∧ ¬ (p ∣ h) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro f hd hf_mon
    by_cases hdvd : p ∣ f
    · obtain ⟨g, rfl⟩ := hdvd
      have hg_ne : g ≠ 0 := right_ne_zero_of_mul hf_mon.ne_zero
      have hg_mon : g.Monic := by
        have hlc := hf_mon.leadingCoeff
        rw [Polynomial.leadingCoeff_mul, hp_mon.leadingCoeff, one_mul] at hlc
        exact hlc
      have hp_pos : 0 < p.natDegree := poly_pos_deg_of_irred hp_irr
      have hg_lt : g.natDegree < d := by
        rw [← hd, Polynomial.natDegree_mul hp_mon.ne_zero hg_ne]; omega
      obtain ⟨e, h, hh_mon, hge, hndvd⟩ := ih g.natDegree hg_lt g rfl hg_mon
      refine ⟨e + 1, h, hh_mon, ?_, hndvd⟩
      rw [hge, pow_succ', mul_assoc]
    · exact ⟨0, f, hf_mon, by simp, hdvd⟩

/-- Factor a nonconstant monic polynomial `μ` with `μ(0) ≠ 0` as `p^e * h` with `p` monic
irreducible, `e ≥ 1`, `h` monic, and `¬ (p ∣ h)`. -/
private lemma exists_irred_factor_mult {μ : F[X]} (hμ_mon : μ.Monic) (hμ_deg : 0 < μ.natDegree)
    (hμ0 : μ.coeff 0 ≠ 0) :
    ∃ (p h : F[X]) (e : ℕ),
      Irreducible p ∧ p.Monic ∧ p.coeff 0 ≠ 0 ∧ 0 < e ∧
      h.Monic ∧ h.coeff 0 ≠ 0 ∧ μ = p ^ e * h ∧ ¬ (p ∣ h) := by
  have hμ_nu : ¬ IsUnit μ := fun hu => by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hμ_nu hμ_mon.ne_zero
  let p : F[X] := C q.leadingCoeff⁻¹ * q
  have hq_norm := monic_normalize_mul hq_irr.ne_zero
  have hp_mon : p.Monic := hq_norm.1
  have hp_irr : Irreducible p := by
    refine ⟨fun hu => hq_irr.not_isUnit (isUnit_of_mul_isUnit_right hu), fun a b hab => ?_⟩
    have hq_eq : q = (C q.leadingCoeff * a) * b := by
      calc q = p * C q.leadingCoeff := hq_norm.2.symm
        _ = (a * b) * C q.leadingCoeff := by rw [hab]
        _ = (C q.leadingCoeff * a) * b := by ring
    rcases hq_irr.isUnit_or_isUnit hq_eq with ha | hb
    · exact Or.inl (isUnit_of_mul_isUnit_right ha)
    · exact Or.inr hb
  have hp_dvd : p ∣ μ := by
    obtain ⟨c, rfl⟩ := hq_dvd
    refine ⟨C q.leadingCoeff * c, ?_⟩
    rw [← mul_assoc, hq_norm.2]
  obtain ⟨e, h, hh_mon, hμ_eq, hndvd⟩ := extract_pow_factor hp_irr hp_mon μ.natDegree μ rfl hμ_mon
  have he_pos : 0 < e := by
    by_contra he0
    have hez : e = 0 := by omega
    rw [hez, pow_zero, one_mul] at hμ_eq
    exact hndvd (hμ_eq ▸ hp_dvd)
  have hp0 : p.coeff 0 ≠ 0 := by
    obtain ⟨c, hc⟩ := hp_dvd
    intro h0; exact hμ0 (by rw [hc, Polynomial.mul_coeff_zero, h0, zero_mul])
  have hh0 : h.coeff 0 ≠ 0 := fun h0 =>
    hμ0 (by rw [hμ_eq, Polynomial.mul_coeff_zero, h0, mul_zero])
  exact ⟨p, h, e, hp_irr, hp_mon, hp0, he_pos, hh_mon, hh0, hμ_eq, hndvd⟩

/-- Nondegenerate orthogonal decomposition: if `B` is nondegenerate on `V = U ⊕ W` with `U ⊥ W`,
then `B.restrict U` and `B.restrict W` are both nondegenerate. -/
private lemma leftRad_restrict_eq_bot_of_ortho {V : Type} [AddCommGroup V] [Module F V]
    {B : LinearMap.BilinForm F V} (hnd : leftRad B = ⊥) {U W : Submodule F V}
    (hcompl : IsCompl U W) (hortho : ∀ u ∈ U, ∀ w ∈ W, B u w = 0 ∧ B w u = 0) :
    leftRad (B.restrict U) = ⊥ ∧ leftRad (B.restrict W) = ⊥ := by
  constructor
  · rw [eq_bot_iff]
    intro u hu
    have huU : ∀ u' : U, B u.1 u'.1 = 0 := mem_leftRad_iff.mp hu
    have huV : u.1 ∈ leftRad B := by
      rw [mem_leftRad_iff]
      intro y
      have hy : y ∈ U ⊔ W := by rw [hcompl.sup_eq_top]; trivial
      obtain ⟨u', hu', w', hw', rfl⟩ := Submodule.mem_sup.mp hy
      rw [map_add, huU ⟨u', hu'⟩, (hortho u.1 u.2 w' hw').1, add_zero]
    rw [hnd] at huV
    exact Subtype.ext huV
  · rw [eq_bot_iff]
    intro w hw
    have hwW : ∀ w' : W, B w.1 w'.1 = 0 := mem_leftRad_iff.mp hw
    have hwV : w.1 ∈ leftRad B := by
      rw [mem_leftRad_iff]
      intro y
      have hy : y ∈ U ⊔ W := by rw [hcompl.sup_eq_top]; trivial
      obtain ⟨u', hu', w', hw', rfl⟩ := Submodule.mem_sup.mp hy
      rw [map_add, (hortho u' hu' w.1 w.2).2, hwW ⟨w', hw'⟩, zero_add]
    rw [hnd] at hwV
    exact Subtype.ext hwV

/-- For `σ` an automorphism and `U` finite-dimensional `σ`-invariant, `σ.symm` preserves `U`. -/
private lemma sigma_symm_mem_of_inv {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (σ : V ≃ₗ[F] V) {U : Submodule F V} (hUinv : ∀ u ∈ U, σ u ∈ U) :
    ∀ u ∈ U, σ.symm u ∈ U := by
  let fU : U →ₗ[F] U :=
    { toFun := fun u => ⟨σ u.1, hUinv u.1 u.2⟩
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  have hfU_inj : Function.Injective fU := fun u₁ u₂ h =>
    Subtype.ext (σ.injective (congrArg Subtype.val h))
  have hfU_surj : Function.Surjective fU := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    exact LinearMap.finrank_range_of_inj hfU_inj
  intro u hu
  obtain ⟨u', hu'⟩ := hfU_surj ⟨u, hu⟩
  have hval : σ u'.1 = u := congrArg Subtype.val hu'
  rw [← hval, LinearEquiv.symm_apply_apply]
  exact u'.2

private lemma aeval_mem_of_inv {V : Type} [AddCommGroup V] [Module F V]
    (T : V →ₗ[F] V) {U : Submodule F V} (hUinv : ∀ u ∈ U, T u ∈ U) (f : F[X]) :
    ∀ u ∈ U, Polynomial.aeval T f u ∈ U := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    intro u hu
    rw [map_add, LinearMap.add_apply]
    exact U.add_mem (ihp u hu) (ihq u hu)
  | monomial k c =>
    intro u hu
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply]
    apply U.smul_mem
    induction k generalizing u with
    | zero => simpa using hu
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact hUinv _ (ih u hu)

private lemma bilin_aeval_right {V : Type} [AddCommGroup V] [Module F V]
    {B : LinearMap.BilinForm F V} {σ : V ≃ₗ[F] V}
    (hσ : ∀ x y : V, B x (σ y) = B y x) (r : F[X]) (x y : V) :
    B x (Polynomial.aeval σ.toLinearMap r y) = B (Polynomial.aeval σ.symm.toLinearMap r x) y := by
  induction r using Polynomial.induction_on' generalizing x y with
  | add r₁ r₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
  | monomial k c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, LinearMap.smul_apply, map_smul, smul_eq_mul]
    congr 1
    induction k generalizing x y with
    | zero => simp
    | succ k ihk =>
      rw [pow_succ', pow_succ, Module.End.mul_apply, Module.End.mul_apply]
      change B x (σ ((σ.toLinearMap ^ k) y)) = B ((σ.symm.toLinearMap ^ k) (σ.symm x)) y
      have hstep : B x (σ ((σ.toLinearMap ^ k) y)) = B (σ.symm x) ((σ.toLinearMap ^ k) y) := by
        have := bilin_sigma_sigma hσ (σ.symm x) ((σ.toLinearMap ^ k) y)
        simpa using this
      rw [hstep, ihk]

/-- Key polynomial Bezout helper for a prime power `q = p ^ e`: if `¬ (p ^ e ∣ f)`, then
there exists `t : F[X]` such that `t * f ≡ p ^ (e - 1) (mod p ^ e)`. -/
private lemma exists_bezout_pe1 {p : F[X]} (hp_irr : Irreducible p) (hp_mon : p.Monic)
    {e : ℕ} (he : 0 < e) {f : F[X]} (hndvd : ¬ (p ^ e ∣ f)) :
    ∃ t u : F[X], p ^ (e - 1) = t * f + u * p ^ e := by
  classical
  let q := p ^ e
  have hq_mon : q.Monic := hp_mon.pow e
  let d := EuclideanDomain.gcd f q
  have hdq : d ∣ q := EuclideanDomain.gcd_dvd_right f q
  have hdf : d ∣ f := EuclideanDomain.gcd_dvd_left f q
  have hd_ne : d ≠ 0 := fun h0 => hq_mon.ne_zero (zero_dvd_iff.mp (h0 ▸ hdq))
  let d' : F[X] := C d.leadingCoeff⁻¹ * d
  have hd_norm := monic_normalize_mul hd_ne
  have hd'_mon : d'.Monic := hd_norm.1
  obtain ⟨k, h, hh_mon, hd'_eq, hndvd_h⟩ := extract_pow_factor hp_irr hp_mon d'.natDegree d' rfl hd'_mon
  have hd'_dvd_q : d' ∣ p ^ e := by
    obtain ⟨c, hc⟩ := hdq
    refine ⟨C d.leadingCoeff * c, ?_⟩
    rw [← mul_assoc, hd_norm.2, ← hc]
  have hh_dvd_q : h ∣ p ^ e := dvd_trans ⟨p ^ k, by rw [mul_comm, ← hd'_eq]⟩ hd'_dvd_q
  have hcop_hp : IsCoprime h (p ^ e) := ((hp_irr.coprime_iff_not_dvd.mpr hndvd_h).symm).pow_right
  have hh_one : h = 1 := Polynomial.eq_one_of_monic_natDegree_zero hh_mon
    (Polynomial.natDegree_eq_zero_of_isUnit (hcop_hp.isUnit_of_dvd' dvd_rfl hh_dvd_q))
  rw [hh_one, mul_one] at hd'_eq
  have hk_lt : k < e := by
    by_contra hge
    have hq_dvd_d' : p ^ e ∣ d' := by rw [hd'_eq]; exact pow_dvd_pow p (by omega)
    have hq_dvd_d : p ^ e ∣ d := dvd_trans hq_dvd_d' ⟨C d.leadingCoeff, hd_norm.2.symm⟩
    exact hndvd (dvd_trans hq_dvd_d hdf)
  have hbez : d = f * EuclideanDomain.gcdA f q + q * EuclideanDomain.gcdB f q :=
    EuclideanDomain.gcd_eq_gcd_ab f q
  refine ⟨p ^ (e - 1 - k) * C d.leadingCoeff⁻¹ * EuclideanDomain.gcdA f q,
          p ^ (e - 1 - k) * C d.leadingCoeff⁻¹ * EuclideanDomain.gcdB f q, ?_⟩
  calc p ^ (e - 1)
      = p ^ (e - 1 - k) * p ^ k := by rw [← pow_add, show e - 1 - k + k = e - 1 by omega]
    _ = p ^ (e - 1 - k) * d' := by rw [hd'_eq]
    _ = p ^ (e - 1 - k) * C d.leadingCoeff⁻¹ * d := by simp only [d']; ring
    _ = p ^ (e - 1 - k) * C d.leadingCoeff⁻¹ *
          (f * EuclideanDomain.gcdA f q + q * EuclideanDomain.gcdB f q) := by rw [hbez]
    _ = p ^ (e - 1 - k) * C d.leadingCoeff⁻¹ * EuclideanDomain.gcdA f q * f +
        p ^ (e - 1 - k) * C d.leadingCoeff⁻¹ * EuclideanDomain.gcdB f q * p ^ e := by simp only [q]; ring

/-- Helper: monic `q` of degree `m` equals `X^m + ∑_{r : Fin m} C (q.coeff r) * X^r`. -/
private lemma monic_eq_X_pow_add_sum {q : F[X]} (hq : q.Monic) :
    q = X ^ q.natDegree + ∑ r : Fin q.natDegree, C (q.coeff r.1) * X ^ r.1 := by
  let m := q.natDegree
  ext d
  by_cases hdm : d < m
  · rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (by omega), zero_add,
      Polynomial.finsetSum_coeff, Finset.sum_eq_single ⟨d, hdm⟩]
    · simp
    · intro r _ hr; simp [show d ≠ r.1 from fun h => hr (Fin.ext h.symm)]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · by_cases hdeq : d = m
    · subst hdeq
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_pos rfl,
        Polynomial.finsetSum_coeff, Finset.sum_eq_zero, add_zero]
      · exact hq.coeff_natDegree
      · intro r _; simp [show m ≠ r.1 by have := r.2; omega]
    · have hgt : m < d := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_add,
        Polynomial.coeff_X_pow, if_neg (by omega), zero_add,
        Polynomial.finsetSum_coeff, Finset.sum_eq_zero]
      intro r _; simp [show d ≠ r.1 by have := r.2; omega]

/-- Cyclic subspace generated by `v` under `σ`, annihilated by `q = p^e` (`p` monic irreducible)
with `p^(e-1)(σ) v ≠ 0`: basis `{σ^i v}_{i < deg q}`, companion action, uniseriality, and annihilator. -/
private lemma cyclic_module_pe {V : Type} [AddCommGroup V] [Module F V]
    (σ : V ≃ₗ[F] V) {p : F[X]} (hp_irr : Irreducible p) (hp_mon : p.Monic)
    {e : ℕ} (he : 0 < e) {v : V}
    (hq_ann : Polynomial.aeval σ.toLinearMap (p ^ e) v = 0)
    (hpe1_ne : Polynomial.aeval σ.toLinearMap (p ^ (e - 1)) v ≠ 0) :
    let q : F[X] := p ^ e
    let m : ℕ := q.natDegree
    let U : Submodule F V := Submodule.span F (Set.range fun i : Fin m => (σ.toLinearMap ^ i.1) v)
    0 < m ∧
    (∀ f : F[X], Polynomial.aeval σ.toLinearMap f v ∈ U) ∧
    (∀ u ∈ U, σ u ∈ U) ∧
    (∃ bv : Module.Basis (Fin m) F U,
      (∀ i : Fin m, (bv i : V) = (σ.toLinearMap ^ i.1) v) ∧
      (∀ i : Fin m, (h : i.1 + 1 < m) → σ (bv i : V) = (bv ⟨i.1 + 1, h⟩ : V)) ∧
      σ (bv ⟨m - 1, by
        have hp_pos := poly_pos_deg_of_irred hp_irr
        have hm : q.natDegree = e * p.natDegree := by
          change (p ^ e).natDegree = _; rw [Polynomial.natDegree_pow]
        have := Nat.mul_pos he hp_pos; omega⟩ : V) = - ∑ r : Fin m, q.coeff r.1 • (bv r : V)) ∧
    (∀ u ∈ U, ∃ f : F[X], f.natDegree < m ∧ u = Polynomial.aeval σ.toLinearMap f v) ∧
    (∀ u ∈ U, u ≠ 0 → ∃ t : F[X], Polynomial.aeval σ.toLinearMap t u =
      Polynomial.aeval σ.toLinearMap (p ^ (e - 1)) v) ∧
    (∀ f : F[X], Polynomial.aeval σ.toLinearMap f v = 0 → q ∣ f) := by
  intro q m U
  have hq_mon : q.Monic := hp_mon.pow e
  have hp_pos : 0 < p.natDegree := poly_pos_deg_of_irred hp_irr
  have hm_eq : m = e * p.natDegree := by
    change (p ^ e).natDegree = _; rw [Polynomial.natDegree_pow]
  have hm_pos : 0 < m := by rw [hm_eq]; exact Nat.mul_pos he hp_pos
  have hq_sum : q = X ^ m + ∑ r : Fin m, C (q.coeff r.1) * X ^ r.1 := monic_eq_X_pow_add_sum hq_mon
  have hpow_mem : ∀ k : ℕ, (σ.toLinearMap ^ k) v ∈ U := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < m
      · exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
      · have hsub : (σ.toLinearMap ^ k) v =
            - ∑ r : Fin m, q.coeff r.1 • (σ.toLinearMap ^ (k - m + r.1)) v := by
          have hev := LinearMap.congr_fun
            (congrArg (fun g => (σ.toLinearMap ^ (k - m)) * Polynomial.aeval σ.toLinearMap g) hq_sum) v
          rw [Module.End.mul_apply, hq_ann, map_zero] at hev
          have hrhs : ((σ.toLinearMap ^ (k - m)) *
              Polynomial.aeval σ.toLinearMap (X ^ m + ∑ r : Fin m, C (q.coeff r.1) * X ^ r.1)) v =
              (σ.toLinearMap ^ k) v + ∑ r : Fin m, q.coeff r.1 • (σ.toLinearMap ^ (k - m + r.1)) v := by
            rw [map_add, map_sum, mul_add, Finset.mul_sum, LinearMap.add_apply, LinearMap.sum_apply,
              Polynomial.aeval_X_pow, ← pow_add, show k - m + m = k by omega]
            congr 1
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, Algebra.algebraMap_eq_smul_one,
              smul_mul_assoc, one_mul, mul_smul_comm, ← pow_add, LinearMap.smul_apply]
          rw [hrhs] at hev
          exact eq_neg_of_add_eq_zero_left hev.symm
        rw [hsub]
        refine U.neg_mem (Submodule.sum_mem U fun r _ =>
          U.smul_mem _ (ih (k - m + r.1) (by have := r.2; omega)))
  have haeval_mem : ∀ f : F[X], Polynomial.aeval σ.toLinearMap f v ∈ U := by
    intro f
    induction f using Polynomial.induction_on' with
    | add a b iha ihb => rw [map_add, LinearMap.add_apply]; exact U.add_mem iha ihb
    | monomial k c =>
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        LinearMap.smul_apply]
      exact U.smul_mem c (hpow_mem k)
  have hUinv : ∀ u ∈ U, σ u ∈ U := by
    intro u hu
    rw [Submodule.mem_span_range_iff_exists_fun] at hu
    obtain ⟨g, rfl⟩ := hu
    rw [map_sum]
    refine Submodule.sum_mem U fun i _ => ?_
    rw [map_smul]
    apply U.smul_mem
    have h1 : σ ((σ.toLinearMap ^ i.1) v) = (σ.toLinearMap ^ (i.1 + 1)) v := by
      rw [pow_succ', Module.End.mul_apply]; rfl
    rw [h1]; exact hpow_mem (i.1 + 1)
  have hnot_ann : ∀ f : F[X], ¬ (q ∣ f) → Polynomial.aeval σ.toLinearMap f v ≠ 0 := by
    intro f hndvd hfv
    obtain ⟨t, u, hbez⟩ := exists_bezout_pe1 hp_irr hp_mon he hndvd
    apply hpe1_ne
    have hev := LinearMap.congr_fun (congrArg (Polynomial.aeval σ.toLinearMap) hbez) v
    simp only [map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply, hfv, hq_ann,
      map_zero, add_zero] at hev
    exact hev
  let bvFun : Fin m → U := fun i => ⟨(σ.toLinearMap ^ i.1) v, Submodule.subset_span ⟨i, rfl⟩⟩
  have hbv_li : LinearIndependent F bvFun := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let f : F[X] := ∑ i : Fin m, C (g i) * X ^ i.1
    have hfv : Polynomial.aeval σ.toLinearMap f v = 0 := by
      have hval := congrArg Subtype.val hg
      simp only [bvFun, Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] at hval
      rw [← hval]
      simp only [f, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.sum_apply,
        LinearMap.smul_apply]
    have hq_dvd_f : q ∣ f := by
      by_contra hndvd
      exact hnot_ann f hndvd hfv
    have hf_zero : f = 0 := by
      by_contra hf_ne
      have hle := Polynomial.natDegree_le_of_dvd hq_dvd_f hf_ne
      have hlt : f.natDegree < m := by
        refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_lt]
        exact ⟨hm_pos, fun i _ => lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le (g i) i.1) i.2⟩
      omega
    intro i
    have hc := congrArg (fun p : F[X] => p.coeff i.1) hf_zero
    simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single i] at hc
    · simpa using hc
    · intro j _ hji; rw [if_neg (fun h => hji (Fin.ext h.symm))]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hbv_sp : ⊤ ≤ Submodule.span F (Set.range bvFun) := by
    intro x _
    have hx := x.2
    rw [Submodule.mem_span_range_iff_exists_fun] at hx ⊢
    obtain ⟨g, hg⟩ := hx
    exact ⟨g, by ext; simpa [bvFun] using hg⟩
  let bv : Module.Basis (Fin m) F U := Module.Basis.mk hbv_li hbv_sp
  have hbv_eq : ∀ i : Fin m, (bv i : V) = (σ.toLinearMap ^ i.1) v := fun i => by
    simp [bv, bvFun]
  refine ⟨hm_pos, haeval_mem, hUinv, ⟨bv, hbv_eq, ?_, ?_⟩, ?_, ?_, fun f hf => by
    by_contra hnd; exact hnot_ann f hnd hf⟩
  · intro i hi
    rw [hbv_eq i, hbv_eq ⟨i.1 + 1, hi⟩, pow_succ', Module.End.mul_apply]; rfl
  · rw [hbv_eq ⟨m - 1, by omega⟩]
    have h1 : σ ((σ.toLinearMap ^ (m - 1)) v) = (σ.toLinearMap ^ m) v := by
      change (σ.toLinearMap * (σ.toLinearMap ^ (m - 1))) v = (σ.toLinearMap ^ m) v
      rw [← pow_succ', show m - 1 + 1 = m by omega]
    rw [h1]
    have hev := LinearMap.congr_fun (congrArg (Polynomial.aeval σ.toLinearMap) hq_sum) v
    rw [hq_ann] at hev
    simp only [map_add, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.add_apply,
      LinearMap.sum_apply, LinearMap.smul_apply] at hev
    have hsum_eq : (σ.toLinearMap ^ m) v + ∑ r : Fin m, q.coeff r.1 • (bv r : V) = 0 := by
      simpa only [hbv_eq] using hev.symm
    exact eq_neg_of_add_eq_zero_left hsum_eq
  · intro u hu
    rw [Submodule.mem_span_range_iff_exists_fun] at hu
    obtain ⟨g, rfl⟩ := hu
    let f : F[X] := ∑ i : Fin m, C (g i) * X ^ i.1
    refine ⟨f, ?_, ?_⟩
    · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_lt]
      exact ⟨hm_pos, fun i _ => lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le (g i) i.1) i.2⟩
    · simp only [f, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.sum_apply,
        LinearMap.smul_apply]
  · intro u hu hu_ne
    rw [Submodule.mem_span_range_iff_exists_fun] at hu
    obtain ⟨g, rfl⟩ := hu
    let f : F[X] := ∑ i : Fin m, C (g i) * X ^ i.1
    have hfu : ∑ i : Fin m, g i • (σ.toLinearMap ^ i.1) v = Polynomial.aeval σ.toLinearMap f v := by
      simp only [f, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.sum_apply,
        LinearMap.smul_apply]
    rw [hfu] at hu_ne ⊢
    have hndvd : ¬ (q ∣ f) := fun hdvd => by
      obtain ⟨c, hfc⟩ := hdvd
      apply hu_ne
      rw [hfc, mul_comm, map_mul, Module.End.mul_apply, hq_ann, map_zero]
    obtain ⟨t, s, hbez⟩ := exists_bezout_pe1 hp_irr hp_mon he hndvd
    refine ⟨t, ?_⟩
    have hev := LinearMap.congr_fun (congrArg (Polynomial.aeval σ.toLinearMap) hbez) v
    simp only [map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply, hq_ann, map_zero,
      add_zero] at hev
    exact hev.symm

/-- Case B2 block congruence on a rank-2 free `R = AdjoinRoot (p^e)`-module `U₁ ⊕ U₂` using
`generator_lemma`. -/
private lemma bilinCongToFlip_caseB2_block {V : Type} [AddCommGroup V] [Module F V]
    {B : LinearMap.BilinForm F V} {σ : V ≃ₗ[F] V}
    (hσ : ∀ x y : V, B x (σ y) = B y x)
    {p : F[X]} (hp_irr : Irreducible p) (hp_mon : p.Monic) (hp0 : p.coeff 0 ≠ 0)
    (hp_rec : recip p = p) {e : ℕ} (he : 0 < e)
    (hq_zero : Polynomial.aeval σ.toLinearMap (p ^ e) = 0)
    {v w : V}
    (hv_top : Polynomial.aeval σ.toLinearMap (p ^ (e - 1)) v ≠ 0)
    (hw_top : Polynomial.aeval σ.toLinearMap (p ^ (e - 1)) w ≠ 0)
    (hBwv : B w (Polynomial.aeval σ.toLinearMap (p ^ (e - 1)) v) ≠ 0)
    {U₁ U₂ : Submodule F V}
    (hU₁_eq : U₁ = Submodule.span F (Set.range fun i : Fin (p ^ e).natDegree => (σ.toLinearMap ^ i.1) v))
    (hU₂_eq : U₂ = Submodule.span F (Set.range fun i : Fin (p ^ e).natDegree => (σ.toLinearMap ^ i.1) w))
    (hdisj : Disjoint U₁ U₂) :
    BilinCongToFlip (B.restrict (U₁ ⊔ U₂)) := by
  let q : F[X] := p ^ e
  let m : ℕ := q.natDegree
  let R := AdjoinRoot q
  let x : R := AdjoinRoot.root q
  let pe1 : R := AdjoinRoot.mk q (p ^ (e - 1))
  have hq_mon : q.Monic := hp_mon.pow e
  have hp_pos : 0 < p.natDegree := poly_pos_deg_of_irred hp_irr
  have hm_pos : 0 < m := by
    change 0 < (p ^ e).natDegree; rw [Polynomial.natDegree_pow]; exact Nat.mul_pos he hp_pos
  let pb : PowerBasis F R := AdjoinRoot.powerBasis' hq_mon
  have : FiniteDimensional F R := Module.Finite.of_basis pb.basis
  have hpb_dim : pb.dim = m := rfl
  obtain ⟨xInv, bar, hx_mul_inv, hbar_x, hbar_invol, ψ, δ, hδ_sq, ⟨s₀, hs₀⟩, hψ_sym⟩ :=
    generator_lemma hp_irr hp_mon hp0 hp_rec he
  -- Build ring action φR : R →+* Module.End F V sending x ↦ σ.
  let φR : R →+* Module.End F V :=
    Ideal.Quotient.lift (Ideal.span {q}) (Polynomial.aeval σ.toLinearMap).toRingHom fun f hf => by
      rw [Ideal.mem_span_singleton] at hf
      obtain ⟨c, rfl⟩ := hf
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, show Polynomial.aeval σ.toLinearMap q = 0 from hq_zero,
        zero_mul]
  have hφR_mk : ∀ f : F[X], φR (AdjoinRoot.mk q f) = Polynomial.aeval σ.toLinearMap f := fun _ => rfl
  have hφR_x : φR x = σ.toLinearMap := by
    change Polynomial.aeval σ.toLinearMap X = σ.toLinearMap
    exact Polynomial.aeval_X σ.toLinearMap
  have hφR_smul : ∀ (c : F) (r : R), φR (c • r) = c • φR r := fun c r => by
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective r
    have hsmul : c • AdjoinRoot.mk q f = AdjoinRoot.mk q (c • f) := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, AdjoinRoot.algebraMap_eq,
        Polynomial.algebraMap_eq, AdjoinRoot.mk_C]
    rw [hsmul, hφR_mk, hφR_mk, map_smul]
  have hφR_xInv : φR xInv = σ.symm.toLinearMap := by
    have h1 : σ.toLinearMap * φR xInv = 1 := by
      rw [← hφR_x, ← map_mul, hx_mul_inv, map_one]
    ext z
    have h2 := LinearMap.congr_fun h1 z
    simp only [Module.End.mul_apply, Module.End.one_apply] at h2
    exact σ.injective (by simpa using h2)
  have hφR_bar : ∀ (r : R) (a b : V), B (φR r a) b = B a (φR (bar r) b) := by
    intro r
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective r
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ ih₁ ih₂ =>
      intro a b
      simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
    | monomial k c =>
      intro a b
      have hmk : AdjoinRoot.mk q (Polynomial.monomial k c) = c • x ^ k := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C,
          AdjoinRoot.mk_X, Algebra.smul_def]
        rfl
      rw [hmk, hφR_smul, map_smul, hφR_smul, map_pow, map_pow, hbar_x, map_pow]
      simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
      congr 1
      clear hmk
      rw [hφR_x, hφR_xInv]
      induction k generalizing a b with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', pow_succ, Module.End.mul_apply, Module.End.mul_apply]
        change B (σ ((σ.toLinearMap ^ k) a)) b = B a ((σ.symm.toLinearMap ^ k) (σ.symm b))
        rw [bilin_sigma_left hσ, ih]
  -- Define φ₀(r) = B (φR r v) w and find a unit d ∈ R with φ₀(r * d) = ψ(r).
  let φ₀ : Module.Dual F R :=
    { toFun := fun r => B (φR r v) w
      map_add' := fun r₁ r₂ => by rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply]
      map_smul' := fun c r => by simp only [hφR_smul, LinearMap.smul_apply, map_smul, RingHom.id_apply] }
  have hφ₀_pe1 : φ₀ (xInv * pe1) ≠ 0 := by
    change B (φR (xInv * pe1) v) w ≠ 0
    rw [map_mul, Module.End.mul_apply, hφR_xInv]
    have h1 : B (σ.symm (φR pe1 v)) w = B w (φR pe1 v) := by
      have h2 := bilin_sigma_sigma hσ (σ.symm (φR pe1 v)) w
      simp only [LinearEquiv.apply_symm_apply] at h2
      rw [← h2, hσ]
    change B (σ.symm (φR pe1 v)) w ≠ 0
    rw [h1, hφR_mk]
    exact hBwv
  have hex_mul_pe1 : ∀ d : R, d ≠ 0 → ∃ t : R, t * d = pe1 := by
    intro d hd_ne
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective d
    have hndvd : ¬ (p ^ e ∣ f) := fun h => hd_ne (AdjoinRoot.mk_eq_zero.mpr h)
    obtain ⟨t, u, hbez⟩ := exists_bezout_pe1 hp_irr hp_mon he hndvd
    refine ⟨AdjoinRoot.mk q t, ?_⟩
    rw [← map_mul]
    have h1 := congrArg (AdjoinRoot.mk q) hbez
    rw [map_add, map_mul, map_mul, show AdjoinRoot.mk q (p ^ e) = 0 from AdjoinRoot.mk_self,
      mul_zero, add_zero] at h1
    exact h1.symm
  let Φ₀ : R →ₗ[F] Module.Dual F R :=
    { toFun := fun d =>
        { toFun := fun r => φ₀ (r * d)
          map_add' := fun a b => by rw [add_mul, map_add]
          map_smul' := fun c a => by simp only [smul_mul_assoc, map_smul, RingHom.id_apply] }
      map_add' := fun d₁ d₂ => by ext r; simp [mul_add]
      map_smul' := fun c d => by ext r; simp }
  have hΦ₀_inj : Function.Injective Φ₀ := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    by_contra hd_ne
    obtain ⟨t, ht⟩ := hex_mul_pe1 d hd_ne
    have h0 := LinearMap.congr_fun hd (xInv * t)
    change φ₀ ((xInv * t) * d) = 0 at h0
    rw [mul_assoc, ht] at h0
    exact hφ₀_pe1 h0
  have hΦ₀_surj : Function.Surjective Φ₀ := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hΦ₀_inj, Subspace.dual_finrank_eq]
  obtain ⟨d, hd_eq⟩ := hΦ₀_surj ψ
  have hd_ψ : ∀ r : R, φ₀ (r * d) = ψ r := fun r => LinearMap.congr_fun hd_eq r
  have hd_unit : IsUnit d := by
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective d
    have hndvd_p : ¬ (p ∣ f) := by
      intro hdvd
      obtain ⟨c, hfc⟩ := hdvd
      have h0 : AdjoinRoot.mk q f * pe1 = 0 := by
        change AdjoinRoot.mk q f * AdjoinRoot.mk q (p ^ (e - 1)) = 0
        rw [← map_mul, hfc]
        have hmul : p * c * p ^ (e - 1) = c * q := by
          change p * c * p ^ (e - 1) = c * p ^ e
          rw [show p * c * p ^ (e - 1) = c * (p * p ^ (e - 1)) by ring, ← pow_succ',
            show e - 1 + 1 = e by omega]
        rw [hmul, map_mul, AdjoinRoot.mk_self, mul_zero]
      have hψ0 := hd_ψ (s₀ * pe1)
      rw [mul_assoc, mul_comm pe1, h0, mul_zero, map_zero] at hψ0
      exact hs₀ hψ0.symm
    have hcop : IsCoprime f q := ((hp_irr.coprime_iff_not_dvd.mpr hndvd_p).symm).pow_right
    obtain ⟨a, b, hab⟩ := hcop
    refine isUnit_iff_exists_inv.mpr ⟨AdjoinRoot.mk q a, ?_⟩
    rw [← map_mul, mul_comm f a]
    have h1 : a * f = 1 - b * q := eq_sub_of_add_eq hab
    rw [h1, map_sub, map_one, map_mul, AdjoinRoot.mk_self, mul_zero, sub_zero]
  obtain ⟨dU, hdU⟩ := hd_unit
  let w' : V := φR (bar d) w
  have hB_vw' : ∀ r : R, B (φR r v) w' = ψ r := fun r => by
    rw [← hd_ψ r]
    change B (φR r v) (φR (bar d) w) = B (φR (r * d) v) w
    rw [← hφR_bar d (φR r v) w, ← Module.End.mul_apply, ← map_mul, mul_comm d r]
  have hcyc₁ := cyclic_module_pe σ hp_irr hp_mon he (by rw [hq_zero]; rfl) hv_top
  have hcyc₂ := cyclic_module_pe σ hp_irr hp_mon he (by rw [hq_zero]; rfl) hw_top
  have hφR_mem₁ : ∀ r : R, φR r v ∈ U₁ := fun r => by
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective r
    rw [hφR_mk, hU₁_eq]; exact hcyc₁.2.1 f
  have hφR_mem₂ : ∀ r : R, φR r w' ∈ U₂ := fun r => by
    have h1 : φR r w' = φR (r * bar d) w := by simp only [w', map_mul, Module.End.mul_apply]
    rw [h1]
    obtain ⟨f, hf⟩ := AdjoinRoot.mk_surjective (r * bar d)
    rw [← hf, hφR_mk, hU₂_eq]; exact hcyc₂.2.1 f
  let Ψ : (R × R) →ₗ[F] ↥(U₁ ⊔ U₂) :=
    { toFun := fun p => ⟨φR p.1 v + φR p.2 w', Submodule.add_mem_sup (hφR_mem₁ p.1) (hφR_mem₂ p.2)⟩
      map_add' := fun p₁ p₂ => by
        ext; simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply,
          Submodule.coe_add]; abel
      map_smul' := fun c p => by
        ext; simp only [Prod.smul_fst, Prod.smul_snd, hφR_smul, LinearMap.smul_apply,
          SetLike.val_smul, RingHom.id_apply, smul_add] }
  have hφR_v_inj : ∀ r : R, φR r v = 0 → r = 0 := by
    intro r hr
    by_contra hr_ne
    obtain ⟨t, ht⟩ := hex_mul_pe1 r hr_ne
    have h0 : φR pe1 v = 0 := by rw [← ht, map_mul, Module.End.mul_apply, hr, map_zero]
    rw [hφR_mk] at h0
    exact hv_top h0
  have hφR_w_inj : ∀ r : R, φR r w = 0 → r = 0 := by
    intro r hr
    by_contra hr_ne
    obtain ⟨t, ht⟩ := hex_mul_pe1 r hr_ne
    have h0 : φR pe1 w = 0 := by rw [← ht, map_mul, Module.End.mul_apply, hr, map_zero]
    rw [hφR_mk] at h0
    exact hw_top h0
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨r₁, r₂⟩ h0
    have hval : φR r₁ v + φR r₂ w' = 0 := congrArg Subtype.val h0
    have hmem : φR r₁ v ∈ U₂ := by
      have : φR r₁ v = - φR r₂ w' := eq_neg_of_add_eq_zero_left hval
      rw [this]; exact U₂.neg_mem (hφR_mem₂ r₂)
    have hr₁v : φR r₁ v = 0 := Submodule.disjoint_def.mp hdisj _ (hφR_mem₁ r₁) hmem
    have hr₁ : r₁ = 0 := hφR_v_inj r₁ hr₁v
    rw [hr₁v, zero_add] at hval
    have hr₂w : φR (r₂ * bar d) w = 0 := by simpa only [w', map_mul, Module.End.mul_apply] using hval
    have hr₂_bar : r₂ * bar d = 0 := hφR_w_inj _ hr₂w
    have hr₂ : r₂ = 0 := by
      calc r₂ = r₂ * (bar d * bar (dU⁻¹ : Rˣ)) := by
            rw [← map_mul, ← hdU, Units.mul_inv, map_one, mul_one]
        _ = (r₂ * bar d) * bar (dU⁻¹ : Rˣ) := by ring
        _ = 0 := by rw [hr₂_bar, zero_mul]
    exact Prod.ext hr₁ hr₂
  have hΨ_surj : Function.Surjective Ψ := by
    rintro ⟨z, hz⟩
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hz
    rw [hU₁_eq] at hu₁
    rw [hU₂_eq] at hu₂
    obtain ⟨f₁, _, rfl⟩ := hcyc₁.2.2.2.2.1 u₁ hu₁
    obtain ⟨f₂, _, rfl⟩ := hcyc₂.2.2.2.2.1 u₂ hu₂
    refine ⟨(AdjoinRoot.mk q f₁, AdjoinRoot.mk q f₂ * bar (dU⁻¹ : Rˣ)), ?_⟩
    ext
    simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, hφR_mk]
    congr 1
    simp only [w', ← Module.End.mul_apply, ← map_mul]
    rw [mul_assoc, ← map_mul, ← hdU, Units.inv_mul, map_one, mul_one, hφR_mk]
  let eΨ : (R × R) ≃ₗ[F] ↥(U₁ ⊔ U₂) := LinearEquiv.ofBijective Ψ ⟨hΨ_inj, hΨ_surj⟩
  let BR : LinearMap.BilinForm F (R × R) := (B.restrict (U₁ ⊔ U₂)).comp eΨ.toLinearMap eΨ.toLinearMap
  apply bilinCongToFlip_of_equiv (BW := BR) eΨ.symm (fun a b => by
    change B (eΨ (eΨ.symm a) : V) (eΨ (eΨ.symm b) : V) = B a.1 b.1
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])
  let bR : Module.Basis (Fin m) F R := pb.basis.reindex (finCongr hpb_dim)
  have hbR_eq : ∀ i : Fin m, bR i = x ^ i.1 := fun i => by
    simp only [bR, Module.Basis.reindex_apply, PowerBasis.coe_basis, finCongr_symm, finCongr_apply,
      Fin.val_cast]
    rfl
  let revR : R ≃ₗ[F] R := bR.equiv bR (Equiv.permCongr (Equiv.refl _) Fin.revPerm)
  have hrevR : ∀ i : Fin m, revR (x ^ i.1) = x ^ (m - 1 - i.1) := fun i => by
    rw [← hbR_eq i]
    have h1 : revR (bR i) = bR (Fin.rev i) := by simp [revR, Module.Basis.equiv_apply]
    rw [h1, hbR_eq (Fin.rev i), Fin.val_rev]
    congr 1; omega
  have hpow_rev : ∀ i j : Fin m, x ^ (m - 1 - i.1) * xInv ^ (m - 1 - j.1) = x ^ j.1 * xInv ^ i.1 := by
    intro i j
    have hi : i.1 ≤ m - 1 := by have := i.2; omega
    have hj : j.1 ≤ m - 1 := by have := j.2; omega
    have h1 : (x * xInv) ^ (i.1 + j.1) = 1 := by rw [hx_mul_inv, one_pow]
    have h2 : (x * xInv) ^ (m - 1) = 1 := by rw [hx_mul_inv, one_pow]
    calc x ^ (m - 1 - i.1) * xInv ^ (m - 1 - j.1)
        = (x ^ (m - 1 - i.1) * xInv ^ (m - 1 - j.1)) * (x * xInv) ^ (i.1 + j.1) := by rw [h1, mul_one]
      _ = (x ^ (m - 1 - i.1) * x ^ (i.1 + j.1)) * (xInv ^ (m - 1 - j.1) * xInv ^ (i.1 + j.1)) := by
          rw [mul_pow]; ring
      _ = x ^ ((m - 1) + j.1) * xInv ^ ((m - 1) + i.1) := by
          rw [← pow_add, ← pow_add, show m - 1 - i.1 + (i.1 + j.1) = (m - 1) + j.1 by omega,
            show m - 1 - j.1 + (i.1 + j.1) = (m - 1) + i.1 by omega]
      _ = (x * xInv) ^ (m - 1) * (x ^ j.1 * xInv ^ i.1) := by
          rw [pow_add, pow_add, mul_pow]; ring
      _ = x ^ j.1 * xInv ^ i.1 := by rw [h2, one_mul]
  have hbar_pow : ∀ k : ℕ, bar (x ^ k) = xInv ^ k := fun k => by rw [map_pow, hbar_x]
  have hbar_xInv : bar xInv = x := by rw [← hbar_x, hbar_invol]
  have hbar_xInv_pow : ∀ k : ℕ, bar (xInv ^ k) = x ^ k := fun k => by rw [map_pow, hbar_xInv]
  have hcheck_blocks : ∀ (eR : (R × R) ≃ₗ[F] (R × R)),
      (∀ i j : Fin m, BR (eR (bR i, 0)) (eR (bR j, 0)) = BR (bR j, 0) (bR i, 0)) →
      (∀ i j : Fin m, BR (eR (0, bR i)) (eR (0, bR j)) = BR (0, bR j) (0, bR i)) →
      (∀ i j : Fin m, BR (eR (bR i, 0)) (eR (0, bR j)) = BR (0, bR j) (bR i, 0)) →
      (∀ i j : Fin m, BR (eR (0, bR i)) (eR (bR j, 0)) = BR (bR j, 0) (0, bR i)) →
      BilinCongToFlip BR := by
    intro eR h11 h22 h12 h21
    refine ⟨eR, fun a b => ?_⟩
    have ha : a = (∑ i : Fin m, bR.repr a.1 i • (bR i, (0 : R))) +
        (∑ i : Fin m, bR.repr a.2 i • ((0 : R), bR i)) := by
      ext
      · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero,
          add_zero, bR.sum_repr]
      · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
          zero_add, bR.sum_repr]
    have hb : b = (∑ j : Fin m, bR.repr b.1 j • (bR j, (0 : R))) +
        (∑ j : Fin m, bR.repr b.2 j • ((0 : R), bR j)) := by
      ext
      · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero,
          add_zero, bR.sum_repr]
      · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
          zero_add, bR.sum_repr]
    have hadd : ∀ p₁ p₂ q₁ q₂ : R × R,
        BR (p₁ + p₂) (q₁ + q₂) = BR p₁ q₁ + BR p₁ q₂ + BR p₂ q₁ + BR p₂ q₂ := fun p₁ p₂ q₁ q₂ => by
      simp only [map_add, LinearMap.add_apply]; ring
    have he1 : ∀ f : Fin m → F,
        eR (∑ i : Fin m, f i • (bR i, (0 : R))) = ∑ i : Fin m, f i • eR (bR i, (0 : R)) :=
      fun f => by simp only [map_sum, map_smul]
    have he2 : ∀ f : Fin m → F,
        eR (∑ i : Fin m, f i • ((0 : R), bR i)) = ∑ i : Fin m, f i • eR ((0 : R), bR i) :=
      fun f => by simp only [map_sum, map_smul]
    rw [ha, hb, map_add eR, map_add eR, hadd, hadd, he1, he1, he2, he2,
      bilin_sum_sum, bilin_sum_sum, bilin_sum_sum, bilin_sum_sum,
      bilin_sum_sum, bilin_sum_sum, bilin_sum_sum, bilin_sum_sum]
    have hs1 : ∑ i : Fin m, ∑ j : Fin m, bR.repr a.1 i * (bR.repr b.1 j * BR (eR (bR i, 0)) (eR (bR j, 0))) =
        ∑ j : Fin m, ∑ i : Fin m, bR.repr b.1 j * (bR.repr a.1 i * BR (bR j, 0) (bR i, 0)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [h11 i j]; ring
    have hs2 : ∑ i : Fin m, ∑ j : Fin m, bR.repr a.1 i * (bR.repr b.2 j * BR (eR (bR i, 0)) (eR (0, bR j))) =
        ∑ j : Fin m, ∑ i : Fin m, bR.repr b.2 j * (bR.repr a.1 i * BR (0, bR j) (bR i, 0)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [h12 i j]; ring
    have hs3 : ∑ i : Fin m, ∑ j : Fin m, bR.repr a.2 i * (bR.repr b.1 j * BR (eR (0, bR i)) (eR (bR j, 0))) =
        ∑ j : Fin m, ∑ i : Fin m, bR.repr b.1 j * (bR.repr a.2 i * BR (bR j, 0) (0, bR i)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [h21 i j]; ring
    have hs4 : ∑ i : Fin m, ∑ j : Fin m, bR.repr a.2 i * (bR.repr b.2 j * BR (eR (0, bR i)) (eR (0, bR j))) =
        ∑ j : Fin m, ∑ i : Fin m, bR.repr b.2 j * (bR.repr a.2 i * BR (0, bR j) (0, bR i)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [h22 i j]; ring
    rw [hs1, hs2, hs3, hs4]; ring
  have hB_same : ∀ (z : V) (r₁ r₂ : R), B (φR r₁ z) (φR r₂ z) = B (φR (r₁ * bar r₂) z) z := by
    intro z r₁ r₂
    calc B (φR r₁ z) (φR r₂ z)
        = B (φR r₁ z) (φR (bar (bar r₂)) z) := by rw [hbar_invol]
      _ = B (φR (bar r₂) (φR r₁ z)) z := (hφR_bar (bar r₂) (φR r₁ z) z).symm
      _ = B (φR (r₁ * bar r₂) z) z := by rw [← Module.End.mul_apply, ← map_mul, mul_comm]
  have hB_rev_same : ∀ (z : V) (i j : Fin m),
      B (φR (x ^ (m - 1 - i.1)) z) (φR (x ^ (m - 1 - j.1)) z) = B (φR (x ^ j.1) z) (φR (x ^ i.1) z) := by
    intro z i j
    rw [hB_same, hB_same, hbar_pow, hbar_pow, hpow_rev i j]
  have hB_vw_eval : ∀ r₁ r₂ : R, B (φR r₁ v) (φR r₂ w') = ψ (r₁ * bar r₂) := fun r₁ r₂ => by
    rw [← hB_vw']
    calc B (φR r₁ v) (φR r₂ w')
        = B (φR r₁ v) (φR (bar (bar r₂)) w') := by rw [hbar_invol]
      _ = B (φR (bar r₂) (φR r₁ v)) w' := (hφR_bar (bar r₂) (φR r₁ v) w').symm
      _ = B (φR (r₁ * bar r₂) v) w' := by rw [← Module.End.mul_apply, ← map_mul, mul_comm]
  have hB_wv_eval : ∀ r₁ r₂ : R, B (φR r₁ w') (φR r₂ v) = ψ (r₂ * xInv * bar r₁) := fun r₁ r₂ => by
    rw [← hσ (φR r₂ v) (φR r₁ w')]
    have h1 : σ (φR r₁ w') = φR (x * r₁) w' := by rw [map_mul, Module.End.mul_apply, hφR_x]; rfl
    rw [h1, hB_vw_eval, map_mul bar, hbar_x, mul_assoc]
  have hBR_eval : ∀ (a₁ a₂ b₁ b₂ : R),
      BR (a₁, a₂) (b₁, b₂) = B (φR a₁ v + φR a₂ w') (φR b₁ v + φR b₂ w') := fun _ _ _ _ => rfl
  let scaleδ : R ≃ₗ[F] R :=
    { toFun := fun r => δ • r
      invFun := fun r => δ • r
      map_add' := fun _ _ => smul_add _ _ _
      map_smul' := fun _ _ => smul_comm _ _ _
      left_inv := fun r => by dsimp only; rw [smul_smul, hδ_sq, one_smul]
      right_inv := fun r => by dsimp only; rw [smul_smul, hδ_sq, one_smul] }
  rcases hψ_sym with hopt1 | hopt2
  · -- Option 1: ψ(xInv * bar r) = δ * ψ(r), eR(r₁, r₂) = (revR r₁, δ • revR r₂).
    let eR : (R × R) ≃ₗ[F] (R × R) := revR.prodCongr (revR.trans scaleδ)
    apply hcheck_blocks eR
    · intro i j
      simp only [eR, LinearEquiv.prodCongr_apply, scaleδ,
        map_zero, hBR_eval, LinearMap.zero_apply, add_zero, hbR_eq, hrevR]
      exact hB_rev_same v i j
    · intro i j
      simp only [eR, LinearEquiv.prodCongr_apply, LinearEquiv.trans_apply, scaleδ,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, map_zero,
        hBR_eval, LinearMap.zero_apply, zero_add, hφR_smul, LinearMap.smul_apply,
        map_smul, smul_eq_mul, hbR_eq, hrevR]
      rw [← mul_assoc, hδ_sq, one_mul]
      exact hB_rev_same w' i j
    · intro i j
      simp only [eR, LinearEquiv.prodCongr_apply, LinearEquiv.trans_apply, scaleδ,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, map_zero,
        hBR_eval, LinearMap.zero_apply, add_zero, zero_add, hφR_smul,
        LinearMap.smul_apply, map_smul, smul_eq_mul, hbR_eq, hrevR]
      rw [hB_vw_eval, hB_wv_eval, hbar_pow, hbar_pow, hpow_rev i j, ← hopt1 (x ^ j.1 * xInv ^ i.1)]
      congr 1
      rw [map_mul, hbar_pow, hbar_xInv_pow]; ring
    · intro i j
      simp only [eR, LinearEquiv.prodCongr_apply, LinearEquiv.trans_apply, scaleδ,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, map_zero,
        hBR_eval, LinearMap.zero_apply, add_zero, zero_add, hφR_smul,
        LinearMap.smul_apply, map_smul, smul_eq_mul, hbR_eq, hrevR]
      rw [hB_wv_eval, hB_vw_eval, hbar_pow, hbar_pow]
      have harg : x ^ (m - 1 - j.1) * xInv * xInv ^ (m - 1 - i.1) = xInv * bar (x ^ j.1 * xInv ^ i.1) := by
        calc x ^ (m - 1 - j.1) * xInv * xInv ^ (m - 1 - i.1)
            = xInv * (x ^ (m - 1 - j.1) * xInv ^ (m - 1 - i.1)) := by ring
          _ = xInv * (x ^ i.1 * xInv ^ j.1) := by rw [hpow_rev j i]
          _ = xInv * bar (x ^ j.1 * xInv ^ i.1) := by rw [map_mul, hbar_pow, hbar_xInv_pow]; ring
      rw [harg, hopt1, ← mul_assoc, hδ_sq, one_mul]
  · -- Option 2: ψ(bar r) = δ * ψ(r), eR(r₁, r₂) = (revR r₁, δ • (xInv * revR r₂)).
    let mulXInv : R ≃ₗ[F] R :=
      { toFun := fun r => xInv * r
        invFun := fun r => x * r
        map_add' := fun _ _ => mul_add _ _ _
        map_smul' := fun c r => by simp
        left_inv := fun r => by dsimp only; rw [← mul_assoc, hx_mul_inv, one_mul]
        right_inv := fun r => by dsimp only; rw [← mul_assoc, mul_comm xInv x, hx_mul_inv, one_mul] }
    let eR : (R × R) ≃ₗ[F] (R × R) := revR.prodCongr (revR.trans (mulXInv.trans scaleδ))
    apply hcheck_blocks eR
    · intro i j
      simp only [eR, LinearEquiv.prodCongr_apply, scaleδ,
        mulXInv, map_zero,
        hBR_eval, LinearMap.zero_apply, add_zero, hbR_eq, hrevR]
      exact hB_rev_same v i j
    · intro i j
      simp only [eR, LinearEquiv.prodCongr_apply, LinearEquiv.trans_apply, scaleδ,
        mulXInv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, map_zero,
        hBR_eval, LinearMap.zero_apply, zero_add, hφR_smul, LinearMap.smul_apply,
        map_smul, smul_eq_mul, hbR_eq, hrevR]
      rw [← mul_assoc, hδ_sq, one_mul]
      have h1 : B (φR (xInv * x ^ (m - 1 - i.1)) w') (φR (xInv * x ^ (m - 1 - j.1)) w') =
          B (φR (x ^ (m - 1 - i.1)) w') (φR (x ^ (m - 1 - j.1)) w') := by
        rw [hB_same, hB_same, map_mul bar, hbar_xInv]
        apply congrArg (fun r => B (φR r w') w')
        calc xInv * x ^ (m - 1 - i.1) * (x * bar (x ^ (m - 1 - j.1)))
            = (x * xInv) * (x ^ (m - 1 - i.1) * bar (x ^ (m - 1 - j.1))) := by ring
          _ = x ^ (m - 1 - i.1) * bar (x ^ (m - 1 - j.1)) := by rw [hx_mul_inv, one_mul]
      rw [h1]
      exact hB_rev_same w' i j
    · intro i j
      simp only [eR, LinearEquiv.prodCongr_apply, LinearEquiv.trans_apply, scaleδ,
        mulXInv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, map_zero,
        hBR_eval, LinearMap.zero_apply, add_zero, zero_add, hφR_smul,
        LinearMap.smul_apply, map_smul, smul_eq_mul, hbR_eq, hrevR]
      rw [hB_vw_eval, hB_wv_eval, map_mul bar, hbar_xInv, hbar_pow, hbar_pow]
      have harg : x ^ (m - 1 - i.1) * (x * xInv ^ (m - 1 - j.1)) = x * (x ^ j.1 * xInv ^ i.1) := by
        calc x ^ (m - 1 - i.1) * (x * xInv ^ (m - 1 - j.1))
            = x * (x ^ (m - 1 - i.1) * xInv ^ (m - 1 - j.1)) := by ring
          _ = x * (x ^ j.1 * xInv ^ i.1) := by rw [hpow_rev i j]
      rw [harg, ← hopt2 (x * (x ^ j.1 * xInv ^ i.1))]
      congr 1
      rw [map_mul, map_mul, hbar_x, hbar_pow, hbar_xInv_pow]; ring
    · intro i j
      simp only [eR, LinearEquiv.prodCongr_apply, LinearEquiv.trans_apply, scaleδ,
        mulXInv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, map_zero,
        hBR_eval, LinearMap.zero_apply, add_zero, zero_add, hφR_smul,
        LinearMap.smul_apply, map_smul, smul_eq_mul, hbR_eq, hrevR]
      rw [hB_wv_eval, hB_vw_eval, map_mul bar, hbar_xInv, hbar_pow, hbar_pow]
      have harg : x ^ (m - 1 - j.1) * xInv * (x * xInv ^ (m - 1 - i.1)) = bar (x ^ j.1 * xInv ^ i.1) := by
        calc x ^ (m - 1 - j.1) * xInv * (x * xInv ^ (m - 1 - i.1))
            = (x * xInv) * (x ^ (m - 1 - j.1) * xInv ^ (m - 1 - i.1)) := by ring
          _ = x ^ i.1 * xInv ^ j.1 := by rw [hx_mul_inv, one_mul, hpow_rev j i]
          _ = bar (x ^ j.1 * xInv ^ i.1) := by rw [map_mul, hbar_pow, hbar_xInv_pow]; ring
      rw [harg, hopt2, ← mul_assoc, hδ_sq, one_mul]

/-- Self-reciprocal primary splitting (Case B): when `minpoly F σ = p ^ e` with `recip p = p`,
splits off a nontrivial orthogonal summand `U` with `BilinCongToFlip (B.restrict U)`. -/
private lemma caseB_primary_split {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {B : LinearMap.BilinForm F V} {σ : V ≃ₗ[F] V}
    (hσ : ∀ x y : V, B x (σ y) = B y x) (hnd : leftRad B = ⊥)
    {p : F[X]} (hp_irr : Irreducible p) (hp_mon : p.Monic) (hp0 : p.coeff 0 ≠ 0)
    (hprec : recip p = p) {e : ℕ} (he_pos : 0 < e)
    (hμ_eq : minpoly F σ.toLinearMap = p ^ e) (hq_zero : Polynomial.aeval σ.toLinearMap (p ^ e) = 0) :
    ∃ U W : Submodule F V,
      IsCompl U W ∧
      (∀ u ∈ U, ∀ w ∈ W, B u w = 0 ∧ B w u = 0) ∧
      BilinCongToFlip (B.restrict U) ∧
      leftRad (B.restrict W) = ⊥ ∧
      0 < Module.finrank F U := by
  have hp_pos : 0 < p.natDegree := poly_pos_deg_of_irred hp_irr
  have hB_right_nd : ∀ y : V, (∀ x : V, B x y = 0) → y = 0 := by
    intro y hy
    have hyL : σ.symm y ∈ leftRad B := by
      rw [mem_leftRad_iff]; intro x
      rw [← hσ x (σ.symm y), LinearEquiv.apply_symm_apply]
      exact hy x
    rw [hnd] at hyL
    exact σ.symm.injective (by simpa using hyL)
  by_cases hB1 : ∃ v : V, Polynomial.aeval σ.toLinearMap (p ^ (e - 1)) v ≠ 0 ∧
      ∃ s : F[X], B (Polynomial.aeval σ.toLinearMap s v) (Polynomial.aeval σ.toLinearMap (p ^ (e - 1)) v) ≠ 0
  · -- Subcase B1: split off nondegenerate cyclic subspace U₁ = F[σ] v.
    obtain ⟨v, hv_top, s, hBsv⟩ := hB1
    let q : F[X] := p ^ e
    let m : ℕ := q.natDegree
    let U₁ : Submodule F V := Submodule.span F (Set.range fun i : Fin m => (σ.toLinearMap ^ i.1) v)
    have hcyc := cyclic_module_pe σ hp_irr hp_mon he_pos (by rw [hq_zero]; rfl) hv_top
    obtain ⟨hm_pos, haeval_mem, hU₁_inv, ⟨bv, hbv_eq, _, _⟩, _, hunis, _⟩ := hcyc
    have hm_def : m = (p ^ e).natDegree := rfl
    have hm_pos' : 0 < m := hm_pos
    have hU₁_symm : ∀ u ∈ U₁, σ.symm u ∈ U₁ := sigma_symm_mem_of_inv σ hU₁_inv
    have hU₁_nd : leftRad (B.restrict U₁) = ⊥ := by
      rw [eq_bot_iff]
      intro u hu
      have huU : ∀ u' : U₁, B u.1 u'.1 = 0 := mem_leftRad_iff.mp hu
      by_contra hu_ne
      have hu1_ne : u.1 ≠ 0 := fun h0 => hu_ne (Subtype.ext h0)
      obtain ⟨t, ht⟩ := hunis u.1 u.2 hu1_ne
      have h1 : B (Polynomial.aeval σ.toLinearMap s v) (Polynomial.aeval σ.toLinearMap (p ^ (e - 1)) v) =
          B u.1 (σ (Polynomial.aeval σ.symm.toLinearMap t (Polynomial.aeval σ.toLinearMap s v))) := by
        rw [← ht, bilin_aeval_right hσ, hσ]
      have hmem : σ (Polynomial.aeval σ.symm.toLinearMap t (Polynomial.aeval σ.toLinearMap s v)) ∈ U₁ :=
        hU₁_inv _ (aeval_mem_of_inv σ.symm.toLinearMap hU₁_symm t _ (haeval_mem s))
      rw [huU ⟨_, hmem⟩] at h1
      exact hBsv h1
    have hU₁_cong : BilinCongToFlip (B.restrict U₁) := by
      apply bilinCongToFlip_of_rev_basis bv
      intro i j
      change B (bv (Fin.rev i) : V) (bv (Fin.rev j) : V) = B (bv j : V) (bv i : V)
      rw [hbv_eq, hbv_eq, hbv_eq, hbv_eq, Fin.val_rev, Fin.val_rev]
      have hi2 : i.1 < m := i.2
      have hj2 : j.1 < m := j.2
      by_cases hij : i.1 ≤ j.1
      · have h1 := bilin_pow_shift hσ (j.1 - i.1) 0 (m - (j.1 + 1)) v v
        have h2 := bilin_pow_shift hσ (j.1 - i.1) 0 i.1 v v
        rw [show j.1 - i.1 + (m - (j.1 + 1)) = m - (i.1 + 1) by omega, zero_add] at h1
        rw [show j.1 - i.1 + i.1 = j.1 by omega, zero_add] at h2
        exact h1.trans h2.symm
      · have h1 := bilin_pow_shift hσ 0 (i.1 - j.1) (m - (i.1 + 1)) v v
        have h2 := bilin_pow_shift hσ 0 (i.1 - j.1) j.1 v v
        rw [zero_add, show i.1 - j.1 + (m - (i.1 + 1)) = m - (j.1 + 1) by omega] at h1
        rw [zero_add, show i.1 - j.1 + j.1 = i.1 by omega] at h2
        exact h1.trans h2.symm
    obtain ⟨W, hcompl, hortho, hWnd⟩ := ortho_split_of_sigma_inv hσ hnd hU₁_inv hU₁_nd
    have hU₁_dim : Module.finrank F U₁ = m := by
      rw [Module.finrank_eq_card_basis bv, Fintype.card_fin]
    exact ⟨U₁, W, hcompl, hortho, hU₁_cong, hWnd, by omega⟩
  · -- Subcase B2: ∀ z s, B (aeval σ s z) (aeval σ (p^(e-1)) z) = 0.
    push Not at hB1
    have hB2_vanish : ∀ (z : V) (s : F[X]),
        B (Polynomial.aeval σ.toLinearMap s z) (Polynomial.aeval σ.toLinearMap (p ^ (e - 1)) z) = 0 := by
      intro z s
      by_cases hz : Polynomial.aeval σ.toLinearMap (p ^ (e - 1)) z = 0
      · rw [hz, map_zero]
      · exact hB1 z hz s
    have hex_v : ∃ v : V, Polynomial.aeval σ.toLinearMap (p ^ (e - 1)) v ≠ 0 := by
      by_contra hall
      push Not at hall
      have hann : Polynomial.aeval σ.toLinearMap (p ^ (e - 1)) = 0 := by ext v; exact hall v
      have hdvd := minpoly.dvd F σ.toLinearMap hann
      have hle := Polynomial.natDegree_le_of_dvd hdvd (hp_mon.pow (e - 1)).ne_zero
      rw [hμ_eq, Polynomial.natDegree_pow, Polynomial.natDegree_pow] at hle
      have : (e - 1) * p.natDegree < e * p.natDegree :=
        Nat.mul_lt_mul_of_pos_right (by omega) hp_pos
      omega
    obtain ⟨v, hv_top⟩ := hex_v
    have hex_w : ∃ w : V, B w (Polynomial.aeval σ.toLinearMap (p ^ (e - 1)) v) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv_top (hB_right_nd _ hall)
    obtain ⟨w, hBwv⟩ := hex_w
    have hpe1_rec : recip (p ^ (e - 1)) = p ^ (e - 1) := by rw [recip_pow, hprec]
    have hpe1_0 : (p ^ (e - 1)).coeff 0 ≠ 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero]
      exact pow_ne_zero _ hp0
    have hw_top : Polynomial.aeval σ.toLinearMap (p ^ (e - 1)) w ≠ 0 := by
      intro hw0
      apply hBwv
      rw [bilin_aeval_right hσ, aeval_symm_eq_recip σ hpe1_0, hpe1_rec]
      simp only [LinearMap.smul_apply, Module.End.mul_apply, hw0, map_zero, smul_zero,
        LinearMap.zero_apply]
    let q : F[X] := p ^ e
    let m : ℕ := q.natDegree
    let U₁ : Submodule F V := Submodule.span F (Set.range fun i : Fin m => (σ.toLinearMap ^ i.1) v)
    let U₂ : Submodule F V := Submodule.span F (Set.range fun i : Fin m => (σ.toLinearMap ^ i.1) w)
    have hcyc₁ := cyclic_module_pe σ hp_irr hp_mon he_pos (by rw [hq_zero]; rfl) hv_top
    have hcyc₂ := cyclic_module_pe σ hp_irr hp_mon he_pos (by rw [hq_zero]; rfl) hw_top
    have hq0 : q.coeff 0 ≠ 0 := by
      change (p ^ e).coeff 0 ≠ 0
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero]
      exact pow_ne_zero e hp0
    have hex_inv_poly : ∃ qInv : F[X], Polynomial.aeval σ.toLinearMap qInv = σ.symm.toLinearMap := by
      refine ⟨C (-(q.coeff 0)⁻¹) * q.divX, ?_⟩
      have hq_split : X * q.divX + C (q.coeff 0) = q := Polynomial.X_mul_divX_add q
      have h1 : σ.toLinearMap * Polynomial.aeval σ.toLinearMap (C (-(q.coeff 0)⁻¹) * q.divX) = 1 := by
        have h2 : X * (C (-(q.coeff 0)⁻¹) * q.divX) = 1 - C (q.coeff 0)⁻¹ * q := by
          have h3 : X * q.divX = q - C (q.coeff 0) := eq_sub_of_add_eq hq_split
          calc X * (C (-(q.coeff 0)⁻¹) * q.divX)
              = C (-(q.coeff 0)⁻¹) * (X * q.divX) := by ring
            _ = C (-(q.coeff 0)⁻¹) * (q - C (q.coeff 0)) := by rw [h3]
            _ = C ((q.coeff 0)⁻¹ * q.coeff 0) - C (q.coeff 0)⁻¹ * q := by
                rw [map_neg, map_mul]; ring
            _ = 1 - C (q.coeff 0)⁻¹ * q := by rw [inv_mul_cancel₀ hq0, map_one]
        have h4 := congrArg (Polynomial.aeval σ.toLinearMap) h2
        conv_lhs at h4 => rw [map_mul, Polynomial.aeval_X]
        conv_rhs at h4 =>
          rw [map_sub, map_one, map_mul, show Polynomial.aeval σ.toLinearMap q = 0 from hq_zero,
            mul_zero, sub_zero]
        exact h4
      ext z
      exact σ.injective (by
        have := LinearMap.congr_fun h1 z
        simpa [Module.End.mul_apply] using this)
    obtain ⟨qInv, hqInv⟩ := hex_inv_poly
    have haeval_symm_as_poly : ∀ r : F[X],
        Polynomial.aeval σ.symm.toLinearMap r = Polynomial.aeval σ.toLinearMap (r.comp qInv) := by
      intro r
      rw [Polynomial.aeval_comp, hqInv]
    have hdisj : Disjoint U₁ U₂ := by
      rw [Submodule.disjoint_def]
      intro z hz₁ hz₂
      by_contra hz_ne
      obtain ⟨t₁, ht₁⟩ := hcyc₁.2.2.2.2.2.1 z hz₁ hz_ne
      have hvtop_U₂ : Polynomial.aeval σ.toLinearMap (p ^ (e - 1)) v ∈ U₂ := by
        rw [← ht₁]; exact aeval_mem_of_inv σ.toLinearMap hcyc₂.2.2.1 t₁ z hz₂
      obtain ⟨r, _, hr_eq⟩ := hcyc₂.2.2.2.2.1 _ hvtop_U₂
      have hpr_w : Polynomial.aeval σ.toLinearMap (p * r) w = 0 := by
        rw [map_mul, Module.End.mul_apply, ← hr_eq, ← Module.End.mul_apply, ← map_mul,
          ← pow_succ', show e - 1 + 1 = e by omega, hq_zero, LinearMap.zero_apply]
      have hpe_dvd_pr : p ^ e ∣ p * r := hcyc₂.2.2.2.2.2.2 (p * r) hpr_w
      obtain ⟨s, hs⟩ := show p ^ (e - 1) ∣ r by
        obtain ⟨c, hc⟩ := hpe_dvd_pr
        refine ⟨c, ?_⟩
        have h1 : p * r = p * (p ^ (e - 1) * c) := by
          rw [← mul_assoc, ← pow_succ', show e - 1 + 1 = e by omega]; exact hc
        exact mul_left_cancel₀ hp_mon.ne_zero h1
      apply hBwv
      rw [hr_eq, hs, mul_comm (p ^ (e - 1)) s, map_mul, Module.End.mul_apply,
        bilin_aeval_right hσ, haeval_symm_as_poly]
      exact hB2_vanish w (s.comp qInv)
    have hU12_inv : ∀ z ∈ U₁ ⊔ U₂, σ z ∈ U₁ ⊔ U₂ := by
      intro z hz
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hz
      rw [map_add]
      exact Submodule.add_mem_sup (hcyc₁.2.2.1 u₁ hu₁) (hcyc₂.2.2.1 u₂ hu₂)
    have hU12_nd : leftRad (B.restrict (U₁ ⊔ U₂)) = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      have hz0 : ∀ y ∈ U₁ ⊔ U₂, B z.1 y = 0 := fun y hy => mem_leftRad_iff.mp hz ⟨y, hy⟩
      have hz0_left : ∀ y ∈ U₁ ⊔ U₂, B y z.1 = 0 := fun y hy => by
        rw [← hσ z.1 y]
        exact hz0 (σ y) (hU12_inv y hy)
      by_contra hz_ne
      have hz1_ne : z.1 ≠ 0 := fun h0 => hz_ne (Subtype.ext h0)
      obtain ⟨u₁, hu₁, u₂, hu₂, hz_eq⟩ := Submodule.mem_sup.mp z.2
      obtain ⟨r₁, _, rfl⟩ := hcyc₁.2.2.2.2.1 u₁ hu₁
      obtain ⟨r₂, _, rfl⟩ := hcyc₂.2.2.2.2.1 u₂ hu₂
      have hval_extract : ∀ r : F[X], ∃ k : ℕ, ∃ s : F[X],
          r = p ^ k * s ∧ (k = e ∨ (k < e ∧ ¬ (p ∣ s))) := by
        intro r
        by_cases hr0 : r = 0
        · exact ⟨e, 0, by simp [hr0], Or.inl rfl⟩
        · let r' := C r.leadingCoeff⁻¹ * r
          have hr_norm := monic_normalize_mul hr0
          obtain ⟨k, s', _, hr'_eq, hndvd⟩ := extract_pow_factor hp_irr hp_mon r'.natDegree r' rfl hr_norm.1
          have hr_eq : r = p ^ k * (C r.leadingCoeff * s') := by
            calc r = r' * C r.leadingCoeff := hr_norm.2.symm
              _ = (p ^ k * s') * C r.leadingCoeff := by rw [hr'_eq]
              _ = p ^ k * (C r.leadingCoeff * s') := by ring
          by_cases hke : k < e
          · refine ⟨k, C r.leadingCoeff * s', hr_eq, Or.inr ⟨hke, fun hdvd => hndvd ?_⟩⟩
            obtain ⟨c, hc⟩ := hdvd
            refine ⟨C r.leadingCoeff⁻¹ * c, ?_⟩
            have hlc := Polynomial.leadingCoeff_ne_zero.mpr hr0
            calc s' = (C r.leadingCoeff⁻¹ * C r.leadingCoeff) * s' := by
                  rw [← map_mul, inv_mul_cancel₀ hlc, map_one, one_mul]
              _ = C r.leadingCoeff⁻¹ * (C r.leadingCoeff * s') := by ring
              _ = C r.leadingCoeff⁻¹ * (p * c) := by rw [hc]
              _ = p * (C r.leadingCoeff⁻¹ * c) := by ring
          · refine ⟨e, p ^ (k - e) * (C r.leadingCoeff * s'), ?_, Or.inl rfl⟩
            calc r = p ^ k * (C r.leadingCoeff * s') := hr_eq
              _ = p ^ (e + (k - e)) * (C r.leadingCoeff * s') := by rw [show e + (k - e) = k by omega]
              _ = p ^ e * (p ^ (k - e) * (C r.leadingCoeff * s')) := by rw [pow_add, mul_assoc]
      obtain ⟨k₁, s₁, hr₁_eq, hk₁⟩ := hval_extract r₁
      obtain ⟨k₂, s₂, hr₂_eq, hk₂⟩ := hval_extract r₂
      let k := min k₁ k₂
      have hk_lt : k < e := by
        by_contra hge
        have hk₁e : k₁ ≥ e := by omega
        have hk₂e : k₂ ≥ e := by omega
        apply hz1_ne
        rw [← hz_eq, hr₁_eq, hr₂_eq]
        have h1 : Polynomial.aeval σ.toLinearMap (p ^ k₁ * s₁) v = 0 := by
          rw [show p ^ k₁ * s₁ = (p ^ (k₁ - e) * s₁) * p ^ e by
            rw [mul_comm _ (p ^ e), ← mul_assoc, ← pow_add, show e + (k₁ - e) = k₁ by omega],
            map_mul, Module.End.mul_apply, hq_zero, LinearMap.zero_apply, map_zero]
        have h2 : Polynomial.aeval σ.toLinearMap (p ^ k₂ * s₂) w = 0 := by
          rw [show p ^ k₂ * s₂ = (p ^ (k₂ - e) * s₂) * p ^ e by
            rw [mul_comm _ (p ^ e), ← mul_assoc, ← pow_add, show e + (k₂ - e) = k₂ by omega],
            map_mul, Module.End.mul_apply, hq_zero, LinearMap.zero_apply, map_zero]
        rw [h1, h2, add_zero]
      let z' := Polynomial.aeval σ.toLinearMap (p ^ (e - 1 - k)) z.1
      have hz'_0 : ∀ y ∈ U₁ ⊔ U₂, B y z' = 0 ∧ B z' y = 0 := fun y hy => by
        refine ⟨?_, ?_⟩
        · rw [show z' = Polynomial.aeval σ.toLinearMap (p ^ (e - 1 - k)) z.1 from rfl,
            bilin_aeval_right hσ]
          exact hz0_left _ (aeval_mem_of_inv σ.symm.toLinearMap (sigma_symm_mem_of_inv σ hU12_inv) _ y hy)
        · rw [show z' = Polynomial.aeval σ.toLinearMap (p ^ (e - 1 - k)) z.1 from rfl,
            bilin_aeval_left hσ]
          exact hz0 _ (aeval_mem_of_inv σ.symm.toLinearMap (sigma_symm_mem_of_inv σ hU12_inv) _ y hy)
      by_cases hmin : k₁ ≤ k₂
      · have hk_eq : k = k₁ := min_eq_left hmin
        have hs₁_ndvd : ¬ (p ∣ s₁) := by
          rcases hk₁ with rfl | ⟨_, hnd⟩
          · omega
          · exact hnd
        have hcop : IsCoprime s₁ (p ^ e) := ((hp_irr.coprime_iff_not_dvd.mpr hs₁_ndvd).symm).pow_right
        obtain ⟨a, b, hab⟩ := hcop
        have ha_z' : Polynomial.aeval σ.toLinearMap a z' =
            Polynomial.aeval σ.toLinearMap (p ^ (e - 1)) v +
            Polynomial.aeval σ.toLinearMap (a * p ^ (k₂ - k₁) * s₂)
              (Polynomial.aeval σ.toLinearMap (p ^ (e - 1)) w) := by
          simp only [z', ← hz_eq, map_add, hr₁_eq, hr₂_eq]
          congr 1
          · rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
            have hpoly : a * p ^ (e - 1 - k) * (p ^ k₁ * s₁) =
                p ^ (e - 1) - (b * p ^ (e - 1)) * p ^ e := by
              have h1 : a * s₁ = 1 - b * p ^ e := eq_sub_of_add_eq hab
              calc a * p ^ (e - 1 - k) * (p ^ k₁ * s₁)
                  = (p ^ (e - 1 - k) * p ^ k₁) * (a * s₁) := by ring
                _ = p ^ (e - 1) * (1 - b * p ^ e) := by
                    rw [← pow_add, show e - 1 - k + k₁ = e - 1 by omega, h1]
                _ = p ^ (e - 1) - (b * p ^ (e - 1)) * p ^ e := by ring
            rw [hpoly, map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply,
              hq_zero, LinearMap.zero_apply, map_zero, sub_zero]
          · rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul,
              ← Module.End.mul_apply, ← map_mul]
            have hpoly : a * p ^ (e - 1 - k) * (p ^ k₂ * s₂) =
                a * p ^ (k₂ - k₁) * s₂ * p ^ (e - 1) := by
              calc a * p ^ (e - 1 - k) * (p ^ k₂ * s₂)
                  = a * ((p ^ (e - 1 - k) * p ^ k₂) * s₂) := by ring
                _ = a * (p ^ ((k₂ - k₁) + (e - 1)) * s₂) := by
                    rw [← pow_add, show e - 1 - k + k₂ = (k₂ - k₁) + (e - 1) by omega]
                _ = a * p ^ (k₂ - k₁) * s₂ * p ^ (e - 1) := by rw [pow_add]; ring
            rw [hpoly]
        have hw_mem : w ∈ U₁ ⊔ U₂ := Submodule.mem_sup_right (by simpa [U₂] using hcyc₂.2.1 1)
        have h0 : B w (Polynomial.aeval σ.toLinearMap a z') = 0 := by
          rw [bilin_aeval_right hσ]
          exact (hz'_0 _ (aeval_mem_of_inv σ.symm.toLinearMap (sigma_symm_mem_of_inv σ hU12_inv) a w hw_mem)).1
        have hterm2 : B w (Polynomial.aeval σ.toLinearMap (a * p ^ (k₂ - k₁) * s₂)
            (Polynomial.aeval σ.toLinearMap (p ^ (e - 1)) w)) = 0 := by
          rw [bilin_aeval_right hσ, haeval_symm_as_poly]
          exact hB2_vanish w _
        rw [ha_z', map_add, hterm2, add_zero] at h0
        exact hBwv h0
      · have hk_eq : k = k₂ := min_eq_right (by omega)
        have hs₂_ndvd : ¬ (p ∣ s₂) := by
          rcases hk₂ with rfl | ⟨_, hnd⟩
          · omega
          · exact hnd
        have hcop : IsCoprime s₂ (p ^ e) := ((hp_irr.coprime_iff_not_dvd.mpr hs₂_ndvd).symm).pow_right
        obtain ⟨a, b, hab⟩ := hcop
        have ha_z' : Polynomial.aeval σ.toLinearMap a z' =
            Polynomial.aeval σ.toLinearMap (a * p ^ (k₁ - k₂) * s₁)
              (Polynomial.aeval σ.toLinearMap (p ^ (e - 1)) v) +
            Polynomial.aeval σ.toLinearMap (p ^ (e - 1)) w := by
          simp only [z', ← hz_eq, map_add, hr₁_eq, hr₂_eq]
          congr 1
          · rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul,
              ← Module.End.mul_apply, ← map_mul]
            have hpoly : a * p ^ (e - 1 - k) * (p ^ k₁ * s₁) =
                a * p ^ (k₁ - k₂) * s₁ * p ^ (e - 1) := by
              calc a * p ^ (e - 1 - k) * (p ^ k₁ * s₁)
                  = a * ((p ^ (e - 1 - k) * p ^ k₁) * s₁) := by ring
                _ = a * (p ^ ((k₁ - k₂) + (e - 1)) * s₁) := by
                    rw [← pow_add, show e - 1 - k + k₁ = (k₁ - k₂) + (e - 1) by omega]
                _ = a * p ^ (k₁ - k₂) * s₁ * p ^ (e - 1) := by rw [pow_add]; ring
            rw [hpoly]
          · rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
            have hpoly : a * p ^ (e - 1 - k) * (p ^ k₂ * s₂) =
                p ^ (e - 1) - (b * p ^ (e - 1)) * p ^ e := by
              have h1 : a * s₂ = 1 - b * p ^ e := eq_sub_of_add_eq hab
              calc a * p ^ (e - 1 - k) * (p ^ k₂ * s₂)
                  = (p ^ (e - 1 - k) * p ^ k₂) * (a * s₂) := by ring
                _ = p ^ (e - 1) * (1 - b * p ^ e) := by
                    rw [← pow_add, show e - 1 - k + k₂ = e - 1 by omega, h1]
                _ = p ^ (e - 1) - (b * p ^ (e - 1)) * p ^ e := by ring
            rw [hpoly, map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply,
              hq_zero, LinearMap.zero_apply, map_zero, sub_zero]
        let d := (p ^ (e - 1)).natDegree
        let yv : V := (σ.toLinearMap ^ d) v
        have hyv_mem : yv ∈ U₁ ⊔ U₂ := Submodule.mem_sup_left (by simpa [U₁, yv] using hcyc₁.2.1 (X ^ d))
        have h0 : B (Polynomial.aeval σ.toLinearMap a z') yv = 0 := by
          rw [bilin_aeval_left hσ]
          exact (hz'_0 _ (aeval_mem_of_inv σ.symm.toLinearMap (sigma_symm_mem_of_inv σ hU12_inv) a yv hyv_mem)).2
        have hterm1 : B (Polynomial.aeval σ.toLinearMap (a * p ^ (k₁ - k₂) * s₁)
            (Polynomial.aeval σ.toLinearMap (p ^ (e - 1)) v)) yv = 0 := by
          rw [← hσ yv]
          have hσ_mul : σ (Polynomial.aeval σ.toLinearMap (a * p ^ (k₁ - k₂) * s₁)
              (Polynomial.aeval σ.toLinearMap (p ^ (e - 1)) v)) =
              Polynomial.aeval σ.toLinearMap (X * (a * p ^ (k₁ - k₂) * s₁))
                (Polynomial.aeval σ.toLinearMap (p ^ (e - 1)) v) := by
            conv_rhs => rw [map_mul, Polynomial.aeval_X]
            rfl
          rw [hσ_mul, bilin_aeval_right hσ, haeval_symm_as_poly]
          have hyv_poly : yv = Polynomial.aeval σ.toLinearMap (X ^ d : F[X]) v := by
            simp [yv]
          rw [hyv_poly, ← Module.End.mul_apply, ← map_mul]
          exact hB2_vanish v _
        rw [ha_z', map_add, LinearMap.add_apply, hterm1, zero_add] at h0
        apply hBwv
        rw [bilin_aeval_right hσ, aeval_symm_eq_recip σ hpe1_0, hpe1_rec]
        simp only [LinearMap.smul_apply, Module.End.mul_apply, map_smul, LinearMap.smul_apply,
          smul_eq_mul]
        have hshift : B ((σ.symm.toLinearMap ^ d) (Polynomial.aeval σ.toLinearMap (p ^ (e - 1)) w)) v =
            B (Polynomial.aeval σ.toLinearMap (p ^ (e - 1)) w) yv := by
          have h1 := bilin_pow_shift hσ 0 0 d
            ((σ.symm.toLinearMap ^ d) (Polynomial.aeval σ.toLinearMap (p ^ (e - 1)) w)) v
          simp only [zero_add, pow_zero, Module.End.one_apply] at h1
          rw [← h1]
          have hinv : (σ.toLinearMap ^ d) * (σ.symm.toLinearMap ^ d) = 1 := by
            have hs : σ.toLinearMap * σ.symm.toLinearMap = 1 := by ext z; simp
            clear h1
            induction d with
            | zero => simp
            | succ k ihk =>
              calc (σ.toLinearMap ^ (k + 1)) * (σ.symm.toLinearMap ^ (k + 1))
                  = (σ.toLinearMap ^ k) * (σ.toLinearMap * σ.symm.toLinearMap) * (σ.symm.toLinearMap ^ k) := by
                    rw [pow_succ, pow_succ']; simp [mul_assoc]
                _ = (σ.toLinearMap ^ k) * (σ.symm.toLinearMap ^ k) := by rw [hs, mul_one]
                _ = 1 := ihk
          have h2 : (σ.toLinearMap ^ d) ((σ.symm.toLinearMap ^ d)
              (Polynomial.aeval σ.toLinearMap (p ^ (e - 1)) w)) =
              Polynomial.aeval σ.toLinearMap (p ^ (e - 1)) w := by
            simpa [Module.End.mul_apply] using
              LinearMap.congr_fun hinv (Polynomial.aeval σ.toLinearMap (p ^ (e - 1)) w)
          rw [h2]
        rw [hshift, h0, mul_zero]
    have hU12_cong : BilinCongToFlip (B.restrict (U₁ ⊔ U₂)) :=
      bilinCongToFlip_caseB2_block hσ hp_irr hp_mon hp0 hprec he_pos hq_zero
        hv_top hw_top hBwv (U₁ := U₁) (U₂ := U₂) rfl rfl hdisj
    obtain ⟨W, hcompl, hortho, hWnd⟩ := ortho_split_of_sigma_inv hσ hnd hU12_inv hU12_nd
    have hU12_pos : 0 < Module.finrank F ↥(U₁ ⊔ U₂) := by
      apply finrank_pos_of_ne_bot
      intro hbot
      have hvU₁ : v ∈ U₁ := by simpa [U₁] using hcyc₁.2.1 1
      have hv0 : v = 0 := by
        have : v ∈ U₁ ⊔ U₂ := Submodule.mem_sup_left hvU₁
        rwa [hbot, Submodule.mem_bot] at this
      exact hv_top (by rw [hv0, map_zero])
    exact ⟨U₁ ⊔ U₂, W, hcompl, hortho, hU12_cong, hWnd, hU12_pos⟩

/-- Non-self-reciprocal primary pair splitting (Case A): when `minpoly F σ = p^e * (recip p)^e`
with `recip p ≠ p`, splits off a nontrivial orthogonal summand `U` with `BilinCongToFlip (B.restrict U)`. -/
private lemma caseA_primary_split {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {B : LinearMap.BilinForm F V} {σ : V ≃ₗ[F] V}
    (hσ : ∀ x y : V, B x (σ y) = B y x) (hnd : leftRad B = ⊥)
    {p : F[X]} (hp_irr : Irreducible p) (hp_mon : p.Monic) (hp0 : p.coeff 0 ≠ 0)
    (hcop_pp' : IsCoprime p (recip p)) {e : ℕ} (he_pos : 0 < e)
    (hμ_eq : minpoly F σ.toLinearMap = p ^ e * (recip p) ^ e)
    (hμ_ann : Polynomial.aeval σ.toLinearMap (p ^ e * (recip p) ^ e) = 0) :
    ∃ U W : Submodule F V,
      IsCompl U W ∧
      (∀ u ∈ U, ∀ w ∈ W, B u w = 0 ∧ B w u = 0) ∧
      BilinCongToFlip (B.restrict U) ∧
      leftRad (B.restrict W) = ⊥ ∧
      0 < Module.finrank F U := by
  let p' : F[X] := recip p
  have hp_pos : 0 < p.natDegree := poly_pos_deg_of_irred hp_irr
  have hp'_irr : Irreducible p' := recip_irreducible hp_irr hp_mon hp0
  have hp'_mon : p'.Monic := recip_monic hp0
  have hp'0 : p'.coeff 0 ≠ 0 := by rw [recip_coeff_zero hp_mon]; exact inv_ne_zero hp0
  have hpe_mon : (p ^ e).Monic := hp_mon.pow e
  have hpe0 : (p ^ e).coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero]
    exact pow_ne_zero e hp0
  have hp'e_mon : (p' ^ e).Monic := hp'_mon.pow e
  have hp'e0 : (p' ^ e).coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero]
    exact pow_ne_zero e hp'0
  have hB_right_nd : ∀ y : V, (∀ x : V, B x y = 0) → y = 0 := by
    intro y hy
    have hyL : σ.symm y ∈ leftRad B := by
      rw [mem_leftRad_iff]; intro x
      rw [← hσ x (σ.symm y), LinearEquiv.apply_symm_apply]
      exact hy x
    rw [hnd] at hyL
    exact σ.symm.injective (by simpa using hyL)
  let Vp := LinearMap.ker (Polynomial.aeval σ.toLinearMap (p ^ e))
  let Vp' := LinearMap.ker (Polynomial.aeval σ.toLinearMap (p' ^ e))
  have hVp_compl : IsCompl Vp Vp' :=
    ker_aeval_isCompl σ.toLinearMap (hcop_pp'.pow_left.pow_right) hμ_ann
  have hVp_iso : ∀ x ∈ Vp, ∀ y ∈ Vp, B x y = 0 := fun x hx y hy =>
    (ker_aeval_ortho hσ hpe_mon hpe_mon hpe0 hpe0
      (by rw [recip_pow]; exact hcop_pp'.pow_left.pow_right)
      (LinearMap.mem_ker.mp hx) (LinearMap.mem_ker.mp hy)).1
  have hVp'_iso : ∀ x ∈ Vp', ∀ y ∈ Vp', B x y = 0 := fun x hx y hy =>
    (ker_aeval_ortho hσ hp'e_mon hp'e_mon hp'e0 hp'e0
      (by rw [recip_pow, recip_recip hp_mon hp0]; exact hcop_pp'.symm.pow_left.pow_right)
      (LinearMap.mem_ker.mp hx) (LinearMap.mem_ker.mp hy)).1
  have hex_v : ∃ v ∈ Vp, Polynomial.aeval σ.toLinearMap (p ^ (e - 1)) v ≠ 0 := by
    by_contra hall
    push Not at hall
    have hann : Polynomial.aeval σ.toLinearMap (p ^ (e - 1) * p' ^ e) = 0 := by
      ext x
      have hx : x ∈ Vp ⊔ Vp' := by rw [hVp_compl.sup_eq_top]; trivial
      obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
      rw [map_add, LinearMap.zero_apply]
      have hx₂0 : Polynomial.aeval σ.toLinearMap (p ^ (e - 1) * p' ^ e) x₂ = 0 := by
        rw [map_mul, Module.End.mul_apply, LinearMap.mem_ker.mp hx₂, map_zero]
      have hx₁0 : Polynomial.aeval σ.toLinearMap (p ^ (e - 1) * p' ^ e) x₁ = 0 := by
        rw [mul_comm, map_mul, Module.End.mul_apply, hall x₁ hx₁, map_zero]
      rw [hx₁0, hx₂0, add_zero]
    have hdvd := minpoly.dvd F σ.toLinearMap hann
    have hle := Polynomial.natDegree_le_of_dvd hdvd ((hp_mon.pow (e - 1)).mul hp'e_mon).ne_zero
    rw [hμ_eq, Polynomial.natDegree_mul hpe_mon.ne_zero hp'e_mon.ne_zero,
      Polynomial.natDegree_mul (hp_mon.pow (e - 1)).ne_zero hp'e_mon.ne_zero,
      Polynomial.natDegree_pow, Polynomial.natDegree_pow, Polynomial.natDegree_pow] at hle
    have : (e - 1) * p.natDegree < e * p.natDegree :=
      Nat.mul_lt_mul_of_pos_right (by omega) hp_pos
    omega
  obtain ⟨v, hv_Vp, hv_top⟩ := hex_v
  have hv_top_Vp : Polynomial.aeval σ.toLinearMap (p ^ (e - 1)) v ∈ Vp := by
    rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← map_mul, mul_comm (p ^ e),
      map_mul, Module.End.mul_apply, LinearMap.mem_ker.mp hv_Vp, map_zero]
  have hex_w : ∃ w ∈ Vp', B w (Polynomial.aeval σ.toLinearMap (p ^ (e - 1)) v) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv_top
    apply hB_right_nd
    intro x
    have hx : x ∈ Vp ⊔ Vp' := by rw [hVp_compl.sup_eq_top]; trivial
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, LinearMap.add_apply, hVp_iso x₁ hx₁ _ hv_top_Vp, hall x₂ hx₂, zero_add]
  obtain ⟨w, hw_Vp', hBwv⟩ := hex_w
  let q : F[X] := p ^ e
  let m : ℕ := q.natDegree
  let U₁ : Submodule F V := Submodule.span F (Set.range fun i : Fin m => (σ.toLinearMap ^ i.1) v)
  let U₂ : Submodule F V := Submodule.span F (Set.range fun i : Fin m => (σ.toLinearMap ^ i.1) w)
  have hcyc₁ := cyclic_module_pe σ hp_irr hp_mon he_pos (LinearMap.mem_ker.mp hv_Vp) hv_top
  obtain ⟨hm_pos, haeval_U₁, hU₁_inv, ⟨bv, _, hstep, hlast⟩, _, hunis₁, _⟩ := hcyc₁
  have hU₁_Vp : U₁ ≤ Vp := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change (σ.toLinearMap ^ i.1) v ∈ Vp
    rw [LinearMap.mem_ker, ← Polynomial.aeval_X_pow (R := F) σ.toLinearMap,
      ← Module.End.mul_apply, ← map_mul, mul_comm (p ^ e), map_mul, Module.End.mul_apply,
      LinearMap.mem_ker.mp hv_Vp, map_zero]
  have hm'_eq : (p' ^ e).natDegree = m := by
    change (p' ^ e).natDegree = (p ^ e).natDegree
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow, recip_natDegree hp0]
  have hw_top' : Polynomial.aeval σ.toLinearMap (p' ^ (e - 1)) w ≠ 0 := by
    intro hw0
    apply hBwv
    have hpe1_0 : (p ^ (e - 1)).coeff 0 ≠ 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero]
      exact pow_ne_zero _ hp0
    rw [bilin_aeval_right hσ, aeval_symm_eq_recip σ hpe1_0, recip_pow]
    have hw0' : Polynomial.aeval σ.toLinearMap (recip p ^ (e - 1)) w = 0 := hw0
    simp only [LinearMap.smul_apply, Module.End.mul_apply, hw0', map_zero, smul_zero,
      LinearMap.zero_apply]
  have hcyc₂ := cyclic_module_pe σ hp'_irr hp'_mon he_pos (LinearMap.mem_ker.mp hw_Vp') hw_top'
  have hU₂_eq' : U₂ = Submodule.span F (Set.range fun i : Fin (p' ^ e).natDegree => (σ.toLinearMap ^ i.1) w) := by
    apply congrArg (Submodule.span F)
    ext x
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨⟨i.1, hm'_eq.symm ▸ i.2⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨⟨i.1, hm'_eq ▸ i.2⟩, rfl⟩
  have hU₂_inv : ∀ u ∈ U₂, σ u ∈ U₂ := by rw [hU₂_eq']; exact hcyc₂.2.2.1
  have hU₂_dim : Module.finrank F U₂ = m := by
    rw [hU₂_eq']
    obtain ⟨bw₀, _, _, _⟩ := hcyc₂.2.2.2.1
    rw [Module.finrank_eq_card_basis bw₀, Fintype.card_fin, hm'_eq]
  have hU₁_dim : Module.finrank F U₁ = m := by
    rw [Module.finrank_eq_card_basis bv, Fintype.card_fin]
  have hU₂_Vp' : U₂ ≤ Vp' := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change (σ.toLinearMap ^ i.1) w ∈ Vp'
    rw [LinearMap.mem_ker, ← Polynomial.aeval_X_pow (R := F) σ.toLinearMap,
      ← Module.End.mul_apply, ← map_mul, mul_comm (p' ^ e), map_mul, Module.End.mul_apply,
      LinearMap.mem_ker.mp hw_Vp', map_zero]
  have hU12_disj : Disjoint U₁ U₂ := hVp_compl.disjoint.mono hU₁_Vp hU₂_Vp'
  have hU12_inv : ∀ z ∈ U₁ ⊔ U₂, σ z ∈ U₁ ⊔ U₂ := by
    intro z hz
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add]; exact Submodule.add_mem_sup (hU₁_inv u₁ hu₁) (hU₂_inv u₂ hu₂)
  let pairU : U₂ →ₗ[F] Module.Dual F U₁ :=
    { toFun := fun u₂ =>
        { toFun := fun u₁ => B u₂.1 u₁.1
          map_add' := fun _ _ => by simp
          map_smul' := fun _ _ => by simp }
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  have hpairU_ann : ∀ u₁ : U₁, (∀ u₂ : U₂, B u₂.1 u₁.1 = 0) → u₁ = 0 := by
    intro u₁ hu₁
    by_contra hu₁_ne
    have hne : u₁.1 ≠ 0 := fun h0 => hu₁_ne (Subtype.ext h0)
    obtain ⟨t, ht⟩ := hunis₁ u₁.1 u₁.2 hne
    have hw_U₂ : w ∈ U₂ := by rw [hU₂_eq']; simpa using hcyc₂.2.1 1
    have hmem : Polynomial.aeval σ.symm.toLinearMap t w ∈ U₂ :=
      aeval_mem_of_inv σ.symm.toLinearMap (sigma_symm_mem_of_inv σ hU₂_inv) t w hw_U₂
    have h0 : B w (Polynomial.aeval σ.toLinearMap (p ^ (e - 1)) v) = 0 := by
      rw [← ht, bilin_aeval_right hσ]
      exact hu₁ ⟨_, hmem⟩
    exact hBwv h0
  have hpairU_surj : Function.Surjective pairU := by
    let pairU' : U₁ →ₗ[F] Module.Dual F U₂ :=
      { toFun := fun u₁ =>
          { toFun := fun u₂ => B u₂.1 u₁.1
            map_add' := fun _ _ => by simp
            map_smul' := fun _ _ => by simp }
        map_add' := fun _ _ => by ext; simp
        map_smul' := fun _ _ => by ext; simp }
    have hpairU'_inj : Function.Injective pairU' := by
      rw [injective_iff_map_eq_zero]
      intro u₁ hu₁
      exact hpairU_ann u₁ fun u₂ => LinearMap.congr_fun hu₁ u₂
    have hpairU'_bij : Function.Bijective pairU' := by
      refine ⟨hpairU'_inj, ?_⟩
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj hpairU'_inj, Subspace.dual_finrank_eq, hU₁_dim, hU₂_dim]
    have hpairU_inj : Function.Injective pairU := by
      rw [injective_iff_map_eq_zero]
      intro u₂ hu₂
      by_contra hu₂_ne
      obtain ⟨φ, hφ⟩ := exists_dual_eq_one F hu₂_ne
      obtain ⟨u₁, hu₁⟩ := hpairU'_bij.2 φ
      have h1 : B u₂.1 u₁.1 = φ u₂ := LinearMap.congr_fun hu₁ u₂
      have h2 : B u₂.1 u₁.1 = 0 := LinearMap.congr_fun hu₂ u₁
      rw [h2, hφ] at h1
      exact zero_ne_one h1
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hpairU_inj, Subspace.dual_finrank_eq, hU₁_dim, hU₂_dim]
  have hpairU_inj : Function.Injective pairU := by
    rw [← LinearMap.ker_eq_bot]
    have h1 := LinearMap.finrank_range_add_finrank_ker pairU
    rw [LinearMap.range_eq_top.mpr hpairU_surj, finrank_top F (Module.Dual F U₁),
      Subspace.dual_finrank_eq, hU₁_dim, hU₂_dim] at h1
    exact Submodule.finrank_eq_zero.mp (by omega)
  let ePair : U₂ ≃ₗ[F] Module.Dual F U₁ := LinearEquiv.ofBijective pairU ⟨hpairU_inj, hpairU_surj⟩
  let bw : Module.Basis (Fin m) F U₂ := bv.dualBasis.map ePair.symm
  have hdual : ∀ i j : Fin m, B (bw i : V) (bv j : V) = if i = j then 1 else 0 := fun i j => by
    have h1 : pairU (bw i) = bv.dualBasis i := by
      change ePair (ePair.symm (bv.dualBasis i)) = bv.dualBasis i
      exact ePair.apply_symm_apply _
    have h2 := LinearMap.congr_fun h1 (bv j)
    simpa [pairU, Module.Basis.dualBasis_apply_self, Finsupp.single_apply, eq_comm] using h2
  have hU12_nd : leftRad (B.restrict (U₁ ⊔ U₂)) = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    have hz0 : ∀ y ∈ U₁ ⊔ U₂, B z.1 y = 0 := fun y hy => mem_leftRad_iff.mp hz ⟨y, hy⟩
    obtain ⟨u₁, hu₁, u₂, hu₂, hz_eq⟩ := Submodule.mem_sup.mp z.2
    have hu₂_zero : u₂ = 0 := by
      have h0 : pairU ⟨u₂, hu₂⟩ = 0 := by
        ext x
        have h1 := hz0 x.1 (Submodule.mem_sup_left x.2)
        rw [← hz_eq, map_add, LinearMap.add_apply, hVp_iso u₁ (hU₁_Vp hu₁) x.1 (hU₁_Vp x.2),
          zero_add] at h1
        exact h1
      exact congrArg Subtype.val (hpairU_inj (h0.trans (map_zero pairU).symm))
    have hu₁_zero : u₁ = 0 := by
      have h0 : ∀ w₂ : U₂, B w₂.1 u₁ = 0 := fun w₂ => by
        have h1 := hz0 (σ w₂.1) (Submodule.mem_sup_right (hU₂_inv w₂.1 w₂.2))
        rw [← hz_eq, hu₂_zero, add_zero, hσ] at h1
        exact h1
      exact congrArg Subtype.val (hpairU_ann ⟨u₁, hu₁⟩ h0)
    rw [Submodule.mem_bot]
    exact Subtype.ext (by change z.1 = 0; rw [← hz_eq, hu₁_zero, hu₂_zero, add_zero])
  let U12 := U₁ ⊔ U₂
  let U₁' : Submodule F U12 := U₁.comap U12.subtype
  let U₂' : Submodule F U12 := U₂.comap U12.subtype
  have hcompl' : IsCompl U₁' U₂' := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx₁ hx₂
      exact Subtype.ext (Submodule.disjoint_def.mp hU12_disj x.1 hx₁ hx₂)
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp x.2
      have hx : x = ⟨a, Submodule.mem_sup_left ha⟩ + ⟨b, Submodule.mem_sup_right hb⟩ :=
        Subtype.ext hab.symm
      rw [hx]
      exact Submodule.add_mem_sup ha hb
  let eU₁ : U₁ ≃ₗ[F] U₁' :=
    { toFun := fun u => ⟨⟨u.1, Submodule.mem_sup_left u.2⟩, u.2⟩
      invFun := fun u => ⟨u.1.1, u.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eU₂ : U₂ ≃ₗ[F] U₂' :=
    { toFun := fun u => ⟨⟨u.1, Submodule.mem_sup_right u.2⟩, u.2⟩
      invFun := fun u => ⟨u.1.1, u.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let σ12 : U12 ≃ₗ[F] U12 :=
    { toFun := fun z => ⟨σ z.1, hU12_inv z.1 z.2⟩
      invFun := fun z => ⟨σ.symm z.1, sigma_symm_mem_of_inv σ hU12_inv z.1 z.2⟩
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp
      left_inv := fun _ => by ext; simp
      right_inv := fun _ => by ext; simp }
  have hU12_cong : BilinCongToFlip (B.restrict U12) := by
    refine bilinCongToFlip_companion_pair hm_pos (σ := σ12) (fun x y => hσ x.1 y.1)
      q U₁' U₂' hcompl'
      (fun x hx y hy => hVp_iso x.1 (hU₁_Vp hx) y.1 (hU₁_Vp hy))
      (fun x hx y hy => hVp'_iso x.1 (hU₂_Vp' hx) y.1 (hU₂_Vp' hy))
      (bv.map eU₁) (bw.map eU₂)
      (fun i j => hdual i j)
      (fun i hi => Subtype.ext (hstep i hi))
      (Subtype.ext ?_)
    simp only [σ12, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Module.Basis.map_apply,
      eU₁, Submodule.coe_neg, Submodule.coe_sum, SetLike.val_smul]
    exact hlast
  obtain ⟨W, hcompl, hortho, hWnd⟩ := ortho_split_of_sigma_inv hσ hnd hU12_inv hU12_nd
  have hU12_pos : 0 < Module.finrank F U12 := by
    apply finrank_pos_of_ne_bot
    intro hbot
    have hvU₁ : v ∈ U₁ := by simpa [U₁] using haeval_U₁ 1
    have hv0 : v = 0 := by
      have : v ∈ U12 := Submodule.mem_sup_left hvU₁
      rwa [hbot, Submodule.mem_bot] at this
    exact hv_top (by rw [hv0, map_zero])
  exact ⟨U12, W, hcompl, hortho, hU12_cong, hWnd, hU12_pos⟩

/-- Main theorem for nondegenerate bilinear forms: every nondegenerate `B` on finite-dimensional `V`
satisfies `BilinCongToFlip B`. -/
private lemma bilinCongToFlip_of_nondeg :
    ∀ (n : ℕ) {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (B : LinearMap.BilinForm F V),
      Module.finrank F V = n → leftRad B = ⊥ → BilinCongToFlip B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ B hn hnd
    by_cases hn0 : n = 0
    · have htop : (⊤ : Submodule F V) = ⊥ := Submodule.finrank_eq_zero.mp (by rw [finrank_top, hn, hn0])
      refine ⟨LinearEquiv.refl F V, fun x y => ?_⟩
      have hx : x = 0 := (Submodule.mem_bot F).mp (htop ▸ Submodule.mem_top)
      have hy : y = 0 := (Submodule.mem_bot F).mp (htop ▸ Submodule.mem_top)
      rw [hx, hy]; rfl
    have hV_nontriv : Nontrivial V := Module.nontrivial_of_finrank_pos (R := F) (by omega)
    obtain ⟨σ, hσ⟩ := exists_asymmetry B hnd
    have hB_right_nd : ∀ y : V, (∀ x : V, B x y = 0) → y = 0 := by
      intro y hy
      have hyL : σ.symm y ∈ leftRad B := by
        rw [mem_leftRad_iff]; intro x
        rw [← hσ x (σ.symm y), LinearEquiv.apply_symm_apply]
        exact hy x
      rw [hnd] at hyL
      exact σ.symm.injective (by simpa using hyL)
    let μ : F[X] := minpoly F σ.toLinearMap
    have hμ_def : minpoly F σ.toLinearMap = μ := rfl
    have hint : IsIntegral F σ.toLinearMap := Algebra.IsIntegral.isIntegral _
    have hμ_mon : μ.Monic := minpoly.monic hint
    have hμ_ann : Polynomial.aeval σ.toLinearMap μ = 0 := minpoly.aeval F σ.toLinearMap
    have hμ_pos : 0 < μ.natDegree := minpoly.natDegree_pos hint
    have hμ0 : μ.coeff 0 ≠ 0 := by
      intro h0
      have hdiv : X * μ.divX = μ := by
        have := Polynomial.X_mul_divX_add μ
        rw [h0, map_zero, add_zero] at this
        exact this
      have hdiv_ne : μ.divX ≠ 0 := fun h => hμ_mon.ne_zero (by rw [← hdiv, h, mul_zero])
      have hdiv_lt : μ.divX.natDegree < μ.natDegree := by
        have := Polynomial.natDegree_mul (Polynomial.X_ne_zero (R := F)) hdiv_ne
        rw [hdiv, Polynomial.natDegree_X] at this; omega
      have hdiv_ann : Polynomial.aeval σ.toLinearMap μ.divX = 0 := by
        ext v
        apply σ.injective
        have h1 := LinearMap.congr_fun (congrArg (Polynomial.aeval σ.toLinearMap) hdiv) v
        simp only [map_mul, Polynomial.aeval_X, Module.End.mul_apply, hμ_ann,
          LinearMap.zero_apply] at h1
        simpa using h1
      have hdvd := minpoly.dvd F σ.toLinearMap hdiv_ann
      have hle := Polynomial.natDegree_le_of_dvd hdvd hdiv_ne
      rw [hμ_def] at hle
      omega
    have hμ_rec : recip μ = μ := by
      have hsymm_ann : Polynomial.aeval σ.symm.toLinearMap μ = 0 := by
        ext y
        apply hB_right_nd
        intro x
        rw [← bilin_aeval_left hσ, hμ_ann, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
      rw [aeval_symm_eq_recip σ hμ0] at hsymm_ann
      have hrec_ann : Polynomial.aeval σ.toLinearMap (recip μ) = 0 := by
        ext y
        have h1 := LinearMap.congr_fun hsymm_ann y
        simp only [LinearMap.smul_apply, Module.End.mul_apply, LinearMap.zero_apply,
          smul_eq_zero] at h1
        have h2 : (σ.symm.toLinearMap ^ μ.natDegree) (Polynomial.aeval σ.toLinearMap (recip μ) y) = 0 :=
          h1.resolve_left hμ0
        have hinj : Function.Injective (σ.symm.toLinearMap ^ μ.natDegree) := by
          clear h1 h2
          induction μ.natDegree with
          | zero => exact Function.injective_id
          | succ k ihk =>
            rw [pow_succ']
            exact σ.symm.injective.comp ihk
        exact hinj (by simpa using h2)
      have hdvd : μ ∣ recip μ := minpoly.dvd F σ.toLinearMap hrec_ann
      obtain ⟨c, hc⟩ := hdvd
      have hrec_mon : (recip μ).Monic := recip_monic hμ0
      have hc_ne : c ≠ 0 := right_ne_zero_of_mul (hc ▸ hrec_mon.ne_zero)
      have hc_deg : c.natDegree = 0 := by
        have hdeg := Polynomial.natDegree_mul hμ_mon.ne_zero hc_ne
        rw [← hc, recip_natDegree hμ0] at hdeg; omega
      have hc_lc : c.leadingCoeff = 1 := by
        have := hrec_mon.leadingCoeff
        rw [hc, Polynomial.leadingCoeff_mul, hμ_mon.leadingCoeff, one_mul] at this
        exact this
      have hc_one : c = 1 := Polynomial.eq_one_of_monic_natDegree_zero hc_lc hc_deg
      rw [hc, hc_one, mul_one]
    obtain ⟨p, h, e, hp_irr, hp_mon, hp0, he_pos, hh_mon, hh0, hμ_eq, hp_ndvd_h⟩ :=
      exists_irred_factor_mult hμ_mon hμ_pos hμ0
    have hpe_mon : (p ^ e).Monic := hp_mon.pow e
    have hpe0 : (p ^ e).coeff 0 ≠ 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero]
      exact pow_ne_zero e hp0
    have hp_pos : 0 < p.natDegree := poly_pos_deg_of_irred hp_irr
    have hsplit_fg : ∀ {f g : F[X]}, f.Monic → g.Monic → f.coeff 0 ≠ 0 → g.coeff 0 ≠ 0 →
        0 < f.natDegree → 0 < g.natDegree → μ = f * g →
        IsCoprime f g → IsCoprime f (recip g) → BilinCongToFlip B := by
      intro f g hf_mon hg_mon hf0 hg0 hf_pos hg_pos hfg_eq hcop hcop_rec
      let Vf := LinearMap.ker (Polynomial.aeval σ.toLinearMap f)
      let Vg := LinearMap.ker (Polynomial.aeval σ.toLinearMap g)
      have hcompl : IsCompl Vf Vg := ker_aeval_isCompl σ.toLinearMap hcop (hfg_eq ▸ hμ_ann)
      have hortho : ∀ x ∈ Vf, ∀ y ∈ Vg, B x y = 0 ∧ B y x = 0 := fun x hx y hy =>
        ker_aeval_ortho hσ hf_mon hg_mon hf0 hg0 hcop_rec
          (LinearMap.mem_ker.mp hx) (LinearMap.mem_ker.mp hy)
      have ⟨hVf_nd, hVg_nd⟩ := leftRad_restrict_eq_bot_of_ortho hnd hcompl hortho
      have hVf_ne : Vf ≠ ⊥ := by
        intro hbot
        have hVg_top : Vg = ⊤ := by rw [← hcompl.sup_eq_top, hbot, bot_sup_eq]
        have hg_ann : Polynomial.aeval σ.toLinearMap g = 0 := by
          ext v
          have hv : v ∈ Vg := by rw [hVg_top]; trivial
          exact LinearMap.mem_ker.mp hv
        have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd F σ.toLinearMap hg_ann) hg_mon.ne_zero
        have hμdeg : μ.natDegree = f.natDegree + g.natDegree := by
          rw [hfg_eq, Polynomial.natDegree_mul hf_mon.ne_zero hg_mon.ne_zero]
        rw [hμ_def] at hle
        omega
      have hVg_ne : Vg ≠ ⊥ := by
        intro hbot
        have hVf_top : Vf = ⊤ := by rw [← hcompl.sup_eq_top, hbot, sup_bot_eq]
        have hf_ann : Polynomial.aeval σ.toLinearMap f = 0 := by
          ext v
          have hv : v ∈ Vf := by rw [hVf_top]; trivial
          exact LinearMap.mem_ker.mp hv
        have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd F σ.toLinearMap hf_ann) hf_mon.ne_zero
        have hμdeg : μ.natDegree = f.natDegree + g.natDegree := by
          rw [hfg_eq, Polynomial.natDegree_mul hf_mon.ne_zero hg_mon.ne_zero]
        rw [hμ_def] at hle
        omega
      have hdim_sum : Module.finrank F Vf + Module.finrank F Vg = n := by
        rw [← hn]; exact Submodule.finrank_add_eq_of_isCompl hcompl
      have hVf_pos : 0 < Module.finrank F Vf := finrank_pos_of_ne_bot hVf_ne
      have hVg_pos : 0 < Module.finrank F Vg := finrank_pos_of_ne_bot hVg_ne
      exact bilinCongToFlip_of_ortho_split hcompl hortho
        (ih (Module.finrank F Vf) (by omega) (B.restrict Vf) rfl hVf_nd)
        (ih (Module.finrank F Vg) (by omega) (B.restrict Vg) rfl hVg_nd)
    by_cases hprec : recip p = p
    · by_cases hh_pos : 0 < h.natDegree
      · have hcop : IsCoprime (p ^ e) h := (hp_irr.coprime_iff_not_dvd.mpr hp_ndvd_h).pow_left
        have hp_ndvd_rh : ¬ (p ∣ recip h) := fun hdvd => by
          have := recip_dvd_recip hdvd
          rw [hprec, recip_recip hh_mon hh0] at this
          exact hp_ndvd_h this
        have hcop_rec : IsCoprime (p ^ e) (recip h) :=
          (hp_irr.coprime_iff_not_dvd.mpr hp_ndvd_rh).pow_left
        have hpe_pos : 0 < (p ^ e).natDegree := by
          rw [Polynomial.natDegree_pow]; exact Nat.mul_pos he_pos hp_pos
        exact hsplit_fg hpe_mon hh_mon hpe0 hh0 hpe_pos hh_pos hμ_eq hcop hcop_rec
      · have hh_one : h = 1 := Polynomial.eq_one_of_monic_natDegree_zero hh_mon (by omega)
        rw [hh_one, mul_one] at hμ_eq
        obtain ⟨U, W, hcompl, hortho, hU_cong, hWnd, hU_pos⟩ :=
          caseB_primary_split hσ hnd hp_irr hp_mon hp0 hprec he_pos hμ_eq (hμ_eq ▸ hμ_ann)
        have hW_lt : Module.finrank F W < n := by
          have := Submodule.finrank_add_eq_of_isCompl hcompl
          omega
        exact bilinCongToFlip_of_ortho_split hcompl hortho hU_cong
          (ih (Module.finrank F W) hW_lt (B.restrict W) rfl hWnd)
    · let p' : F[X] := recip p
      have hp'_irr : Irreducible p' := recip_irreducible hp_irr hp_mon hp0
      have hp'_mon : p'.Monic := recip_monic hp0
      have hp'0 : p'.coeff 0 ≠ 0 := by rw [recip_coeff_zero hp_mon]; exact inv_ne_zero hp0
      have hcop_pp' : IsCoprime p p' := by
        apply hp_irr.coprime_iff_not_dvd.mpr
        intro hdvd
        obtain ⟨c, hc⟩ := hdvd
        have hc_ne : c ≠ 0 := right_ne_zero_of_mul (hc ▸ hp'_mon.ne_zero)
        have hc_deg : c.natDegree = 0 := by
          have := Polynomial.natDegree_mul hp_mon.ne_zero hc_ne
          rw [← hc, recip_natDegree hp0] at this; omega
        have hc_lc : c.leadingCoeff = 1 := by
          have := hp'_mon.leadingCoeff
          rw [hc, Polynomial.leadingCoeff_mul, hp_mon.leadingCoeff, one_mul] at this
          exact this
        have hc_one : c = 1 := Polynomial.eq_one_of_monic_natDegree_zero hc_lc hc_deg
        rw [hc_one, mul_one] at hc
        exact hprec hc
      obtain ⟨e₂, h₂, hh₂_mon, hh_eq, hp'_ndvd_h₂⟩ :=
        extract_pow_factor hp'_irr hp'_mon h.natDegree h rfl hh_mon
      have hh₂0 : h₂.coeff 0 ≠ 0 := fun h0 =>
        hh0 (by rw [hh_eq, Polynomial.mul_coeff_zero, h0, mul_zero])
      have hp_ndvd_h₂ : ¬ (p ∣ h₂) := fun hdvd =>
        hp_ndvd_h (by rw [hh_eq]; exact dvd_mul_of_dvd_right hdvd _)
      have he₂_eq : e₂ = e := by
        have hrec_eq : p ^ e * (p' ^ e₂ * h₂) = p' ^ e * (p ^ e₂ * recip h₂) := by
          calc p ^ e * (p' ^ e₂ * h₂) = μ := by rw [hμ_eq, hh_eq]
            _ = recip μ := hμ_rec.symm
            _ = recip (p ^ e * (p' ^ e₂ * h₂)) := by rw [hμ_eq, hh_eq]
            _ = p' ^ e * (p ^ e₂ * recip h₂) := by
                rw [recip_mul, recip_mul, recip_pow, recip_pow, recip_recip hp_mon hp0]
        have hpe_dvd_rhs : p ^ e ∣ p ^ e₂ * recip h₂ := by
          have h1 : p ^ e ∣ p' ^ e * (p ^ e₂ * recip h₂) := ⟨p' ^ e₂ * h₂, hrec_eq.symm⟩
          exact (hcop_pp'.pow_left.pow_right).dvd_of_dvd_mul_left h1
        have hp_ndvd_rh₂ : ¬ (p ∣ recip h₂) := fun hdvd => by
          have := recip_dvd_recip hdvd
          rw [recip_recip hh₂_mon hh₂0] at this
          exact hp'_ndvd_h₂ this
        have hcop_pe_rh₂ : IsCoprime (p ^ e) (recip h₂) :=
          (hp_irr.coprime_iff_not_dvd.mpr hp_ndvd_rh₂).pow_left
        have hpe_dvd_pe₂ : p ^ e ∣ p ^ e₂ := hcop_pe_rh₂.dvd_of_dvd_mul_right hpe_dvd_rhs
        have hle1 : e ≤ e₂ := by
          have h := Polynomial.natDegree_le_of_dvd hpe_dvd_pe₂ (hp_mon.pow e₂).ne_zero
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow] at h
          exact Nat.le_of_mul_le_mul_right h hp_pos
        have hpe₂_dvd_lhs : p' ^ e₂ ∣ p' ^ e * recip h₂ := by
          have h1 : p' ^ e₂ ∣ p ^ e * (p' ^ e₂ * h₂) := ⟨p ^ e * h₂, by ring⟩
          rw [hrec_eq] at h1
          have h2 : p' ^ e₂ ∣ p ^ e₂ * (p' ^ e * recip h₂) := by
            convert h1 using 1; ring
          exact (hcop_pp'.symm.pow_left.pow_right).dvd_of_dvd_mul_left h2
        have hp'_ndvd_rh₂ : ¬ (p' ∣ recip h₂) := fun hdvd => by
          have := recip_dvd_recip hdvd
          rw [recip_recip hp_mon hp0, recip_recip hh₂_mon hh₂0] at this
          exact hp_ndvd_h₂ this
        have hcop_p'e₂_rh₂ : IsCoprime (p' ^ e₂) (recip h₂) :=
          (hp'_irr.coprime_iff_not_dvd.mpr hp'_ndvd_rh₂).pow_left
        have hp'e₂_dvd_p'e : p' ^ e₂ ∣ p' ^ e := hcop_p'e₂_rh₂.dvd_of_dvd_mul_right hpe₂_dvd_lhs
        have hle2 : e₂ ≤ e := by
          have h := Polynomial.natDegree_le_of_dvd hp'e₂_dvd_p'e (hp'_mon.pow e).ne_zero
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow] at h
          have hp'_pos : 0 < p'.natDegree := poly_pos_deg_of_irred hp'_irr
          exact Nat.le_of_mul_le_mul_right h hp'_pos
        omega
      rw [he₂_eq] at hh_eq
      let f : F[X] := p ^ e * p' ^ e
      have hf_mon : f.Monic := (hp_mon.pow e).mul (hp'_mon.pow e)
      have hf0 : f.coeff 0 ≠ 0 := by
        rw [Polynomial.mul_coeff_zero]
        refine mul_ne_zero hpe0 ?_
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero]
        exact pow_ne_zero e hp'0
      have hμ_fg : μ = f * h₂ := by rw [hμ_eq, hh_eq]; simp only [f]; ring
      by_cases hh₂_pos : 0 < h₂.natDegree
      · have hcop : IsCoprime f h₂ :=
          ((hp_irr.coprime_iff_not_dvd.mpr hp_ndvd_h₂).pow_left).mul_left
            ((hp'_irr.coprime_iff_not_dvd.mpr hp'_ndvd_h₂).pow_left)
        have hp_ndvd_rh₂ : ¬ (p ∣ recip h₂) := fun hdvd => by
          have := recip_dvd_recip hdvd
          rw [recip_recip hh₂_mon hh₂0] at this
          exact hp'_ndvd_h₂ this
        have hp'_ndvd_rh₂ : ¬ (p' ∣ recip h₂) := fun hdvd => by
          have := recip_dvd_recip hdvd
          rw [recip_recip hp_mon hp0, recip_recip hh₂_mon hh₂0] at this
          exact hp_ndvd_h₂ this
        have hcop_rec : IsCoprime f (recip h₂) :=
          ((hp_irr.coprime_iff_not_dvd.mpr hp_ndvd_rh₂).pow_left).mul_left
            ((hp'_irr.coprime_iff_not_dvd.mpr hp'_ndvd_rh₂).pow_left)
        have hf_pos : 0 < f.natDegree := by
          rw [Polynomial.natDegree_mul (hp_mon.pow e).ne_zero (hp'_mon.pow e).ne_zero,
            Polynomial.natDegree_pow]
          have : 0 < e * p.natDegree := Nat.mul_pos he_pos hp_pos
          omega
        exact hsplit_fg hf_mon hh₂_mon hf0 hh₂0 hf_pos hh₂_pos hμ_fg hcop hcop_rec
      · have hh₂_one : h₂ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hh₂_mon (by omega)
        rw [hh₂_one, mul_one] at hμ_fg
        have hμ_eq_pair : minpoly F σ.toLinearMap = p ^ e * (recip p) ^ e := hμ_fg
        have hμ_ann_pair : Polynomial.aeval σ.toLinearMap (p ^ e * (recip p) ^ e) = 0 :=
          hμ_eq_pair ▸ hμ_ann
        obtain ⟨U, W, hcompl, hortho, hU_cong, hWnd, hU_pos⟩ :=
          caseA_primary_split hσ hnd hp_irr hp_mon hp0 hcop_pp' he_pos hμ_eq_pair hμ_ann_pair
        have hW_lt : Module.finrank F W < n := by
          have := Submodule.finrank_add_eq_of_isCompl hcompl
          omega
        exact bilinCongToFlip_of_ortho_split hcompl hortho hU_cong
          (ih (Module.finrank F W) hW_lt (B.restrict W) rfl hWnd)

/-- Every bilinear form on a finite-dimensional vector space over any field `F` is congruent
to its transpose (`flip`). -/
private lemma bilinCongToFlip_all :
    ∀ (n : ℕ) {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (B : LinearMap.BilinForm F V),
      Module.finrank F V = n → BilinCongToFlip B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ B hn
    by_cases hnd : leftRad B = ⊥
    · exact bilinCongToFlip_of_nondeg n B hn hnd
    · obtain ⟨U, W, hcompl, hortho, r, hr_pos, bU, hJ⟩ := exists_jordan0_split n B hn hnd
      have hU_cong : BilinCongToFlip (B.restrict U) :=
        bilinCongToFlip_of_jordan0 bU hJ
      have hU_dim : Module.finrank F U = r := by rw [Module.finrank_eq_card_basis bU, Fintype.card_fin]
      have hW_lt : Module.finrank F W < n := by
        have := Submodule.finrank_add_eq_of_isCompl hcompl
        omega
      exact bilinCongToFlip_of_ortho_split hcompl hortho hU_cong
        (ih (Module.finrank F W) hW_lt (B.restrict W) rfl)

end NonsingularMain

end OMA.P_mo_21544

theorem OMA.solution : type_of% @OMA.S_mo_21544.main := by
  intro F _ n A
  let B : LinearMap.BilinForm F (Fin n → F) := Matrix.toBilin' A
  obtain ⟨e, he⟩ := OMA.P_mo_21544.bilinCongToFlip_all n B (Module.finrank_fin_fun F)
  let P : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' e.toLinearMap
  let Q : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' e.symm.toLinearMap
  have hPQ : P * Q = 1 := by
    rw [← LinearMap.toMatrix'_mul]
    have hcomp : e.toLinearMap * e.symm.toLinearMap = LinearMap.id := by ext v; simp
    rw [hcomp, LinearMap.toMatrix'_id]
  have hQP : Q * P = 1 := by
    rw [← LinearMap.toMatrix'_mul]
    have hcomp : e.symm.toLinearMap * e.toLinearMap = LinearMap.id := by ext v; simp
    rw [hcomp, LinearMap.toMatrix'_id]
  refine ⟨P, ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩, ?_⟩
  ext i j
  have hij := he (Pi.single i (1 : F)) (Pi.single j (1 : F))
  have hP_col : ∀ (k : Fin n) (l : Fin n), e (Pi.single l (1 : F)) k = P k l := fun k l => by
    simp [P, LinearMap.toMatrix'_apply]
  have hlhs : B (e (Pi.single i (1 : F))) (e (Pi.single j (1 : F))) = (P.transpose * A * P) i j := by
    simp only [B, Matrix.toBilin'_apply', Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct, hP_col]
    calc ∑ k : Fin n, P k i * ∑ l : Fin n, A k l * P l j
        = ∑ k : Fin n, ∑ l : Fin n, P k i * A k l * P l j := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ l : Fin n, (∑ k : Fin n, P k i * A k l) * P l j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => by rw [Finset.sum_mul]
  have hrhs : B (Pi.single j (1 : F)) (Pi.single i (1 : F)) = A.transpose i j := by
    simp only [B, Matrix.toBilin'_apply', Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same, one_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hli; simp [Pi.single_eq_of_ne hli]
      · intro h; exact (h (Finset.mem_univ i)).elim
    · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
    · intro h; exact (h (Finset.mem_univ j)).elim
  rw [← hlhs, hij, hrhs]
