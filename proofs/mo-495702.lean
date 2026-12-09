import OMAStatements.S_mo_495702

namespace OMA.X_mo_495702

open CategoryTheory

section Morita

variable (S : Type) [Ring S] (P : Type) [AddCommGroup P] [Module S P]

/-- The opposite of the endomorphism ring of `P`. -/
abbrev EE : Type := (Module.End S P)ᵐᵒᵖ

/-- `Hom_S(P, X)`, a left module over `End(P)ᵐᵒᵖ` by precomposition. -/
def HP (X : Type) [AddCommGroup X] [Module S X] : Type := P →ₗ[S] X

variable {S P}
variable {X : Type} [AddCommGroup X] [Module S X]

def toL (f : HP S P X) : P →ₗ[S] X := f
def ofL (f : P →ₗ[S] X) : HP S P X := f

@[simp] theorem toL_ofL (f : P →ₗ[S] X) : toL (ofL f) = f := rfl
@[simp] theorem ofL_toL (f : HP S P X) : ofL (toL f) = f := rfl

instance : AddCommGroup (HP S P X) := inferInstanceAs (AddCommGroup (P →ₗ[S] X))

@[simp] theorem toL_add (f g : HP S P X) : toL (f + g) = toL f + toL g := rfl
@[simp] theorem toL_zero : toL (0 : HP S P X) = 0 := rfl
theorem toL_sum {ι : Type} (s : Finset ι) (f : ι → HP S P X) :
    toL (∑ i ∈ s, f i) = ∑ i ∈ s, toL (f i) := map_sum (AddMonoidHom.id _) f s

instance : Module (EE S P) (HP S P X) where
  smul e f := ofL ((toL f).comp e.unop)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul a b f := LinearMap.ext fun q => (toL f).map_add (a.unop q) (b.unop q)
  zero_smul f := LinearMap.ext fun q => (toL f).map_zero

@[simp] theorem toL_smul (e : EE S P) (f : HP S P X) (q : P) :
    toL (e • f) q = toL f (e.unop q) := rfl

variable (S P) in
/-- The functor `Hom_S(P, -)`. -/
noncomputable def Phi : ModuleCat.{0} S ⥤ ModuleCat.{0} (EE S P) where
  obj X := ModuleCat.of (EE S P) (HP S P X)
  map {X Y} g := ModuleCat.ofHom
    { toFun := fun f => ofL ((g.hom).comp (toL f))
      map_add' := fun f f' => LinearMap.comp_add (toL f) (toL f') g.hom
      map_smul' := fun e f => rfl }
  map_id X := rfl
  map_comp f g := rfl

@[simp] theorem phi_map_apply {X Y : ModuleCat.{0} S} (g : X ⟶ Y) (f : HP S P X) (q : P) :
    toL (((Phi S P).map g).hom f) q = g.hom (toL f q) := rfl

/-- `q ↦ ξ q • x`. -/
def sr (ξ : P →ₗ[S] S) (x : X) : HP S P X := ofL (LinearMap.smulRight ξ x)

@[simp] theorem sr_apply (ξ : P →ₗ[S] S) (x : X) (q : P) : toL (sr ξ x) q = ξ q • x := rfl

variable {k : ℕ} (η : Fin k → (P →ₗ[S] S)) (qq : Fin k → P) (hgen : ∑ j, η j (qq j) = 1)
include hgen

theorem expand (x : X) : x = ∑ j, toL (sr (η j) x) (qq j) := by
  simp only [sr_apply]
  rw [← Finset.sum_smul, hgen, one_smul]

theorem phi_faithful : (Phi S P).Faithful where
  map_injective {X Y} {g1 g2} h := by
    ext x
    rw [expand η qq hgen x, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrArg (fun φ : (Phi S P).obj X ⟶ (Phi S P).obj Y =>
      toL (φ.hom (sr (η j) x)) (qq j)) h
    simpa using this

/-- The preimage of a map under `Phi`. -/
noncomputable def preFun {X Y : ModuleCat.{0} S} (g : (Phi S P).obj X ⟶ (Phi S P).obj Y) (x : X) :
    Y := ∑ j, toL (g.hom (sr (η j) x)) (qq j)

theorem preFun_key {X Y : ModuleCat.{0} S} (g : (Phi S P).obj X ⟶ (Phi S P).obj Y)
    (f : HP S P X) (q : P) :
    preFun η qq g (toL f q) = toL (g.hom f) q := by
  unfold preFun
  have h1 : ∀ j, sr (η j) (toL f q) = (MulOpposite.op (toL (sr (η j) q)) : EE S P) • f := by
    intro j
    apply LinearMap.ext
    intro r
    show toL (sr (η j) (toL f q)) r = toL ((MulOpposite.op (toL (sr (η j) q)) : EE S P) • f) r
    simp
  have h2 : ∀ j, toL (g.hom (sr (η j) (toL f q))) (qq j) = η j (qq j) • toL (g.hom f) q := by
    intro j
    rw [h1]
    erw [(g.hom).map_smul]
    exact (toL (g.hom f)).map_smul _ _
  simp_rw [h2, ← Finset.sum_smul, hgen, one_smul]

theorem preFun_add {X Y : ModuleCat.{0} S} (g : (Phi S P).obj X ⟶ (Phi S P).obj Y) (x y : X) :
    preFun η qq g (x + y) = preFun η qq g x + preFun η qq g y := by
  unfold preFun
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : sr (η j) (x + y) = sr (η j) x + sr (η j) y := by
    apply LinearMap.ext; intro r
    show toL (sr (η j) (x + y)) r = toL (sr (η j) x + sr (η j) y) r
    simp [smul_add]
  rw [this]
  erw [(g.hom).map_add]
  rfl

theorem preFun_zero {X Y : ModuleCat.{0} S} (g : (Phi S P).obj X ⟶ (Phi S P).obj Y) :
    preFun η qq g 0 = 0 := by
  have := preFun_add η qq hgen g 0 0
  rw [add_zero] at this
  simpa using this

noncomputable def preFunA {X Y : ModuleCat.{0} S} (g : (Phi S P).obj X ⟶ (Phi S P).obj Y) :
    X →+ Y where
  toFun := preFun η qq g
  map_zero' := preFun_zero η qq hgen g
  map_add' := preFun_add η qq hgen g

theorem phi_full : (Phi S P).Full where
  map_surjective {X Y} g := by
    refine ⟨ModuleCat.ofHom
      { toFun := preFun η qq g
        map_add' := preFun_add η qq hgen g
        map_smul' := ?_ }, ?_⟩
    · intro s x
      have hx : s • x = ∑ j, toL (sr (η j) x) (s • qq j) := by
        conv_lhs => rw [expand η qq hgen x]
        simp only [sr_apply, map_smul, Finset.smul_sum, smul_eq_mul, mul_smul]
      simp only [RingHom.id_apply]
      have := map_sum (preFunA η qq hgen g) (fun j => toL (sr (η j) x) (s • qq j)) Finset.univ
      change preFun η qq g (s • x) = _
      rw [hx]
      refine this.trans ?_
      simp only [preFunA, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      simp_rw [preFun_key η qq hgen g, map_smul]
      rw [← Finset.smul_sum]
      rfl
    · ext f
      apply LinearMap.ext
      intro q
      exact preFun_key η qq hgen g f q

end Morita

section Ess

variable {S : Type} [Ring S] {P : Type} [AddCommGroup P] [Module S P]

/-- Right multiplication by `s` on the dual `P* = Hom_S(P, S)`, an `End(P)ᵐᵒᵖ`-linear map. -/
def rmulL (s : S) : HP S P S →ₗ[EE S P] HP S P S where
  toFun ξ := ofL ((toL ξ).smulRight s)
  map_add' a b := LinearMap.ext fun q => add_mul (toL a q) (toL b q) s
  map_smul' e a := LinearMap.ext fun q => rfl

@[simp] theorem rmulL_apply (s : S) (ξ : HP S P S) (q : P) :
    toL (rmulL s ξ) q = toL ξ q * s := rfl

variable (S P) in
/-- `Hom_E(P*, N)` for an `E = End(P)ᵐᵒᵖ`-module `N`. -/
def XX (N : Type) [AddCommGroup N] [Module (EE S P) N] : Type := HP S P S →ₗ[EE S P] N

variable {N : Type} [AddCommGroup N] [Module (EE S P) N]

def toX (φ : XX S P N) : HP S P S →ₗ[EE S P] N := φ
def ofX (φ : HP S P S →ₗ[EE S P] N) : XX S P N := φ

instance : AddCommGroup (XX S P N) := inferInstanceAs (AddCommGroup (HP S P S →ₗ[EE S P] N))

@[simp] theorem toX_add (f g : XX S P N) : toX (f + g) = toX f + toX g := rfl
@[simp] theorem toX_zero : toX (0 : XX S P N) = 0 := rfl
theorem toX_sum {ι : Type} (s : Finset ι) (f : ι → XX S P N) :
    toX (∑ i ∈ s, f i) = ∑ i ∈ s, toX (f i) := map_sum (AddMonoidHom.id _) f s

instance : Module S (XX S P N) where
  smul s φ := ofX ((toX φ).comp (rmulL s))
  one_smul φ := LinearMap.ext fun ξ => congrArg (toX φ) (LinearMap.ext fun q => mul_one (toL ξ q))
  mul_smul s t φ := LinearMap.ext fun ξ =>
    congrArg (toX φ) (LinearMap.ext fun q => (mul_assoc (toL ξ q) s t).symm)
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul s t φ := LinearMap.ext fun ξ => by
    show toX φ (rmulL (s + t) ξ) = toX φ (rmulL s ξ) + toX φ (rmulL t ξ)
    rw [← map_add]
    exact congrArg (toX φ) (LinearMap.ext fun q => mul_add (toL ξ q) s t)
  zero_smul φ := LinearMap.ext fun ξ => by
    show toX φ (rmulL 0 ξ) = 0
    rw [← map_zero (toX φ)]
    exact congrArg (toX φ) (LinearMap.ext fun q => mul_zero (toL ξ q))

@[simp] theorem toX_smul (s : S) (φ : XX S P N) (ξ : HP S P S) :
    toX (s • φ) ξ = toX φ (rmulL s ξ) := rfl

/-- `ξ ↦ (q' ↦ ξ q' • q)` as an endomorphism. -/
def srE (ξ : HP S P S) (q : P) : EE S P := MulOpposite.op (LinearMap.smulRight (toL ξ) q)

theorem srE_add (a b : HP S P S) (q : P) : srE (a + b) q = srE a q + srE b q := by
  unfold srE
  rw [← MulOpposite.op_add]
  congr 1
  exact LinearMap.ext fun p => add_smul (toL a p) (toL b p) q

theorem srE_smul (e : EE S P) (a : HP S P S) (q : P) : srE (e • a) q = e * srE a q := by
  unfold srE
  rw [← MulOpposite.op_unop e, ← MulOpposite.op_mul, MulOpposite.op_unop]
  rfl

theorem srE_add' (a : HP S P S) (q1 q2 : P) : srE a (q1 + q2) = srE a q1 + srE a q2 := by
  unfold srE
  rw [← MulOpposite.op_add]
  congr 1
  exact LinearMap.ext fun p => smul_add (toL a p) q1 q2

theorem srE_rmul (a : HP S P S) (s : S) (q : P) : srE (rmulL s a) q = srE a (s • q) := by
  unfold srE
  congr 1
  exact LinearMap.ext fun p => mul_smul (toL a p) s q

theorem srE_comp (a : HP S P S) (e : EE S P) (q : P) : srE a (e.unop q) = srE a q * e := by
  unfold srE
  rw [← MulOpposite.op_unop e, ← MulOpposite.op_mul, MulOpposite.op_unop]
  congr 1
  exact LinearMap.ext fun p => ((e.unop).map_smul (toL a p) q).symm

/-- The value at `q` of the map `α n`. -/
def aI (n : N) (q : P) : XX S P N := ofX
  { toFun := fun ξ => srE ξ q • n
    map_add' := fun a b => by simp only [srE_add, add_smul]
    map_smul' := fun e a => by simp only [srE_smul, mul_smul, RingHom.id_apply] }

@[simp] theorem aI_apply (n : N) (q : P) (ξ : HP S P S) : toX (aI n q) ξ = srE ξ q • n := rfl

variable (S P N) in
def Xo : ModuleCat.{0} S := ModuleCat.of S (XX S P N)

/-- `α : N → Hom_S(P, Hom_E(P*, N))`. -/
def aL : N →ₗ[EE S P] HP S P (XX S P N) where
  toFun n := ofL
    { toFun := fun q => aI n q
      map_add' := fun q1 q2 => LinearMap.ext fun ξ => by
        show toX (aI n (q1 + q2)) ξ = toX (aI n q1) ξ + toX (aI n q2) ξ
        simp only [aI_apply, srE_add', add_smul]
      map_smul' := fun s q => LinearMap.ext fun ξ => by
        show toX (aI n (s • q)) ξ = toX (s • aI n q) ξ
        rw [toX_smul, aI_apply, aI_apply, srE_rmul] }
  map_add' n1 n2 := LinearMap.ext fun q => LinearMap.ext fun ξ => by
    show toX (aI (n1 + n2) q) ξ = toX (aI n1 q) ξ + toX (aI n2 q) ξ
    simp only [aI_apply, smul_add]
  map_smul' e n := LinearMap.ext fun q => LinearMap.ext fun ξ => by
    show toX (aI (e • n) q) ξ = toX (aI n (e.unop q)) ξ
    simp only [aI_apply, srE_comp, mul_smul]

theorem aL_apply (n : N) (q : P) (ξ : HP S P S) : toX (toL (aL n) q) ξ = srE ξ q • n := rfl

variable {m : ℕ} (ξs : Fin m → (P →ₗ[S] S)) (pp : Fin m → P) (hdb : ∀ q, ∑ i, ξs i q • pp i = q)
include hdb

theorem aL_inj : Function.Injective (aL (S := S) (P := P) (N := N)) := by
  rw [← LinearMap.ker_eq_bot (f := aL (S := S) (P := P) (N := N)), LinearMap.ker_eq_bot']
  intro n hn
  have key : n = ∑ i, toX (toL (aL n) (pp i)) (ofL (ξs i)) := by
    simp only [aL_apply, srE]
    rw [← Finset.sum_smul, ← Finset.op_sum]
    have : ∑ i, LinearMap.smulRight (toL (ofL (ξs i))) (pp i) = (1 : Module.End S P) :=
      LinearMap.ext fun q => by simpa using hdb q
    rw [this, MulOpposite.op_one, one_smul]
  rw [key, hn]
  simp only [toL_zero, LinearMap.zero_apply, toX_zero, Finset.sum_const_zero]

theorem aL_surj : Function.Surjective (aL (S := S) (P := P) (N := N)) := by
  intro Ψ
  refine ⟨∑ i, toX (toL Ψ (pp i)) (ofL (ξs i)), ?_⟩
  apply LinearMap.ext; intro q
  apply LinearMap.ext; intro ξ
  show toX (toL (aL _) q) ξ = toX (toL Ψ q) ξ
  rw [aL_apply, Finset.smul_sum]
  have h1 : ∀ i, srE ξ q • toX (toL Ψ (pp i)) (ofL (ξs i)) =
      toX (toL Ψ (ξs i q • pp i)) ξ := by
    intro i
    rw [← (toX (toL Ψ (pp i))).map_smul, (toL Ψ).map_smul, toX_smul]
    congr 1
    exact LinearMap.ext fun p => by
      show (ξs i) (toL ξ p • q) = toL ξ p * ξs i q
      rw [map_smul, smul_eq_mul]
  simp_rw [h1]
  rw [← LinearMap.sum_apply, ← toX_sum, ← map_sum, hdb q]

theorem phi_essSurj : (Phi S P).EssSurj where
  mem_essImage N := ⟨Xo S P N, ⟨(LinearEquiv.ofBijective (aL (S := S) (P := P) (N := N))
    ⟨aL_inj ξs pp hdb, aL_surj ξs pp hdb⟩).toModuleIso.symm⟩⟩

end Ess

end OMA.X_mo_495702

namespace OMA.X_mo_495702

open CategoryTheory Limits OMA.S_mo_495702

/-! ## Equivalences of the categories of finitely generated modules are additive -/

section Prod
variable {R : Type} [Ring R]

def prodFG (X Y : FGMod R) : FGMod R :=
  ⟨ModuleCat.of R (X.obj × Y.obj), by
    have := X.property; have := Y.property
    exact Module.Finite.prod⟩

def fanFG (X Y : FGMod R) : BinaryFan X Y :=
  BinaryFan.mk (P := prodFG X Y)
    (ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.fst R X.obj Y.obj)))
    (ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.snd R X.obj Y.obj)))

def fanFG_isLimit (X Y : FGMod R) : IsLimit (fanFG X Y) :=
  BinaryFan.IsLimit.mk _
    (fun f g => ObjectProperty.homMk (ModuleCat.ofHom (f.hom.hom.prod g.hom.hom)))
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun f g m h1 h2 => by
      apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      apply Prod.ext
      · exact congrArg (fun φ => φ.hom.hom x) h1
      · exact congrArg (fun φ => φ.hom.hom x) h2)

instance hasLimitPairFG {X Y : FGMod R} : HasLimit (pair X Y) :=
  HasLimit.mk ⟨_, fanFG_isLimit X Y⟩

instance : HasBinaryProducts (FGMod R) := hasBinaryProducts_of_hasLimit_pair _

theorem additive_of_equiv {S : Type} [Ring S] (e : FGMod R ≌ FGMod S) : e.functor.Additive :=
  Functor.additive_of_preserves_binary_products _

theorem sum_hom_apply {X Y : FGMod R} {ι : Type} (s : Finset ι) (f : ι → (X ⟶ Y)) (x : X.obj) :
    (∑ j ∈ s, f j).hom.hom x = ∑ j ∈ s, (f j).hom.hom x := by
  classical
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl

theorem epi_of_surj {X Y : FGMod R} (f : X ⟶ Y) (hf : Function.Surjective f.hom.hom) : Epi f := by
  constructor
  intro Z g h hgh
  apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro y
  obtain ⟨x, rfl⟩ := hf y
  exact congrArg (fun φ => φ.hom.hom x) hgh

theorem surj_of_epi {X Y : FGMod R} (f : X ⟶ Y) [Epi f] : Function.Surjective f.hom.hom := by
  have := Y.property
  let Q : FGMod R := ⟨ModuleCat.of R (Y.obj ⧸ LinearMap.range f.hom.hom), inferInstance⟩
  let q : Y ⟶ Q := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.range f.hom.hom).mkQ)
  have h0 : f ≫ q = f ≫ 0 := by
    rw [comp_zero]
    apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
  have hq := (cancel_epi f).mp h0
  intro y
  have : q.hom.hom y = 0 := by rw [hq]; rfl
  obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp this
  exact ⟨x, hx⟩

variable (R) in
abbrev R1 : FGMod R := ⟨ModuleCat.of R R, Module.Finite.self R⟩

instance projR1 : Projective (R1 R) where
  factors {E X} f e _ := by
    obtain ⟨x, hx⟩ := surj_of_epi e (f.hom.hom 1)
    refine ⟨ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton R E.obj x)), ?_⟩
    apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext_ring
    show e.hom.hom ((1 : R) • x) = _
    rw [one_smul]; exact hx

def rho (r : R) : R1 R ⟶ R1 R := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton R R r))

theorem rho_apply (r a : R) : (rho r).hom.hom a = a * r := rfl

end Prod

/-! ## From an equivalence of finitely generated module categories to Morita data -/

section Back
variable {R S : Type} [Ring R] [Ring S] (e : FGMod R ≌ FGMod S)

abbrev PP : ModuleCat.{0} S := (e.functor.obj (R1 R)).obj

theorem dual_basis : ∃ (m : ℕ) (ξs : Fin m → (PP e →ₗ[S] S)) (pp : Fin m → PP e),
    ∀ q, ∑ i, ξs i q • pp i = q := by
  have hfin := (e.functor.obj (R1 R)).property
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' S (PP e)
  let Sm : FGMod S := ⟨ModuleCat.of S (Fin n → S), inferInstance⟩
  let πm : Sm ⟶ e.functor.obj (R1 R) := ObjectProperty.homMk (ModuleCat.ofHom f)
  have : Epi πm := epi_of_surj πm hf
  let σ := Projective.factorThru (𝟙 _) πm
  have hσ : σ ≫ πm = 𝟙 _ := Projective.factorThru_comp _ _
  refine ⟨n, fun i => (LinearMap.proj i).comp σ.hom.hom, fun i => f (Pi.single i 1), fun q => ?_⟩
  have hq : f (σ.hom.hom q) = q := congrArg (fun φ => φ.hom.hom q) hσ
  conv_rhs => rw [← hq]
  have hs : σ.hom.hom q = ∑ i, (σ.hom.hom q i) • (Pi.single i 1 : Fin n → S) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hs, map_sum]
  simp [map_smul]

theorem gen_data : ∃ (k : ℕ) (η : Fin k → (PP e →ₗ[S] S)) (qq : Fin k → PP e),
    ∑ j, η j (qq j) = 1 := by
  haveI := additive_of_equiv e
  let Q := e.inverse.obj (R1 S)
  have hQ := Q.property
  obtain ⟨k, ρ, hρ⟩ := Module.Finite.exists_fin' R Q.obj
  let Rk : FGMod R := ⟨ModuleCat.of R (Fin k → R), inferInstance⟩
  let ρm : Rk ⟶ Q := ObjectProperty.homMk (ModuleCat.ofHom ρ)
  have : Epi ρm := epi_of_surj ρm hρ
  let ι : Fin k → (R1 R ⟶ Rk) := fun j =>
    ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.single R (fun _ => R) j))
  let π : Fin k → (Rk ⟶ R1 R) := fun j => ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.proj j))
  have hsum : ∑ j, π j ≫ ι j = 𝟙 Rk := by
    apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    rw [sum_hom_apply]
    exact Finset.univ_sum_single x
  let g := e.functor.map ρm ≫ e.counit.app (R1 S)
  have : Epi g := inferInstance
  obtain ⟨y, hy⟩ := surj_of_epi g (id (1 : S))
  refine ⟨k, fun j => (e.functor.map (ι j ≫ ρm) ≫ e.counit.app (R1 S)).hom.hom,
    fun j => (e.functor.map (π j)).hom.hom y, ?_⟩
  have h2 : (e.functor.map (∑ j, π j ≫ ι j)).hom.hom y = y := by rw [hsum, CategoryTheory.Functor.map_id]; rfl
  rw [CategoryTheory.Functor.map_sum, sum_hom_apply] at h2
  calc ∑ j, (e.functor.map (ι j ≫ ρm) ≫ e.counit.app (R1 S)).hom.hom
          ((e.functor.map (π j)).hom.hom y)
      = ∑ j, g.hom.hom ((e.functor.map (π j ≫ ι j)).hom.hom y) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [g, CategoryTheory.Functor.map_comp]
        rfl
    _ = g.hom.hom (∑ j, (e.functor.map (π j ≫ ι j)).hom.hom y) := (map_sum g.hom.hom _ _).symm
    _ = id (1 : S) := by rw [h2]; exact hy

/-- `r ↦ F(right multiplication by r)`. -/
def phiR : R →+* EE S (PP e) where
  toFun r := MulOpposite.op (e.functor.map (rho r)).hom.hom
  map_one' := by
    have : rho (1 : R) = 𝟙 _ := by
      apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
      exact mul_one a
    rw [this, CategoryTheory.Functor.map_id]; rfl
  map_mul' r s := by
    have : rho (r * s) = rho r ≫ rho s := by
      apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
      exact (mul_assoc a r s).symm
    rw [this, CategoryTheory.Functor.map_comp]; rfl
  map_zero' := by
    have := additive_of_equiv e
    have : rho (0 : R) = 0 := by
      apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
      exact mul_zero a
    rw [this, CategoryTheory.Functor.map_zero]; rfl
  map_add' r s := by
    have := additive_of_equiv e
    have : rho (r + s) = rho r + rho s := by
      apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
      exact mul_add a r s
    rw [this, CategoryTheory.Functor.map_add]; rfl

theorem phiR_bij : Function.Bijective (phiR e) := by
  constructor
  · intro r s h
    have h1 : e.functor.map (rho r) = e.functor.map (rho s) := by
      apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext
      exact MulOpposite.op_injective h
    have h2 := e.functor.map_injective h1
    have := congrArg (fun φ => φ.hom.hom (1 : R)) h2
    change 1 * r = 1 * s at this
    simpa using this
  · intro E
    let g : e.functor.obj (R1 R) ⟶ e.functor.obj (R1 R) :=
      ObjectProperty.homMk (ModuleCat.ofHom E.unop)
    let f := e.functor.preimage g
    refine ⟨f.hom.hom 1, ?_⟩
    have : rho (f.hom.hom 1) = f := by
      apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
      show a * f.hom.hom 1 = f.hom.hom a
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    show MulOpposite.op (e.functor.map (rho _)).hom.hom = E
    rw [this, e.functor.map_preimage]; rfl

include e in
theorem back : Nonempty (ModuleCat.{0} R ≌ ModuleCat.{0} S) := by
  obtain ⟨m, ξs, pp, hdb⟩ := dual_basis e
  obtain ⟨k, η, qq, hgen⟩ := gen_data e
  have : (Phi S (PP e)).IsEquivalence :=
    { faithful := phi_faithful η qq hgen
      full := phi_full η qq hgen
      essSurj := phi_essSurj ξs pp hdb }
  let E1 := (Phi S (PP e)).asEquivalence
  let E2 := ModuleCat.restrictScalarsEquivalenceOfRingEquiv
    (RingEquiv.ofBijective (phiR e) (phiR_bij e))
  exact ⟨(E1.trans E2).symm⟩

end Back

/-! ## From an equivalence of module categories to one of finitely generated modules -/

section Forward

theorem compact_map {α β : Type*} [CompleteLattice α] [CompleteLattice β] (o : α ≃o β) {k : α}
    (hk : IsCompactElement k) : IsCompactElement (o k) := by
  classical
  rw [CompleteLattice.isCompactElement_iff_exists_le_sSup_of_le_sSup] at hk ⊢
  intro s hs
  have h1 : k ≤ sSup (o ⁻¹' s) := by
    have := o.symm.map_sSup_eq_sSup_symm_preimage s
    rw [OrderIso.symm_symm] at this
    rw [← this, ← o.le_iff_le, o.apply_symm_apply]; exact hs
  obtain ⟨t, ht, hkt⟩ := hk _ h1
  refine ⟨t.image o, ?_, ?_⟩
  · intro y hy
    simp only [Finset.coe_image, Set.mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ht hx
  · rw [Finset.sup_image]
    calc o k ≤ o (t.sup id) := o.monotone hkt
      _ = t.sup (id ∘ o) := by rw [map_finset_sup]; rfl

variable {R S : Type} [Ring R] [Ring S]

theorem finite_transfer (e : ModuleCat.{0} R ≌ ModuleCat.{0} S)
    (M : ModuleCat.{0} R) (h : Module.Finite R M) : Module.Finite S (e.functor.obj M) := by
  let o : Submodule R M ≃o Submodule S (e.functor.obj M) :=
    (ModuleCat.subobjectModule M).symm.trans
      ((Subobject.lowerEquivalence (MonoOver.congr M e)).toOrderIso.trans
        (ModuleCat.subobjectModule (e.functor.obj M)))
  rw [Module.finite_def, Submodule.fg_iff_compact] at h ⊢
  have := compact_map o h
  rwa [o.map_top] at this

def liftF (e : ModuleCat.{0} R ≌ ModuleCat.{0} S) : FGMod R ⥤ FGMod S :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ e.functor)
    (fun X => finite_transfer e X.obj X.property)

instance liftF_equiv (e : ModuleCat.{0} R ≌ ModuleCat.{0} S) : (liftF e).IsEquivalence where
  faithful := by unfold liftF; infer_instance
  full := by unfold liftF; infer_instance
  essSurj := ⟨fun Y => ⟨⟨e.inverse.obj Y.obj, finite_transfer e.symm Y.obj Y.property⟩,
    ⟨ObjectProperty.isoMk _ (e.counitIso.app Y.obj)⟩⟩⟩

theorem forward (e : ModuleCat.{0} R ≌ ModuleCat.{0} S) : Nonempty (FGMod R ≌ FGMod S) :=
  ⟨(liftF e).asEquivalence⟩

end Forward

end OMA.X_mo_495702

theorem OMA.solution : type_of% @OMA.S_mo_495702.main := by
  intro R S _ _
  exact ⟨fun ⟨e⟩ => OMA.X_mo_495702.forward e, fun ⟨e⟩ => OMA.X_mo_495702.back e⟩
