import OMAStatements.S_mo_390001
import Mathlib

namespace OMA.X_mo_390001

open TrivSqZeroExt

abbrev K := ZMod 2
abbrev D := TrivSqZeroExt K K
abbrev R := TrivSqZeroExt D D
abbrev S := TrivSqZeroExt K (K × K)

def dropFun (z : R) : S := ⟨z.fst.fst, (z.fst.snd, z.snd.fst)⟩

def dropMixed : R →+* S where
  toFun := dropFun
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · change (x * y).fst.fst = (dropFun x * dropFun y).fst
      rw [TrivSqZeroExt.fst_mul (dropFun x) (dropFun y)]
      rfl
    · apply Prod.ext
      · change (x * y).fst.snd = (dropFun x * dropFun y).snd.1
        rw [TrivSqZeroExt.snd_mul (dropFun x) (dropFun y)]
        rfl
      · change (x * y).snd.fst = (dropFun x * dropFun y).snd.2
        rw [TrivSqZeroExt.snd_mul (dropFun x) (dropFun y)]
        rfl

lemma dropMixed_surj : Function.Surjective dropMixed :=
  fun ⟨a, b, c⟩ => ⟨⟨⟨a, b⟩, ⟨c, 0⟩⟩, rfl⟩

instance : Finite D := Finite.of_injective (fun x : D => (x.fst, x.snd))
  (fun _ _ h => TrivSqZeroExt.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

instance : Finite R := Finite.of_injective (fun x : R => (x.fst, x.snd))
  (fun _ _ h => TrivSqZeroExt.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

def ex : R := inl (inr 1)
def ey : R := inr 1
def exy : R := inr (inr 1)

def traceTop : R →ₗ[K] K where
  toFun x := x.snd.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma decomposition (x : R) :
    x.fst.fst • (1 : R) + x.fst.snd • ex + x.snd.fst • ey + x.snd.snd • exy = x := by
  ext <;> simp [ex, ey, exy, smul_eq_mul]

lemma trace_mul (x y : R) :
    traceTop (x * y) =
      x.fst.fst * y.snd.snd + x.fst.snd * y.snd.fst +
      x.snd.fst * y.fst.snd + x.snd.snd * y.fst.fst := by
  change (x * y).snd.snd = _
  simp [TrivSqZeroExt.snd_mul, smul_eq_mul]
  ring

lemma trace_pair_eq {x y : R} (h : ∀ t : R, traceTop (t * x) = traceTop (t * y)) : x = y := by
  ext
  · simpa [trace_mul, exy] using h exy
  · simpa [trace_mul, ey] using h ey
  · simpa [trace_mul, ex] using h ex
  · have he := h 1
    rw [one_mul, one_mul] at he
    exact he

set_option synthInstance.maxHeartbeats 100000 in
lemma self_injective_R : Module.Injective R R := by
  apply Module.Baer.injective
  intro I g
  let J : Submodule K R := I.restrictScalars K
  let h₀ : J →ₗ[K] K := traceTop.comp (g.restrictScalars K)
  obtain ⟨h, hh⟩ := LinearMap.exists_extend (p := J) h₀
  let c : R := ⟨⟨h exy, h ey⟩, ⟨h ex, h 1⟩⟩
  have hc (x : R) : traceTop (x * c) = h x := by
    have hx := congrArg h (decomposition x)
    rw [trace_mul]
    change x.fst.fst * h 1 + x.fst.snd * h ex + x.snd.fst * h ey + x.snd.snd * h exy = h x
    simpa only [map_add, map_smul, smul_eq_mul] using hx
  refine ⟨(LinearMap.toSpanSingleton R R c), ?_⟩
  intro x hx
  change x * c = g ⟨x, hx⟩
  apply trace_pair_eq
  intro t
  rw [← mul_assoc, hc]
  have ht : (t * x) ∈ I := I.mul_mem_left t hx
  have htz := DFunLike.congr_fun hh (⟨t * x, ht⟩ : J)
  change h (t * x) = traceTop (g ⟨t * x, ht⟩) at htz
  rw [htz]
  change traceTop (g ⟨t * x, ht⟩) = _
  have hz : (⟨t * x, ht⟩ : I) = (t • (⟨x, hx⟩ : I) : I) := rfl
  rw [hz, map_smul]
  rfl

instance : Module S K := Module.compHom K (TrivSqZeroExt.fstHom K K (K × K)).toRingHom

def embSocle : K →ₗ[S] S where
  toFun a := inr (a, 0)
  map_add' a b := by ext <;> simp
  map_smul' s a := by
    change inr (s.fst * a, 0) = s * inr (a, 0)
    ext <;> simp [TrivSqZeroExt.snd_mul, smul_eq_mul]

def otherSocle : K →ₗ[S] S where
  toFun a := inr (0, a)
  map_add' a b := by ext <;> simp
  map_smul' s a := by
    change inr (0, s.fst * a) = s * inr (0, a)
    ext <;> simp [TrivSqZeroExt.snd_mul, smul_eq_mul]

lemma not_self_injective_S : ¬ Module.Injective S S := by
  intro hn
  have hi : Function.Injective embSocle := by
    intro a b h
    exact congrArg (fun z : S => z.snd.1) h
  obtain ⟨g, hg⟩ := hn.out embSocle hi otherSocle
  let e : S := inr (1, 0)
  have h1 : g e = inr (0, 1) := hg 1
  have h2 : g e = e * g 1 := by
    simpa only [smul_eq_mul, mul_one] using g.map_smul e (1 : S)
  have h3 := congrArg (fun z : S => z.snd.2) (h1.symm.trans h2)
  simpa [e, TrivSqZeroExt.snd_mul, smul_eq_mul] using h3

lemma R_nilpotent {a : R} (ha : a.fst.fst = 0) : IsNilpotent a := by
  have hD : a.fst * a.fst = 0 := by
    ext <;> simp [ha, TrivSqZeroExt.snd_mul, smul_eq_mul]
  have hfst : (a ^ 2).fst = 0 := by simpa [pow_two] using hD
  refine ⟨4, ?_⟩
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_two (a ^ 2)]
  ext <;> simp [hfst, TrivSqZeroExt.snd_mul, smul_eq_mul]

lemma S_nilpotent {a : S} (ha : a.fst = 0) : IsNilpotent a := by
  refine ⟨2, ?_⟩
  ext <;> simp [pow_two, ha, TrivSqZeroExt.snd_mul, smul_eq_mul]

lemma R_point : Subsingleton (PrimeSpectrum R) := by
  refine ⟨fun p q => ?_⟩
  ext a
  suffices ∀ p : PrimeSpectrum R, a ∈ p.asIdeal ↔ a.fst.fst = 0 by rw [this p, this q]
  intro b
  constructor
  · intro h
    by_contra ha
    have hu : IsUnit a := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
      (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr ha))
    exact b.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem b.asIdeal h hu)
  · intro h
    obtain ⟨n, hn⟩ := R_nilpotent h
    exact b.isPrime.mem_of_pow_mem n (hn ▸ b.asIdeal.zero_mem)

lemma S_point : Subsingleton (PrimeSpectrum S) := by
  refine ⟨fun p q => ?_⟩
  ext a
  suffices ∀ p : PrimeSpectrum S, a ∈ p.asIdeal ↔ a.fst = 0 by rw [this p, this q]
  intro b
  constructor
  · intro h
    by_contra ha
    have hu : IsUnit a := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr ha)
    exact b.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem b.asIdeal h hu)
  · intro h
    obtain ⟨n, hn⟩ := S_nilpotent h
    exact b.isPrime.mem_of_pow_mem n (hn ▸ b.asIdeal.zero_mem)

end OMA.X_mo_390001

namespace OMA.X_mo_390001

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace

lemma open_cases {A : CommRingCat} [Subsingleton (PrimeSpectrum A)] (U : (Spec A).Opens) :
    U = ⊥ ∨ U = ⊤ := by
  letI : Subsingleton (Spec A) := inferInstanceAs (Subsingleton (PrimeSpectrum A))
  by_cases h : (U : Set (Spec A)).Nonempty
  · right
    obtain ⟨x, hx⟩ := h
    apply top_unique
    intro y _
    exact (Subsingleton.elim x y) ▸ hx
  · left
    exact le_antisymm (fun y hy => (h ⟨y, hy⟩).elim) bot_le

set_option maxHeartbeats 1000000 in
lemma fromTilde_isIso {A : CommRingCat} [Subsingleton (PrimeSpectrum A)]
    (M : (Spec A).Modules) : IsIso M.fromTildeΓ := by
  rw [← isIso_iff_of_reflects_iso _ (modulesSpecToSheaf (R := A))]
  let f := (modulesSpecToSheaf (R := A)).map M.fromTildeΓ
  change IsIso f
  refine TopCat.Sheaf.isIso_iff_isIso_basis (φ := f) PrimeSpectrum.isBasis_basic_opens ?_
  intro r
  obtain hu | hu := open_cases (PrimeSpectrum.basicOpen r)
  · rw [hu]
    exact isIso_of_isTerminal ((modulesSpecToSheaf.obj _).isTerminalOfEmpty)
      ((modulesSpecToSheaf.obj M).isTerminalOfEmpty) _
  · rw [hu]
    dsimp only [f]
    rw [← isIso_comp_left_iff (tilde.toOpen ((modulesSpecToSheaf.obj M).presheaf.obj (op ⊤)) ⊤),
      Scheme.Modules.toOpen_fromTildeΓ_app]
    simpa using IsIso.id _

noncomputable def pointEquiv (A : CommRingCat) [Subsingleton (PrimeSpectrum A)] :
    ModuleCat A ≌ (Spec A).Modules := by
  letI : (tilde.functor A).EssSurj := ⟨fun M => isIso_fromTildeΓ_iff.mp (fromTilde_isIso M)⟩
  letI : (tilde.functor A).IsEquivalence := ⟨inferInstance, inferInstance, inferInstance⟩
  exact (tilde.functor A).asEquivalence

noncomputable def pullUnit {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (Scheme.Modules.pullback f).obj (SheafOfModules.unit Y.ringCatSheaf) ≅
      SheafOfModules.unit X.ringCatSheaf := by
  let F := Opens.map f.base
  letI : (Opens.map f.base).Final := ⟨by
    intro U
    let T : StructuredArrow U F := StructuredArrow.mk (Y := ⊤) (homOfLE (by simp [F]))
    have ht : IsTerminal T := IsTerminal.ofUniqueHom
      (fun P => StructuredArrow.homMk (homOfLE le_top) (Subsingleton.elim _ _))
      (fun P g => by ext; exact Subsingleton.elim _ _)
    letI : HasTerminal (StructuredArrow U F) := ht.hasTerminal
    exact isConnected_of_hasTerminal _⟩
  letI : (SheafOfModules.pushforward.{0} f.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
  let m := SheafOfModules.pullbackObjUnitToUnit (F := Opens.map f.base) f.toRingCatSheafHom
  have hm : IsIso m := SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal (F := Opens.map f.base) _
  exact @asIso _ _ _ _ m hm

end OMA.X_mo_390001

open OMA.X_mo_390001 AlgebraicGeometry CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_390001.main := by
  intro h
  let A := CommRingCat.of R
  let B := CommRingCat.of S
  let X := Spec A
  let Z := Spec B
  let π := Spec.map (CommRingCat.ofHom (R := R) (S := S) dropMixed)
  letI : IsNoetherian X := isNoetherian_Spec.mpr inferInstance
  letI : IsClosedImmersion π := IsClosedImmersion.spec_of_surjective _ dropMixed_surj
  letI : Subsingleton (PrimeSpectrum A) := R_point
  letI : Subsingleton (PrimeSpectrum B) := S_point
  let eqA := pointEquiv A
  let eqB := pointEquiv B
  let I := eqA.functor.obj (ModuleCat.of R R)
  have hinj : Injective I :=
    eqA.functor.injective_obj_of_injective ((Module.injective_iff_injective_object R R).mp self_injective_R)
  letI : Injective I := hinj
  have hp : Injective ((Scheme.Modules.pullback π).obj I) := h X Z π I
  let e : (Scheme.Modules.pullback π).obj I ≅ eqB.functor.obj (ModuleCat.of S S) :=
    (Scheme.Modules.pullback π).mapIso (tildeSelf (R := A)) ≪≫
      pullUnit π ≪≫ (tildeSelf (R := B)).symm
  have hj := Injective.of_iso e hp
  have hh := eqB.inverse.injective_obj_of_injective hj
  have hs := Injective.of_iso (eqB.unitIso.app (ModuleCat.of S S)).symm hh
  exact not_self_injective_S ((Module.injective_iff_injective_object S S).mpr hs)
