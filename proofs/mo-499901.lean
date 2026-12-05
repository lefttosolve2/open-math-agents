import OMAStatements.S_mo_499901

/-!
# mo-499901: projective forms versus integral orbit frames

The equivalence holds in general (the DVR, splitting and characteristic hypotheses are not
needed); it is the dual basis lemma for `RG`-lattices, written out on the `F`-side.

* Frame to form. Let `L` be the `RG`-span of the frame vectors `v i`, i.e. the range of
  `α : (Fin n → RG) → V`. Every `φ i (g • y)` with `y ∈ L` lies in `R`, so
  `β y = (Σ_g φ i (g⁻¹ • y) g)_i` is an `RG`-linear map `L → RG^n`, and the frame identity says
  `α ∘ β = id`. Hence `L` is a direct summand of a free module: finite and projective. It is a
  localization of `V`: nonzero `s ∈ R` act invertibly on the `F`-space `V`, `L → V` is
  injective, and clearing the finitely many denominators of `φ i (g⁻¹ • x)` puts a multiple of
  any `x` in `L`.
* Form to frame. Write `L` as a retract of `RG^n`: `π ∘ s = id`. Put `w i = π (e i)` and
  `ψ i x = (s x)_i` at the coefficient `1`; `RG`-linearity of `s` gives
  `(s x)_i = Σ_g ψ i (g⁻¹ • x) g`, so `x = Σ_i Σ_g ψ i (g⁻¹ • x) g • w i` on `L`. Each
  `ψ i : L → R` extends through the localization `L → V` to an `R`-linear, hence `F`-linear,
  `φ i : V → F`. The values `φ i (g • w j) = ψ i (g • w j)` lie in `R`, and the identity on `V`
  follows from the one on `L` by multiplying by a nonzero denominator and cancelling it.
-/

namespace OMA.W5mo499901

open OMA.S_mo_499901 nonZeroDivisors

section Basic

variable {R F G V : Type*} [CommRing R] [Field F] [Algebra R F]
  [Group G] [AddCommGroup V] [Module R V] [Module F V]
  [Module (MonoidAlgebra F G) V] [IsScalarTower R F V] [IsScalarTower F (MonoidAlgebra F G) V]

theorem of_smul_smulF (g : G) (c : F) (x : V) :
    MonoidAlgebra.of F G g • (c • x) = c • (MonoidAlgebra.of F G g • x) := by
  rw [← algebraMap_smul (MonoidAlgebra F G) c x,
    ← algebraMap_smul (MonoidAlgebra F G) c (MonoidAlgebra.of F G g • x), smul_smul, smul_smul,
    Algebra.commutes]

theorem of_smul_smulR (g : G) (r : R) (x : V) :
    MonoidAlgebra.of F G g • (r • x) = r • (MonoidAlgebra.of F G g • x) := by
  rw [← algebraMap_smul F r x, ← algebraMap_smul F r (MonoidAlgebra.of F G g • x), of_smul_smulF]

theorem of_smul_of_smul (g h : G) (x : V) :
    MonoidAlgebra.of F G g • (MonoidAlgebra.of F G h • x) = MonoidAlgebra.of F G (g * h) • x := by
  rw [smul_smul, map_mul]

theorem restricted_of_smul (g : G) (x : V) :
    (letI := restrictedGroupModule R F G V
     MonoidAlgebra.of R G g • x) = MonoidAlgebra.of F G g • x := by
  letI := restrictedGroupModule R F G V
  change MonoidAlgebra.mapRingHom G (algebraMap R F) (MonoidAlgebra.of R G g) • x = _
  simp [MonoidAlgebra.of_apply]

theorem restricted_smul [Fintype G] (a : MonoidAlgebra R G) (x : V) :
    (letI := restrictedGroupModule R F G V
     a • x) = ∑ h : G, a.coeff h • (MonoidAlgebra.of F G h • x) := by
  letI := restrictedGroupModule R F G V
  letI := restrictedGroupTower R F G V
  induction a using MonoidAlgebra.induction_on with
  | of m =>
    rw [restricted_of_smul, Finset.sum_eq_single m]
    · simp [MonoidAlgebra.of_apply]
    · intro b _ hb
      simp [MonoidAlgebra.of_apply, Finsupp.single_apply, Ne.symm hb]
    · simp
  | add a b ha hb =>
    rw [add_smul, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul]
  | smul r a ha =>
    rw [smul_assoc, ha, Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_assoc]

end Basic

section Main

variable {R F G V : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
  [Group G] [Fintype G] [AddCommGroup V] [Module R V] [Module F V]
  [Module (MonoidAlgebra F G) V] [IsScalarTower R F V] [IsScalarTower F (MonoidAlgebra F G) V]

theorem nzd_smul_injective {R V : Type*} (F : Type*) [CommRing R] [IsDomain R] [Field F] [Algebra R F]
    [IsFractionRing R F] [AddCommGroup V] [Module R V] [Module F V] [IsScalarTower R F V]
    (s : R⁰) : Function.Injective (fun x : V => (s : R) • x) := by
  intro x y h
  have hne : algebraMap R F s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2
  simp only at h
  rw [← algebraMap_smul F (s : R) x, ← algebraMap_smul F (s : R) y] at h
  exact smul_right_injective V hne h

theorem nzd_isUnit {R V : Type*} (F : Type*) [CommRing R] [IsDomain R] [Field F] [Algebra R F]
    [IsFractionRing R F] [AddCommGroup V] [Module R V] [Module F V] [IsScalarTower R F V]
    (s : R⁰) : IsUnit (algebraMap R (Module.End R V) s) := by
  have hne : algebraMap R F s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2
  rw [Module.End.isUnit_iff]
  constructor
  · intro x y h
    simp only [Module.algebraMap_end_apply] at h
    exact nzd_smul_injective F s h
  · intro y
    refine ⟨(algebraMap R F s)⁻¹ • y, ?_⟩
    rw [Module.algebraMap_end_apply, ← algebraMap_smul F (s : R), smul_smul,
      mul_inv_cancel₀ hne, one_smul]

theorem frame_to_proj (h : HasIntegralOrbitFrame R F G V) : HasProjectiveForm R F G V := by
  classical
  obtain ⟨n, v, φ, hint, hrec⟩ := h
  choose r hr using hint
  letI := restrictedGroupModule R F G V
  letI := restrictedGroupTower R F G V
  let α : (Fin n → MonoidAlgebra R G) →ₗ[MonoidAlgebra R G] V :=
    Fintype.linearCombination (MonoidAlgebra R G) v
  let L := LinearMap.range α
  have hL : ∀ y ∈ L, ∀ i (g : G),
      φ i (MonoidAlgebra.of F G g • y) ∈ Set.range (algebraMap R F) := by
    rintro y ⟨c, rfl⟩ i g
    refine ⟨∑ j, ∑ h : G, (c j).coeff h * r i j (g * h), ?_⟩
    simp only [α, Fintype.linearCombination_apply, restricted_smul, Finset.smul_sum,
      of_smul_smulR, of_smul_of_smul, map_sum, LinearMap.map_smul_of_tower, map_mul, hr,
      Algebra.smul_def]
  have hvL : ∀ i, v i ∈ L := fun i =>
    ⟨Pi.single i 1, by simp [α, Fintype.linearCombination_apply_single]⟩
  have hgvL : ∀ i (g : G), MonoidAlgebra.of F G g • v i ∈ L := fun i g => by
    rw [← restricted_of_smul (R := R)]
    exact L.smul_mem _ (hvL i)
  have inj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  let lift : F → R := fun z => if hz : z ∈ Set.range (algebraMap R F) then hz.choose else 0
  have hlift : ∀ z ∈ Set.range (algebraMap R F), algebraMap R F (lift z) = z := by
    intro z hz
    simp only [lift, dif_pos hz]
    exact hz.choose_spec
  let βf : V → Fin n → MonoidAlgebra R G := fun x i =>
    MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm
      (fun g => lift (φ i (MonoidAlgebra.of F G g⁻¹ • x))))
  have hkey : ∀ x ∈ L, ∀ i (g : G),
      algebraMap R F ((βf x i).coeff g) = φ i (MonoidAlgebra.of F G g⁻¹ • x) := by
    intro x hx i g
    exact hlift _ (hL x hx i g⁻¹)
  have hext : ∀ a b : MonoidAlgebra R G,
      (∀ g, algebraMap R F (a.coeff g) = algebraMap R F (b.coeff g)) → a = b := by
    intro a b hab
    rw [← MonoidAlgebra.coeff_inj]
    ext g
    exact inj (hab g)
  have hadd : ∀ x ∈ L, ∀ y ∈ L, βf (x + y) = βf x + βf y := by
    intro x hx y hy
    funext i
    apply hext
    intro g
    rw [Pi.add_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply, map_add,
      hkey _ (L.add_mem hx hy), hkey _ hx, hkey _ hy, smul_add, map_add]
  have hsmulR : ∀ x ∈ L, ∀ c : R, βf (c • x) = c • βf x := by
    intro x hx c
    funext i
    apply hext
    intro g
    rw [Pi.smul_apply, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, map_mul,
      hkey _ (L.smul_of_tower_mem c hx), hkey _ hx, of_smul_smulR,
      LinearMap.map_smul_of_tower, Algebra.smul_def]
  have hof : ∀ x ∈ L, ∀ m : G,
      βf (MonoidAlgebra.of R G m • x) = MonoidAlgebra.of R G m • βf x := by
    intro x hx m
    funext i
    apply hext
    intro g
    have hc : (MonoidAlgebra.of R G m * βf x i).coeff g = (βf x i).coeff (m⁻¹ * g) := by
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single_mul_apply, one_mul]
    rw [Pi.smul_apply, smul_eq_mul, hc, hkey _ hx i, hkey _ (L.smul_mem _ hx) i,
      restricted_of_smul, of_smul_of_smul, mul_inv_rev, inv_inv]
  have hsmul : ∀ (a : MonoidAlgebra R G), ∀ x ∈ L, βf (a • x) = a • βf x := by
    intro a
    induction a using MonoidAlgebra.induction_on with
    | of m => exact fun x hx => hof x hx m
    | add a b ha hb =>
      intro x hx
      rw [add_smul, hadd _ (L.smul_mem _ hx) _ (L.smul_mem _ hx), ha x hx, hb x hx, add_smul]
    | smul c a ha =>
      intro x hx
      rw [smul_assoc, hsmulR _ (L.smul_mem _ hx), ha x hx, smul_assoc]
  let β : L →ₗ[MonoidAlgebra R G] (Fin n → MonoidAlgebra R G) :=
    { toFun := fun y => βf y
      map_add' := fun x y => hadd x x.2 y y.2
      map_smul' := fun a x => hsmul a x x.2 }
  have hαβ : ∀ y ∈ L, α (βf y) = y := by
    intro y hy
    conv_rhs => rw [← hrec y]
    simp only [α, Fintype.linearCombination_apply, restricted_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => ?_
    rw [← algebraMap_smul F, hkey _ hy]
  refine ⟨L, Module.Finite.of_surjective α.rangeRestrict (LinearMap.surjective_rangeRestrict α),
    Module.Projective.of_split β α.rangeRestrict ?_, ?_⟩
  · ext y : 1
    apply Subtype.ext
    exact hαβ y y.2
  · constructor
    · exact nzd_isUnit F
    · intro y
      obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite R⁰
        (fun p : Fin n × G => φ p.1 (MonoidAlgebra.of F G p.2⁻¹ • y)) (S := F)
      choose a ha using hb
      let z : V := ∑ i, ∑ g : G, a (i, g) • (MonoidAlgebra.of F G g • v i)
      have hz : z ∈ L :=
        L.sum_mem fun i _ => L.sum_mem fun g _ => L.smul_of_tower_mem _ (hgvL i g)
      refine ⟨(⟨z, hz⟩, b), ?_⟩
      show (b : R) • y = z
      conv_lhs => rw [← hrec y]
      simp only [z, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => ?_
      rw [← smul_assoc, ← algebraMap_smul F (a (i, g)), ha (i, g)]
    · intro x₁ x₂ h
      refine ⟨1, ?_⟩
      rw [one_smul, one_smul]
      exact Subtype.ext h

theorem proj_to_frame (h : HasProjectiveForm R F G V) : HasIntegralOrbitFrame R F G V := by
  classical
  letI := restrictedGroupModule R F G V
  letI := restrictedGroupTower R F G V
  obtain ⟨L, hfin, hproj, hloc⟩ := h
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' (MonoidAlgebra R G) L
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  let w : Fin n → L := fun i => π (fun j => if i = j then 1 else 0)
  let c1 : MonoidAlgebra R G →ₗ[R] R :=
    { toFun := fun a => a.coeff 1
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }
  let ψ : Fin n → (L →ₗ[R] R) := fun i =>
    c1 ∘ₗ (LinearMap.proj (R := R) i) ∘ₗ (s.restrictScalars R)
  have hψ : ∀ (x : L) (i : Fin n) (g : G),
      (s x i).coeff g = ψ i (MonoidAlgebra.of R G g⁻¹ • x) := by
    intro x i g
    show _ = (s (MonoidAlgebra.of R G g⁻¹ • x) i).coeff 1
    rw [map_smul, Pi.smul_apply, smul_eq_mul, MonoidAlgebra.of_apply,
      MonoidAlgebra.coeff_single_mul_apply, one_mul, inv_inv, mul_one]
  have hrecL : ∀ x : L, (x : V) = ∑ i, ∑ g : G,
      ψ i (MonoidAlgebra.of R G g⁻¹ • x) • (MonoidAlgebra.of F G g • (w i : V)) := by
    intro x
    have h1 : π (s x) = x := LinearMap.congr_fun hs x
    calc (x : V) = ((π (s x) : L) : V) := by rw [h1]
      _ = ∑ i, (s x i • (w i : V)) := by
        rw [LinearMap.pi_apply_eq_sum_univ π (s x)]
        simp only [w, Submodule.coe_sum, Submodule.coe_smul]
      _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [restricted_smul]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [hψ]
  haveI : IsLocalizedModule R⁰ (L.subtype.restrictScalars R) := hloc
  have hunits : ∀ x : R⁰, IsUnit (algebraMap R (Module.End R F) x) :=
    IsLocalizedModule.map_units (Algebra.linearMap R F)
  let φ : Fin n → (V →ₗ[F] F) := fun i =>
    (IsLocalizedModule.lift R⁰ (L.subtype.restrictScalars R) (Algebra.linearMap R F ∘ₗ ψ i)
      hunits).extendScalarsOfIsLocalization R⁰ F
  have hφ : ∀ i (x : L), φ i (x : V) = algebraMap R F (ψ i x) := fun i x =>
    IsLocalizedModule.lift_apply R⁰ (L.subtype.restrictScalars R) _ hunits x
  have hgL : ∀ (g : G) (x : L),
      MonoidAlgebra.of F G g • (x : V) = ((MonoidAlgebra.of R G g • x : L) : V) := by
    intro g x
    rw [Submodule.coe_smul, restricted_of_smul]
  refine ⟨n, fun i => (w i : V), φ, ?_, ?_⟩
  · intro i j g
    rw [hgL, hφ]
    exact ⟨_, rfl⟩
  · intro x
    obtain ⟨⟨l, b⟩, hb⟩ := IsLocalizedModule.surj R⁰ (L.subtype.restrictScalars R) x
    have hb' : (b : R) • x = (l : V) := hb
    apply nzd_smul_injective F b
    simp only
    rw [hb', hrecL l, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← smul_assoc, ← LinearMap.map_smul_of_tower, ← of_smul_smulR (R := R) (F := F), hb', hgL, hφ,
      algebraMap_smul]

end Main

end OMA.W5mo499901

theorem OMA.solution : type_of% @OMA.S_mo_499901.main := by
  intros
  exact ⟨OMA.W5mo499901.proj_to_frame, OMA.W5mo499901.frame_to_proj⟩
