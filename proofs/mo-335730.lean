import OMAStatements.S_mo_335730

/-!
# Proof of MathOverflow 335730: Equivalence from a tilting module

We prove all three parts of `OMA.S_mo_335730.main`:
1. Covariant functoriality of `DHom k A T` and preservation of short exact sequences
   on which `Hom_A(-, T)` is right-exact, using `LinearMap.dualMap_injective_of_surjective`,
   `LinearMap.range_dualMap_eq_dualAnnihilator_ker`, and
   `LinearMap.ker_dualMap_eq_dualAnnihilator_range`.
2. Explicit `k`-linear equivalence `DHom k A T (Fin n → T) ≃ₗ[k] (Fin n → D(End_A(T)))`
   and transport of `InCoresol1` to `InDCoresol1`.
3. Concrete APR tilting module `T_APR k = ModP k × ModS0 k` over `T2 k`:
   exactness of `0 → ModS1 k → ModP k → ModS0 k → 0`, explicit ring isomorphism
   `Module.End (T2 k) (T_APR k) ≃+* T2 k`, `Ext¹`-vanishing (surjectivity of `iotaP^*`
   into `T_APR k`), exactness of `DHom k (T2 k) (T_APR k)`, and non-surjectivity of
   `iotaP^*` into `ModS1 k`.
-/

namespace OMA.P_mo_335730

open OMA.S_mo_335730

/-! ### Section 1: Part (1) — Functoriality and exactness of `DHom` -/

private lemma dhom_functor_and_exact
    (k A : Type) [Field k] [Ring A] [Algebra k A]
    (T : Type) [AddCommGroup T] [Module A T] [Module k T] [IsScalarTower k A T] :
    (∀ (M : Type) [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M],
      DHom.map k A T (LinearMap.id : M →ₗ[A] M) = LinearMap.id) ∧
    (∀ (M₁ M₂ M₃ : Type)
      [AddCommGroup M₁] [Module A M₁] [Module k M₁] [IsScalarTower k A M₁]
      [AddCommGroup M₂] [Module A M₂] [Module k M₂] [IsScalarTower k A M₂]
      [AddCommGroup M₃] [Module A M₃] [Module k M₃] [IsScalarTower k A M₃]
      (f : M₁ →ₗ[A] M₂) (g : M₂ →ₗ[A] M₃),
      DHom.map k A T (g.comp f) = (DHom.map k A T g).comp (DHom.map k A T f)) ∧
    (∀ (M₁ M₂ M₃ : Type)
      [AddCommGroup M₁] [Module A M₁] [Module k M₁] [IsScalarTower k A M₁]
      [AddCommGroup M₂] [Module A M₂] [Module k M₂] [IsScalarTower k A M₂]
      [AddCommGroup M₃] [Module A M₃] [Module k M₃] [IsScalarTower k A M₃]
      (f : M₁ →ₗ[A] M₂) (g : M₂ →ₗ[A] M₃),
      Function.Injective f →
      LinearMap.range f = LinearMap.ker g →
      Function.Surjective g →
      Function.Surjective (homPrecomp k A T f) →
      Function.Injective (DHom.map k A T f) ∧
      LinearMap.range (DHom.map k A T f) = LinearMap.ker (DHom.map k A T g) ∧
      Function.Surjective (DHom.map k A T g)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro M _ _ _ _
    have hid : homPrecomp k A T (LinearMap.id : M →ₗ[A] M) = LinearMap.id := by
      ext φ x; rfl
    simp only [DHom.map, hid, LinearMap.dualMap_id]
    apply LinearMap.ext; intro _; rfl
  · intro M₁ M₂ M₃ _ _ _ _ _ _ _ _ _ _ _ _ f g
    have hcomp : homPrecomp k A T (g.comp f) =
        (homPrecomp k A T f).comp (homPrecomp k A T g) := by
      ext φ x; rfl
    rw [DHom.map, DHom.map, DHom.map, hcomp, ← LinearMap.dualMap_comp_dualMap]
    apply LinearMap.ext; intro _; rfl
  · intro M₁ M₂ M₃ _ _ _ _ _ _ _ _ _ _ _ _ f g _ hfg hg_surj hf_hom_surj
    have hg_hom_inj : Function.Injective (homPrecomp k A T g) := by
      intro φ₁ φ₂ hφ
      ext y
      obtain ⟨x, rfl⟩ := hg_surj y
      exact congrArg (fun (ψ : M₂ →ₗ[A] T) => ψ x) hφ
    have h_hom_exact : LinearMap.range (homPrecomp k A T g) = LinearMap.ker (homPrecomp k A T f) := by
      ext φ
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨ψ, rfl⟩
        ext x
        change ψ (g (f x)) = 0
        have hx : f x ∈ LinearMap.range f := ⟨x, rfl⟩
        rw [hfg, LinearMap.mem_ker] at hx
        rw [hx, map_zero]
      · intro hφ
        have hker : ∀ y, g y = 0 → φ y = 0 := by
          intro y hy
          have hy' : y ∈ LinearMap.ker g := hy
          rw [← hfg, LinearMap.mem_range] at hy'
          obtain ⟨x, rfl⟩ := hy'
          exact congrArg (fun (ψ : M₁ →ₗ[A] T) => ψ x) hφ
        have hwell : ∀ y₁ y₂, g y₁ = g y₂ → φ y₁ = φ y₂ := by
          intro y₁ y₂ heq
          have hsub : g (y₁ - y₂) = 0 := by rw [map_sub, heq, sub_self]
          exact sub_eq_zero.mp (by rw [← map_sub]; exact hker (y₁ - y₂) hsub)
        refine ⟨
          { toFun := fun z => φ (Classical.choose (hg_surj z))
            map_add' := fun z₁ z₂ => by
              rw [← map_add]
              apply hwell
              rw [map_add, Classical.choose_spec (hg_surj (z₁ + z₂)),
                Classical.choose_spec (hg_surj z₁), Classical.choose_spec (hg_surj z₂)]
            map_smul' := fun a z => by
              rw [← map_smul]
              apply hwell
              rw [map_smul, Classical.choose_spec (hg_surj (a • z)),
                Classical.choose_spec (hg_surj z)]; rfl }, ?_⟩
        ext y
        change φ (Classical.choose (hg_surj (g y))) = φ y
        apply hwell
        exact Classical.choose_spec (hg_surj (g y))
    refine ⟨LinearMap.dualMap_injective_of_surjective hf_hom_surj, ?_, ?_⟩
    · ext y
      change y ∈ LinearMap.range (homPrecomp k A T f).dualMap ↔
        y ∈ LinearMap.ker (homPrecomp k A T g).dualMap
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,
        LinearMap.ker_dualMap_eq_dualAnnihilator_range, h_hom_exact]
    · intro y
      let y' : Module.Dual k (M₃ →ₗ[A] T) := y
      have hy : y' ∈ (⊥ : Subspace k (M₃ →ₗ[A] T)).dualAnnihilator := by
        rw [Submodule.dualAnnihilator_bot]; trivial
      rw [← LinearMap.ker_eq_bot.mpr hg_hom_inj,
        ← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hy
      obtain ⟨w, hw⟩ := hy
      exact ⟨w, hw⟩

/-! ### Section 2: Part (2) — `DHom` on `Fin n → T` and `InCoresol1 → InDCoresol1` -/

private noncomputable def homPiToEnd
    (k A : Type) [Field k] [Ring A] [Algebra k A]
    (T : Type) [AddCommGroup T] [Module A T] [Module k T] [IsScalarTower k A T]
    (n : ℕ) :
    ((Fin n → T) →ₗ[A] T) ≃ₗ[k] (Fin n → Module.End A T) where
  toFun φ i :=
    { toFun := fun t => φ (Pi.single i t)
      map_add' := fun t₁ t₂ => by rw [Pi.single_add, map_add]
      map_smul' := fun a t => by rw [Pi.single_smul, map_smul]; rfl }
  map_add' φ₁ φ₂ := by ext i t; rfl
  map_smul' c φ := by ext i t; rfl
  invFun ψ :=
    { toFun := fun v => ∑ i : Fin n, (ψ i) (v i)
      map_add' := fun v₁ v₂ => by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum] }
  left_inv φ := by
    apply LinearMap.ext; intro v
    have hv : v = ∑ i : Fin n, Pi.single i (v i) := (Finset.univ_sum_single v).symm
    conv_rhs => rw [hv]
    rw [map_sum]
    rfl
  right_inv ψ := by
    funext i; apply LinearMap.ext; intro t
    change (∑ j : Fin n, (ψ j) (Pi.single (M := fun _ => T) i t j)) = (ψ i) t
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

private noncomputable def dualPiEquiv
    (k B : Type) [Field k] [AddCommGroup B] [Module k B] (n : ℕ) :
    Module.Dual k (Fin n → B) ≃ₗ[k] (Fin n → Module.Dual k B) where
  toFun φ i :=
    { toFun := fun b => φ (Pi.single i b)
      map_add' := fun b₁ b₂ => by rw [Pi.single_add, map_add]
      map_smul' := fun c b => by rw [Pi.single_smul, map_smul]; rfl }
  map_add' _ _ := by ext i b; rfl
  map_smul' _ _ := by ext i b; rfl
  invFun ψ :=
    { toFun := fun v => ∑ i : Fin n, (ψ i) (v i)
      map_add' := fun v₁ v₂ => by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum] }
  left_inv φ := by
    apply LinearMap.ext; intro v
    have hv : v = ∑ i : Fin n, Pi.single i (v i) := (Finset.univ_sum_single v).symm
    conv_rhs => rw [hv]
    rw [map_sum]
    rfl
  right_inv ψ := by
    funext i; apply LinearMap.ext; intro b
    change (∑ j : Fin n, (ψ j) (Pi.single (M := fun _ => B) i b j)) = (ψ i) b
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

private noncomputable def dhomPiEquiv
    (k A : Type) [Field k] [Ring A] [Algebra k A]
    (T : Type) [AddCommGroup T] [Module A T] [Module k T] [IsScalarTower k A T]
    (n : ℕ) :
    DHom k A T (Fin n → T) ≃ₗ[k] (Fin n → Module.Dual k (Module.End A T)) :=
  (homPiToEnd k A T n).symm.dualMap.trans (dualPiEquiv k (Module.End A T) n)

private lemma dhom_coresol_theorem
    (k A : Type) [Field k] [Ring A] [Algebra k A]
    (T : Type) [AddCommGroup T] [Module A T] [Module k T] [IsScalarTower k A T] :
    (∀ n : ℕ, Nonempty (DHom k A T (Fin n → T) ≃ₗ[k] (Fin n → Module.Dual k (Module.End A T)))) ∧
    (∀ (X : Type) [AddCommGroup X] [Module A X] [Module k X] [IsScalarTower k A X],
      InCoresol1 k A T X → InDCoresol1 k (Module.End A T) (DHom k A T X)) := by
  refine ⟨fun n => ⟨dhomPiEquiv k A T n⟩, ?_⟩
  intro X _ _ _ _ ⟨n₀, n₁, ι, π, hι_inj, hιπ, hπ_surj, hι_hom⟩
  have hex := (dhom_functor_and_exact k A T).2.2 X (Fin n₀ → T) (Fin n₁ → T)
    ι π hι_inj hιπ hπ_surj hι_hom
  let e₀ := dhomPiEquiv k A T n₀
  let e₁ := dhomPiEquiv k A T n₁
  let η : DHom k A T X →ₗ[k] (Fin n₀ → Module.Dual k (Module.End A T)) :=
    e₀.toLinearMap.comp (DHom.map k A T ι)
  let d : (Fin n₀ → Module.Dual k (Module.End A T)) →ₗ[k]
      (Fin n₁ → Module.Dual k (Module.End A T)) :=
    e₁.toLinearMap.comp ((DHom.map k A T π).comp e₀.symm.toLinearMap)
  refine ⟨n₀, n₁, η, d, ?_, ?_, ?_⟩
  · exact e₀.injective.comp hex.1
  · ext y
    simp only [η, d, LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    constructor
    · rintro ⟨x, rfl⟩
      rw [e₀.symm_apply_apply]
      have hx : DHom.map k A T ι x ∈ LinearMap.range (DHom.map k A T ι) := ⟨x, rfl⟩
      rw [hex.2.1, LinearMap.mem_ker] at hx
      rw [hx, map_zero]
    · intro hy
      have hy' : DHom.map k A T π (e₀.symm y) = 0 := e₁.injective (by simpa using hy)
      have hmem : e₀.symm y ∈ LinearMap.ker (DHom.map k A T π) := hy'
      rw [← hex.2.1, LinearMap.mem_range] at hmem
      obtain ⟨x, hx⟩ := hmem
      refine ⟨x, ?_⟩
      rw [hx, e₀.apply_symm_apply]
  · exact e₁.surjective.comp (hex.2.2.comp e₀.symm.surjective)

/-! ### Section 3: Part (3) — Concrete APR tilting module `T_APR k` over `T2 k` -/

private lemma exact_S1_P_S0 (k : Type) [Field k] :
    Function.Injective (iotaP k) ∧
    LinearMap.range (iotaP k) = LinearMap.ker (piP k) ∧
    Function.Surjective (piP k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    have h1 := congrFun (congrArg ModP.val hab) 1
    exact congrArg ModS1.mk h1
  · ext v
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨a, rfl⟩
      rfl
    · intro hv
      have hv0 : v.val 0 = 0 := congrArg ModS0.val hv
      refine ⟨⟨v.val 1⟩, ?_⟩
      apply congrArg ModP.mk
      funext i
      fin_cases i
      · exact hv0.symm
      · rfl
  · intro b
    refine ⟨⟨![b.val, 0]⟩, rfl⟩

private lemma modP_smul_val {k : Type} [Field k] (c : k) (x : ModP k) :
    (c • x).val = c • x.val := rfl
private lemma modP_add_val {k : Type} [Field k] (x y : ModP k) :
    (x + y).val = x.val + y.val := rfl
private lemma modP_t2_smul_val {k : Type} [Field k] (M : T2 k) (x : ModP k) :
    (M • x).val = M.1.mulVec x.val := rfl
private lemma modS0_smul_val {k : Type} [Field k] (c : k) (x : ModS0 k) :
    (c • x).val = c * x.val := rfl
private lemma modP_zero_val {k : Type} [Field k] (i : Fin 2) : (0 : ModP k).val i = 0 := rfl
private lemma modS0_add_val {k : Type} [Field k] (x y : ModS0 k) :
    (x + y).val = x.val + y.val := rfl

private lemma endTAPR_aux (k : Type) [Field k] (φ : Module.End (T2 k) (T_APR k)) :
    (φ ((⟨![1, 0]⟩ : ModP k), (0 : ModS0 k))).1.val 1 = 0 ∧
    (φ ((0 : ModP k), (⟨1⟩ : ModS0 k))).1 = 0 := by
  let e0 : T2 k := ⟨!![1, 0; 0, 0], rfl⟩
  let e10 : T2 k := ⟨!![0, 0; 1, 0], rfl⟩
  have he0p : e0 • ((⟨![1, 0]⟩ : ModP k), (0 : ModS0 k)) =
      ((⟨![1, 0]⟩ : ModP k), (0 : ModS0 k)) := by
    apply Prod.ext
    · apply congrArg ModP.mk; funext i; fin_cases i <;>
        simp [e0, Matrix.mulVec, dotProduct]; try rfl
    · apply congrArg ModS0.mk; change (1 : k) * 0 = 0; simp
  have hφp0 : e0 • φ ((⟨![1, 0]⟩ : ModP k), (0 : ModS0 k)) =
      φ ((⟨![1, 0]⟩ : ModP k), (0 : ModS0 k)) := by
    rw [← map_smul, he0p]
  have h1 : (φ ((⟨![1, 0]⟩ : ModP k), (0 : ModS0 k))).1.val 1 = 0 := by
    have h := congrFun (congrArg ModP.val (congrArg Prod.fst hφp0)) 1
    change (e0.1.mulVec (φ ((⟨![1, 0]⟩ : ModP k), (0 : ModS0 k))).1.val) 1 = _ at h
    simpa [e0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h.symm
  have he0s : e0 • ((0 : ModP k), (⟨1⟩ : ModS0 k)) =
      ((0 : ModP k), (⟨1⟩ : ModS0 k)) := by
    apply Prod.ext
    · apply congrArg ModP.mk; funext i; fin_cases i <;>
        simp [e0, Matrix.mulVec, dotProduct]; try rfl
    · apply congrArg ModS0.mk; change (1 : k) * 1 = 1; simp
  have he10s : e10 • ((0 : ModP k), (⟨1⟩ : ModS0 k)) = 0 := by
    apply Prod.ext
    · apply congrArg ModP.mk; funext i; fin_cases i <;>
        simp [e10, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; try rfl
    · apply congrArg ModS0.mk; change (0 : k) * 1 = 0; simp
  have hφs_e0 : e0 • φ ((0 : ModP k), (⟨1⟩ : ModS0 k)) =
      φ ((0 : ModP k), (⟨1⟩ : ModS0 k)) := by
    rw [← map_smul, he0s]
  have hφs_e10 : e10 • φ ((0 : ModP k), (⟨1⟩ : ModS0 k)) = 0 := by
    rw [← map_smul, he10s, map_zero]
  have hs0 : (φ ((0 : ModP k), (⟨1⟩ : ModS0 k))).1.val 0 = 0 := by
    have h := congrFun (congrArg ModP.val (congrArg Prod.fst hφs_e10)) 1
    change (e10.1.mulVec (φ ((0 : ModP k), (⟨1⟩ : ModS0 k))).1.val) 1 = 0 at h
    simpa [e10, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  have hs1 : (φ ((0 : ModP k), (⟨1⟩ : ModS0 k))).1.val 1 = 0 := by
    have h := congrFun (congrArg ModP.val (congrArg Prod.fst hφs_e0)) 1
    change (e0.1.mulVec (φ ((0 : ModP k), (⟨1⟩ : ModS0 k))).1.val) 1 = _ at h
    simpa [e0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h.symm
  refine ⟨h1, ?_⟩
  apply congrArg ModP.mk
  funext i; fin_cases i
  · exact hs0
  · exact hs1

private def endTAPRToT2 (k : Type) [Field k] :
    Module.End (T2 k) (T_APR k) ≃+* T2 k where
  toFun φ :=
    ⟨!![(φ ((⟨![1, 0]⟩ : ModP k), (0 : ModS0 k))).1.val 0, 0;
        (φ ((⟨![1, 0]⟩ : ModP k), (0 : ModS0 k))).2.val,
        (φ ((0 : ModP k), (⟨1⟩ : ModS0 k))).2.val], rfl⟩
  invFun M :=
    { toFun := fun p =>
        (M.1 0 0 • p.1, ⟨M.1 1 0 * p.1.val 0 + M.1 1 1 * p.2.val⟩)
      map_add' := fun p q => by
        apply Prod.ext
        · exact smul_add (M.1 0 0) p.1 q.1
        · apply congrArg ModS0.mk
          change M.1 1 0 * (p.1.val 0 + q.1.val 0) + M.1 1 1 * (p.2.val + q.2.val) =
            (M.1 1 0 * p.1.val 0 + M.1 1 1 * p.2.val) +
            (M.1 1 0 * q.1.val 0 + M.1 1 1 * q.2.val)
          ring
      map_smul' := fun N p => by
        have hN : N.1 0 1 = 0 := N.2
        apply Prod.ext
        · apply congrArg ModP.mk
          funext i
          fin_cases i <;>
          · change M.1 0 0 * (N.1.mulVec p.1.val _) = N.1.mulVec (M.1 0 0 • p.1.val) _
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hN]
            ring
        · apply congrArg ModS0.mk
          change M.1 1 0 * (N.1.mulVec p.1.val 0) + M.1 1 1 * (N.1 0 0 * p.2.val) =
            N.1 0 0 * (M.1 1 0 * p.1.val 0 + M.1 1 1 * p.2.val)
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hN]
          ring }
  left_inv φ := by
    have ⟨_, hs⟩ := endTAPR_aux k φ
    apply LinearMap.ext; intro p
    have hMp : (⟨!![p.1.val 0, 0; p.1.val 1, 0], rfl⟩ : T2 k) •
        ((⟨![1, 0]⟩ : ModP k), (0 : ModS0 k)) +
        p.2.val • ((0 : ModP k), (⟨1⟩ : ModS0 k)) = p := by
      apply Prod.ext
      · apply congrArg ModP.mk
        funext i; fin_cases i <;> (simp [modP_t2_smul_val]; try exact modP_zero_val _)
      · apply congrArg ModS0.mk
        change p.1.val 0 * 0 + p.2.val * 1 = p.2.val; ring
    apply Prod.ext
    · conv_rhs => rw [← hMp, map_add, map_smul, LinearMap.map_smul_of_tower]
      apply congrArg ModP.mk; funext i
      have hs0 : (φ ((0 : ModP k), (⟨1⟩ : ModS0 k))).1.val 0 = 0 :=
        congrFun (congrArg ModP.val hs) 0
      have hs1 : (φ ((0 : ModP k), (⟨1⟩ : ModS0 k))).1.val 1 = 0 :=
        congrFun (congrArg ModP.val hs) 1
      fin_cases i
      · simp [modP_smul_val, modP_t2_smul_val, dotProduct, Fin.sum_univ_two, hs0]
        ring
      · simp [modP_smul_val, modP_t2_smul_val, dotProduct, Fin.sum_univ_two, hs1]
        ring
    · conv_rhs => rw [← hMp, map_add, map_smul, LinearMap.map_smul_of_tower]
      apply congrArg ModS0.mk
      change (φ ((⟨![1, 0]⟩ : ModP k), (0 : ModS0 k))).2.val * p.1.val 0 +
          (φ ((0 : ModP k), (⟨1⟩ : ModS0 k))).2.val * p.2.val =
        p.1.val 0 * (φ ((⟨![1, 0]⟩ : ModP k), (0 : ModS0 k))).2.val +
          p.2.val * (φ ((0 : ModP k), (⟨1⟩ : ModS0 k))).2.val
      ring
  right_inv M := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j
    · change M.1 0 0 * 1 = M.1 0 0; simp
    · exact M.2.symm
    · change M.1 1 0 * 1 + M.1 1 1 * 0 = M.1 1 0; simp
    · change M.1 1 0 * 0 + M.1 1 1 * 1 = M.1 1 1; simp
  map_mul' φ ψ := by
    have ⟨hψ1, hψs⟩ := endTAPR_aux k ψ
    have ⟨_, hφs⟩ := endTAPR_aux k φ
    have hψp_decomp : ψ ((⟨![1, 0]⟩ : ModP k), (0 : ModS0 k)) =
        (ψ ((⟨![1, 0]⟩ : ModP k), (0 : ModS0 k))).1.val 0 •
          ((⟨![1, 0]⟩ : ModP k), (0 : ModS0 k)) +
        (ψ ((⟨![1, 0]⟩ : ModP k), (0 : ModS0 k))).2.val •
          ((0 : ModP k), (⟨1⟩ : ModS0 k)) := by
      apply Prod.ext
      · apply congrArg ModP.mk; funext i; fin_cases i
        · change (ψ ((⟨![1, 0]⟩ : ModP k), (0 : ModS0 k))).1.val 0 =
            (ψ ((⟨![1, 0]⟩ : ModP k), (0 : ModS0 k))).1.val 0 * 1 +
            (ψ ((⟨![1, 0]⟩ : ModP k), (0 : ModS0 k))).2.val * 0
          ring
        · simp [modP_smul_val, hψ1]; rfl
      · apply congrArg ModS0.mk
        change (ψ ((⟨![1, 0]⟩ : ModP k), (0 : ModS0 k))).2.val =
          (ψ ((⟨![1, 0]⟩ : ModP k), (0 : ModS0 k))).1.val 0 * 0 +
          (ψ ((⟨![1, 0]⟩ : ModP k), (0 : ModS0 k))).2.val * 1
        ring
    have hψs_decomp : ψ ((0 : ModP k), (⟨1⟩ : ModS0 k)) =
        (ψ ((0 : ModP k), (⟨1⟩ : ModS0 k))).2.val •
          ((0 : ModP k), (⟨1⟩ : ModS0 k)) := by
      apply Prod.ext
      · rw [hψs]; apply congrArg ModP.mk; funext i; fin_cases i <;>
          change (0 : k) = (ψ ((0 : ModP k), (⟨1⟩ : ModS0 k))).2.val * 0 <;> ring
      · apply congrArg ModS0.mk
        change (ψ ((0 : ModP k), (⟨1⟩ : ModS0 k))).2.val =
          (ψ ((0 : ModP k), (⟨1⟩ : ModS0 k))).2.val * 1
        ring
    have hφs0 : (φ ((0 : ModP k), (⟨1⟩ : ModS0 k))).1.val 0 = 0 :=
      congrFun (congrArg ModP.val hφs) 0
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j
    · change (φ (ψ ((⟨![1, 0]⟩ : ModP k), (0 : ModS0 k)))).1.val 0 = _
      conv_lhs => rw [hψp_decomp, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
      simp [modP_smul_val, modP_add_val, Matrix.mul_apply, Fin.sum_univ_two, hφs0, mul_comm]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · change (φ (ψ ((⟨![1, 0]⟩ : ModP k), (0 : ModS0 k)))).2.val = _
      conv_lhs => rw [hψp_decomp, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
      rw [Subring.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [modS0_smul_val, modS0_add_val, Prod.smul_snd, Prod.snd_add]
      dsimp
      ring
    · change (φ (ψ ((0 : ModP k), (⟨1⟩ : ModS0 k)))).2.val = _
      conv_lhs => rw [hψs_decomp, LinearMap.map_smul_of_tower]
      rw [Subring.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Prod.smul_snd, modS0_smul_val]
      dsimp
      ring
  map_add' φ ψ := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · change (0 : k) = 0 + 0; simp
    · rfl
    · rfl

private lemma concrete_apr_tilting (k : Type) [Field k] :
    Function.Injective (iotaP k) ∧
    LinearMap.range (iotaP k) = LinearMap.ker (piP k) ∧
    Function.Surjective (piP k) ∧
    Nonempty (Module.End (T2 k) (T_APR k) ≃+* T2 k) ∧
    Function.Surjective (homPrecomp k (T2 k) (T_APR k) (iotaP k)) ∧
    Function.Injective (DHom.map k (T2 k) (T_APR k) (iotaP k)) ∧
    LinearMap.range (DHom.map k (T2 k) (T_APR k) (iotaP k)) =
      LinearMap.ker (DHom.map k (T2 k) (T_APR k) (piP k)) ∧
    Function.Surjective (DHom.map k (T2 k) (T_APR k) (piP k)) ∧
    ¬ Function.Surjective (homPrecomp k (T2 k) (ModS1 k) (iotaP k)) := by
  have hex := exact_S1_P_S0 k
  have hsurj : Function.Surjective (homPrecomp k (T2 k) (T_APR k) (iotaP k)) := by
    intro g
    let e1 : T2 k := ⟨!![0, 0; 0, 1], rfl⟩
    have he1s : e1 • (⟨1⟩ : ModS1 k) = ⟨1⟩ := by
      apply congrArg ModS1.mk
      change (1 : k) * 1 = 1
      simp
    have hg1 : e1 • g ⟨1⟩ = g ⟨1⟩ := by rw [← map_smul, he1s]
    have hg1_0 : (g ⟨1⟩).1.val 0 = 0 := by
      have h := congrFun (congrArg ModP.val (congrArg Prod.fst hg1)) 0
      change ((e1.1).mulVec (g ⟨1⟩).1.val) 0 = (g ⟨1⟩).1.val 0 at h
      simpa [e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h.symm
    have hg1_2 : (g ⟨1⟩).2.val = 0 := by
      have h := congrArg ModS0.val (congrArg Prod.snd hg1)
      change (0 : k) * (g ⟨1⟩).2.val = _ at h
      simpa using h.symm
    let c : k := (g ⟨1⟩).1.val 1
    let G : ModP k →ₗ[T2 k] T_APR k :=
      { toFun := fun v => (c • v, 0)
        map_add' := fun v₁ v₂ => by
          apply Prod.ext
          · exact smul_add c v₁ v₂
          · simp
        map_smul' := fun M v => by
          apply Prod.ext
          · exact (smul_comm M c v).symm
          · simp }
    refine ⟨G, ?_⟩
    ext a
    · have ha : a = a.val • (⟨1⟩ : ModS1 k) := by
        apply congrArg ModS1.mk
        change a.val = a.val * 1; simp
      conv_rhs => rw [ha, LinearMap.map_smul_of_tower]
      apply congrArg ModP.mk
      funext i
      fin_cases i
      · change c * 0 = a.val * (g ⟨1⟩).1.val 0
        rw [hg1_0]; simp
      · change c * a.val = a.val * c
        ring
    · have ha : a = a.val • (⟨1⟩ : ModS1 k) := by
        apply congrArg ModS1.mk
        change a.val = a.val * 1; simp
      conv_rhs => rw [ha, LinearMap.map_smul_of_tower]
      apply congrArg ModS0.mk
      rw [hg1_2]; simp
  have hdhom := (dhom_functor_and_exact k (T2 k) (T_APR k)).2.2
    (ModS1 k) (ModP k) (ModS0 k) (iotaP k) (piP k) hex.1 hex.2.1 hex.2.2 hsurj
  have hnot : ¬ Function.Surjective (homPrecomp k (T2 k) (ModS1 k) (iotaP k)) := by
    intro hbad
    obtain ⟨f, hf⟩ := hbad LinearMap.id
    let e0 : T2 k := ⟨!![1, 0; 0, 0], rfl⟩
    let e10 : T2 k := ⟨!![0, 0; 1, 0], rfl⟩
    have he0v : e0 • (⟨![1, 0]⟩ : ModP k) = ⟨![1, 0]⟩ := by
      apply congrArg ModP.mk; funext i; fin_cases i <;> simp [e0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hf0 : f ⟨![1, 0]⟩ = 0 := by
      have h := congrArg (fun (x : ModS1 k) => e0 • x) (congrArg f he0v.symm)
      rw [← map_smul] at h
      have hz : e0 • f ⟨![1, 0]⟩ = 0 := by
        apply congrArg ModS1.mk
        change (0 : k) * (f ⟨![1, 0]⟩).val = 0
        simp
      rw [he0v] at h
      rw [hz] at h
      exact h
    have he10v : e10 • (⟨![1, 0]⟩ : ModP k) = ⟨![0, 1]⟩ := by
      apply congrArg ModP.mk; funext i; fin_cases i <;> simp [e10, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; try rfl
    have hf1 : f ⟨![0, 1]⟩ = 0 := by
      rw [← he10v, map_smul, hf0, smul_zero]
    have hid : f (iotaP k ⟨1⟩) = ⟨1⟩ :=
      congrArg (fun (φ : ModS1 k →ₗ[T2 k] ModS1 k) => φ ⟨1⟩) hf
    have h01 : iotaP k ⟨1⟩ = ⟨![0, 1]⟩ := rfl
    rw [h01, hf1] at hid
    exact one_ne_zero (congrArg ModS1.val hid).symm
  exact ⟨hex.1, hex.2.1, hex.2.2, ⟨endTAPRToT2 k⟩, hsurj, hdhom.1, hdhom.2.1, hdhom.2.2, hnot⟩

end OMA.P_mo_335730

theorem OMA.solution : type_of% @OMA.S_mo_335730.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k A _ _ _ T _ _ _
    exact OMA.P_mo_335730.dhom_functor_and_exact k A T
  · intro k A _ _ _ T _ _ _
    exact OMA.P_mo_335730.dhom_coresol_theorem k A T
  · intro k _
    exact OMA.P_mo_335730.concrete_apr_tilting k
