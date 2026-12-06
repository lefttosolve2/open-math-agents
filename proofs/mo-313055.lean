import OMAStatements.S_mo_313055

open CategoryTheory

universe u

private theorem finiteHom (k A : Type u) [Field k] [Ring A] [Algebra k A]
    (M N : ModuleCat.{u} A) [Module.Finite A M] :
    letI : Module k N := ModuleCat.moduleOfAlgebraModule N
    Module.Finite k N → Module.Finite k (M ⟶ N) := by
  letI : Module k N := ModuleCat.moduleOfAlgebraModule N
  intro hN
  letI : Module.Finite k N := hN
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := M)
  let evaluate : (M ⟶ N) →ₗ[k] (s → N) :=
    { toFun := fun f a => f.hom a.1
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply Module.Finite.of_injective evaluate
  intro f g h
  have hg : ∀ a ∈ s, f.hom a = g.hom a := fun a ha => congrFun h ⟨a, ha⟩
  apply ModuleCat.hom_ext
  ext y
  have hy : y ∈ Submodule.span A (↑s : Set M) := by
    rw [hs]
    exact Submodule.mem_top
  exact Submodule.span_induction (p := fun x _ => f.hom x = g.hom x)
    hg (by simp) (by intros; simp_all) (by intros; simp_all) hy

theorem OMA.solution : type_of% @OMA.S_mo_313055.main := by
  intro k A _ _ _ S L N P hP i p hp
  letI : Module k N := ModuleCat.moduleOfAlgebraModule N
  intro hN n
  have : Module.Finite A (P.complex.X n) := hP n
  have : Module.Finite k (P.complex.X n ⟶ N) := finiteHom k A (P.complex.X n) N hN
  let coboundary : (P.complex.X n ⟶ N) →ₗ[k] (P.complex.X (n+1) ⟶ N) :=
    { toFun := fun f => P.complex.d (n+1) n ≫ f
      map_add' := by intros; exact Preadditive.comp_add _ _ _ _ _ _
      map_smul' := by intros; exact Linear.comp_smul _ _ _ _ _ _ }
  let coc := LinearMap.ker coboundary
  let quotient : coc →ₗ[k] Abelian.Ext S N n :=
    { toFun := fun f => P.extMk f.1 (n+1) rfl (LinearMap.mem_ker.mp f.2)
      map_add' := fun f g => (P.add_extMk f.1 g.1 (n+1) rfl
        (LinearMap.mem_ker.mp f.2) (LinearMap.mem_ker.mp g.2)).symm
      map_smul' := by
        intro a f
        change P.extMk (a • f.1) (n+1) rfl _ = a • P.extMk f.1 (n+1) rfl _
        rw [Abelian.Ext.smul_eq_comp_mk₀, P.extMk_comp_mk₀]
        simp }
  have : Module.Finite k (Abelian.Ext S N n) :=
    Module.Finite.of_surjective quotient (by
      intro x
      obtain ⟨f, hf, he⟩ := P.extMk_surjective x (n+1) rfl
      exact ⟨⟨f, LinearMap.mem_ker.mpr hf⟩, he⟩)
  let f : Abelian.Ext L N n →ₗ[k] Abelian.Ext S N n :=
    (Abelian.Ext.mk₀ p).precompOfLinear k N (Nat.zero_add n)
  let g : Abelian.Ext S N n →ₗ[k] Abelian.Ext L N n :=
    (Abelian.Ext.mk₀ i).precompOfLinear k N (Nat.zero_add n)
  apply Module.Finite.of_injective f
  apply Function.LeftInverse.injective (g := g)
  intro x
  change (Abelian.Ext.mk₀ i).comp
    ((Abelian.Ext.mk₀ p).comp x (Nat.zero_add n)) (Nat.zero_add n) = x
  simp only [Abelian.Ext.mk₀_comp_mk₀_assoc, hp, Abelian.Ext.mk₀_id_comp]
