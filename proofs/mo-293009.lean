import OMAStatements.S_mo_293009
import Mathlib

-- Credit: @Oceanswave
/-! We prove the complex Schur lemma for commutative `ℂ`-algebras: every element `a : A` acts
on the nontrivial finite-dimensional `ℂ`-vector space `V` as a `ℂ`-linear endomorphism commuting
with the `A`-action, hence has an eigenvalue `μ : ℂ`. Its eigenspace is a nonzero `A`-submodule
and therefore all of `V`, so `a` acts by scalar multiplication by `μ`. Consequently any nonzero
complex line `ℂ ∙ v` is a nonzero `A`-submodule, forcing `ℂ ∙ v = ⊤` and `finrank ℂ V = 1`. -/

namespace OMA.RefutB43_mo_293009

private lemma smul_comm_complex {A V : Type} [CommRing A] [Algebra ℂ A]
    [AddCommGroup V] [Module ℂ V] [Module A V] [IsScalarTower ℂ A V]
    (a : A) (c : ℂ) (v : V) : a • (c • v) = c • (a • v) := by
  calc
    a • (c • v) = a • ((c • (1 : A)) • v) := by rw [smul_assoc, one_smul]
    _ = (a * (c • (1 : A))) • v := smul_smul a (c • (1 : A)) v
    _ = ((c • (1 : A)) * a) • v := by rw [mul_comm]
    _ = (c • (1 : A)) • (a • v) := (smul_smul (c • (1 : A)) a v).symm
    _ = c • (a • v) := by rw [smul_assoc, one_smul]

private lemma finrank_eq_one (A V : Type) [CommRing A] [Algebra ℂ A]
    [AddCommGroup V] [Module ℂ V] [Module A V] [IsScalarTower ℂ A V]
    [IsSimpleModule A V] [FiniteDimensional ℂ V] :
    Module.finrank ℂ V = 1 := by
  have : Nontrivial V := IsSimpleModule.nontrivial A V
  have hscalar : ∀ a : A, ∃ μ : ℂ, ∀ v : V, a • v = μ • v := by
    intro a
    let φ : Module.End ℂ V :=
      { toFun := fun v => a • v
        map_add' := smul_add a
        map_smul' := fun c v => by
          change a • (c • v) = c • (a • v)
          exact smul_comm_complex a c v }
    obtain ⟨μ, hμ⟩ := φ.exists_eigenvalue
    obtain ⟨v₀, hv₀⟩ := hμ.exists_hasEigenvector
    let E : Submodule A V :=
      { carrier := {v : V | a • v = μ • v}
        add_mem' := fun {x y} hx hy => by
          change a • x = μ • x at hx
          change a • y = μ • y at hy
          change a • (x + y) = μ • (x + y)
          rw [smul_add, smul_add, hx, hy]
        zero_mem' := by
          change a • (0 : V) = μ • (0 : V)
          rw [smul_zero, smul_zero]
        smul_mem' := fun b {x} hx => by
          change a • x = μ • x at hx
          change a • (b • x) = μ • (b • x)
          calc
            a • (b • x) = (a * b) • x := smul_smul a b x
            _ = (b * a) • x := by rw [mul_comm]
            _ = b • (a • x) := (smul_smul b a x).symm
            _ = b • (μ • x) := by rw [hx]
            _ = μ • (b • x) := smul_comm_complex b μ x }
    have hE_ne_bot : E ≠ ⊥ := by
      intro hbot
      have hmem : v₀ ∈ E := hv₀.apply_eq_smul
      rw [hbot, Submodule.mem_bot] at hmem
      exact hv₀.2 hmem
    have hE_top : E = ⊤ := (eq_bot_or_eq_top E).resolve_left hE_ne_bot
    refine ⟨μ, fun v => ?_⟩
    have hv : v ∈ E := by
      rw [hE_top]
      exact Submodule.mem_top
    exact hv
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let L : Submodule ℂ V := Submodule.span ℂ ({v} : Set V)
  let S : Submodule A V :=
    { carrier := (L : Set V)
      add_mem' := L.add_mem'
      zero_mem' := L.zero_mem'
      smul_mem' := fun a {x} hx => by
        obtain ⟨μ, hμ⟩ := hscalar a
        change a • x ∈ L
        rw [hμ x]
        exact L.smul_mem μ hx }
  have hS_ne_bot : S ≠ ⊥ := by
    intro hbot
    have hmem : v ∈ S := Submodule.mem_span_singleton_self v
    rw [hbot, Submodule.mem_bot] at hmem
    exact hv hmem
  have hS_top : S = ⊤ := (eq_bot_or_eq_top S).resolve_left hS_ne_bot
  have hL_top : L = ⊤ := by
    ext w
    constructor
    · intro _
      exact Submodule.mem_top
    · intro _
      have hw : w ∈ S := by
        rw [hS_top]
        exact Submodule.mem_top
      exact hw
  calc
    Module.finrank ℂ V = Module.finrank ℂ (⊤ : Submodule ℂ V) := (finrank_top ℂ V).symm
    _ = Module.finrank ℂ L := by rw [hL_top]
    _ = 1 := finrank_span_singleton hv

end OMA.RefutB43_mo_293009

theorem OMA.solution : type_of% @OMA.S_mo_293009.main :=
  OMA.RefutB43_mo_293009.finrank_eq_one
