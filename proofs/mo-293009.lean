import OMAStatements.S_mo_293009
import Mathlib

/-!
# Proof of Schur-lemma dimension one over commutative ℂ-algebras (`mo-293009`)

For a finite-dimensional simple module `V` over a commutative `ℂ`-algebra `A`,
every `a : A` induces a `ℂ`-linear endomorphism `T_a(v) = a • v`, which has an
eigenvalue `μ : ℂ` since `ℂ` is algebraically closed and `V ≠ 0`. Commutativity
of `A` makes `ker (T_a - μ • id)` an `A`-submodule, forcing it to equal `⊤` by
simplicity, so every `a : A` acts as a scalar `μ : ℂ`. Hence any nonzero
1-dimensional `ℂ`-subspace `ℂ ∙ v₀` is an `A`-submodule and therefore equals `⊤`.
-/

namespace OMA.P_mo_293009

private lemma solve_main :
    ∀ (A V : Type) [CommRing A] [Algebra ℂ A]
      [AddCommGroup V] [Module ℂ V] [Module A V] [IsScalarTower ℂ A V]
      [IsSimpleModule A V] [FiniteDimensional ℂ V], Module.finrank ℂ V = 1 := by
  intro A V _ _ _ _ _ _ _ _
  have _ : Nontrivial V := IsSimpleModule.nontrivial A V
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hsmul_comm : ∀ (a : A) (c : ℂ) (x : V), a • (c • x) = c • (a • x) := by
    intro a c x
    calc
      a • (c • x) = a • ((c • (1 : A)) • x) := by rw [smul_one_smul]
      _ = (a * (c • (1 : A))) • x := (mul_smul a (c • (1 : A)) x).symm
      _ = ((c • (1 : A)) * a) • x := by rw [mul_comm]
      _ = (c • a) • x := by rw [smul_mul_assoc, one_mul]
      _ = c • (a • x) := smul_assoc c a x
  have hscalar : ∀ a : A, ∃ c : ℂ, ∀ v : V, a • v = c • v := by
    intro a
    let Ta : Module.End ℂ V :=
      { toFun := fun v => a • v
        map_add' := fun x y => smul_add a x y
        map_smul' := fun c x => hsmul_comm a c x }
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue Ta
    obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
    have hw_eq : a • w = μ • w := by
      simpa [Ta, Module.End.mem_eigenspace_iff] using hw_mem
    let K : Submodule A V :=
      { carrier := {v : V | a • v = μ • v}
        zero_mem' := by simp
        add_mem' := fun {x y} hx hy => by
          change a • (x + y) = μ • (x + y)
          rw [smul_add, smul_add, hx, hy]
        smul_mem' := fun b {x} hx => by
          change a • (b • x) = μ • (b • x)
          calc
            a • (b • x) = (a * b) • x := (mul_smul a b x).symm
            _ = (b * a) • x := by rw [mul_comm]
            _ = b • (a • x) := mul_smul b a x
            _ = b • (μ • x) := by rw [hx]
            _ = μ • (b • x) := hsmul_comm b μ x }
    have hK_ne : K ≠ ⊥ := by
      intro hbot
      have hwK : w ∈ K := hw_eq
      rw [hbot, Submodule.mem_bot] at hwK
      exact hw_ne hwK
    have hK_top : K = ⊤ := (eq_bot_or_eq_top K).resolve_left hK_ne
    refine ⟨μ, fun v => ?_⟩
    have hvK : v ∈ K := by
      rw [hK_top]
      trivial
    exact hvK
  let L : Submodule A V :=
    { carrier := (Submodule.span ℂ ({v₀} : Set V) : Set V)
      zero_mem' := Submodule.zero_mem _
      add_mem' := fun hx hy => Submodule.add_mem _ hx hy
      smul_mem' := fun a {x} hx => by
        obtain ⟨c, hc⟩ := hscalar a
        change a • x ∈ Submodule.span ℂ ({v₀} : Set V)
        rw [hc x]
        exact Submodule.smul_mem _ c hx }
  have hL_ne : L ≠ ⊥ := by
    intro hbot
    have hvL : v₀ ∈ L := Submodule.subset_span (Set.mem_singleton v₀)
    rw [hbot, Submodule.mem_bot] at hvL
    exact hv₀ hvL
  have hL_top : L = ⊤ := (eq_bot_or_eq_top L).resolve_left hL_ne
  have hspan : Submodule.span ℂ ({v₀} : Set V) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v
    have hvL : v ∈ L := by
      rw [hL_top]
      trivial
    exact hvL
  have hfin := finrank_span_singleton (K := ℂ) hv₀
  rwa [hspan, finrank_top] at hfin

end OMA.P_mo_293009

theorem OMA.solution : type_of% @OMA.S_mo_293009.main :=
  OMA.P_mo_293009.solve_main
