import OMAStatements.S_mo_14253

open OMA.S_mo_14253

namespace OMA.S_mo_14253

def tg1 : Function.End (Fin 3) := ![1, 0, 2]
def tg2 : Function.End (Fin 3) := ![0, 2, 2]

def ψ : M →* Function.End (Fin 3) :=
  PresentedMonoid.lift (fun i : Fin 2 => if i = 0 then tg1 else tg2) (by
    intro a b h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [FreeMonoid.lift_eval_of] <;> funext x <;> fin_cases x <;> rfl)

def elems : Fin 5 → M := ![1, g1, g2, g1 * g2, g2 * g1]

lemma elems_inj : Function.Injective elems := by
  have h : Function.Injective (ψ ∘ elems) := by
    have e : ψ ∘ elems = ![1, tg1, tg2, tg1 * tg2, tg2 * tg1] := by
      funext i
      fin_cases i <;> simp [elems, ψ, PresentedMonoid.lift_of]
    rw [e]; intro i j hij
    have hh := congrArg (fun f : Function.End (Fin 3) => (f 0, f 1, f 2)) hij
    clear hij
    fin_cases i <;> fin_cases j <;> revert hh <;> decide
  exact h.of_comp

end OMA.S_mo_14253

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_14253.main) := by
  rintro ⟨g3, hg⟩
  set v : Fin 4 → MonoidAlgebra ℝ M := ![1, MonoidAlgebra.of ℝ M g1, MonoidAlgebra.of ℝ M g2, g3]
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro r _
    obtain ⟨a, b, c, d, rfl⟩ := hg r
    have h0 : v 0 ∈ Submodule.span ℝ (Set.range v) := Submodule.subset_span ⟨0, rfl⟩
    have h1 : v 1 ∈ Submodule.span ℝ (Set.range v) := Submodule.subset_span ⟨1, rfl⟩
    have h2 : v 2 ∈ Submodule.span ℝ (Set.range v) := Submodule.subset_span ⟨2, rfl⟩
    have h3 : v 3 ∈ Submodule.span ℝ (Set.range v) := Submodule.subset_span ⟨3, rfl⟩
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ a h0) (Submodule.smul_mem _ b h1)) (Submodule.smul_mem _ c h2))
      (Submodule.smul_mem _ d h3)
  have hfin : Module.Finite ℝ (MonoidAlgebra ℝ M) :=
    ⟨Submodule.fg_def.mpr ⟨Set.range v, Set.finite_range v, hspan⟩⟩
  have hle : Module.finrank ℝ (MonoidAlgebra ℝ M) ≤ 4 := by
    simpa using finrank_le_of_span_eq_top hspan
  have hli : LinearIndependent ℝ (MonoidAlgebra.basis M ℝ ∘ elems) :=
    (MonoidAlgebra.basis M ℝ).linearIndependent.comp _ elems_inj
  have := hli.fintype_card_le_finrank
  simp at this
  omega
