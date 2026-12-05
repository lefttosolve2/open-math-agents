import OMAStatements.S_mo_14253

open OMA.S_mo_14253

namespace OMA.P_mo_14253

def A1 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
def A2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 0]
def gen : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ := ![A1, A2]

theorem hrel : ∀ a b : FreeMonoid (Fin 2), rels a b →
    FreeMonoid.lift gen a = FreeMonoid.lift gen b := by
  rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · simp only [map_mul, FreeMonoid.lift_eval_of, map_one]
    decide
  · simp only [map_mul, FreeMonoid.lift_eval_of]
    decide

def ψ : M →* Matrix (Fin 2) (Fin 2) ℤ := PresentedMonoid.lift gen hrel

def m : Fin 5 → M := ![1, g1, g2, g1 * g2, g2 * g1]

def N : Fin 5 → Matrix (Fin 2) (Fin 2) ℤ := ![1, A1, A2, A1 * A2, A2 * A1]

theorem hN : Function.Injective N := by decide

theorem hψm : ∀ i, ψ (m i) = N i := by
  intro i
  fin_cases i
  · exact map_one ψ
  · rfl
  · rfl
  · exact map_mul ψ g1 g2
  · exact map_mul ψ g2 g1

theorem m_inj : Function.Injective m := by
  intro i j h
  apply hN
  rw [← hψm, ← hψm, h]

end OMA.P_mo_14253

open OMA.P_mo_14253 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_14253.main) := by
  rintro ⟨g3, h⟩
  classical
  let v : Fin 5 → MonoidAlgebra ℝ M := fun i => MonoidAlgebra.of ℝ M (m i)
  have hv : LinearIndependent ℝ v :=
    (MonoidAlgebra.basis M ℝ).linearIndependent.comp m m_inj
  let w : Finset (MonoidAlgebra ℝ M) :=
    {1, MonoidAlgebra.of ℝ M g1, MonoidAlgebra.of ℝ M g2, g3}
  have hw : Submodule.span ℝ (w : Set (MonoidAlgebra ℝ M)) = ⊤ := by
    rw [eq_top_iff]
    intro r _
    obtain ⟨a, b, c, d, rfl⟩ := h r
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [w]))
  have h5 := linearIndependent_le_span_finset v hv w hw
  have hc : w.card ≤ 4 := Finset.card_le_four
  rw [Cardinal.mk_fin] at h5
  have : (5 : ℕ) ≤ w.card := by exact_mod_cast h5
  omega
