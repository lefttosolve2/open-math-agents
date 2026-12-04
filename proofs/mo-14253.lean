import OMAStatements.S_mo_14253

namespace OMA.P_mo_14253

open OMA.S_mo_14253

private def matA : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
private def matB : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 0]

private def repHom : M →* Matrix (Fin 2) (Fin 2) ℤ :=
  PresentedMonoid.lift (fun i : Fin 2 => if i = 0 then matA else matB) fun x y h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [map_mul, FreeMonoid.lift_eval_of, map_one, ↓reduceIte]
      ext i j; fin_cases i <;> fin_cases j <;> decide
    · simp only [map_mul, FreeMonoid.lift_eval_of]
      have h1 : (1 : Fin 2) ≠ 0 := by decide
      simp only [h1, ↓reduceIte]
      ext i j; fin_cases i <;> fin_cases j <;> decide

private def fiveElts : Fin 5 → M :=
  ![1, g1, g2, g1 * g2, g2 * g1]

private lemma fiveElts_injective : Function.Injective fiveElts := by
  have hcomp : Function.Injective (repHom ∘ fiveElts) := by
    have hval : repHom ∘ fiveElts =
        ![1, matA, matB, matA * matB, matB * matA] := by
      funext i
      fin_cases i <;>
        simp [fiveElts, repHom, g1, g2, PresentedMonoid.lift_of, map_mul, map_one]
    rw [hval]
    intro i j hij
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      exfalso
      have h00 := congrArg (fun X => X 0 0) hij
      have h01 := congrArg (fun X => X 0 1) hij
      have h10 := congrArg (fun X => X 1 0) hij
      have h11 := congrArg (fun X => X 1 1) hij
      simp [matA, matB] at h00 h01 h10 h11
  exact Function.Injective.of_comp hcomp

theorem disproof : ¬ (type_of% @OMA.S_mo_14253.main) := by
  classical
  rintro ⟨g3, hg3⟩
  let S : Finset (MonoidAlgebra ℝ M) :=
    {1, MonoidAlgebra.of ℝ M g1, MonoidAlgebra.of ℝ M g2, g3}
  have htop : Submodule.span ℝ (S : Set (MonoidAlgebra ℝ M)) = ⊤ := by
    rw [eq_top_iff]
    intro r _
    obtain ⟨a, b, c, d, hr⟩ := hg3 r
    rw [hr]
    have h1 : (1 : MonoidAlgebra ℝ M) ∈ Submodule.span ℝ (S : Set (MonoidAlgebra ℝ M)) :=
      Submodule.subset_span (by simp [S])
    have h2 : MonoidAlgebra.of ℝ M g1 ∈ Submodule.span ℝ (S : Set (MonoidAlgebra ℝ M)) :=
      Submodule.subset_span (by simp [S])
    have h3 : MonoidAlgebra.of ℝ M g2 ∈ Submodule.span ℝ (S : Set (MonoidAlgebra ℝ M)) :=
      Submodule.subset_span (by simp [S])
    have h4 : g3 ∈ Submodule.span ℝ (S : Set (MonoidAlgebra ℝ M)) :=
      Submodule.subset_span (by simp [S])
    exact Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.smul_mem _ a h1) (Submodule.smul_mem _ b h2))
        (Submodule.smul_mem _ c h3))
      (Submodule.smul_mem _ d h4)
  have hfin : Module.Finite ℝ (MonoidAlgebra ℝ M) :=
    Module.Finite.of_fg_top (htop ▸ Submodule.fg_span S.finite_toSet)
  have hrank_le : Module.finrank ℝ (MonoidAlgebra ℝ M) ≤ 4 := by
    calc Module.finrank ℝ (MonoidAlgebra ℝ M)
        = Module.finrank ℝ (⊤ : Submodule ℝ (MonoidAlgebra ℝ M)) := (finrank_top ℝ _).symm
      _ = Module.finrank ℝ (Submodule.span ℝ (S : Set (MonoidAlgebra ℝ M))) := by rw [htop]
      _ ≤ S.card := by simpa using finrank_span_le_card (S : Set (MonoidAlgebra ℝ M))
      _ ≤ 4 := by
          dsimp only [S]
          exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
            (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
              (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))))
  have hli : LinearIndependent ℝ (fun i : Fin 5 => MonoidAlgebra.single (fiveElts i) (1 : ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hval := congrArg (fun f : MonoidAlgebra ℝ M => MonoidAlgebra.coeffAddEquiv f (fiveElts j)) hc
    have hsingle : ∀ (m : M) (r : ℝ),
        MonoidAlgebra.coeffAddEquiv (MonoidAlgebra.single m r) = Finsupp.single m r :=
      fun _ _ => rfl
    have hsum : MonoidAlgebra.coeffAddEquiv
        (∑ i : Fin 5, c i • MonoidAlgebra.single (fiveElts i) (1 : ℝ)) (fiveElts j) =
        ∑ i : Fin 5, c i * (Finsupp.single (fiveElts i) (1 : ℝ)) (fiveElts j) := by
      rw [map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MonoidAlgebra.smul_single', hsingle]
      simp [Finsupp.single_apply]
    rw [hsum, map_zero, Finsupp.zero_apply] at hval
    rw [Finset.sum_eq_single j] at hval
    · simpa [Finsupp.single_apply] using hval
    · intro i _ hij
      have hne : fiveElts i ≠ fiveElts j := fiveElts_injective.ne hij
      simp [hne]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have h5_le : 5 ≤ Module.finrank ℝ (MonoidAlgebra ℝ M) := by
    simpa using hli.fintype_card_le_finrank
  omega

end OMA.P_mo_14253

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_14253.main) :=
  OMA.P_mo_14253.disproof
