import OMAStatements.S_arxiv_2309_16187

namespace OMA.P_arxiv_2309_16187

open OMA.S_arxiv_2309_16187
open scoped BigOperators

theorem solution : type_of% @OMA.S_arxiv_2309_16187.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [Nat.succ_sub_one]
  -- Explicit ℤ-linear isomorphism (augmentation (m + 1)).ker ≃ₗ[ℤ] (Fin m → ℤ)!
  let eKer : (augmentation (m + 1)).ker ≃ₗ[ℤ] (Fin m → ℤ) :=
    { toFun := fun x i => x.1 i.succ
      invFun := fun y => ⟨Fin.cons (-∑ i : Fin m, y i) y, by
        rw [LinearMap.mem_ker]
        change (∑ i : Fin (m + 1), Fin.cons (-∑ j : Fin m, y j) y i) = 0
        rw [Fin.sum_univ_succ]
        simp⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        ext i
        refine Fin.cases ?_ (fun j => by simp) i
        simp only [Fin.cons_zero]
        rw [LinearMap.mem_ker] at hx
        change (∑ j : Fin (m + 1), x j) = 0 at hx
        rw [Fin.sum_univ_succ] at hx
        linarith
      right_inv := fun y => by
        ext i
        simp }
  let eDual1 : Module.Dual ℤ (augmentation (m + 1)).ker ≃ₗ[ℤ] Module.Dual ℤ (Fin m → ℤ) :=
    eKer.symm.dualMap
  let eDual2 : Module.Dual ℤ (Fin m → ℤ) ≃ₗ[ℤ] (Fin m → ℤ) :=
    { toFun := fun φ i => φ (Pi.single i 1)
      invFun := fun v =>
        { toFun := fun y => ∑ i : Fin m, v i * y i
          map_add' := fun y₁ y₂ => by
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c y => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring }
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun φ => by
        apply LinearMap.ext
        intro y
        change (∑ i : Fin m, φ (Pi.single i 1) * y i) = φ y
        have hy : y = ∑ i : Fin m, y i • (Pi.single i (1 : ℤ) : Fin m → ℤ) := by
          ext j
          rw [Finset.sum_apply, Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
          · intro h; exact (h (Finset.mem_univ j)).elim
        conv_rhs => rw [hy]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      right_inv := fun v => by
        ext j
        change (∑ i : Fin m, v i * (Pi.single j (1 : ℤ) : Fin m → ℤ) i) = v j
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [Pi.single_eq_of_ne hij]
        · intro h; exact (h (Finset.mem_univ j)).elim }
  let e : Module.Dual ℤ (augmentation (m + 1)).ker ≃ₗ[ℤ] (Fin m → ℤ) := eDual1.trans eDual2
  refine ⟨⟨e⟩, ?_⟩
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

end OMA.P_arxiv_2309_16187

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_16187.main :=
  OMA.P_arxiv_2309_16187.solution
