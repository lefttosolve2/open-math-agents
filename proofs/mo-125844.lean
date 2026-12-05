import OMAStatements.S_mo_125844
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_125844.main) := by
  intro hmain
  classical
  let φ : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) :=
    FreeGroup.lift fun i : Fin 2 =>
      if i = 0 then Equiv.swap (0 : Fin 3) 1 else Equiv.swap (1 : Fin 3) 2
  let u : FreeGroup (Fin 2) := FreeGroup.of 0
  let v : FreeGroup (Fin 2) := FreeGroup.of 1
  have hφu : φ u = Equiv.swap (0 : Fin 3) 1 := by simp [φ, u]
  have hφv : φ v = Equiv.swap (1 : Fin 3) 2 := by simp [φ, v]
  have hu : u ≠ 1 := by
    intro h
    have h0 : φ u (0 : Fin 3) = φ 1 (0 : Fin 3) := congrArg (fun p => p 0) (congrArg φ h)
    rw [hφu, map_one] at h0
    revert h0
    decide
  have hv : v ≠ 1 := by
    intro h
    have h0 : φ v (1 : Fin 3) = φ 1 (1 : Fin 3) := congrArg (fun p => p 1) (congrArg φ h)
    rw [hφv, φ.map_one] at h0
    revert h0
    decide
  have hconj : (1 : FreeGroup (Fin 2))⁻¹ * u * 1 ≠ v⁻¹ * u * v := by
    intro h
    have h0 : φ ((1 : FreeGroup (Fin 2))⁻¹ * u * 1) (0 : Fin 3) =
        φ (v⁻¹ * u * v) (0 : Fin 3) := congrArg (fun p => p 0) (congrArg φ h)
    simp only [inv_one, one_mul, mul_one, map_mul, map_inv, hφu, hφv] at h0
    revert h0
    decide
  let a : Fin 2 → FreeGroup (Fin 2) := fun _ => u
  let k : Fin 1 → ℤ := fun _ => 0
  let S : Finset (FreeGroup (Fin 2)) := {1, v}
  have hsol : ∀ x ∈ S, ∃ l : ℤ, OMA.S_mo_125844.W 1 a u x k = u ^ l := by
    intro x _
    refine ⟨2, ?_⟩
    simp only [OMA.S_mo_125844.W, List.finRange_succ, List.finRange_zero, List.map_nil,
      List.map_cons, List.prod_cons, List.prod_nil, a, k, zpow_zero, mul_one, zpow_two]
    group
  have hinj : Set.InjOn (fun x => x⁻¹ * u * x) (↑S : Set (FreeGroup (Fin 2))) := by
    intro x hx y hy hxy
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact (hconj hxy).elim
    · exact (hconj hxy.symm).elim
    · rfl
  have hcard : S.card ≤ 1 :=
    hmain 2 1 (by decide) (by decide) a u k (fun _ => hu) hu S hsol hinj
  have hS2 : S.card = 2 := by
    rw [Finset.card_pair (Ne.symm hv)]
  omega
