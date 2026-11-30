import OMAStatements.S_mo_426750
import Mathlib.Topology.Instances.Real.Lemmas
-- Problem: H. A. Helfgott, MathOverflow 426750. Statement: unbowedgod (OMA #151320).
-- Counterexample formalized by Hermes; Apache-2.0.
open OMA.S_mo_426750
open scoped BigOperators

private def edges (n : ℕ) : Complex 1 (Fin n × Fin 2) (Fin n) where
  vertices s := ⟨fun i => (s,i), fun _ _ h => congrArg Prod.snd h⟩
  distinct := by
    intro s t h
    have hm : (s,(0 : Fin 2)) ∈ Set.range (fun i : Fin 2 => (t,i)) := by
      rw [← show Set.range (fun i : Fin 2 => (s,i)) = Set.range (fun i : Fin 2 => (t,i)) from h]
      exact ⟨0,rfl⟩
    obtain ⟨i,hi⟩ := hm
    exact (congrArg Prod.fst hi).symm

private noncomputable def projection (n : ℕ) : C((edges n).Realization, Fin 1 → ℝ) where
  toFun x _ := ∑ v : Fin n × Fin 2, (v.1.val : ℝ) * x.val v
  continuous_toFun := by
    apply continuous_pi
    intro i
    apply continuous_finsetSum
    intro v _
    exact continuous_const.mul ((continuous_apply v).comp continuous_subtype_val)

private theorem project_face {n : ℕ} {s : Fin n} {x : (edges n).Realization}
    (hx : (edges n).InFace s x.val) : projection n x 0 = (s.val : ℝ) := by
  change (∑ v : Fin n × Fin 2, (v.1.val : ℝ) * x.val v) = _
  calc
    _ = ∑ v : Fin n × Fin 2, (s.val : ℝ) * x.val v := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : v.1 = s
      · rw [h]
      · have hz := hx v (by rintro ⟨i,rfl⟩; exact h rfl)
        simp [hz]
    _ = _ := by rw [← Finset.mul_sum, x.property.2.1, mul_one]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426750.main) := by
  classical
  intro claim
  obtain ⟨δ,hδ,H⟩ := claim 1 (by decide)
  obtain ⟨m,hm⟩ := exists_nat_gt (1 / δ)
  let n := m + 1
  have hn : 1 < δ * (n : ℝ) := by
    have hh := (div_lt_iff₀ hδ).mp hm
    dsimp [n]; push_cast; linarith
  have ho := H (Fin n × Fin 2) (Fin n) (edges n) (fun _ => 0) 0 (by intro f hf; simp) (by simp)
  obtain ⟨y,hy⟩ := ho (projection n)
  have hcard : (Finset.univ.filter fun s => ∃ x : (edges n).Realization, (edges n).InFace s x.val ∧ projection n x = y).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro s hs t ht
    obtain ⟨x,hx,ex⟩ := (Finset.mem_filter.mp hs).2
    obtain ⟨z,hz,ez⟩ := (Finset.mem_filter.mp ht).2
    have eqv := congrFun (ex.trans ez.symm) (0 : Fin 1)
    rw [project_face hx, project_face hz] at eqv
    exact Fin.ext (by exact_mod_cast eqv)
  rw [Fintype.card_fin] at hy
  exact (not_le_of_gt hn) (hy.trans (by exact_mod_cast hcard))
