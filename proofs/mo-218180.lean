import OMAStatements.S_mo_218180
import Mathlib

/-!
# Proof of MathOverflow 218180: Exponential vertex-query lower bound for convex minimization on a cube

For each vertex `v : Fin n → Bool`, `objective v x = ‖x - vertex v‖` is convex by the triangle
inequality and homogeneity of the sup-norm, and evaluates to `0` at `vertex v` and `2` at every
other hypercube vertex. Along the all-miss path of any adaptive query tree `t`, every vertex `u`
not among `t.misses.1` returns `t.misses.2`, so `Fin n → Bool` is covered by `t.misses.1` plus
`t.misses.2`, forcing `2^n - 1 ≤ t.misses.1.length`.
-/

namespace OMA.P_mo_218180

open OMA.S_mo_218180

private lemma convex_objective {n : ℕ} (v : Fin n → Bool) :
    ConvexOn ℝ Set.univ (objective v) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [objective, smul_eq_mul]
  have hsub : a • x + b • y - vertex v = a • (x - vertex v) + b • (y - vertex v) := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    calc a * x i + b * y i - vertex v i
        = a * x i + b * y i - (a + b) * vertex v i := by rw [hab, one_mul]
      _ = a * (x i - vertex v i) + b * (y i - vertex v i) := by ring
  calc ‖a • x + b • y - vertex v‖
      = ‖a • (x - vertex v) + b • (y - vertex v)‖ := by rw [hsub]
    _ ≤ ‖a • (x - vertex v)‖ + ‖b • (y - vertex v)‖ := norm_add_le _ _
    _ = a * ‖x - vertex v‖ + b * ‖y - vertex v‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

private lemma objective_vertex {n : ℕ} (v w : Fin n → Bool) :
    objective v (vertex w) = if w = v then 0 else 2 := by
  by_cases hwv : w = v
  · subst hwv
    simp [objective]
  · rw [if_neg hwv]
    simp only [objective]
    have hle : ‖vertex w - vertex v‖ ≤ 2 := by
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      simp only [Pi.sub_apply, vertex]
      cases w i <;> cases v i <;> norm_num
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hwv
    have hge : 2 ≤ ‖vertex w - vertex v‖ := by
      have hcoord : ‖(vertex w - vertex v) i‖ = 2 := by
        simp only [Pi.sub_apply, vertex]
        cases hwi : w i <;> cases hvi : v i
        · exact absurd (hwi.trans hvi.symm) hi
        · norm_num
        · norm_num
        · exact absurd (hwi.trans hvi.symm) hi
      calc (2 : ℝ) = ‖(vertex w - vertex v) i‖ := hcoord.symm
        _ ≤ ‖vertex w - vertex v‖ := norm_le_pi_norm _ i
    exact le_antisymm hle hge

private lemma run_eq_misses_of_not_mem {V : Type} [DecidableEq V]
    (t : QueryTree V) (u : V) (hu : u ∉ t.misses.1) :
    t.run u = t.misses.2 := by
  induction t with
  | answer v => rfl
  | query v hit miss _ ih_miss =>
    simp only [QueryTree.misses, List.mem_cons, not_or] at hu
    simp only [QueryTree.run, if_neg (Ne.symm hu.1)]
    exact ih_miss hu.2

theorem proof_main : ∀ n : ℕ,
    (∀ v : Fin n → Bool, ConvexOn ℝ Set.univ (objective v) ∧
      ∀ w, objective v (vertex w) = if w = v then 0 else 2) ∧
    (∀ t : QueryTree (Fin n → Bool), (∀ v, t.run v = v) →
      2^n - 1 ≤ t.misses.1.length) := by
  intro n
  refine ⟨fun v => ⟨convex_objective v, objective_vertex v⟩, ?_⟩
  intro t hrun
  have hcov : (Finset.univ : Finset (Fin n → Bool)) ⊆
      insert t.misses.2 t.misses.1.toFinset := by
    intro v _
    rw [Finset.mem_insert, List.mem_toFinset]
    by_cases hv : v ∈ t.misses.1
    · exact Or.inr hv
    · exact Or.inl ((hrun v).symm.trans (run_eq_misses_of_not_mem t v hv))
  have hcard := Finset.card_le_card hcov
  have hins := Finset.card_insert_le t.misses.2 t.misses.1.toFinset
  have hlist := List.toFinset_card_le t.misses.1
  have huniv : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
    simp [Finset.card_univ]
  omega

end OMA.P_mo_218180

theorem OMA.solution : type_of% @OMA.S_mo_218180.main := @OMA.P_mo_218180.proof_main
