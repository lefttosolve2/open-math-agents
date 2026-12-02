import OMAStatements.S_arxiv_2308_00226
import Mathlib

/-!
Proof of arxiv-2308.00226. For symmetric `T` and symmetric `w₂`, both halves of
`∑_{i,k} T[w₀, w₁]_{ik} w₂_{ik}` equal the triangle sum
`S(w₀, w₁, w₂) = ∑_{a,b,c} T_{abc} w₀_{ab} w₁_{ac} w₂_{bc}` after relabelling. Relabelling
`b ↔ c` and `a ↔ b` shows `S` is invariant under swapping its first two and its last two
arguments, which generate all permutations.
-/

open OMA.S_arxiv_2308_00226

namespace OMA.P_arxiv_2308_00226

/-- The triangle sum. -/
def tri {n : ℕ} (T : Fin n → Fin n → Fin n → ℝ) (w₀ w₁ w₂ : Fin n → Fin n → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, T a b c * w₀ a b * w₁ a c * w₂ b c

end OMA.P_arxiv_2308_00226

open OMA.P_arxiv_2308_00226 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2308_00226.main := by
  intro n T hT v hv π
  have T01 : ∀ a b c, T b a c = T a b c := fun a b c => by
    simpa [Equiv.swap_apply_def] using hT (Equiv.swap 0 1) ![a, b, c]
  have T12 : ∀ a b c, T a c b = T a b c := fun a b c => by
    simpa [Equiv.swap_apply_def] using hT (Equiv.swap 1 2) ![a, b, c]
  have sw01 : ∀ w₀ w₁ w₂ : Fin n → Fin n → ℝ, (∀ i j, w₂ i j = w₂ j i) →
      tri T w₀ w₁ w₂ = tri T w₁ w₀ w₂ := by
    intro w₀ w₁ w₂ h2
    unfold tri
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [T12, h2]; ring
  have sw12 : ∀ w₀ w₁ w₂ : Fin n → Fin n → ℝ, (∀ i j, w₀ i j = w₀ j i) →
      tri T w₀ w₁ w₂ = tri T w₀ w₂ w₁ := by
    intro w₀ w₁ w₂ h0
    unfold tri
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    rw [T01, h0]; ring
  have key : ∀ w₀ w₁ w₂ : Fin n → Fin n → ℝ, (∀ i j, w₂ i j = w₂ j i) →
      expect n (fun i k => act2 T w₀ w₁ i k * w₂ i k) = 1 / (n : ℝ) ^ 2 * tri T w₀ w₁ w₂ := by
    intro w₀ w₁ w₂ h2
    unfold expect act2
    congr 1
    have e1 : ∑ i, ∑ k, (∑ j, T j i k * w₀ j i * w₁ j k) * w₂ i k = tri T w₀ w₁ w₂ := by
      unfold tri
      simp_rw [Finset.sum_mul]
      refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans ?_
      rw [Finset.sum_comm]
    have e2 : ∑ i, ∑ k, (∑ j, T j k i * w₀ j k * w₁ j i) * w₂ i k = tri T w₀ w₁ w₂ := by
      unfold tri
      simp_rw [Finset.sum_mul]
      refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans ?_
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans ?_
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      rw [h2]
    have : ∀ i k, (1 / 2 * ((∑ j, T j i k * w₀ j i * w₁ j k) + ∑ j, T j k i * w₀ j k * w₁ j i)) *
        w₂ i k = 1 / 2 * ((∑ j, T j i k * w₀ j i * w₁ j k) * w₂ i k) +
          1 / 2 * ((∑ j, T j k i * w₀ j k * w₁ j i) * w₂ i k) := by
      intro i k; ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, e1, e2]
    ring
  rw [key _ _ _ (hv 2), key _ _ _ (hv (π 2))]
  congr 1
  have perm : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      tri T (v a) (v b) (v c) = tri T (v 0) (v 1) (v 2) := by
    intro a b c hab hac hbc
    have s01 := fun x y z => sw01 (v x) (v y) (v z) (hv z)
    have s12 := fun x y z => sw12 (v x) (v y) (v z) (hv x)
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at hab hac hbc <;>
      first
        | rfl
        | exact s12 0 2 1
        | exact (s01 0 1 2).symm
        | exact (s12 1 2 0).trans (s01 1 0 2)
        | exact (s01 2 0 1).trans (s12 0 2 1)
        | exact ((s01 2 1 0).trans (s12 1 2 0)).trans (s01 1 0 2)
  exact (perm _ _ _ (π.injective.ne (by decide)) (π.injective.ne (by decide))
    (π.injective.ne (by decide))).symm
