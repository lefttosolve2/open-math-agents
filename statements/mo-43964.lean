import Mathlib

/-!
# Folner sequences of amenable groups of exponential growth

Source: https://mathoverflow.net/questions/43964
-- Credit: @max-otc

Claim (Simon Thomas): let `G` be an amenable group of exponential growth and `S` a finite
symmetric generating set. Let `B_k` be the closed ball of radius `k` about the identity in the
Cayley graph, and `b_k = |B_k|`. Then no subsequence of the `B_k` forms a Folner sequence
for `G`.

Conventions:
* Amenability is stated by the Folner condition: for every finite `F ⊆ G` and `ε > 0` there is
  a finite nonempty `A` with `|gA Δ A| < ε |A|` for all `g ∈ F`.
* `ball S k` is the set of products of at most `k` elements of `S`.
* Exponential growth means `lim b_k^{1/k} > 1`. Since `b_{k+m} ≤ b_k b_m`, this limit equals
  `inf_k b_k^{1/k}`, so it is equivalent to `∃ c > 1, ∀ k, c^k ≤ b_k`.
* A sequence of finite nonempty sets `A_n` is a Folner sequence if for every `g`,
  `|gA_n Δ A_n| / |A_n| → 0`. A subsequence is `n ↦ B_{φ n}` with `φ` strictly monotone.
-/

namespace OMA.S_mo_43964

/-- Folner-condition amenability of a group. -/
def FolnerAmenable (G : Type) [Group G] [DecidableEq G] : Prop :=
  ∀ (F : Finset G) (ε : ℝ), 0 < ε →
    ∃ A : Finset G, A.Nonempty ∧
      ∀ g ∈ F, ((symmDiff (A.image (fun x => g * x)) A).card : ℝ) < ε * (A.card : ℝ)

/-- The closed ball of radius `k` about the identity in the Cayley graph w.r.t. `S`. -/
def ball {G : Type} [Group G] [DecidableEq G] (S : Finset G) : ℕ → Finset G
  | 0 => {1}
  | k + 1 => ball S k ∪ Finset.image₂ (fun x s => x * s) (ball S k) S

theorem main : ∀ (G : Type) [Group G] [DecidableEq G], FolnerAmenable G →
    ∀ S : Finset G, (∀ s ∈ S, s⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
    (∃ c : ℝ, 1 < c ∧ ∀ k : ℕ, c ^ k ≤ ((ball S k).card : ℝ)) →
    ∀ φ : ℕ → ℕ, StrictMono φ →
      ¬ (∀ g : G, Filter.Tendsto
          (fun n : ℕ =>
            ((symmDiff ((ball S (φ n)).image (fun x => g * x)) (ball S (φ n))).card : ℝ) /
              ((ball S (φ n)).card : ℝ))
          Filter.atTop (nhds 0)) := by
  sorry

end OMA.S_mo_43964
