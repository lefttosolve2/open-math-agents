import OMAStatements.S_mo_511493

-- Reduction mo-511493.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_511493_R1

open OMA.S_mo_511493

def H1 : Prop := (∀ (p : ℕ) [Fact p.Prime] [NeZero p] (j : ℕ),
      Nat.card (weirSylow p j) = p ^ padicValNat p (p ^ j).factorial ∧
      MulAction.IsPretransitive (weirSylow p j) (Fin (p ^ j)) ∧
      ∀ (α : Type) (w : Fin (p ^ j) → α), (∃ x y, w x ≠ w y) →
        p ∣ Nat.card {u : Fin (p ^ j) → α | ∃ σ : weirSylow p j, u = w ∘ σ.1})

def H2 : Prop := (∀ (p : ℕ) [Fact p.Prime] [NeZero p] (k : ℕ) (a : Fin (k + 1) → ℕ),
      (∀ i, a i < p) →
      Nat.card (weirSylowN p k a) = p ^ padicValNat p (basePVal p k a).factorial ∧
      Nonempty (weirSylowN p k a ≃* ∀ i : Fin (k + 1), Fin (a i) → weirSylow p i))

def H3 : Prop := (∀ (p : ℕ) [Fact p.Prime] [NeZero p] (K : Type) [CommRing K] [CharP K p] (i : ℕ),
      (∀ v w : Fin 2 → K, diagCoinv K p i (v + w) = diagCoinv K p i v + diagCoinv K p i w) ∧
      (∀ (c : K) (v : Fin 2 → K), diagCoinv K p i (c • v) = (c ^ (p ^ i)) • diagCoinv K p i v) ∧
      (∀ (g : Matrix.SpecialLinearGroup (Fin 2) K) (v : Fin 2 → K),
        diagCoinv K p i (g.1.mulVec v) = coinvSlAct g (diagCoinv K p i v)))

def H4 : Prop := (∀ (p : ℕ) [Fact p.Prime] [NeZero p] (K : Type) [Field K] [CharP K p]
      (k : ℕ) (a : Fin (k + 1) → ℕ), (∀ i, a i < p) →
      (∃ lift : SteinbergSpace k a K →ₗ[K] Coinv K (basePVal p k a) (weirSylowN p k a),
        (coinvSymMap K (basePVal p k a) (weirSylowN p k a)).comp lift = steinbergMap p k a K) ∧
      Function.Injective (steinbergMap p k a K) ∧
      (∀ (g : Matrix.SpecialLinearGroup (Fin 2) K) (x : MvPolynomial (Fin 2) K),
        x ∈ LinearMap.range (steinbergMap p k a K) →
        slPolyAct g x ∈ LinearMap.range (steinbergMap p k a K)) ∧
      Module.finrank K (LinearMap.range (steinbergMap p k a K)) =
        ∏ i : Fin (k + 1), (a i + 1))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_511493.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_511493_R1
