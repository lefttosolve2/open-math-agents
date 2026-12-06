import OMAStatements.S_mo_507505

-- Reduction mo-507505.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_507505_R1

open OMA.S_mo_507505

def H1 : Prop := (∀ (n m D : ℕ) (U : Set ℂ), IsOpen U → U.Nonempty →
      ∀ (v : Fin n → ℂ) (L : Fin n → ℂ → ℂ) (a : Fin n → ℝ),
      (∀ i, v i ∈ closure U) → (∀ i, logBranch U (v i) (L i)) →
      (∀ i, a i ∉ Set.range ((↑) : ℕ → ℝ)) → Function.Injective (fun i => (v i, a i)) →
      ∀ (w : Fin m → ℂ) (d : Fin m → ℕ), (∀ j, d j ≤ D) →
      (∀ (c : Fin n → ℂ) (b : Fin m → ℂ),
      (∀ z ∈ U, (∑ i, c i * power (L i) (a i) z) + ∑ j, b j * (z - w j) ^ d j = 0) ↔
      (∀ i, c i = 0) ∧ ∀ k : Fin (D + 1),
        ∑ j, b j * ((-w j) ^ (d j - k.val) * ((d j).choose k.val : ℂ)) = 0) ∧
      (LinearIndependent ℂ (Sum.elim (fun i (z : U) => power (L i) (a i) z)
          (fun j (z : U) => ((z : ℂ) - w j) ^ d j)) ↔
        LinearIndependent ℂ (fun j (k : Fin (D+1)) =>
          (-w j) ^ (d j - k.val) * ((d j).choose k.val : ℂ))))

def H2 : Prop := (∀ (U : Set ℂ), IsOpen U → IsPreconnected U → ∀ (v : ℂ) (L M : ℂ → ℂ),
      logBranch U v L → logBranch U v M → ∀ a : ℝ,
      ∃ q : ℂ, q ≠ 0 ∧ ∀ z ∈ U, power L a z = q * power M a z)

def H3 : Prop := (∀ (U : Set ℂ) (v : ℂ) (L : ℂ → ℂ), logBranch U v L →
      ∀ z ∈ U, ∀ m : ℕ, power L m z = (z-v)^m)

def H4 : Prop := (∀ (n : ℕ) (U : Set ℂ), IsOpen U → IsPreconnected U →
      ∀ f : Fin n → ℂ → ℂ, (∀ i, AnalyticOnNhd ℂ (f i) U) →
      LinearIndependent ℂ (fun i (z : U) => f i z) →
      (∃ p : Fin n ↪ U, (Matrix.of (fun i j => f j (p i))).det ≠ 0 ∧
        ∀ y : Fin n → ℂ, ∃! c : Fin n → ℂ, ∀ i, ∑ j, f j (p i) * c j = y i) ∧
      (let Ω := Set.univ.pi (fun _ : Fin n => U)
       let G := {p : Fin n → ℂ | p ∈ Ω ∧ (Matrix.of fun i j => f j (p i)).det ≠ 0}
       IsOpen G ∧ Ω ⊆ closure G))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_507505.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_507505_R1
