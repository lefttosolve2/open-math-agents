import OMAStatements.S_mo_47675

-- Reduction mo-47675.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_47675_R1

open OMA.S_mo_47675

def H1 : Prop := (∀ (m : ℕ) (z : ℕ → ℝ) (left right : ℝ),
      let u := recover m z left right
      (u (-1) - (999/1000 : ℝ)*u 0 = left) ∧ (u m-b*u (m+1) = right) ∧
      ∀ k : ℕ, k ≤ m → 2*u k-u (k-1)-u (k+1) = z k)

def H2 : Prop := (∀ m k l : ℕ, k ≤ l → l ≤ m → cov m k l = fast m k l)

def H3 : Prop := (∀ (m : ℕ) (u v : ℕ → ℝ), blend m u v (cov m) =
      (∑ i ∈ range (m+1), filtered m u i * filtered m v i) +
        filtered m u 0 * filtered m v 0 + filtered m u m * filtered m v m / b^2)

def H4 : Prop := (Tendsto (fun n : ℕ => (parameters (2*n) 0).1) atTop (𝓝 1) ∧
     Tendsto (fun n : ℕ => (parameters (2*n) 0).2) atTop (𝓝 0) ∧
     Tendsto (fun n : ℕ => (parameters (2*n) n).1 / (2*n:ℝ)) atTop (𝓝 ((1/L+1/R)/8)) ∧
     Tendsto (fun n : ℕ => (parameters (2*n) n).2 / (2*n:ℝ)^2) atTop (𝓝 ((1/L^2-1/(L*R)+1/R^2)/48))) ∧ (∀ (N : ℕ) (y c : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (r j s : ℝ),
      0 < s → (A+r • (1 : Matrix (Fin N) (Fin N) ℝ)).det ≠ 0 →
      filterParameters y (s*r) (s • A) (s • c) (s*j) = filterParameters y r A c j) ∧ (∀ (N : ℕ) (y : Fin N → ℝ) (η j : ℕ → ℝ) (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
      (c : ℕ → Fin N → ℝ) (A₀ : Matrix (Fin N) (Fin N) ℝ) (c₀ : Fin N → ℝ) (j₀ : ℝ),
      Tendsto η atTop (𝓝 0) → Tendsto A atTop (𝓝 A₀) → Tendsto c atTop (𝓝 c₀) →
      Tendsto j atTop (𝓝 j₀) → A₀.det ≠ 0 →
      Tendsto (fun n => filterParameters y (η n) (A n) (c n) (j n)) atTop
        (𝓝 (filterParameters y 0 A₀ c₀ j₀)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_47675.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_47675_R1
