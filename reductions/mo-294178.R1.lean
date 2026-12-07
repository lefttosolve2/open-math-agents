import OMAStatements.S_mo_294178

-- Reduction mo-294178.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_294178_R1

open OMA.S_mo_294178

def H1 : Prop := (∀ m n (M : Fin m → Fin n → Bool) (w : ℕ) (Q : List (Fin n × Bool)), 0 < w →
      (∀ r, findRow M w Q = some r → ∃ h : r < m, agrees M Q ⟨r,h⟩) ∧
      ((findRow M w Q).isSome = true ↔ ∃ r : Fin m, agrees M Q r))

def H2 : Prop := (∀ m w s, 0 < w → w ≤ m → 0 < s →
      2 * blockCount m w * w ≤ 4*m ∧
      (wordWork m w s : ℝ) / ((m : ℝ) * s) ≤ 4/(w:ℝ) + 5/(m:ℝ) + 1/(s:ℝ))

def H3 : Prop := (∀ (m n s : ℕ → ℕ), Tendsto m atTop atTop → Tendsto n atTop atTop →
      Tendsto s atTop atTop →
      Tendsto (fun k ↦ (wordWork (m k) (chosenWidth (m k) (n k)) (s k) : ℝ) /
        ((m k : ℝ) * (s k : ℝ))) atTop (𝓝 0))

def H4 : Prop := (∀ n s (c : Fin n) (T : ProbeTree s n),
      (∀ (Q : Fin s → Fin n × Bool) (r : Bool), Function.Injective (fun j ↦ (Q j).1) →
        (∀ j, (Q j).2 = sparseRow c r (Q j).1) →
        (∀ j, (Q j).2 = sparseRow c (result Q T) (Q j).1)) →
      ∀ Q : Fin s → Fin n × Bool, Function.Injective (fun j ↦ (Q j).1) →
        (∀ j, (Q j).1 ≠ c ∧ (Q j).2 = false) →
        (inspected Q T).card = s) ∧ (∀ n s (c : Fin n), s ≤ n →
      ((Finset.univ.erase c).powersetCard s).card = (n-1).choose s ∧
      ((n-1).choose s : ℝ) / (n.choose s : ℝ) = ((n:ℝ)-s)/n)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_294178.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_294178_R1
