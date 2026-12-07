import OMAReductions.R_oeis_a392667_R1

/-!
For each factor d of a separator, the involution r ↦ d−1−r pairs the
arguments of the same quadratic value modulo d. Coprime factors let us
multiply the resulting local bounds by the Chinese remainder theorem.
-/

namespace OMA.R_oeis_a392667_R1_H2_R1

open OMA.S_oeis_a392667

def H1 : Prop :=
  ∀ n d e : ℕ, 0 < d → 0 < e → d.Coprime e → Separates n (d*e) →
    n ≤ ((d+1)/2)*((e+1)/2)

def H2 : Prop :=
  ∀ n : ℕ, 100 < n → n ≠ 1 → n ≠ 37 →
    ∃ m : ℕ, m.Prime ∧ Separates n m ∧
      ∀ q : ℕ, Separates n q →
        (∀ d e : ℕ, 0 < d → 0 < e → d.Coprime e → q = d*e →
          n ≤ ((d+1)/2)*((e+1)/2)) → m ≤ q

theorem main : H1 → H2 → OMA.R_oeis_a392667_R1.H2 := by
  intro h1 h2 n hn hne1 hne37
  obtain ⟨m, hm, hs, hl⟩ := h2 n hn hne1 hne37
  refine ⟨m, ⟨hs, fun q hq => hl q hq ?_⟩, hm⟩
  intro d e hd he hc hde
  exact h1 n d e hd he hc (hde ▸ hq)

end OMA.R_oeis_a392667_R1_H2_R1
