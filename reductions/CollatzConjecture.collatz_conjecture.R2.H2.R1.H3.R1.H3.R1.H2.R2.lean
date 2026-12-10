import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1

/-!
Further reduction of H2 using bounded parity certificates modulo 2^28.
Credit: @gmarisi
The finite condition tests the residue modulo 2^28, not the full input.
It removes all classes certified within 44 moves and at most 28 even moves.
The original exclusions are redundant: their certificates occur earlier.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H2_R2

open CollatzConjecture

def H1 : Prop :=
  ∀ n : ℕ, 50000 ≤ n →
    n % 1024 ∈ ([27, 255, 479] : List ℕ) →
    n % 3 ≠ 2 →
    (∀ m : ℕ, m ≤ 44 →
      let r := n % 268435456
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card
      e ≤ 28 → 2 ^ e * 1000 ^ o ≤ 3001 ^ o) →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      3001 ^ o < 2 ^ e * 1000 ^ o

def H2 : Prop :=
  ∀ n : ℕ, 50000 ≤ n →
    n % 1024 ∈ ([63, 231, 667, 671] : List ℕ) →
    n % 3 ≠ 2 →
    (∀ m : ℕ, m ≤ 44 →
      let r := n % 268435456
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card
      e ≤ 28 → 2 ^ e * 1000 ^ o ≤ 3001 ^ o) →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      3001 ^ o < 2 ^ e * 1000 ^ o

def H3 : Prop :=
  ∀ n : ℕ, 50000 ≤ n →
    n % 1024 ∈ ([539, 679, 743, 751] : List ℕ) →
    n % 3 ≠ 2 →
    (∀ m : ℕ, m ≤ 44 →
      let r := n % 268435456
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card
      e ≤ 28 → 2 ^ e * 1000 ^ o ≤ 3001 ^ o) →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      3001 ^ o < 2 ^ e * 1000 ^ o

def H4 : Prop :=
  ∀ n : ℕ, 50000 ≤ n →
    n % 1024 ∈ ([511, 763, 859, 1007] : List ℕ) →
    n % 3 ≠ 2 →
    (∀ m : ℕ, m ≤ 44 →
      let r := n % 268435456
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card
      e ≤ 28 → 2 ^ e * 1000 ^ o ≤ 3001 ^ o) →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      3001 ^ o < 2 ^ e * 1000 ^ o

lemma split1024 : ∀ x ∈ ([27, 63, 231, 255, 479, 511, 539, 667, 671, 679, 743, 751, 763, 859, 1007] : List ℕ),
    x ∈ ([27, 255, 479] : List ℕ) ∨
    x ∈ ([63, 231, 667, 671] : List ℕ) ∨
    x ∈ ([539, 679, 743, 751] : List ℕ) ∨
    x ∈ ([511, 763, 859, 1007] : List ℕ) := by
  decide +kernel

theorem main : H1 → H2 → H3 → H4 → OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 n hn h1024 _h8192 _h32768 _h65536 hmod3
  by_cases hc : ∃ m : ℕ, m ≤ 44 ∧
      ((Finset.range m).filter (fun i => collatzStep^[i] (n % 268435456) % 2 = 0)).card ≤ 28 ∧
      3001 ^ ((Finset.range m).filter (fun i => collatzStep^[i] (n % 268435456) % 2 = 1)).card <
        2 ^ ((Finset.range m).filter (fun i => collatzStep^[i] (n % 268435456) % 2 = 0)).card *
        1000 ^ ((Finset.range m).filter (fun i => collatzStep^[i] (n % 268435456) % 2 = 1)).card
  · obtain ⟨m, _hm, he, hratio⟩ := hc
    exact OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1.lift_cert n (n % 268435456) 28 m
      (by norm_num [Nat.mod_mod]) he hratio
  · have hres : ∀ m : ℕ, m ≤ 44 →
        let r := n % 268435456
        let e := ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card
        let o := ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card
        e ≤ 28 → 2 ^ e * 1000 ^ o ≤ 3001 ^ o := by
      intro m hm
      dsimp only
      intro he
      exact Nat.le_of_not_lt (fun hratio => hc ⟨m, hm, he, hratio⟩)
    rcases split1024 _ h1024 with hg | hg | hg | hg
    · exact h1 n hn hg hmod3 hres
    · exact h2 n hn hg hmod3 hres
    · exact h3 n hn hg hmod3 hres
    · exact h4 n hn hg hmod3 hres

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H2_R2
