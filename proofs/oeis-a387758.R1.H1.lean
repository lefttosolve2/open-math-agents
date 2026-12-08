import OMAReductions.R_oeis_a387758_R1
import Mathlib

/-!
# oeis-a387758.R1.H1 - a good sequence exists

The witness is `f n = F n * F (n + 1)` with `F` the Fermat numbers `2 ^ (2 ^ n) + 1`. It is
positive and strictly increasing (hence injective), so in the rule only the branch
`f (n - 2) < f (n - 1)` occurs. There `F n` divides both `f (n - 1)` and `f n`, giving a common
factor at least `3`, while the four Fermat numbers in `f n` and `f (n - 2)` are distinct, hence
pairwise coprime (`Nat.coprime_fermatNumber_fermatNumber`).
-/

open Nat in
theorem OMA.solution : OMA.R_oeis_a387758_R1.H1 := by
  have hmono : StrictMono (fun n => fermatNumber n * fermatNumber (n + 1)) := fun a b hab =>
    Nat.mul_lt_mul'' (fermatNumber_strictMono hab) (fermatNumber_strictMono (by omega))
  refine ⟨fun n => fermatNumber n * fermatNumber (n + 1), ?_, hmono.injective.injOn, ?_⟩
  · intro n _
    have h1 := three_le_fermatNumber n
    have h2 := three_le_fermatNumber (n + 1)
    exact Nat.mul_pos (by omega) (by omega)
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hlt : fermatNumber m * fermatNumber (m + 1) <
        fermatNumber (m + 1) * fermatNumber (m + 1 + 1) := hmono (by omega)
    show OMA.S_oeis_a387758.Rule (fermatNumber m * fermatNumber (m + 1))
      (fermatNumber (m + 1) * fermatNumber (m + 1 + 1))
      (fermatNumber (m + 2) * fermatNumber (m + 2 + 1))
    refine ⟨fun _ => ⟨?_, ?_⟩, fun h => absurd h (lt_asymm hlt)⟩
    · have h3 := three_le_fermatNumber (m + 2)
      have hd : fermatNumber (m + 2) ∣ Nat.gcd (fermatNumber (m + 2) * fermatNumber (m + 2 + 1))
          (fermatNumber (m + 1) * fermatNumber (m + 1 + 1)) :=
        Nat.dvd_gcd (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _)
      have hpos : 0 < Nat.gcd (fermatNumber (m + 2) * fermatNumber (m + 2 + 1))
          (fermatNumber (m + 1) * fermatNumber (m + 1 + 1)) :=
        Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (by omega)
          (by have := three_le_fermatNumber (m + 2 + 1); omega))
      have := Nat.le_of_dvd hpos hd
      omega
    · exact Nat.Coprime.mul_left
        (Nat.Coprime.mul_right (coprime_fermatNumber_fermatNumber (by omega))
          (coprime_fermatNumber_fermatNumber (by omega)))
        (Nat.Coprime.mul_right (coprime_fermatNumber_fermatNumber (by omega))
          (coprime_fermatNumber_fermatNumber (by omega)))
