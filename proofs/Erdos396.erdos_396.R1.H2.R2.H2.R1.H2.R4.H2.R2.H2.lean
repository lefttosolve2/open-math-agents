import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R2
import Mathlib

namespace OMAA6deLegendre2

theorem b : ∀ l : List ℕ, (∀ x ∈ l, x < 2) → l.count 1 = l.sum
  | [], _ => rfl
  | a :: l, h => by
    have f : a < 2 := h a (by simp)
    have c := b l (fun x hx => h x (by simp [hx]))
    rw [List.count_cons, List.sum_cons, c]
    interval_cases a <;> simp <;> omega

theorem main : ∀ m : ℕ, (Nat.factorial m).factorization 2 + (Nat.digits 2 m).count 1 = m := by
  intro m
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := sub_one_mul_padicValNat_factorial (p := 2) m
  have e := Nat.digit_sum_le 2 m
  have d : (Nat.digits 2 m).count 1 = (Nat.digits 2 m).sum :=
    b _ (fun x hx => Nat.digits_lt_base (by norm_num) hx)
  rw [Nat.factorization_def _ Nat.prime_two, d]
  simp only [show (2:ℕ) - 1 = 1 from rfl, one_mul] at h
  omega

end OMAA6deLegendre2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R2.H2 := OMAA6deLegendre2.main
