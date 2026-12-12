import OMAStatements.S_mo_358245
import Mathlib
namespace OMA.S_mo_358245

theorem choose2_step (e : Nat) : choose2 (e + 2 + 1) = choose2 (e + 2 - 1) + 2 * (e + 2) - 1 := by
  show (e + 3) * (e + 2) / 2 = (e + 1) * e / 2 + 2 * (e + 2) - 1
  rw [show (e + 3) * (e + 2) = (e + 1) * e + 2 * (2 * e + 3) by ring,
    Nat.add_mul_div_left _ _ (by norm_num)]
  omega

theorem mc_eq : ∀ k : Nat, monomialCount k = (k + 1) * (k + 2) / 2
  | 0 => rfl
  | k + 1 => by
    rw [monomialCount, mc_eq k,
      show (k + 1 + 1) * (k + 1 + 2) = (k + 1) * (k + 2) + 2 * (k + 2) by ring,
      Nat.add_mul_div_left _ _ (by norm_num)]

end OMA.S_mo_358245

open OMA.S_mo_358245 in
/-- Polynomial identities for the cusp and node parametrizations, and closed forms for the binomial counts reduce the dimension bookkeeping to linear arithmetic. -/
theorem OMA.solution : type_of% @OMA.S_mo_358245.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro t; ring
  · intro a b c e h t
    show _ = 0 + 0 * t + a * (t * t) + b * (t * t * t) + c * (t * t * t * t) +
      e * (t * t * t * t * t) + h * (t * t * t * t * t * t)
    simp only [quadCurve]; ring
  · intro a b c e h; exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · intro u; simp only [nodeBranch1]; ring
  · intro v; simp only [nodeBranch2]; ring
  · intro a b u; simp only [nodeBranch1]; ring
  · intro a b v; simp only [nodeBranch2]; ring
  · intro u v; simp only [nodeBranch1, nodeBranch2]; constructor <;> ring
  · intro d hd
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    rw [Nat.add_sub_cancel, mc_eq]
    show (k + 1) * (k + 2) / 2 = (k + 1 + 1) * (k + 1 + 1 - 1) / 2
    rw [show k + 1 + 1 - 1 = k + 1 by omega, mul_comm]
  · intro d hd
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
    have := choose2_step e
    omega
  · intro d ms h0L h0R hd h1 h2 h3 h4
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
    have := choose2_step e
    omega
  · rfl
