import OMAStatements.S_oeis_a252482

/-! Alternative finiteness reduction. H1: fixed-weight finiteness (Round 2 ordinary proof).
H2: uniform weight bound (open). The finite-weight theorem is established in the ordinary mathematical research notes; its formal proof is a separate task. H2 remains open. -/
namespace OMA.R_oeis_a252482_R2

def H1 : Prop := ∀ t : ℕ,
  {n : ℕ | 0 ∉ Nat.digits 10 (12 ^ n) ∧
    ((Nat.digits 5 (n / 4)).filter (fun d => d != 0)).length ≤ t}.Finite

def H2 : Prop := ∃ t : ℕ, ∀ n : ℕ,
  0 ∉ Nat.digits 10 (12 ^ n) →
    ((Nat.digits 5 (n / 4)).filter (fun d => d != 0)).length ≤ t

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a252482.main := by
  intro h1 h2
  obtain ⟨t, ht⟩ := h2
  change {n : ℕ | 0 ∉ Nat.digits 10 (12 ^ n)}.Finite
  apply (h1 t).subset
  intro n hn
  change 0 ∉ Nat.digits 10 (12 ^ n) at hn
  exact ⟨hn, ht n hn⟩

end OMA.R_oeis_a252482_R2
