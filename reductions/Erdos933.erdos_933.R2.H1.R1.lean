import OMAReductions.R_Erdos933_erdos_933_R2

/-! Replace the endpoint search by finite rows of least unsigned inverse residues.
The cost of an entry is its residue times the sum of its two exponents. -/
namespace OMA.R_Erdos933_erdos_933_R2_H1_R1

/-- A single sufficiently inexpensive row entry produces an endpoint past the requested cutoff. -/
def H1 : Prop := ∀ (C : ℝ) (N a b : ℕ), 0 < b → 0 < a → a ≤ 2 * 3^(b-1) →
    let r := 2^(2 * 3^(b-1) - a) % 3^b
    max (2*⌈|C|⌉₊+2) (N+2) * min r (3^b-r) * (a+b) < 3^b →
    ∃ n : ℕ, N ≤ n ∧ (2^a ∣ n ∨ 2^a ∣ n+1) ∧ (3^b ∣ n ∨ 3^b ∣ n+1) ∧
      C*(n:ℝ)*Real.log n < ((2^a*3^b : ℕ) : ℝ)

/-- Some row contains an entry with normalized cost below every prescribed threshold. -/
def H2 : Prop := ∀ K : ℕ, ∃ b a : ℕ, 0 < b ∧ 0 < a ∧ a ≤ 2 * 3^(b-1) ∧
    let r := 2^(2 * 3^(b-1) - a) % 3^b
    K * min r (3^b-r) * (a+b) < 3^b

theorem main : H1 → H2 → OMA.R_Erdos933_erdos_933_R2.H1 := by
  intro localEntry rows C
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨b,a,hb,ha,hperiod,hsmall⟩ := rows (max (2*⌈|C|⌉₊+2) (N+2))
  obtain ⟨n,hn,h₂,h₃,hlt⟩ := localEntry C N a b hb ha hperiod hsmall
  exact ⟨n,hn,a,b,h₂,h₃,hlt⟩

end OMA.R_Erdos933_erdos_933_R2_H1_R1
