import OMAReductions.R_oeis_a154417_R1_H2_R1

namespace OMA.R_oeis_a154417_R1_H2_R1_H2_R1

private def HasWitness (n : ℕ) : Prop :=
  ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 0 < s ∧ 0 < t ∧ p + Nat.fib s + Nat.fib (3*t)/2 = n

private def offsets : List ℕ := [2, 3, 4, 5, 6, 7, 9]

private theorem offset_spec {d : ℕ} (h : d ∈ offsets) :
    ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ Nat.fib s + Nat.fib (3*t)/2 = d := by
  simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 1, by decide +kernel⟩
  · exact ⟨3, 1, by decide +kernel⟩
  · exact ⟨4, 1, by decide +kernel⟩
  · exact ⟨1, 2, by decide +kernel⟩
  · exact ⟨5, 1, by decide +kernel⟩
  · exact ⟨4, 2, by decide +kernel⟩
  · exact ⟨5, 2, by decide +kernel⟩

/-- Every integer from 451 through 30000 has the required representation. -/
def H1 : Prop := ∀ n : ℕ, 450 < n → n ≤ 30000 → HasWitness n

/-- Above 30000, only inputs that lack a witness at the fixed Fibonacci offsets remain. -/
def H2 : Prop := ∀ n : ℕ, 30000 < n →
  (∀ d ∈ offsets, ¬ ((n-d).Prime ∧ Odd (n-d))) → HasWitness n

theorem main : H1 → H2 → OMA.R_oeis_a154417_R1_H2_R1.H2 := by
  intro h1 h2 n hlo _
  rcases le_or_gt n 30000 with hb | hb
  · exact h1 n hlo hb
  by_cases h : ∃ d ∈ offsets, (n-d).Prime ∧ Odd (n-d)
  · obtain ⟨d, hd, hp, ho⟩ := h
    obtain ⟨s,t,hs,ht,he⟩ := offset_spec hd
    have hdle : d ≤ n := by
      simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    exact ⟨n-d,s,t,hp,ho,hs,ht,by omega⟩
  · exact h2 n hb (fun d hd hp => h ⟨d,hd,hp⟩)

end OMA.R_oeis_a154417_R1_H2_R1_H2_R1
