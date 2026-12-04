import OMAReductions.R_oeis_a361930_R1

-- Step oeis-a361930.R1.H1: hypothesis H1 of reduction oeis-a361930.R1
-- Primes 5..97 are listed (kernel check); each gets explicit primes p, q, r with p + q^2 + r^3 = P^4.

namespace OMAHelp_oeis_a361930

def chk361 : Bool := (List.range 101).all fun P =>
  !(decide (Nat.Prime P) && decide (5 ≤ P)) || [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97].contains P

end OMAHelp_oeis_a361930

open OMAHelp_oeis_a361930 in
theorem OMA.solution : OMA.R_oeis_a361930_R1.H1 := by
  show ∀ P : ℕ, P ≤ 100 → P.Prime → 5 ≤ P → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = P ^ 4
  have hc : chk361 = true := by decide +kernel
  intro P h1 h2 h3
  unfold chk361 at hc
  simp only [List.all_eq_true, List.mem_range] at hc
  have := hc P (by omega)
  simp only [h2, h3, decide_true, Bool.and_true, Bool.not_true, Bool.false_or,
    List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨613, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2389, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14629, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28549, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83227, 13, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨130171, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨279707, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨707131, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨923509, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1873867, 13, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2825749, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3418627, 7, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4879669, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7890347, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12116707, 23, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13843507, 47, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20150467, 23, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25411387, 13, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28398229, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨38949947, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47458027, 13, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨62740267, 43, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨88529269, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
