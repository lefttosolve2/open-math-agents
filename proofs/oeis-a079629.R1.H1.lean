import OMAReductions.R_oeis_a079629_R1

-- Step oeis-a079629.R1.H1: hypothesis H1 of reduction oeis-a079629.R1
-- Twin primes up to 300 are listed (kernel check); each gets an explicit twin pair r, r+2 in (p^2, (p+2)^2).

namespace OMAHelp_oeis_a079629

def chk079 : Bool := (List.range 301).all fun p =>
  !(decide (Nat.Prime p) && decide (Nat.Prime (p + 2))) || [3, 5, 11, 17, 29, 41, 59, 71, 101, 107, 137, 149, 179, 191, 197, 227, 239, 269, 281].contains p

end OMAHelp_oeis_a079629

open OMAHelp_oeis_a079629 in
theorem OMA.solution : OMA.R_oeis_a079629_R1.H1 := by
  show ∀ p : ℕ, p ≤ 300 → p.Prime → (p + 2).Prime → ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2
  have hc : chk079 = true := by decide +kernel
  intro p h1 h2 h3
  unfold chk079 at hc
  simp only [List.all_eq_true, List.mem_range] at hc
  have := hc p (by omega)
  simp only [h2, h3, decide_true, Bool.and_true, Bool.not_true, Bool.false_or,
    List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨311, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨857, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1697, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3527, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5099, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10271, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11489, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18911, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22271, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32057, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨36527, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨38921, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨51719, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨57191, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨72467, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨78977, by norm_num, by norm_num, by norm_num, by norm_num⟩
