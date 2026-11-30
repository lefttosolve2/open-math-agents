import OMAReductions.R_oeis_a079629_R1
import Mathlib

/-!
The twin primes `p ≤ 300` are
3, 5, 11, 17, 29, 41, 59, 71, 101, 107, 137, 149, 179, 191, 197, 227, 239, 269, 281.
For each of them the least twin prime pair above `p ^ 2` lies below `(p + 2) ^ 2`.
-/

namespace A079629Small

theorem twin_list : ∀ p : ℕ, p ≤ 300 → p.Prime → (p + 2).Prime →
    p ∈ ([3, 5, 11, 17, 29, 41, 59, 71, 101, 107, 137, 149, 179, 191, 197, 227, 239, 269, 281] : List ℕ) := by
  decide +kernel

end A079629Small

theorem OMA.solution : OMA.R_oeis_a079629_R1.H1 := by
  intro p hp h1 h2
  have hmem := A079629Small.twin_list p hp h1 h2
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
