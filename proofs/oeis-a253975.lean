import OMAStatements.S_oeis_a253975
import Mathlib

-- k = 3^(2n) - 1: the representations are (3^u - 1, 3^v - 1) with u + v = 2n and 1 <= v <= n.
theorem OMA.solution : type_of% @OMA.S_oeis_a253975.main := fun n _ => by
  have q (j) : 3^j - 1 + 1 = 3^j := Nat.sub_add_cancel (Nat.one_le_pow' _ 2)
  have m {i j} : 3^i ≤ 3^j ↔ i ≤ j := Nat.pow_le_pow_iff_right (by omega)
  have e {x y} : x*y+x+y = 3^(2*n)-1 ↔ (x+1)*(y+1) = 3^(2*n) := by
    have := q (2*n); constructor <;> intro <;> nlinarith
  have d := @Nat.dvd_prime_pow _ Nat.prime_three
  refine ⟨_, ⟨.ofBijective (fun i => ⟨(3^(2*n-1-i.1) - 1, 3^(i.1+1) - 1), ?_, Nat.sub_le_sub_right (m.2 (by omega)) 1, e.2 ?_⟩) ⟨fun i j h => Fin.ext ?_, fun ⟨⟨x, y⟩, h1, h2, h3⟩ => ?_⟩⟩⟩
  · have := q i; omega
  · rw [q, q, ← pow_add]; congr 1; omega
  · have := congrArg (·.1.2 + 1) h; rw [q, q] at this; simpa using this
  · have h := e.1 h3
    obtain ⟨u, -, hu⟩ := d.1 (Dvd.intro _ h)
    obtain ⟨_ | v, -, hv⟩ := d.1 (Dvd.intro_left _ h)
    · omega
    rw [hu, hv, ← pow_add] at h
    have := m.1 h.le; have := m.1 h.ge
    have := m.1 (show 3^(v+1) ≤ 3^u by omega)
    exact ⟨⟨v, by omega⟩, Subtype.ext (by simp [show 2*n-1-v = u by omega]; omega)⟩
