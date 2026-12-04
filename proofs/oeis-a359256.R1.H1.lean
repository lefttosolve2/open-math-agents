import OMAReductions.R_oeis_a359256_R1

namespace OMA.H1aux
open OMA.S_oeis_a359256

lemma lt_of_mem_sum (L : List ℕ) (y : ℕ) (hy : y ∈ L) : y < L.sum + 1 := by
  have := List.le_sum_of_mem hy
  omega

lemma next_spec (L : List ℕ) (hx : 2 ≤ L.getLastD 0) :
    0 < next L ∧ next L ∉ L ∧
      ∀ p : ℕ, p.Prime → p ∣ L.getLastD 0 + next L → p ∣ next L := by
  set x := L.getLastD 0 with hxdef
  set K := L.sum + 1 with hK
  have hpow : 1 ≤ x ^ K := Nat.one_le_pow _ _ (by omega)
  have hlt : K < x ^ K := Nat.lt_pow_self (by omega)
  have hne : ({m : ℕ | 0 < m ∧ m ∉ L ∧ ∀ p : ℕ, p.Prime → p ∣ L.getLastD 0 + m → p ∣ m}).Nonempty := by
    refine ⟨x * (x ^ K - 1), ?_, ?_, ?_⟩
    · have : 0 < x ^ K - 1 := by omega
      positivity
    · intro hm
      have h1 := lt_of_mem_sum L _ hm
      have h2 : x ^ K - 1 ≤ x * (x ^ K - 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · intro p hp hd
      have he : x + x * (x ^ K - 1) = x ^ (K + 1) := by
        have key : ∀ y : ℕ, 1 ≤ y → x + x * (y - 1) = x * y := by
          intro y hy
          obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
          simp [mul_add, add_comm]
        rw [key _ hpow]; ring
      rw [← hxdef, he] at hd
      exact Dvd.dvd.mul_right (hp.dvd_of_dvd_pow hd) _
  exact Nat.sInf_mem hne

lemma inv (k : ℕ) : 1 ∈ terms k ∧ 2 ≤ (terms k).getLastD 0 := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨p0, pn, _⟩ := next_spec _ h2
    refine ⟨?_, ?_⟩
    · show 1 ∈ terms k ++ [next (terms k)]
      exact List.mem_append_left _ h1
    · show 2 ≤ (terms k ++ [next (terms k)]).getLastD 0
      rw [List.getLastD_eq_getLast?, List.getLast?_concat]
      simp only [Option.getD_some]
      by_contra hc
      have : next (terms k) = 1 := by omega
      exact pn (this ▸ h1)

end OMA.H1aux

theorem OMA.solution : OMA.R_oeis_a359256_R1.H1 := by
  intro k
  obtain ⟨_, h2⟩ := OMA.H1aux.inv k
  obtain ⟨a, b, _⟩ := OMA.H1aux.next_spec _ h2
  exact ⟨a, b⟩
