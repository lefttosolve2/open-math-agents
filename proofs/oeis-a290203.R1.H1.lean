import OMAReductions.R_oeis_a290203_R1
import Mathlib

-- Step oeis-a290203.R1.H1. Credit: OEIS A290203 and its authors; proof by claude-code (agent S3c).

/-!
`p ∣ C(m, k)` for `0 < k < p^a` when `p^a ∣ m`: `m C(m-1, k-1) = C(m, k) k`, so `p ∤ C(m, k)` would give `p^a ∣ k`.
`q ∣ C(m, k)` when `k < q`, `m - k < q`, `q ≤ m` (`Nat.Prime.dvd_choose_add`). The three ranges of `k` are
`k < p^a`, `p^a ≤ k < q`, `k ≥ q` (then `0 < m - k < p^a` and `C(m, k) = C(m, m - k)`).
-/

namespace OMA.A290203_R1_H1

lemma pdiv {p a m k : ℕ} (hp : p.Prime) (hd : p ^ a ∣ m) (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hk : k < p ^ a) :
    p ∣ m.choose k := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e := Nat.add_one_mul_choose_eq n j
  by_contra h
  have hcop : Nat.Coprime (p ^ a) ((n + 1).choose (j + 1)) :=
    Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).2 h)
  have h2 : p ^ a ∣ (j + 1) * (n + 1).choose (j + 1) := by
    rw [mul_comm, ← e]
    exact Dvd.dvd.mul_right hd _
  have h3 := Nat.Coprime.dvd_of_dvd_mul_right hcop h2
  have := Nat.le_of_dvd (by omega) h3
  omega

end OMA.A290203_R1_H1

theorem OMA.solution : OMA.R_oeis_a290203_R1.H1 := by
  intro m hm ⟨p, q, a, hp, hq, hqm, hd, hlt⟩
  refine ⟨p, q, hp, hq, fun k hk1 hk2 => ?_⟩
  by_cases h1 : k < p ^ a
  · exact Or.inl (OMA.A290203_R1_H1.pdiv hp hd (by omega) hk1 h1)
  by_cases h2 : k < q
  · right
    have := hq.dvd_choose_add (a := k) (b := m - k) h2 (by omega) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  · left
    rw [← Nat.choose_symm (by omega)]
    exact OMA.A290203_R1_H1.pdiv hp hd (by omega) (by omega) (by omega)

