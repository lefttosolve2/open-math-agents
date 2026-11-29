import OMAReductions.R_Erdos396_erdos_396_R11_H2_R3
import Mathlib

namespace Go1

lemma step (p m r : ℕ) (hp : 2 ≤ p) :
    Odd ((2*m)/p^(r+1)) ↔ p ≤ 2*((m/p^r)%p) + ((2*m)/p^r)%2 := by
  have hpos : 0 < p^r := pow_pos (by omega) r
  have hq : (2*m)/p^(r+1) = ((2*m)/p^r)/p := by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  rw [hq]
  have h1 : 2*(m/p^r) ≤ (2*m)/p^r := by
    rw [Nat.le_div_iff_mul_le hpos]
    have := Nat.div_mul_le_self m (p^r)
    nlinarith
  have h2 : (2*m)/p^r < 2*(m/p^r)+2 := by
    rw [Nat.div_lt_iff_lt_mul hpos]
    have := Nat.lt_mul_div_succ m hpos
    nlinarith
  generalize (2*m)/p^r = q at *
  generalize m/p^r = a at *
  have ha := Nat.div_add_mod a p
  have hd : a % p < p := Nat.mod_lt _ (by omega)
  generalize a / p = x at *
  generalize a % p = d at *
  obtain ⟨c, hc⟩ : ∃ c, q = 2*a + c := ⟨q - 2*a, by omega⟩
  have hc1 : c ≤ 1 := by omega
  have hqc : q % 2 = c := by omega
  rw [hqc]
  have hq2 : q = (2*d + c) + p*(2*x) := by rw [hc, ← ha]; ring
  rw [hq2, Nat.add_mul_div_left _ _ (by omega : 0 < p)]
  by_cases h : p ≤ 2*d + c
  · have : (2*d+c)/p = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [this]
    exact iff_of_true ⟨x, by ring⟩ h
  · have : (2*d+c)/p = 0 := Nat.div_eq_of_lt (by omega)
    rw [this]
    refine iff_of_false ?_ h
    rintro ⟨w, hw⟩
    omega

end Go1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R11_H2_R3.H1 := by
  intro p m e hp he
  constructor
  · rintro ⟨h0, hd⟩ r
    induction r with
    | zero => intro h; omega
    | succ r ih =>
      intro _ hr
      rw [Go1.step p m r hp]
      rcases Nat.eq_zero_or_pos r with h | h
      · subst h
        simpa using h0
      · have ho := ih h (by omega)
        have := hd r h (by omega)
        rw [Nat.odd_iff.mp ho]
        exact this
  · intro h
    refine ⟨?_, ?_⟩
    · have := (Go1.step p m 0 hp).mp (by simpa using h 1 le_rfl he)
      simpa using this
    · intro d hd1 hde
      have := (Go1.step p m d hp).mp (h (d+1) (by omega) (by omega))
      rw [Nat.odd_iff.mp (h d hd1 (by omega))] at this
      exact this
