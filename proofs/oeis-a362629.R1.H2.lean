import OMAReductions.R_oeis_a362629_R1

/- If p is absent, use -1 mod p. If p occurs, the residues 1 and -2
cannot both fail: their obstructions would be distinct members with
a prime sum-plus-one strictly larger than and divisible by p. -/

theorem OMA.solution : OMA.R_oeis_a362629_R1.H2 := by
  intro S good large p hp
  have two := hp.two_le
  by_cases mem : p ∈ S
  · have big := large p mem
    by_cases bad : ∃ q ∈ S, p ∣ 1 + q + 1
    · obtain ⟨q, hq, hdiv⟩ := bad
      refine ⟨p-2, Nat.not_dvd_of_pos_of_lt (by omega) (by omega), ?_⟩
      intro x hx hxdiv
      have ne : x ≠ q := by
        intro eq
        have h : p ∣ (1+q+1) + p - (p-2+x+1) :=
          Nat.dvd_sub (dvd_add hdiv dvd_rfl) hxdiv
        rw [show (1+q+1) + p - (p-2+x+1) = 3 by omega] at h
        exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) big) h
      have h : p ∣ x + q + 1 := by
        rw [show x+q+1 = (p-2+x+1) + (1+q+1) - p by omega]
        exact Nat.dvd_sub (dvd_add hxdiv hdiv) dvd_rfl
      have eq := (Nat.dvd_prime (good.2 x hx q hq ne)).mp h
      have hle := Nat.le_of_dvd (by omega : 0 < p-2+x+1) hxdiv
      have hqle := Nat.le_of_dvd (by omega : 0 < 1+q+1) hdiv
      have hxlarge := large x hx
      omega
    · exact ⟨1, Nat.not_dvd_of_pos_of_lt (by decide) two,
        fun q hq h => bad ⟨q,hq,h⟩⟩
  · refine ⟨p-1, Nat.not_dvd_of_pos_of_lt (by omega) (by omega), ?_⟩
    intro x hx hxdiv
    have h : p ∣ x := by
      rw [show x = p-1+x+1-p by omega]
      exact Nat.dvd_sub hxdiv dvd_rfl
    rcases (Nat.dvd_prime (good.1 x hx)).mp h with h | h
    · omega
    · exact mem (h.symm ▸ hx)
