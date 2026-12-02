import OMAStatements.S_oeis_a337431

open OMA.S_oeis_a337431

private theorem factor34 : GreatestPrimeFactor (2^34-1) 131071 := by
  refine ⟨by norm_num, by decide, ?_⟩
  intro q hq hd
  change q ∣ 3 * (43691 * 131071) at hd
  rcases hq.dvd_mul.mp hd with h | h
  · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
  · rcases hq.dvd_mul.mp h with h | h
    · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
    · exact Nat.le_of_dvd (by decide) h

private theorem factor51 : GreatestPrimeFactor (2^51-1) 131071 := by
  refine ⟨by norm_num, by decide, ?_⟩
  intro q hq hd
  change q ∣ 7 * (103 * (2143 * (11119 * 131071))) at hd
  rcases hq.dvd_mul.mp hd with h | h
  · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
  · rcases hq.dvd_mul.mp h with h | h
    · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
    · rcases hq.dvd_mul.mp h with h | h
      · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
      · rcases hq.dvd_mul.mp h with h | h
        · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
        · exact Nat.le_of_dvd (by decide) h

private theorem first : FirstRepeat 34 51 := by
  refine ⟨⟨by decide, 131071, factor34, factor51⟩, ?_⟩
  intro j ⟨hgt,p,hp,hj⟩
  have hp' : p = 131071 := le_antisymm
    (factor34.2.2 p hp.1 hp.2.1) (hp.2.2 _ factor34.1 factor34.2.1)
  subst p
  by_contra! hlt
  have cert : ∀ i : Fin 16, ¬ (131071 : ℕ) ∣ 2^(35+i.val)-1 := by decide
  let i : Fin 16 := ⟨j-35, by omega⟩
  have hi : 35+i.val = j := by dsimp [i]; omega
  exact cert i (hi ▸ hj.2.1)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a337431.main) := by
  intro h
  have hbad := h.2 34 51 (by decide) (by decide) first
  omega
