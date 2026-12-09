import OMAStatements.S_oeis_a194263

open OMA.S_oeis_a194263

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a194263.main) := by
  classical
  intro h
  have hA (n : ℕ) (h1 : 168 ∣ n) (h2 : n ∣ 336) : A n = 337 * 673 * 1009 := by
    obtain ⟨b, hb⟩ := h2
    have bound {p : ℕ} (hp : p.Prime) : (∃ i, p = n * i + 1) → p = 337 ∨ p = 673 ∨ 1009 ≤ p := by
      rintro ⟨i, rfl⟩
      obtain ⟨j, ej⟩ := dvd_mul_of_dvd_left h1 i
      rw [ej] at hp ⊢
      by_cases hj : j < 6
      · interval_cases j <;> first | omega | norm_num at hp
      omega
    unfold A
    refine IsLeast.csInf_eq ⟨?_, ?_⟩
    · refine ⟨337, 673, 1009, ?_, ?_, ?_, ?_, ?_, ⟨b, ?_⟩, ⟨b * 2, ?_⟩, ⟨b * 3, ?_⟩, rfl⟩ <;>
        norm_num [← mul_assoc, ← hb]
    · rintro _ ⟨p, q, r, hp, hq, hr, pq, qr, ep, eq, er, rfl⟩
      have := bound hp ep
      have := bound hq eq
      have := bound hr er
      gcongr <;> omega
  have h168 : 0 < 168 ∧ _ := ⟨by omega, hA 168 dvd_rfl (by decide)⟩
  have ex : ∃ i, 0 < i ∧ A i = _ := ⟨168, h168⟩
  obtain ⟨pos, val⟩ := Nat.find_spec ex
  have first : IsFirstRepeat _ :=
    ⟨pos, ⟨336, by have := Nat.find_min' ex h168; omega, (hA 336 (by decide) dvd_rfl).trans val.symm⟩,
      fun i hi lt e => Nat.find_min ex lt ⟨hi, e.trans val⟩⟩
  let m := Nat.count IsFirstRepeat (Nat.find ex) + 1
  have hit : 337 * 673 * 1009 = A (2 * m + 1) := by
    simpa [a, m, val, Nat.nth_count first] using h m (by omega)
  unfold A at hit
  obtain ⟨p, q, r, hp, hq, hr, _, _, ep, eq, er, e⟩ :=
    Nat.sInf_mem (Set.nonempty_iff_ne_empty.2 fun s =>
      absurd (hit.trans (Nat.sInf_eq_zero.2 (.inr s))) (by omega))
  have P : Nat.Prime 337 := by norm_num
  have d : 337 ∣ p * q * r := by rw [← hit.trans e]; decide
  simp only [P.dvd_mul, hp.dvd_iff_eq P.ne_one, hq.dvd_iff_eq P.ne_one, hr.dvd_iff_eq P.ne_one] at d
  have ⟨k, hk⟩ : ∃ k, 337 = (2 * m + 1) * k + 1 := by
    rcases d with (rfl | rfl) | rfl <;> assumption
  obtain ⟨b, hb⟩ :=
    ((Odd.coprime_two_right ⟨m, rfl⟩).pow_right 4).dvd_of_dvd_mul_left (n := 21)
      ⟨k, by norm_num; omega⟩
  have : _ ≤ 43 * 127 * 211 := hit.le.trans (Nat.sInf_le <| by
    refine ⟨43, 127, 211, ?_, ?_, ?_, ?_, ?_, ⟨b * 2, ?_⟩, ⟨b * 6, ?_⟩, ⟨b * 10, ?_⟩, rfl⟩ <;>
      norm_num [← mul_assoc, ← hb])
  omega
