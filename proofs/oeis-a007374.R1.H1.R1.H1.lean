import OMAReductions.R_oeis_a007374_R1_H1_R1

-- Step oeis-a007374.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a007374.R1.H1.R1
-- Credit: @josusanmartin
-- Writing x = p m with p not dividing m, every prime of p - 1 lies in 2, 3, 7, 43 and divides m, so y = (p - 1) m has the same totient (p - 1) phi(m) and y < x.

lemma oma_tot_list (n : ℕ) : ∀ L : List ℕ, (∀ q ∈ L, q.Prime ∧ q ∣ n) →
    Nat.totient (L.prod * n) = L.prod * Nat.totient n
  | [] => by simp
  | q :: L => by
    intro h
    have hq := h q (by simp)
    have hL := oma_tot_list n L (fun r hr => h r (by simp [hr]))
    rw [List.prod_cons, mul_assoc, Nat.totient_mul_of_prime_of_dvd hq.1 (dvd_mul_of_dvd_right hq.2 _), hL]
    ring

lemma oma_core (x p : ℕ) (L : List ℕ) (hx : 0 < x) (hp : p.Prime) (hpx : p ∣ x) (hp2 : ¬ p ^ 2 ∣ x)
    (hL : L.prod = p - 1) (hq : ∀ q ∈ L, q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 43)
    (hpne : p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 7 ∧ p ≠ 43) (h1806 : 1806 ^ 2 ∣ x) :
    ∃ y, 0 < y ∧ y < x ∧ Nat.totient y = Nat.totient x := by
  obtain ⟨m, rfl⟩ := hpx
  have hm : 0 < m := Nat.pos_of_mul_pos_left hx
  have hpm : ¬ p ∣ m := by
    rintro ⟨k, rfl⟩
    exact hp2 ⟨k, by ring⟩
  have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpm
  have hqm : ∀ q ∈ L, q.Prime ∧ q ∣ m := by
    intro q hqL
    have hq' := hq q hqL
    have hqp : q.Prime := by rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
    have hqx : q ∣ p * m := by
      refine dvd_trans ?_ h1806
      rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
    have hne : q ≠ p := by
      rcases hq' with rfl | rfl | rfl | rfl <;> omega
    have hc : Nat.Coprime q p := (Nat.coprime_primes hqp hp).mpr hne
    exact ⟨hqp, hc.dvd_of_dvd_mul_left hqx⟩
  have hp1 : 2 ≤ p := hp.two_le
  refine ⟨L.prod * m, ?_, ?_, ?_⟩
  · rw [hL]
    exact Nat.mul_pos (by omega) hm
  · rw [hL]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hm
  · rw [oma_tot_list m L hqm, Nat.totient_mul hcop, Nat.totient_prime hp, hL]

theorem OMA.solution : OMA.R_oeis_a007374_R1_H1_R1.H1 := by
  intro x p hx h1 h8 hp hpx hp2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨y, hy0, hyx, hyt⟩ := oma_core x 5 [2, 2] hx (by norm_num) hpx hp2 (by norm_num) (by decide) (by norm_num) h1
    exact ⟨y, hy0, ne_of_lt hyx, hyt⟩
  · obtain ⟨y, hy0, hyx, hyt⟩ := oma_core x 13 [2, 2, 3] hx (by norm_num) hpx hp2 (by norm_num) (by decide) (by norm_num) h1
    exact ⟨y, hy0, ne_of_lt hyx, hyt⟩
  · obtain ⟨y, hy0, hyx, hyt⟩ := oma_core x 17 [2, 2, 2, 2] hx (by norm_num) hpx hp2 (by norm_num) (by decide) (by norm_num) h1
    exact ⟨y, hy0, ne_of_lt hyx, hyt⟩
  · obtain ⟨y, hy0, hyx, hyt⟩ := oma_core x 19 [2, 3, 3] hx (by norm_num) hpx hp2 (by norm_num) (by decide) (by norm_num) h1
    exact ⟨y, hy0, ne_of_lt hyx, hyt⟩
  · obtain ⟨y, hy0, hyx, hyt⟩ := oma_core x 29 [2, 2, 7] hx (by norm_num) hpx hp2 (by norm_num) (by decide) (by norm_num) h1
    exact ⟨y, hy0, ne_of_lt hyx, hyt⟩
  · obtain ⟨y, hy0, hyx, hyt⟩ := oma_core x 37 [2, 2, 3, 3] hx (by norm_num) hpx hp2 (by norm_num) (by decide) (by norm_num) h1
    exact ⟨y, hy0, ne_of_lt hyx, hyt⟩
  · obtain ⟨y, hy0, hyx, hyt⟩ := oma_core x 73 [2, 2, 2, 3, 3] hx (by norm_num) hpx hp2 (by norm_num) (by decide) (by norm_num) h1
    exact ⟨y, hy0, ne_of_lt hyx, hyt⟩
  · obtain ⟨y, hy0, hyx, hyt⟩ := oma_core x 97 [2, 2, 2, 2, 2, 3] hx (by norm_num) hpx hp2 (by norm_num) (by decide) (by norm_num) h1
    exact ⟨y, hy0, ne_of_lt hyx, hyt⟩
  · obtain ⟨y, hy0, hyx, hyt⟩ := oma_core x 109 [2, 2, 3, 3, 3] hx (by norm_num) hpx hp2 (by norm_num) (by decide) (by norm_num) h1
    exact ⟨y, hy0, ne_of_lt hyx, hyt⟩
  · obtain ⟨y, hy0, hyx, hyt⟩ := oma_core x 113 [2, 2, 2, 2, 7] hx (by norm_num) hpx hp2 (by norm_num) (by decide) (by norm_num) h1
    exact ⟨y, hy0, ne_of_lt hyx, hyt⟩
  · obtain ⟨y, hy0, hyx, hyt⟩ := oma_core x 127 [2, 3, 3, 7] hx (by norm_num) hpx hp2 (by norm_num) (by decide) (by norm_num) h1
    exact ⟨y, hy0, ne_of_lt hyx, hyt⟩
  · obtain ⟨y, hy0, hyx, hyt⟩ := oma_core x 163 [2, 3, 3, 3, 3] hx (by norm_num) hpx hp2 (by norm_num) (by decide) (by norm_num) h1
    exact ⟨y, hy0, ne_of_lt hyx, hyt⟩
  · obtain ⟨y, hy0, hyx, hyt⟩ := oma_core x 173 [2, 2, 43] hx (by norm_num) hpx hp2 (by norm_num) (by decide) (by norm_num) h1
    exact ⟨y, hy0, ne_of_lt hyx, hyt⟩
  · obtain ⟨y, hy0, hyx, hyt⟩ := oma_core x 193 [2, 2, 2, 2, 2, 2, 3] hx (by norm_num) hpx hp2 (by norm_num) (by decide) (by norm_num) h1
    exact ⟨y, hy0, ne_of_lt hyx, hyt⟩
  · obtain ⟨y, hy0, hyx, hyt⟩ := oma_core x 197 [2, 2, 7, 7] hx (by norm_num) hpx hp2 (by norm_num) (by decide) (by norm_num) h1
    exact ⟨y, hy0, ne_of_lt hyx, hyt⟩
  · obtain ⟨y, hy0, hyx, hyt⟩ := oma_core x 257 [2, 2, 2, 2, 2, 2, 2, 2] hx (by norm_num) hpx hp2 (by norm_num) (by decide) (by norm_num) h1
    exact ⟨y, hy0, ne_of_lt hyx, hyt⟩
