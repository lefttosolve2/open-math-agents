import FormalConjectures.ErdosProblems.«441»

open Finset in
theorem OMA.solution : type_of% @Erdos441.erdos_441.variants.erdos_upper_bound := by
  classical
  refine ⟨0, fun N => ?_⟩
  have dv {a b : ℕ} (ha : 0 < a) (hab : a < b) (hl : a.lcm b ≤ N) : N / b < N / a := by
    obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, by omega⟩
    have hd : a.gcd (a + c) ≤ c := Nat.le_of_dvd (by omega)
      (by simpa using Nat.dvd_sub (Nat.gcd_dvd_right a (a + c)) (Nat.gcd_dvd_left a (a + c)))
    have hk := a.gcd_mul_lcm (a + c) ▸ Nat.mul_le_mul hd hl
    have hq := Nat.mul_le_mul_right a (Nat.div_mul_le_self N (a + c))
    exact (Nat.le_div_iff_mul_le ha).2 (Nat.le_of_mul_le_mul_right (show (N / (a + c) + 1) * a * (a + c) ≤ N * (a + c) by nlinarith) (by omega))
  have hg : Erdos441.g N ≤ 2 * N.sqrt := csSup_le' <| by
    rintro _ ⟨A, hA, hl, rfl⟩
    rw [← card_filter_add_card_filter_not (fun a => a * a ≤ N)]
    have h1 : (A.filter fun a => a * a ≤ N).card ≤ N.sqrt :=
      (card_le_card fun a ha => by
        rw [mem_filter] at ha
        exact mem_Icc.2 ⟨(mem_Icc.1 (hA ha.1)).1, Nat.le_sqrt.2 ha.2⟩).trans (Nat.card_Icc 1 _).le
    have h2 : (A.filter fun a => ¬ a * a ≤ N).card ≤ N.sqrt :=
      (card_le_card_of_injOn (N / ·) (fun a ha => by
        rw [mem_coe, mem_filter] at ha; have h := mem_Icc.1 (hA ha.1)
        have hlt : N / a < a := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
        exact mem_coe.2 (mem_Icc.2 ⟨Nat.div_pos h.2 (by omega),
          Nat.le_sqrt.2 ((Nat.mul_le_mul_left _ hlt.le).trans (Nat.div_mul_le_self N a))⟩))
        fun a ha b hb hab => by
          rw [mem_coe, mem_filter] at ha hb
          have := mem_Icc.1 (hA ha.1); have := mem_Icc.1 (hA hb.1)
          rcases lt_trichotomy a b with h | h | h
          · exact absurd hab (dv (by omega) h (hl a ha.1 b hb.1)).ne'
          · exact h
          · exact absurd hab (dv (by omega) h (hl b hb.1 a ha.1)).ne).trans (Nat.card_Icc 1 _).le
    omega
  rw [add_zero]
  exact (Real.le_sqrt (by positivity) (by positivity)).2
    (mod_cast (by nlinarith [Nat.sqrt_le N] : Erdos441.g N ^ 2 ≤ 4 * N))
