import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R1

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R1.H3.R1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R1.H1 := by
  intro p v m i hp hv hi hm
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  intro n
  have hn : n = p ^ (w + 1) * m + i := rfl
  have hp1 : 1 < p := hp.one_lt
  have hp0 : 0 < p := hp.pos
  have hip : ∀ a, a ≠ 0 → i < p ^ a := fun a ha => lt_of_lt_of_le hi (Nat.le_self_pow ha p)
  have hdiv : ∀ b, n / p ^ (w + 1 + b) = m / p ^ b := by
    intro b
    rw [pow_add, ← Nat.div_div_eq_div_mul]
    congr 1
    rw [hn, show p ^ (w + 1) * m + i = i + p ^ (w + 1) * m from Nat.add_comm _ _,
      Nat.add_mul_div_left _ _ (pow_pos hp0 _), Nat.div_eq_of_lt (hip _ (by omega)), Nat.zero_add]
  have hlow : n % p = i := by
    rw [hn, show p ^ (w + 1) * m + i = i + p * (p ^ w * m) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  have hmid : ∀ a, 1 ≤ a → a ≤ w → n / p ^ a % p = 0 := by
    intro a ha1 haw
    have e : n = i + p ^ a * (p * (p ^ (w - a) * m)) := by
      have e2 : w + 1 = a + (1 + (w - a)) := by omega
      rw [hn, e2, pow_add, pow_add, pow_one]
      ring
    rw [e, Nat.add_mul_div_left _ _ (pow_pos hp0 _), Nat.div_eq_of_lt (hip a (by omega)),
      Nat.zero_add, Nat.mul_mod_right]
  have hlog : Nat.log p n = Nat.log p m + (w + 1) := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · calc p ^ (Nat.log p m + (w + 1)) = p ^ (w + 1) * p ^ (Nat.log p m) := by
            rw [pow_add, Nat.mul_comm]
        _ ≤ p ^ (w + 1) * m := Nat.mul_le_mul_left _ (Nat.pow_log_le_self p (by omega))
        _ ≤ n := by rw [hn]; exact Nat.le_add_right _ _
    · have h1 : m < p ^ (Nat.log p m + 1) := Nat.lt_pow_succ_log_self hp1 m
      calc n = p ^ (w + 1) * m + i := hn
        _ < p ^ (w + 1) * m + p ^ (w + 1) := Nat.add_lt_add_left (hip _ (by omega)) _
        _ = p ^ (w + 1) * (m + 1) := by ring
        _ ≤ p ^ (w + 1) * p ^ (Nat.log p m + 1) := Nat.mul_le_mul_left _ h1
        _ = p ^ (Nat.log p m + (w + 1) + 1) := by
            rw [← pow_add]
            congr 1
            omega
  rw [hlog]
  have hset : (Finset.Ico 1 (Nat.log p m + (w + 1) + 2)).filter
        (fun j => p ≤ 2 * (n / p ^ (j - 1) % p)) =
      ((Finset.Ico 1 (Nat.log p m + 2)).filter
        (fun j => p ≤ 2 * (m / p ^ (j - 1) % p))).image (· + (w + 1)) ∪
      ({1} : Finset ℕ).filter (fun _ => p ≤ 2 * i) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_Ico,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hj1, hj2⟩, hP⟩
      by_cases hj : j = 1
      · subst hj
        right
        refine ⟨rfl, ?_⟩
        simpa [hlow] using hP
      · by_cases hjw : j ≤ w + 1
        · exfalso
          rw [hmid (j - 1) (by omega) (by omega)] at hP
          omega
        · left
          refine ⟨j - (w + 1), ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
          have e : j - 1 = w + 1 + (j - (w + 1) - 1) := by omega
          rw [e, hdiv] at hP
          exact hP
    · rintro (⟨e, ⟨⟨he1, he2⟩, hP⟩, rfl⟩ | ⟨rfl, hP⟩)
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        have e' : e + (w + 1) - 1 = w + 1 + (e - 1) := by omega
        rw [e', hdiv]
        exact hP
      · refine ⟨⟨le_rfl, by omega⟩, ?_⟩
        simpa [hlow] using hP
  rw [hset, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ (add_left_injective (w + 1))]
  · congr 1
    rw [Finset.filter_singleton]
    split_ifs <;> simp
  · rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_image] at hj1
    obtain ⟨a, ha, hja⟩ := hj1
    rw [Finset.mem_filter, Finset.mem_Ico] at ha
    rw [Finset.mem_filter, Finset.mem_singleton] at hj2
    omega
