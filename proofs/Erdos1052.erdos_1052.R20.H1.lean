import OMAReductions.R_Erdos1052_erdos_1052_R20

namespace A5E1052

lemma pow_mod_five (p e : ℕ) (hp : p % 5 ≠ 0) : p ^ e % 5 = (p % 5) ^ (e % 4) % 5 := by
  have h4 : p ^ 4 % 5 = 1 := by
    rw [Nat.pow_mod]
    have : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
    rcases this with h | h | h | h <;> rw [h]
  have hq : ∀ q r, p ^ (4 * q + r) % 5 = p ^ r % 5 := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 4 * (q + 1) + r = 4 + (4 * q + r) by ring, pow_add, Nat.mul_mod, h4, one_mul,
        Nat.mod_mod, ih]
  conv_lhs => rw [← Nat.div_add_mod e 4]
  rw [hq, Nat.pow_mod]

lemma crit (p e : ℕ) (hp : p.Prime) (h5 : p ≠ 5) :
    (5 ∣ 1 + p ^ e ↔ (p % 5 = 4 ∧ e % 2 = 1) ∨ ((p % 5 = 2 ∨ p % 5 = 3) ∧ e % 4 = 2)) := by
  have hp5 : p % 5 ≠ 0 := by
    intro h
    have h' : 5 ∣ p := Nat.dvd_of_mod_eq_zero h
    exact h5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h').symm
  have key := pow_mod_five p e hp5
  have he2 : e % 2 = e % 4 % 2 := (Nat.mod_mod_of_dvd e (by norm_num)).symm
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, key, he2]
  have ha : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
  have hr : e % 4 = 0 ∨ e % 4 = 1 ∨ e % 4 = 2 ∨ e % 4 = 3 := by omega
  rcases ha with ha | ha | ha | ha <;> rcases hr with hr | hr | hr | hr <;>
    simp only [ha, hr] <;> decide

end A5E1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R20.H1 := by
  refine ⟨fun p e hp h5 _ => A5E1052.crit p e hp h5, ?_⟩
  intro n hn hprod D₅
  have hval : n.factorization 5 =
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 5 := by
    have h1 : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 5 =
        (2 * n).factorization 5 := by rw [hprod]
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply] at h1
    rw [Nat.factorization_mul (by norm_num) hn.ne', Finsupp.add_apply] at h1
    have h25 : (2:ℕ).factorization 5 = 0 := by
      rw [Nat.factorization_eq_zero_iff]
      right; left
      norm_num
    rw [h25, zero_add] at h1
    exact h1.symm
  have hsub : D₅ ⊆ n.primeFactors := fun p hp =>
    Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1
  have hsum : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 5 =
      ∑ p ∈ D₅, (1 + p ^ n.factorization p).factorization 5 := by
    symm
    apply Finset.sum_subset hsub
    intro p hp hpD
    rw [Nat.factorization_eq_zero_iff]
    right; left
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases h5 : p = 5
    · subst h5
      have he : 1 ≤ n.factorization 5 :=
        (Nat.Prime.dvd_iff_one_le_factorization hpp hn.ne').mp (Nat.dvd_of_mem_primeFactors hp)
      intro hd
      have h1 : 5 ∣ 5 ^ n.factorization 5 := dvd_pow_self 5 (by omega)
      rw [add_comm] at hd
      have h2 : 5 ∣ 1 := (Nat.dvd_add_right h1).mp hd
      norm_num at h2
    · intro hd
      exact hpD (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h5, hp⟩,
        (A5E1052.crit p _ hpp h5).mp hd⟩)
  have hpos : ∀ p ∈ D₅, 1 ≤ (1 + p ^ n.factorization p).factorization 5 := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hpe := Finset.mem_erase.mp hp'.1
    have hd : 5 ∣ 1 + p ^ n.factorization p :=
      (A5E1052.crit p _ (Nat.prime_of_mem_primeFactors hpe.2) hpe.1).mpr hp'.2
    exact (Nat.Prime.dvd_iff_one_le_factorization (by norm_num) (by positivity)).mp hd
  have hmain : n.factorization 5 = ∑ p ∈ D₅, (1 + p ^ n.factorization p).factorization 5 :=
    hval.trans hsum
  have hcard : D₅.card ≤ n.factorization 5 := by
    rw [hmain, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum hpos
  have h5dvd : 5 ∣ n ↔ 1 ≤ n.factorization 5 :=
    Nat.Prime.dvd_iff_one_le_factorization (by norm_num) hn.ne'
  have hempty : ¬ 5 ∣ n ↔ D₅ = ∅ := by
    constructor
    · intro h
      have h0 : n.factorization 5 = 0 := by
        rw [h5dvd] at h
        omega
      rw [← Finset.card_eq_zero]
      omega
    · intro h
      rw [h5dvd, hmain, h, Finset.sum_empty]
      omega
  refine ⟨hmain, hcard, hempty, ?_, ?_⟩
  · intro h2
    by_contra hn5
    have hD := hempty.mp hn5
    have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    have h2dvd : 2 ∣ n :=
      (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hn.ne').mpr (by omega)
    have h2mem : 2 ∈ D₅ := Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn.ne'⟩⟩,
        Or.inr ⟨Or.inl (by norm_num), by rw [hfac]; exact h2⟩⟩
    rw [hD] at h2mem
    simp at h2mem
  · constructor
    · intro h1
      have hc1 : D₅.card ≤ 1 := h1 ▸ hcard
      have hne : D₅ ≠ ∅ := fun h => by
        rw [← hempty] at h
        exact h (h5dvd.mpr (by omega))
      have hc : D₅.card = 1 := by
        have : 0 < D₅.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
        omega
      obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp hc
      refine ⟨p₀, hp₀, ?_⟩
      rw [hmain, hp₀, Finset.sum_singleton] at h1
      exact h1
    · rintro ⟨p₀, hp₀, h1⟩
      rw [hmain, hp₀, Finset.sum_singleton, h1]
