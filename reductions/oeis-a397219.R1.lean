import OMAStatements.S_oeis_a397219

namespace OMA.R_oeis_a397219_R1

open OMA.S_oeis_a397219

/-- Every prime appears as an entry of the triangle. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → ∃ i : ℕ, 1 ≤ i ∧ a i = p

/-- When a positive power of a prime appears, its next power also appears. -/
def H2 : Prop := ∀ p e : ℕ, p.Prime → 0 < e →
  (∃ i : ℕ, 1 ≤ i ∧ a i = p ^ e) → ∃ i : ℕ, 1 ≤ i ∧ a i = p ^ (e + 1)

lemma build_length (N : ℕ) : (build N).length = N := by
  induction N with
  | zero => rfl
  | succ N ih => simp [build, ih]

lemma a_succ (N : ℕ) : a (N + 1) =
    if N = 0 then 2 else next (build N) (row N) (col N) := by
  unfold a
  rw [build, Nat.add_sub_cancel, List.getD_append_right]
  · simp [build_length]
  · simp [build_length]

lemma build_mem {m N : ℕ} (h : m ∈ build N) : ∃ i : ℕ, 1 ≤ i ∧ a i = m := by
  induction N with
  | zero => simp [build] at h
  | succ N ih =>
    rw [build] at h
    rcases List.mem_append.mp h with h | h
    · exact ih h
    · exact ⟨N + 1, by omega, (a_succ N).trans (List.mem_singleton.mp h).symm⟩

lemma gcd_of_prime_power {p e m b : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    (hpm : p ∣ m) (h : 1 < (p ^ e).gcd b) : 1 < m.gcd b := by
  have hpb : p ∣ b := by
    by_contra hn
    exact h.ne' (((hp.coprime_iff_not_dvd).2 hn).pow_left e).gcd_eq_one
  exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b hm)
    (Nat.dvd_gcd hpm hpb))

lemma not_large_prime_power {p e m : ℕ} {l : List ℕ} {n k : ℕ}
    (hp : p.Prime) (hm : 1 ≤ m) (hpm : p ∣ m) (hfresh : m ∉ l)
    (hlarge : m < p ^ e) (ht : next l n k = p ^ e) : False := by
  let candidates : Set ℕ := {x : ℕ | 1 ≤ x ∧ x ∉ l ∧
    (k < n → 1 < x.gcd (l.getD (idx (n - 1) k) 0)) ∧
    (0 < k → 1 < x.gcd (l.getD (idx (n - 1) (k - 1)) 0) ∧
      1 < x.gcd (l.getD (idx n (k - 1)) 0))}
  change sInf candidates = p ^ e at ht
  have hne : candidates.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at ht
    exact (pow_ne_zero e hp.ne_zero) ht.symm
  have hg : p ^ e ∈ candidates := ht ▸ Nat.sInf_mem hne
  have hmem : m ∈ candidates := ⟨hm, hfresh,
    fun h => gcd_of_prime_power hp hm hpm (hg.2.2.1 h),
    fun h => ⟨gcd_of_prime_power hp hm hpm (hg.2.2.2 h).1,
      gcd_of_prime_power hp hm hpm (hg.2.2.2 h).2⟩⟩
  have hbound := Nat.sInf_le hmem
  rw [ht] at hbound
  exact (not_le_of_gt hlarge) hbound

/-- Before a prime power is placed, every smaller multiple of its prime has appeared. -/
lemma prime_power_dominates {p e m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) (hpm : p ∣ m)
    (hlarge : m < p ^ e) (hpower : ∃ i : ℕ, 1 ≤ i ∧ a i = p ^ e) :
    ∃ i : ℕ, 1 ≤ i ∧ a i = m := by
  obtain ⟨i, hi, heq⟩ := hpower
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  rw [a_succ] at heq
  have hN : N ≠ 0 := by
    intro h
    simp [h] at heq
    omega
  rw [if_neg hN] at heq
  by_contra hf
  exact not_large_prime_power hp (by omega) hpm (fun h => hf (build_mem h)) hlarge heq

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397219.main := by
  intro hprime hstep m hm
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hall : ∀ e : ℕ, ∃ i : ℕ, 1 ≤ i ∧ a i = p ^ (e + 1) := by
    intro e
    induction e with
    | zero => simpa using hprime p hp
    | succ e ih => exact hstep p (e + 1) hp (by omega) ih
  apply prime_power_dominates hp hm hpm _ (hall m)
  calc
    m < m + 1 := Nat.lt_succ_self m
    _ < 2 ^ (m + 1) := Nat.lt_two_pow_self
    _ ≤ p ^ (m + 1) := Nat.pow_le_pow_left hp.two_le (m + 1)

end OMA.R_oeis_a397219_R1
