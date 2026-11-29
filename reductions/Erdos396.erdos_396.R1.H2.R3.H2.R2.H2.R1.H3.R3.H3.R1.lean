import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3

/-! Split off the two smallest windows and use single-digit certificates for
large prime divisors of multiplicity one in the remaining windows. -/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3_H3_R1

-- For odd k, k+1 is composite, and no medium prime hits the window.
def H1 : Prop := ∀ k : ℕ, 7 ≤ k → Odd k → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k → p ^ (k + 1) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → k < p → p ≤ 2*k → p ∣ n+1) ∧
    (∀ p : ℕ, p.Prime → 2*k < p → ∀ i : ℕ, i ≤ k → ¬ p^2 ∣ n-i) ∧
    (∀ p : ℕ, p.Prime → 2*k < p → ∀ i : ℕ, i ≤ k → p ∣ n-i →
      ∃ j ∈ Finset.Ico 1 (Nat.log p ((n-i)/p) + 2),
        p ≤ 2 * ((((n-i)/p) / p^(j-1)) % p))

-- Primes in (k+1,2k] cannot hit the window if they divide n+1.
-- For p=k+1 the units digit gives a carry, provided the hit is simple.
def H2 : Prop := ∀ k : ℕ, 7 ≤ k → Even k → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k → p ^ (k + 1) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → k < p → p ≤ 2*k → p ∣ n+1) ∧
    (∀ p : ℕ, p.Prime → k < p → ∀ i : ℕ, i ≤ k → ¬ p^2 ∣ n-i) ∧
    (∀ p : ℕ, p.Prime → 2*k < p → ∀ i : ℕ, i ≤ k → p ∣ n-i →
      ∃ j ∈ Finset.Ico 1 (Nat.log p ((n-i)/p) + 2),
        p ≤ 2 * ((((n-i)/p) / p^(j-1)) % p))

/-- All prime tests below any fixed cutoff can be met simultaneously,
by keeping those large primes out of the window altogether. -/
theorem finite_cutoff_window (k B N : ℕ) (hk : 1 ≤ k) :
    ∃ n : ℕ, k < n ∧ N < n ∧
      (∀ p : ℕ, p.Prime → p ≤ k → p ^ (k + 1) ∣ n + 1) ∧
      (∀ p : ℕ, p.Prime → k < p → p ≤ 2*k → p ∣ n + 1) ∧
      (∀ p : ℕ, 2*k < p → p ≤ B → ∀ i : ℕ, i ≤ k → ¬ p ∣ n - i) := by
  let M := (max B (2*k)).factorial ^ (k+1)
  have hM : 0 < M := pow_pos (Nat.factorial_pos _) _
  let n := (N+k+2)*M - 1
  have hn : n + 1 = (N+k+2)*M := by
    dsimp [n]
    have h := Nat.mul_pos (show 0 < N+k+2 by omega) hM
    omega
  have hbound : N+k+2 ≤ (N+k+2)*M := by
    simpa using Nat.mul_le_mul_left (N+k+2) (show 1 ≤ M by omega)
  have hdvd (p : ℕ) (hp : 0 < p) (hle : p ≤ max B (2*k)) : p ^ (k+1) ∣ n+1 := by
    rw [hn]
    exact (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp hle) _).trans (dvd_mul_left M _)
  have hdiv (p : ℕ) (hp : 0 < p) (hle : p ≤ max B (2*k)) : p ∣ n+1 :=
    (dvd_pow_self p (by omega : k+1 ≠ 0)).trans (hdvd p hp hle)
  refine ⟨n, by omega, by omega, ?_, ?_, ?_⟩
  · exact fun p hp hle => hdvd p hp.pos (by omega)
  · exact fun p hp _ hle => hdiv p hp.pos (by omega)
  · intro p hp hle i hi hhit
    have h := Nat.dvd_sub (hdiv p (by omega) (by omega)) hhit
    rw [show n+1-(n-i) = i+1 by omega] at h
    have := Nat.le_of_dvd (show 0 < i+1 by omega) h
    omega

/-- A witness for the next odd window also works for the preceding even window. -/
theorem even_branch_of_odd (h1 : H1) : H2 := by
  intro k hk he
  have ho : Odd (k + 1) := by
    obtain ⟨a, ha⟩ := he
    exact ⟨a, by omega⟩
  obtain ⟨n, hn, hs, hm, hsq, hd⟩ := h1 (k + 1) (by omega) ho
  have hsmall (p : ℕ) (hp : p.Prime) (hle : p ≤ k + 1) (a : ℕ)
      (ha : a ≤ k + 2) : p ^ a ∣ n + 1 :=
    (pow_dvd_pow p ha).trans (hs p hp hle)
  have hmiss (p i : ℕ) (hp : p.Prime) (hlo : k + 1 < p)
      (hhi : p ≤ 2 * (k + 1)) (hi : i ≤ k) : ¬ p ∣ n - i := by
    intro hit
    have h := Nat.dvd_sub (hm p hp hlo hhi) hit
    rw [show n + 1 - (n - i) = i + 1 by omega] at h
    have := Nat.le_of_dvd (by omega : 0 < i + 1) h
    omega
  refine ⟨n, by omega, ?_, ?_, ?_, ?_⟩
  · intro p hp hle
    exact hsmall p hp (by omega) (k + 1) (by omega)
  · intro p hp hlo hhi
    by_cases hle : p ≤ k + 1
    · simpa using hsmall p hp hle 1 (by omega)
    · exact hm p hp (by omega) (by omega)
  · intro p hp hlo i hi hbad
    by_cases hle : p ≤ k + 1
    · have h := Nat.dvd_sub (hsmall p hp hle 2 (by omega)) hbad
      rw [show n + 1 - (n - i) = i + 1 by omega] at h
      have hbound := Nat.le_of_dvd (by omega : 0 < i + 1) h
      have hp_le : 2 * p ≤ p ^ 2 := by
        rw [pow_two, mul_comm 2 p]
        exact Nat.mul_le_mul_left p hp.two_le
      omega
    · by_cases hhi : p ≤ 2 * (k + 1)
      · exact hmiss p i hp (by omega) hhi hi
          ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hbad)
      · exact hsq p hp (by omega) i (by omega) hbad
  · intro p hp hlo i hi hit
    by_cases hhi : p ≤ 2 * (k + 1)
    · exact (hmiss p i hp (by omega) hhi hi hit).elim
    · exact hd p hp (by omega) i (by omega) hit

/-- A high cofactor digit bounds the size of the divisor. -/
theorem sq_le_of_high_digit {m p j : ℕ}
    (hd : p ≤ 2 * ((m / p / p ^ (j - 1)) % p)) : p ^ 2 ≤ 2 * m := by
  have hle := (Nat.mod_le (m / p / p ^ (j - 1)) p).trans
    (Nat.div_le_self (m / p) (p ^ (j - 1)))
  have hp : p ≤ 2 * (m / p) := hd.trans (Nat.mul_le_mul_left 2 hle)
  calc
    p ^ 2 = p * p := pow_two p
    _ ≤ 2 * (m / p * p) := by
      simpa only [mul_assoc] using Nat.mul_le_mul_right p hp
    _ ≤ 2 * m := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self m p)

/-- Above the cube-root cutoff the cofactor has at most two digits, so the
large-prime test is exactly a pair of elementary inequalities. -/
theorem high_digit_iff_of_lt_cube {m p : ℕ} (hp : 1 < p) (hc : m < p ^ 3) :
    (∃ j ∈ Finset.Ico 1 (Nat.log p (m / p) + 2),
      p ≤ 2 * ((m / p / p ^ (j - 1)) % p)) ↔
    p ≤ 2 * (m / p % p) ∨ p ≤ 2 * (m / p / p) := by
  have hp0 : 0 < p := by omega
  have hq : m / p < p ^ 2 := (Nat.div_lt_iff_lt_mul hp0).mpr (by simpa [pow_succ] using hc)
  have hq' : m / p / p < p := (Nat.div_lt_iff_lt_mul hp0).mpr (by simpa [pow_two] using hq)
  constructor
  · rintro ⟨j, hj, hd⟩
    have hjpos := (Finset.mem_Ico.mp hj).1
    have hjle : j ≤ 2 := by
      by_contra! h
      have hpow := Nat.pow_le_pow_right hp0 (show 2 ≤ j - 1 by omega)
      rw [Nat.div_eq_of_lt (hq.trans_le hpow), Nat.zero_mod, Nat.mul_zero] at hd
      omega
    interval_cases j
    · left
      simpa using hd
    · right
      simpa [Nat.mod_eq_of_lt hq'] using hd
  · intro h
    rcases h with h | h
    · exact ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, by simpa using h⟩
    · have hpos : 0 < m / p / p := by omega
      have hple : p ≤ m / p := by
        simpa using (Nat.le_div_iff_mul_le hp0).mp (show 1 ≤ m / p / p by omega)
      have hl : 1 ≤ Nat.log p (m / p) := (Nat.le_log_iff_pow_le hp (by omega)).mpr (by simpa using hple)
      exact ⟨2, Finset.mem_Ico.mpr ⟨by decide, by omega⟩,
        by simpa [Nat.mod_eq_of_lt hq'] using h⟩

/-- Between the square and cube cutoffs the preceding test uses both digits;
above the square cutoff there is only the units digit. -/
theorem high_digit_iff_of_lt_square {m p : ℕ} (hp : 1 < p) (hc : m < p ^ 2) :
    (∃ j ∈ Finset.Ico 1 (Nat.log p (m / p) + 2),
      p ≤ 2 * ((m / p / p ^ (j - 1)) % p)) ↔ p ≤ 2 * (m / p) := by
  have hp0 : 0 < p := by omega
  have hq : m / p < p := (Nat.div_lt_iff_lt_mul hp0).mpr (by simpa [pow_two] using hc)
  have hc' := hc.trans_le (Nat.pow_le_pow_right hp0 (by decide : 2 ≤ 3))
  rw [high_digit_iff_of_lt_cube hp hc', Nat.mod_eq_of_lt hq, Nat.div_eq_of_lt hq]
  omega

theorem prime_mem_of_dvd_prod {p : ℕ} (hp : p.Prime) (L : List ℕ)
    (hL : ∀ x ∈ L, x.Prime) (h : p ∣ L.prod) : p ∈ L := by
  induction L with
  | nil => simp [hp.not_dvd_one] at h
  | cons x L ih =>
    rcases hp.dvd_mul.mp h with hx | hl
    · rcases (Nat.dvd_prime (hL x (by simp))).mp hx with h | rfl
      · exact (hp.ne_one h).elim
      · simp
    · exact List.mem_cons_of_mem _ (ih (fun y hy => hL y (List.mem_cons_of_mem _ hy)) hl)

private theorem fromLists (k n : ℕ) (F : ℕ → List ℕ) (hn : k < n)
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ k → p^(k+1) ∣ n+1)
    (hcert : ∀ i ≤ k, (F i).prod = n-i ∧ (∀ p ∈ F i, p.Prime ∧
      (k < p → p ≤ 2*k → padicValNat p (n-i) ≤
        ((Finset.Ico 1 (Nat.log p n + 2)).filter fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)).card) ∧
      (2*k < p → padicValNat p (n-i) ≤
        ((Finset.Ico 1 (Nat.log p ((n-i) / p ^ padicValNat p (n-i)) + 2)).filter
          fun j => p ≤ 2 * ((((n-i) / p ^ padicValNat p (n-i)) / p ^ (j - 1)) % p)).card))) :
    ∃ n : ℕ, k < n ∧
      (∀ p : ℕ, p.Prime → p ≤ k → p ^ (k + 1) ∣ n + 1) ∧
      (∀ p : ℕ, p.Prime → k < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k → p ∣ n - i →
        padicValNat p (n - i) ≤
          ((Finset.Ico 1 (Nat.log p n + 2)).filter fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)).card) ∧
      (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
        padicValNat p (n - i) ≤
          ((Finset.Ico 1 (Nat.log p ((n - i) / p ^ padicValNat p (n - i)) + 2)).filter
            fun j => p ≤ 2 * ((((n - i) / p ^ padicValNat p (n - i)) / p ^ (j - 1)) % p)).card) := by
  have hhit (i : ℕ) (hi : i ≤ k) (p : ℕ) (hp : p.Prime) (hd : p ∣ n-i) :=
    (hcert i hi).2 p (prime_mem_of_dvd_prod hp (F i) (fun x hx => ((hcert i hi).2 x hx).1)
      ((hcert i hi).1.symm ▸ hd))
  exact ⟨n, hn, hsmall, fun p hp hl hu i hi hd => (hhit i hi p hp hd).2.1 hl hu,
    fun p hp hl i hi hd => (hhit i hi p hp hd).2.2 hl⟩

private theorem exactVal {p m v : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (h₁ : p ^ v ∣ m) (h₂ : ¬ p ^ (v + 1) ∣ m) : padicValNat p m = v := by
  have : Fact p.Prime := ⟨hp⟩
  have hl := (padicValNat_dvd_iff_le hm).mp h₁
  have hu : ¬ v + 1 ≤ padicValNat p m := fun h => h₂ ((padicValNat_dvd_iff_le hm).mpr h)
  omega

-- Finite witnesses found by @Pixelstorm44 (notes #336605 and #336816).
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem small396 (k : ℕ) (hk : 5 ≤ k) (h6 : k ≤ 6) :
    ∃ n : ℕ, k < n ∧
      (∀ p : ℕ, p.Prime → p ≤ k → p ^ (k + 1) ∣ n + 1) ∧
      (∀ p : ℕ, p.Prime → k < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k → p ∣ n - i →
        padicValNat p (n - i) ≤
          ((Finset.Ico 1 (Nat.log p n + 2)).filter fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)).card) ∧
      (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
        padicValNat p (n - i) ≤
          ((Finset.Ico 1 (Nat.log p ((n - i) / p ^ padicValNat p (n - i)) + 2)).filter
            fun j => p ≤ 2 * ((((n - i) / p ^ padicValNat p (n - i)) / p ^ (j - 1)) % p)).card) := by
  interval_cases k
  all_goals
    first
    | let F : ℕ → List ℕ := fun
        | 0 => [23, 11399, 20089, 34583]
        | 1 => [2, 1063, 21013, 4077221]
        | 2 => [3, 11, 683, 1297, 6230759]
        | 3 => [2, 2, 7, 7, 191, 317, 15348533]
        | 4 => [5, 19, 19, 757, 1381, 96527]
        | _ => [2, 3, 523, 239873, 241981]
      apply fromLists 5 182144294999999 F (by decide)
    | let F : ℕ → List ℕ := fun
        | 0 => [2129, 499801, 230992231]
        | 1 => [2, 7, 19, 37, 2624191, 9516809]
        | 2 => [3, 29, 191, 1151, 10289, 1249019]
        | 3 => [2, 2, 17, 139, 1217, 30211, 707279]
        | 4 => [5, 43, 67, 3257, 3499, 1497253]
        | 5 => [2, 3, 14153, 114659, 25244237]
        | _ => [50069, 406561, 12074677]
      apply fromLists 6 245793365189999999 F (by decide)
  all_goals
    first
    | intro p hp hle
      interval_cases p <;> (norm_num at hp <;> decide)
    | intro i hi
      interval_cases i <;> constructor
      all_goals first | rfl | skip
      all_goals
        intro p hm
        simp only [F, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          refine ⟨by norm_num, ?_, ?_⟩
        all_goals
          first
          | decide
          | repeat' intro _
            first
            | rw [exactVal (v := 1) (by norm_num) (by decide) (by decide) (by decide)]
              decide
            | rw [exactVal (v := 2) (by norm_num) (by decide) (by decide) (by decide)]
              decide

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3.H3 := by
  intro h1 h2 k hk
  by_cases hsmall : k ≤ 6
  · exact small396 k hk hsmall
  have hgeneral : ∃ n : ℕ, k < n ∧
      (∀ p : ℕ, p.Prime → p ≤ k → p ^ (k + 1) ∣ n + 1) ∧
      (∀ p : ℕ, p.Prime → k < p → p ≤ 2*k → p ∣ n+1) ∧
      (∀ p : ℕ, p.Prime → k < p → ∀ i : ℕ, i ≤ k → ¬ p^2 ∣ n-i) ∧
      (∀ p : ℕ, p.Prime → 2*k < p → ∀ i : ℕ, i ≤ k → p ∣ n-i →
        ∃ j ∈ Finset.Ico 1 (Nat.log p ((n-i)/p) + 2),
          p ≤ 2 * ((((n-i)/p) / p^(j-1)) % p)) := by
    rcases Nat.even_or_odd k with he | ho
    · exact h2 k (by omega) he
    · obtain ⟨n, hn, hs, hm, hsq, hd⟩ := h1 k (by omega) ho
      refine ⟨n, hn, hs, hm, ?_, hd⟩
      intro p hp hpk i hi
      by_cases hl : 2*k < p
      · exact hsq p hp hl i hi
      intro hbad
      have hhit : p ∣ n-i := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hbad
      have hsum : p ∣ i+1 := by
        have h := Nat.dvd_sub (hm p hp hpk (by omega)) hhit
        rwa [show n+1-(n-i) = i+1 by omega] at h
      have hle := Nat.le_of_dvd (by omega : 0 < i+1) hsum
      have hEq : p = k+1 := by omega
      have hpodd := hp.odd_of_ne_two (by omega)
      obtain ⟨a, ha⟩ := ho
      obtain ⟨b, hb⟩ := hpodd
      omega
  obtain ⟨n, hn, hs, hm, hsq, hd⟩ := hgeneral
  have hval (p i : ℕ) (hp : p.Prime) (hpk : k < p) (hi : i ≤ k) (hpi : p ∣ n-i) :
      padicValNat p (n-i) = 1 := by
    letI : Fact p.Prime := ⟨hp⟩
    have hne : n-i ≠ 0 := by omega
    have hl := (padicValNat_dvd_iff_le hne).mp (show p^1 ∣ n-i by simpa using hpi)
    have hu : ¬ 2 ≤ padicValNat p (n-i) := fun h => hsq p hp hpk i hi
      ((padicValNat_dvd_iff_le hne).mpr h)
    omega
  refine ⟨n, hn, hs, ?_, ?_⟩
  · intro p hp hpk hpk' i hi hpi
    rw [hval p i hp hpk hi hpi]
    have hmod := Nat.mod_eq_zero_of_dvd (hm p hp hpk hpk')
    have hpd := hp.two_le
    have hred : (n % p + 1) % p = (n + 1) % p := by
      have he := Nat.add_mod (n % p) 1 p
      rw [Nat.mod_mod] at he
      exact he.trans (Nat.add_mod n 1 p).symm
    have hdvd : p ∣ n % p + 1 := Nat.dvd_of_mod_eq_zero (hred.trans hmod)
    have hlt := Nat.mod_lt n hp.pos
    have hr : n % p + 1 = p := le_antisymm (by omega) (Nat.le_of_dvd (by omega) hdvd)
    apply Finset.card_pos.mpr
    refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, ?_⟩⟩
    simp only [Nat.sub_self, pow_zero, Nat.div_one]
    omega
  · intro p hp hpk i hi hpi
    rw [hval p i hp (by omega) hi hpi, pow_one]
    obtain ⟨j, hj, hjd⟩ := hd p hp hpk i hi hpi
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hjd⟩⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3_H3_R1
