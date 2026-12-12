import OMAReductions.R_oeis_a370394_R1_H3_R2

-- Step oeis-a370394.R1.H3.R2.H2: hypothesis H2 of reduction oeis-a370394.R1.H3.R2
-- Credit: @ordinarybob

namespace OMA.P_oeis_a370394_R1_H3_R2_H2

private lemma pow_lower_const : 5 ^ 1142 < 3 ^ 1673 := by
  decide +kernel

private lemma pow_upper_const : 3 ^ 157 * 81001 ^ 73 < 5 ^ 157 * 27000 ^ 73 := by
  decide +kernel

private lemma lower_prod (w a d : ℕ → ℕ)
    (hstep : ∀ i, (d i = 2 ∨ d i = 4) ∧ 5 ^ a i * w i = 3 ^ a i * (3 * w (i + 1) + d i))
    (k : ℕ) (hk : 0 < k) :
    3 ^ ((∑ i ∈ Finset.range k, a i) + k) * w k <
      5 ^ (∑ i ∈ Finset.range k, a i) * w 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hdk : 0 < d k := by rcases (hstep k).1 with h | h <;> omega
    have hst := (hstep k).2
    have hstep_lt : 3 ^ (a k + 1) * w (k + 1) < 5 ^ a k * w k := by
      have h1 : 3 * w (k + 1) < 3 * w (k + 1) + d k := by omega
      have h2 : 3 ^ a k * (3 * w (k + 1)) < 3 ^ a k * (3 * w (k + 1) + d k) :=
        Nat.mul_lt_mul_of_pos_left h1 (by positivity)
      rw [← hst] at h2
      simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using h2
    cases k with
    | zero =>
      simpa using hstep_lt
    | succ k =>
      have hih := ih (Nat.succ_pos k)
      calc
        3 ^ ((∑ i ∈ Finset.range (k + 1 + 1), a i) + (k + 1 + 1)) * w (k + 1 + 1)
            = 3 ^ ((∑ i ∈ Finset.range (k + 1), a i) + (k + 1)) *
                (3 ^ (a (k + 1) + 1) * w (k + 1 + 1)) := by
              rw [Finset.sum_range_succ]
              have he : (∑ i ∈ Finset.range (k + 1), a i) + a (k + 1) + (k + 1 + 1) =
                  ((∑ i ∈ Finset.range (k + 1), a i) + (k + 1)) + (a (k + 1) + 1) := by omega
              rw [he, pow_add, mul_assoc]
        _ < 3 ^ ((∑ i ∈ Finset.range (k + 1), a i) + (k + 1)) *
              (5 ^ a (k + 1) * w (k + 1)) :=
              Nat.mul_lt_mul_of_pos_left hstep_lt (by positivity)
        _ = 5 ^ a (k + 1) *
              (3 ^ ((∑ i ∈ Finset.range (k + 1), a i) + (k + 1)) * w (k + 1)) := by ring
        _ < 5 ^ a (k + 1) * (5 ^ (∑ i ∈ Finset.range (k + 1), a i) * w 0) :=
              Nat.mul_lt_mul_of_pos_left hih (by positivity)
        _ = 5 ^ (∑ i ∈ Finset.range (k + 1 + 1), a i) * w 0 := by
              rw [Finset.sum_range_succ (n := k + 1), pow_add]; ring

private lemma upper_prod (w a d : ℕ → ℕ)
    (hfloor : ∀ i, 108000 ≤ w i)
    (hstep : ∀ i, (d i = 2 ∨ d i = 4) ∧ 5 ^ a i * w i = 3 ^ a i * (3 * w (i + 1) + d i))
    (k : ℕ) :
    27000 ^ k * (5 ^ (∑ i ∈ Finset.range k, a i) * w 0) ≤
      3 ^ (∑ i ∈ Finset.range k, a i) * 81001 ^ k * w k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hdk : d k ≤ 4 := by rcases (hstep k).1 with h | h <;> omega
    have hwk1 : 108000 ≤ w (k + 1) := hfloor (k + 1)
    have hstep_le : 27000 * (5 ^ a k * w k) ≤ 3 ^ a k * 81001 * w (k + 1) := by
      have h1 : 27000 * (3 * w (k + 1) + d k) ≤ 81001 * w (k + 1) := by omega
      have h2 := Nat.mul_le_mul_left (3 ^ a k) h1
      have hst := (hstep k).2
      calc
        27000 * (5 ^ a k * w k) = 3 ^ a k * (27000 * (3 * w (k + 1) + d k)) := by
          rw [hst]; ring
        _ ≤ 3 ^ a k * (81001 * w (k + 1)) := h2
        _ = 3 ^ a k * 81001 * w (k + 1) := by ring
    have h1 := Nat.mul_le_mul_left (27000 * 5 ^ a k) ih
    have h2 := Nat.mul_le_mul_left (3 ^ (∑ i ∈ Finset.range k, a i) * 81001 ^ k) hstep_le
    calc
      27000 ^ (k + 1) * (5 ^ (∑ i ∈ Finset.range (k + 1), a i) * w 0)
          = 27000 * 5 ^ a k * (27000 ^ k * (5 ^ (∑ i ∈ Finset.range k, a i) * w 0)) := by
            rw [Finset.sum_range_succ, pow_succ, pow_add]; ring
      _ ≤ 27000 * 5 ^ a k * (3 ^ (∑ i ∈ Finset.range k, a i) * 81001 ^ k * w k) := h1
      _ = 3 ^ (∑ i ∈ Finset.range k, a i) * 81001 ^ k * (27000 * (5 ^ a k * w k)) := by ring
      _ ≤ 3 ^ (∑ i ∈ Finset.range k, a i) * 81001 ^ k * (3 ^ a k * 81001 * w (k + 1)) := h2
      _ = 3 ^ (∑ i ∈ Finset.range (k + 1), a i) * 81001 ^ (k + 1) * w (k + 1) := by
            rw [Finset.sum_range_succ, pow_succ, pow_add]; ring

end OMA.P_oeis_a370394_R1_H3_R2_H2

theorem OMA.solution : OMA.R_oeis_a370394_R1_H3_R2.H2 := by
  intro w a d hfloor hstep m hm hclose
  have hbias := TernaryWord.bias_eq_of_closes a d w m (fun i _ => (hstep i).2) hclose
  set A := ∑ i ∈ Finset.range m, a i
  have hAeq := TernaryWord.area_eq_sum a m
  have hw0 : 0 < w 0 := by have := hfloor 0; omega
  have hlow : 3 ^ (A + m) < 5 ^ A := by
    have h := OMA.P_oeis_a370394_R1_H3_R2_H2.lower_prod w a d hstep m hm
    rw [hclose] at h
    exact Nat.lt_of_mul_lt_mul_right h
  have hupp : 27000 ^ m * 5 ^ A ≤ 3 ^ A * 81001 ^ m := by
    have h := OMA.P_oeis_a370394_R1_H3_R2_H2.upper_prod w a d hfloor hstep m
    rw [hclose] at h
    have h' : (27000 ^ m * 5 ^ A) * w 0 ≤ (3 ^ A * 81001 ^ m) * w 0 := by
      simpa [mul_assoc] using h
    exact Nat.le_of_mul_le_mul_right h' hw0
  have hfarey_lo : 1142 * m < 531 * A := by
    by_contra! hle
    set r := 1142 * m - 531 * A
    have hr : 531 * A + r = 1142 * m := by omega
    have h1 : 3 ^ (531 * A + 531 * m) < 5 ^ (531 * A) := by
      have hpow : ∀ c : ℕ, c ≠ 0 → 3 ^ (c * A + c * m) < 5 ^ (c * A) := by
        intro c hc
        have hp := Nat.pow_lt_pow_left hlow hc
        rw [← pow_mul, ← pow_mul] at hp
        have he1 : (A + m) * c = c * A + c * m := by ring
        have he2 : A * c = c * A := by ring
        rwa [he1, he2] at hp
      exact hpow 531 (by omega)
    have h2 : 5 ^ (1142 * m) < 3 ^ (1673 * m) := by
      have hp := Nat.pow_lt_pow_left OMA.P_oeis_a370394_R1_H3_R2_H2.pow_lower_const (by omega : m ≠ 0)
      rw [← pow_mul, ← pow_mul] at hp
      exact hp
    have h35 : 3 ^ r ≤ 5 ^ r := Nat.pow_le_pow_left (by decide) r
    have hcontra : 3 ^ (1673 * m) < 3 ^ (1673 * m) := by
      calc
        3 ^ (1673 * m) = 3 ^ (531 * A + 531 * m) * 3 ^ r := by
          rw [← pow_add]; congr 1; omega
        _ < 5 ^ (531 * A) * 3 ^ r := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
        _ ≤ 5 ^ (531 * A) * 5 ^ r := Nat.mul_le_mul_left _ h35
        _ = 5 ^ (1142 * m) := by rw [← pow_add, hr]
        _ < 3 ^ (1673 * m) := h2
    exact lt_irrefl _ hcontra
  have hfarey_hi : 73 * A < 157 * m := by
    by_contra! hle
    set r := 73 * A - 157 * m
    have hr : 157 * m + r = 73 * A := by omega
    have h1 : 27000 ^ (73 * m) * 5 ^ (73 * A) ≤ 3 ^ (73 * A) * 81001 ^ (73 * m) := by
      have hp := Nat.pow_le_pow_left hupp 73
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at hp
      have hm1 : m * 73 = 73 * m := by ring
      have ha1 : A * 73 = 73 * A := by ring
      rwa [hm1, ha1] at hp
    have h2 : 3 ^ (157 * m) * 81001 ^ (73 * m) < 5 ^ (157 * m) * 27000 ^ (73 * m) := by
      have hp := Nat.pow_lt_pow_left OMA.P_oeis_a370394_R1_H3_R2_H2.pow_upper_const (by omega : m ≠ 0)
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at hp
      exact hp
    have h35 : 3 ^ r ≤ 5 ^ r := Nat.pow_le_pow_left (by decide) r
    have hcontra : 3 ^ (73 * A) * 81001 ^ (73 * m) < 3 ^ (73 * A) * 81001 ^ (73 * m) := by
      calc
        3 ^ (73 * A) * 81001 ^ (73 * m)
            = (3 ^ (157 * m) * 81001 ^ (73 * m)) * 3 ^ r := by
              rw [← hr, pow_add]; ring
        _ < (5 ^ (157 * m) * 27000 ^ (73 * m)) * 3 ^ r :=
              Nat.mul_lt_mul_of_pos_right h2 (by positivity)
        _ ≤ (5 ^ (157 * m) * 27000 ^ (73 * m)) * 5 ^ r :=
              Nat.mul_le_mul_left _ h35
        _ = 27000 ^ (73 * m) * 5 ^ (73 * A) := by
              rw [← hr, pow_add]; ring
        _ ≤ 3 ^ (73 * A) * 81001 ^ (73 * m) := h1
    exact lt_irrefl _ hcontra
  refine ⟨by omega, ?_, hbias⟩
  rw [hAeq]
  omega
