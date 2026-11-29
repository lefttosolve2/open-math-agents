import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4
import Mathlib

/-!
# Kummer higher-position carry equivalence, non-strict digit form

Same carry argument as the strict variant: an odd prime `p > 2` with no units-digit carry
(`2 * (n % p) < p`) has a higher base-`p` digit `(n / p ^ r) % p` (`r ≥ 1`) with
`p ≤ 2 * ((n / p ^ r) % p)` iff some Kummer carry `p ^ j ≤ 2 * (n % p ^ j)` occurs at a
position `j ≥ 2`. Oddness of `p` upgrades `p ≤ 2 * d` to `p < 2 * d`, and the converse is
the contrapositive of the digit bound.
-/

private lemma decomp (n p k : ℕ) (hp : 0 < p) :
    n % p ^ (k + 1) = n % p ^ k + p ^ k * ((n / p ^ k) % p) := by
  have h1 : n = p ^ k * (n / p ^ k) + n % p ^ k := (Nat.div_add_mod n (p ^ k)).symm
  have h2 : n / p ^ k = (n / p ^ (k + 1)) * p + (n / p ^ k) % p := by
    have h := Nat.div_add_mod (n / p ^ k) p
    rw [Nat.div_div_eq_div_mul] at h
    simpa [pow_succ, Nat.mul_comm] using h.symm
  have hlt : n % p ^ k + p ^ k * ((n / p ^ k) % p) < p ^ (k + 1) := by
    have hk : n % p ^ k < p ^ k := Nat.mod_lt _ (pow_pos hp k)
    have hd : (n / p ^ k) % p < p := Nat.mod_lt _ hp
    have hd' : (n / p ^ k) % p ≤ p - 1 := Nat.le_pred_of_lt hd
    have hmul : p ^ k * ((n / p ^ k) % p) ≤ p ^ k * (p - 1) := Nat.mul_le_mul_left _ hd'
    have hsum : n % p ^ k + p ^ k * ((n / p ^ k) % p) < p ^ k + p ^ k * (p - 1) :=
      Nat.add_lt_add_of_lt_of_le hk hmul
    have hpk : p ^ k + p ^ k * (p - 1) = p ^ (k + 1) := by
      have hp1 : 1 + (p - 1) = p := by omega
      calc
        p ^ k + p ^ k * (p - 1) = p ^ k * (1 + (p - 1)) := by
          rw [Nat.mul_add, Nat.mul_one]
        _ = p ^ k * p := by rw [hp1]
        _ = p ^ (k + 1) := by rw [pow_succ]
    exact hsum.trans_eq hpk
  have hn : n = p ^ (k + 1) * (n / p ^ (k + 1)) +
      (n % p ^ k + p ^ k * ((n / p ^ k) % p)) := by
    calc
      n = p ^ k * (n / p ^ k) + n % p ^ k := h1
      _ = p ^ k * ((n / p ^ (k + 1)) * p + (n / p ^ k) % p) + n % p ^ k := by
        nth_rewrite 1 [h2]
        rfl
      _ = p ^ (k + 1) * (n / p ^ (k + 1)) +
          (n % p ^ k + p ^ k * ((n / p ^ k) % p)) := by
        rw [pow_succ]
        ring
  conv_lhs => rw [hn]
  rw [Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt hlt

private lemma bound (n p : ℕ) (hp : p.Prime) (hp2 : 2 < p) (h0 : 2 * (n % p) < p)
    (hhi : ∀ r : ℕ, 1 ≤ r → 2 * ((n / p ^ r) % p) ≤ p) :
    ∀ j : ℕ, 1 ≤ j → 2 * (n % p ^ j) < p ^ j := by
  intro j
  induction j with
  | zero => intro hj; omega
  | succ k ih =>
    intro _
    rcases k with _ | k
    · simpa using h0
    · have hd : 2 * ((n / p ^ (k + 1)) % p) ≤ p := hhi (k + 1) (by omega)
      have hdecomp := decomp n p (k + 1) hp.pos
      rw [hdecomp]
      have ih' : 2 * (n % p ^ (k + 1)) < p ^ (k + 1) := ih (by omega)
      have hd2 : 2 * ((n / p ^ (k + 1)) % p) ≤ p - 1 := by
        have hpodd : Odd p := hp.odd_of_ne_two (by omega)
        rcases hpodd with ⟨m, hm⟩
        omega
      have h2d : p ^ (k + 1) * (2 * ((n / p ^ (k + 1)) % p)) ≤ p ^ (k + 1) * (p - 1) :=
        Nat.mul_le_mul_left _ hd2
      have hsum : 2 * (n % p ^ (k + 1)) +
          p ^ (k + 1) * (2 * ((n / p ^ (k + 1)) % p)) <
          p ^ (k + 1) + p ^ (k + 1) * (p - 1) :=
        Nat.add_lt_add_of_lt_of_le ih' h2d
      have hpk : p ^ (k + 1) + p ^ (k + 1) * (p - 1) = p ^ (k + 2) := by
        have hp1 : 1 + (p - 1) = p := by omega
        calc
          p ^ (k + 1) + p ^ (k + 1) * (p - 1) = p ^ (k + 1) * (1 + (p - 1)) := by
            rw [Nat.mul_add, Nat.mul_one]
          _ = p ^ (k + 1) * p := by rw [hp1]
          _ = p ^ (k + 2) := by rw [pow_succ, pow_succ]; ring
      calc
        2 * (n % p ^ (k + 1) + p ^ (k + 1) * ((n / p ^ (k + 1)) % p))
            = 2 * (n % p ^ (k + 1)) +
              p ^ (k + 1) * (2 * ((n / p ^ (k + 1)) % p)) := by ring
        _ < p ^ (k + 1) + p ^ (k + 1) * (p - 1) := hsum
        _ = p ^ (k + 2) := hpk

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4.H1 := by
  intro n p hp hp2 h0
  constructor
  · rintro ⟨r, hr1, hr⟩
    have hpodd : Odd p := hp.odd_of_ne_two (by omega)
    obtain ⟨m, hm⟩ := hpodd
    have hne : p ≠ 2 * ((n / p ^ r) % p) := by omega
    have hrlt : p < 2 * ((n / p ^ r) % p) := lt_of_le_of_ne hr hne
    refine ⟨r + 1, by omega, ?_⟩
    have hdecomp := decomp n p r hp.pos
    rw [hdecomp]
    have hpk : 0 < p ^ r := pow_pos hp.pos _
    have hmul : p ^ r * p < p ^ r * (2 * ((n / p ^ r) % p)) :=
      Nat.mul_lt_mul_of_pos_left hrlt hpk
    have hle : p ^ r * (2 * ((n / p ^ r) % p)) ≤
        2 * (n % p ^ r + p ^ r * ((n / p ^ r) % p)) := by
      have hEq : p ^ r * (2 * ((n / p ^ r) % p)) =
          2 * (p ^ r * ((n / p ^ r) % p)) := by ring
      rw [hEq]
      exact Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)
    have : p ^ (r + 1) < 2 * (n % p ^ r + p ^ r * ((n / p ^ r) % p)) := by
      rw [pow_succ]
      omega
    omega
  · rintro ⟨j, hj2, hj⟩
    by_contra h
    push_neg at h
    have hhi : ∀ r : ℕ, 1 ≤ r → 2 * ((n / p ^ r) % p) ≤ p := by
      intro r hr
      have := h r hr
      omega
    have hb := bound n p hp hp2 h0 hhi j (by omega)
    omega
