import OMAReductions.R_oeis_a355521_R1
import Mathlib

/-!
# A355521, R1.H1: the ten non-representable primes up to 271

`repB n` searches every `p ≤ n / 2` with `q = n - 2 p` and `r = (2 p ^ 2 + q ^ 2) / 3`, using a
trial-division primality test `pr` proved equal to `Nat.Prime` on the range used. The kernel then
checks the finite table for all `n ≤ 271`.
-/

namespace OMA.Sol_a355521_R1_H1

/-- Trial division by `m, m+1, ...` (at most `f` candidates), stopping once `m * m > n`. -/
def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, m => n < m * m || (n % m != 0 && noDiv n f (m + 1))

/-- Primality by trial division; agrees with `Nat.Prime` below `1102 ^ 2`. -/
def pr (n : ℕ) : Bool := 2 ≤ n && noDiv n 1100 2

theorem noDiv_spec (n : ℕ) : ∀ f m, noDiv n f m = true →
    ∀ d, m ≤ d → d < m + f → d * d ≤ n → ¬ d ∣ n := by
  intro f
  induction f with
  | zero => intro m _ d h1 h2; omega
  | succ f ih =>
    intro m h d hmd hdf hdd hdvd
    simp only [noDiv, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne,
      ne_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · have : m * m ≤ d * d := Nat.mul_le_mul hmd hmd
      omega
    · rcases Nat.eq_or_lt_of_le hmd with rfl | hlt
      · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (m + 1) h2 d hlt (by omega) hdd hdvd

theorem pr_sound {n : ℕ} (h : pr n = true) (hb : n < 1102 * 1102) : n.Prime := by
  simp only [pr, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, hnd⟩ := h
  by_contra hnp
  have hmp := Nat.minFac_prime (by omega : n ≠ 1)
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
  have hm2 := hmp.two_le
  have hlt : n.minFac < 1102 := by nlinarith
  exact noDiv_spec n 1100 2 hnd n.minFac hm2 (by omega) (by nlinarith) (Nat.minFac_dvd n)

theorem noDiv_complete (n : ℕ) (hp : n.Prime) : ∀ f m, 2 ≤ m → noDiv n f m = true := by
  intro f
  induction f with
  | zero => intro m _; rfl
  | succ f ih =>
    intro m hm
    simp only [noDiv, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq]
    by_cases hlt : n < m * m
    · exact Or.inl hlt
    · right
      refine ⟨?_, ih (m + 1) (by omega)⟩
      intro hmod
      rcases hp.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h
      · omega
      · subst h
        nlinarith

theorem pr_complete {n : ℕ} (hp : n.Prime) : pr n = true := by
  simp only [pr, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hp.two_le, noDiv_complete n hp _ _ le_rfl⟩

/-- Bounded search for a representation `n = 2 p + q`, `2 p ^ 2 + q ^ 2 = 3 r`. -/
def repB (n : ℕ) : Bool :=
  (List.range (n / 2 + 1)).any fun p =>
    pr p && pr (n - 2 * p) && (2 * p ^ 2 + (n - 2 * p) ^ 2) % 3 == 0 &&
      pr ((2 * p ^ 2 + (n - 2 * p) ^ 2) / 3)

theorem repB_iff {n : ℕ} (hn : n ≤ 271) :
    repB n = true ↔ OMA.S_oeis_a355521.IsRepresentable n := by
  constructor
  · intro h
    simp only [repB, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨p, hp, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have hq : n - 2 * p ≤ 271 := by omega
    have hp' : p ≤ 271 := by omega
    have hb1 : p ^ 2 ≤ 271 ^ 2 := Nat.pow_le_pow_left hp' 2
    have hb2 : (n - 2 * p) ^ 2 ≤ 271 ^ 2 := Nat.pow_le_pow_left hq 2
    have hb3 := Nat.div_le_self (2 * p ^ 2 + (n - 2 * p) ^ 2) 3
    refine ⟨p, n - 2 * p, (2 * p ^ 2 + (n - 2 * p) ^ 2) / 3, pr_sound h1 (by omega),
      pr_sound h2 (by omega), pr_sound h4 (by omega), by omega, by omega⟩
  · rintro ⟨p, q, r, hp, hq, hr, hn', hr'⟩
    simp only [repB, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
    have hq' : n - 2 * p = q := by omega
    refine ⟨p, by omega, ⟨⟨pr_complete hp, ?_⟩, ?_⟩, ?_⟩
    · rw [hq']
      exact pr_complete hq
    · rw [hq', hr']
      omega
    · rw [hq', hr', Nat.mul_div_cancel_left r (by norm_num : 0 < 3)]
      exact pr_complete hr

theorem check : ∀ n < 272, pr n = true →
    (repB n = false ↔ n ∈ ({2, 3, 5, 7, 13, 31, 37, 97, 211, 271} : Finset ℕ)) := by
  decide +kernel

end OMA.Sol_a355521_R1_H1

theorem OMA.solution : OMA.R_oeis_a355521_R1.H1 := by
  intro n hn hp
  rw [← OMA.Sol_a355521_R1_H1.repB_iff hn, Bool.not_eq_true]
  exact OMA.Sol_a355521_R1_H1.check n (by omega) (OMA.Sol_a355521_R1_H1.pr_complete hp)
