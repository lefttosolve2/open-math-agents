import OMAReductions.R_oeis_a367479_R2
import Mathlib

/-!
# A367479, R2.H2: every prime up to 1000 reaches 2

A computable copy `stepC` of the map is built from bounded searches and a trial-division
primality test `pr`. At each visited value, `okAt` checks a certificate that `stepC` agrees with
the noncomputable `step`: the ceiling square root by its two square bounds, and the next or
previous prime by primality of the result and the absence of primes in the gap. The kernel then
runs every orbit from the primes up to 1000 (all reach 2 within 16 steps, staying below 1070).
-/

namespace OMA.Sol_a367479_R2_H2

open OMA.S_oeis_a367479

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

/-- First `x, x+1, ...` (at most `f` tries) satisfying `t`. -/
def findUp (t : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, x => x
  | f + 1, x => if t x then x else findUp t f (x + 1)

/-- First `x, x-1, ...` (at most `f` tries) satisfying `t`. -/
def findDown (t : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, x => x
  | f + 1, x => if t x then x else findDown t f (x - 1)

def csC (P : ℕ) : ℕ := findUp (fun c => P ≤ c * c) 100 0

def stepC (P : ℕ) : ℕ :=
  if P % 6 = 5 then findUp pr 200 (P + csC P) else findDown pr 200 (csC P)

/-- No prime in `[a, a + k)`. -/
def noPr : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, a => !pr a && noPr k (a + 1)

theorem noPr_spec : ∀ k a, noPr k a = true → ∀ m, a ≤ m → m < a + k → ¬ m.Prime := by
  intro k
  induction k with
  | zero => intro a _ m h1 h2; omega
  | succ k ih =>
    intro a h m h1 h2 hm
    simp only [noPr, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · rw [pr_complete hm] at h
      exact Bool.noConfusion h.1
    · exact ih (a + 1) h.2 m hlt (by omega) hm

/-- Certificate that `stepC P = step P`. -/
def okAt (P : ℕ) : Bool :=
  1 ≤ csC P && P ≤ csC P * csC P && (csC P - 1) * (csC P - 1) < P && stepC P < 10000 &&
    pr (stepC P) &&
    (if P % 6 = 5 then P + csC P ≤ stepC P && noPr (stepC P - (P + csC P)) (P + csC P)
     else stepC P ≤ csC P && noPr (csC P - stepC P) (stepC P + 1))

theorem ceil_eq {P c : ℕ} (h1 : 1 ≤ c) (h2 : P ≤ c * c) (h3 : (c - 1) * (c - 1) < P) :
    ceilSqrt P = c := by
  unfold ceilSqrt
  rw [Nat.ceil_eq_iff (by omega)]
  have h3' : (c - 1) ^ 2 < P := by rw [sq]; exact h3
  have h2' : P ≤ c ^ 2 := by rw [sq]; exact h2
  constructor
  · rw [Real.lt_sqrt (Nat.cast_nonneg _)]
    exact_mod_cast h3'
  · exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, by exact_mod_cast h2'⟩

theorem nextPrime_eq {x q : ℕ} (hq : q.Prime) (hxq : x ≤ q)
    (hgap : ∀ m, x ≤ m → m < q → ¬ m.Prime) : nextPrime x = q := by
  unfold nextPrime
  apply le_antisymm
  · exact Nat.sInf_le ⟨hq, hxq⟩
  · apply le_csInf
    · exact ⟨q, hq, hxq⟩
    rintro m ⟨hm, hxm⟩
    by_contra hlt
    exact hgap m hxm (by omega) hm

theorem prevPrime_eq {x q : ℕ} (hq : q.Prime) (hqx : q ≤ x)
    (hgap : ∀ m, q < m → m ≤ x → ¬ m.Prime) : prevPrime x = q := by
  unfold prevPrime
  apply le_antisymm
  · apply csSup_le
    · exact ⟨q, hq, hqx⟩
    rintro m ⟨hm, hmx⟩
    by_contra hlt
    exact hgap m (by omega) hmx hm
  · exact le_csSup ⟨x, fun _ h => h.2⟩ ⟨hq, hqx⟩

theorem okAt_sound {P : ℕ} (h : okAt P = true) : step P = stepC P := by
  unfold okAt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have hc := ceil_eq h1 h2 h3
  have hq := pr_sound h5 (by omega)
  unfold step
  rw [hc]
  split_ifs at h6 ⊢ with hmod
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h6
    obtain ⟨h7, h8⟩ := h6
    exact nextPrime_eq hq h7 (fun m hm1 hm2 => noPr_spec _ _ h8 m hm1 (by omega))
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h6
    obtain ⟨h7, h8⟩ := h6
    exact prevPrime_eq hq h7 (fun m hm1 hm2 => noPr_spec _ _ h8 m (by omega) (by omega))

/-- Follow the orbit for at most `f` certified steps. -/
def run : ℕ → ℕ → Bool
  | 0, x => x == 2
  | f + 1, x => x == 2 || (okAt x && run f (stepC x))

theorem run_sound : ∀ f x, run f x = true → ∃ r, step^[r] x = 2 := by
  intro f
  induction f with
  | zero =>
    intro x h
    simp only [run, beq_iff_eq] at h
    exact ⟨0, h⟩
  | succ f ih =>
    intro x h
    simp only [run, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · exact ⟨0, h⟩
    · obtain ⟨r, hr⟩ := ih _ h2
      refine ⟨r + 1, ?_⟩
      rw [Function.iterate_succ_apply, okAt_sound h1]
      exact hr

theorem check : ∀ p < 1001, pr p = true → run 20 p = true := by
  decide +kernel

end OMA.Sol_a367479_R2_H2

theorem OMA.solution : OMA.R_oeis_a367479_R2.H2 := by
  intro p hp hprime
  exact OMA.Sol_a367479_R2_H2.run_sound 20 p
    (OMA.Sol_a367479_R2_H2.check p (by omega) (OMA.Sol_a367479_R2_H2.pr_complete hprime))
