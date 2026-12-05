import OMAStatements.S_arxiv_2112_10140
import Mathlib.Tactic

open OMA.S_arxiv_2112_10140

namespace HT54

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- `step A α n` only depends on `n` through `(n : k)`, so in characteristic `p` it is
periodic with period `p`. -/
theorem step_periodic (A : Module.End k V) (α : k) (p : ℕ) [CharP k p] (kk r : ℕ) :
    step A α (kk * p + r) = step A α r := by
  unfold step
  have hc : (↑(kk * p + r) * α) = (↑r * α) := by
    rw [Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero k p, mul_zero, zero_add]
  rw [hc]

theorem transition_succ_apply (A : Module.End k V) (α : k) (n : ℕ) (x : V) :
    transition A α (n + 1) x = step A α n (transition A α n x) := rfl

theorem transition_zero_apply (A : Module.End k V) (α : k) (x : V) :
    transition A α 0 x = x := rfl

theorem one_end_apply (x : V) : (1 : Module.End k V) x = x := rfl

/-- The particular solution on period `kk`, started from `0`. -/
def per (A : Module.End k V) (α : k) (b : ℕ → V) (p : ℕ) : ℕ → ℕ → V
  | _kk, 0 => 0
  | kk, j + 1 => step A α j (per A α b p kk j) + b (kk * p + j)

theorem per_succ (A : Module.End k V) (α : k) (b : ℕ → V) (p kk j : ℕ) :
    per A α b p kk (j + 1) = step A α j (per A α b p kk j) + b (kk * p + j) := rfl

/-- The values at the period boundaries. -/
def boundary (A : Module.End k V) (α : k) (b : ℕ → V) (p : ℕ) (v : V) : ℕ → V
  | 0 => v
  | kk + 1 => transition A α p (boundary A α b p v kk) + per A α b p kk p

theorem boundary_zero (A : Module.End k V) (α : k) (b : ℕ → V) (p : ℕ) (v : V) :
    boundary A α b p v 0 = v := rfl

theorem boundary_succ (A : Module.End k V) (α : k) (b : ℕ → V) (p : ℕ) (v : V) (kk : ℕ) :
    boundary A α b p v (kk + 1) =
      transition A α p (boundary A α b p v kk) + per A α b p kk p := rfl

/-- The solution: on period `kk` it runs the homogeneous recurrence from `boundary kk`
plus the period-local particular solution. -/
def sol (A : Module.End k V) (α : k) (b : ℕ → V) (p : ℕ) (v : V) (n : ℕ) : V :=
  transition A α (n % p) (boundary A α b p v (n / p)) + per A α b p (n / p) (n % p)

theorem nat_div_mod_aux (p kk r : ℕ) (hp0 : 0 < p) (hr : r < p) :
    (kk * p + r) / p = kk ∧ (kk * p + r) % p = r := by
  have hm : (kk * p + r) % p = r := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.mul_zero, Nat.zero_mod, Nat.zero_add,
      Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr]
  constructor
  · have h := Nat.div_add_mod (kk * p + r) p
    rw [hm, Nat.mul_comm kk p] at h
    rw [Nat.mul_comm kk p]
    exact Nat.eq_of_mul_eq_mul_left hp0 (Nat.add_right_cancel h)
  · exact hm

theorem sol_val (A : Module.End k V) (α : k) (b : ℕ → V) (p : ℕ) (v : V) (hp0 : 0 < p)
    (kk r : ℕ) (hr : r < p) :
    sol A α b p v (kk * p + r) =
      transition A α r (boundary A α b p v kk) + per A α b p kk r := by
  unfold sol
  rw [(nat_div_mod_aux p kk r hp0 hr).1, (nat_div_mod_aux p kk r hp0 hr).2]

theorem main_body (p : ℕ) [CharP k p] (hp0 : 0 < p)
    (A : Module.End k V) (α : k) (hT : IsNilpotent (transition A α p))
    (b : ℕ → V) (hb : eventuallyZero b) (v : V) :
    ∃! a, eventuallyZero a ∧ a 0 = v ∧ ∀ n, a (n + 1) = step A α n (a n) + b n := by
  obtain ⟨m, hm⟩ := hT
  obtain ⟨N, hN⟩ := hb
  set T := transition A α p with hTdef
  set u := boundary A α b p v
  set s := per A α b p
  set a := sol A α b p v
  have hu0 : u 0 = v := boundary_zero A α b p v
  have husucc (kk : ℕ) : u (kk + 1) = T (u kk) + s kk p := boundary_succ A α b p v kk
  have hssucc (kk j : ℕ) : s kk (j + 1) = step A α j (s kk j) + b (kk * p + j) :=
    per_succ A α b p kk j
  have hs0 (kk : ℕ) : s kk 0 = 0 := rfl
  have t0x (x : V) : transition A α 0 x = x := transition_zero_apply A α x
  have haval (kk r : ℕ) (hr : r < p) :
      a (kk * p + r) = transition A α r (u kk) + s kk r :=
    sol_val A α b p v hp0 kk r hr
  -- the recurrence in the interior of a period
  have hrec_int (kk r : ℕ) (h : r + 1 < p) :
      a (kk * p + r + 1) = step A α (kk * p + r) (a (kk * p + r)) + b (kk * p + r) := by
    have hr : r < p := by omega
    rw [show kk * p + r + 1 = kk * p + (r + 1) from by omega,
      haval kk (r + 1) h, haval kk r hr, step_periodic A α p kk r,
      transition_succ_apply A α r, hssucc kk r, map_add (step A α r), add_assoc]
  -- the recurrence at the end of a period
  have hrec_bnd (kk : ℕ) :
      a ((kk + 1) * p) = step A α (kk * p + p - 1) (a (kk * p + p - 1)) + b (kk * p + p - 1) := by
    have hp1 : p - 1 < p := Nat.pred_lt (Nat.ne_of_gt hp0)
    have heq : kk * p + p - 1 = kk * p + (p - 1) := by omega
    have ab0 : a ((kk + 1) * p) = transition A α 0 (u (kk + 1)) + s (kk + 1) 0 := by
      have h := haval (kk + 1) 0 hp0
      rw [Nat.add_zero] at h
      exact h
    have h1 : T (u kk) = step A α (p - 1) (transition A α (p - 1) (u kk)) := by
      rw [hTdef]
      conv_lhs => rw [show p = (p - 1) + 1 from by omega, transition_succ_apply]
    have h2 : s kk p = step A α (p - 1) (s kk (p - 1)) + b (kk * p + (p - 1)) := by
      conv_lhs => rw [show p = (p - 1) + 1 from by omega, hssucc kk (p - 1)]
    rw [ab0, heq, step_periodic A α p kk (p - 1), haval kk (p - 1) hp1,
      t0x, hs0, add_zero, husucc kk, h1, h2, map_add (step A α (p - 1)), add_assoc]
  -- the recurrence for all n
  have hrec : ∀ n, a (n + 1) = step A α n (a n) + b n := by
    intro n
    have key : n = (n / p) * p + n % p := by
      rw [Nat.mul_comm (n / p) p]
      exact (Nat.div_add_mod n p).symm
    by_cases hlt : n % p + 1 < p
    · rw [key]
      exact hrec_int (n / p) (n % p) hlt
    · have hr := Nat.mod_lt n hp0
      have hmod : n % p = p - 1 := by omega
      rw [key, hmod]
      have hsum : (n / p) * p + (p - 1) + 1 = ((n / p) + 1) * p := by
        have hp' : p - 1 + 1 = p := by omega
        rw [add_assoc, hp', Nat.add_mul, Nat.one_mul]
      have hsub : (n / p) * p + (p - 1) = (n / p) * p + p - 1 := by
        rw [Nat.add_sub_assoc (by omega : 1 ≤ p)]
      rw [hsum, hsub]
      exact hrec_bnd (n / p)
  have h0 : a 0 = v := by
    have hz := haval 0 0 hp0
    rw [Nat.zero_mul, Nat.add_zero, hu0, hs0, t0x, add_zero] at hz
    exact hz
  -- eventual vanishing
  have hNlt : N < (N / p + 1) * p := by
    have key := Nat.div_add_mod N p
    have hmod := Nat.mod_lt N hp0
    have h1 : p * (N / p) + N % p < p * (N / p) + p := Nat.add_lt_add_left hmod _
    rw [key] at h1
    have h2 : p * (N / p + 1) = p * (N / p) + p := by rw [Nat.mul_add, Nat.mul_one]
    rw [Nat.mul_comm (N / p + 1) p, h2]
    exact h1
  have hTpow : ∀ i ≥ m, T ^ i = 0 := by
    intro i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [pow_add, hm, zero_mul]
  have hs_van : ∀ kk j, (N / p + 1) * p ≤ kk * p → j ≤ p → s kk j = 0 := by
    intro kk j
    induction j with
    | zero => intro _ _; exact hs0 kk
    | succ j ih =>
      intro hk hj
      have hb0 : b (kk * p + j) = 0 := hN _ (by have := hk; omega)
      rw [hssucc kk j, ih hk (by omega), hb0, map_zero, zero_add]
  have hu_pow : ∀ i, u (N / p + 1 + i) = (T ^ i) (u (N / p + 1)) := by
    intro i
    induction i with
    | zero => rw [Nat.add_zero, pow_zero, one_end_apply]
    | succ i ih =>
      rw [show N / p + 1 + (i + 1) = (N / p + 1 + i) + 1 by omega, husucc, ih]
      have hv : s (N / p + 1 + i) p = 0 := by
        refine hs_van (N / p + 1 + i) p ?_ (le_refl p)
        rw [Nat.mul_comm (N / p + 1) p, Nat.mul_comm (N / p + 1 + i) p]
        exact Nat.mul_le_mul_left p (by omega)
      rw [hv, add_zero, pow_succ']
      try rfl
  have hu_van : ∀ kk, N / p + 1 + m ≤ kk → u kk = 0 := by
    intro kk hkk
    have hk : kk = N / p + 1 + (kk - (N / p + 1)) := by omega
    rw [hk, hu_pow, hTpow (kk - (N / p + 1)) (by omega)]
    exact LinearMap.zero_apply _
  have hvan : ∀ kk r, N / p + 1 + m ≤ kk → r < p → a (kk * p + r) = 0 := by
    intro kk r hkk hr
    rw [haval kk r hr, hu_van kk hkk, map_zero (transition A α r), zero_add]
    refine hs_van kk r ?_ (by omega)
    rw [Nat.mul_comm (N / p + 1) p, Nat.mul_comm kk p]
    exact Nat.mul_le_mul_left p (by omega)
  have hevz : eventuallyZero a := by
    refine ⟨(N / p + 1 + m) * p, fun n hn => ?_⟩
    have key : n = (n / p) * p + n % p := by
      rw [Nat.mul_comm (n / p) p]
      exact (Nat.div_add_mod n p).symm
    rw [key]
    refine hvan (n / p) (n % p) ?_ (Nat.mod_lt n hp0)
    rw [Nat.le_div_iff_mul_le (by omega : 0 < p)]
    exact hn
  -- uniqueness
  have huniq (y : ℕ → V) (hy : eventuallyZero y ∧ y 0 = v ∧
      ∀ n, y (n + 1) = step A α n (y n) + b n) : y = a := by
    funext n
    induction n with
    | zero => exact (hy.2.1).trans h0.symm
    | succ n ih => rw [hy.2.2, hrec n, ih]
  exact ⟨a, ⟨hevz, h0, hrec⟩, huniq⟩

end HT54

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_10140.main := by
  intros k V _ _ _ p _ hp0 A α hT b hb v
  exact HT54.main_body p hp0 A α hT b hb v
