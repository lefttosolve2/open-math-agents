import OMAStatements.S_arxiv_2112_10140
import Mathlib

-- Problem: On the Hodge--Tate crystals over O_K
-- Upstream: formal-conjectures statements/arxiv-2112.10140.lean:0 (declaration OMA.S_arxiv_2112_10140.main)
-- Credit: @jerry102039 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
# Lemma 5.4 of Min--Wang (arXiv:2112.10140), in divided-power coordinates mod π

The target asks for the unique eventually-zero solution of the linear recurrence

    a (n+1) = step A α n (a n) + b n,   step A α n = (n * α) • id - A,

with `a 0 = v`, under the hypothesis that the period product `transition A α p` is
nilpotent. The proof is elementary linear algebra following the coefficient formula
of the paper's Lemma 5.4; no p-adic Hodge theory is used.

Structure:
* `win j m = step (m-1) * step (m-2) * ... * step (m-j)` is a window product.
* `win_shift`: `win (j+1) (m+1) = step m * win j m` (induction on `j`).
* `transition_eq_win`: `transition n = win n n`.
* All steps commute (`step_commute`: they are polynomials in `A` with central
  coefficients), and in characteristic `p` they are `p`-periodic (`step_periodic`).
* `win_p_eq_transition`: any window of `p` consecutive steps (starting at an index
  `≥ p`) equals `transition p`.
* `transition_mul_period`: `transition (k*p) = transition p ^ k`; nilpotency of
  `transition p` then makes `transition n` vanish for `n ≥ m*p`.
* The particular solution `part n = Σ_{j<n} win (n-1-j) n (b j)` satisfies the
  recurrence with `part 0 = 0` and vanishes for `n ≥ N + m*p`.
* `a n := transition n v + part n` is the unique solution.
-/

open OMA.S_arxiv_2112_10140 (step transition eventuallyZero)

namespace OMA

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Window product: `win A α j m = step (m-1) * step (m-2) * ... * step (m-j)`,
a product of `j` consecutive steps, with `step (m-j)` applied first. -/
private def win (A : Module.End k V) (α : k) : ℕ → ℕ → Module.End k V
  | 0, _ => 1
  | j + 1, m => win A α j m * step A α (m - 1 - j)

private lemma win_succ (A : Module.End k V) (α : k) (j m : ℕ) :
    win A α (j + 1) m = win A α j m * step A α (m - 1 - j) := rfl

/-- Shifting both arguments of a window: `win (j+1) (m+1) = step m * win j m`. -/
private lemma win_shift (A : Module.End k V) (α : k) (j m : ℕ) :
    win A α (j + 1) (m + 1) = step A α m * win A α j m := by
  induction j with
  | zero => simp [win]
  | succ j ih =>
    have h1 : win A α (j + 2) (m + 1)
        = win A α (j + 1) (m + 1) * step A α (m - j - 1) := by
      rw [win_succ, show (m + 1) - 1 - (j + 1) = m - j - 1 by omega]
    rw [h1, ih, mul_assoc, win_succ, show m - j - 1 = m - 1 - j by omega]

/-- `transition` is the diagonal window: `transition A α n = win A α n n`. -/
private lemma transition_eq_win (A : Module.End k V) (α : k) :
    ∀ n, transition A α n = win A α n n := by
  intro n
  induction n with
  | zero => simp [transition, win]
  | succ n ih =>
    show step A α n * transition A α n = win A α (n + 1) (n + 1)
    rw [ih, win_shift]

/-- Steps commute: `step A α n` is a polynomial in `A` with central coefficients. -/
private lemma step_commute (A : Module.End k V) (α : k) (m n : ℕ) :
    Commute (step A α m) (step A α n) := by
  have hstep : ∀ n : ℕ, step A α n = algebraMap k (Module.End k V) ((n : k) * α) - A := by
    intro n
    rw [step, ← Module.algebraMap_end_eq_smul_id]
  rw [hstep, hstep]
  have hxy : Commute (algebraMap k (Module.End k V) ((m : k) * α))
      (algebraMap k (Module.End k V) ((n : k) * α)) := Algebra.commutes _ _
  have hxA : Commute (algebraMap k (Module.End k V) ((m : k) * α)) A := Algebra.commutes _ _
  have hyA : Commute (algebraMap k (Module.End k V) ((n : k) * α)) A := Algebra.commutes _ _
  exact Commute.sub_left (Commute.sub_right hxy hxA) (Commute.sub_right hyA.symm (Commute.refl A))

/-- In characteristic `p`, steps are `p`-periodic. -/
private lemma step_periodic (A : Module.End k V) (α : k) (p : ℕ) [CharP k p] (n : ℕ) :
    step A α (n + p) = step A α n := by
  have hpc : ((n + p : ℕ) : k) = (n : k) := by
    have hz : (p : k) = 0 := CharP.cast_eq_zero k p
    rw [Nat.cast_add, hz, add_zero]
  simp only [step, hpc]

/-- A step commutes with every window. -/
private lemma commute_step_win (A : Module.End k V) (α : k) (j m : ℕ) :
    Commute (step A α m) (win A α j m) := by
  induction j with
  | zero => exact Commute.one_right _
  | succ j ih =>
    rw [win_succ]
    show step A α m * (win A α j m * step A α (m - 1 - j))
      = (win A α j m * step A α (m - 1 - j)) * step A α m
    have ih' : step A α m * win A α j m = win A α j m * step A α m := ih
    have hsc : step A α m * step A α (m - 1 - j)
        = step A α (m - 1 - j) * step A α m := step_commute A α m (m - 1 - j)
    calc step A α m * (win A α j m * step A α (m - 1 - j))
        = (step A α m * win A α j m) * step A α (m - 1 - j) := by rw [mul_assoc]
      _ = (win A α j m * step A α m) * step A α (m - 1 - j) := by rw [ih']
      _ = win A α j m * (step A α m * step A α (m - 1 - j)) := by rw [← mul_assoc]
      _ = win A α j m * (step A α (m - 1 - j) * step A α m) := by rw [hsc]
      _ = (win A α j m * step A α (m - 1 - j)) * step A α m := by rw [mul_assoc]

/-- Splitting a window: `win (ℓ₁ + ℓ₂) m = win ℓ₂ m * win ℓ₁ (m - ℓ₂)`. -/
private lemma win_add (A : Module.End k V) (α : k) (ℓ₁ ℓ₂ m : ℕ) :
    win A α (ℓ₁ + ℓ₂) m = win A α ℓ₂ m * win A α ℓ₁ (m - ℓ₂) := by
  induction ℓ₁ with
  | zero => simp [win]
  | succ ℓ₁ ih =>
    rw [show ℓ₁ + 1 + ℓ₂ = ℓ₁ + ℓ₂ + 1 by omega,
        win_succ, ih, win_succ, mul_assoc,
        show m - 1 - (ℓ₁ + ℓ₂) = m - ℓ₂ - 1 - ℓ₁ by omega]

/-- `transition (m + ℓ) = win ℓ (m + ℓ) * transition m`. -/
private lemma transition_add_win (A : Module.End k V) (α : k) (m ℓ : ℕ) :
    transition A α (m + ℓ) = win A α ℓ (m + ℓ) * transition A α m := by
  induction ℓ with
  | zero => simp [transition, win]
  | succ ℓ ih =>
    show step A α (m + ℓ) * transition A α (m + ℓ) = _
    rw [ih, ← mul_assoc]
    have hs : step A α (m + ℓ) * win A α ℓ (m + ℓ) = win A α (ℓ + 1) (m + (ℓ + 1)) := by
      have h := win_shift A α ℓ (m + ℓ)
      have hcast : m + ℓ + 1 = m + (ℓ + 1) := by omega
      rw [hcast] at h
      exact h.symm
    rw [hs]

/-- Any window of `p` consecutive steps (starting at index `≥ p`) equals
`transition p`. -/
private lemma win_p_eq_transition (A : Module.End k V) (α : k) (p : ℕ) [CharP k p]
    (hp : 0 < p) (m : ℕ) (hm : p ≤ m) : win A α p m = transition A α p := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hpm' : p ≤ m
    · have ih' := ih hpm'
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
      have h1 : win A α p (m + 1) = step A α m * win A α (p - 1) m := by
        rw [← hp1]; exact win_shift A α (p - 1) m
      have h2 : win A α p m = win A α (p - 1) m * step A α (m - p) := by
        have hs := win_succ A α (p - 1) m
        have hidx : m - 1 - (p - 1) = m - p := by omega
        rw [hp1, hidx] at hs
        exact hs
      have h3 : step A α (m - p) = step A α m := by
        have hper := step_periodic A α p (m - p)
        have h : m - p + p = m := Nat.sub_add_cancel (by omega)
        rw [h] at hper
        exact hper.symm
      calc win A α p (m + 1)
          = step A α m * win A α (p - 1) m := h1
        _ = win A α (p - 1) m * step A α m := commute_step_win A α (p - 1) m
        _ = win A α (p - 1) m * step A α (m - p) := by rw [h3]
        _ = win A α p m := h2.symm
        _ = transition A α p := ih'
    · have hpe : p = m + 1 := by omega
      subst hpe
      exact (transition_eq_win A α (m + 1)).symm

/-- `transition (k*p) = transition p ^ k`. -/
private lemma transition_mul_period (A : Module.End k V) (α : k) (p : ℕ) [CharP k p]
    (hp : 0 < p) : ∀ k, transition A α (k * p) = transition A α p ^ k := by
  intro k
  induction k with
  | zero => simp [transition]
  | succ k ih =>
    have hsplit : transition A α ((k + 1) * p)
        = win A α p ((k + 1) * p) * transition A α (k * p) := by
      have h := transition_add_win A α (k * p) p
      have h' : k * p + p = (k + 1) * p := by ring
      rwa [h'] at h
    have hge : p ≤ (k + 1) * p := by nlinarith
    rw [hsplit, win_p_eq_transition A α p hp _ hge, ih, ← pow_succ']

/-- `win (m*p) n = transition p ^ m` when `m*p ≤ n`. -/
private lemma win_mul_p (A : Module.End k V) (α : k) (p : ℕ) [CharP k p] (hp : 0 < p) :
    ∀ (m n : ℕ), m * p ≤ n → win A α (m * p) n = transition A α p ^ m := by
  intro m
  induction m with
  | zero => intro n _; simp [win]
  | succ m ih =>
    intro n hn
    have hsplit : win A α ((m + 1) * p) n = win A α p n * win A α (m * p) (n - p) := by
      have h := win_add A α (m * p) p n
      have h' : m * p + p = (m + 1) * p := by ring
      rwa [h'] at h
    have hp1 : p ≤ n := by nlinarith
    have hn' : m * p + p ≤ n := by
      have hexpand : (m + 1) * p = m * p + p := by ring
      rwa [hexpand] at hn
    rw [hsplit, win_p_eq_transition A α p hp n hp1, ih (n - p) (by omega)]
    exact (pow_succ' _ _).symm

/-- `transition n = 0` for all `n ≥ m*p`, when `transition p ^ m = 0`. -/
private lemma transition_eventually_zero (A : Module.End k V) (α : k) (p : ℕ) [CharP k p]
    (hp : 0 < p) {m : ℕ} (hm : transition A α p ^ m = 0) (n : ℕ) (hn : m * p ≤ n) :
    transition A α n = 0 := by
  have hdecomp : transition A α n = win A α (n % p) n * transition A α (n - n % p) := by
    have h := transition_add_win A α (n - n % p) (n % p)
    have h' : n - n % p + n % p = n := Nat.sub_add_cancel (Nat.mod_le n p)
    rwa [h'] at h
  rw [hdecomp]
  have hkey : transition A α (n - n % p) = 0 := by
    have hdiv : n - n % p = n / p * p := by
      have := Nat.mod_add_div n p
      have hcomm : p * (n / p) = n / p * p := Nat.mul_comm _ _
      omega
    rw [hdiv, transition_mul_period A α p hp]
    have hge : m ≤ n / p := by
      rw [Nat.le_div_iff_mul_le hp]
      exact hn
    calc transition A α p ^ (n / p)
        = transition A α p ^ m * transition A α p ^ (n / p - m) := by
          rw [← pow_add, Nat.add_sub_of_le hge]
        _ = 0 := by rw [hm, zero_mul]
  rw [hkey]
  exact mul_zero _

/-- `win (m*p + t) n = 0` for every `t`, by induction on `t`. -/
private lemma win_long_zero (A : Module.End k V) (α : k) (p : ℕ) [CharP k p] (hp : 0 < p)
    {m : ℕ} (hm : transition A α p ^ m = 0) (n : ℕ) (ℓ : ℕ) (hℓ : m * p ≤ ℓ)
    (hn : m * p ≤ n) : win A α ℓ n = 0 := by
  have key : ∀ t, win A α (m * p + t) n = 0 := by
    intro t
    induction t with
    | zero =>
      have h0 : m * p + 0 = m * p := by omega
      rw [h0, win_mul_p A α p hp m n hn, hm]
    | succ t ih =>
      have h1 : m * p + (t + 1) = m * p + t + 1 := by omega
      rw [h1, win_succ, ih]
      exact zero_mul _
  have hle : ℓ = m * p + (ℓ - m * p) := by omega
  rw [hle]
  exact key (ℓ - m * p)

/-- The paper's particular solution: `part n = Σ_{j<n} win (n-1-j) n (b j)`. -/
private def part (A : Module.End k V) (α : k) (b : ℕ → V) : ℕ → V :=
  fun n => ∑ j ∈ Finset.range n, win A α (n - 1 - j) n (b j)

private lemma part_zero (A : Module.End k V) (α : k) (b : ℕ → V) : part A α b 0 = 0 := by
  simp [part]

/-- A step distributes over a finite sum (proved by induction on the range length). -/
private lemma step_sum (A : Module.End k V) (α : k) : ∀ (s n : ℕ) (f : ℕ → V),
    ∑ j ∈ Finset.range n, step A α s (f j) = step A α s (∑ j ∈ Finset.range n, f j) := by
  intro s n
  induction n with
  | zero => simp
  | succ n ih =>
    intro f
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← LinearMap.map_add]

private lemma part_succ (A : Module.End k V) (α : k) (b : ℕ → V) (n : ℕ) :
    part A α b (n + 1) = step A α n (part A α b n) + b n := by
  show (∑ j ∈ Finset.range (n + 1), win A α (n - j) (n + 1) (b j)) = _
  rw [Finset.sum_range_succ, Nat.sub_self]
  have hwin0 : win A α 0 (n + 1) = 1 := rfl
  rw [hwin0, Module.End.one_apply]
  congr 1
  calc ∑ j ∈ Finset.range n, win A α (n - j) (n + 1) (b j)
      = ∑ j ∈ Finset.range n, step A α n (win A α (n - 1 - j) n (b j)) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hshift : win A α (n - j) (n + 1) = step A α n * win A α (n - 1 - j) n := by
          have hs := win_shift A α (n - 1 - j) n
          have hidx : n - 1 - j + 1 = n - j := by
            have hj' : j < n := Finset.mem_range.mp hj
            omega
          rwa [hidx] at hs
        rw [hshift, Module.End.mul_apply]
    _ = step A α n (∑ j ∈ Finset.range n, win A α (n - 1 - j) n (b j)) :=
        step_sum A α n n (fun j => win A α (n - 1 - j) n (b j))

private lemma part_eventually_zero (A : Module.End k V) (α : k) (b : ℕ → V) (p : ℕ)
    [CharP k p] (hp : 0 < p) {m : ℕ} (hm : transition A α p ^ m = 0)
    {N : ℕ} (hN : ∀ n, N ≤ n → b n = 0) (n : ℕ) (hn : N + m * p ≤ n) :
    part A α b n = 0 := by
  show ∑ j ∈ Finset.range n, win A α (n - 1 - j) n (b j) = 0
  apply Finset.sum_eq_zero
  intro j hj
  by_cases hjN : N ≤ j
  · rw [hN j hjN]
    exact LinearMap.map_zero _
  · have hlen : m * p ≤ n - 1 - j := by
      have hj' : j < N := by omega
      have hn' : j ≤ n - 1 := by
        have : j < n := Finset.mem_range.mp hj
        omega
      omega
    have hw : win A α (n - 1 - j) n = 0 :=
      win_long_zero A α p hp hm n (n - 1 - j) hlen (by omega)
    rw [hw]
    exact LinearMap.zero_apply _

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_10140.main := by
  intro k V _ _ _ p _ hp A α hnil b hb v
  obtain ⟨m, hm⟩ := hnil
  obtain ⟨N, hN⟩ := hb
  let a : ℕ → V := fun n => transition A α n v + part A α b n
  have hrec : ∀ n, a (n + 1) = step A α n (a n) + b n := by
    intro n
    show transition A α (n + 1) v + part A α b (n + 1)
      = step A α n (transition A α n v + part A α b n) + b n
    rw [show transition A α (n + 1) = step A α n * transition A α n from rfl,
        part_succ, Module.End.mul_apply, LinearMap.map_add]
    abel
  have haz : eventuallyZero a := by
    use N + m * p
    intro n hn
    have htr0 : transition A α n = 0 :=
      transition_eventually_zero A α p hp hm n (by omega)
    have hpart0 : part A α b n = 0 :=
      part_eventually_zero A α b p hp hm hN n hn
    show transition A α n v + part A α b n = 0
    rw [htr0, hpart0]
    simp
  have h0 : a 0 = v := by
    show transition A α 0 v + part A α b 0 = v
    rw [show transition A α 0 = 1 from rfl, part_zero, Module.End.one_apply, add_zero]
  refine ⟨a, ⟨haz, h0, hrec⟩, ?_⟩
  intro y hy
  have hyrec : ∀ n, y (n + 1) = step A α n (y n) + b n := hy.2.2
  have hkey : ∀ n, y n = transition A α n v + part A α b n := by
    intro n
    induction n with
    | zero =>
      show y 0 = transition A α 0 v + part A α b 0
      rw [hy.2.1, show transition A α 0 = 1 from rfl, part_zero, Module.End.one_apply,
        add_zero]
    | succ n ih =>
      rw [hyrec, ih, part_succ,
          show transition A α (n + 1) = step A α n * transition A α n from rfl,
          Module.End.mul_apply, LinearMap.map_add]
      abel
  funext n
  exact hkey n

