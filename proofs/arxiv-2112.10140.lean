import OMAStatements.S_arxiv_2112_10140

-- Problem: On the Hodge--Tate crystals over O_K
-- Upstream: formal-conjectures statements/arxiv-2112.10140.lean:0 (declaration OMA.S_arxiv_2112_10140.main)
-- Credit: @sdphadke (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2112_10140

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

-- Lemma 1: steps commute (both are polynomials in A)
lemma step_comm (A : Module.End k V) (α : k) (i j : ℕ) :
    step A α i * step A α j = step A α j * step A α i := by
  ext x
  simp only [step, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, smul_sub, smul_smul, map_sub, map_smulₛₗ, RingHom.id_apply]
  rw [mul_comm ((j : k) * α) ((i : k) * α)]
  simp only [sub_eq_add_neg, neg_add, neg_neg, add_comm, add_assoc, add_left_comm]

-- Lemma 2: steps are periodic with period p in characteristic p
lemma step_period (p : ℕ) [CharP k p] (A : Module.End k V) (α : k) (i : ℕ) :
    step A α (i + p) = step A α i := by
  have h : ((i + p : ℕ) : k) = (i : k) := by
    rw [Nat.cast_add, CharP.cast_eq_zero k p, add_zero]
  simp only [step, h]

/-- Product of `t` consecutive steps starting at `a`, outermost factor first,
so it matches the recursion of the sequence: `stepProd a (t+1) = step (a+t) * stepProd a t`. -/
def stepProd (A : Module.End k V) (α : k) : ℕ → ℕ → Module.End k V
  | _, 0 => 1
  | a, t + 1 => step A α (a + t) * stepProd A α a t

-- Lemma 3: a step commutes with any stepProd
lemma stepProd_comm (A : Module.End k V) (α : k) (a t i : ℕ) :
    Commute (step A α i) (stepProd A α a t) := by
  induction t with
  | zero => simp [stepProd]
  | succ t ih =>
    show Commute (step A α i) (step A α (a + t) * stepProd A α a t)
    exact Commute.mul_right (step_comm A α i (a + t)) ih

-- Lemma 4: peeling the first step off the left
lemma stepProd_peel (A : Module.End k V) (α : k) (a t : ℕ) :
    stepProd A α a (t + 1) = stepProd A α (a + 1) t * step A α a := by
  induction t with
  | zero => simp [stepProd]
  | succ t ih =>
    show step A α (a + (t + 1)) * stepProd A α a (t + 1)
      = stepProd A α (a + 1) (t + 1) * step A α a
    rw [ih]
    show step A α (a + (t + 1)) * (stepProd A α (a + 1) t * step A α a)
      = step A α (a + 1 + t) * stepProd A α (a + 1) t * step A α a
    rw [show a + 1 + t = a + (t + 1) from by omega, mul_assoc]

-- Lemma 5: starting at 0, stepProd is transition
lemma stepProd_zero (A : Module.End k V) (α : k) (t : ℕ) :
    stepProd A α 0 t = transition A α t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show step A α (0 + t) * stepProd A α 0 t = step A α t * transition A α t
    rw [Nat.zero_add, ih]

-- Lemma 6: the product over any p consecutive steps is transition p
lemma stepProd_period (p : ℕ) [CharP k p] (hp : 0 < p) (A : Module.End k V) (α : k)
    (a : ℕ) : stepProd A α a p = transition A α p := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  induction a with
  | zero => exact stepProd_zero A α (q + 1)
  | succ a ih =>
    show step A α (a + 1 + q) * stepProd A α (a + 1) q = transition A α (q + 1)
    rw [show a + 1 + q = a + (q + 1) from by omega, step_period (q + 1) A α a,
      (stepProd_comm A α (a + 1) q a).eq, ← stepProd_peel A α a q, ih]

-- Lemma 7: splitting a stepProd
lemma stepProd_add (A : Module.End k V) (α : k) (a s t : ℕ) :
    stepProd A α a (s + t) = stepProd A α (a + s) t * stepProd A α a s := by
  induction t with
  | zero => simp [stepProd]
  | succ t ih =>
    show step A α (a + (s + t)) * stepProd A α a (s + t)
      = stepProd A α (a + s) (t + 1) * stepProd A α a s
    rw [ih]
    show step A α (a + (s + t)) * (stepProd A α (a + s) t * stepProd A α a s)
      = step A α (a + s + t) * stepProd A α (a + s) t * stepProd A α a s
    rw [show a + s + t = a + (s + t) from by omega, mul_assoc]

-- Lemma 8: the product over m*p consecutive steps is (transition p)^m
lemma stepProd_mul (p : ℕ) [CharP k p] (hp : 0 < p) (A : Module.End k V) (α : k)
    (a m : ℕ) : stepProd A α a (m * p) = (transition A α p) ^ m := by
  induction m with
  | zero => simp [stepProd]
  | succ m ih =>
    rw [show (m + 1) * p = m * p + p from by rw [Nat.succ_mul],
      stepProd_add, stepProd_period p hp A α (a + m * p), ih, pow_succ']

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_10140.main := by
  intro k V _ _ _ p _ hp A α hnil b hb v
  obtain ⟨m, hm⟩ := hnil
  obtain ⟨Nb, hNb⟩ := hb
  let a : ℕ → V := Nat.rec (motive := fun _ => V) v (fun n ih => step A α n ih + b n)
  have ha0 : a 0 = v := rfl
  have has : ∀ n, a (n + 1) = step A α n (a n) + b n := fun n => rfl
  have hblock : ∀ t, a (Nb + t) = stepProd A α Nb t (a Nb) := by
    intro t
    induction t with
    | zero => simp [stepProd]
    | succ t ih =>
      rw [show Nb + (t + 1) = (Nb + t) + 1 from by omega, has, ih,
        hNb (Nb + t) (by omega), add_zero]
      rfl
  have hvan : a (Nb + m * p) = 0 := by
    rw [hblock (m * p), stepProd_mul p hp A α Nb m, hm]
    exact LinearMap.zero_apply _
  have htail : ∀ n, Nb + m * p ≤ n → a n = 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hvan
    | succ n hn ih =>
      rw [has n, ih, hNb n (by omega)]
      simp
  refine ⟨a, ⟨⟨Nb + m * p, htail⟩, ha0, has⟩, ?_⟩
  intro y hy
  obtain ⟨-, hy0, hys⟩ := hy
  funext n
  induction n with
  | zero => rw [hy0, ha0]
  | succ n ih => rw [hys n, ih, has n]
