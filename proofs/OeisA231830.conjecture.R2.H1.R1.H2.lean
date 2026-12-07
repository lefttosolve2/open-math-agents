import OMAReductions.R_OeisA231830_conjecture_R2_H1_R1

-- Step OeisA231830.conjecture.R2.H1.R1.H2: hypothesis H2 of reduction OeisA231830.conjecture.R2.H1.R1
-- Credit: @emirhanbakir

open Finset

private lemma affine_recurrence_eq (q a : ℕ → ℕ) (n : ℕ) :
    Nat.rec (motive := fun _ => ℕ) 0 (fun i t => q i + a i * t) n =
      ∑ i ∈ range n, q i * ∏ j ∈ Ico (i + 1) n, a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    change q n + a n * Nat.rec (motive := fun _ => ℕ) 0 (fun i t => q i + a i * t) n = _
    rw [ih, sum_range_succ, Ico_self, prod_empty, mul_one, mul_sum, add_comm]
    congr 1
    apply sum_congr rfl
    intro i hi
    have hi' : i + 1 ≤ n := by
      have := mem_range.mp hi
      omega
    rw [prod_Ico_succ_top hi']
    ring

theorem OMA.solution : OMA.R_OeisA231830_conjecture_R2_H1_R1.H2 := by
  intro p n
  dsimp only
  let r := Nat.rec (motive := fun _ => ℕ) (4 % p) (fun _ x => (x * (x + 1) ^ 2) % p)
  let q : ℕ → ℕ := fun i => (r i * (r i + 1) ^ 2) / p
  let a : ℕ → ℕ := fun i => (r i + 1) * (3 * r i + 1)
  have h := affine_recurrence_eq q a n
  have hcast := congrArg (fun x : ℕ => ((x + 1 : ℕ) : ZMod p)) h
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_sum, Nat.cast_mul, Nat.cast_prod,
    add_comm (1 : ZMod p), q, a, r] using hcast
