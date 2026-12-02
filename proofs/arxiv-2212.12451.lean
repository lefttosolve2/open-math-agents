import OMAStatements.S_arxiv_2212_12451
import Mathlib

/-!
Pairwise anticommuting `Mᵢ` give `Mᵢ^a Mⱼ^b = (-1)^(ab) Mⱼ^b Mᵢ^a`, so for odd `k` the terms
`Mᵢ^k Mⱼ^k` with `i ≠ j` cancel in pairs in `(∑ Mᵢ^k)^2`, leaving `∑ Mᵢ^(2k)`.
-/

private lemma anti_pow_right {R : Type} [Ring R] (a b : R) (h : a * b = -(b * a)) :
    ∀ l : ℕ, a * b ^ l = (-1) ^ l * (b ^ l * a) := by
  intro l
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, mul_assoc, h, pow_succ]
    noncomm_ring

private lemma anti_pow {R : Type} [Ring R] (a b : R) (h : a * b = -(b * a)) (l : ℕ) :
    ∀ m : ℕ, a ^ m * b ^ l = (-1) ^ (m * l) * (b ^ l * a ^ m) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hc' : a ^ m * (-1 : R) ^ l = (-1) ^ l * a ^ m :=
      ((Commute.neg_one_left (a ^ m)).pow_left l).eq.symm
    calc a ^ (m + 1) * b ^ l = a ^ m * (a * b ^ l) := by rw [pow_succ, mul_assoc]
      _ = a ^ m * ((-1) ^ l * (b ^ l * a)) := by rw [anti_pow_right a b h l]
      _ = (-1) ^ l * (a ^ m * b ^ l * a) := by
        rw [← mul_assoc, hc', mul_assoc, mul_assoc]
      _ = (-1) ^ l * ((-1) ^ (m * l) * (b ^ l * a ^ m) * a) := by rw [ih]
      _ = (-1) ^ ((m + 1) * l) * (b ^ l * a ^ (m + 1)) := by
        rw [show (m + 1) * l = l + m * l by ring, pow_add, pow_succ]
        simp only [mul_assoc]

private lemma sum_anti {R : Type} [Ring R] :
    ∀ (n : ℕ) (g : Fin n → Fin n → R), (∀ i j, i ≠ j → g i j = -g j i) →
      ∑ i, ∑ j, g i j = ∑ i, g i i := by
  intro n
  induction n with
  | zero => intro g _; simp
  | succ n ih =>
    intro g hg
    simp only [Fin.sum_univ_succ, Finset.sum_add_distrib]
    rw [ih (fun i j => g i.succ j.succ) (fun i j hij => hg _ _ (fun h => hij (Fin.succ_injective _ h)))]
    have hcross : ∑ i : Fin n, g 0 i.succ + ∑ i : Fin n, g i.succ 0 = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hg 0 i.succ (Fin.succ_ne_zero i).symm]
      abel
    calc g 0 0 + ∑ i : Fin n, g i.succ 0 + (∑ i : Fin n, g 0 i.succ + ∑ i : Fin n, g i.succ i.succ)
        = g 0 0 + (∑ i : Fin n, g 0 i.succ + ∑ i : Fin n, g i.succ 0) +
          ∑ i : Fin n, g i.succ i.succ := by abel
      _ = g 0 0 + ∑ i : Fin n, g i.succ i.succ := by rw [hcross, add_zero]

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_12451.main := by
  intro R _ n M hM k hk
  rw [sq, Finset.sum_mul_sum]
  rw [sum_anti n (fun i j => M i ^ k * M j ^ k) (fun i j hij => by
    rw [anti_pow (M i) (M j) (hM i j hij) k k, Odd.neg_one_pow (hk.mul hk)]
    noncomm_ring)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← pow_mul, two_mul, pow_add]
