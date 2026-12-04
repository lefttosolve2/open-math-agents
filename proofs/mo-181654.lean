import OMAStatements.S_mo_181654
import Mathlib

-- Problem: Strategy to prove formula for top chern class from knowlege of chern character
-- Upstream: formal-conjectures statements/mo-181654.lean:0 (declaration OMA.S_mo_181654.main)
-- Credit: @shenxicao (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
With `p k = k! · ch_k(x) = ∑ᵢ xᵢ^k` (power sums), `compute p k a` is the ordered distinct-index
moment `∑_{f : Fin k → Fin n injective} ∏ⱼ x_{f j}^{a j}`: the recursion multiplies by the power sum
of the first index and removes the collisions of that index with each later one. For `k = n` and
all exponents `1`, the injective tuples are the permutations, so the moment is `n! · ∏ xᵢ`.
-/

namespace OMA.T181654
open OMA.S_mo_181654 Finset

variable {A : Type*} [CommRing A]

/-- The moment over injective index tuples. -/
noncomputable def S {n : ℕ} (x : Fin n → A) (k : ℕ) (a : Fin k → ℕ) : A := by
  classical
  exact ∑ f : Fin k → Fin n, if Function.Injective f then ∏ j, x (f j) ^ a j else 0

lemma S_zero {n : ℕ} (x : Fin n → A) (a : Fin 0 → ℕ) : S x 0 a = 1 := by
  classical
  unfold S
  rw [Fintype.sum_unique]
  simp [Function.injective_of_subsingleton]

lemma sum_range_ite {n k : ℕ} (g : Fin k → Fin n) (hg : Function.Injective g) (F : Fin n → A) :
    ∑ i, (if i ∈ Set.range g then F i else 0) = ∑ j, F (g j) := by
  classical
  rw [← Finset.sum_filter]
  have : Finset.univ.filter (fun i => i ∈ Set.range g) = Finset.univ.image g := by
    ext i; simp [Set.mem_range]
  rw [this, Finset.sum_image (fun a _ b _ h => hg h)]

lemma S_succ {n : ℕ} (x : Fin n → A) (k : ℕ) (a : Fin (k+1) → ℕ) :
    S x (k+1) a = (∑ i, x i ^ a 0) * S x k (fun j => a j.succ) -
      ∑ j : Fin k, S x k (fun i => a i.succ + if i = j then a 0 else 0) := by
  classical
  have h1 : S x (k+1) a = ∑ g : Fin k → Fin n, ∑ i : Fin n,
      (if Function.Injective g ∧ i ∉ Set.range g then
        x i ^ a 0 * ∏ j : Fin k, x (g j) ^ a j.succ else 0) := by
    unfold S
    rw [← (Fin.consEquiv (fun _ => Fin n)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun g _ => Finset.sum_congr rfl (fun i _ => ?_))
    show (if Function.Injective (Fin.cons i g : Fin (k+1) → Fin n) then
        ∏ j, x ((Fin.cons i g : Fin (k+1) → Fin n) j) ^ a j else 0) = _
    by_cases h : Function.Injective g ∧ i ∉ Set.range g
    · have hc : Function.Injective (Fin.cons i g : Fin (k+1) → Fin n) :=
        Fin.cons_injective_iff.mpr ⟨h.2, h.1⟩
      rw [if_pos hc, if_pos h, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    · have hc : ¬ Function.Injective (Fin.cons i g : Fin (k+1) → Fin n) := fun h' =>
        h ⟨(Fin.cons_injective_iff.mp h').2, (Fin.cons_injective_iff.mp h').1⟩
      rw [if_neg hc, if_neg h]
  rw [h1]
  unfold S
  rw [Finset.sum_comm (s := Finset.univ (α := Fin k)), Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  by_cases hg : Function.Injective g
  · simp only [hg, true_and, if_true]
    have e1 : ∀ j : Fin k, (∏ i : Fin k, x (g i) ^ (a i.succ + if i = j then a 0 else 0)) =
        x (g j) ^ a 0 * ∏ i : Fin k, x (g i) ^ a i.succ := by
      intro j
      simp_rw [pow_add, Finset.prod_mul_distrib]
      have : (∏ i : Fin k, x (g i) ^ (if i = j then a 0 else 0)) = x (g j) ^ a 0 := by
        have : ∀ i : Fin k, x (g i) ^ (if i = j then a 0 else 0) =
            (if i = j then x (g i) ^ a 0 else 1) := by
          intro i; split_ifs <;> simp
        simp_rw [this]
        rw [Finset.prod_ite_eq']
        simp
      rw [this, mul_comm]
    simp_rw [e1]
    have e2 : ∑ i : Fin n, (if i ∉ Set.range g then x i ^ a 0 * ∏ j : Fin k, x (g j) ^ a j.succ else 0)
        = (∑ i, x i ^ a 0 - ∑ i, (if i ∈ Set.range g then x i ^ a 0 else 0)) *
            ∏ j : Fin k, x (g j) ^ a j.succ := by
      rw [sub_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases hi : i ∈ Set.range g
      · simp [hi]
      · simp [hi]
    rw [e2, sum_range_ite g hg, sub_mul]
    simp only [Finset.sum_mul]
  · simp [hg]

lemma key {n : ℕ} (x : Fin n → A) : ∀ (k : ℕ) (a : Fin k → ℕ),
    compute (fun m => ∑ i, x i ^ m) k a = S x k a := by
  intro k
  induction k with
  | zero => intro a; rw [S_zero]; rfl
  | succ k ih =>
    intro a
    rw [compute, S_succ, ih]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => ih _)

lemma S_ones {n : ℕ} (x : Fin n → A) : S x n (fun _ => 1) = (n.factorial : A) * ∏ i, x i := by
  classical
  unfold S
  have : ∀ f : Fin n → Fin n, (if Function.Injective f then ∏ j, x (f j) ^ (fun _ => 1) j else 0)
      = if Function.Injective f then ∏ i, x i else 0 := by
    intro f
    split_ifs with hf
    · simp only [pow_one]
      exact (Finite.injective_iff_bijective.mp hf).prod_comp x
    · rfl
  simp_rw [this]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hc : (Finset.univ.filter (fun f : Fin n → Fin n => Function.Injective f)).card = n.factorial := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
      Fintype.card_embedding_eq, Fintype.card_fin, Nat.descFactorial_self]
  rw [hc]

theorem solution_main : ∀ (A : Type*) [CommRing A] [Algebra ℚ A] (n : ℕ) (x : Fin n → A),
    (∏ i, x i) = algebraMap ℚ A (1 / n.factorial) * compute (fun k => (k.factorial : A) * ch x k) n (fun _ => 1) := by
  intro A _ _ n x
  have hp : (fun k => (k.factorial : A) * ch x k) = fun k => ∑ i, x i ^ k := by
    funext k
    unfold ch
    rw [← mul_assoc, ← map_natCast (algebraMap ℚ A), ← map_mul, mul_one_div_cancel
      (by exact_mod_cast (Nat.factorial_ne_zero k)), map_one, one_mul]
  rw [hp, key x n (fun _ => 1), S_ones, ← mul_assoc, ← map_natCast (algebraMap ℚ A), ← map_mul,
    one_div_mul_cancel (by exact_mod_cast (Nat.factorial_ne_zero n)), map_one, one_mul]

end OMA.T181654

theorem OMA.solution : type_of% @OMA.S_mo_181654.main := OMA.T181654.solution_main
