import OMAStatements.S_mo_368806

namespace OMA.S_mo_368806

open Finset

private lemma filter_forall_eq_piFinset {A : Type} [Fintype A] [DecidableEq A] {n l : ℕ}
    (w : Fin l → A) (S : Finset ℕ) :
    (univ : Finset (Fin n → A)).filter
        (fun x => ∀ k ∈ S, ∀ j : Fin n, ∀ i : Fin l, k + (i : ℕ) = j → x j = w i) =
    Fintype.piFinset (allowed w S) := by
  ext x
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, allowed, mem_filter, mem_univ, true_and]
  exact ⟨fun h j => fun k hk i hi => h k hk j i hi, fun h k hk j i hi => h j k hk i hi⟩

private lemma constrained_sum_eq_prod {A : Type} [Fintype A] [DecidableEq A] {n l : ℕ}
    (p : A → ℝ) (w : Fin l → A) (S : Finset ℕ) :
    ∑ x ∈ (univ : Finset (Fin n → A)).filter
        (fun x => ∀ k ∈ S, ∀ j : Fin n, ∀ i : Fin l, k + (i : ℕ) = j → x j = w i),
        ∏ j, p (x j) =
    ∏ j : Fin n, ∑ a ∈ allowed w S j, p a := by
  rw [filter_forall_eq_piFinset, ← Finset.prod_univ_sum]

private lemma sum_powerset_indicator {ι X : Type*} [DecidableEq ι]
    (I : Finset ι) (P : ι → X → Prop) [∀ k x, Decidable (P k x)] (x : X) :
    ∑ S ∈ I.powerset, (-1 : ℝ) ^ S.card * (if ∀ k ∈ S, P k x then 1 else 0) =
    (if ¬∃ k ∈ I, P k x then 1 else 0) := by
  conv_lhs =>
    arg 2; ext S
    rw [show (if ∀ k ∈ S, P k x then (1 : ℝ) else 0) = ∏ k ∈ S, if P k x then 1 else 0 from
      Finset.prod_boole.symm,
        show (-1 : ℝ) ^ S.card * ∏ k ∈ S, (if P k x then 1 else 0) =
            ∏ k ∈ S, (if P k x then (-1 : ℝ) else 0) from by
          rw [← Finset.prod_neg]; congr 1; ext k; split_ifs <;> simp]
  rw [← Finset.prod_one_add (f := fun k => if P k x then (-1 : ℝ) else 0)]
  conv_lhs =>
    arg 2; ext k
    rw [show 1 + (if P k x then (-1 : ℝ) else 0) = if ¬P k x then 1 else 0 from
      by split_ifs with h <;> simp]
  rw [Finset.prod_boole]
  simp only [not_exists, not_and]

private lemma complement_formula {ι X : Type*} [Fintype X] [DecidableEq X] [DecidableEq ι]
    (I : Finset ι) (P : ι → X → Prop) [∀ k x, Decidable (P k x)] (f : X → ℝ) :
    ∑ S ∈ I.powerset, (-1 : ℝ) ^ S.card * ∑ x ∈ univ.filter (fun x => ∀ k ∈ S, P k x), f x =
    ∑ x ∈ univ.filter (fun x => ¬ ∃ k ∈ I, P k x), f x := by
  conv_rhs => rw [sum_filter]
  conv_lhs => arg 2; ext S; rw [sum_filter]
  simp_rw [mul_sum]; rw [sum_comm]
  apply Finset.sum_congr rfl; intro x _
  conv_lhs =>
    arg 2; ext S
    rw [show (-1 : ℝ) ^ S.card * (if ∀ k ∈ S, P k x then f x else 0) =
            f x * ((-1 : ℝ) ^ S.card * (if ∀ k ∈ S, P k x then 1 else 0)) from by
      split_ifs <;> ring]
  rw [← Finset.mul_sum, sum_powerset_indicator I P x]
  split_ifs with h <;> simp

theorem autopilot_solution_aux : type_of% @main := by
  intro A _ _ p _ hp_sum n l w
  set I := starts n l
  set P : ℕ → (Fin n → A) → Prop :=
    fun k x => ∀ j : Fin n, ∀ i : Fin l, k + (i : ℕ) = j → x j = w i
  set f : (Fin n → A) → ℝ := fun x => ∏ j, p (x j)
  set g : Finset ℕ → ℝ := fun S => ∑ x ∈ univ.filter (fun x => ∀ k ∈ S, P k x), f x
  have hcomp : ∑ S ∈ I.powerset, (-1 : ℝ) ^ S.card * g S =
               ∑ x ∈ univ.filter (fun x => ¬∃ k ∈ I, P k x), f x :=
    complement_formula I P f
  have htotal : ∑ x : Fin n → A, f x = 1 := by
    simp only [f]; rw [← Fintype.prod_sum]; simp [hp_sum]
  have hg0 : g ∅ = 1 := by
    simp only [g]
    rw [show (univ : Finset (Fin n → A)).filter (fun x => ∀ k ∈ (∅ : Finset ℕ), P k x) = univ from by
      ext x; simp]
    exact htotal
  have hdecomp : I.powerset = {∅} ∪ I.powerset.filter (·.Nonempty) := by
    ext S; simp only [mem_union, mem_singleton, mem_filter, mem_powerset]
    constructor
    · intro hS
      rcases S.eq_empty_or_nonempty with rfl | hne
      · exact Or.inl rfl
      · exact Or.inr ⟨hS, hne⟩
    · rintro (rfl | ⟨hS, _⟩)
      · exact empty_subset _
      · exact hS
  have hdisj : Disjoint ({(∅ : Finset ℕ)} : Finset _) (I.powerset.filter (·.Nonempty)) := by
    apply Finset.disjoint_left.mpr
    intro S hS1 hS2
    simp only [mem_singleton] at hS1
    simp only [mem_filter, mem_powerset, hS1] at hS2
    exact absurd hS2.2 (by simp)
  have hLHS_part : ∑ x ∈ univ.filter (fun x : Fin n → A => ∃ k ∈ I, P k x), f x +
                   ∑ x ∈ univ.filter (fun x => ¬∃ k ∈ I, P k x), f x = 1 :=
    (Finset.sum_filter_add_sum_filter_not univ (fun x => ∃ k ∈ I, P k x) f).trans htotal
  have hRHS_part : ∑ S ∈ I.powerset.filter (·.Nonempty), (-1 : ℝ) ^ (S.card + 1) * g S +
                   ∑ x ∈ univ.filter (fun x => ¬∃ k ∈ I, P k x), f x = 1 := by
    have hpow : ∑ S ∈ I.powerset, (-1 : ℝ) ^ S.card * g S =
                1 + ∑ S ∈ I.powerset.filter (·.Nonempty), (-1 : ℝ) ^ S.card * g S := by
      conv_lhs => rw [hdecomp]
      rw [Finset.sum_union hdisj, Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul, hg0]
    rw [← hcomp, hpow]
    have key : ∑ S ∈ I.powerset.filter (·.Nonempty), (-1 : ℝ) ^ (S.card + 1) * g S +
               ∑ S ∈ I.powerset.filter (·.Nonempty), (-1 : ℝ) ^ S.card * g S = 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero; intro S _; ring
    linarith [key]
  have hrhs_eq : ∑ S ∈ I.powerset.filter (·.Nonempty), (-1 : ℝ) ^ (S.card + 1) * ∏ j : Fin n, ∑ a ∈ allowed w S j, p a =
                 ∑ S ∈ I.powerset.filter (·.Nonempty), (-1 : ℝ) ^ (S.card + 1) * g S := by
    apply Finset.sum_congr rfl; intro S _; congr 1
    simp only [g, f, P]
    exact (constrained_sum_eq_prod p w S).symm
  rw [hrhs_eq]
  linarith [hLHS_part, hRHS_part]

end OMA.S_mo_368806

theorem OMA.solution : type_of% @OMA.S_mo_368806.main := OMA.S_mo_368806.autopilot_solution_aux
