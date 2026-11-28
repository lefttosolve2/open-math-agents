import OMAStatements.S_mo_105403

open Finset MvPolynomial OMA.S_mo_105403

private lemma prod_monomial_finset {α β R : Type*} [CommSemiring R] [DecidableEq α]
    (s : Finset β) (e : β → α →₀ ℕ) (c : β → R) :
    ∏ i ∈ s, monomial (e i) (c i) = monomial (∑ i ∈ s, e i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, Finset.prod_insert ha,
      MvPolynomial.monomial_mul]

private lemma sum_indicator_routeMass {n : ℕ} (q : Fin n → ℕ) (P : Fin n → Fin n → ℝ)
    (hP_sum : ∀ i, ∑ j, P i j = 1) (i : Active q) (j : Fin n) :
    ∑ f : Active q → Fin n, (if f i = j then (1 : ℝ) else 0) * routeMass q P f = P i.val j := by
  classical
  let g : Active q → Fin n → ℝ := fun k x =>
    if k = i then (if x = j then P k.val x else 0) else P k.val x
  have hterm : ∀ f : Active q → Fin n,
      (if f i = j then (1 : ℝ) else 0) * routeMass q P f = ∏ k : Active q, g k (f k) := by
    intro f
    unfold routeMass
    rw [← Finset.mul_prod_erase univ (fun k => P k.val (f k)) (mem_univ i)]
    rw [← Finset.mul_prod_erase univ (fun k => g k (f k)) (mem_univ i)]
    have herase : ∏ k ∈ univ.erase i, g k (f k) = ∏ k ∈ univ.erase i, P k.val (f k) := by
      apply Finset.prod_congr rfl
      intro k hk
      have hne : k ≠ i := (Finset.mem_erase.mp hk).1
      simp [g, hne]
    rw [herase]
    by_cases hfi : f i = j
    · simp [g, hfi]
    · simp [g, hfi]
  simp_rw [hterm]
  rw [← Fintype.prod_sum g]
  rw [← Finset.mul_prod_erase univ (fun k => ∑ x : Fin n, g k x) (mem_univ i)]
  have hi : ∑ x : Fin n, g i x = P i.val j := by
    simp [g]
  have hrest : ∏ k ∈ univ.erase i, ∑ x : Fin n, g k x = 1 := by
    apply Finset.prod_eq_one
    intro k hk
    have hne : k ≠ i := (Finset.mem_erase.mp hk).1
    simp [g, hne, hP_sum]
  rw [hi, hrest, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_105403.main := by
  classical
  intro n q P hP_nonneg hP_sum
  have hmass_nonneg : ∀ f : Active q → Fin n, 0 ≤ routeMass q P f := by
    intro f
    exact Finset.prod_nonneg (fun i _ => hP_nonneg i.val (f i))
  have hsum_mass : (∑ f : Active q → Fin n, routeMass q P f) = 1 := by
    unfold routeMass
    rw [← Fintype.prod_sum (fun (i : Active q) (j : Fin n) => P i.val j)]
    exact Finset.prod_eq_one (fun i _ => hP_sum i.val)
  refine ⟨?_, hsum_mass, ?_⟩
  · intro s
    have hpgf : stepPGF q P = ∑ f : Active q → Fin n, monomial (routeNext q f) (routeMass q P f) := by
      unfold stepPGF routeNext routeMass
      rw [Fintype.prod_sum (fun (i : Active q) (j : Fin n) =>
        monomial (Finsupp.single j 1) (P i.val j))]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      rw [prod_monomial_finset, MvPolynomial.monomial_mul, one_mul]
    constructor
    · rw [hpgf, MvPolynomial.coeff_sum]
      unfold transition
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro f _
      rw [MvPolynomial.coeff_monomial]
    · unfold transition
      exact Finset.sum_nonneg (fun f _ => hmass_nonneg f)
  · intro j
    unfold mean
    have hval : ∀ f : Active q → Fin n,
        ((routeNext q f) j : ℝ) =
          ((q j - 1 : ℕ) : ℝ) + ∑ i : Active q, (if f i = j then (1 : ℝ) else 0) := by
      intro f
      unfold routeNext remainder
      simp only [Finsupp.add_apply, Finsupp.onFinset_apply, Finsupp.finset_sum_apply,
        Finsupp.single_apply, Nat.cast_add, Nat.cast_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp
    simp_rw [hval, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_mass, mul_one]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact sum_indicator_routeMass q P hP_sum i j
