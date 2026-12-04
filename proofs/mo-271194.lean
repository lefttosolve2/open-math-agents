import OMAStatements.S_mo_271194
import Mathlib.Tactic.Ring

open scoped BigOperators

-- Each factor is implemented by subtracting a multiple of the unshifted sum
-- from its shift. This isolates the terms with a specified base.
private theorem sum_equal_base {ι : Type*} [Fintype ι]
    (u x : ι → ℂ) (z : ℂ) (h : ∀ k : ℕ, ∑ i, u i * x i ^ k = 0) :
    ∑ i ∈ Finset.univ.filter (fun i => x i = z), u i = 0 := by
  classical
  have annihilate (B : Finset ι) (k : ℕ) :
      ∑ i, u i * x i ^ k * (∏ a ∈ B, (x i - x a)) = 0 := by
    induction B using Finset.induction_on generalizing k with
    | empty => simpa using h k
    | @insert a B ha ih =>
      calc
        _ = (∑ i, u i * x i ^ (k + 1) * (∏ b ∈ B, (x i - x b))) -
            x a * (∑ i, u i * x i ^ k * (∏ b ∈ B, (x i - x b))) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.prod_insert ha, pow_succ]
          ring
        _ = 0 := by rw [ih, ih, mul_zero, sub_zero]
  let A := Finset.univ.filter (fun i => x i = z)
  let B := Finset.univ.filter (fun i => x i ≠ z)
  let C := ∏ a ∈ B, (z - x a)
  have hC : C ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro a ha
    exact sub_ne_zero.mpr (Ne.symm (Finset.mem_filter.mp ha).2)
  have hz := annihilate B 0
  simp only [pow_zero, mul_one] at hz
  have restrict :
      (∑ i ∈ A, u i * (∏ a ∈ B, (x i - x a))) =
        ∑ i, u i * (∏ a ∈ B, (x i - x a)) := by
    apply Finset.sum_subset (Finset.subset_univ A)
    intro i _ hi
    have hiB : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun eq =>
      hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq⟩)⟩
    have hp : ∏ a ∈ B, (x i - x a) = 0 := by
      by_contra hn
      exact (Finset.prod_ne_zero_iff.mp hn i hiB) (sub_self _)
    rw [hp, mul_zero]
  have factor : (∑ i ∈ A, u i * (∏ a ∈ B, (x i - x a))) =
      (∑ i ∈ A, u i) * C := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    change u i * (∏ a ∈ B, (x i - x a)) = u i * (∏ a ∈ B, (z - x a))
    rw [(Finset.mem_filter.mp hi).2]
  rw [← restrict, factor] at hz
  exact (mul_eq_zero.mp hz).resolve_right hC

open OMA.S_mo_271194

theorem OMA.solution : type_of% @OMA.S_mo_271194.main := by
  classical
  intro t c r _ _ j hj s hs
  let point (m : ℕ) := Projectivization.mk ℂ (fun i => r i ^ m)
    (fun h => (pow_ne_zero m hj) (congrFun h j))
  by_cases hperiod : ∃ b : ℕ, 0 < b ∧ ∀ i, r i ^ b = r j ^ b
  · obtain ⟨b, hb, heq⟩ := hperiod
    refine (Set.finite_range (fun k : Fin b => point k)).subset ?_
    rintro P ⟨n, d, _, _, _, _, rfl⟩
    let m := n / d
    refine ⟨⟨m % b, Nat.mod_lt _ hb⟩, ?_⟩
    change point (m % b) = point m
    dsimp only [point]
    symm
    apply (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).2
    refine ⟨Units.mk0 ((r j ^ b) ^ (m / b)) (pow_ne_zero _ (pow_ne_zero _ hj)), ?_⟩
    funext i
    change (r j ^ b) ^ (m / b) * r i ^ (m % b) = r i ^ m
    rw [← heq i, ← pow_mul, mul_comm, ← pow_add, Nat.mod_add_div]
  · refine (Set.finite_range (fun k : Fin (s.sup Prod.fst + 1) => point k)).subset ?_
    rintro P ⟨n, d, hd, hdn, hz, hsub, rfl⟩
    have hn : n ∈ {n | recurrence c r n = 0} := hz
    rw [hs] at hn
    obtain ⟨p, hmem⟩ := Set.mem_iUnion.mp hn
    obtain ⟨hp, hrange⟩ := Set.mem_iUnion.mp hmem
    obtain ⟨l, hl⟩ := hrange
    have hstep : p.2 = 0 := by
      by_contra hpos
      apply hperiod
      refine ⟨p.2, Nat.pos_of_ne_zero hpos, ?_⟩
      have hprogress (k : ℕ) : recurrence c r (n + p.2 * k) = 0 := by
        have hm : n + p.2 * k ∈ {n | recurrence c r n = 0} := by
          rw [hs]
          refine Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp, l + k, ?_⟩⟩
          simp only [← hl, Nat.mul_add, Nat.add_assoc]
        exact hm
      have hsum (k : ℕ) : ∑ i, (c i * r i ^ n) * (r i ^ p.2) ^ k = 0 := by
        simpa only [recurrence, pow_add, pow_mul, mul_assoc] using hprogress k
      let A := Finset.univ.filter (fun i => r i ^ p.2 = r j ^ p.2)
      have hA : A.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hAz : ∑ i ∈ A, c i * (r i ^ (n / d)) ^ d = 0 := by
        simpa only [← pow_mul, Nat.div_mul_cancel hdn] using
          sum_equal_base (fun i => c i * r i ^ n) (fun i => r i ^ p.2) (r j ^ p.2) hsum
      have hAu : A = Finset.univ := by
        by_contra hne
        exact hsub A hA hne hAz
      intro i
      have hi : i ∈ A := hAu ▸ Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    have hp₁ : p.1 ≤ s.sup Prod.fst := Finset.le_sup (f := Prod.fst) hp
    have hnp : n = p.1 := by simpa [hstep] using hl.symm
    have hdiv : n / d ≤ n := Nat.div_le_self _ _
    exact ⟨⟨n / d, by omega⟩, rfl⟩

