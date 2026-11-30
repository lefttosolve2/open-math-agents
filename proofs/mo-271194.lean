import OMAStatements.S_mo_271194

open scoped BigOperators LinearAlgebra.Projectivization
open Finset Polynomial OMA.S_mo_271194

private theorem powerClassSum {ι : Type} [Fintype ι] (a z : ι → ℂ) (w : ℂ)
    (h : ∀ k : ℕ, ∑ i, a i * z i ^ k = 0) :
    ∑ i ∈ (univ.filter fun i => z i = w), a i = 0 := by
  classical
  let S := univ.filter fun i => z i ≠ w
  let p : ℂ[X] := ∏ i ∈ S, (X - C (z i))
  have hw : p.eval w ≠ 0 := by
    simp only [p, eval_prod, eval_sub, eval_X, eval_C, prod_ne_zero_iff, S, mem_filter,
      mem_univ, true_and]
    exact fun i hi => sub_ne_zero.mpr (Ne.symm hi)
  have hp : ∑ i, a i * p.eval (z i) = 0 := by
    simp only [eval_eq_sum, Polynomial.sum, mul_sum]
    rw [Finset.sum_comm]
    refine sum_eq_zero fun k _ => ?_
    have ht : ∑ i, a i * (p.coeff k * z i ^ k) = (∑ i, a i * z i ^ k) * p.coeff k := by
      rw [sum_mul]
      exact sum_congr rfl (fun i _ => by ring)
    rw [ht, h, zero_mul]
  have hv : ∀ i, z i ≠ w → p.eval (z i) = 0 := by
    intro i hi
    simp only [p, eval_prod, eval_sub, eval_X, eval_C]
    exact prod_eq_zero (mem_filter.mpr ⟨mem_univ _, hi⟩) (sub_self _)
  rw [← sum_filter_add_sum_filter_not (s := univ) (p := fun i => z i = w)] at hp
  have hnot : ∑ i ∈ (univ.filter fun i => ¬ z i = w), a i * p.eval (z i) = 0 :=
    sum_eq_zero fun i hi => by rw [hv i (mem_filter.mp hi).2, mul_zero]
  rw [hnot, add_zero] at hp
  have he : ∑ i ∈ (univ.filter fun i => z i = w), a i * p.eval (z i) =
      (∑ i ∈ (univ.filter fun i => z i = w), a i) * p.eval w := by
    rw [sum_mul]
    exact sum_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2])
  rw [he] at hp
  exact (mul_eq_zero.mp hp).resolve_right hw

theorem OMA.solution : type_of% @OMA.S_mo_271194.main := by
  classical
  intro t c r hc hr j hj s hs
  let point (m : ℕ) : ℙ ℂ (Fin (t + 1) → ℂ) :=
    Projectivization.mk ℂ (fun i => r i ^ m)
      (fun h => (pow_ne_zero _ hj) (congrFun h j))
  have hfin (p : ℕ × ℕ) (hp : p ∈ s) :
      Set.Finite {P | ∃ k d : ℕ, 0 < d ∧ d ∣ p.1 + p.2 * k ∧
        (∀ A : Finset (Fin (t + 1)), A.Nonempty → A ≠ univ →
          ∑ i ∈ A, c i * r i ^ (p.1 + p.2 * k) ≠ 0) ∧
        P = point ((p.1 + p.2 * k) / d)} := by
    by_cases hq : p.2 = 0
    · apply ((Set.finite_Iic p.1).image point).subset
      rintro _ ⟨k, d, hd, _, _, rfl⟩
      refine ⟨(p.1 + p.2 * k) / d, ?_, rfl⟩
      simpa [hq] using Nat.div_le_self p.1 d
    by_cases he : ∀ i, r i ^ p.2 = r j ^ p.2
    · apply ((Set.finite_Iio p.2).image point).subset
      rintro _ ⟨k, d, hd, _, _, rfl⟩
      let m := (p.1 + p.2 * k) / d
      refine ⟨m % p.2, Nat.mod_lt _ (Nat.pos_of_ne_zero hq), ?_⟩
      symm
      apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
      refine ⟨(r j ^ p.2) ^ (m / p.2), ?_⟩
      ext i
      change (r j ^ p.2) ^ (m / p.2) * r i ^ (m % p.2) = r i ^ m
      rw [← he i, ← pow_mul, ← pow_add]
      congr 1
      simpa only [Nat.mul_comm] using Nat.div_add_mod m p.2
    · push Not at he
      obtain ⟨i, hi⟩ := he
      apply Set.finite_empty.subset
      rintro _ ⟨k, d, hd, _, hproper, _⟩
      let A : Finset (Fin (t + 1)) := univ.filter fun i => r i ^ p.2 = r j ^ p.2
      have hA : A.Nonempty := ⟨j, by simp [A]⟩
      have hne : A ≠ univ := by
        intro h
        have hm : i ∈ A := h.symm ▸ mem_univ i
        exact hi (mem_filter.mp hm).2
      have hzero (l : ℕ) : ∑ i, c i * r i ^ p.1 * (r i ^ p.2) ^ l = 0 := by
        have hz : p.1 + p.2 * l ∈ {n | recurrence c r n = 0} := by
          rw [hs]
          exact Set.mem_iUnion₂.mpr ⟨p, hp, l, rfl⟩
        simpa [recurrence, pow_add, pow_mul, mul_assoc] using hz
      have hcA := powerClassSum (fun i => c i * r i ^ p.1) (fun i => r i ^ p.2)
        (r j ^ p.2) hzero
      apply hproper A hA hne
      have hfactor : ∑ i ∈ A, c i * r i ^ (p.1 + p.2 * k) =
          (∑ i ∈ A, c i * r i ^ p.1) * (r j ^ p.2) ^ k := by
        rw [sum_mul]
        refine sum_congr rfl fun i hi => ?_
        rw [pow_add, pow_mul, (mem_filter.mp hi).2, mul_assoc]
      rw [hfactor, hcA, zero_mul]
  refine (s.finite_toSet.biUnion fun p hp => hfin p hp).subset ?_
  rintro P ⟨n, d, hd, hdvd, hz, hproper, rfl⟩
  have hn : n ∈ {n | recurrence c r n = 0} := hz
  rw [hs] at hn
  obtain ⟨p, hp, k, rfl⟩ := Set.mem_iUnion₂.mp hn
  refine Set.mem_iUnion₂.mpr ⟨p, hp, k, d, hd, hdvd, ?_, rfl⟩
  simpa only [← pow_mul, Nat.div_mul_cancel hdvd] using hproper
