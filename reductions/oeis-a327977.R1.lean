import OMAStatements.S_oeis_a327977

-- Reduce the inverse arithmetic-derivative path above 7 to finite levels and a fiber bound.
-- The finite-branching approach was identified in the problem notes by @perturbedmuffin.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a327977_R1

open Function OMA.S_oeis_a327977

private theorem derivative_seven : arithmeticDerivative 7 = 1 := by
  have hp : Nat.Prime 7 := by decide
  simp [arithmeticDerivative, hp.primeFactors, hp.factorization_self]

private theorem derivative_zero_of_le_one {n : ℕ} (hn : n ≤ 1) : arithmeticDerivative n = 0 := by
  interval_cases n <;> simp [arithmeticDerivative]

private theorem has_deep_child
    (bound : ∀ n : ℕ, 1 < arithmeticDerivative n → n ≤ arithmeticDerivative n ^ 2)
    {m : ℕ} (hm : 1 < m) (deep : ∀ k : ℕ, ∃ x : ℕ, arithmeticDerivative^[k] x = m) :
    ∃ y : ℕ, arithmeticDerivative y = m ∧ 1 < y ∧
      ∀ k : ℕ, ∃ x : ℕ, arithmeticDerivative^[k] x = y := by
  classical
  choose x hx using fun k : ℕ => deep (k + 1)
  have hchild (k : ℕ) : arithmeticDerivative (arithmeticDerivative^[k] (x k)) = m := by
    simpa only [iterate_succ_apply'] using hx k
  let g (k : ℕ) : Fin (m ^ 2 + 1) :=
    ⟨arithmeticDerivative^[k] (x k), by
      have h := bound (arithmeticDerivative^[k] (x k)) (by rw [hchild k]; exact hm)
      rw [hchild k] at h
      exact Nat.lt_succ_of_le h⟩
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber g
  have hy' := Set.infinite_coe_iff.mp hy
  have reaches (k : ℕ) (hk : k ∈ g ⁻¹' {y}) : arithmeticDerivative^[k] (x k) = y.val :=
    congrArg Fin.val (show g k = y from hk)
  obtain ⟨k, hk, _⟩ := hy'.exists_gt 0
  have hparent : arithmeticDerivative y.val = m := by rw [← reaches k hk, hchild k]
  refine ⟨y.val, hparent, ?_, fun t => ?_⟩
  · by_contra! hy_le
    rw [derivative_zero_of_le_one hy_le] at hparent
    omega
  · obtain ⟨j, hj, ht⟩ := hy'.exists_gt t
    refine ⟨arithmeticDerivative^[j - t] (x j), ?_⟩
    rw [← iterate_add_apply, Nat.add_sub_of_le ht.le]
    exact reaches j hj

/-- The root 7 has a preimage at every finite depth. -/
def H1 : Prop :=
  ∀ depth : ℕ, ∃ n : ℕ, arithmeticDerivative^[depth] n = 7

/-- Each preimage of a value above 1 lies below the square of that value. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < arithmeticDerivative n → n ≤ arithmeticDerivative n ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a327977.main := by
  classical
  intro hroot hbound
  let S := {m : ℕ // 1 < m ∧ ∀ k : ℕ, ∃ x : ℕ, arithmeticDerivative^[k] x = m}
  have hnext (m : S) : ∃ n : S, arithmeticDerivative n.val = m.val := by
    obtain ⟨n, hn, hpos, hdeep⟩ := has_deep_child hbound m.property.1 m.property.2
    exact ⟨⟨n, hpos, hdeep⟩, hn⟩
  choose next hstep using hnext
  let a : ℕ → S := Nat.rec ⟨7, by decide, hroot⟩ (fun _ m => next m)
  let f (i : ℕ) : ℕ := (a i).val
  have hf0 : f 0 = 7 := rfl
  have hfstep (i : ℕ) : arithmeticDerivative (f (i + 1)) = f i := hstep (a i)
  have htrace (i k : ℕ) : arithmeticDerivative^[k] (f (i + k)) = f i := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply, Nat.add_succ, hfstep, ih]
  have hinj : Injective f := by
    apply Injective.of_lt_imp_ne
    intro i j hij heq
    have hji : j - i + i = j := by omega
    have hrepeated := congrArg (arithmeticDerivative^[i]) heq
    have hleft : arithmeticDerivative^[i] (f i) = 7 := by simpa only [zero_add, hf0] using htrace 0 i
    rw [hleft, ← hji, htrace] at hrepeated
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j - i ≠ 0)
    have hk' : j - i = k + 1 := hk
    have hvalue : f k = 1 := by rw [← hfstep k, ← hk', ← hrepeated, derivative_seven]
    have hpos : 1 < f k := (a k).property.1
    omega
  have hpath : Nonempty InfinitePath := ⟨⟨f, hf0, hinj, hfstep⟩⟩
  exact bot_lt_iff_ne_bot.mpr (@Cardinal.mk_ne_zero InfinitePath hpath)

end OMA.R_oeis_a327977_R1
