import OMAStatements.S_mo_364413

/-- Compute a residue by repeated squaring so the certificate only handles small integers. -/
private def modularPower (r m : ℕ) (k : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
    (fun b _ a => (a * a * (if b then r else 1)) % m) k

private theorem modularPower_correct (r m k : ℕ) :
    modularPower r m k ≡ r ^ k [MOD m] := by
  induction k using Nat.binaryRec with
  | zero => simpa [modularPower] using Nat.mod_modEq 1 m
  | bit b k ih =>
    unfold modularPower
    rw [Nat.binaryRec_eq b k (Or.inl (by simp))]
    have hb : (if b then r else 1) = r ^ b.toNat := by cases b <;> simp
    rw [hb, Nat.bit_val, pow_add, two_mul, pow_add]
    exact (Nat.mod_modEq _ _).trans ((ih.mul ih).mul Nat.ModEq.rfl)

private theorem prime_mem_of_dvd_prod {p : ℕ} (hp : p.Prime) (l : List ℕ)
    (hl : ∀ q ∈ l, q.Prime) : p ∣ l.prod → p ∈ l := by
  induction l with
  | nil => simp [hp.not_dvd_one]
  | cons a l ih =>
    rw [List.prod_cons, hp.dvd_mul, List.mem_cons]
    intro hd
    rcases hd with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (hl a (by simp))).mp h)
    · exact Or.inr (ih (fun q hq => hl q (by simp [hq])) h)

/-- A factorization of the proposed order gives all the prime-divisor tests for minimality. -/
private theorem leastExponent (r m k : ℕ) (l : List ℕ) (hl : l.prod = k)
    (hlp : l.all (fun p => decide p.Prime) = true) (hk : 0 < k)
    (hpow : modularPower r m k = 1 % m)
    (hprime : l.all (fun p => decide (modularPower r m (k / p) ≠ 1 % m)) = true) :
    IsLeast {j : ℕ | 0 < j ∧ r ^ j ≡ 1 [MOD m]} k := by
  have modEq (j : ℕ) : (r : ZMod m) ^ j = 1 ↔ r ^ j ≡ 1 [MOD m] := by
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
  have hpwk : r ^ k ≡ 1 [MOD m] := by
    have he := (modularPower_correct r m k).symm
    rw [hpow] at he
    exact he.trans (Nat.mod_modEq _ _)
  have ho : orderOf (r : ZMod m) = k := by
    apply orderOf_eq_of_pow_and_pow_div_prime hk ((modEq k).2 hpwk)
    intro p hp hdiv h
    have hmem := prime_mem_of_dvd_prod hp l
      (fun q hq => of_decide_eq_true (List.all_eq_true.mp hlp q hq)) (hl.symm ▸ hdiv)
    have hne := of_decide_eq_true (List.all_eq_true.mp hprime p hmem)
    have he := (modularPower_correct r m (k / p)).trans ((modEq _).1 h)
    have hm : modularPower r m (k / p) % m = modularPower r m (k / p) := by
      induction (k / p) using Nat.binaryRec with
      | zero => simp [modularPower]
      | bit b t ih =>
        unfold modularPower
        rw [Nat.binaryRec_eq b t (Or.inl (by simp))]
        exact Nat.mod_mod _ _
    exact hne (hm.symm.trans he)
  refine ⟨⟨hk, hpwk⟩, ?_⟩
  intro j hj
  rw [← ho]
  exact orderOf_le_of_pow_eq_one hj.1 ((modEq j).2 hj.2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_364413.main := by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨by decide, by decide, ?_, ?_⟩
    · intro p hlo hhi
      interval_cases p <;> decide
  · exact leastExponent _ _ _ [] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact leastExponent _ _ _ [2] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact leastExponent _ _ _ [2, 2] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact leastExponent _ _ _ [2, 3] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact leastExponent _ _ _ [2, 2, 5] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact leastExponent _ _ _ [2, 2, 3, 5] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact leastExponent _ _ _ [2, 2, 2, 3, 5] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact leastExponent _ _ _ [2, 2, 2, 2, 3, 3] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact leastExponent _ _ _ [2, 2, 2, 2, 3, 3, 5, 11] (by decide) (by decide) (by decide) (by decide) (by decide)
