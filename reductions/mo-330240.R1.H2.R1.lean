import OMAReductions.R_mo_330240_R1

-- Credit: @para1lel

namespace OMA.R_mo_330240_R1_H2_R1

open Polynomial OMA.S_mo_330240

private lemma two_zero : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2

private lemma recurrence (n : ℕ) :
    A (n + 4) = X ^ 4 * A n + X ^ 2 * A (n + 1) + X * A (n + 2) := rfl

private lemma leap (n : ℕ) : A (n + 8) = X ^ 8 * A n + X ^ 4 * A (n + 2) + X ^ 2 * A (n + 4) := by
  calc
    A (n + 8) = X ^ 4 * A (n + 4) + X ^ 2 * A (n + 5) + X * A (n + 6) := recurrence (n + 4)
    _ = _ := by
      conv_lhs => rw [recurrence n, recurrence (n + 1), recurrence (n + 2)]
      ring_nf
      simp [two_zero]

private lemma companion_recurrence (n : ℕ) :
    A (n + 4 + 1) + X * A (n + 4) =
      X ^ 4 * (A (n + 1) + X * A n) + X ^ 2 * (A (n + 1 + 1) + X * A (n + 1)) +
        X * (A (n + 2 + 1) + X * A (n + 2)) := by
  rw [show n + 4 + 1 = (n + 1) + 4 by omega, recurrence (n + 1), recurrence n]
  ring

private lemma decimate (offset : ℕ) (f : ℕ → (ZMod 2)[X])
    (hf : ∀ n, f (n + 4) = X ^ 8 * f n + X ^ 4 * f (n + 1) + X ^ 2 * f (n + 2))
    (hbase : ∀ n < 4, A (2 * n + offset) = f n) (n : ℕ) : A (2 * n + offset) = f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 4
    · exact hbase n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have h := leap (2 * m + offset)
    rw [show 2 * m + offset + 2 = 2 * (m + 1) + offset by omega,
      show 2 * m + offset + 4 = 2 * (m + 2) + offset by omega,
      show 2 * m + offset + 8 = 2 * (m + 4) + offset by omega,
      ih m (by omega), ih (m + 1) (by omega), ih (m + 2) (by omega), ← hf m] at h
    exact h

private lemma even_decimation (n : ℕ) :
    A (2 * n) = (A (n + 1) + X * A n) ^ 2 + X * A n ^ 2 := by
  simpa only [Nat.add_zero] using decimate 0 (fun i => (A (i + 1) + X * A i) ^ 2 + X * A i ^ 2)
    (fun i => by
      rw [companion_recurrence, recurrence]
      simp only [add_pow_char, mul_pow]
      ring)
    (fun i hi => by
      interval_cases i <;> norm_num [A] <;> ring_nf <;> grind only [two_zero]) n

private lemma odd_decimation (n : ℕ) : A (2 * n + 1) = X * (A (n + 1) + X * A n) ^ 2 := by
  apply decimate 1 (fun i => X * (A (i + 1) + X * A i) ^ 2) _ _ n
  · intro i
    rw [companion_recurrence]
    simp only [add_pow_char, mul_pow]
    ring
  · intro i hi
    interval_cases i <;> norm_num [A] <;> ring_nf <;> grind only [two_zero]

private lemma map_companion_span (F : (ZMod 2)[X] →ₗ[ZMod 2] (ZMod 2)[X])
    (hF : ∀ n, F (A (n + 1) + X * A n) ∈ Submodule.span (ZMod 2) (Set.range A))
    {q : (ZMod 2)[X]}
    (hq : q ∈ Submodule.span (ZMod 2) (Set.range (fun n => A (n + 1) + X * A n))) :
    F q ∈ Submodule.span (ZMod 2) (Set.range A) := by
  apply (Submodule.span_le.mpr ?_ : _ ≤ (Submodule.span (ZMod 2) (Set.range A)).comap F) hq
  rintro _ ⟨n, rfl⟩
  exact hF n

/-- The companion sequence spans each generator of the original sequence. -/
def H1 : Prop := ∀ n : ℕ,
  A n ∈ Submodule.span (ZMod 2) (Set.range (fun i => A (i + 1) + X * A i))

/-- The companion sequence interpolates the odd monomials. -/
def H2 : Prop := ∀ j : ℕ,
  (X : (ZMod 2)[X]) ^ (2 * j + 1) ∈
    Submodule.span (ZMod 2) (Set.range (fun i => A (i + 1) + X * A i))

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → OMA.R_mo_330240_R1.H2 := by
  intro hOriginal hOdd j
  let sq : (ZMod 2)[X] →ₗ[ZMod 2] (ZMod 2)[X] :=
    { toFun := fun p => p ^ 2
      map_add' := fun p q => add_pow_char p q 2
      map_smul' := by
        intro a p
        have ha : a = 0 ∨ a = 1 := by revert a; decide
        rcases ha with rfl | rfl <;> simp }
  let oddSq : (ZMod 2)[X] →ₗ[ZMod 2] (ZMod 2)[X] := (LinearMap.mulLeft (ZMod 2) X).comp sq
  have ho (i : ℕ) :
      oddSq (A (i + 1) + X * A i) ∈ Submodule.span (ZMod 2) (Set.range A) := by
    change X * (A (i + 1) + X * A i) ^ 2 ∈ _
    rw [← odd_decimation]
    exact Submodule.subset_span (Set.mem_range_self _)
  have hs (i : ℕ) :
      sq (A (i + 1) + X * A i) ∈ Submodule.span (ZMod 2) (Set.range A) := by
    have hmem := map_companion_span oddSq ho (hOriginal i)
    change X * A i ^ 2 ∈ _ at hmem
    change (A (i + 1) + X * A i) ^ 2 ∈ _
    have he : A (2 * i) - X * A i ^ 2 = (A (i + 1) + X * A i) ^ 2 := by
      rw [even_decimation, add_sub_cancel_right]
    rw [← he]
    exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self _)) hmem
  have h := map_companion_span sq hs (hOdd j)
  change ((X : (ZMod 2)[X]) ^ (2 * j + 1)) ^ 2 ∈ _ at h
  simpa only [← pow_mul, show (2 * j + 1) * 2 = 4 * j + 2 by omega] using h

end OMA.R_mo_330240_R1_H2_R1
