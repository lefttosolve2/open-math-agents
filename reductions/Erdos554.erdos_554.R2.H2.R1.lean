import OMAReductions.R_Erdos554_erdos_554_R2

-- Credit: @billylubanski

/-!
# A variable block criterion for odd-cycle Ramsey separation

Write T(k) = R_k(K₃) − 1 for the largest triangle-free order and C(k) = R_k(C_{2n+1}).
A single split k = d + j with 2 C(k) ≤ T(d) C(j) earns a factor of two by the
lexicographic product. It suffices that the residual palette j can be required
to exceed any fixed threshold as k grows. There is no fixed block size, rate
of growth of j, or exponential upper bound on C in this criterion.
-/

namespace OMA.R_Erdos554_erdos_554_R2_H2_R1
open SimpleGraph

/-- A one-step comparison of cycle Ramsey numbers. The block may vary with k. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ L : ℕ, ∃ K : ℕ, ∀ k ≥ K, ∃ d j : ℕ,
    1 ≤ d ∧ L ≤ j ∧ d + j = k ∧
    2 * multicolourGraphRamsey k (cycleGraph (2*n+1)) ≤
      (multicolourGraphRamsey d (completeGraph (Fin 3)) - 1) *
        multicolourGraphRamsey j (cycleGraph (2*n+1))

/-- Supermultiplicativity of the largest triangle-free order. -/
def H2 : Prop :=
  ∀ d j : ℕ, 1 ≤ d → 1 ≤ j →
    2 ≤ multicolourGraphRamsey d (completeGraph (Fin 3)) ∧
    (multicolourGraphRamsey d (completeGraph (Fin 3)) - 1) *
      (multicolourGraphRamsey j (completeGraph (Fin 3)) - 1) ≤
      multicolourGraphRamsey (d+j) (completeGraph (Fin 3)) - 1

theorem main : H1 → H2 → OMA.R_Erdos554_erdos_554_R2.H2 := by
  intro hstep hprod n hn M
  let C (k : ℕ) := multicolourGraphRamsey k (cycleGraph (2*n+1))
  let T (k : ℕ) := multicolourGraphRamsey k (completeGraph (Fin 3)) - 1
  obtain ⟨A, hA⟩ := hstep n hn 1
  let B := 1 + ∑ i ∈ Finset.range A, C i
  have hB : 0 < B := by unfold B; omega
  -- Even one application without taking the gain propagates the finite base bound.
  have base (k : ℕ) (hk : 1 ≤ k) : C k ≤ B * T k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases ha : k < A
      · have hs : C k ≤ ∑ i ∈ Finset.range A, C i :=
          Finset.single_le_sum (f := C) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr ha)
        have ht : 1 ≤ T k := Nat.le_sub_of_add_le (hprod k 1 hk le_rfl).1
        exact (show C k ≤ B by unfold B; omega).trans (Nat.le_mul_of_pos_right B ht)
      obtain ⟨d,j,hd,hj,rfl,h⟩ := hA k (by omega)
      calc
        C (d+j) ≤ 2 * C (d+j) := by omega
        _ ≤ T d * C j := h
        _ ≤ T d * (B * T j) := Nat.mul_le_mul_left _ (ih j (by omega) hj)
        _ = B * (T d * T j) := by ac_rfl
        _ ≤ B * T (d+j) := Nat.mul_le_mul_left _ (hprod d j hd hj).2
  have gain (r : ℕ) : ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, 2^r * C k ≤ B * T k := by
    induction r with
    | zero => exact ⟨1, le_rfl, fun k hk => by simpa using base k hk⟩
    | succ r ih =>
      obtain ⟨L,hL,hprev⟩ := ih
      obtain ⟨K,hK⟩ := hstep n hn L
      refine ⟨K+1, by omega, ?_⟩
      intro k hk
      obtain ⟨d,j,hd,hj,rfl,h⟩ := hK k (by omega)
      calc
        2^(r+1) * C (d+j) = 2^r * (2 * C (d+j)) := by rw [pow_succ, mul_assoc]
        _ ≤ 2^r * (T d * C j) := Nat.mul_le_mul_left _ h
        _ = T d * (2^r * C j) := by ac_rfl
        _ ≤ T d * (B * T j) := Nat.mul_le_mul_left _ (hprev j hj)
        _ = B * (T d * T j) := by ac_rfl
        _ ≤ B * T (d+j) := Nat.mul_le_mul_left _ (hprod d j hd (hL.trans hj)).2
  obtain ⟨K,hK,hbound⟩ := gain (B*M)
  refine ⟨K, ?_⟩
  intro k hk
  have hpos := (hprod k 1 (hK.trans hk) le_rfl).1
  refine ⟨by omega, ?_⟩
  have hm : M * C k ≤ T k := by
    apply le_of_mul_le_mul_left _ hB
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := B*M)).le).trans (hbound k hk)
  exact hm.trans (Nat.sub_le _ _)

end OMA.R_Erdos554_erdos_554_R2_H2_R1
