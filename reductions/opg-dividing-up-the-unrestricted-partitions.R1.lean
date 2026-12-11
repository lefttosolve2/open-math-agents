import OMAStatements.S_opg_dividing_up_the_unrestricted_partitions

/-!
# Finite feasibility for Newman's signed partitions

A coefficient through degree `N` uses only the signs at positive indices `(k, m)`
with `k * m ≤ N`. Each bound is therefore a closed constraint in the compact
space of Boolean signings. To obtain a single signing, it suffices to solve one
finite benchmark and show that feasibility propagates beyond it. The propagation
step may choose a different signing at each degree.
-/

namespace OMA.R_opg_dividing_up_the_unrestricted_partitions_R1

open OMA.S_opg_dividing_up_the_unrestricted_partitions

/-- The sign coordinates that occur through degree `N`. -/
private abbrev SignIndex (N : ℕ) :=
  {i : Fin (N + 1) × Fin (N + 1) //
    0 < i.1.val ∧ 0 < i.2.val ∧ i.1.val * i.2.val ≤ N}

private def asSign (b : Bool) : ℤ := if b then -1 else 1

private def extendSigns {N : ℕ} (s : SignIndex N → Bool) (k m : ℕ) : Bool :=
  if h : k ≤ N ∧ m ≤ N ∧ 0 < k ∧ 0 < m ∧ k * m ≤ N then
    s ⟨(⟨k, Nat.lt_succ_of_le h.1⟩, ⟨m, Nat.lt_succ_of_le h.2.1⟩), h.2.2⟩
  else true

/-- All coefficients through `N` can attain absolute value at most one. -/
private def Feasible (N : ℕ) : Prop :=
  ∃ s : SignIndex N → Bool,
    ∀ n ≤ N, |signedCoeff (fun k m => asSign (extendSigns s k m)) n| ≤ 1

/-- A finite signing through degree 128. -/
def H1 : Prop := Feasible 128

/-- Every feasible cutoff from degree 128 onward has a feasible successor. -/
def H2 : Prop := ∀ N, 128 ≤ N → Feasible N → Feasible (N + 1)

private lemma part_degree_le {n : ℕ} (p : Nat.Partition n) (k : ℕ) :
    k * p.parts.count k ≤ n := by
  have hrep : Multiset.replicate (p.parts.count k) k ≤ p.parts :=
    Multiset.le_count_iff_replicate_le.mp le_rfl
  obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp hrep
  have hsum : n = k * p.parts.count k + r.sum := calc
    n = p.parts.sum := p.parts_sum.symm
    _ = k * p.parts.count k + r.sum := by
      conv_lhs => rw [hr]
      simp [Multiset.sum_add, Nat.mul_comm]
  omega

/-- Cutting off signs outside the finite index set preserves all coefficients through `N`. -/
lemma signedCoeff_restrict (s : ℕ → ℕ → Bool) {n N : ℕ} (hn : n ≤ N) :
    signedCoeff (fun k m => asSign (extendSigns (fun i : SignIndex N => s i.val.1 i.val.2) k m)) n =
      signedCoeff (fun k m => asSign (s k m)) n := by
  unfold signedCoeff
  refine Finset.sum_congr rfl fun p _ => Finset.prod_congr rfl fun k hk => ?_
  have hkp : k ∈ p.parts := Multiset.mem_toFinset.mp hk
  have hkpos := p.parts_pos hkp
  have hmpos := Multiset.count_pos.mpr hkp
  have hdegree := (part_degree_le p k).trans hn
  have hkN := (p.le_of_mem_parts hkp).trans hn
  have hmN := (Nat.le_mul_of_pos_left _ hkpos).trans hdegree
  simp [extendSigns, hkN, hmN, hkpos, hmpos, hdegree]

private def feasibleThrough (N : ℕ) : Set (ℕ → ℕ → Bool) :=
  {s | ∀ n ≤ N, |signedCoeff (fun k m => asSign (s k m)) n| ≤ 1}

private lemma feasible_iff_nonempty (N : ℕ) : Feasible N ↔ (feasibleThrough N).Nonempty := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨extendSigns s, hs⟩
  · rintro ⟨s, hs⟩
    refine ⟨fun i => s i.val.1 i.val.2, fun n hn => ?_⟩
    rw [signedCoeff_restrict s hn]
    exact hs n hn

private lemma signedCoeff_continuous (n : ℕ) :
    Continuous (fun s : ℕ → ℕ → Bool => signedCoeff (fun k m => asSign (s k m)) n) := by
  unfold signedCoeff
  refine continuous_finsetSum _ fun p _ => continuous_finsetProd _ fun k _ => ?_
  have hrow : Continuous (fun s : ℕ → ℕ → Bool => s k) := continuous_apply k
  have hbit : Continuous (fun row : ℕ → Bool => row (p.parts.count k)) := continuous_apply _
  exact (continuous_of_discreteTopology (f := asSign)).comp (hbit.comp hrow)

private lemma feasibleThrough_closed (N : ℕ) : IsClosed (feasibleThrough N) := by
  have heq : feasibleThrough N =
      ⋂ n, ⋂ (_ : n ≤ N),
        (fun s : ℕ → ℕ → Bool => signedCoeff (fun k m => asSign (s k m)) n) ⁻¹' {z | |z| ≤ 1} := by
    ext s
    simp [feasibleThrough]
  rw [heq]
  exact isClosed_iInter fun n => isClosed_iInter fun _ =>
    (isClosed_discrete _).preimage (signedCoeff_continuous n)

/-- Feasible finite signings at every cutoff have a common infinite realization. -/
lemma signing_of_finite_feasibility (hf : ∀ N, Feasible N) :
    type_of% @OMA.S_opg_dividing_up_the_unrestricted_partitions.main := by
  obtain ⟨s, hs⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    feasibleThrough
    (fun N _ h n hn => h n (hn.trans (Nat.le_succ N)))
    (fun N => (feasible_iff_nonempty N).mp (hf N))
    ((feasibleThrough_closed 0).isCompact)
    feasibleThrough_closed
  refine ⟨fun k m => asSign (s k m), fun k m => ?_, fun n => ?_⟩
  · change asSign (s k m) = 1 ∨ asSign (s k m) = -1
    cases h : s k m <;> simp [asSign, h]
  · exact Set.mem_iInter.mp hs n n le_rfl

theorem main : H1 → H2 → type_of% @OMA.S_opg_dividing_up_the_unrestricted_partitions.main := by
  intro hbase hstep
  have hlarge (d : ℕ) : Feasible (128 + d) := by
    induction d with
    | zero => exact hbase
    | succ d ih => exact hstep (128 + d) (by omega) ih
  apply signing_of_finite_feasibility
  intro N
  by_cases hN : 128 ≤ N
  · simpa [Nat.add_sub_of_le hN] using hlarge (N - 128)
  · obtain ⟨s, hs⟩ := (feasible_iff_nonempty 128).mp hbase
    exact (feasible_iff_nonempty N).mpr ⟨s, fun n hn => hs n (by omega)⟩

end OMA.R_opg_dividing_up_the_unrestricted_partitions_R1
