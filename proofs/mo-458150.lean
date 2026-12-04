import OMAStatements.S_mo_458150

namespace OMA.X_mo_458150

private theorem power_le_of_topology_eq {A : Type*} [CommRing A] {I J : Ideal A}
    (h : I.adicTopology = J.adicTopology) : ∃ k : ℕ, I ^ k ≤ J := by
  have hJ : (J : Set A) ∈ @nhds A J.adicTopology 0 :=
    J.hasBasis_nhds_zero_adic.mem_iff.mpr ⟨1, trivial, by rw [pow_one]⟩
  rw [← h] at hJ
  obtain ⟨k, _, hk⟩ := I.hasBasis_nhds_zero_adic.mem_iff.mp hJ
  exact ⟨k, hk⟩

open PowerSeries

private theorem p_pow_notMem_X (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ((p : PowerSeries ℤ_[p]) ^ k) ∉ Ideal.span {(X : PowerSeries ℤ_[p])} := by
  intro h
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp h
  have hh := congrArg constantCoeff hu
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact (pow_ne_zero k hp) (by simpa using hh)

private theorem X_pow_notMem_p (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ((X : PowerSeries ℤ_[p]) ^ k) ∉ Ideal.span {(p : PowerSeries ℤ_[p])} := by
  intro h
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp h
  have hC : (p : PowerSeries ℤ_[p]) = C (p : ℤ_[p]) := by simp
  rw [hC] at hu
  have hh : (p : ℤ_[p]) * coeff k u = 1 := by
    simpa only [coeff_X_pow_self, coeff_C_mul] using (congrArg (coeff k) hu).symm
  exact PadicInt.p_nonunit (isUnit_of_dvd_one ⟨coeff k u, hh.symm⟩)

end OMA.X_mo_458150

open OMA.X_mo_458150

theorem OMA.solution : type_of% @OMA.S_mo_458150.main := by
  intro p hp
  let P : Ideal (PowerSeries ℤ_[p]) := Ideal.span {(p : PowerSeries ℤ_[p])}
  let T : Ideal (PowerSeries ℤ_[p]) := Ideal.span {(PowerSeries.X : PowerSeries ℤ_[p])}
  let M : Ideal (PowerSeries ℤ_[p]) := Ideal.span {(p : PowerSeries ℤ_[p]), PowerSeries.X}
  change P.adicTopology ≠ T.adicTopology ∧ P.adicTopology ≠ M.adicTopology ∧
    T.adicTopology ≠ M.adicTopology
  have hpP : (p : PowerSeries ℤ_[p]) ∈ P := Ideal.subset_span (by simp)
  have hpM : (p : PowerSeries ℤ_[p]) ∈ M := Ideal.subset_span (by simp)
  have hXM : (PowerSeries.X : PowerSeries ℤ_[p]) ∈ M := Ideal.subset_span (by simp)
  refine ⟨?_, ?_, ?_⟩
  · intro he
    obtain ⟨k, hk⟩ := power_le_of_topology_eq he
    exact p_pow_notMem_X p k (hk (Ideal.pow_mem_pow hpP k))
  · intro he
    obtain ⟨k, hk⟩ := power_le_of_topology_eq he.symm
    exact X_pow_notMem_p p k (hk (Ideal.pow_mem_pow hXM k))
  · intro he
    obtain ⟨k, hk⟩ := power_le_of_topology_eq he.symm
    exact p_pow_notMem_X p k (hk (Ideal.pow_mem_pow hpM k))
