import OMAStatements.S_mo_243061
import Mathlib

abbrev HQ := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

theorem HQ_tors (y : HQ) : ∃ m : ℕ, 0 < m ∧ m • y = 0 := by
  induction y using QuotientAddGroup.induction_on with
  | H q =>
    refine ⟨q.den, q.den_pos, ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    refine ⟨q.num, ?_⟩
    rw [zsmul_eq_mul, mul_one, nsmul_eq_mul, mul_comm, Rat.mul_den_eq_num]

theorem HQ_big (m : ℕ) (hm : 0 < m) : m • (QuotientAddGroup.mk ((1 : ℚ) / (m + 1)) : HQ) ≠ 0 := by
  rw [← QuotientAddGroup.mk_nsmul, Ne, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  rintro ⟨k, hk⟩
  rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hk
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have h1 : (0 : ℚ) < k := by rw [hk]; positivity
  have h2 : (k : ℚ) < 1 := by rw [hk, mul_one_div, div_lt_one (by linarith)]; linarith
  have h1' : (0 : ℤ) < k := by exact_mod_cast h1
  have h2' : k < (1 : ℤ) := by exact_mod_cast h2
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243061.main) := by
  intro h
  let A : Rep ℤ Unit := Rep.trivial ℤ Unit HQ
  obtain ⟨inst⟩ := h Unit A
  letI := inst
  let e : ↥(groupCohomology A 0) ≃ₗ[ℤ] HQ :=
    (groupCohomology.H0IsoOfIsTrivial A).toLinearEquiv
  have tors : ∀ x : ↥(groupCohomology A 0), ∃ m : ℕ, 0 < m ∧ m • x = 0 := by
    intro x
    obtain ⟨m, hm, h0⟩ := HQ_tors (e x)
    refine ⟨m, hm, e.injective ?_⟩
    rw [map_nsmul, h0, map_zero]
  obtain ⟨m, hm, hone⟩ := tors (GradedMonoid.GOne.one (A := fun n : ℕ => ↥(groupCohomology A n)))
  let x : ↥(groupCohomology A 0) := e.symm (QuotientAddGroup.mk ((1 : ℚ) / (m + 1)))
  have hx : m • x ≠ 0 := by
    intro h0
    apply HQ_big m hm
    have := congrArg e h0
    rw [map_nsmul, map_zero] at this
    simpa [x] using this
  apply hx
  apply DirectSum.of_injective (β := fun n : ℕ => ↥(groupCohomology A n)) 0
  rw [map_nsmul, map_zero]
  have h1 : DirectSum.of (fun n : ℕ => ↥(groupCohomology A n)) 0 x =
      (1 : DirectSum ℕ (fun n : ℕ => ↥(groupCohomology A n))) *
        DirectSum.of (fun n : ℕ => ↥(groupCohomology A n)) 0 x := (one_mul _).symm
  rw [h1, ← smul_mul_assoc]
  have h2 : (m • (1 : DirectSum ℕ (fun n : ℕ => ↥(groupCohomology A n)))) = 0 := by
    have : (1 : DirectSum ℕ (fun n : ℕ => ↥(groupCohomology A n))) =
        DirectSum.of (fun n : ℕ => ↥(groupCohomology A n)) 0 (GradedMonoid.GOne.one (A := fun n : ℕ => ↥(groupCohomology A n))) := rfl
    rw [this, ← map_nsmul, hone, map_zero]
  rw [h2, zero_mul]
