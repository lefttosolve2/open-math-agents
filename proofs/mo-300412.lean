import OMAStatements.S_mo_300412

open QuadraticAlgebra

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300412.main) := by
  intro h
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Adjoin a square root of 2 in a free quadratic algebra.
  let R := ℤ_[2]
  let A := QuadraticAlgebra R 2 0
  let x : A := omega
  have hx : x * x = (2 : A) := by
    change x * x = ((2 : ℕ) : A)
    dsimp only [x]
    rw [omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]
    exact map_natCast (algebraMap R A) 2
  let red : R →+* ZMod 2 := PadicInt.toZMod
  have htwo : red 2 = 0 := by
    change red ((2 : ℕ) : R) = 0
    rw [map_natCast]
    exact ZMod.natCast_self 2
  let res : A →+* ZMod 2 :=
    { toFun := fun z => red z.re
      map_zero' := by simp
      map_one' := by simp
      map_add' := fun z w => red.map_add z.re w.re
      map_mul' := fun z w => by
        change red (z.re * w.re + 2 * z.im * w.im) = red z.re * red w.re
        simp [htwo] }
  let J : Ideal A := Ideal.span {(2 : A)}
  let π := Ideal.Quotient.mk J
  let B : Ideal (A ⧸ J) := Ideal.span {π x}
  have hJ : ∀ y ∈ J, res y = 0 := by
    intro y hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hy
    have hr : res (2 : A) = 0 := htwo
    rw [← hz, map_mul, hr, mul_zero]
  let resbar : A ⧸ J →+* ZMod 2 := Ideal.Quotient.lift J res hJ
  have hB : B ≠ ⊤ := by
    intro hb
    have hle : B ≤ RingHom.ker resbar := Ideal.span_le.mpr (by
      simp [Set.singleton_subset_iff, RingHom.mem_ker, resbar, π, res, x])
    have hone : (1 : A ⧸ J) ∈ B := by simp [hb]
    have hker := hle hone
    simp [RingHom.mem_ker] at hker
  obtain ⟨I, hI, hnot⟩ := h 2 A B hB
  have hm : π x ∈ Ideal.map π I := hI ▸ Ideal.mem_span_singleton_self _
  obtain ⟨y, hy, hxy⟩ :=
    (Ideal.mem_map_iff_of_surjective π (Ideal.Quotient.mk_surjective (I := J))).mp hm
  have hd : y - x ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (by
    rw [map_sub, hxy, sub_self])
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hd
  -- A lift of the class of x differs from x by a multiple of x².
  have hyfactor : y = x * (1 + x * c) := by
    rw [← sub_add_cancel y x, ← hc, ← hx]
    ring
  have hn : red ((1 + x * c : A).norm) = 1 := by
    obtain ⟨r, s⟩ := c
    dsimp only [x]
    rw [omega_mul_mk, norm_def]
    simp [htwo]
    change red (1 + 2 * s) = 1
    simp [htwo]
  have hu : IsUnit (1 + x * c) := by
    apply isUnit_iff_norm_isUnit.mpr
    apply IsLocalRing.notMem_maximalIdeal.mp
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker]
    change red _ ≠ 0
    rw [hn]
    exact one_ne_zero
  have hxm : x ∈ I := by
    rcases hu with ⟨u, hu⟩
    have he : (↑u⁻¹ : A) * y = x := by
      rw [hyfactor, ← hu, ← mul_assoc, mul_comm (↑u⁻¹ : A) x, mul_assoc,
        Units.inv_mul, mul_one]
    exact he ▸ I.mul_mem_left (↑u⁻¹ : A) hy
  apply hnot
  change (2 : A) ∈ I
  rw [← hx]
  exact I.mul_mem_left x hxm
