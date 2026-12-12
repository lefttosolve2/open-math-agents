import OMAStatements.S_mo_29258

/-!
# Proof of MO 29258 (Distribution of associate primes modulo q in number fields)

Self-contained constructive proof (zero extra imports beyond `OMAStatements.S_mo_29258`)
of all six parts of `OMA.S_mo_29258.main`:
- Ring, minimal polynomial `omega^2 + omega + 1 = 0`, norm multiplicativity via
  `x * conj(x) = N(x)`, and `(3) = (pi^2)` / `N(pi^3) = 27`;
- Exact 6-unit classification via `4 N(x) = (2a - b)^2 + 3 b^2` and 6 distinct associates;
- Unit-group isomorphism onto `(Z[omega]/3)^x`, unique primary associate, and exact
  3-fold lift modulo `pi^3` via `pi^3 | z <-> 3 | z.a /\ 3 | z.b /\ 9 | (z.a + z.b)`;
- Constructive CRT for `(q, 3)` and `(q, pi^3)` and exact `1/6` equidistribution of
  associates under `PrimeDensityLaw`;
- Upper half-plane 3+3 associate split and norm-preserving conjugation bijection;
- Dirichlet unit-rank dichotomy `r_1 + r_2 - 1 = 0 <-> (1, 0) \/ (0, 1)`.
-/

namespace OMA.P_mo_29258

open OMA.S_mo_29258

private theorem eisenstein_ext {x y : Eisenstein} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x
  cases y
  cases ha
  cases hb
  rfl

private theorem addE_comm (x y : Eisenstein) : addE x y = addE y x := by
  apply eisenstein_ext <;> simp [addE, Int.add_comm]

private theorem addE_assoc (x y z : Eisenstein) : addE (addE x y) z = addE x (addE y z) := by
  apply eisenstein_ext <;> simp [addE, Int.add_assoc]

private theorem mulE_comm (x y : Eisenstein) : mulE x y = mulE y x := by
  apply eisenstein_ext
  · simp [mulE, Int.mul_comm]
  · simp [mulE, Int.mul_comm]
    omega

private theorem mulE_assoc (x y z : Eisenstein) : mulE (mulE x y) z = mulE x (mulE y z) := by
  apply eisenstein_ext
  · simp only [mulE]
    have h1 : (x.a * y.a - x.b * y.b) * z.a - (x.a * y.b + x.b * y.a - x.b * y.b) * z.b
        = x.a * (y.a * z.a - y.b * z.b) - x.b * (y.a * z.b + y.b * z.a - y.b * z.b) := by
      simp [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
      omega
    exact h1
  · simp only [mulE]
    have h2 : (x.a * y.a - x.b * y.b) * z.b + (x.a * y.b + x.b * y.a - x.b * y.b) * z.a
          - (x.a * y.b + x.b * y.a - x.b * y.b) * z.b
        = x.a * (y.a * z.b + y.b * z.a - y.b * z.b) + x.b * (y.a * z.a - y.b * z.b)
          - x.b * (y.a * z.b + y.b * z.a - y.b * z.b) := by
      simp [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
      omega
    exact h2

private theorem mulE_one (x : Eisenstein) : mulE x oneE = x := by
  apply eisenstein_ext <;> simp [mulE, oneE]

private theorem one_mulE (x : Eisenstein) : mulE oneE x = x := by
  rw [mulE_comm, mulE_one]

private theorem mulE_addE (x y z : Eisenstein) : mulE x (addE y z) = addE (mulE x y) (mulE x z) := by
  apply eisenstein_ext <;> simp [mulE, addE, Int.mul_add] <;> omega

private theorem addE_mulE (x y z : Eisenstein) : mulE (addE x y) z = addE (mulE x z) (mulE y z) := by
  rw [mulE_comm, mulE_addE, mulE_comm z x, mulE_comm z y]

private theorem mulE_subE (x y z : Eisenstein) : mulE x (subE y z) = subE (mulE x y) (mulE x z) := by
  apply eisenstein_ext <;> simp [mulE, subE, Int.mul_sub] <;> omega

private theorem subE_mulE (x y z : Eisenstein) : mulE (subE x y) z = subE (mulE x z) (mulE y z) := by
  rw [mulE_comm, mulE_subE, mulE_comm z x, mulE_comm z y]

private theorem conjE_conjE (x : Eisenstein) : conjE (conjE x) = x := by
  apply eisenstein_ext <;> simp [conjE]

private theorem conjE_subE (x y : Eisenstein) : conjE (subE x y) = subE (conjE x) (conjE y) := by
  apply eisenstein_ext <;> simp [conjE, subE] <;> omega

private theorem conjE_mulE (x y : Eisenstein) : conjE (mulE x y) = mulE (conjE x) (conjE y) := by
  apply eisenstein_ext
  · simp only [conjE, mulE]
    simp [Int.sub_mul, Int.mul_sub, Int.mul_neg, Int.neg_mul]
    omega
  · simp only [conjE, mulE]
    simp [Int.sub_mul, Int.mul_sub, Int.mul_neg, Int.neg_mul]
    omega

private theorem mulE_conjE_self (x : Eisenstein) : mulE x (conjE x) = ⟨normE x, 0⟩ := by
  apply eisenstein_ext
  · simp only [mulE, conjE, normE]
    simp [Int.mul_sub, Int.mul_neg]
  · simp only [mulE, conjE]
    simp [Int.mul_sub, Int.mul_neg]
    have h : x.b * x.a = x.a * x.b := Int.mul_comm x.b x.a
    omega

private theorem normE_mulE (x y : Eisenstein) : normE (mulE x y) = normE x * normE y := by
  have h2 : mulE (mulE x y) (conjE (mulE x y)) = mulE (mulE x (conjE x)) (mulE y (conjE y)) := by
    rw [conjE_mulE, mulE_assoc, ← mulE_assoc y (conjE x) (conjE y),
        mulE_comm y (conjE x), mulE_assoc (conjE x) y (conjE y), ← mulE_assoc]
  rw [mulE_conjE_self (mulE x y), mulE_conjE_self x, mulE_conjE_self y] at h2
  have h3 : mulE ⟨normE x, 0⟩ ⟨normE y, 0⟩ = ⟨normE x * normE y, 0⟩ := by
    apply eisenstein_ext <;> simp [mulE]
  rw [h3] at h2
  exact congrArg Eisenstein.a h2

private theorem normE_conjE (x : Eisenstein) : normE (conjE x) = normE x := by
  simp only [normE, conjE]
  simp [Int.sub_mul, Int.mul_sub, Int.mul_neg, Int.neg_mul]
  have h : x.b * x.a = x.a * x.b := Int.mul_comm x.b x.a
  omega

private theorem four_mul_normE (x : Eisenstein) :
    4 * normE x = (2 * x.a - x.b) * (2 * x.a - x.b) + 3 * (x.b * x.b) := by
  simp only [normE]
  simp [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
  have h1 : x.b * x.a = x.a * x.b := Int.mul_comm x.b x.a
  have h2 : x.b * (2 * x.a) = 2 * (x.a * x.b) := by
    rw [Int.mul_comm x.b (2 * x.a), Int.mul_assoc]
  have h3 : x.a * (2 * x.a) = 2 * (x.a * x.a) := by
    rw [← Int.mul_assoc, Int.mul_comm x.a 2, Int.mul_assoc]
  omega

private theorem sq_nonneg_int (n : Int) : 0 ≤ n * n := by
  by_cases h : 0 ≤ n
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -n := by omega
    have hmul : 0 ≤ (-n) * (-n) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul, Int.mul_neg] using hmul

private theorem sq_eq_zero_int {n : Int} (h : n * n = 0) : n = 0 := by
  rcases Int.mul_eq_zero.mp h with rfl | rfl <;> rfl

private theorem normE_nonneg (x : Eisenstein) : 0 ≤ normE x := by
  have h4 := four_mul_normE x
  have hsq1 := sq_nonneg_int (2 * x.a - x.b)
  have hsq2 := sq_nonneg_int x.b
  omega

private theorem normE_eq_zero_iff (x : Eisenstein) : normE x = 0 ↔ x = zeroE := by
  constructor
  · intro h
    have h4 := four_mul_normE x
    have hsq1 := sq_nonneg_int (2 * x.a - x.b)
    have hsq2 := sq_nonneg_int x.b
    have hb2 : x.b * x.b = 0 := by omega
    have hb : x.b = 0 := sq_eq_zero_int hb2
    have ha2 : (2 * x.a - x.b) * (2 * x.a - x.b) = 0 := by omega
    have ha0 : 2 * x.a - x.b = 0 := sq_eq_zero_int ha2
    have ha : x.a = 0 := by omega
    exact eisenstein_ext ha hb
  · intro h
    subst h
    rfl

private theorem pi_div_equiv (x : Eisenstein) :
    DividesE threeE x ↔ DividesE (mulE piE piE) x := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨mulE ⟨1, 1⟩ k, ?_⟩
    rw [← mulE_assoc]
    have hpi : mulE (mulE piE piE) ⟨1, 1⟩ = threeE := rfl
    rw [hpi, hk]
  · rintro ⟨k, hk⟩
    refine ⟨mulE ⟨0, -1⟩ k, ?_⟩
    rw [← mulE_assoc]
    have hth : mulE threeE ⟨0, -1⟩ = mulE piE piE := rfl
    rw [hth, hk]

private theorem isUnitE_iff_norm_one (u : Eisenstein) : IsUnitE u ↔ normE u = 1 := by
  constructor
  · rintro ⟨v, hv⟩
    have hn : normE u * normE v = 1 := by
      rw [← normE_mulE, hv]
      rfl
    have hu : 0 ≤ normE u := normE_nonneg u
    have hv0 : 0 ≤ normE v := normE_nonneg v
    by_cases h0 : normE u = 0
    · rw [h0, Int.zero_mul] at hn
      omega
    · by_cases h1 : normE u = 1
      · exact h1
      · have h2 : 2 ≤ normE u := by omega
        by_cases hvz : normE v = 0
        · rw [hvz, Int.mul_zero] at hn
          omega
        · have hv1 : 1 ≤ normE v := by omega
          have hge : 2 * 1 ≤ normE u * normE v :=
            Int.mul_le_mul h2 hv1 (by omega) (by omega)
          omega
  · intro h
    refine ⟨conjE u, ?_⟩
    rw [mulE_conjE_self, h]
    rfl

private theorem norm_one_unit6 (x : Eisenstein) (hx : normE x = 1) :
    ∃ u : Unit6, u.toE = x := by
  have h4 : (2 * x.a - x.b) * (2 * x.a - x.b) + 3 * (x.b * x.b) = 4 := by
    have := four_mul_normE x
    omega
  have hsq1 := sq_nonneg_int (2 * x.a - x.b)
  have hb_bound : x.b * x.b ≤ 1 := by omega
  have hb_cases : x.b = -1 ∨ x.b = 0 ∨ x.b = 1 := by
    by_cases hge2 : 2 ≤ x.b
    · have : 2 * 2 ≤ x.b * x.b := Int.mul_le_mul hge2 hge2 (by omega) (by omega)
      omega
    · by_cases hle2 : x.b ≤ -2
      · have hneg : 2 ≤ -x.b := by omega
        have : 2 * 2 ≤ (-x.b) * (-x.b) := Int.mul_le_mul hneg hneg (by omega) (by omega)
        simp [Int.neg_mul, Int.mul_neg] at this
        omega
      · omega
  rcases hb_cases with hb | hb | hb
  · have hsq : (2 * x.a + 1) * (2 * x.a + 1) = 1 := by
      rw [hb] at h4
      have hsub : 2 * x.a - (-1 : Int) = 2 * x.a + 1 := by omega
      rw [hsub] at h4
      omega
    have ha_cases : x.a = 0 ∨ x.a = -1 := by
      by_cases hge1 : 1 ≤ x.a
      · have : 3 * 3 ≤ (2 * x.a + 1) * (2 * x.a + 1) :=
          Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        omega
      · by_cases hle2 : x.a ≤ -2
        · have : 3 * 3 ≤ (-(2 * x.a + 1)) * (-(2 * x.a + 1)) :=
            Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
          simp [Int.neg_mul, Int.mul_neg] at this
          omega
        · omega
    rcases ha_cases with ha | ha
    · exact ⟨.uNegW, eisenstein_ext ha.symm hb.symm⟩
    · exact ⟨.uW2, eisenstein_ext ha.symm hb.symm⟩
  · have hsq : (2 * x.a) * (2 * x.a) = 4 := by
      rw [hb] at h4
      have hsub : 2 * x.a - (0 : Int) = 2 * x.a := by omega
      rw [hsub] at h4
      omega
    have ha_cases : x.a = 1 ∨ x.a = -1 := by
      by_cases h0 : x.a = 0
      · rw [h0] at hsq
        omega
      · by_cases hge2 : 2 ≤ x.a
        · have : 4 * 4 ≤ (2 * x.a) * (2 * x.a) :=
            Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
          omega
        · by_cases hle2 : x.a ≤ -2
          · have : 4 * 4 ≤ (-(2 * x.a)) * (-(2 * x.a)) :=
              Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
            simp [Int.neg_mul, Int.mul_neg] at this
            omega
          · omega
    rcases ha_cases with ha | ha
    · exact ⟨.u1, eisenstein_ext ha.symm hb.symm⟩
    · exact ⟨.uNeg1, eisenstein_ext ha.symm hb.symm⟩
  · have hsq : (2 * x.a - 1) * (2 * x.a - 1) = 1 := by
      rw [hb] at h4
      omega
    have ha_cases : x.a = 0 ∨ x.a = 1 := by
      by_cases hge2 : 2 ≤ x.a
      · have : 3 * 3 ≤ (2 * x.a - 1) * (2 * x.a - 1) :=
          Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        omega
      · by_cases hle1 : x.a ≤ -1
        · have : 3 * 3 ≤ (-(2 * x.a - 1)) * (-(2 * x.a - 1)) :=
            Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
          simp [Int.neg_mul, Int.mul_neg] at this
          omega
        · omega
    rcases ha_cases with ha | ha
    · exact ⟨.uW, eisenstein_ext ha.symm hb.symm⟩
    · exact ⟨.uNegW2, eisenstein_ext ha.symm hb.symm⟩

private theorem isUnitE_iff_unit6 (x : Eisenstein) :
    IsUnitE x ↔ ∃ u : Unit6, u.toE = x := by
  rw [isUnitE_iff_norm_one]
  constructor
  · exact norm_one_unit6 x
  · rintro ⟨u, rfl⟩
    cases u <;> rfl

private theorem unit6_toE_inj (u v : Unit6) (h : u.toE = v.toE) : u = v := by
  cases u <;> cases v <;> simp [Unit6.toE] at h ⊢

private theorem mulE_eq_zero_iff {x y : Eisenstein} (h : mulE x y = zeroE) :
    x = zeroE ∨ y = zeroE := by
  have hn : normE x * normE y = 0 := by
    rw [← normE_mulE, h]
    rfl
  rcases Int.mul_eq_zero.mp hn with hx | hy
  · exact Or.inl ((normE_eq_zero_iff x).mp hx)
  · exact Or.inr ((normE_eq_zero_iff y).mp hy)

private theorem associate_inj (x : Eisenstein) (hx : x ≠ zeroE)
    (u v : Unit6) (h : mulE u.toE x = mulE v.toE x) : u = v := by
  have hsub : mulE (subE u.toE v.toE) x = zeroE := by
    rw [subE_mulE, h]
    apply eisenstein_ext <;> simp [subE, zeroE]
  rcases mulE_eq_zero_iff hsub with huv | hx0
  · apply unit6_toE_inj
    apply eisenstein_ext
    · have := congrArg Eisenstein.a huv
      simp [subE, zeroE] at this
      omega
    · have := congrArg Eisenstein.b huv
      simp [subE, zeroE] at this
      omega
  · exact absurd hx0 hx

private theorem divides_three_iff (x : Eisenstein) :
    DividesE threeE x ↔ (∃ p : Int, x.a = 3 * p) ∧ (∃ q : Int, x.b = 3 * q) := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨⟨k.a, ?_⟩, ⟨k.b, ?_⟩⟩
    · have := congrArg Eisenstein.a hk
      simp [mulE, threeE] at this
      omega
    · have := congrArg Eisenstein.b hk
      simp [mulE, threeE] at this
      omega
  · rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
    refine ⟨⟨p, q⟩, ?_⟩
    apply eisenstein_ext <;> simp [mulE, threeE, hp, hq]

private theorem divides_pi_iff (x : Eisenstein) :
    DividesE piE x ↔ ∃ k : Int, x.a + x.b = 3 * k := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w.b, ?_⟩
    have ha := congrArg Eisenstein.a hw
    have hb := congrArg Eisenstein.b hw
    simp [mulE, piE] at ha hb
    omega
  · rintro ⟨k, hk⟩
    refine ⟨⟨x.a - k, k⟩, ?_⟩
    apply eisenstein_ext <;> simp [mulE, piE] <;> omega

private theorem divides_piCube_iff (z : Eisenstein) :
    DividesE piCubeE z ↔
      (∃ p : Int, z.a = 3 * p) ∧ (∃ q : Int, z.b = 3 * q) ∧ (∃ m : Int, z.a + z.b = 9 * m) := by
  have hpc : piCubeE = ⟨-3, -6⟩ := rfl
  rw [hpc]
  constructor
  · rintro ⟨w, hw⟩
    have ha := congrArg Eisenstein.a hw
    have hb := congrArg Eisenstein.b hw
    simp [mulE] at ha hb
    refine ⟨⟨-w.a + 2 * w.b, ?_⟩, ⟨-2 * w.a + w.b, ?_⟩, ⟨w.b - w.a, ?_⟩⟩ <;> omega
  · rintro ⟨⟨p, hp⟩, ⟨q, hq⟩, ⟨m, hm⟩⟩
    refine ⟨⟨p - 2 * m, p - m⟩, ?_⟩
    apply eisenstein_ext <;> simp [mulE] <;> omega

private theorem unit6_mod_three_inj (u v : Unit6) (h : CongMod threeE u.toE v.toE) : u = v := by
  rw [CongMod, divides_three_iff] at h
  rcases h with ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
  cases u <;> cases v <;> simp [subE, Unit6.toE] at hp hq ⊢ <;> omega

private theorem unique_primary_associate (x : Eisenstein) (hx : CoprimeToPi x) :
    ∃ u : Unit6, IsPrimary (mulE u.toE x) ∧
      ∀ v : Unit6, IsPrimary (mulE v.toE x) → v = u := by
  have hpi : ¬ ∃ k : Int, x.a + x.b = 3 * k := fun h => hx ((divides_pi_iff x).mpr h)
  have ha_mod : x.a % 3 = 0 ∨ x.a % 3 = 1 ∨ x.a % 3 = 2 := by omega
  have hb_mod : x.b % 3 = 0 ∨ x.b % 3 = 1 ∨ x.b % 3 = 2 := by omega
  have uniq_helper : ∀ u : Unit6, IsPrimary (mulE u.toE x) →
      ∀ v : Unit6, IsPrimary (mulE v.toE x) → v = u := by
    intro u hu v hv
    rw [IsPrimary, CongMod, divides_three_iff] at hu hv
    rcases hu with ⟨⟨p1, hp1⟩, ⟨q1, hq1⟩⟩
    rcases hv with ⟨⟨p2, hp2⟩, ⟨q2, hq2⟩⟩
    cases u <;> cases v <;> simp [subE, mulE, Unit6.toE, twoE] at hp1 hq1 hp2 hq2 ⊢ <;> omega
  rcases ha_mod with ha0 | ha1 | ha2 <;> rcases hb_mod with hb0 | hb1 | hb2
  · exfalso; exact hpi ⟨x.a / 3 + x.b / 3, by omega⟩
  · refine ⟨.uNegW2, ?_, uniq_helper .uNegW2 ?_⟩ <;>
      (rw [IsPrimary, CongMod, divides_three_iff]
       refine ⟨⟨-(x.b / 3) - 1 + x.a / 3, ?_⟩, ⟨x.a / 3, ?_⟩⟩ <;>
         simp [subE, mulE, Unit6.toE, twoE] <;> omega)
  · refine ⟨.uW2, ?_, uniq_helper .uW2 ?_⟩ <;>
      (rw [IsPrimary, CongMod, divides_three_iff]
       refine ⟨⟨x.b / 3 - x.a / 3, ?_⟩, ⟨-(x.a / 3), ?_⟩⟩ <;>
         simp [subE, mulE, Unit6.toE, twoE] <;> omega)
  · refine ⟨.uNeg1, ?_, uniq_helper .uNeg1 ?_⟩ <;>
      (rw [IsPrimary, CongMod, divides_three_iff]
       refine ⟨⟨-(x.a / 3) - 1, ?_⟩, ⟨-(x.b / 3), ?_⟩⟩ <;>
         simp [subE, mulE, Unit6.toE, twoE] <;> omega)
  · refine ⟨.uW, ?_, uniq_helper .uW ?_⟩ <;>
      (rw [IsPrimary, CongMod, divides_three_iff]
       refine ⟨⟨-(x.b / 3) - 1, ?_⟩, ⟨x.a / 3 - x.b / 3, ?_⟩⟩ <;>
         simp [subE, mulE, Unit6.toE, twoE] <;> omega)
  · exfalso; exact hpi ⟨x.a / 3 + x.b / 3 + 1, by omega⟩
  · refine ⟨.u1, ?_, uniq_helper .u1 ?_⟩ <;>
      (rw [IsPrimary, CongMod, divides_three_iff]
       refine ⟨⟨x.a / 3, ?_⟩, ⟨x.b / 3, ?_⟩⟩ <;>
         simp [subE, mulE, Unit6.toE, twoE] <;> omega)
  · exfalso; exact hpi ⟨x.a / 3 + x.b / 3 + 1, by omega⟩
  · refine ⟨.uNegW, ?_, uniq_helper .uNegW ?_⟩ <;>
      (rw [IsPrimary, CongMod, divides_three_iff]
       refine ⟨⟨x.b / 3, ?_⟩, ⟨x.b / 3 - x.a / 3, ?_⟩⟩ <;>
         simp [subE, mulE, Unit6.toE, twoE] <;> omega)

private theorem piCube_lift_properties (x : Eisenstein) (hx : CoprimeToPi x) :
    (∀ k : Fin 3, CoprimeToPi (liftModPiCube x k) ∧ CongMod threeE (liftModPiCube x k) x) ∧
    (∀ k1 k2 : Fin 3, CongMod piCubeE (liftModPiCube x k1) (liftModPiCube x k2) → k1 = k2) ∧
    (∀ y : Eisenstein, CongMod threeE y x →
      ∃ k : Fin 3, CongMod piCubeE y (liftModPiCube x k)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    constructor
    · intro hdiv
      rw [divides_pi_iff] at hdiv
      rcases hdiv with ⟨m, hm⟩
      simp [liftModPiCube, addE, mulE, threeE] at hm
      exact hx ((divides_pi_iff x).mpr ⟨m - (k.val : Int), by omega⟩)
    · rw [CongMod, divides_three_iff]
      refine ⟨⟨(k.val : Int), ?_⟩, ⟨0, ?_⟩⟩ <;>
        simp [subE, liftModPiCube, addE, mulE, threeE] <;> omega
  · intro k1 k2 h
    rw [CongMod, divides_piCube_iff] at h
    rcases h with ⟨_, _, ⟨m, hm⟩⟩
    simp [subE, liftModPiCube, addE, mulE, threeE] at hm
    have hk1 := k1.isLt
    have hk2 := k2.isLt
    exact Fin.ext (by omega)
  · intro y hy
    rw [CongMod, divides_three_iff] at hy
    rcases hy with ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
    simp [subE] at hp hq
    have hmod : (p + q) % 3 = 0 ∨ (p + q) % 3 = 1 ∨ (p + q) % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · refine ⟨⟨0, by omega⟩, ?_⟩
      rw [CongMod, divides_piCube_iff]
      refine ⟨⟨p, ?_⟩, ⟨q, ?_⟩, ⟨(p + q) / 3, ?_⟩⟩ <;>
        simp [subE, liftModPiCube, addE, mulE, threeE] <;> omega
    · refine ⟨⟨1, by omega⟩, ?_⟩
      rw [CongMod, divides_piCube_iff]
      refine ⟨⟨p - 1, ?_⟩, ⟨q, ?_⟩, ⟨(p + q) / 3, ?_⟩⟩ <;>
        simp [subE, liftModPiCube, addE, mulE, threeE] <;> omega
    · refine ⟨⟨2, by omega⟩, ?_⟩
      rw [CongMod, divides_piCube_iff]
      refine ⟨⟨p - 2, ?_⟩, ⟨q, ?_⟩, ⟨(p + q) / 3, ?_⟩⟩ <;>
        simp [subE, liftModPiCube, addE, mulE, threeE] <;> omega

private theorem crt_coprime (m1 m2 beta gamma : Eisenstein) (hcop : CoprimeE m1 m2) :
    ∃ alpha : Eisenstein,
      CongMod m1 alpha beta ∧ CongMod m2 alpha gamma ∧
      ∀ alpha' : Eisenstein,
        CongMod m1 alpha' beta → CongMod m2 alpha' gamma →
        CongMod (mulE m1 m2) alpha' alpha := by
  rcases hcop with ⟨s, t, hst⟩
  let alpha := addE beta (mulE (subE gamma beta) (mulE s m1))
  refine ⟨alpha, ?_, ?_, ?_⟩
  · refine ⟨mulE (subE gamma beta) s, ?_⟩
    have hsub : subE alpha beta = mulE (subE gamma beta) (mulE s m1) := by
      apply eisenstein_ext <;> simp [alpha, subE, addE] <;> omega
    rw [hsub, mulE_comm m1 _, mulE_assoc]
  · refine ⟨mulE (subE beta gamma) t, ?_⟩
    have h1 : subE alpha gamma = mulE (subE beta gamma) (mulE t m2) := by
      have hsub1 : subE alpha gamma = subE (mulE (subE gamma beta) (mulE s m1)) (subE gamma beta) := by
        apply eisenstein_ext <;> simp [alpha, subE, addE] <;> omega
      have hbg : subE alpha gamma = mulE (subE beta gamma) (subE oneE (mulE s m1)) := by
        rw [mulE_subE, mulE_one]
        apply eisenstein_ext <;> simp [alpha, subE, addE, mulE] <;>
          simp [Int.sub_mul, Int.mul_sub, Int.mul_add] <;> omega
      have htm2 : subE oneE (mulE s m1) = mulE t m2 := by
        have ha := congrArg Eisenstein.a hst
        have hb := congrArg Eisenstein.b hst
        apply eisenstein_ext <;> simp [subE, addE, oneE] at ha hb ⊢ <;> omega
      rw [hbg, htm2]
    rw [h1, mulE_comm m2 _, mulE_assoc]
  · intro alpha' h1' h2'
    have hd1 : DividesE m1 (subE alpha' alpha) := by
      rcases h1' with ⟨k1, hk1⟩
      have hsub : subE alpha' alpha = subE (subE alpha' beta) (mulE m1 (mulE (subE gamma beta) s)) := by
        have hstep : mulE m1 (mulE (subE gamma beta) s) = mulE (subE gamma beta) (mulE s m1) := by
          rw [mulE_comm m1 _, mulE_assoc]
        rw [hstep]
        apply eisenstein_ext <;> simp [alpha, subE, addE] <;> omega
      refine ⟨subE k1 (mulE (subE gamma beta) s), ?_⟩
      rw [mulE_subE, hk1, hsub]
    have hd2 : DividesE m2 (subE alpha' alpha) := by
      rcases h2' with ⟨k2, hk2⟩
      have h2a : DividesE m2 (subE alpha gamma) := by
        refine ⟨mulE (subE beta gamma) t, ?_⟩
        have hbg : subE alpha gamma = mulE (subE beta gamma) (subE oneE (mulE s m1)) := by
          rw [mulE_subE, mulE_one]
          apply eisenstein_ext <;> simp [alpha, subE, addE, mulE] <;>
            simp [Int.sub_mul, Int.mul_sub, Int.mul_add] <;> omega
        have htm2 : subE oneE (mulE s m1) = mulE t m2 := by
          have ha := congrArg Eisenstein.a hst
          have hb := congrArg Eisenstein.b hst
          apply eisenstein_ext <;> simp [subE, addE, oneE] at ha hb ⊢ <;> omega
        rw [hbg, htm2, mulE_comm m2 _, mulE_assoc]
      rcases h2a with ⟨k2a, hk2a⟩
      refine ⟨subE k2 k2a, ?_⟩
      rw [mulE_subE, hk2, hk2a]
      apply eisenstein_ext <;> simp [subE] <;> omega
    rcases hd1 with ⟨d1, hd1⟩
    rcases hd2 with ⟨d2, hd2⟩
    refine ⟨addE (mulE d2 s) (mulE d1 t), ?_⟩
    have hcomb : mulE (mulE m1 m2) (addE (mulE d2 s) (mulE d1 t))
        = mulE (subE alpha' alpha) (addE (mulE s m1) (mulE t m2)) := by
      rw [mulE_addE, mulE_addE]
      have t1 : mulE (mulE m1 m2) (mulE d2 s) = mulE (subE alpha' alpha) (mulE s m1) := by
        rw [← hd2]
        rw [mulE_assoc, ← mulE_assoc m2 d2 s, mulE_comm m1 (mulE (mulE m2 d2) s),
            mulE_assoc (mulE m2 d2) s m1]
      have t2 : mulE (mulE m1 m2) (mulE d1 t) = mulE (subE alpha' alpha) (mulE t m2) := by
        rw [← hd1]
        rw [mulE_comm m1 m2, mulE_assoc, ← mulE_assoc m1 d1 t,
            mulE_comm m2 (mulE (mulE m1 d1) t), mulE_assoc (mulE m1 d1) t m2]
      rw [t1, t2]
    rw [hcomb, hst, mulE_one]

private theorem coprime_three_to_piCube {q : Eisenstein} (hcop : CoprimeE q threeE) :
    CoprimeE q piCubeE := by
  rcases hcop with ⟨s, t, hst⟩
  let sq := mulE s q
  let t3 := mulE t threeE
  have h1 : mulE (addE sq t3) (addE sq t3) = oneE := by
    rw [hst]
    rfl
  refine ⟨addE (mulE s sq) (mulE twoE (mulE s t3)), mulE (mulE t t) ⟨1, 2⟩, ?_⟩
  have h9 : mulE piCubeE ⟨1, 2⟩ = mulE threeE threeE := rfl
  have hlhs :
      addE (mulE (addE (mulE s sq) (mulE twoE (mulE s t3))) q)
           (mulE (mulE (mulE t t) ⟨1, 2⟩) piCubeE)
      = mulE (addE sq t3) (addE sq t3) := by
    have hsq2 : mulE (mulE s sq) q = mulE sq sq := by
      rw [mulE_comm s sq, mulE_assoc]
    have hmid : mulE (mulE twoE (mulE s t3)) q = addE (mulE sq t3) (mulE t3 sq) := by
      have htwo : twoE = addE oneE oneE := rfl
      rw [htwo, addE_mulE, one_mulE, addE_mulE]
      have hst3q : mulE (mulE s t3) q = mulE sq t3 := by
        rw [mulE_comm s t3, mulE_assoc, mulE_comm t3 (mulE s q)]
      rw [hst3q, mulE_comm t3 sq]
    have hlast : mulE (mulE (mulE t t) ⟨1, 2⟩) piCubeE = mulE t3 t3 := by
      rw [mulE_assoc, mulE_comm ⟨1, 2⟩ piCubeE, h9]
      rw [mulE_assoc, ← mulE_assoc t threeE threeE, mulE_comm t threeE,
          mulE_assoc threeE t threeE, ← mulE_assoc]
    rw [addE_mulE, hsq2, hmid, hlast]
    rw [addE_mulE, mulE_addE, mulE_addE, addE_assoc, addE_assoc, ← addE_assoc (mulE sq sq)]
  rw [hlhs, h1]

private theorem congMod_trans {m x y z : Eisenstein}
    (h1 : CongMod m x y) (h2 : CongMod m y z) : CongMod m x z := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  refine ⟨addE k1 k2, ?_⟩
  rw [mulE_addE, hk1, hk2]
  apply eisenstein_ext <;> simp [addE, subE] <;> omega

private theorem congMod_symm {m x y : Eisenstein} (h : CongMod m x y) : CongMod m y x := by
  rcases h with ⟨k, hk⟩
  refine ⟨negE k, ?_⟩
  have h1 : mulE m (negE k) = negE (mulE m k) := by
    apply eisenstein_ext <;> simp [mulE, negE, Int.mul_neg] <;> omega
  rw [h1, hk]
  apply eisenstein_ext <;> simp [negE, subE] <;> omega

private theorem congMod_piCube_to_three {x y : Eisenstein}
    (h : CongMod piCubeE x y) : CongMod threeE x y := by
  rw [CongMod, divides_piCube_iff] at h
  rw [CongMod, divides_three_iff]
  exact ⟨h.1, h.2.1⟩

private theorem prime_density_equidist (L : PrimeDensityLaw) (q beta : Eisenstein)
    (hcop : CoprimeE q threeE) (hbeta : CoprimeE beta q) :
    (∀ u : Unit6, ∃ alpha : Eisenstein,
      CongMod q alpha beta ∧ CongMod threeE alpha (mulE u.toE twoE) ∧
      6 * L.dens (mulE q threeE) alpha = L.dens q beta) ∧
    (∃ a0 a1 a2 : Eisenstein,
      CongMod q a0 beta ∧ IsPrimary a0 ∧
      CongMod q a1 beta ∧ IsPrimary a1 ∧
      CongMod q a2 beta ∧ IsPrimary a2 ∧
      ¬ CongMod piCubeE a0 a1 ∧ ¬ CongMod piCubeE a0 a2 ∧ ¬ CongMod piCubeE a1 a2 ∧
      6 * (L.dens (mulE q piCubeE) a0 + L.dens (mulE q piCubeE) a1 + L.dens (mulE q piCubeE) a2)
        = L.dens q beta) := by
  constructor
  · intro u
    have hu2 : CoprimeToPi (mulE u.toE twoE) := by
      intro hdiv
      rw [divides_pi_iff] at hdiv
      rcases hdiv with ⟨k, hk⟩
      cases u <;> simp [mulE, Unit6.toE, twoE] at hk <;> omega
    rcases crt_coprime q threeE beta (mulE u.toE twoE) hcop with ⟨alpha, hq, h3, _⟩
    exact ⟨alpha, hq, h3, L.refine_three q beta (mulE u.toE twoE) hcop hbeta hu2 alpha hq h3⟩
  · have hcop3 : CoprimeE q piCubeE := coprime_three_to_piCube hcop
    have h2pi : CoprimeToPi twoE := by
      intro hdiv
      rw [divides_pi_iff] at hdiv
      rcases hdiv with ⟨k, hk⟩
      simp [twoE] at hk
      omega
    have hlifts := piCube_lift_properties twoE h2pi
    let g0 := liftModPiCube twoE ⟨0, by omega⟩
    let g1 := liftModPiCube twoE ⟨1, by omega⟩
    let g2 := liftModPiCube twoE ⟨2, by omega⟩
    rcases crt_coprime q piCubeE beta g0 hcop3 with ⟨a0, hq0, hp0, _⟩
    rcases crt_coprime q piCubeE beta g1 hcop3 with ⟨a1, hq1, hp1, _⟩
    rcases crt_coprime q piCubeE beta g2 hcop3 with ⟨a2, hq2, hp2, _⟩
    have hprim0 : IsPrimary a0 :=
      congMod_trans (congMod_piCube_to_three hp0) (hlifts.1 ⟨0, by omega⟩).2
    have hprim1 : IsPrimary a1 :=
      congMod_trans (congMod_piCube_to_three hp1) (hlifts.1 ⟨1, by omega⟩).2
    have hprim2 : IsPrimary a2 :=
      congMod_trans (congMod_piCube_to_three hp2) (hlifts.1 ⟨2, by omega⟩).2
    have hne01 : ¬ CongMod piCubeE a0 a1 := by
      intro h01
      have hg01 : CongMod piCubeE g0 g1 :=
        congMod_trans (congMod_symm hp0) (congMod_trans h01 hp1)
      have heq := hlifts.2.1 ⟨0, by omega⟩ ⟨1, by omega⟩ hg01
      cases heq
    have hne02 : ¬ CongMod piCubeE a0 a2 := by
      intro h02
      have hg02 : CongMod piCubeE g0 g2 :=
        congMod_trans (congMod_symm hp0) (congMod_trans h02 hp2)
      have heq := hlifts.2.1 ⟨0, by omega⟩ ⟨2, by omega⟩ hg02
      cases heq
    have hne12 : ¬ CongMod piCubeE a1 a2 := by
      intro h12
      have hg12 : CongMod piCubeE g1 g2 :=
        congMod_trans (congMod_symm hp1) (congMod_trans h12 hp2)
      have heq := hlifts.2.1 ⟨1, by omega⟩ ⟨2, by omega⟩ hg12
      cases heq
    have hd0 := L.refine_piCube q beta g0 hcop hbeta (hlifts.1 ⟨0, by omega⟩).1 a0 hq0 hp0
    have hd1 := L.refine_piCube q beta g1 hcop hbeta (hlifts.1 ⟨1, by omega⟩).1 a1 hq1 hp1
    have hd2 := L.refine_piCube q beta g2 hcop hbeta (hlifts.1 ⟨2, by omega⟩).1 a2 hq2 hp2
    exact ⟨a0, a1, a2, hq0, hprim0, hq1, hprim1, hq2, hprim2, hne01, hne02, hne12, by omega⟩

private theorem halfplane_split (x : Eisenstein) (hx : IsNonRealAssociate x) :
    ((InUpperHalfPlane (mulE Unit6.u1.toE x) ∧ InLowerHalfPlane (mulE Unit6.uNeg1.toE x)) ∨
     (InLowerHalfPlane (mulE Unit6.u1.toE x) ∧ InUpperHalfPlane (mulE Unit6.uNeg1.toE x))) ∧
    ((InUpperHalfPlane (mulE Unit6.uW.toE x) ∧ InLowerHalfPlane (mulE Unit6.uNegW.toE x)) ∨
     (InLowerHalfPlane (mulE Unit6.uW.toE x) ∧ InUpperHalfPlane (mulE Unit6.uNegW.toE x))) ∧
    ((InUpperHalfPlane (mulE Unit6.uW2.toE x) ∧ InLowerHalfPlane (mulE Unit6.uNegW2.toE x)) ∨
     (InLowerHalfPlane (mulE Unit6.uW2.toE x) ∧ InUpperHalfPlane (mulE Unit6.uNegW2.toE x))) := by
  rcases hx with ⟨ha, hb, hab⟩
  refine ⟨?_, ?_, ?_⟩
  · by_cases h : 0 < x.b
    · left; constructor <;> simp [InUpperHalfPlane, InLowerHalfPlane, mulE, Unit6.toE] <;> omega
    · right; constructor <;> simp [InUpperHalfPlane, InLowerHalfPlane, mulE, Unit6.toE] <;> omega
  · by_cases h : 0 < x.a - x.b
    · left; constructor <;> simp [InUpperHalfPlane, InLowerHalfPlane, mulE, Unit6.toE] <;> omega
    · right; constructor <;> simp [InUpperHalfPlane, InLowerHalfPlane, mulE, Unit6.toE] <;> omega
  · by_cases h : 0 < -x.a
    · left; constructor <;> simp [InUpperHalfPlane, InLowerHalfPlane, mulE, Unit6.toE] <;> omega
    · right; constructor <;> simp [InUpperHalfPlane, InLowerHalfPlane, mulE, Unit6.toE] <;> omega

private theorem conj_fixes_real {x : Eisenstein} (hx : IsRealE x) : conjE x = x := by
  have hb : x.b = 0 := hx
  apply eisenstein_ext <;> simp [conjE, hb]

private theorem conj_symmetry (q beta x : Eisenstein) (hq : IsRealE q) (hbeta : IsRealE beta) :
    (InUpperHalfPlane x ↔ InLowerHalfPlane (conjE x)) ∧
    (IsPrimary x ↔ IsPrimary (conjE x)) ∧
    (CongMod q x beta ↔ CongMod q (conjE x) beta) ∧
    normE (conjE x) = normE x := by
  have cong_real : ∀ m r : Eisenstein, IsRealE m → IsRealE r →
      (CongMod m x r ↔ CongMod m (conjE x) r) := by
    intro m r hm hr
    have hcm := conj_fixes_real hm
    have hcr := conj_fixes_real hr
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨conjE k, ?_⟩
      have h := congrArg conjE hk
      rw [conjE_mulE, hcm, conjE_subE, hcr] at h
      exact h
    · rintro ⟨k, hk⟩
      refine ⟨conjE k, ?_⟩
      have h := congrArg conjE hk
      rw [conjE_mulE, hcm, conjE_subE, conjE_conjE, hcr] at h
      exact h
  refine ⟨?_, ?_, ?_, normE_conjE x⟩
  · constructor <;> (intro h; simp [InUpperHalfPlane, InLowerHalfPlane, conjE] at h ⊢; omega)
  · exact cong_real threeE twoE rfl rfl
  · exact cong_real q beta hq hbeta

private theorem dirichlet_rank_dichotomy (r1 r2 : Nat) (h : 1 ≤ r1 + 2 * r2) :
    (dirichletUnitRank r1 r2 = 0 ↔ (r1 = 1 ∧ r2 = 0) ∨ (r1 = 0 ∧ r2 = 1)) ∧
    (¬ ((r1 = 1 ∧ r2 = 0) ∨ (r1 = 0 ∧ r2 = 1)) ↔ 1 ≤ dirichletUnitRank r1 r2) := by
  simp only [dirichletUnitRank]
  constructor <;> constructor <;> omega

end OMA.P_mo_29258

theorem OMA.solution : type_of% @OMA.S_mo_29258.main := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    refine ⟨?_, OMA.P_mo_29258.mulE_comm x y, OMA.P_mo_29258.normE_mulE x y,
            OMA.P_mo_29258.normE_nonneg x, OMA.P_mo_29258.normE_eq_zero_iff x,
            OMA.P_mo_29258.conjE_conjE x, OMA.P_mo_29258.conjE_mulE x y,
            OMA.P_mo_29258.normE_conjE x⟩
    cases x
    simp only [OMA.S_mo_29258.addE, OMA.S_mo_29258.negE, OMA.S_mo_29258.zeroE,
               Int.add_right_neg]
  · exact ⟨rfl, rfl, OMA.P_mo_29258.pi_div_equiv⟩
  · exact OMA.P_mo_29258.isUnitE_iff_norm_one
  · exact OMA.P_mo_29258.isUnitE_iff_unit6
  · exact OMA.P_mo_29258.unit6_toE_inj
  · exact OMA.P_mo_29258.associate_inj
  · exact OMA.P_mo_29258.unit6_mod_three_inj
  · exact OMA.P_mo_29258.unique_primary_associate
  · exact OMA.P_mo_29258.piCube_lift_properties
  · intro q beta gamma hcop
    exact OMA.P_mo_29258.crt_coprime q OMA.S_mo_29258.threeE beta gamma hcop
  · exact OMA.P_mo_29258.prime_density_equidist
  · exact OMA.P_mo_29258.halfplane_split
  · exact OMA.P_mo_29258.conj_symmetry
  · exact OMA.P_mo_29258.dirichlet_rank_dichotomy
