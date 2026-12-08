import OMAStatements.S_mo_232980

-- Problem: The Fricke involution and expansions at infinity
-- Upstream: formal-conjectures statements/mo-232980.lean:0 (declaration OMA.S_mo_232980.main)
-- Credit: @Pirat91 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_mo_232980

noncomputable section

open Complex Function ModularForm SlashInvariantForm Matrix Matrix.SpecialLinearGroup
  EisensteinSeries ArithmeticFunction Filter
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm ModularGroup Real ArithmeticFunction.sigma Pointwise

abbrev Gamma0GL (p : ℕ) : Subgroup (GL (Fin 2) ℝ) :=
  (CongruenceSubgroup.Gamma0 p).map (Matrix.SpecialLinearGroup.mapGL ℝ)

/-! ### Section 1: Z[1/p]-integrality for scalars and power series -/

def InZInvP (p : ℕ) (c : ℂ) : Prop :=
  ∃ (a : ℤ) (e : ℕ), c * (p : ℂ) ^ e = (a : ℂ)

lemma inZInvP_zero (p : ℕ) : InZInvP p 0 :=
  ⟨0, 0, by simp⟩

lemma inZInvP_one (p : ℕ) : InZInvP p 1 :=
  ⟨1, 0, by simp⟩

lemma inZInvP_intCast (p : ℕ) (a : ℤ) : InZInvP p (a : ℂ) :=
  ⟨a, 0, by simp⟩

lemma inZInvP_natCast (p : ℕ) (n : ℕ) : InZInvP p (n : ℂ) :=
  ⟨(n : ℤ), 0, by simp⟩

lemma inZInvP_neg {p : ℕ} {c : ℂ} (hc : InZInvP p c) : InZInvP p (-c) := by
  obtain ⟨a, e, h⟩ := hc
  refine ⟨-a, e, ?_⟩
  push_cast
  linear_combination -h

lemma inZInvP_add {p : ℕ} {c₁ c₂ : ℂ} (h₁ : InZInvP p c₁) (h₂ : InZInvP p c₂) :
    InZInvP p (c₁ + c₂) := by
  obtain ⟨a₁, e₁, h₁⟩ := h₁
  obtain ⟨a₂, e₂, h₂⟩ := h₂
  refine ⟨a₁ * (p : ℤ) ^ e₂ + a₂ * (p : ℤ) ^ e₁, e₁ + e₂, ?_⟩
  push_cast
  rw [pow_add, add_mul]
  calc
    c₁ * ((p : ℂ) ^ e₁ * (p : ℂ) ^ e₂) + c₂ * ((p : ℂ) ^ e₁ * (p : ℂ) ^ e₂)
      = (c₁ * (p : ℂ) ^ e₁) * (p : ℂ) ^ e₂ + (c₂ * (p : ℂ) ^ e₂) * (p : ℂ) ^ e₁ := by ring
    _ = (a₁ : ℂ) * (p : ℂ) ^ e₂ + (a₂ : ℂ) * (p : ℂ) ^ e₁ := by rw [h₁, h₂]

lemma inZInvP_sub {p : ℕ} {c₁ c₂ : ℂ} (h₁ : InZInvP p c₁) (h₂ : InZInvP p c₂) :
    InZInvP p (c₁ - c₂) := by
  rw [sub_eq_add_neg]
  exact inZInvP_add h₁ (inZInvP_neg h₂)

lemma inZInvP_mul {p : ℕ} {c₁ c₂ : ℂ} (h₁ : InZInvP p c₁) (h₂ : InZInvP p c₂) :
    InZInvP p (c₁ * c₂) := by
  obtain ⟨a₁, e₁, h₁⟩ := h₁
  obtain ⟨a₂, e₂, h₂⟩ := h₂
  refine ⟨a₁ * a₂, e₁ + e₂, ?_⟩
  push_cast
  rw [pow_add]
  calc
    c₁ * c₂ * ((p : ℂ) ^ e₁ * (p : ℂ) ^ e₂)
      = (c₁ * (p : ℂ) ^ e₁) * (c₂ * (p : ℂ) ^ e₂) := by ring
    _ = (a₁ : ℂ) * (a₂ : ℂ) := by rw [h₁, h₂]

lemma inZInvP_sum {ι : Type*} {p : ℕ} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, InZInvP p (f i)) : InZInvP p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inZInvP_zero p
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact inZInvP_add (hf i (Finset.mem_insert_self i t))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma inZInvP_zpow_prime {p : ℕ} (hp : p.Prime) (m : ℤ) : InZInvP p ((p : ℂ) ^ m) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rcases le_or_gt (0 : ℤ) m with hm | hm
  · lift m to ℕ using hm
    exact ⟨(p : ℤ) ^ m, 0, by simp⟩
  · refine ⟨1, (-m).toNat, ?_⟩
    have h1 : ((-m).toNat : ℤ) = -m := Int.toNat_of_nonneg (by omega)
    rw [← zpow_natCast, h1, ← zpow_add₀ hp0]
    simp

lemma inZInvP_of_mul_pow_prime {p : ℕ} (hp : p.Prime) {c : ℂ} {m : ℕ}
    (h : InZInvP p ((p : ℂ) ^ m * c)) : InZInvP p c := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h1 := inZInvP_mul (inZInvP_zpow_prime hp (-(m : ℤ))) h
  have h2 : (p : ℂ) ^ (-(m : ℤ)) * ((p : ℂ) ^ m * c) = c := by
    rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hp0]
    simp
  rwa [h2] at h1

def SeriesInZInvP (p : ℕ) (P : PowerSeries ℂ) : Prop :=
  ∀ n : ℕ, InZInvP p (P.coeff n)

lemma seriesInZInvP_add {p : ℕ} {P Q : PowerSeries ℂ}
    (hP : SeriesInZInvP p P) (hQ : SeriesInZInvP p Q) : SeriesInZInvP p (P + Q) := by
  intro n
  rw [map_add]
  exact inZInvP_add (hP n) (hQ n)

lemma seriesInZInvP_sub {p : ℕ} {P Q : PowerSeries ℂ}
    (hP : SeriesInZInvP p P) (hQ : SeriesInZInvP p Q) : SeriesInZInvP p (P - Q) := by
  intro n
  rw [map_sub]
  exact inZInvP_sub (hP n) (hQ n)

lemma seriesInZInvP_smul {p : ℕ} {c : ℂ} {P : PowerSeries ℂ}
    (hc : InZInvP p c) (hP : SeriesInZInvP p P) : SeriesInZInvP p (c • P) := by
  intro n
  rw [PowerSeries.coeff_smul, smul_eq_mul]
  exact inZInvP_mul hc (hP n)

lemma seriesInZInvP_mul {p : ℕ} {P Q : PowerSeries ℂ}
    (hP : SeriesInZInvP p P) (hQ : SeriesInZInvP p Q) : SeriesInZInvP p (P * Q) := by
  intro n
  rw [PowerSeries.coeff_mul]
  exact inZInvP_sum _ _ fun x _ => inZInvP_mul (hP x.1) (hQ x.2)

lemma seriesInZInvP_one (p : ℕ) : SeriesInZInvP p 1 := by
  intro n
  by_cases hn : n = 0
  · subst hn; simpa using inZInvP_one p
  · simpa [PowerSeries.coeff_one, hn] using inZInvP_zero p

lemma seriesInZInvP_pow {p : ℕ} {P : PowerSeries ℂ} (hP : SeriesInZInvP p P) (r : ℕ) :
    SeriesInZInvP p (P ^ r) := by
  induction r with
  | zero => simpa using seriesInZInvP_one p
  | succ r ih =>
    rw [pow_succ]
    exact seriesInZInvP_mul ih hP

lemma coeff_mul_monic_shift {Q U : PowerSeries ℂ} {d : ℕ}
    (hvan : ∀ k < d, U.coeff k = 0) (hlead : U.coeff d = 1) (n : ℕ) :
    (Q * U).coeff (n + d) =
      Q.coeff n + ∑ i ∈ Finset.range n, Q.coeff i * U.coeff (n + d - i) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsplit : Finset.range (n + d + 1) = Finset.range (n + 1) ∪ Finset.Ico (n + 1) (n + d + 1) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (n + 1)) (Finset.Ico (n + 1) (n + d + 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have htail : ∑ x ∈ Finset.Ico (n + 1) (n + d + 1), Q.coeff x * U.coeff (n + d - x) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    simp only [Finset.mem_Ico] at hx
    rw [hvan (n + d - x) (by omega), mul_zero]
  rw [htail, add_zero, Finset.sum_range_succ, Nat.add_sub_cancel_left, hlead, mul_one, add_comm]

lemma inZInvP_coeff_of_mul_monic_shift_bdd {p d N : ℕ} {Q U : PowerSeries ℂ}
    (hvan : ∀ k < d, U.coeff k = 0) (hlead : U.coeff d = 1)
    (hU : SeriesInZInvP p U)
    (hQU : ∀ m ≤ N + d, InZInvP p ((Q * U).coeff m)) :
    ∀ n ≤ N, InZInvP p (Q.coeff n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hcoeff := coeff_mul_monic_shift (Q := Q) hvan hlead n
    have heq : Q.coeff n =
        (Q * U).coeff (n + d) - ∑ i ∈ Finset.range n, Q.coeff i * U.coeff (n + d - i) := by
      linear_combination -hcoeff
    rw [heq]
    refine inZInvP_sub (hQU (n + d) (by omega)) ?_
    refine inZInvP_sum _ _ fun i hi => ?_
    have hin : i < n := Finset.mem_range.mp hi
    exact inZInvP_mul (ih i hin (by omega)) (hU (n + d - i))

lemma seriesInZInvP_of_mul_monic_shift {p d : ℕ} {Q U : PowerSeries ℂ}
    (hvan : ∀ k < d, U.coeff k = 0) (hlead : U.coeff d = 1)
    (hU : SeriesInZInvP p U) (hQU : SeriesInZInvP p (Q * U)) :
    SeriesInZInvP p Q := by
  intro n
  exact inZInvP_coeff_of_mul_monic_shift_bdd hvan hlead hU (fun m _ => hQU m) n le_rfl

/-! ### Section 2: Integrality of E4, E6, and Delta -/

lemma E4_qExpansion_coeff_int (m : ℕ) :
    ∃ a : ℤ, (qExpansion 1 (E₄ : ℍ → ℂ)).coeff m = (a : ℂ) := by
  have h := EisensteinSeries.E_qExpansion_coeff (k := 4) (by norm_num) ⟨2, rfl⟩ m
  have hb4 : bernoulli 4 = -1 / 30 := by decide +kernel
  by_cases hm : m = 0
  · subst hm
    exact ⟨1, by simpa using h⟩
  · refine ⟨240 * (σ 3 m : ℤ), ?_⟩
    rw [h, if_neg hm, hb4]
    push_cast
    ring

lemma E6_qExpansion_coeff_int (m : ℕ) :
    ∃ a : ℤ, (qExpansion 1 (E₆ : ℍ → ℂ)).coeff m = (a : ℂ) := by
  have h := EisensteinSeries.E_qExpansion_coeff (k := 6) (by norm_num) ⟨3, rfl⟩ m
  have hb6 : bernoulli 6 = 1 / 42 := by decide +kernel
  by_cases hm : m = 0
  · subst hm
    exact ⟨1, by simpa using h⟩
  · refine ⟨-504 * (σ 5 m : ℤ), ?_⟩
    rw [h, if_neg hm, hb6]
    push_cast
    ring

lemma E4_seriesInZInvP (p : ℕ) : SeriesInZInvP p (qExpansion 1 (E₄ : ℍ → ℂ)) := by
  intro m
  obtain ⟨a, ha⟩ := E4_qExpansion_coeff_int m
  rw [ha]
  exact inZInvP_intCast p a

lemma E6_seriesInZInvP (p : ℕ) : SeriesInZInvP p (qExpansion 1 (E₆ : ℍ → ℂ)) := by
  intro m
  obtain ⟨a, ha⟩ := E6_qExpansion_coeff_int m
  rw [ha]
  exact inZInvP_intCast p a

lemma twelve_dvd_five_cube_add_seven_pow_five (d : ℕ) : 12 ∣ 5 * d ^ 3 + 7 * d ^ 5 := by
  have h : (5 * d ^ 3 + 7 * d ^ 5) % 12 = (5 * (d % 12) ^ 3 + 7 * (d % 12) ^ 5) % 12 := by
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  rw [Nat.dvd_iff_mod_eq_zero, h]
  have hd : d % 12 < 12 := Nat.mod_lt d (by decide)
  interval_cases (d % 12) <;> decide

lemma twelve_dvd_sigma_comb (m : ℕ) : 12 ∣ 5 * σ 3 m + 7 * σ 5 m := by
  simp only [ArithmeticFunction.sigma_apply]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.dvd_sum fun d _ => twelve_dvd_five_cube_add_seven_pow_five d

lemma discriminant_qExpansion_coeff_int (m : ℕ) :
    ∃ a : ℤ, (qExpansion 1 (ModularForm.discriminant : ℍ → ℂ)).coeff m = (a : ℂ) := by
  let A : PowerSeries ℂ := PowerSeries.mk fun n => if n = 0 then 0 else (σ 3 n : ℂ)
  let B : PowerSeries ℂ := PowerSeries.mk fun n => if n = 0 then 0 else (σ 5 n : ℂ)
  have hE4 : qExpansion 1 (E₄ : ℍ → ℂ) = 1 + (240 : ℂ) • A := by
    ext n
    have h := EisensteinSeries.E_qExpansion_coeff (k := 4) (by norm_num) ⟨2, rfl⟩ n
    have hb4 : bernoulli 4 = -1 / 30 := by decide +kernel
    by_cases hn : n = 0
    · subst hn; simp [A, h]
    · simp only [map_add, PowerSeries.coeff_one, hn, ↓reduceIte, zero_add, PowerSeries.coeff_smul,
        smul_eq_mul, PowerSeries.coeff_mk, A]
      rw [h, if_neg hn, hb4]
      push_cast
      ring
  have hE6 : qExpansion 1 (E₆ : ℍ → ℂ) = 1 - (504 : ℂ) • B := by
    ext n
    have h := EisensteinSeries.E_qExpansion_coeff (k := 6) (by norm_num) ⟨3, rfl⟩ n
    have hb6 : bernoulli 6 = 1 / 42 := by decide +kernel
    by_cases hn : n = 0
    · subst hn; simp [B, h]
    · simp only [map_sub, PowerSeries.coeff_one, hn, ↓reduceIte, zero_sub, PowerSeries.coeff_smul,
        smul_eq_mul, PowerSeries.coeff_mk, B]
      rw [h, if_neg hn, hb6]
      push_cast
      ring
  have h1728_fun : ((1728 : ℂ) • (CuspForm.discriminant : ℍ → ℂ)) =
      (ModularForm.mcast (by decide) (E₄.pow 3) - ModularForm.mcast (by decide) (E₆.pow 2) :
        ModularForm 𝒮ℒ 12) := by
    ext z
    simp only [Pi.smul_apply, smul_eq_mul, CuspForm.coe_discriminant,
      ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq, _root_.sub_apply,
      ModularForm.coe_mcast, ModularForm.coe_pow, Pi.pow_apply]
    ring
  have h1728_q : (1728 : ℂ) • qExpansion 1 (ModularForm.discriminant : ℍ → ℂ) =
      (qExpansion 1 (E₄ : ℍ → ℂ)) ^ 3 - (qExpansion 1 (E₆ : ℍ → ℂ)) ^ 2 := by
    have hL : (1728 : ℂ) • qExpansion 1 (ModularForm.discriminant : ℍ → ℂ) =
        qExpansion 1 ((1728 : ℂ) • (CuspForm.discriminant : ℍ → ℂ)) := by
      rw [← CuspForm.coe_discriminant]
      exact (ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL 1728
        CuspForm.discriminant).symm
    rw [hL, h1728_fun, FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_mcast, ModularForm.qExpansion_mcast,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  have hAB : (qExpansion 1 (E₄ : ℍ → ℂ)) ^ 3 - (qExpansion 1 (E₆ : ℍ → ℂ)) ^ 2 =
      (144 : ℂ) • ((5 : ℂ) • A + (7 : ℂ) • B) +
      (1728 : ℂ) • ((100 : ℂ) • A ^ 2 + (8000 : ℂ) • A ^ 3 - (147 : ℂ) • B ^ 2) := by
    rw [hE4, hE6]
    ext n
    simp only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul,
      smul_add, smul_sub, smul_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      map_add, map_sub, PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_one]
    ring
  have hcoeff : (1728 : ℂ) * (qExpansion 1 (ModularForm.discriminant : ℍ → ℂ)).coeff m =
      144 * (5 * A.coeff m + 7 * B.coeff m) +
      1728 * (100 * (A ^ 2).coeff m + 8000 * (A ^ 3).coeff m - 147 * (B ^ 2).coeff m) := by
    have := congr_arg (fun P : PowerSeries ℂ => P.coeff m) (h1728_q.trans hAB)
    simpa only [map_add, map_sub, PowerSeries.coeff_smul, smul_eq_mul] using this
  have hA_int : ∀ n : ℕ, ∃ z : ℤ, A.coeff n = (z : ℂ) := by
    intro n
    by_cases hn : n = 0
    · exact ⟨0, by simp [A, hn]⟩
    · exact ⟨(σ 3 n : ℤ), by simp [A, hn]⟩
  have hB_int : ∀ n : ℕ, ∃ z : ℤ, B.coeff n = (z : ℂ) := by
    intro n
    by_cases hn : n = 0
    · exact ⟨0, by simp [B, hn]⟩
    · exact ⟨(σ 5 n : ℤ), by simp [B, hn]⟩
  have hmul_int : ∀ {P Q : PowerSeries ℂ},
      (∀ n, ∃ z : ℤ, P.coeff n = z) → (∀ n, ∃ z : ℤ, Q.coeff n = z) →
      ∀ n, ∃ z : ℤ, (P * Q).coeff n = z := by
    intro P Q hP hQ n
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    choose fP hfP using hP
    choose fQ hfQ using hQ
    refine ⟨∑ i ∈ Finset.range (n + 1), fP i * fQ (n - i), ?_⟩
    push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [hfP, hfQ]
  have hA2_int : ∃ z : ℤ, (A ^ 2).coeff m = z := by
    rw [pow_two]; exact hmul_int hA_int hA_int m
  have hA3_int : ∃ z : ℤ, (A ^ 3).coeff m = z := by
    rw [pow_succ, pow_two]; exact hmul_int (hmul_int hA_int hA_int) hA_int m
  have hB2_int : ∃ z : ℤ, (B ^ 2).coeff m = z := by
    rw [pow_two]; exact hmul_int hB_int hB_int m
  have hlin_int : ∃ z : ℤ, 5 * A.coeff m + 7 * B.coeff m = 12 * (z : ℂ) := by
    by_cases hm : m = 0
    · exact ⟨0, by simp [A, B, hm]⟩
    · obtain ⟨q, hq⟩ := twelve_dvd_sigma_comb m
      refine ⟨(q : ℤ), ?_⟩
      simp only [A, B, PowerSeries.coeff_mk, hm, ↓reduceIte]
      have hq' : (5 * (σ 3 m : ℂ) + 7 * (σ 5 m : ℂ)) = 12 * (q : ℂ) := by
        exact_mod_cast hq
      exact_mod_cast hq'
  obtain ⟨z1, hz1⟩ := hlin_int
  obtain ⟨z2, hz2⟩ := hA2_int
  obtain ⟨z3, hz3⟩ := hA3_int
  obtain ⟨z4, hz4⟩ := hB2_int
  refine ⟨z1 + 100 * z2 + 8000 * z3 - 147 * z4, ?_⟩
  have h1728_ne : (1728 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h1728_ne
  rw [hcoeff, hz1, hz2, hz3, hz4]
  push_cast
  ring

lemma discriminant_seriesInZInvP (p : ℕ) :
    SeriesInZInvP p (qExpansion 1 (ModularForm.discriminant : ℍ → ℂ)) := by
  intro m
  obtain ⟨a, ha⟩ := discriminant_qExpansion_coeff_int m
  rw [ha]
  exact inZInvP_intCast p a

/-! ### Section 3: Level-1 Sturm integrality -/

lemma exists_four_mul_add_six_mul {w : ℕ} (hw : Even w) (hw4 : 4 ≤ w) :
    ∃ a b : ℕ, 4 * a + 6 * b = w := by
  obtain ⟨m, rfl⟩ := hw
  by_cases hpar : Even m
  · obtain ⟨t, rfl⟩ := hpar
    exact ⟨t, 0, by omega⟩
  · refine ⟨(m - 3) / 2, 1, ?_⟩
    obtain ⟨t, rfl⟩ := Nat.not_even_iff_odd.mp hpar
    omega

lemma levelOne_integral_of_sturm_coeffs {p : ℕ} (w : ℕ) (hw : Even w)
    (T : ModularForm 𝒮ℒ (w : ℤ))
    (hT : ∀ n ≤ w / 12, InZInvP p ((qExpansion 1 (T : ℍ → ℂ)).coeff n)) :
    SeriesInZInvP p (qExpansion 1 (T : ℍ → ℂ)) := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    by_cases hw0 : w = 0
    · subst hw0
      obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const T
      have hq : qExpansion 1 (T : ℍ → ℂ) = c • 1 := by
        have hTf : (T : ℍ → ℂ) = c • ((1 : ModularForm 𝒮ℒ 0) : ℍ → ℂ) := by
          ext z; simp [hc]
        rw [hTf, UpperHalfPlane.qExpansion_smul
          (ModularFormClass.analyticAt_cuspFunction_zero (1 : ModularForm 𝒮ℒ 0) one_pos
            one_mem_strictPeriods_SL) c]
        have h1 : ((1 : ModularForm 𝒮ℒ 0) : ℍ → ℂ) = 1 := by ext z; simp
        rw [h1, UpperHalfPlane.qExpansion_one]
      have hc_in : InZInvP p c := by
        have h0 := hT 0 (by simp)
        simpa [hq] using h0
      rw [hq]
      exact seriesInZInvP_smul hc_in (seriesInZInvP_one p)
    · by_cases hw2 : w = 2
      · subst hw2
        have hzero : T = 0 :=
          rank_zero_iff_forall_zero.mp ModularForm.levelOne_weight_two_rank_zero T
        intro n
        simp [hzero, UpperHalfPlane.qExpansion_zero]
        exact inZInvP_zero p
      · have hw4 : 4 ≤ w := by
          obtain ⟨m, rfl⟩ := hw
          omega
        obtain ⟨a, b, hab⟩ := exists_four_mul_add_six_mul hw hw4
        have habz : (a : ℤ) * 4 + (b : ℤ) * 6 = (w : ℤ) := by omega
        let B : ModularForm 𝒮ℒ (w : ℤ) :=
          ModularForm.mcast habz ((E₄.pow a).mul (E₆.pow b))
        have hBq : qExpansion 1 (B : ℍ → ℂ) =
            (qExpansion 1 (E₄ : ℍ → ℂ)) ^ a * (qExpansion 1 (E₆ : ℍ → ℂ)) ^ b := by
          simp only [B, ModularForm.qExpansion_mcast,
            ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
            ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
        have hB_int : SeriesInZInvP p (qExpansion 1 (B : ℍ → ℂ)) := by
          rw [hBq]
          exact seriesInZInvP_mul (seriesInZInvP_pow (E4_seriesInZInvP p) a)
            (seriesInZInvP_pow (E6_seriesInZInvP p) b)
        have hB0 : (qExpansion 1 (B : ℍ → ℂ)).coeff 0 = 1 := by
          rw [hBq, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow, map_pow,
            ← PowerSeries.coeff_zero_eq_constantCoeff,
            EisensteinSeries.E_qExpansion_coeff_zero (k := 4) (by norm_num) ⟨2, rfl⟩,
            EisensteinSeries.E_qExpansion_coeff_zero (k := 6) (by norm_num) ⟨3, rfl⟩]
          simp
        let c : ℂ := (qExpansion 1 (T : ℍ → ℂ)).coeff 0
        have hc_in : InZInvP p c := hT 0 (Nat.zero_le _)
        let T₁ : ModularForm 𝒮ℒ (w : ℤ) := T - c • B
        have hT₁q : qExpansion 1 (T₁ : ℍ → ℂ) =
            qExpansion 1 (T : ℍ → ℂ) - c • qExpansion 1 (B : ℍ → ℂ) := by
          change qExpansion 1 ((T : ℍ → ℂ) - (c • B : ModularForm 𝒮ℒ (w : ℤ))) = _
          rw [ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
            FunLike.coe_smul,
            ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
        have hT₁0 : (qExpansion 1 (T₁ : ℍ → ℂ)).coeff 0 = 0 := by
          rw [hT₁q, map_sub, PowerSeries.coeff_smul, smul_eq_mul, hB0, mul_one, sub_self]
        have hT₁_bdd : ∀ n ≤ w / 12, InZInvP p ((qExpansion 1 (T₁ : ℍ → ℂ)).coeff n) := by
          intro n hn
          rw [hT₁q, map_sub, PowerSeries.coeff_smul, smul_eq_mul]
          exact inZInvP_sub (hT n hn) (inZInvP_mul hc_in (hB_int n))
        let Q := CuspForm.discriminantEquiv (ModularForm.toCuspForm T₁ hT₁0)
        have hfac : qExpansion 1 (T₁ : ℍ → ℂ) =
            qExpansion 1 (ModularForm.discriminant : ℍ → ℂ) * qExpansion 1 (Q : ℍ → ℂ) :=
          ModularForm.qExpansion_eq_qExpansion_discriminant_mul T₁ hT₁0
        have hQ_int : SeriesInZInvP p (qExpansion 1 (Q : ℍ → ℂ)) := by
          by_cases hw12 : w < 12
          · have hQ0 : Q = 0 :=
              rank_zero_iff_forall_zero.mp (ModularForm.levelOne_neg_weight_rank_zero (by omega)) Q
            intro n
            simp [hQ0, UpperHalfPlane.qExpansion_zero]
            exact inZInvP_zero p
          · have hw12' : 12 ≤ w := Nat.le_of_not_lt hw12
            let w' : ℕ := w - 12
            have hw'eq : (w : ℤ) - 12 = (w' : ℤ) := by omega
            let Q' : ModularForm 𝒮ℒ (w' : ℤ) := ModularForm.mcast hw'eq Q
            have hQ'eq : qExpansion 1 (Q' : ℍ → ℂ) = qExpansion 1 (Q : ℍ → ℂ) := rfl
            rw [← hQ'eq]
            apply ih w' (by omega) (by obtain ⟨m, rfl⟩ := hw; refine ⟨m - 6, by omega⟩) Q'
            have hvan : ∀ k < 1, (qExpansion 1 (ModularForm.discriminant : ℍ → ℂ)).coeff k = 0 := by
              intro k hk
              obtain rfl : k = 0 := by omega
              simpa using CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos
                one_mem_strictPeriods_SL
            have hlead : (qExpansion 1 (ModularForm.discriminant : ℍ → ℂ)).coeff 1 = 1 :=
              ModularForm.discriminant_qExpansion_coeff_one
            have hQU : ∀ m ≤ w' / 12 + 1,
                InZInvP p ((qExpansion 1 (Q' : ℍ → ℂ) *
                  qExpansion 1 (ModularForm.discriminant : ℍ → ℂ)).coeff m) := by
              intro m hm
              rw [mul_comm, hQ'eq, ← hfac]
              exact hT₁_bdd m (by omega)
            exact inZInvP_coeff_of_mul_monic_shift_bdd hvan hlead
              (discriminant_seriesInZInvP p) hQU
        have hT₁_all : SeriesInZInvP p (qExpansion 1 (T₁ : ℍ → ℂ)) := by
          rw [hfac]
          exact seriesInZInvP_mul (discriminant_seriesInZInvP p) hQ_int
        have hTeq : qExpansion 1 (T : ℍ → ℂ) =
            qExpansion 1 (T₁ : ℍ → ℂ) + c • qExpansion 1 (B : ℍ → ℂ) := by
          rw [hT₁q]; abel
        rw [hTeq]
        exact seriesInZInvP_add hT₁_all (seriesInZInvP_smul hc_in hB_int)

/-! ### Section 4: Gamma0(p), the Fricke matrix W_p, and frickeForm -/

lemma neg_one_mem_Gamma0GL (p : ℕ) : (-1 : GL (Fin 2) ℝ) ∈ Gamma0GL p := by
  refine ⟨-1, ?_, ?_⟩
  · simp [CongruenceSubgroup.Gamma0_mem]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.mapGL]

lemma T_mem_Gamma0 (p : ℕ) : ModularGroup.T ∈ CongruenceSubgroup.Gamma0 p := by
  rw [CongruenceSubgroup.Gamma0_mem]
  simp [ModularGroup.T]

lemma one_mem_strictPeriods_Gamma0GL (p : ℕ) : (1 : ℝ) ∈ (Gamma0GL p).strictPeriods := by
  have h := Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem (T_mem_Gamma0 p)
  change (1 : ℝ) ∈ Subgroup.strictPeriods ((CongruenceSubgroup.Gamma0 p : Subgroup SL(2, ℤ)) :
    Subgroup (GL (Fin 2) ℝ))
  rw [h]
  exact AddSubgroup.mem_zmultiples 1

lemma Gamma0GL_le_SL (p : ℕ) : Gamma0GL p ≤ 𝒮ℒ := by
  rintro x ⟨γ, _, rfl⟩
  exact ⟨γ, rfl⟩

def restrictToGamma0 (p : ℕ) {k : ℤ} (f : ModularForm 𝒮ℒ k) : ModularForm (Gamma0GL p) k where
  toFun := f
  slash_action_eq' γ hγ := f.slash_action_eq' γ (Gamma0GL_le_SL p hγ)
  holo' := f.holo'
  bdd_at_cusps' {c} hc := f.bdd_at_cusps' (hc.mono (Gamma0GL_le_SL p))

@[simp]
lemma coe_restrictToGamma0 (p : ℕ) {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    (restrictToGamma0 p f : ℍ → ℂ) = f := rfl

lemma frickeMat_det {p : ℕ} (hp : p.Prime) :
    Matrix.det !![(0 : ℝ), -1; (p : ℝ), 0] = (p : ℝ) := by
  simp [Matrix.det_fin_two]

def frickeGL (p : ℕ) (hp : p.Prime) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(0 : ℝ), -1; (p : ℝ), 0]
    (by rw [frickeMat_det hp]; exact Nat.cast_ne_zero.mpr hp.ne_zero)

lemma frickeGL_val (p : ℕ) (hp : p.Prime) :
    (frickeGL p hp : Matrix (Fin 2) (Fin 2) ℝ) = !![(0 : ℝ), -1; (p : ℝ), 0] := rfl

lemma frickeGL_det (p : ℕ) (hp : p.Prime) : ((frickeGL p hp).det : ℝ) = (p : ℝ) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, frickeGL_val]
  exact frickeMat_det hp

lemma frickeGL_det_pos (p : ℕ) (hp : p.Prime) : 0 < ((frickeGL p hp).det : ℝ) := by
  rw [frickeGL_det p hp]
  exact Nat.cast_pos.mpr hp.pos

lemma frickeGL_inv_val (p : ℕ) (hp : p.Prime) :
    Units.val (frickeGL p hp)⁻¹ =
      !![(0 : ℝ), (p : ℝ)⁻¹; -1, 0] := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hmul : (frickeGL p hp : Matrix (Fin 2) (Fin 2) ℝ) *
      !![(0 : ℝ), (p : ℝ)⁻¹; -1, 0] = 1 := by
    rw [frickeGL_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hp0]
  calc
    Units.val (frickeGL p hp)⁻¹
      = Units.val (frickeGL p hp)⁻¹ *
          ((frickeGL p hp : Matrix (Fin 2) (Fin 2) ℝ) * !![(0 : ℝ), (p : ℝ)⁻¹; -1, 0]) := by
        rw [hmul, Matrix.mul_one]
    _ = !![(0 : ℝ), (p : ℝ)⁻¹; -1, 0] := by
        rw [← Matrix.mul_assoc, show Units.val (frickeGL p hp)⁻¹ *
          (frickeGL p hp : Matrix (Fin 2) (Fin 2) ℝ) = 1 from
            Units.inv_mul (frickeGL p hp), Matrix.one_mul]

lemma conj_frickeGL_Gamma0GL (p : ℕ) (hp : p.Prime) :
    ConjAct.toConjAct (frickeGL p hp)⁻¹ • Gamma0GL p = Gamma0GL p := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hconj : ∀ γ ∈ CongruenceSubgroup.Gamma0 p,
      ∃ γ' ∈ CongruenceSubgroup.Gamma0 p,
        (frickeGL p hp)⁻¹ * Matrix.SpecialLinearGroup.mapGL ℝ γ * frickeGL p hp =
          Matrix.SpecialLinearGroup.mapGL ℝ γ' := by
    intro γ hγ
    have hdiv : (p : ℤ) ∣ γ 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) p).mp hγ
    obtain ⟨c', hc'⟩ := hdiv
    let M : Matrix (Fin 2) (Fin 2) ℤ := !![γ 1 1, -c'; -(p : ℤ) * γ 0 1, γ 0 0]
    have hdet : M.det = 1 := by
      have hγdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
        have h := γ.prop
        rw [Matrix.det_fin_two] at h
        exact h
      rw [hc'] at hγdet
      simp only [M, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons]
      linear_combination hγdet
    refine ⟨⟨M, hdet⟩, ?_, ?_⟩
    · change (M 1 0 : ZMod p) = 0
      simp [M]
    · ext i j
      change (Units.val (frickeGL p hp)⁻¹ *
          (Matrix.SpecialLinearGroup.mapGL ℝ γ : Matrix (Fin 2) (Fin 2) ℝ) *
          (frickeGL p hp : Matrix (Fin 2) (Fin 2) ℝ)) i j =
        ((M i j : ℤ) : ℝ)
      rw [frickeGL_inv_val p hp, frickeGL_val p hp]
      have hc'r : ((γ 1 0 : ℤ) : ℝ) = (p : ℝ) * (c' : ℝ) := by exact_mod_cast hc'
      fin_cases i <;> fin_cases j <;>
        simp [M, Matrix.SpecialLinearGroup.mapGL, Matrix.mul_apply, Matrix.vecMul, dotProduct,
          Fin.sum_univ_two, hc'r] <;>
        (try field_simp [hp0]) <;> ring
  have hsq_comm : ∀ x : GL (Fin 2) ℝ,
      (frickeGL p hp) * x * (frickeGL p hp)⁻¹ = (frickeGL p hp)⁻¹ * x * (frickeGL p hp) := by
    intro x
    ext i j
    change ((frickeGL p hp : Matrix (Fin 2) (Fin 2) ℝ) * (x : Matrix (Fin 2) (Fin 2) ℝ) *
        Units.val (frickeGL p hp)⁻¹) i j =
      (Units.val (frickeGL p hp)⁻¹ * (x : Matrix (Fin 2) (Fin 2) ℝ) *
        (frickeGL p hp : Matrix (Fin 2) (Fin 2) ℝ)) i j
    rw [frickeGL_val p hp, frickeGL_inv_val p hp]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hp0] <;>
      field_simp [hp0] <;> ring
  ext x
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, map_inv, inv_inv, ConjAct.smul_def,
    ConjAct.ofConjAct_toConjAct]
  constructor
  · rintro ⟨γ, hγ, hxeq⟩
    obtain ⟨γ', hγ', hγ'eq⟩ := hconj γ hγ
    have hx : x = (frickeGL p hp)⁻¹ * Matrix.SpecialLinearGroup.mapGL ℝ γ * frickeGL p hp := by
      have := congr_arg (fun y => (frickeGL p hp)⁻¹ * y * frickeGL p hp) hxeq.symm
      simpa [mul_assoc] using this
    rw [hx, hγ'eq]
    exact ⟨γ', hγ', rfl⟩
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨γ', hγ', hγ'eq⟩ := hconj γ hγ
    refine ⟨γ', hγ', ?_⟩
    rw [← hγ'eq, ← hsq_comm]

lemma frickeGL_smul_eq (p : ℕ) (hp : p.Prime) (z : ℍ) :
    frickeGL p hp • z = UpperHalfPlane.ofComplex (-1 / ((p : ℂ) * (z : ℂ))) := by
  have him : 0 < (-1 / ((p : ℂ) * (z : ℂ))).im := by
    have h1 : -1 / ((p : ℂ) * (z : ℂ)) = (-(z : ℂ)⁻¹) / (p : ℂ) := by
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hz0 : (z : ℂ) ≠ 0 := z.ne_zero
      field_simp [hp0, hz0]
    rw [h1, show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im, ← inv_neg]
    exact div_pos z.im_inv_neg_coe_pos (Nat.cast_pos.mpr hp.pos)
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos him,
    UpperHalfPlane.coe_smul_of_det_pos (frickeGL_det_pos p hp)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, frickeGL_val]

lemma frickeGL_denom_eq (p : ℕ) (hp : p.Prime) (z : ℍ) :
    UpperHalfPlane.denom (frickeGL p hp) z = (p : ℂ) * (z : ℂ) := by
  simp [UpperHalfPlane.denom, frickeGL_val]

lemma real_rpow_neg_half_even (p : ℕ) (hp : p.Prime) (m : ℤ) :
    ((Real.rpow (p : ℝ) (-(((2 * m : ℤ) : ℝ)) / 2) : ℝ) : ℂ) = (p : ℂ) ^ (-m) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hexp : -(((2 * m : ℤ) : ℝ)) / 2 = ((-m : ℤ) : ℝ) := by push_cast; ring
  rw [hexp]
  change (((p : ℝ) ^ ((-m : ℤ) : ℝ) : ℝ) : ℂ) = (p : ℂ) ^ (-m)
  rw [Real.rpow_intCast]
  push_cast
  rfl

lemma fricke_eq_smul_slash (p : ℕ) (hp : p.Prime) (m : ℤ) (f : ℍ → ℂ) (z : ℍ) :
    OMA.S_mo_232980.fricke p (2 * m) f z =
      (p : ℂ) ^ (1 - m) * (f ∣[2 * m] frickeGL p hp) z := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  simp only [OMA.S_mo_232980.fricke, ModularForm.slash_apply, UpperHalfPlane.σ,
    frickeGL_det p hp, if_pos hp_pos, ContinuousAlgEquiv.refl_apply,
    abs_of_pos hp_pos, frickeGL_smul_eq p hp z, frickeGL_denom_eq p hp z,
    real_rpow_neg_half_even p hp m, Complex.ofReal_natCast, mul_zpow]
  have hpow : (p : ℂ) ^ (1 - m) * ((p : ℂ) ^ (2 * m - 1) * (p : ℂ) ^ (-(2 * m))) =
      (p : ℂ) ^ (-m) := by
    rw [← zpow_add₀ hp0, ← zpow_add₀ hp0]
    congr 1
    ring
  calc
    (p : ℂ) ^ (-m) * (z : ℂ) ^ (-(2 * m)) *
        f (UpperHalfPlane.ofComplex (-1 / ((p : ℂ) * (z : ℂ))))
      = ((p : ℂ) ^ (1 - m) * ((p : ℂ) ^ (2 * m - 1) * (p : ℂ) ^ (-(2 * m)))) *
          (z : ℂ) ^ (-(2 * m)) * f (UpperHalfPlane.ofComplex (-1 / ((p : ℂ) * (z : ℂ)))) := by
        rw [hpow]
    _ = (p : ℂ) ^ (1 - m) *
        (f (UpperHalfPlane.ofComplex (-1 / ((p : ℂ) * (z : ℂ)))) * (p : ℂ) ^ (2 * m - 1) *
          ((p : ℂ) ^ (-(2 * m)) * (z : ℂ) ^ (-(2 * m)))) := by ring

def frickeForm (p : ℕ) (hp : p.Prime) (m : ℤ) (f : ModularForm (Gamma0GL p) (2 * m)) :
    ModularForm (Gamma0GL p) (2 * m) :=
  ((p : ℂ) ^ (1 - m)) • ModularForm.copy (ModularForm.translate f (frickeGL p hp))
    (⇑(ModularForm.translate f (frickeGL p hp))) rfl (conj_frickeGL_Gamma0GL p hp).symm

lemma coe_frickeForm (p : ℕ) (hp : p.Prime) (m : ℤ) (f : ModularForm (Gamma0GL p) (2 * m)) :
    (frickeForm p hp m f : ℍ → ℂ) = OMA.S_mo_232980.fricke p (2 * m) f := by
  ext z
  simp only [frickeForm, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  change (p : ℂ) ^ (1 - m) * (⇑f ∣[2 * m] frickeGL p hp) z =
    OMA.S_mo_232980.fricke p (2 * m) f z
  exact (fricke_eq_smul_slash p hp m f z).symm

/-! ### Section 5: Delta(p * z) and its q-expansion -/

def mulPrimeH (p : ℕ) (hp : p.Prime) (z : ℍ) : ℍ :=
  ⟨(p : ℂ) * (z : ℂ), by
    simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hp.pos) z.im_pos⟩

lemma coe_mulPrimeH (p : ℕ) (hp : p.Prime) (z : ℍ) :
    ((mulPrimeH p hp z : ℍ) : ℂ) = (p : ℂ) * (z : ℂ) := rfl

lemma discriminant_neg_inv (z : ℍ) :
    ModularForm.discriminant (UpperHalfPlane.ofComplex (-1 / (z : ℂ))) =
      (z : ℂ) ^ 12 * ModularForm.discriminant z := by
  have hS := congr_fun ModularForm.discriminant_S_invariant z
  rw [ModularForm.SL_slash_apply, UpperHalfPlane.modular_S_smul, ModularGroup.denom_S] at hS
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have h1 : ModularGroup.S • z = UpperHalfPlane.ofComplex (-1 / (z : ℂ)) := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.ofComplex_apply_of_im_pos
      (by simpa [neg_div, one_div] using z.im_inv_neg_coe_pos)]
    simp [neg_div, one_div]
  rw [← UpperHalfPlane.modular_S_smul, h1] at hS
  have h2 : ModularForm.discriminant (UpperHalfPlane.ofComplex (-1 / (z : ℂ))) *
      ((z : ℂ) ^ 12)⁻¹ = ModularForm.discriminant z := by
    simpa [_root_.zpow_neg, zpow_ofNat] using hS
  calc
    ModularForm.discriminant (UpperHalfPlane.ofComplex (-1 / (z : ℂ)))
      = (ModularForm.discriminant (UpperHalfPlane.ofComplex (-1 / (z : ℂ))) *
          ((z : ℂ) ^ 12)⁻¹) * (z : ℂ) ^ 12 := by
        rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero 12 hz), mul_one]
    _ = (z : ℂ) ^ 12 * ModularForm.discriminant z := by rw [h2]; ring

lemma fricke_discriminant (p : ℕ) (hp : p.Prime) (z : ℍ) :
    OMA.S_mo_232980.fricke p 12 ModularForm.discriminant z =
      (p : ℂ) ^ 6 * ModularForm.discriminant (mulPrimeH p hp z) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hz0 : (z : ℂ) ≠ 0 := z.ne_zero
  have h12 : (12 : ℤ) = 2 * 6 := by decide
  rw [OMA.S_mo_232980.fricke, h12, real_rpow_neg_half_even p hp 6]
  have hinv := discriminant_neg_inv (mulPrimeH p hp z)
  rw [coe_mulPrimeH] at hinv
  rw [hinv]
  have hmul : (p : ℂ) ^ (-6 : ℤ) * (z : ℂ) ^ (-(2 * 6 : ℤ)) * ((p : ℂ) * (z : ℂ)) ^ 12 =
      (p : ℂ) ^ 6 := by
    rw [mul_pow, show (-(2 * 6 : ℤ)) = (-12 : ℤ) by decide, _root_.zpow_neg, _root_.zpow_neg,
      zpow_ofNat, zpow_ofNat]
    field_simp [hp0, hz0]
  calc
    (p : ℂ) ^ (-6 : ℤ) * (z : ℂ) ^ (-(2 * 6 : ℤ)) *
        (((p : ℂ) * (z : ℂ)) ^ 12 * ModularForm.discriminant (mulPrimeH p hp z))
      = ((p : ℂ) ^ (-6 : ℤ) * (z : ℂ) ^ (-(2 * 6 : ℤ)) * ((p : ℂ) * (z : ℂ)) ^ 12) *
          ModularForm.discriminant (mulPrimeH p hp z) := by ring
    _ = (p : ℂ) ^ 6 * ModularForm.discriminant (mulPrimeH p hp z) := by rw [hmul]

def deltaGamma0 (p : ℕ) : ModularForm (Gamma0GL p) 12 :=
  restrictToGamma0 p (CuspForm.discriminant : ModularForm 𝒮ℒ 12)

def deltaPForm (p : ℕ) (hp : p.Prime) : ModularForm (Gamma0GL p) 12 :=
  ((p : ℂ) ^ (-6 : ℤ)) • frickeForm p hp 6 (deltaGamma0 p)

lemma coe_deltaPForm (p : ℕ) (hp : p.Prime) (z : ℍ) :
    (deltaPForm p hp : ℍ → ℂ) z = ModularForm.discriminant (mulPrimeH p hp z) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  simp only [deltaPForm, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [congr_fun (coe_frickeForm p hp 6 (deltaGamma0 p)) z]
  have hd : (deltaGamma0 p : ℍ → ℂ) = ModularForm.discriminant := rfl
  rw [hd, show (2 * 6 : ℤ) = 12 by decide, fricke_discriminant p hp z, ← mul_assoc,
    _root_.zpow_neg, zpow_ofNat, inv_mul_cancel₀ (pow_ne_zero 6 hp0), one_mul]

lemma qParam_mulPrimeH (p : ℕ) (hp : p.Prime) (z : ℍ) (m : ℕ) :
    Periodic.qParam 1 (mulPrimeH p hp z : ℂ) ^ m = Periodic.qParam 1 (z : ℂ) ^ (p * m) := by
  simp only [Periodic.qParam, ofReal_one, div_one, coe_mulPrimeH, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma qExpansion_deltaP_coeff (p : ℕ) (hp : p.Prime) (n : ℕ) :
    (qExpansion 1 (deltaPForm p hp : ℍ → ℂ)).coeff n =
      if p ∣ n then (qExpansion 1 (ModularForm.discriminant : ℍ → ℂ)).coeff (n / p) else 0 := by
  let c : ℕ → ℂ := fun n =>
    if p ∣ n then (qExpansion 1 (ModularForm.discriminant : ℍ → ℂ)).coeff (n / p) else 0
  symm
  refine ModularFormClass.qExpansion_coeff_unique one_pos (one_mem_strictPeriods_Gamma0GL p)
    (c := c) (f := deltaPForm p hp) ?_ n
  intro τ
  have hΔ := ModularForm.hasSum_qExpansion (f := CuspForm.discriminant) one_pos
    one_mem_strictPeriods_SL (mulPrimeH p hp τ)
  have hinj : Function.Injective (fun m : ℕ => p * m) := mul_right_injective₀ hp.ne_zero
  have hcomp : HasSum (fun n : ℕ => c n • Periodic.qParam 1 (τ : ℂ) ^ n)
      (ModularForm.discriminant (mulPrimeH p hp τ)) := by
    rw [← hinj.hasSum_iff (f := fun n : ℕ => c n • Periodic.qParam 1 (τ : ℂ) ^ n)]
    · convert hΔ using 1
      · ext m
        simp only [Function.comp_apply, c, dvd_mul_right, ↓reduceIte,
          Nat.mul_div_cancel_left m hp.pos, smul_eq_mul, qParam_mulPrimeH p hp τ m,
          CuspForm.coe_discriminant]
      · rfl
    · intro k hk
      have hndvd : ¬ p ∣ k := by
        rintro ⟨m, rfl⟩
        exact hk ⟨m, rfl⟩
      simp [c, hndvd]
  simpa only [coe_deltaPForm p hp τ] using hcomp

lemma qExpansion_deltaP_pow_vanish (p : ℕ) (hp : p.Prime) (r : ℕ) :
    ∀ k < p * r, ((qExpansion 1 (deltaPForm p hp : ℍ → ℂ)) ^ r).coeff k = 0 := by
  induction r with
  | zero => intro k hk; omega
  | succ r ih =>
    intro k hk
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_eq_zero
    intro i hi
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases h1 : i < p * r
    · rw [ih i h1, zero_mul]
    · have h2 : k - i < p := by
        have hmul : p * (r + 1) = p * r + p := by ring
        omega
      have hcoeff : (qExpansion 1 (deltaPForm p hp : ℍ → ℂ)).coeff (k - i) = 0 := by
        rw [qExpansion_deltaP_coeff p hp (k - i)]
        by_cases hx2 : k - i = 0
        · rw [hx2]
          simp only [dvd_zero, ↓reduceIte, Nat.zero_div]
          simpa using CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos
            one_mem_strictPeriods_SL
        · have hndvd : ¬ p ∣ k - i := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hx2) h2
          simp [hndvd]
      rw [hcoeff, mul_zero]

lemma qExpansion_deltaP_pow_lead (p : ℕ) (hp : p.Prime) (r : ℕ) :
    ((qExpansion 1 (deltaPForm p hp : ℍ → ℂ)) ^ r).coeff (p * r) = 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hmem : p * r ∈ Finset.range (p * (r + 1) + 1) := by
      simp only [Finset.mem_range]
      nlinarith [hp.pos]
    rw [Finset.sum_eq_single (p * r)]
    · have hsub : p * (r + 1) - p * r = p := by rw [Nat.mul_succ]; omega
      rw [hsub, ih, one_mul, qExpansion_deltaP_coeff p hp p, if_pos dvd_rfl,
        Nat.div_self hp.pos, ModularForm.discriminant_qExpansion_coeff_one]
    · intro b hb hne
      by_cases hlt : b < p * r
      · rw [qExpansion_deltaP_pow_vanish p hp r b hlt, zero_mul]
      · have hgt : p * r < b := lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne)
        have hltp : p * (r + 1) - b < p := by
          have hmul : p * (r + 1) = p * r + p := by ring
          have hp_pos : 0 < p := hp.pos
          omega
        have hzero : (qExpansion 1 (deltaPForm p hp : ℍ → ℂ)).coeff (p * (r + 1) - b) = 0 := by
          rw [qExpansion_deltaP_coeff p hp]
          by_cases hz : p * (r + 1) - b = 0
          · rw [hz, if_pos (dvd_zero p), Nat.zero_div]
            simpa using CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos
              one_mem_strictPeriods_SL
          · rw [if_neg (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hz) hltp)]
        rw [hzero, mul_zero]
    · intro hnot; exact absurd hmem hnot

lemma deltaPForm_seriesInZInvP (p : ℕ) (hp : p.Prime) :
    SeriesInZInvP p (qExpansion 1 (deltaPForm p hp : ℍ → ℂ)) := by
  intro n
  rw [qExpansion_deltaP_coeff p hp n]
  split_ifs
  · exact discriminant_seriesInZInvP p (n / p)
  · exact inZInvP_zero p

/-! ### Section 6: Coset decomposition of SL(2, Z) / Gamma0(p) and trace formula -/

def cosetRepSL (j : ℕ) : SL(2, ℤ) :=
  (ModularGroup.S * ModularGroup.T ^ (j : ℤ))⁻¹

lemma cosetRepSL_inv (j : ℕ) : (cosetRepSL j)⁻¹ = ModularGroup.S * ModularGroup.T ^ (j : ℤ) :=
  inv_inv _

lemma S_mul_T_zpow_matrix (j : ℤ) :
    ((ModularGroup.S * ModularGroup.T ^ j : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![0, -1; 1, j] := by
  rw [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow]
  ext i j'
  fin_cases i <;> fin_cases j' <;> simp [ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]

def cosetMap (p : ℕ) : Option (Fin p) → 𝒮ℒ ⧸ (Gamma0GL p).subgroupOf 𝒮ℒ
  | none => QuotientGroup.mk ⟨Matrix.SpecialLinearGroup.mapGL ℝ 1, ⟨1, rfl⟩⟩
  | some j =>
      QuotientGroup.mk ⟨Matrix.SpecialLinearGroup.mapGL ℝ (cosetRepSL j.1), ⟨cosetRepSL j.1, rfl⟩⟩

lemma cosetMap_bijective (p : ℕ) (hp : p.Prime) : Function.Bijective (cosetMap p) := by
  have : Fact p.Prime := ⟨hp⟩
  let toSL : SL(2, ℤ) → 𝒮ℒ := fun γ => ⟨Matrix.SpecialLinearGroup.mapGL ℝ γ, ⟨γ, rfl⟩⟩
  have hmem_iff : ∀ γ₁ γ₂ : SL(2, ℤ),
      (QuotientGroup.mk (toSL γ₁) : 𝒮ℒ ⧸ (Gamma0GL p).subgroupOf 𝒮ℒ) =
        QuotientGroup.mk (toSL γ₂) ↔ (γ₁⁻¹ * γ₂) ∈ CongruenceSubgroup.Gamma0 p := by
    intro γ₁ γ₂
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    change (Matrix.SpecialLinearGroup.mapGL ℝ γ₁)⁻¹ *
        Matrix.SpecialLinearGroup.mapGL ℝ γ₂ ∈ Gamma0GL p ↔ _
    rw [← map_inv, ← map_mul]
    constructor
    · rintro ⟨γ, hγ, h⟩
      have heq := Matrix.SpecialLinearGroup.mapGL_injective h
      rwa [← heq]
    · intro h
      exact ⟨γ₁⁻¹ * γ₂, h, rfl⟩
  have hmul10 : ∀ (j : ℕ) (γ : SL(2, ℤ)),
      (((cosetRepSL j)⁻¹ * γ : SL(2, ℤ)) 1 0 : ZMod p) =
        (γ 0 0 : ZMod p) + (j : ZMod p) * (γ 1 0 : ZMod p) := by
    intro j γ
    rw [cosetRepSL_inv]
    have hmat : (((ModularGroup.S * ModularGroup.T ^ (j : ℤ)) * γ : SL(2, ℤ)) :
        Matrix (Fin 2) (Fin 2) ℤ) 1 0 = γ 0 0 + (j : ℤ) * γ 1 0 := by
      rw [Matrix.SpecialLinearGroup.coe_mul, S_mul_T_zpow_matrix]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hmat]
    push_cast
    rfl
  constructor
  · intro x y hxy
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some j =>
        change QuotientGroup.mk (toSL 1) = QuotientGroup.mk (toSL (cosetRepSL j.1)) at hxy
        rw [hmem_iff] at hxy
        have h1 : (cosetRepSL j.1)⁻¹ ∈ CongruenceSubgroup.Gamma0 p := by
          simpa using Subgroup.inv_mem _ hxy
        rw [CongruenceSubgroup.Gamma0_mem, cosetRepSL_inv] at h1
        have h10 : (((ModularGroup.S * ModularGroup.T ^ (j.1 : ℤ) : SL(2, ℤ)) :
            Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ZMod p) = 1 := by
          rw [S_mul_T_zpow_matrix]; simp
        exact absurd (h10.symm.trans h1) one_ne_zero
    | some j₁ =>
      cases y with
      | none =>
        change QuotientGroup.mk (toSL (cosetRepSL j₁.1)) = QuotientGroup.mk (toSL 1) at hxy
        rw [hmem_iff] at hxy
        rw [mul_one, CongruenceSubgroup.Gamma0_mem, cosetRepSL_inv] at hxy
        have h10 : (((ModularGroup.S * ModularGroup.T ^ (j₁.1 : ℤ) : SL(2, ℤ)) :
            Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ZMod p) = 1 := by
          rw [S_mul_T_zpow_matrix]; simp
        exact absurd (h10.symm.trans hxy) one_ne_zero
      | some j₂ =>
        change QuotientGroup.mk (toSL (cosetRepSL j₁.1)) =
          QuotientGroup.mk (toSL (cosetRepSL j₂.1)) at hxy
        rw [hmem_iff, CongruenceSubgroup.Gamma0_mem] at hxy
        have hinv2 : ((cosetRepSL j₂.1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
            !![(j₂.1 : ℤ), 1; -1, 0] := by
          rw [cosetRepSL, Matrix.SpecialLinearGroup.SL2_inv_expl]
          simp only [S_mul_T_zpow_matrix]
          ext i k
          fin_cases i <;> fin_cases k <;> simp
        have h10 : ((((cosetRepSL j₁.1)⁻¹ * cosetRepSL j₂.1 : SL(2, ℤ)) :
            Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ZMod p) = (j₂.1 : ZMod p) - (j₁.1 : ZMod p) := by
          rw [hmul10 j₁.1 (cosetRepSL j₂.1)]
          have h00 : (cosetRepSL j₂.1) 0 0 = (j₂.1 : ℤ) := by
            simpa using congr_fun₂ hinv2 0 0
          have h10' : (cosetRepSL j₂.1) 1 0 = -1 := by
            simpa using congr_fun₂ hinv2 1 0
          rw [h00, h10']
          push_cast
          ring
        have hsub : (j₂.1 : ZMod p) = (j₁.1 : ZMod p) := sub_eq_zero.mp (h10.symm.trans hxy)
        have hmod : j₂.1 % p = j₁.1 % p := by
          have := congr_arg ZMod.val hsub
          simpa [ZMod.val_natCast] using this
        rw [Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2] at hmod
        exact congr_arg some (Fin.ext hmod.symm)
  · intro q
    refine Quotient.inductionOn' q fun x => ?_
    obtain ⟨γ, hγ⟩ := x.2
    have hsub : x = toSL γ := Subtype.ext hγ.symm
    rw [hsub]
    by_cases hc : (γ 1 0 : ZMod p) = 0
    · refine ⟨none, ?_⟩
      change QuotientGroup.mk (toSL 1) = QuotientGroup.mk (toSL γ)
      rw [hmem_iff, inv_one, one_mul, CongruenceSubgroup.Gamma0_mem]
      exact hc
    · let r : ZMod p := -(γ 0 0 : ZMod p) * (γ 1 0 : ZMod p)⁻¹
      refine ⟨some ⟨r.val, ZMod.val_lt r⟩, ?_⟩
      change QuotientGroup.mk (toSL (cosetRepSL r.val)) = QuotientGroup.mk (toSL γ)
      rw [hmem_iff, CongruenceSubgroup.Gamma0_mem, hmul10, ZMod.natCast_zmod_val]
      simp [r, mul_assoc, inv_mul_cancel₀ hc]

def cosetEquiv (p : ℕ) (hp : p.Prime) :
    Option (Fin p) ≃ 𝒮ℒ ⧸ (Gamma0GL p).subgroupOf 𝒮ℒ :=
  Equiv.ofBijective (cosetMap p) (cosetMap_bijective p hp)

lemma cosetEquiv_none (p : ℕ) (hp : p.Prime) :
    cosetEquiv p hp none =
      QuotientGroup.mk ⟨Matrix.SpecialLinearGroup.mapGL ℝ 1, ⟨1, rfl⟩⟩ := rfl

lemma cosetEquiv_some (p : ℕ) (hp : p.Prime) (j : Fin p) :
    cosetEquiv p hp (some j) =
      QuotientGroup.mk
        ⟨Matrix.SpecialLinearGroup.mapGL ℝ (cosetRepSL j.1), ⟨cosetRepSL j.1, rfl⟩⟩ := rfl

def divShift (p : ℕ) (hp : p.Prime) (z : ℍ) (j : ℕ) : ℍ :=
  ⟨((z : ℂ) + (j : ℂ)) / (p : ℂ), by
    rw [show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
    simpa using div_pos z.im_pos (Nat.cast_pos.mpr hp.pos)⟩

lemma coe_divShift (p : ℕ) (hp : p.Prime) (z : ℍ) (j : ℕ) :
    ((divShift p hp z j : ℍ) : ℂ) = ((z : ℂ) + (j : ℂ)) / (p : ℂ) := rfl

lemma fricke_slash_ST_pow (p : ℕ) (hp : p.Prime) (m : ℤ) (F : ℍ → ℂ) (j : ℕ) (z : ℍ) :
    (OMA.S_mo_232980.fricke p (2 * m) F ∣[2 * m] (ModularGroup.S * ModularGroup.T ^ (j : ℤ))) z =
      (p : ℂ) ^ (-m) * F (divShift p hp z j) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hzj : (z : ℂ) + (j : ℂ) ≠ 0 := by
    intro h
    have him := congr_arg Complex.im h
    simp only [Complex.add_im, Complex.natCast_im, add_zero, Complex.zero_im] at him
    exact z.im_pos.ne' him
  rw [ModularForm.SL_slash_apply]
  let γ : SL(2, ℤ) := ModularGroup.S * ModularGroup.T ^ (j : ℤ)
  have hγ_mat : ((Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(0 : ℝ), -1; 1, (j : ℝ)] := by
    rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    change ((γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) = _
    rw [show (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, (j : ℤ)] from S_mul_T_zpow_matrix (j : ℤ)]
    ext i k; fin_cases i <;> fin_cases k <;> simp
  have hden : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z =
      (z : ℂ) + (j : ℂ) := by
    simp [UpperHalfPlane.denom, hγ_mat]
  have hsmul : ((γ • z : ℍ) : ℂ) = -1 / ((z : ℂ) + (j : ℂ)) := by
    change ((Matrix.SpecialLinearGroup.mapGL ℝ γ • z : ℍ) : ℂ) = _
    rw [UpperHalfPlane.coe_smul_of_det_pos (by simp)]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, hγ_mat]
  change OMA.S_mo_232980.fricke p (2 * m) F (γ • z) *
      UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z ^ (-(2 * m)) = _
  rw [hden, OMA.S_mo_232980.fricke, real_rpow_neg_half_even p hp m, hsmul]
  have harg : UpperHalfPlane.ofComplex
      (-1 / ((p : ℂ) * (-1 / ((z : ℂ) + (j : ℂ))))) = divShift p hp z j := by
    apply UpperHalfPlane.ext
    have hsimp : -1 / ((p : ℂ) * (-1 / ((z : ℂ) + (j : ℂ)))) = ((z : ℂ) + (j : ℂ)) / (p : ℂ) := by
      field_simp [hp0, hzj]
    have him : 0 < (((z : ℂ) + (j : ℂ)) / (p : ℂ)).im := (divShift p hp z j).im_pos
    rw [hsimp, UpperHalfPlane.ofComplex_apply_of_im_pos him]
    rfl
  rw [harg]
  have hpow : (-1 / ((z : ℂ) + (j : ℂ))) ^ (-(2 * m)) * ((z : ℂ) + (j : ℂ)) ^ (-(2 * m)) = 1 := by
    rw [← mul_zpow]
    have hmul : -1 / ((z : ℂ) + (j : ℂ)) * ((z : ℂ) + (j : ℂ)) = -1 := by
      field_simp [hzj]
    rw [hmul, show (-(2 * m) : ℤ) = 2 * (-m) by ring, _root_.zpow_mul,
      show ((-1 : ℂ) ^ (2 : ℤ)) = 1 by norm_num, _root_.one_zpow]
  calc
    (p : ℂ) ^ (-m) * (-1 / ((z : ℂ) + (j : ℂ))) ^ (-(2 * m)) * F (divShift p hp z j) *
        ((z : ℂ) + (j : ℂ)) ^ (-(2 * m))
      = (p : ℂ) ^ (-m) *
          ((-1 / ((z : ℂ) + (j : ℂ))) ^ (-(2 * m)) * ((z : ℂ) + (j : ℂ)) ^ (-(2 * m))) *
          F (divShift p hp z j) := by ring
    _ = (p : ℂ) ^ (-m) * F (divShift p hp z j) := by rw [hpow, mul_one]

lemma trace_frickeForm_apply (p : ℕ) [NeZero p] (hp : p.Prime) (m : ℤ)
    (F : ModularForm (Gamma0GL p) (2 * m)) (z : ℍ) :
    (ModularForm.trace 𝒮ℒ (frickeForm p hp m F)) z =
      frickeForm p hp m F z + (p : ℂ) ^ (-m) * ∑ j : Fin p, F (divShift p hp z j.1) := by
  set H := frickeForm p hp m F
  rw [ModularForm.coe_trace]
  simp only [Finset.sum_apply]
  let _ : Fintype (𝒮ℒ ⧸ (Gamma0GL p).subgroupOf 𝒮ℒ) :=
    Fintype.ofFinite (𝒮ℒ ⧸ (Gamma0GL p).subgroupOf 𝒮ℒ)
  rw [← Equiv.sum_comp (cosetEquiv p hp)]
  rw [Fintype.sum_option]
  have hnone : SlashInvariantForm.quotientFunc H (cosetEquiv p hp none) z = H z := by
    rw [cosetEquiv_none]
    change ((H : ℍ → ℂ) ∣[2 * m] (Matrix.SpecialLinearGroup.mapGL ℝ 1)⁻¹) z = H z
    simp
  have hsome : ∀ j : Fin p,
      SlashInvariantForm.quotientFunc H (cosetEquiv p hp (some j)) z =
        (p : ℂ) ^ (-m) * F (divShift p hp z j.1) := by
    intro j
    rw [cosetEquiv_some]
    change ((H : ℍ → ℂ) ∣[2 * m] (Matrix.SpecialLinearGroup.mapGL ℝ (cosetRepSL j.1))⁻¹) z = _
    rw [← map_inv, cosetRepSL_inv]
    change ((H : ℍ → ℂ) ∣[2 * m] (ModularGroup.S * ModularGroup.T ^ (j.1 : ℤ))) z = _
    rw [coe_frickeForm]
    exact fricke_slash_ST_pow p hp m F j.1 z
  rw [hnone]
  simp_rw [hsome]
  rw [Finset.mul_sum]

/-! ### Section 7: q-expansion of the U_p sum -/

lemma sum_roots_of_unity (p : ℕ) (hp : p.Prime) (k : ℕ) :
    (∑ j : Fin p, Complex.exp (2 * π * I * (k : ℂ) * (j.1 : ℂ) / (p : ℂ))) =
      if p ∣ k then (p : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * π * I * (k : ℂ) / (p : ℂ))
  have hterm : ∀ j : Fin p,
      Complex.exp (2 * π * I * (k : ℂ) * (j.1 : ℂ) / (p : ℂ)) = ζ ^ j.1 := by
    intro j
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm, Fin.sum_univ_eq_sum_range]
  by_cases hdvd : p ∣ k
  · obtain ⟨q, rfl⟩ := hdvd
    have hζ : ζ = 1 := by
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have harg : 2 * π * I * ((p * q : ℕ) : ℂ) / (p : ℂ) = (q : ℂ) * (2 * π * I) := by
        push_cast; field_simp [hp0]
      change Complex.exp (2 * π * I * ((p * q : ℕ) : ℂ) / (p : ℂ)) = 1
      rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    simp [hζ]
  · rw [if_neg hdvd]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have h2pi : (2 * π * I : ℂ) ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hkn : (k : ℂ) = (n : ℂ) * (p : ℂ) := by
        have hmul : (2 * π * I) * ((k : ℂ) / (p : ℂ)) = (2 * π * I) * (n : ℂ) := by
          linear_combination hn
        have hdiv := mul_left_cancel₀ h2pi hmul
        exact (div_eq_iff hp0).mp hdiv
      have hkn_int : (k : ℤ) = n * (p : ℤ) := by exact_mod_cast hkn
      have hdvdz : (p : ℤ) ∣ (k : ℤ) := ⟨n, by linarith⟩
      exact hdvd (Int.natCast_dvd_natCast.mp hdvdz)
    rw [geom_sum_eq hζ_ne]
    have hζp : ζ ^ p = 1 := by
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      rw [← Complex.exp_nat_mul]
      have harg : (p : ℂ) * (2 * π * I * (k : ℂ) / (p : ℂ)) = (k : ℂ) * (2 * π * I) := by
        field_simp [hp0]
      rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    rw [hζp, sub_self, zero_div]

lemma qExpansion_sumShift_coeff (p : ℕ) (hp : p.Prime) (m : ℤ)
    (F : ModularForm (Gamma0GL p) (2 * m)) (n : ℕ) :
    (qExpansion 1 (fun z : ℍ => ∑ j : Fin p, F (divShift p hp z j.1))).coeff n =
      (p : ℂ) * (qExpansion 1 (F : ℍ → ℂ)).coeff (p * n) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let H := frickeForm p hp m F
  let T := ModularForm.trace 𝒮ℒ H
  let SForm : ModularForm (Gamma0GL p) (2 * m) :=
    ((p : ℂ) ^ m) • (restrictToGamma0 p T - H)
  have hScoe : (SForm : ℍ → ℂ) = fun z : ℍ => ∑ j : Fin p, F (divShift p hp z j.1) := by
    ext z
    simp only [SForm, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, _root_.sub_apply,
      coe_restrictToGamma0, T, H]
    rw [trace_frickeForm_apply p hp m F z, add_sub_cancel_left, ← mul_assoc,
      ← zpow_add₀ hp0, add_neg_cancel, zpow_zero, one_mul]
  rw [← hScoe]
  symm
  refine ModularFormClass.qExpansion_coeff_unique one_pos (one_mem_strictPeriods_Gamma0GL p)
    (c := fun r => (p : ℂ) * (qExpansion 1 (F : ℍ → ℂ)).coeff (p * r)) (f := SForm) ?_ n
  intro τ
  rw [hScoe]
  have hEach : ∀ j : Fin p,
      HasSum (fun k : ℕ => (qExpansion 1 (F : ℍ → ℂ)).coeff k *
          Periodic.qParam 1 (divShift p hp τ j.1 : ℂ) ^ k)
        (F (divShift p hp τ j.1)) :=
    fun j => ModularForm.hasSum_qExpansion (f := F) one_pos (one_mem_strictPeriods_Gamma0GL p)
      (divShift p hp τ j.1)
  have hSum := hasSum_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) => hEach j
  have hterm : ∀ k : ℕ,
      (∑ j : Fin p, (qExpansion 1 (F : ℍ → ℂ)).coeff k *
        Periodic.qParam 1 (divShift p hp τ j.1 : ℂ) ^ k) =
      if p ∣ k then
        ((p : ℂ) * (qExpansion 1 (F : ℍ → ℂ)).coeff k) •
          Periodic.qParam 1 (τ : ℂ) ^ (k / p)
      else 0 := by
    intro k
    have hqpow : ∀ j : Fin p,
        Periodic.qParam 1 (divShift p hp τ j.1 : ℂ) ^ k =
          Complex.exp (2 * π * I * (k : ℂ) * (τ : ℂ) / (p : ℂ)) *
          Complex.exp (2 * π * I * (k : ℂ) * (j.1 : ℂ) / (p : ℂ)) := by
      intro j
      simp only [Periodic.qParam, ofReal_one, div_one, coe_divShift, ← Complex.exp_nat_mul,
        ← Complex.exp_add]
      congr 1
      ring
    simp_rw [hqpow, ← mul_assoc, ← Finset.mul_sum, sum_roots_of_unity p hp k]
    split_ifs with hdvd
    · obtain ⟨q, rfl⟩ := hdvd
      rw [Nat.mul_div_cancel_left q hp.pos, smul_eq_mul]
      have hexp : Complex.exp (2 * π * I * ((p * q : ℕ) : ℂ) * (τ : ℂ) / (p : ℂ)) =
          Periodic.qParam 1 (τ : ℂ) ^ q := by
        simp only [Periodic.qParam, ofReal_one, div_one, ← Complex.exp_nat_mul]
        congr 1
        push_cast
        field_simp [hp0]
      rw [hexp]
      ring
    · simp
  simp_rw [hterm] at hSum
  have hinj : Function.Injective (fun r : ℕ => p * r) := mul_right_injective₀ hp.ne_zero
  rw [← hinj.hasSum_iff] at hSum
  · convert hSum using 1
    ext r
    simp only [Function.comp_apply, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left r hp.pos]
  · intro k hk
    have hndvd : ¬ p ∣ k := by
      rintro ⟨r, rfl⟩
      exact hk ⟨r, rfl⟩
    simp [hndvd]

/-! ### Section 8: Main theorem -/

lemma main_even (p : ℕ) (hp : p.Prime) (k₀ : ℤ)
    (f : ModularForm (Gamma0GL p) (2 * k₀))
    (hf : OMA.S_mo_232980.hasIntegralExpansionAwayFrom p f) :
    OMA.S_mo_232980.hasIntegralExpansionAwayFrom p (OMA.S_mo_232980.fricke p (2 * k₀) f) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let r : ℕ := (2 * k₀).natAbs + 1
  let w : ℕ := (2 * k₀ + 12 * (r : ℤ)).toNat
  have hw_nonneg : 0 ≤ 2 * k₀ + 12 * (r : ℤ) := by omega
  have hw_cast : (w : ℤ) = 2 * k₀ + 12 * (r : ℤ) := Int.toNat_of_nonneg hw_nonneg
  have hw_even : Even w := by
    refine ⟨(k₀ + 6 * (r : ℤ)).toNat, ?_⟩
    omega
  let m : ℤ := k₀ + 6 * (r : ℤ)
  have h2m : 2 * m = (w : ℤ) := by omega
  have hpr : w / 12 < p * r := by
    have hp2 : 2 ≤ p := hp.two_le
    have hr1 : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le _)
    have hw_le : w ≤ 13 * r := by omega
    exact Nat.div_lt_of_lt_mul (by nlinarith)
  have hf_int : SeriesInZInvP p (qExpansion 1 (f : ℍ → ℂ)) := hf
  have hweightF : 2 * k₀ + (r : ℤ) * 12 = 2 * m := by ring
  let F : ModularForm (Gamma0GL p) (2 * m) :=
    ModularForm.mcast hweightF (f.mul ((deltaGamma0 p).pow r))
  have hFq : qExpansion 1 (F : ℍ → ℂ) =
      qExpansion 1 (f : ℍ → ℂ) * (qExpansion 1 (ModularForm.discriminant : ℍ → ℂ)) ^ r := by
    simp only [F, ModularForm.qExpansion_mcast,
      ModularForm.qExpansion_mul one_pos (one_mem_strictPeriods_Gamma0GL p),
      ModularForm.qExpansion_pow one_pos (one_mem_strictPeriods_Gamma0GL p)]
    rfl
  have hF_int : SeriesInZInvP p (qExpansion 1 (F : ℍ → ℂ)) := by
    rw [hFq]
    exact seriesInZInvP_mul hf_int (seriesInZInvP_pow (discriminant_seriesInZInvP p) r)
  let g : ModularForm (Gamma0GL p) (2 * k₀) := frickeForm p hp k₀ f
  let H : ModularForm (Gamma0GL p) (2 * m) := frickeForm p hp m F
  have hH_eq_mul : (H : ℍ → ℂ) =
      ((p : ℂ) ^ (6 * r)) • (g.mul ((deltaPForm p hp).pow r) : ModularForm (Gamma0GL p) _) := by
    ext z
    simp only [H, coe_frickeForm, Pi.smul_apply, smul_eq_mul,
      ModularForm.coe_mul, ModularForm.coe_pow, Pi.mul_apply, Pi.pow_apply, g,
      coe_deltaPForm p hp z]
    simp only [OMA.S_mo_232980.fricke, real_rpow_neg_half_even p hp m,
      real_rpow_neg_half_even p hp k₀]
    have hFval : (F : ℍ → ℂ) (UpperHalfPlane.ofComplex (-1 / ((p : ℂ) * (z : ℂ)))) =
        f (UpperHalfPlane.ofComplex (-1 / ((p : ℂ) * (z : ℂ)))) *
        (ModularForm.discriminant (UpperHalfPlane.ofComplex (-1 / ((p : ℂ) * (z : ℂ))))) ^ r := by
      simp only [F, ModularForm.coe_mcast, ModularForm.coe_mul, ModularForm.coe_pow,
        Pi.mul_apply, Pi.pow_apply, deltaGamma0, coe_restrictToGamma0]
      rfl
    rw [hFval]
    have hinv := discriminant_neg_inv (mulPrimeH p hp z)
    rw [coe_mulPrimeH] at hinv
    rw [hinv, mul_pow, mul_pow, mul_pow]
    have hz0 : (z : ℂ) ≠ 0 := z.ne_zero
    have hpowp : (p : ℂ) ^ (-m) * ((p : ℂ) ^ 12) ^ r = (p : ℂ) ^ (6 * r) * (p : ℂ) ^ (-k₀) := by
      have hm_eq : -m = -k₀ - 6 * (r : ℤ) := by omega
      rw [hm_eq, ← pow_mul, ← zpow_natCast (p : ℂ) (12 * r), ← zpow_add₀ hp0,
        ← zpow_natCast (p : ℂ) (6 * r), ← zpow_add₀ hp0]
      congr 1
      push_cast
      ring
    have hpowz : (z : ℂ) ^ (-(2 * m)) * ((z : ℂ) ^ 12) ^ r = (z : ℂ) ^ (-(2 * k₀)) := by
      have hm_eq : -(2 * m) = -(2 * k₀) - 12 * (r : ℤ) := by omega
      rw [hm_eq, ← pow_mul, ← zpow_natCast (z : ℂ) (12 * r), ← zpow_add₀ hz0]
      congr 1
      push_cast
      ring
    calc
      (p : ℂ) ^ (-m) * (z : ℂ) ^ (-(2 * m)) *
          (f (UpperHalfPlane.ofComplex (-1 / ((p : ℂ) * (z : ℂ)))) *
            (((p : ℂ) ^ 12) ^ r * ((z : ℂ) ^ 12) ^ r *
              ModularForm.discriminant (mulPrimeH p hp z) ^ r))
        = ((p : ℂ) ^ (-m) * ((p : ℂ) ^ 12) ^ r) * ((z : ℂ) ^ (-(2 * m)) * ((z : ℂ) ^ 12) ^ r) *
            f (UpperHalfPlane.ofComplex (-1 / ((p : ℂ) * (z : ℂ)))) *
            ModularForm.discriminant (mulPrimeH p hp z) ^ r := by ring
      _ = ((p : ℂ) ^ (6 * r) * (p : ℂ) ^ (-k₀)) * (z : ℂ) ^ (-(2 * k₀)) *
            f (UpperHalfPlane.ofComplex (-1 / ((p : ℂ) * (z : ℂ)))) *
            ModularForm.discriminant (mulPrimeH p hp z) ^ r := by rw [hpowp, hpowz]
      _ = (p : ℂ) ^ (6 * r) *
            ((p : ℂ) ^ (-k₀) * (z : ℂ) ^ (-(2 * k₀)) *
              f (UpperHalfPlane.ofComplex (-1 / ((p : ℂ) * (z : ℂ)))) *
              ModularForm.discriminant (mulPrimeH p hp z) ^ r) := by ring
  have hHq : qExpansion 1 (H : ℍ → ℂ) =
      ((p : ℂ) ^ (6 * r)) •
        (qExpansion 1 (g : ℍ → ℂ) * (qExpansion 1 (deltaPForm p hp : ℍ → ℂ)) ^ r) := by
    rw [hH_eq_mul,
      ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma0GL p),
      ModularForm.qExpansion_mul one_pos (one_mem_strictPeriods_Gamma0GL p),
      ModularForm.qExpansion_pow one_pos (one_mem_strictPeriods_Gamma0GL p)]
  have hH_vanish : ∀ n < p * r, (qExpansion 1 (H : ℍ → ℂ)).coeff n = 0 := by
    intro n hn
    rw [hHq, PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsum0 : ∑ i ∈ Finset.range (n + 1),
        (qExpansion 1 (g : ℍ → ℂ)).coeff i *
          ((qExpansion 1 (deltaPForm p hp : ℍ → ℂ)) ^ r).coeff (n - i) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hi2 : n - i < p * r := by omega
      rw [qExpansion_deltaP_pow_vanish p hp r (n - i) hi2, mul_zero]
    rw [hsum0, mul_zero]
  let T : ModularForm 𝒮ℒ (2 * m) := ModularForm.trace 𝒮ℒ H
  let SForm : ModularForm (Gamma0GL p) (2 * m) :=
    ((p : ℂ) ^ m) • (restrictToGamma0 p T - H)
  have hScoe : (SForm : ℍ → ℂ) = fun z : ℍ => ∑ j : Fin p, F (divShift p hp z j.1) := by
    ext z
    simp only [SForm, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, _root_.sub_apply,
      coe_restrictToGamma0, T, H]
    rw [trace_frickeForm_apply p hp m F z, add_sub_cancel_left, ← mul_assoc,
      ← zpow_add₀ hp0, add_neg_cancel, zpow_zero, one_mul]
  have hT_eq : restrictToGamma0 p T = H + ((p : ℂ) ^ (-m)) • SForm := by
    ext z
    simp only [coe_restrictToGamma0, _root_.add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, hScoe, T, H]
    exact trace_frickeForm_apply p hp m F z
  have hTq : qExpansion 1 (T : ℍ → ℂ) =
      qExpansion 1 (H : ℍ → ℂ) + ((p : ℂ) ^ (-m)) • qExpansion 1 (SForm : ℍ → ℂ) := by
    have h1 : qExpansion 1 (restrictToGamma0 p T : ℍ → ℂ) =
        qExpansion 1 ((H + ((p : ℂ) ^ (-m)) • SForm : ModularForm (Gamma0GL p) (2 * m)) : ℍ → ℂ) :=
      congr_arg (fun G : ModularForm (Gamma0GL p) (2 * m) => qExpansion 1 (G : ℍ → ℂ)) hT_eq
    rw [coe_restrictToGamma0, FunLike.coe_add,
      ModularForm.qExpansion_add one_pos (one_mem_strictPeriods_Gamma0GL p),
      FunLike.coe_smul,
      ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma0GL p)] at h1
    exact h1
  have hS_int : SeriesInZInvP p (qExpansion 1 (SForm : ℍ → ℂ)) := by
    intro n
    rw [hScoe, qExpansion_sumShift_coeff p hp m F n]
    exact inZInvP_mul (inZInvP_natCast p p) (hF_int (p * n))
  have hT_sturm : ∀ n ≤ w / 12, InZInvP p ((qExpansion 1 (T : ℍ → ℂ)).coeff n) := by
    intro n hn
    rw [hTq, map_add, hH_vanish n (lt_of_le_of_lt hn hpr), zero_add, PowerSeries.coeff_smul,
      smul_eq_mul]
    exact inZInvP_mul (inZInvP_zpow_prime hp (-m)) (hS_int n)
  let Tw : ModularForm 𝒮ℒ (w : ℤ) := ModularForm.mcast h2m T
  have hT_all : SeriesInZInvP p (qExpansion 1 (T : ℍ → ℂ)) :=
    levelOne_integral_of_sturm_coeffs w hw_even Tw hT_sturm
  have hH_all : SeriesInZInvP p (qExpansion 1 (H : ℍ → ℂ)) := by
    have hHeq : qExpansion 1 (H : ℍ → ℂ) =
        qExpansion 1 (T : ℍ → ℂ) - ((p : ℂ) ^ (-m)) • qExpansion 1 (SForm : ℍ → ℂ) := by
      rw [hTq]; abel
    rw [hHeq]
    exact seriesInZInvP_sub hT_all (seriesInZInvP_smul (inZInvP_zpow_prime hp (-m)) hS_int)
  have hgU_all : SeriesInZInvP p
      (qExpansion 1 (g : ℍ → ℂ) * (qExpansion 1 (deltaPForm p hp : ℍ → ℂ)) ^ r) := by
    intro n
    apply inZInvP_of_mul_pow_prime hp (m := 6 * r)
    have hHn := hH_all n
    simpa only [hHq, PowerSeries.coeff_smul, smul_eq_mul] using hHn
  have hg_all : SeriesInZInvP p (qExpansion 1 (g : ℍ → ℂ)) :=
    seriesInZInvP_of_mul_monic_shift (qExpansion_deltaP_pow_vanish p hp r)
      (qExpansion_deltaP_pow_lead p hp r)
      (seriesInZInvP_pow (deltaPForm_seriesInZInvP p hp) r) hgU_all
  intro n
  have hn := hg_all n
  simpa only [InZInvP, g, coe_frickeForm] using hn

end

end OMA.P_mo_232980

theorem OMA.solution : type_of% @OMA.S_mo_232980.main := by
  intro p hp k f hf
  rcases Int.even_or_odd k with ⟨k₀, rfl⟩ | hk_odd
  · let f' : ModularForm (OMA.P_mo_232980.Gamma0GL p) (2 * k₀) :=
      ModularForm.mcast (two_mul k₀).symm f
    have hf' : OMA.S_mo_232980.hasIntegralExpansionAwayFrom p f' := hf
    have hres := OMA.P_mo_232980.main_even p hp k₀ f' hf'
    have heq : OMA.S_mo_232980.fricke p (k₀ + k₀) f = OMA.S_mo_232980.fricke p (2 * k₀) f' := by
      ext z
      simp only [OMA.S_mo_232980.fricke, f', ModularForm.coe_mcast, two_mul]
    rwa [heq]
  · have hf0 : f = 0 :=
      ModularForm.eq_zero_of_neg_one_mem (OMA.P_mo_232980.neg_one_mem_Gamma0GL p) hk_odd f
    have hfr0 : OMA.S_mo_232980.fricke p k f = 0 := by
      ext z
      simp [OMA.S_mo_232980.fricke, hf0]
    intro n
    rw [hfr0, UpperHalfPlane.qExpansion_zero]
    exact OMA.P_mo_232980.inZInvP_zero p
