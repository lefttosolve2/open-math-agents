import OMAReductions.R_oeis_a329073_R1_H2_R1

-- Step oeis-a329073.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a329073.R1.H2.R1
-- Credit: @bdolan02
-- Attribution: OEIS A329073 (Zhi-Wei Sun), statement by Sudharsan Rajendiran,
-- reductions oeis-a329073.R1 and oeis-a329073.R1.H2.R1 (including the F = Lambda - 6
-- mod-5 Cartier invariant route) by @MK-Henry, and the Mellit-Vlasenko / Vlasenko
-- pole-two Cartier lifting method.
--
-- H1 := ∀ n r : ℕ, 5 ^ r ∣ n → (5 : ℤ) ^ r ∣ ∑ k ∈ Finset.range n,
--     (40 * (k : ℤ) + 27) * (-6) ^ (n - 1 - k) * U k

namespace OMA.Proof_oeis_a329073_R1_H2_R1_H1

open OMA.S_oeis_a329073 OMA.R_oeis_a329073_R1_H2_R1

/-! ### Section 1: Laurent polynomial ring `R = ℤ[x±1, y±1, z±1]`, box support, Frobenius and Cartier -/

abbrev Idx := ℤ × ℤ × ℤ
abbrev R := AddMonoidAlgebra ℤ Idx

private def scale5Hom : Idx →+ Idx where
  toFun u := (5 * u.1, 5 * u.2.1, 5 * u.2.2)
  map_zero' := by simp
  map_add' u v := by ext <;> dsimp <;> ring

private lemma scale5_inj : Function.Injective scale5Hom := by
  intro u v h
  simp only [scale5Hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq] at h
  ext <;> omega

/-- Frobenius lift `σ : R →+* R` sending `x^a y^b z^c ↦ x^(5a) y^(5b) z^(5c)`. -/
private noncomputable def σ : R →+* R :=
  AddMonoidAlgebra.mapDomainRingHom ℤ scale5Hom

/-- Cartier operator `C5 : R →+ R` sending `∑ c_u x^u ↦ ∑ c_{5u} x^u`. -/
private noncomputable def C5 : R →+ R where
  toFun f := AddMonoidAlgebra.ofCoeff (Finsupp.comapDomain scale5Hom f.coeff scale5_inj.injOn)
  map_zero' := by
    apply AddMonoidAlgebra.coeff_injective
    ext u
    simp
  map_add' f g := by
    apply AddMonoidAlgebra.coeff_injective
    ext u
    simp [AddMonoidAlgebra.coeff_add, Finsupp.comapDomain_apply]

@[simp]
private lemma C5_coeff (f : R) (u : Idx) : (C5 f).coeff u = f.coeff (scale5Hom u) := by
  change (AddMonoidAlgebra.ofCoeff (Finsupp.comapDomain scale5Hom f.coeff scale5_inj.injOn)).coeff u = _
  rw [AddMonoidAlgebra.coeff_ofCoeff, Finsupp.comapDomain_apply]

private lemma C5_zsmul (c : ℤ) (f : R) : C5 (c • f) = c • C5 f := by
  apply AddMonoidAlgebra.coeff_injective
  ext u
  rw [C5_coeff, AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply, C5_coeff]

private lemma coeff_add_apply (f g : R) (u : Idx) : (f + g).coeff u = f.coeff u + g.coeff u := rfl
private lemma coeff_sub_apply (f g : R) (u : Idx) : (f - g).coeff u = f.coeff u - g.coeff u := rfl
private lemma coeff_neg_apply (f : R) (u : Idx) : (-f).coeff u = -f.coeff u := rfl

private lemma coeff_mul_eq_sum (f g : R) (t : Idx) :
    (f * g).coeff t = ∑ a ∈ f.coeff.support, ∑ b ∈ g.coeff.support,
      if a + b = t then f.coeff a * g.coeff b else 0 := by
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  apply Finset.sum_congr rfl; intro a _; rw [Finsupp.sum]

private lemma coeff_single_apply (u v : Idx) (c : ℤ) :
    (AddMonoidAlgebra.single u c : R).coeff v = if u = v then c else 0 := by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private lemma coeff_single_mul (w : Idx) (c : ℤ) (g : R) (t : Idx) :
    (AddMonoidAlgebra.single w c * g).coeff t = c * g.coeff (t - w) := by
  rw [coeff_mul_eq_sum]
  have h1 : ∑ a ∈ (AddMonoidAlgebra.single w c : R).coeff.support,
      ∑ b ∈ g.coeff.support, (if a + b = t then (AddMonoidAlgebra.single w c : R).coeff a * g.coeff b else 0) =
      ∑ b ∈ g.coeff.support, (if w + b = t then c * g.coeff b else 0) := by
    by_cases hc : c = 0
    · subst hc; simp
    · have heq : (AddMonoidAlgebra.single w c : R).coeff.support = {w} := by
        rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single w hc]
      rw [heq, Finset.sum_singleton]
      apply Finset.sum_congr rfl
      intro b _; rw [coeff_single_apply, if_pos rfl]
  rw [h1]
  by_cases hmem : t - w ∈ g.coeff.support
  · rw [Finset.sum_eq_single (t - w)]
    · rw [if_pos (add_sub_cancel w t)]
    · intro b _ hb
      rw [if_neg (fun h => hb (by rw [← h]; abel))]
    · intro h; exact absurd hmem h
  · rw [Finsupp.notMem_support_iff.mp hmem, mul_zero]
    apply Finset.sum_eq_zero
    intro b hb
    rw [if_neg (fun h => hmem (by rw [← h]; simpa using hb))]

private lemma coeff_mul_single_zero (g : R) (c : ℤ) (u : Idx) :
    (g * AddMonoidAlgebra.single (0, 0, 0) c).coeff u = g.coeff u * c := by
  rw [mul_comm, coeff_single_mul, show u - (0, 0, 0) = u by ext <;> simp, mul_comm]

private lemma single_zero_eq_zsmul_one (c : ℤ) :
    (AddMonoidAlgebra.single (0, 0, 0) c : R) = c • (1 : R) := by
  apply AddMonoidAlgebra.coeff_injective
  ext u
  rw [AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.one_def, coeff_single_apply, coeff_single_apply]
  change (if (0, 0, 0) = u then c else 0) = c * (if (0, 0, 0) = u then 1 else 0)
  split_ifs <;> ring

private lemma single_zero_mul (c : ℤ) (g : R) :
    AddMonoidAlgebra.single (0, 0, 0) c * g = c • g := by
  rw [single_zero_eq_zsmul_one, smul_mul_assoc, one_mul]

private lemma σ_single (u : Idx) (c : ℤ) :
    σ (AddMonoidAlgebra.single u c) = AddMonoidAlgebra.single (scale5Hom u) c := by
  change AddMonoidAlgebra.mapDomain scale5Hom (AddMonoidAlgebra.single u c) = _
  exact AddMonoidAlgebra.mapDomain_single

private lemma C5_mul_σ_left (A B : R) : C5 (σ A * B) = A * C5 B := by
  induction A using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, add_mul, map_add, hf, hg, add_mul]
  | single u c =>
    rw [σ_single]
    apply AddMonoidAlgebra.coeff_injective
    ext v
    rw [C5_coeff, coeff_single_mul, coeff_single_mul, C5_coeff, ← map_sub scale5Hom]

private lemma C5_mul_σ_right (A B : R) : C5 (A * σ B) = C5 A * B := by
  rw [mul_comm, C5_mul_σ_left, mul_comm]

private lemma CT_C5 (f : R) : (C5 f).coeff (0, 0, 0) = f.coeff (0, 0, 0) := by
  rw [C5_coeff]; rfl

private lemma CT_C5_iter (s : ℕ) (f : R) : (C5^[s] f).coeff (0, 0, 0) = f.coeff (0, 0, 0) := by
  induction s generalizing f with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply, ih, CT_C5]

/-- Coordinate box bound `|a|, |b|, |c| ≤ d`. -/
private def InBox (d : ℕ) (f : R) : Prop :=
  ∀ u ∈ f.coeff.support, |u.1| ≤ d ∧ |u.2.1| ≤ d ∧ |u.2.2| ≤ d

private lemma InBox_zero (d : ℕ) : InBox d 0 := by
  intro u hu; simp at hu

private lemma InBox_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) {f : R} (hf : InBox d₁ f) : InBox d₂ f := by
  intro u hu
  obtain ⟨h1, h2, h3⟩ := hf u hu
  exact ⟨by omega, by omega, by omega⟩

private lemma InBox_add {d : ℕ} {f g : R} (hf : InBox d f) (hg : InBox d g) : InBox d (f + g) := by
  intro u hu
  rcases Finset.mem_union.mp (Finsupp.support_add hu) with h | h
  · exact hf u h
  · exact hg u h

private lemma InBox_neg {d : ℕ} {f : R} (hf : InBox d f) : InBox d (-f) := by
  intro u hu
  have hne : (-f).coeff u ≠ 0 := Finsupp.mem_support_iff.mp hu
  have hne' : f.coeff u ≠ 0 := by
    intro h0; apply hne
    change -(f.coeff u) = 0; simp [h0]
  exact hf u (Finsupp.mem_support_iff.mpr hne')

private lemma InBox_sub {d : ℕ} {f g : R} (hf : InBox d f) (hg : InBox d g) : InBox d (f - g) := by
  rw [sub_eq_add_neg]; exact InBox_add hf (InBox_neg hg)

private lemma InBox_zsmul {d : ℕ} (c : ℤ) {f : R} (hf : InBox d f) : InBox d (c • f) := by
  intro u hu
  have hne : (c • f).coeff u ≠ 0 := Finsupp.mem_support_iff.mp hu
  rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hne
  exact hf u (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hne))

private lemma InBox_single {d : ℕ} {u : Idx} (hu : |u.1| ≤ d ∧ |u.2.1| ≤ d ∧ |u.2.2| ≤ d)
    (c : ℤ) : InBox d (AddMonoidAlgebra.single u c) := by
  intro v hv
  rw [AddMonoidAlgebra.coeff_single] at hv
  have hvu : v = u := Finset.mem_singleton.mp (Finsupp.support_single_subset hv)
  rwa [hvu]

private lemma InBox_mul {d₁ d₂ : ℕ} {f g : R} (hf : InBox d₁ f) (hg : InBox d₂ g) :
    InBox (d₁ + d₂) (f * g) := by
  intro u hu
  have hne : (f * g).coeff u ≠ 0 := Finsupp.mem_support_iff.mp hu
  rw [coeff_mul_eq_sum] at hne
  obtain ⟨a, ha, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨b, hb, hne3⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne2
  have hab : a + b = u := by by_contra h; exact hne3 (if_neg h)
  subst hab
  obtain ⟨a1, a2, a3⟩ := hf a ha
  obtain ⟨b1, b2, b3⟩ := hg b hb
  refine ⟨?_, ?_, ?_⟩
  · exact (abs_add_le a.1 b.1).trans (by push_cast; linarith)
  · exact (abs_add_le a.2.1 b.2.1).trans (by push_cast; linarith)
  · exact (abs_add_le a.2.2 b.2.2).trans (by push_cast; linarith)

private lemma InBox_pow {d : ℕ} {f : R} (hf : InBox d f) (k : ℕ) : InBox (k * d) (f ^ k) := by
  induction k with
  | zero =>
    simp only [zero_mul, pow_zero]
    rw [AddMonoidAlgebra.one_def]
    exact InBox_single ⟨by norm_num, by norm_num, by norm_num⟩ 1
  | succ k ih =>
    rw [pow_succ, show (k + 1) * d = k * d + d by ring]
    exact InBox_mul ih hf

private lemma InBox_sum {ι : Type*} (s : Finset ι) {d : ℕ} (f : ι → R)
    (hf : ∀ i ∈ s, InBox d (f i)) : InBox d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [InBox_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact InBox_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma InBox_σ {d : ℕ} {f : R} (hf : InBox d f) : InBox (5 * d) (σ f) := by
  intro u hu
  change u ∈ (Finsupp.mapDomain scale5Hom f.coeff).support at hu
  rcases Finset.mem_image.mp (Finsupp.mapDomain_support hu) with ⟨v, hv, rfl⟩
  obtain ⟨h1, h2, h3⟩ := hf v hv
  simp only [scale5Hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, abs_mul, Nat.cast_mul, Nat.cast_ofNat]
  have h5 : |(5 : ℤ)| = 5 := by norm_num
  rw [h5]
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma InBox_C5 {d : ℕ} {f : R} (hf : InBox (5 * d + 4) f) : InBox d (C5 f) := by
  intro u hu
  have hne : f.coeff (scale5Hom u) ≠ 0 := by
    have := Finsupp.mem_support_iff.mp hu
    rwa [C5_coeff] at this
  have hmem : scale5Hom u ∈ f.coeff.support := Finsupp.mem_support_iff.mpr hne
  obtain ⟨h1, h2, h3⟩ := hf (scale5Hom u) hmem
  simp only [scale5Hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, abs_mul] at h1 h2 h3
  have h5 : |(5 : ℤ)| = 5 := by norm_num
  rw [h5] at h1 h2 h3
  exact ⟨by omega, by omega, by omega⟩

private lemma InBox_zero_eq_single {f : R} (hf : InBox 0 f) :
    f = AddMonoidAlgebra.single (0, 0, 0) (f.coeff (0, 0, 0)) := by
  apply AddMonoidAlgebra.coeff_injective
  ext u
  rw [coeff_single_apply]
  by_cases h0 : (0, 0, 0) = u
  · subst h0; simp
  · rw [if_neg h0]
    by_contra hne
    obtain ⟨h1, h2, h3⟩ := hf u (Finsupp.mem_support_iff.mpr hne)
    simp only [Nat.cast_zero] at h1 h2 h3
    have e1 : u.1 = 0 := abs_nonpos_iff.mp h1
    have e2 : u.2.1 = 0 := abs_nonpos_iff.mp h2
    have e3 : u.2.2 = 0 := abs_nonpos_iff.mp h3
    apply h0
    ext <;> dsimp <;> omega

/-- Frobenius congruence `f^5 ≡ σ f (mod 5)` for any `f : R`, preserving box support `5 * d`. -/
private lemma frobenius_mod5 (f : R) {d : ℕ} (hf : InBox d f) :
    ∃ E : R, InBox (5 * d) E ∧ f ^ 5 = σ f + (5 : ℤ) • E := by
  have hex : ∀ g : R, ∃ E : R, g ^ 5 = σ g + (5 : ℤ) • E := by
    intro g
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add a b ha hb =>
      obtain ⟨Ea, hEa⟩ := ha
      obtain ⟨Eb, hEb⟩ := hb
      refine ⟨Ea + Eb + a ^ 4 * b + 2 • (a ^ 3 * b ^ 2) + 2 • (a ^ 2 * b ^ 3) + a * b ^ 4, ?_⟩
      rw [map_add]
      have hexp : (a + b) ^ 5 =
          a ^ 5 + b ^ 5 + (5 : ℤ) • (a ^ 4 * b + 2 • (a ^ 3 * b ^ 2) +
            2 • (a ^ 2 * b ^ 3) + a * b ^ 4) := by
        simp only [zsmul_eq_mul, Int.cast_ofNat]; ring
      rw [hexp, hEa, hEb]
      simp only [zsmul_eq_mul, Int.cast_ofNat]; ring
    | single u c =>
      have hflt : (5 : ℤ) ∣ c ^ 5 - c := by
        set q := c / 5
        set r := c % 5
        have hc : c = 5 * q + r := by omega
        have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
        rw [hc]
        rcases hr with hr | hr | hr | hr | hr
        · rw [hr]; exact ⟨625 * q ^ 5 - q, by ring⟩
        · rw [hr]; exact ⟨625 * q ^ 5 + 625 * q ^ 4 + 250 * q ^ 3 + 50 * q ^ 2 + 4 * q, by ring⟩
        · rw [hr]; exact ⟨625 * q ^ 5 + 1250 * q ^ 4 + 1000 * q ^ 3 + 400 * q ^ 2 + 79 * q + 6, by ring⟩
        · rw [hr]; exact ⟨625 * q ^ 5 + 1875 * q ^ 4 + 2250 * q ^ 3 + 1350 * q ^ 2 + 404 * q + 48, by ring⟩
        · rw [hr]; exact ⟨625 * q ^ 5 + 2500 * q ^ 4 + 4000 * q ^ 3 + 3200 * q ^ 2 + 1279 * q + 204, by ring⟩
      obtain ⟨q, hq⟩ := hflt
      refine ⟨AddMonoidAlgebra.single (scale5Hom u) q, ?_⟩
      have hpow : (AddMonoidAlgebra.single u c : R) ^ 5 =
          AddMonoidAlgebra.single (scale5Hom u) (c ^ 5) := by
        have hs : scale5Hom u = u + u + u + u + u := by
          ext <;> simp [scale5Hom] <;> ring
        rw [show (5 : ℕ) = 1 + 1 + 1 + 1 + 1 by rfl, pow_add, pow_add, pow_add, pow_add, pow_one]
        simp only [AddMonoidAlgebra.single_mul_single, hs]
        congr 1; ring
      rw [hpow, σ_single]
      apply AddMonoidAlgebra.coeff_injective
      ext v
      rw [coeff_add_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
          coeff_single_apply, coeff_single_apply, coeff_single_apply]
      split_ifs <;> linarith
  obtain ⟨E, hE⟩ := hex f
  refine ⟨E, ?_, hE⟩
  have h5E : InBox (5 * d) ((5 : ℤ) • E) := by
    have heq : (5 : ℤ) • E = f ^ 5 - σ f := by rw [hE]; abel
    rw [heq]
    exact InBox_sub (InBox_pow hf 5) (InBox_σ hf)
  intro u hu
  apply h5E u
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  exact mul_ne_zero (by norm_num) (Finsupp.mem_support_iff.mp hu)

/-! ### Section 2: Concrete Laurent polynomial `F = Λ - 6`, 1D factorization, and `C5(F^4), C5(F^9)` -/

private noncomputable def A_poly : R :=
  AddMonoidAlgebra.single (1, 0, 0) 1 + AddMonoidAlgebra.single (0, 0, 0) (-4) +
    AddMonoidAlgebra.single (-1, 0, 0) 1

private noncomputable def B_poly : R :=
  AddMonoidAlgebra.single (0, 1, 0) 1 + AddMonoidAlgebra.single (0, 0, 0) (-1) +
    AddMonoidAlgebra.single (0, -1, 0) (-1)

private noncomputable def C_poly : R :=
  AddMonoidAlgebra.single (0, 0, 1) 1 + AddMonoidAlgebra.single (0, 0, 0) (-1) +
    AddMonoidAlgebra.single (0, 0, -1) (-1)

private noncomputable def Lam : R := A_poly * B_poly * C_poly

private noncomputable def F : R := Lam - AddMonoidAlgebra.single (0, 0, 0) 6

private lemma InBox_A : InBox 1 A_poly :=
  InBox_add (InBox_add (InBox_single ⟨by norm_num, by norm_num, by norm_num⟩ 1)
    (InBox_single ⟨by norm_num, by norm_num, by norm_num⟩ (-4)))
    (InBox_single ⟨by norm_num, by norm_num, by norm_num⟩ 1)

private lemma InBox_B : InBox 1 B_poly :=
  InBox_add (InBox_add (InBox_single ⟨by norm_num, by norm_num, by norm_num⟩ 1)
    (InBox_single ⟨by norm_num, by norm_num, by norm_num⟩ (-1)))
    (InBox_single ⟨by norm_num, by norm_num, by norm_num⟩ (-1))

private lemma InBox_C : InBox 1 C_poly :=
  InBox_add (InBox_add (InBox_single ⟨by norm_num, by norm_num, by norm_num⟩ 1)
    (InBox_single ⟨by norm_num, by norm_num, by norm_num⟩ (-1)))
    (InBox_single ⟨by norm_num, by norm_num, by norm_num⟩ (-1))

private lemma A_pow_eq_zero_of_ne (k : ℕ) {u : Idx} (h : u.2.1 ≠ 0 ∨ u.2.2 ≠ 0) :
    (A_poly ^ k).coeff u = 0 := by
  induction k generalizing u with
  | zero =>
    rw [pow_zero, AddMonoidAlgebra.one_def, coeff_single_apply, if_neg]
    intro heq; subst heq; simp at h
  | succ k ih =>
    have hexp : A_poly ^ (k + 1) =
        AddMonoidAlgebra.single (1, 0, 0) 1 * A_poly ^ k +
        AddMonoidAlgebra.single (0, 0, 0) (-4) * A_poly ^ k +
        AddMonoidAlgebra.single (-1, 0, 0) 1 * A_poly ^ k := by
      rw [pow_succ']; nth_rw 1 [A_poly]; ring
    rw [hexp, coeff_add_apply, coeff_add_apply,
        coeff_single_mul, coeff_single_mul, coeff_single_mul]
    have h1 : (u - (1, 0, 0)).2.1 ≠ 0 ∨ (u - (1, 0, 0)).2.2 ≠ 0 := by simpa using h
    have h2 : (u - (0, 0, 0)).2.1 ≠ 0 ∨ (u - (0, 0, 0)).2.2 ≠ 0 := by simpa using h
    have h3 : (u - (-1, 0, 0)).2.1 ≠ 0 ∨ (u - (-1, 0, 0)).2.2 ≠ 0 := by simpa using h
    rw [ih h1, ih h2, ih h3]; ring

private lemma B_pow_eq_zero_of_ne (k : ℕ) {u : Idx} (h : u.1 ≠ 0 ∨ u.2.2 ≠ 0) :
    (B_poly ^ k).coeff u = 0 := by
  induction k generalizing u with
  | zero =>
    rw [pow_zero, AddMonoidAlgebra.one_def, coeff_single_apply, if_neg]
    intro heq; subst heq; simp at h
  | succ k ih =>
    have hexp : B_poly ^ (k + 1) =
        AddMonoidAlgebra.single (0, 1, 0) 1 * B_poly ^ k +
        AddMonoidAlgebra.single (0, 0, 0) (-1) * B_poly ^ k +
        AddMonoidAlgebra.single (0, -1, 0) (-1) * B_poly ^ k := by
      rw [pow_succ']; nth_rw 1 [B_poly]; ring
    rw [hexp, coeff_add_apply, coeff_add_apply,
        coeff_single_mul, coeff_single_mul, coeff_single_mul]
    have h1 : (u - (0, 1, 0)).1 ≠ 0 ∨ (u - (0, 1, 0)).2.2 ≠ 0 := by simpa using h
    have h2 : (u - (0, 0, 0)).1 ≠ 0 ∨ (u - (0, 0, 0)).2.2 ≠ 0 := by simpa using h
    have h3 : (u - (0, -1, 0)).1 ≠ 0 ∨ (u - (0, -1, 0)).2.2 ≠ 0 := by simpa using h
    rw [ih h1, ih h2, ih h3]; ring

private lemma C_pow_eq_zero_of_ne (k : ℕ) {u : Idx} (h : u.1 ≠ 0 ∨ u.2.1 ≠ 0) :
    (C_poly ^ k).coeff u = 0 := by
  induction k generalizing u with
  | zero =>
    rw [pow_zero, AddMonoidAlgebra.one_def, coeff_single_apply, if_neg]
    intro heq; subst heq; simp at h
  | succ k ih =>
    have hexp : C_poly ^ (k + 1) =
        AddMonoidAlgebra.single (0, 0, 1) 1 * C_poly ^ k +
        AddMonoidAlgebra.single (0, 0, 0) (-1) * C_poly ^ k +
        AddMonoidAlgebra.single (0, 0, -1) (-1) * C_poly ^ k := by
      rw [pow_succ']; nth_rw 1 [C_poly]; ring
    rw [hexp, coeff_add_apply, coeff_add_apply,
        coeff_single_mul, coeff_single_mul, coeff_single_mul]
    have h1 : (u - (0, 0, 1)).1 ≠ 0 ∨ (u - (0, 0, 1)).2.1 ≠ 0 := by simpa using h
    have h2 : (u - (0, 0, 0)).1 ≠ 0 ∨ (u - (0, 0, 0)).2.1 ≠ 0 := by simpa using h
    have h3 : (u - (0, 0, -1)).1 ≠ 0 ∨ (u - (0, 0, -1)).2.1 ≠ 0 := by simpa using h
    rw [ih h1, ih h2, ih h3]; ring

private lemma Lam_pow_coeff (k : ℕ) (a b c : ℤ) :
    (Lam ^ k).coeff (a, b, c) =
      (A_poly ^ k).coeff (a, 0, 0) * (B_poly ^ k).coeff (0, b, 0) * (C_poly ^ k).coeff (0, 0, c) := by
  have hL : Lam ^ k = (A_poly ^ k * B_poly ^ k) * C_poly ^ k := by
    unfold Lam; rw [mul_pow, mul_pow]
  rw [hL]
  have hAB : ∀ x y z : ℤ,
      (A_poly ^ k * B_poly ^ k).coeff (x, y, z) =
        if z = 0 then (A_poly ^ k).coeff (x, 0, 0) * (B_poly ^ k).coeff (0, y, 0) else 0 := by
    intro x y z
    rw [coeff_mul_eq_sum]
    by_cases hz : z = 0
    · subst hz; rw [if_pos rfl]
      by_cases hx : (x, 0, 0) ∈ (A_poly ^ k).coeff.support
      · rw [Finset.sum_eq_single (x, 0, 0)]
        · by_cases hy : (0, y, 0) ∈ (B_poly ^ k).coeff.support
          · rw [Finset.sum_eq_single (0, y, 0)]
            · simp
            · intro v _ hv
              rw [if_neg]; intro h; apply hv
              have h1 : x + v.1 = x := congrArg (fun p : Idx => p.1) h
              have h2 : 0 + v.2.1 = y := congrArg (fun p : Idx => p.2.1) h
              have h3 : 0 + v.2.2 = 0 := congrArg (fun p : Idx => p.2.2) h
              ext <;> dsimp <;> omega
            · intro h; exact absurd hy h
          · rw [Finsupp.notMem_support_iff.mp hy, mul_zero]
            apply Finset.sum_eq_zero; intro v hv
            split_ifs with h
            · exfalso; apply hy
              have heq : v = (0, y, 0) := by
                have h1 : x + v.1 = x := congrArg (fun p : Idx => p.1) h
                have h2 : 0 + v.2.1 = y := congrArg (fun p : Idx => p.2.1) h
                have h3 : 0 + v.2.2 = 0 := congrArg (fun p : Idx => p.2.2) h
                ext <;> dsimp <;> omega
              rwa [← heq]
            · rfl
        · intro u hu hne
          apply Finset.sum_eq_zero; intro v hv
          split_ifs with hab
          · have hu0 : u.2.1 = 0 ∧ u.2.2 = 0 := by
              by_contra hc; push Not at hc
              exact Finsupp.mem_support_iff.mp hu (A_pow_eq_zero_of_ne k (by tauto))
            have hv0 : v.1 = 0 ∧ v.2.2 = 0 := by
              by_contra hc; push Not at hc
              exact Finsupp.mem_support_iff.mp hv (B_pow_eq_zero_of_ne k (by tauto))
            exfalso; apply hne
            have h1 : u.1 + v.1 = x := congrArg (fun p : Idx => p.1) hab
            ext <;> dsimp <;> omega
          · rfl
        · intro h; exact absurd hx h
      · rw [Finsupp.notMem_support_iff.mp hx, zero_mul]
        apply Finset.sum_eq_zero; intro u hu
        apply Finset.sum_eq_zero; intro v hv
        split_ifs with hab
        · have hu0 : u.2.1 = 0 ∧ u.2.2 = 0 := by
            by_contra hc; push Not at hc
            exact Finsupp.mem_support_iff.mp hu (A_pow_eq_zero_of_ne k (by tauto))
          have hv0 : v.1 = 0 ∧ v.2.2 = 0 := by
            by_contra hc; push Not at hc
            exact Finsupp.mem_support_iff.mp hv (B_pow_eq_zero_of_ne k (by tauto))
          exfalso; apply hx
          have heq : u = (x, 0, 0) := by
            have h1 : u.1 + v.1 = x := congrArg (fun p : Idx => p.1) hab
            ext <;> dsimp <;> omega
          rwa [← heq]
        · rfl
    · rw [if_neg hz]
      apply Finset.sum_eq_zero; intro u hu
      apply Finset.sum_eq_zero; intro v hv
      split_ifs with hab
      · have hu0 : u.2.2 = 0 := by
          by_contra hc; exact Finsupp.mem_support_iff.mp hu (A_pow_eq_zero_of_ne k (Or.inr hc))
        have hv0 : v.2.2 = 0 := by
          by_contra hc; exact Finsupp.mem_support_iff.mp hv (B_pow_eq_zero_of_ne k (Or.inr hc))
        have h3 : u.2.2 + v.2.2 = z := congrArg (fun p : Idx => p.2.2) hab
        omega
      · rfl
  rw [coeff_mul_eq_sum]
  by_cases hab_mem : (a, b, 0) ∈ (A_poly ^ k * B_poly ^ k).coeff.support
  · rw [Finset.sum_eq_single (a, b, 0)]
    · by_cases hc_mem : (0, 0, c) ∈ (C_poly ^ k).coeff.support
      · rw [Finset.sum_eq_single (0, 0, c)]
        · simp [hAB]
        · intro v _ hv
          rw [if_neg]; intro h; apply hv
          have h1 : a + v.1 = a := congrArg (fun p : Idx => p.1) h
          have h2 : b + v.2.1 = b := congrArg (fun p : Idx => p.2.1) h
          have h3 : 0 + v.2.2 = c := congrArg (fun p : Idx => p.2.2) h
          ext <;> dsimp <;> omega
        · intro h; exact absurd hc_mem h
      · rw [Finsupp.notMem_support_iff.mp hc_mem, mul_zero]
        apply Finset.sum_eq_zero; intro v hv
        split_ifs with h
        · exfalso; apply hc_mem
          have heq : v = (0, 0, c) := by
            have h1 : a + v.1 = a := congrArg (fun p : Idx => p.1) h
            have h2 : b + v.2.1 = b := congrArg (fun p : Idx => p.2.1) h
            have h3 : 0 + v.2.2 = c := congrArg (fun p : Idx => p.2.2) h
            ext <;> dsimp <;> omega
          rwa [← heq]
        · rfl
    · intro u hu hne
      apply Finset.sum_eq_zero; intro v hv
      split_ifs with h
      · have hu0 : u.2.2 = 0 := by
          by_contra hc
          have h0 := hAB u.1 u.2.1 u.2.2
          rw [if_neg hc] at h0
          exact Finsupp.mem_support_iff.mp hu h0
        have hv0 : v.1 = 0 ∧ v.2.1 = 0 := by
          by_contra hc; push Not at hc
          exact Finsupp.mem_support_iff.mp hv (C_pow_eq_zero_of_ne k (by tauto))
        exfalso; apply hne
        have h1 : u.1 + v.1 = a := congrArg (fun p : Idx => p.1) h
        have h2 : u.2.1 + v.2.1 = b := congrArg (fun p : Idx => p.2.1) h
        ext <;> dsimp <;> omega
      · rfl
    · intro h; exact absurd hab_mem h
  · have h0 := Finsupp.notMem_support_iff.mp hab_mem
    rw [hAB, if_pos rfl] at h0
    rw [h0, zero_mul]
    apply Finset.sum_eq_zero; intro u hu
    apply Finset.sum_eq_zero; intro v hv
    split_ifs with h
    · have hu0 : u.2.2 = 0 := by
        by_contra hc
        have h' := hAB u.1 u.2.1 u.2.2
        rw [if_neg hc] at h'
        exact Finsupp.mem_support_iff.mp hu h'
      have hv0 : v.1 = 0 ∧ v.2.1 = 0 := by
        by_contra hc; push Not at hc
        exact Finsupp.mem_support_iff.mp hv (C_pow_eq_zero_of_ne k (by tauto))
      exfalso; apply hab_mem
      have heq : u = (a, b, 0) := by
        have h1 : u.1 + v.1 = a := congrArg (fun p : Idx => p.1) h
        have h2 : u.2.1 + v.2.1 = b := congrArg (fun p : Idx => p.2.1) h
        ext <;> dsimp <;> omega
      rwa [← heq]
    · rfl

private lemma InBox_Lam : InBox 1 Lam := by
  intro u hu
  have hne := Finsupp.mem_support_iff.mp hu
  have heq := Lam_pow_coeff 1 u.1 u.2.1 u.2.2
  rw [pow_one, pow_one, pow_one, pow_one] at heq
  rw [heq] at hne
  have h1 : A_poly.coeff (u.1, 0, 0) ≠ 0 := fun h => hne (by simp [h])
  have h2 : B_poly.coeff (0, u.2.1, 0) ≠ 0 := fun h => hne (by simp [h])
  have h3 : C_poly.coeff (0, 0, u.2.2) ≠ 0 := fun h => hne (by simp [h])
  exact ⟨(InBox_A _ (Finsupp.mem_support_iff.mpr h1)).1,
         (InBox_B _ (Finsupp.mem_support_iff.mpr h2)).2.1,
         (InBox_C _ (Finsupp.mem_support_iff.mpr h3)).2.2⟩

private lemma InBox_F : InBox 1 F :=
  InBox_sub InBox_Lam (InBox_single ⟨by norm_num, by norm_num, by norm_num⟩ 6)

/-- Recurrence connecting 1D Laurent powers to ordinary polynomials `X^2 + b X + c`. -/
private noncomputable def quadP (b c : ℤ) : Polynomial ℤ :=
  Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c

private lemma A_pow_eq_quadP (k : ℕ) (a : ℤ) :
    (A_poly ^ k).coeff (a, 0, 0) =
      if 0 ≤ (k : ℤ) + a then ((quadP (-4) 1) ^ k).coeff ((k : ℤ) + a).toNat else 0 := by
  induction k generalizing a with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_add]
    change (AddMonoidAlgebra.single (0, 0, 0) (1 : ℤ) : R).coeff (a, 0, 0) = _
    rw [coeff_single_apply]
    by_cases ha : a = 0
    · subst ha; simp
    · rw [if_neg (by intro h; apply ha; exact (Prod.mk.inj h).1.symm)]
      split_ifs with h0
      · have hpos : a.toNat ≠ 0 := by omega
        simp [Polynomial.coeff_one, hpos]
      · rfl
  | succ k ih =>
    have hmul : (A_poly ^ (k + 1)).coeff (a, 0, 0) =
        (A_poly ^ k).coeff (a - 1, 0, 0) + (-4) * (A_poly ^ k).coeff (a, 0, 0) +
          (A_poly ^ k).coeff (a + 1, 0, 0) := by
      have hexp : A_poly ^ (k + 1) =
          AddMonoidAlgebra.single (1, 0, 0) 1 * A_poly ^ k +
          AddMonoidAlgebra.single (0, 0, 0) (-4) * A_poly ^ k +
          AddMonoidAlgebra.single (-1, 0, 0) 1 * A_poly ^ k := by
        rw [pow_succ']; nth_rw 1 [A_poly]; ring
      rw [hexp, coeff_add_apply, coeff_add_apply,
          coeff_single_mul, coeff_single_mul, coeff_single_mul]
      have h1 : ((a, 0, 0) : Idx) - (1, 0, 0) = (a - 1, 0, 0) := by ext <;> simp
      have h2 : ((a, 0, 0) : Idx) - (0, 0, 0) = (a, 0, 0) := by ext <;> simp
      have h3 : ((a, 0, 0) : Idx) - (-1, 0, 0) = (a + 1, 0, 0) := by ext <;> simp
      rw [h1, h2, h3]; ring
    rw [hmul, ih (a - 1), ih a, ih (a + 1)]
    have hq : ((quadP (-4) 1) ^ (k + 1)) =
        (Polynomial.X ^ 2 + Polynomial.C (-4) * Polynomial.X + Polynomial.C 1) * (quadP (-4) 1) ^ k := by
      rw [pow_succ', quadP]
    by_cases h0 : 0 ≤ ((k + 1 : ℕ) : ℤ) + a
    · rw [if_pos h0, hq]
      set m : ℕ := (((k + 1 : ℕ) : ℤ) + a).toNat
      have hm : (m : ℤ) = (k : ℤ) + 1 + a := by push_cast [m]; omega
      rw [add_mul, add_mul, Polynomial.coeff_add, Polynomial.coeff_add,
          mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
      have hc2 : (Polynomial.X ^ 2 * (quadP (-4) 1) ^ k).coeff m =
          if 2 ≤ m then ((quadP (-4) 1) ^ k).coeff (m - 2) else 0 := by
        cases m with
        | zero => simp
        | succ m' =>
          cases m' with
          | zero => simp [pow_two, mul_assoc]
          | succ m'' => simp [Polynomial.coeff_X_pow_mul]
      have hc1 : (Polynomial.X * (quadP (-4) 1) ^ k).coeff m =
          if 1 ≤ m then ((quadP (-4) 1) ^ k).coeff (m - 1) else 0 := by
        cases m with
        | zero => simp
        | succ m' => simp [Polynomial.coeff_X_mul]
      rw [hc2, hc1]
      have e1 : (0 ≤ (k : ℤ) + (a - 1)) ↔ 2 ≤ m := by omega
      have e2 : (0 ≤ (k : ℤ) + a) ↔ 1 ≤ m := by omega
      have e3 : 0 ≤ (k : ℤ) + (a + 1) := by omega
      rw [if_pos e3]
      have t3 : ((k : ℤ) + (a + 1)).toNat = m := by omega
      rw [t3]
      by_cases hm2 : 2 ≤ m
      · rw [if_pos (e1.mpr hm2), if_pos (e2.mpr (by omega)), if_pos hm2, if_pos (by omega)]
        have t1 : ((k : ℤ) + (a - 1)).toNat = m - 2 := by omega
        have t2 : ((k : ℤ) + a).toNat = m - 1 := by omega
        rw [t1, t2]; ring
      · rw [if_neg (mt e1.mp hm2), if_neg hm2]
        by_cases hm1 : 1 ≤ m
        · rw [if_pos (e2.mpr hm1), if_pos hm1]
          have t2 : ((k : ℤ) + a).toNat = m - 1 := by omega
          rw [t2]; ring
        · rw [if_neg (mt e2.mp hm1), if_neg hm1]; ring
    · rw [if_neg h0]
      have h1 : ¬ 0 ≤ (k : ℤ) + (a - 1) := by omega
      have h2 : ¬ 0 ≤ (k : ℤ) + a := by omega
      have h3 : ¬ 0 ≤ (k : ℤ) + (a + 1) := by omega
      rw [if_neg h1, if_neg h2, if_neg h3]; ring

private lemma B_pow_eq_quadP (k : ℕ) (b : ℤ) :
    (B_poly ^ k).coeff (0, b, 0) =
      if 0 ≤ (k : ℤ) + b then ((quadP (-1) (-1)) ^ k).coeff ((k : ℤ) + b).toNat else 0 := by
  induction k generalizing b with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_add]
    change (AddMonoidAlgebra.single (0, 0, 0) (1 : ℤ) : R).coeff (0, b, 0) = _
    rw [coeff_single_apply]
    by_cases hb : b = 0
    · subst hb; simp
    · rw [if_neg (by intro h; apply hb; exact (Prod.mk.inj (Prod.mk.inj h).2).1.symm)]
      split_ifs with h0
      · have hpos : b.toNat ≠ 0 := by omega
        simp [Polynomial.coeff_one, hpos]
      · rfl
  | succ k ih =>
    have hmul : (B_poly ^ (k + 1)).coeff (0, b, 0) =
        (B_poly ^ k).coeff (0, b - 1, 0) + (-1) * (B_poly ^ k).coeff (0, b, 0) +
          (-1) * (B_poly ^ k).coeff (0, b + 1, 0) := by
      have hexp : B_poly ^ (k + 1) =
          AddMonoidAlgebra.single (0, 1, 0) 1 * B_poly ^ k +
          AddMonoidAlgebra.single (0, 0, 0) (-1) * B_poly ^ k +
          AddMonoidAlgebra.single (0, -1, 0) (-1) * B_poly ^ k := by
        rw [pow_succ']; nth_rw 1 [B_poly]; ring
      rw [hexp, coeff_add_apply, coeff_add_apply,
          coeff_single_mul, coeff_single_mul, coeff_single_mul]
      have h1 : ((0, b, 0) : Idx) - (0, 1, 0) = (0, b - 1, 0) := by ext <;> simp
      have h2 : ((0, b, 0) : Idx) - (0, 0, 0) = (0, b, 0) := by ext <;> simp
      have h3 : ((0, b, 0) : Idx) - (0, -1, 0) = (0, b + 1, 0) := by ext <;> simp
      rw [h1, h2, h3]; ring
    rw [hmul, ih (b - 1), ih b, ih (b + 1)]
    have hq : ((quadP (-1) (-1)) ^ (k + 1)) =
        (Polynomial.X ^ 2 + Polynomial.C (-1) * Polynomial.X + Polynomial.C (-1)) * (quadP (-1) (-1)) ^ k := by
      rw [pow_succ', quadP]
    by_cases h0 : 0 ≤ ((k + 1 : ℕ) : ℤ) + b
    · rw [if_pos h0, hq]
      set m : ℕ := (((k + 1 : ℕ) : ℤ) + b).toNat
      have hm : (m : ℤ) = (k : ℤ) + 1 + b := by push_cast [m]; omega
      rw [add_mul, add_mul, Polynomial.coeff_add, Polynomial.coeff_add,
          mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
      have hc2 : (Polynomial.X ^ 2 * (quadP (-1) (-1)) ^ k).coeff m =
          if 2 ≤ m then ((quadP (-1) (-1)) ^ k).coeff (m - 2) else 0 := by
        cases m with
        | zero => simp
        | succ m' =>
          cases m' with
          | zero => simp [pow_two, mul_assoc]
          | succ m'' => simp [Polynomial.coeff_X_pow_mul]
      have hc1 : (Polynomial.X * (quadP (-1) (-1)) ^ k).coeff m =
          if 1 ≤ m then ((quadP (-1) (-1)) ^ k).coeff (m - 1) else 0 := by
        cases m with
        | zero => simp
        | succ m' => simp [Polynomial.coeff_X_mul]
      rw [hc2, hc1]
      have e1 : (0 ≤ (k : ℤ) + (b - 1)) ↔ 2 ≤ m := by omega
      have e2 : (0 ≤ (k : ℤ) + b) ↔ 1 ≤ m := by omega
      have e3 : 0 ≤ (k : ℤ) + (b + 1) := by omega
      rw [if_pos e3]
      have t3 : ((k : ℤ) + (b + 1)).toNat = m := by omega
      rw [t3]
      by_cases hm2 : 2 ≤ m
      · rw [if_pos (e1.mpr hm2), if_pos (e2.mpr (by omega)), if_pos hm2, if_pos (by omega)]
        have t1 : ((k : ℤ) + (b - 1)).toNat = m - 2 := by omega
        have t2 : ((k : ℤ) + b).toNat = m - 1 := by omega
        rw [t1, t2]
      · rw [if_neg (mt e1.mp hm2), if_neg hm2]
        by_cases hm1 : 1 ≤ m
        · rw [if_pos (e2.mpr hm1), if_pos hm1]
          have t2 : ((k : ℤ) + b).toNat = m - 1 := by omega
          rw [t2]
        · rw [if_neg (mt e2.mp hm1), if_neg hm1]
    · rw [if_neg h0]
      have h1 : ¬ 0 ≤ (k : ℤ) + (b - 1) := by omega
      have h2 : ¬ 0 ≤ (k : ℤ) + b := by omega
      have h3 : ¬ 0 ≤ (k : ℤ) + (b + 1) := by omega
      rw [if_neg h1, if_neg h2, if_neg h3]; ring

private lemma C_pow_eq_quadP (k : ℕ) (c : ℤ) :
    (C_poly ^ k).coeff (0, 0, c) =
      if 0 ≤ (k : ℤ) + c then ((quadP (-1) (-1)) ^ k).coeff ((k : ℤ) + c).toNat else 0 := by
  induction k generalizing c with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_add]
    change (AddMonoidAlgebra.single (0, 0, 0) (1 : ℤ) : R).coeff (0, 0, c) = _
    rw [coeff_single_apply]
    by_cases hc : c = 0
    · subst hc; simp
    · rw [if_neg (by intro h; apply hc; exact (Prod.mk.inj (Prod.mk.inj h).2).2.symm)]
      split_ifs with h0
      · have hpos : c.toNat ≠ 0 := by omega
        simp [Polynomial.coeff_one, hpos]
      · rfl
  | succ k ih =>
    have hmul : (C_poly ^ (k + 1)).coeff (0, 0, c) =
        (C_poly ^ k).coeff (0, 0, c - 1) + (-1) * (C_poly ^ k).coeff (0, 0, c) +
          (-1) * (C_poly ^ k).coeff (0, 0, c + 1) := by
      have hexp : C_poly ^ (k + 1) =
          AddMonoidAlgebra.single (0, 0, 1) 1 * C_poly ^ k +
          AddMonoidAlgebra.single (0, 0, 0) (-1) * C_poly ^ k +
          AddMonoidAlgebra.single (0, 0, -1) (-1) * C_poly ^ k := by
        rw [pow_succ']; nth_rw 1 [C_poly]; ring
      rw [hexp, coeff_add_apply, coeff_add_apply,
          coeff_single_mul, coeff_single_mul, coeff_single_mul]
      have h1 : ((0, 0, c) : Idx) - (0, 0, 1) = (0, 0, c - 1) := by ext <;> simp
      have h2 : ((0, 0, c) : Idx) - (0, 0, 0) = (0, 0, c) := by ext <;> simp
      have h3 : ((0, 0, c) : Idx) - (0, 0, -1) = (0, 0, c + 1) := by ext <;> simp
      rw [h1, h2, h3]; ring
    rw [hmul, ih (c - 1), ih c, ih (c + 1)]
    have hq : ((quadP (-1) (-1)) ^ (k + 1)) =
        (Polynomial.X ^ 2 + Polynomial.C (-1) * Polynomial.X + Polynomial.C (-1)) * (quadP (-1) (-1)) ^ k := by
      rw [pow_succ', quadP]
    by_cases h0 : 0 ≤ ((k + 1 : ℕ) : ℤ) + c
    · rw [if_pos h0, hq]
      set m : ℕ := (((k + 1 : ℕ) : ℤ) + c).toNat
      have hm : (m : ℤ) = (k : ℤ) + 1 + c := by push_cast [m]; omega
      rw [add_mul, add_mul, Polynomial.coeff_add, Polynomial.coeff_add,
          mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
      have hc2 : (Polynomial.X ^ 2 * (quadP (-1) (-1)) ^ k).coeff m =
          if 2 ≤ m then ((quadP (-1) (-1)) ^ k).coeff (m - 2) else 0 := by
        cases m with
        | zero => simp
        | succ m' =>
          cases m' with
          | zero => simp [pow_two, mul_assoc]
          | succ m'' => simp [Polynomial.coeff_X_pow_mul]
      have hc1 : (Polynomial.X * (quadP (-1) (-1)) ^ k).coeff m =
          if 1 ≤ m then ((quadP (-1) (-1)) ^ k).coeff (m - 1) else 0 := by
        cases m with
        | zero => simp
        | succ m' => simp [Polynomial.coeff_X_mul]
      rw [hc2, hc1]
      have e1 : (0 ≤ (k : ℤ) + (c - 1)) ↔ 2 ≤ m := by omega
      have e2 : (0 ≤ (k : ℤ) + c) ↔ 1 ≤ m := by omega
      have e3 : 0 ≤ (k : ℤ) + (c + 1) := by omega
      rw [if_pos e3]
      have t3 : ((k : ℤ) + (c + 1)).toNat = m := by omega
      rw [t3]
      by_cases hm2 : 2 ≤ m
      · rw [if_pos (e1.mpr hm2), if_pos (e2.mpr (by omega)), if_pos hm2, if_pos (by omega)]
        have t1 : ((k : ℤ) + (c - 1)).toNat = m - 2 := by omega
        have t2 : ((k : ℤ) + c).toNat = m - 1 := by omega
        rw [t1, t2]
      · rw [if_neg (mt e1.mp hm2), if_neg hm2]
        by_cases hm1 : 1 ≤ m
        · rw [if_pos (e2.mpr hm1), if_pos hm1]
          have t2 : ((k : ℤ) + c).toNat = m - 1 := by omega
          rw [t2]
        · rw [if_neg (mt e2.mp hm1), if_neg hm1]
    · rw [if_neg h0]
      have h1 : ¬ 0 ≤ (k : ℤ) + (c - 1) := by omega
      have h2 : ¬ 0 ≤ (k : ℤ) + c := by omega
      have h3 : ¬ 0 ≤ (k : ℤ) + (c + 1) := by omega
      rw [if_neg h1, if_neg h2, if_neg h3]; ring

private lemma poly_coeff_comp_neg_X (P : Polynomial ℤ) (n : ℕ) :
    (P.comp (-Polynomial.X)).coeff n = (-1) ^ n * P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial m a =>
    rw [Polynomial.monomial_comp,
        show (-Polynomial.X : Polynomial ℤ) = Polynomial.C (-1) * Polynomial.X by simp,
        mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    by_cases h : m = n
    · subst h; simp [mul_comm]
    · simp [h, Ne.symm h]

private lemma quadP_neg_coeff (b c : ℤ) (k : ℕ) :
    ((quadP (-b) c) ^ k).coeff k = (-1) ^ k * T k b c := by
  have hcomp : (quadP b c).comp (-Polynomial.X) = quadP (-b) c := by
    simp only [quadP, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_comp, map_neg]
    ring
  rw [← hcomp, ← Polynomial.pow_comp, poly_coeff_comp_neg_X]
  rfl

private lemma CT_Lam_pow (k : ℕ) : (Lam ^ k).coeff (0, 0, 0) = (-1) ^ k * U k := by
  rw [Lam_pow_coeff, A_pow_eq_quadP, B_pow_eq_quadP, C_pow_eq_quadP]
  simp only [add_zero, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
  rw [quadP_neg_coeff 4 1 k, quadP_neg_coeff 1 (-1) k, U]
  have hsq : ((-1 : ℤ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  calc ((-1 : ℤ) ^ k * T k 4 1) * ((-1) ^ k * T k 1 (-1)) * ((-1) ^ k * T k 1 (-1))
      = (-1) ^ k * (((-1) ^ k) ^ 2) * (T k 4 1 * T k 1 (-1) ^ 2) := by ring
    _ = (-1) ^ k * (T k 4 1 * T k 1 (-1) ^ 2) := by rw [hsq, mul_one]

/-- Computable 1D coefficient evaluator for `(X^2 + b X + c)^k` matching `quadP`. -/
private def qCoeff (b c : ℤ) : ℕ → ℕ → ℤ
  | 0, m => if m = 0 then 1 else 0
  | k + 1, 0 => c * qCoeff b c k 0
  | k + 1, 1 => b * qCoeff b c k 0 + c * qCoeff b c k 1
  | k + 1, m + 2 => qCoeff b c k m + b * qCoeff b c k (m + 1) + c * qCoeff b c k (m + 2)

private lemma qCoeff_eq (b c : ℤ) (k m : ℕ) :
    qCoeff b c k m = ((quadP b c) ^ k).coeff m := by
  induction k generalizing m with
  | zero => simp [qCoeff, Polynomial.coeff_one]
  | succ k ih =>
    have hq : (quadP b c) ^ (k + 1) =
        (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) * (quadP b c) ^ k := by
      rw [pow_succ', quadP]
    rw [hq, add_mul, add_mul, Polynomial.coeff_add, Polynomial.coeff_add,
        mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    cases m with
    | zero =>
      simp only [qCoeff, ih 0, pow_two, mul_assoc, Polynomial.coeff_X_mul_zero, mul_zero, zero_add]
    | succ m' =>
      cases m' with
      | zero =>
        simp only [qCoeff, ih 0, ih 1, pow_two, mul_assoc, Polynomial.coeff_X_mul,
          Polynomial.coeff_X_mul_zero, zero_add]
      | succ m'' =>
        simp only [qCoeff, ih m'', ih (m'' + 1), ih (m'' + 2),
          Polynomial.coeff_X_pow_mul, Polynomial.coeff_X_mul]

private def evalA (k : ℕ) (a : ℤ) : ℤ :=
  if 0 ≤ (k : ℤ) + a then qCoeff (-4) 1 k ((k : ℤ) + a).toNat else 0

private def evalB (k : ℕ) (b : ℤ) : ℤ :=
  if 0 ≤ (k : ℤ) + b then qCoeff (-1) (-1) k ((k : ℤ) + b).toNat else 0

private lemma F_pow_coeff_eq (n : ℕ) (a b c : ℤ) :
    (F ^ n).coeff (a, b, c) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℤ) * (-6) ^ (n - k) * evalA k a * evalB k b * evalB k c := by
  have hF : F = Lam + AddMonoidAlgebra.single (0, 0, 0) (-6) := by
    unfold F
    apply AddMonoidAlgebra.coeff_injective
    ext u
    rw [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add]
    change Lam.coeff u - (AddMonoidAlgebra.single (0, 0, 0) (6 : ℤ) : R).coeff u =
      Lam.coeff u + (AddMonoidAlgebra.single (0, 0, 0) (-6 : ℤ) : R).coeff u
    rw [coeff_single_apply, coeff_single_apply]
    split_ifs <;> ring
  rw [hF, add_pow, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro k _
  have hpow : (AddMonoidAlgebra.single ((0, 0, 0) : Idx) (-6) : R) ^ (n - k) =
      AddMonoidAlgebra.single (0, 0, 0) ((-6) ^ (n - k)) := by
    induction (n - k) with
    | zero => rfl
    | succ m ihm =>
      rw [pow_succ, ihm, AddMonoidAlgebra.single_mul_single,
          show ((0, 0, 0) : Idx) + (0, 0, 0) = (0, 0, 0) by rfl, pow_succ]
  have hcast : ((n.choose k : ℕ) : R) = AddMonoidAlgebra.single (0, 0, 0) (n.choose k : ℤ) := by
    rw [single_zero_eq_zsmul_one]; simp
  rw [hpow, hcast, coeff_mul_single_zero, coeff_mul_single_zero,
      Lam_pow_coeff, A_pow_eq_quadP, B_pow_eq_quadP, C_pow_eq_quadP]
  simp only [evalA, evalB, qCoeff_eq]
  ring

private def C5F9_eval (a b c : ℤ) : ℤ :=
  ∑ k ∈ Finset.range 10,
    (Nat.choose 9 k : ℤ) * (-6) ^ (9 - k) * evalA k (5 * a) * evalB k (5 * b) * evalB k (5 * c)

private def CT_F4_eval : ℤ :=
  ∑ k ∈ Finset.range 5,
    (Nat.choose 4 k : ℤ) * (-6) ^ (4 - k) * evalA k 0 * evalB k 0 * evalB k 0

private lemma CT_F4_eq : (F ^ 4).coeff (0, 0, 0) = 72790 := by
  have h1 : (F ^ 4).coeff (0, 0, 0) = CT_F4_eval := F_pow_coeff_eq 4 0 0 0
  have h2 : CT_F4_eval = 72790 := by decide
  exact h1.trans h2

private lemma C5_F4_eq : C5 (F ^ 4) = AddMonoidAlgebra.single (0, 0, 0) 72790 := by
  have hbox : InBox 0 (C5 (F ^ 4)) := InBox_C5 (by simpa using InBox_pow InBox_F 4)
  rw [InBox_zero_eq_single hbox, CT_C5, CT_F4_eq]

private lemma C5_F9_mod25 (u : Idx) : (25 : ℤ) ∣ (C5 (F ^ 9)).coeff u := by
  by_cases hbox : |u.1| ≤ 1 ∧ |u.2.1| ≤ 1 ∧ |u.2.2| ≤ 1
  · rcases u with ⟨a, b, c⟩
    rw [C5_coeff]
    change (25 : ℤ) ∣ (F ^ 9).coeff (5 * a, 5 * b, 5 * c)
    rw [F_pow_coeff_eq 9 (5 * a) (5 * b) (5 * c)]
    change (25 : ℤ) ∣ C5F9_eval a b c
    dsimp at hbox
    have ha' := abs_le.mp hbox.1
    have hb' := abs_le.mp hbox.2.1
    have hc' := abs_le.mp hbox.2.2
    have ha : a = -1 ∨ a = 0 ∨ a = 1 := by omega
    have hb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
    have hc : c = -1 ∨ c = 0 ∨ c = 1 := by omega
    rcases ha with rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    decide
  · have hmem : u ∉ (C5 (F ^ 9)).coeff.support := by
      intro hu
      have hb : InBox 1 (C5 (F ^ 9)) := InBox_C5 (by simpa using InBox_pow InBox_F 9)
      exact hbox (hb u hu)
    rw [Finsupp.notMem_support_iff.mp hmem]
    exact dvd_zero _

/-- The exact mod-5 invariant on the line spanned by `F`: `C5 (F^4 * E) ≡ 2 • F (mod 5)`. -/
private lemma exists_E_and_invariant :
    ∃ E W : R, InBox 5 E ∧ InBox 1 W ∧
      F ^ 5 = σ F + (5 : ℤ) • E ∧ C5 (F ^ 4 * E) = (2 : ℤ) • F + (5 : ℤ) • W := by
  obtain ⟨E, hEbox, hEeq⟩ := frobenius_mod5 F InBox_F
  have hF9 : C5 (F ^ 9) = (5 : ℤ) • ((14558 : ℤ) • F + C5 (F ^ 4 * E)) := by
    have hsplit : F ^ 9 = F ^ 4 * σ F + (5 : ℤ) • (F ^ 4 * E) := by
      calc F ^ 9 = F ^ 4 * F ^ 5 := by rw [← pow_add]
        _ = F ^ 4 * (σ F + (5 : ℤ) • E) := by rw [hEeq]
        _ = F ^ 4 * σ F + (5 : ℤ) • (F ^ 4 * E) := by rw [mul_add, mul_smul_comm]
    rw [hsplit, map_add, C5_mul_σ_right, C5_F4_eq, C5_zsmul, single_zero_mul, smul_add, smul_smul]
    norm_num
  have hdiv5 : ∀ u : Idx, (5 : ℤ) ∣ (C5 (F ^ 4 * E) - (2 : ℤ) • F).coeff u := by
    intro u
    have h25 := C5_F9_mod25 u
    rw [hF9, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at h25
    obtain ⟨q, hq⟩ := h25
    have h5 : (14558 : ℤ) * F.coeff u + (C5 (F ^ 4 * E)).coeff u = 5 * q := by
      rw [coeff_add_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hq
      omega
    refine ⟨q - 2912 * F.coeff u, ?_⟩
    rw [coeff_sub_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    omega
  let diff : R := C5 (F ^ 4 * E) - (2 : ℤ) • F
  have hdiff_box : InBox 1 diff := by
    apply InBox_sub
    · apply InBox_C5
      have h4E : InBox (4 * 1 + 5) (F ^ 4 * E) := InBox_mul (InBox_pow InBox_F 4) hEbox
      simpa using h4E
    · exact InBox_zsmul 2 InBox_F
  let W : R := AddMonoidAlgebra.ofCoeff (Finsupp.onFinset diff.coeff.support (fun u => diff.coeff u / 5) (by
    intro u hu
    rw [Finsupp.mem_support_iff]
    intro h0; exact hu (by simp [h0])))
  have hW_eq : (5 : ℤ) • W = diff := by
    apply AddMonoidAlgebra.coeff_injective
    ext u
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    dsimp [W]
    rw [AddMonoidAlgebra.coeff_ofCoeff]
    exact Int.mul_ediv_cancel' (hdiv5 u)
  have hW_box : InBox 1 W := by
    intro u hu
    apply hdiff_box u
    rw [Finsupp.mem_support_iff] at hu ⊢
    dsimp [W] at hu
    rw [AddMonoidAlgebra.coeff_ofCoeff] at hu
    intro h0
    change diff.coeff u / 5 ≠ 0 at hu
    rw [h0] at hu
    exact hu (by norm_num)
  refine ⟨E, W, hEbox, hW_box, hEeq, ?_⟩
  have : C5 (F ^ 4 * E) = (2 : ℤ) • F + diff := by simp [diff]
  rw [this, hW_eq]

/-! ### Section 3: Pole-two Cartier module in `PowerSeries R` -/

private lemma ps_coeff_X_mul_zero (S : PowerSeries R) :
    PowerSeries.coeff 0 (PowerSeries.X * S) = 0 := by
  rw [PowerSeries.coeff_mul]
  simp [PowerSeries.coeff_X]

private lemma ps_coeff_X_mul_succ (n : ℕ) (S : PowerSeries R) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * S) = PowerSeries.coeff n S := by
  have h := PowerSeries.coeff_X_pow_mul S n 1
  simp [add_comm] at h ⊢

private noncomputable def Q : PowerSeries R :=
  1 - PowerSeries.X * PowerSeries.C F

private noncomputable def Qinv : PowerSeries R :=
  PowerSeries.mk (fun n => F ^ n)

private lemma Q_mul_Qinv : Q * Qinv = 1 := by
  apply PowerSeries.ext; intro n
  rw [Q, sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
  cases n with
  | zero =>
    rw [if_pos rfl, mul_assoc, ps_coeff_X_mul_zero]
    simp [Qinv]
  | succ n =>
    rw [if_neg (Nat.succ_ne_zero n), mul_assoc, ps_coeff_X_mul_succ, PowerSeries.coeff_C_mul]
    simp [Qinv, pow_succ']

/-- Frobenius-expanded ring hom `σPS : PowerSeries R →+* PowerSeries R` sending `∑ c_n t^n ↦ ∑ σ(c_n) t^(5n)`. -/
private noncomputable def σPS : PowerSeries R →+* PowerSeries R where
  toFun S := PowerSeries.mk (fun n => if 5 ∣ n then σ (PowerSeries.coeff (n / 5) S) else 0)
  map_one' := by
    apply PowerSeries.ext; intro n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    cases n with
    | zero => simp [PowerSeries.coeff_one]
    | succ n =>
      rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n)]
      by_cases h5 : 5 ∣ n + 1
      · have hne : (n + 1) / 5 ≠ 0 := by obtain ⟨q, hq⟩ := h5; omega
        rw [if_pos h5, if_neg hne, map_zero]
      · rw [if_neg h5]
  map_zero' := by apply PowerSeries.ext; intro n; simp
  map_add' S₁ S₂ := by
    apply PowerSeries.ext; intro n
    simp only [PowerSeries.coeff_mk, map_add]
    split_ifs <;> simp
  map_mul' S₁ S₂ := by
    apply PowerSeries.ext; intro n
    rw [PowerSeries.coeff_mk]
    by_cases h5 : 5 ∣ n
    · rw [if_pos h5]
      obtain ⟨m, rfl⟩ := h5
      rw [Nat.mul_div_cancel_left m (by decide : 0 < 5), PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
      simp only [map_mul, PowerSeries.coeff_mk]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        (if 5 ∣ i then σ (PowerSeries.coeff (i / 5) S₁) else 0) *
        (if 5 ∣ j then σ (PowerSeries.coeff (j / 5) S₂) else 0))]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
        σ (PowerSeries.coeff a S₁) * σ (PowerSeries.coeff b S₂))]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (5 * m + 1)) (fun i => 5 ∣ i)]
      have hzero : ∑ i ∈ (Finset.range (5 * m + 1)).filter (fun i => ¬ 5 ∣ i),
          (if 5 ∣ i then σ (PowerSeries.coeff (i / 5) S₁) else 0) *
          (if 5 ∣ 5 * m - i then σ (PowerSeries.coeff ((5 * m - i) / 5) S₂) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hndvd : ¬ 5 ∣ i := (Finset.mem_filter.mp hi).2
        simp [hndvd]
      rw [hzero, add_zero]
      apply Finset.sum_nbij (fun a => 5 * a)
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
        exact ⟨by omega, dvd_mul_right 5 a⟩
      · intro a₁ _ a₂ _ h; dsimp at h; omega
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
        obtain ⟨a, rfl⟩ := hi.2
        exact ⟨a, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), rfl⟩
      · intro a ha
        rw [Finset.mem_range] at ha
        have h1 : 5 ∣ 5 * a := dvd_mul_right 5 a
        have h2 : 5 ∣ 5 * m - 5 * a := by
          rw [← Nat.mul_sub_left_distrib]; exact dvd_mul_right 5 _
        rw [if_pos h1, if_pos h2, Nat.mul_div_cancel_left a (by decide : 0 < 5),
            show (5 * m - 5 * a) / 5 = m - a by omega]
    · rw [if_neg h5]
      symm
      rw [PowerSeries.coeff_mul]
      simp only [PowerSeries.coeff_mk]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        (if 5 ∣ i then σ (PowerSeries.coeff (i / 5) S₁) else 0) *
        (if 5 ∣ j then σ (PowerSeries.coeff (j / 5) S₂) else 0))]
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      by_cases h1 : 5 ∣ i
      · have h2 : ¬ 5 ∣ (n - i) := fun h2 => h5 (by
          have : i + (n - i) = n := by omega
          rw [← this]; exact dvd_add h1 h2)
        simp [h1, h2]
      · simp [h1]

@[simp]
private lemma coeff_σPS (n : ℕ) (S : PowerSeries R) :
    PowerSeries.coeff n (σPS S) = if 5 ∣ n then σ (PowerSeries.coeff (n / 5) S) else 0 := by
  simp [σPS]

private noncomputable def U4 : PowerSeries R →+ PowerSeries R where
  toFun S := PowerSeries.mk (fun m => C5 (PowerSeries.coeff (5 * m + 4) S))
  map_zero' := by apply PowerSeries.ext; intro m; simp
  map_add' S₁ S₂ := by apply PowerSeries.ext; intro m; simp

private noncomputable def U3 : PowerSeries R →+ PowerSeries R where
  toFun S := PowerSeries.mk (fun m => C5 (PowerSeries.coeff (5 * m + 3) S))
  map_zero' := by apply PowerSeries.ext; intro m; simp
  map_add' S₁ S₂ := by apply PowerSeries.ext; intro m; simp

@[simp]
private lemma coeff_U4 (m : ℕ) (S : PowerSeries R) :
    PowerSeries.coeff m (U4 S) = C5 (PowerSeries.coeff (5 * m + 4) S) := by
  simp [U4]

@[simp]
private lemma coeff_U3 (m : ℕ) (S : PowerSeries R) :
    PowerSeries.coeff m (U3 S) = C5 (PowerSeries.coeff (5 * m + 3) S) := by
  simp [U3]

private lemma U4_zsmul (c : ℤ) (S : PowerSeries R) : U4 (c • S) = c • U4 S := by
  apply PowerSeries.ext; intro m
  simp only [coeff_U4, map_zsmul]

private lemma U3_zsmul (c : ℤ) (S : PowerSeries R) : U3 (c • S) = c • U3 S := by
  apply PowerSeries.ext; intro m
  simp only [coeff_U3, map_zsmul]

private lemma coeff_U4_iter (s m : ℕ) (S : PowerSeries R) :
    PowerSeries.coeff m (U4^[s] S) = C5^[s] (PowerSeries.coeff ((m + 1) * 5 ^ s - 1) S) := by
  induction s generalizing m with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coeff_U4, ih (5 * m + 4)]
    congr 2
    have heq : (5 * m + 4 + 1) * 5 ^ s = (m + 1) * 5 ^ (s + 1) := by rw [pow_succ']; ring
    rw [heq]

private lemma coeff_U4_iter_U3 (s m : ℕ) (S : PowerSeries R) :
    PowerSeries.coeff m (U4^[s] (U3 S)) = C5^[s + 1] (PowerSeries.coeff ((m + 1) * 5 ^ (s + 1) - 2) S) := by
  rw [coeff_U4_iter, coeff_U3, ← Function.iterate_succ_apply]
  congr 2
  have hpos : 1 ≤ (m + 1) * 5 ^ s := Nat.mul_pos (by omega) (by positivity)
  have heq : 5 * ((m + 1) * 5 ^ s) = (m + 1) * 5 ^ (s + 1) := by rw [pow_succ']; ring
  have hsub : 5 * ((m + 1) * 5 ^ s - 1) + 3 = 5 * ((m + 1) * 5 ^ s) - 2 := by omega
  rw [hsub, heq]

private lemma U4_mul_σPS (N S : PowerSeries R) : U4 (N * σPS S) = U4 N * S := by
  apply PowerSeries.ext; intro m
  rw [coeff_U4, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => C5 (PowerSeries.coeff i N * PowerSeries.coeff j (σPS S)))]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a (U4 N) * PowerSeries.coeff b S)]
  have hfilter :
      ∑ i ∈ Finset.range (5 * m + 4 + 1),
        C5 (PowerSeries.coeff i N * PowerSeries.coeff (5 * m + 4 - i) (σPS S)) =
      ∑ a ∈ Finset.range (m + 1),
        C5 (PowerSeries.coeff (5 * a + 4) N * PowerSeries.coeff (5 * (m - a)) (σPS S)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (5 * m + 4 + 1)) (fun i => i % 5 = 4)]
    have hzero : ∑ i ∈ (Finset.range (5 * m + 4 + 1)).filter (fun i => ¬ i % 5 = 4),
        C5 (PowerSeries.coeff i N * PowerSeries.coeff (5 * m + 4 - i) (σPS S)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      have hndvd : ¬ 5 ∣ (5 * m + 4 - i) := by omega
      simp [coeff_σPS, hndvd]
    rw [hzero, add_zero]
    symm
    apply Finset.sum_nbij (fun a => 5 * a + 4)
    · intro a ha; simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢; omega
    · intro a₁ _ a₂ _ h; dsimp at h; omega
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
      exact ⟨i / 5, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
    · intro a ha
      rw [Finset.mem_range] at ha
      rw [show 5 * m + 4 - (5 * a + 4) = 5 * (m - a) by omega]
  rw [hfilter]
  apply Finset.sum_congr rfl
  intro a _
  have h5 : 5 ∣ 5 * (m - a) := dvd_mul_right 5 _
  have hdiv : (5 * (m - a)) / 5 = m - a := Nat.mul_div_cancel_left _ (by decide : 0 < 5)
  rw [coeff_σPS, if_pos h5, hdiv, C5_mul_σ_right, coeff_U4]

private lemma U3_mul_σPS (N S : PowerSeries R) : U3 (N * σPS S) = U3 N * S := by
  apply PowerSeries.ext; intro m
  rw [coeff_U3, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => C5 (PowerSeries.coeff i N * PowerSeries.coeff j (σPS S)))]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a (U3 N) * PowerSeries.coeff b S)]
  have hfilter :
      ∑ i ∈ Finset.range (5 * m + 3 + 1),
        C5 (PowerSeries.coeff i N * PowerSeries.coeff (5 * m + 3 - i) (σPS S)) =
      ∑ a ∈ Finset.range (m + 1),
        C5 (PowerSeries.coeff (5 * a + 3) N * PowerSeries.coeff (5 * (m - a)) (σPS S)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (5 * m + 3 + 1)) (fun i => i % 5 = 3)]
    have hzero : ∑ i ∈ (Finset.range (5 * m + 3 + 1)).filter (fun i => ¬ i % 5 = 3),
        C5 (PowerSeries.coeff i N * PowerSeries.coeff (5 * m + 3 - i) (σPS S)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      have hndvd : ¬ 5 ∣ (5 * m + 3 - i) := by omega
      simp [coeff_σPS, hndvd]
    rw [hzero, add_zero]
    symm
    apply Finset.sum_nbij (fun a => 5 * a + 3)
    · intro a ha; simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢; omega
    · intro a₁ _ a₂ _ h; dsimp at h; omega
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
      exact ⟨i / 5, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
    · intro a ha
      rw [Finset.mem_range] at ha
      rw [show 5 * m + 3 - (5 * a + 3) = 5 * (m - a) by omega]
  rw [hfilter]
  apply Finset.sum_congr rfl
  intro a _
  have h5 : 5 ∣ 5 * (m - a) := dvd_mul_right 5 _
  have hdiv : (5 * (m - a)) / 5 = m - a := Nat.mul_div_cancel_left _ (by decide : 0 < 5)
  rw [coeff_σPS, if_pos h5, hdiv, C5_mul_σ_right, coeff_U3]

/-- Box-graded power series: `coeff n P` has support inside `[-n, n]^3`. -/
private def BoxGraded (P : PowerSeries R) : Prop :=
  ∀ n : ℕ, InBox n (PowerSeries.coeff n P)

private lemma BoxGraded_add {P₁ P₂ : PowerSeries R} (h1 : BoxGraded P₁) (h2 : BoxGraded P₂) :
    BoxGraded (P₁ + P₂) := fun n => by rw [map_add]; exact InBox_add (h1 n) (h2 n)

private lemma BoxGraded_sub {P₁ P₂ : PowerSeries R} (h1 : BoxGraded P₁) (h2 : BoxGraded P₂) :
    BoxGraded (P₁ - P₂) := fun n => by rw [map_sub]; exact InBox_sub (h1 n) (h2 n)

private lemma BoxGraded_zsmul (c : ℤ) {P : PowerSeries R} (h : BoxGraded P) :
    BoxGraded (c • P) := fun n => by rw [map_zsmul]; exact InBox_zsmul c (h n)

private lemma BoxGraded_X_pow_C {d : ℕ} {H : R} (hH : InBox d H) :
    BoxGraded (PowerSeries.X ^ d * PowerSeries.C H) := by
  intro n
  rw [mul_comm, PowerSeries.coeff_C_mul_X_pow]
  split_ifs with h
  · subst h; exact hH
  · exact InBox_zero n

private lemma BoxGraded_one : BoxGraded (1 : PowerSeries R) := by
  have : (1 : PowerSeries R) = PowerSeries.X ^ 0 * PowerSeries.C 1 := by simp
  rw [this, AddMonoidAlgebra.one_def]
  exact BoxGraded_X_pow_C (InBox_single ⟨by norm_num, by norm_num, by norm_num⟩ 1)

private lemma BoxGraded_mul {P₁ P₂ : PowerSeries R} (h1 : BoxGraded P₁) (h2 : BoxGraded P₂) :
    BoxGraded (P₁ * P₂) := by
  intro n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    PowerSeries.coeff i P₁ * PowerSeries.coeff j P₂)]
  apply InBox_sum
  intro i hi
  have hle : i ≤ n := by have := Finset.mem_range.mp hi; omega
  have h12 : InBox (i + (n - i)) (PowerSeries.coeff i P₁ * PowerSeries.coeff (n - i) P₂) :=
    InBox_mul (h1 i) (h2 (n - i))
  rwa [Nat.add_sub_of_le hle] at h12

private lemma BoxGraded_pow {P : PowerSeries R} (h : BoxGraded P) (k : ℕ) : BoxGraded (P ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact BoxGraded_one
  | succ k ih => rw [pow_succ]; exact BoxGraded_mul ih h

private lemma BoxGraded_Q : BoxGraded Q := by
  unfold Q
  refine BoxGraded_sub BoxGraded_one ?_
  simpa using BoxGraded_X_pow_C (d := 1) InBox_F

/-- Degree bound for polynomial-like power series. -/
private def HasDegLt (P : PowerSeries R) (D : ℕ) : Prop :=
  ∀ n : ℕ, D ≤ n → PowerSeries.coeff n P = 0

private lemma HasDegLt_add {P₁ P₂ : PowerSeries R} {D : ℕ}
    (h1 : HasDegLt P₁ D) (h2 : HasDegLt P₂ D) : HasDegLt (P₁ + P₂) D := by
  intro n hn; rw [map_add, h1 n hn, h2 n hn, add_zero]

private lemma HasDegLt_sub {P₁ P₂ : PowerSeries R} {D : ℕ}
    (h1 : HasDegLt P₁ D) (h2 : HasDegLt P₂ D) : HasDegLt (P₁ - P₂) D := by
  intro n hn; rw [map_sub, h1 n hn, h2 n hn, sub_zero]

private lemma HasDegLt_zsmul (c : ℤ) {P : PowerSeries R} {D : ℕ}
    (h : HasDegLt P D) : HasDegLt (c • P) D := by
  intro n hn; rw [map_zsmul, h n hn, smul_zero]

private lemma HasDegLt_mono {P : PowerSeries R} {D₁ D₂ : ℕ} (h : D₁ ≤ D₂)
    (hP : HasDegLt P D₁) : HasDegLt P D₂ := fun n hn => hP n (h.trans hn)

private lemma HasDegLt_X_pow_C (d : ℕ) (H : R) :
    HasDegLt (PowerSeries.X ^ d * PowerSeries.C H) (d + 1) := by
  intro n hn
  rw [mul_comm, PowerSeries.coeff_C_mul_X_pow, if_neg (by omega)]

private lemma HasDegLt_mul {P₁ P₂ : PowerSeries R} {D₁ D₂ : ℕ}
    (h1 : HasDegLt P₁ (D₁ + 1)) (h2 : HasDegLt P₂ (D₂ + 1)) :
    HasDegLt (P₁ * P₂) (D₁ + D₂ + 1) := by
  intro n hn
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    PowerSeries.coeff i P₁ * PowerSeries.coeff j P₂)]
  apply Finset.sum_eq_zero
  intro i hi
  have hle : i ≤ n := by have := Finset.mem_range.mp hi; omega
  by_cases h : D₁ + 1 ≤ i
  · rw [h1 i h, zero_mul]
  · rw [h2 (n - i) (by omega), mul_zero]

private lemma HasDegLt_pow {P : PowerSeries R} {D : ℕ}
    (hP : HasDegLt P (D + 1)) (k : ℕ) : HasDegLt (P ^ k) (k * D + 1) := by
  induction k with
  | zero =>
    intro n hn
    simp only [zero_mul, zero_add] at hn
    rw [pow_zero, PowerSeries.coeff_one, if_neg (by omega)]
  | succ k ih =>
    rw [pow_succ, show (k + 1) * D + 1 = k * D + D + 1 by ring]
    exact HasDegLt_mul ih hP

private lemma U4_eq_finset_sum {N : PowerSeries R} {K : ℕ} (hdeg : HasDegLt N (5 * K)) :
    U4 N = ∑ s ∈ Finset.range K, PowerSeries.X ^ s * PowerSeries.C (C5 (PowerSeries.coeff (5 * s + 4) N)) := by
  apply PowerSeries.ext; intro m
  rw [map_sum, coeff_U4]
  by_cases hm : m < K
  · rw [Finset.sum_eq_single m]
    · rw [mul_comm (PowerSeries.X ^ m), PowerSeries.coeff_C_mul_X_pow, if_pos rfl]
    · intro s _ hs
      rw [mul_comm (PowerSeries.X ^ s), PowerSeries.coeff_C_mul_X_pow, if_neg (Ne.symm hs)]
    · intro h; exact absurd (Finset.mem_range.mpr hm) h
  · rw [hdeg (5 * m + 4) (by omega), map_zero]
    symm; apply Finset.sum_eq_zero
    intro s hs
    have : s < K := Finset.mem_range.mp hs
    rw [mul_comm (PowerSeries.X ^ s), PowerSeries.coeff_C_mul_X_pow, if_neg (by omega)]

private lemma U3_eq_finset_sum {N : PowerSeries R} {K : ℕ} (hdeg : HasDegLt N (5 * K)) :
    U3 N = ∑ s ∈ Finset.range K, PowerSeries.X ^ s * PowerSeries.C (C5 (PowerSeries.coeff (5 * s + 3) N)) := by
  apply PowerSeries.ext; intro m
  rw [map_sum, coeff_U3]
  by_cases hm : m < K
  · rw [Finset.sum_eq_single m]
    · rw [mul_comm (PowerSeries.X ^ m), PowerSeries.coeff_C_mul_X_pow, if_pos rfl]
    · intro s _ hs
      rw [mul_comm (PowerSeries.X ^ s), PowerSeries.coeff_C_mul_X_pow, if_neg (Ne.symm hs)]
    · intro h; exact absurd (Finset.mem_range.mpr hm) h
  · rw [hdeg (5 * m + 3) (by omega), map_zero]
    symm; apply Finset.sum_eq_zero
    intro s hs
    have : s < K := Finset.mem_range.mp hs
    rw [mul_comm (PowerSeries.X ^ s), PowerSeries.coeff_C_mul_X_pow, if_neg (by omega)]

/-- Finite negative-binomial expansion modulo `5^M` in any commutative ring. -/
private lemma inv_pow_mod5_expansion {S : Type*} [CommRing S]
    {a b δ ainv binv : S} (hab : a = b + (5 : ℤ) • δ)
    (ha : a * ainv = 1) (hb : b * binv = 1) :
    ∀ (q M : ℕ), 1 ≤ q →
      ∃ rem : S,
        ainv ^ q =
          (∑ j ∈ Finset.range M,
            ((-1 : ℤ) ^ j * ((q + j - 1).choose j : ℤ) * (5 : ℤ) ^ j) • (δ ^ j * binv ^ (q + j))) +
          ((5 : ℤ) ^ M) • rem := by
  have hbase : ∀ M : ℕ, ∃ rem : S,
      ainv = (∑ j ∈ Finset.range M, ((-5 : ℤ) ^ j) • (δ ^ j * binv ^ (j + 1))) +
        ((5 : ℤ) ^ M) • rem := by
    intro M
    have hstep : ainv = binv - (5 : ℤ) • (δ * binv * ainv) := by
      have h1 : ainv * (b + (5 : ℤ) • δ) = 1 := by rw [← hab, mul_comm, ha]
      calc ainv = ainv * (b * binv) := by rw [hb, mul_one]
        _ = (ainv * b) * binv := by ring
        _ = (1 - ainv * ((5 : ℤ) • δ)) * binv := by
              have : ainv * b = 1 - ainv * ((5 : ℤ) • δ) := by
                have h2 : ainv * b + ainv * ((5 : ℤ) • δ) = 1 := by rw [← mul_add]; exact h1
                exact eq_sub_of_add_eq h2
              rw [this]
        _ = binv - (5 : ℤ) • (δ * binv * ainv) := by
              simp only [zsmul_eq_mul, Int.cast_ofNat]; ring
    suffices ∀ K : ℕ,
        ainv = (∑ j ∈ Finset.range K, ((-5 : ℤ) ^ j) • (δ ^ j * binv ^ (j + 1))) +
          ((-5 : ℤ) ^ K) • (δ ^ K * binv ^ K * ainv) by
      refine ⟨(-1 : ℤ) ^ M • (δ ^ M * binv ^ M * ainv), ?_⟩
      conv_lhs => rw [this M]
      congr 1
      rw [show (-5 : ℤ) ^ M = (5 : ℤ) ^ M * (-1) ^ M by rw [← mul_pow]; ring, mul_smul]
    intro K
    induction K with
    | zero => simp
    | succ K ihK =>
      conv_lhs => rw [ihK]
      rw [Finset.sum_range_succ, add_assoc]
      congr 1
      calc ((-5 : ℤ) ^ K) • (δ ^ K * binv ^ K * ainv)
          = ((-5 : ℤ) ^ K) • (δ ^ K * binv ^ K * (binv - (5 : ℤ) • (δ * binv * ainv))) := by
              conv_lhs => rw [hstep]
        _ = ((-5 : ℤ) ^ K) • (δ ^ K * binv ^ (K + 1)) +
            ((-5 : ℤ) ^ (K + 1)) • (δ ^ (K + 1) * binv ^ (K + 1) * ainv) := by
              simp only [zsmul_eq_mul, pow_succ]
              push_cast
              ring
  intro q M hq
  obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq
  clear hq
  induction q' generalizing M with
  | zero =>
    obtain ⟨rem, hrem⟩ := hbase M
    refine ⟨rem, ?_⟩
    simp only [zero_add, pow_one]
    rw [hrem]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [show 1 + j - 1 = j by omega, Nat.choose_self, Nat.cast_one, mul_one,
        show (-5 : ℤ) ^ j = (-1) ^ j * 5 ^ j by rw [← mul_pow]; ring, add_comm 1 j]
  | succ q' ih =>
    obtain ⟨rem1, hrem1⟩ := ih M
    obtain ⟨rem0, hrem0⟩ := hbase M
    have hmul_eq : ainv ^ (q' + 1 + 1) = ainv ^ (q' + 1) * ainv := by rw [pow_succ]
    rw [hmul_eq, hrem1, hrem0]
    set S1 := ∑ j ∈ Finset.range M,
      ((-1 : ℤ) ^ j * ((q' + 1 + j - 1).choose j : ℤ) * (5 : ℤ) ^ j) • (δ ^ j * binv ^ (q' + 1 + j))
    set S0 := ∑ k ∈ Finset.range M, ((-5 : ℤ) ^ k) • (δ ^ k * binv ^ (k + 1))
    have hcross : (S1 + (5 : ℤ) ^ M • rem1) * (S0 + (5 : ℤ) ^ M • rem0) =
        S1 * S0 + (5 : ℤ) ^ M • (S1 * rem0 + rem1 * S0 + (5 : ℤ) ^ M • (rem1 * rem0)) := by
      simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_ofNat]; ring
    rw [hcross]
    have hprod : ∃ rem2 : S,
        S1 * S0 =
          (∑ t ∈ Finset.range M,
            ((-1 : ℤ) ^ t * ((q' + 1 + 1 + t - 1).choose t : ℤ) * (5 : ℤ) ^ t) •
              (δ ^ t * binv ^ (q' + 1 + 1 + t))) +
          (5 : ℤ) ^ M • rem2 := by
      have hexp : S1 * S0 =
          ∑ p ∈ Finset.range M ×ˢ Finset.range M,
            ((-1 : ℤ) ^ (p.1 + p.2) * ((q' + p.1).choose p.1 : ℤ) * (5 : ℤ) ^ (p.1 + p.2)) •
              (δ ^ (p.1 + p.2) * binv ^ (q' + 2 + (p.1 + p.2))) := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        apply Finset.sum_congr rfl
        intro p _
        simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_natCast, pow_add]
        have hsub : q' + 1 + p.1 - 1 = q' + p.1 := by omega
        rw [hsub]
        have hneg5 : (-5 : S) ^ p.2 = (-1 : S) ^ p.2 * 5 ^ p.2 := by rw [← mul_pow]; ring
        rw [hneg5]
        have hbp : binv ^ (q' + 1 + p.1) * binv ^ (p.2 + 1) =
            binv ^ (q' + 2 + (p.1 + p.2)) := by rw [← pow_add]; congr 1; omega
        rw [show binv ^ q' * binv ^ 1 * binv ^ p.1 = binv ^ (q' + 1 + p.1) by rw [pow_add, pow_add],
            show binv ^ p.2 * binv ^ 1 = binv ^ (p.2 + 1) by rw [pow_add],
            show binv ^ q' * binv ^ 2 * (binv ^ p.1 * binv ^ p.2) = binv ^ (q' + 2 + (p.1 + p.2)) by
              rw [pow_add, pow_add, pow_add]]
        linear_combination (-1 : S) ^ p.1 * (-1 : S) ^ p.2 * ((q' + p.1).choose p.1 : S) *
          (5 ^ p.1 * 5 ^ p.2) * (δ ^ p.1 * δ ^ p.2) * hbp
      rw [hexp, ← Finset.sum_filter_add_sum_filter_not (Finset.range M ×ˢ Finset.range M) (fun p => p.1 + p.2 < M)]
      have hhi : ∃ rem2 : S,
          ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p => ¬ p.1 + p.2 < M),
            ((-1 : ℤ) ^ (p.1 + p.2) * ((q' + p.1).choose p.1 : ℤ) * (5 : ℤ) ^ (p.1 + p.2)) •
              (δ ^ (p.1 + p.2) * binv ^ (q' + 2 + (p.1 + p.2))) = (5 : ℤ) ^ M • rem2 := by
        refine ⟨∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p => ¬ p.1 + p.2 < M),
          ((-1 : ℤ) ^ (p.1 + p.2) * ((q' + p.1).choose p.1 : ℤ) * (5 : ℤ) ^ (p.1 + p.2 - M)) •
            (δ ^ (p.1 + p.2) * binv ^ (q' + 2 + (p.1 + p.2))), ?_⟩
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        have hge : M ≤ p.1 + p.2 := by have := (Finset.mem_filter.mp hp).2; omega
        rw [smul_smul]
        congr 1
        have hpow5 : (5 : ℤ) ^ M * (5 : ℤ) ^ (p.1 + p.2 - M) = (5 : ℤ) ^ (p.1 + p.2) := by
          rw [← pow_add, Nat.add_sub_of_le hge]
        linear_combination ((-1 : ℤ) ^ (p.1 + p.2) * ((q' + p.1).choose p.1 : ℤ)) * hpow5.symm
      have hlo :
          ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p => p.1 + p.2 < M),
            ((-1 : ℤ) ^ (p.1 + p.2) * ((q' + p.1).choose p.1 : ℤ) * (5 : ℤ) ^ (p.1 + p.2)) •
              (δ ^ (p.1 + p.2) * binv ^ (q' + 2 + (p.1 + p.2))) =
          ∑ t ∈ Finset.range M,
            ((-1 : ℤ) ^ t * ((q' + 1 + 1 + t - 1).choose t : ℤ) * (5 : ℤ) ^ t) •
              (δ ^ t * binv ^ (q' + 1 + 1 + t)) := by
        have hpart :
            ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p => p.1 + p.2 < M),
              ((-1 : ℤ) ^ (p.1 + p.2) * ((q' + p.1).choose p.1 : ℤ) * (5 : ℤ) ^ (p.1 + p.2)) •
                (δ ^ (p.1 + p.2) * binv ^ (q' + 2 + (p.1 + p.2))) =
            ∑ t ∈ Finset.range M,
              ∑ j ∈ Finset.range (t + 1),
                ((-1 : ℤ) ^ t * ((q' + j).choose j : ℤ) * (5 : ℤ) ^ t) •
                  (δ ^ t * binv ^ (q' + 2 + t)) := by
          rw [Finset.sum_sigma']
          symm
          apply Finset.sum_nbij (fun x : Σ _ : ℕ, ℕ => (x.2, x.1 - x.2))
          · intro x hx
            simp only [Finset.mem_sigma, Finset.mem_range] at hx
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
          · intro x₁ hx₁ x₂ hx₂ h
            simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hx₁ hx₂
            dsimp at h
            have h1 : x₁.2 = x₂.2 := congrArg Prod.fst h
            have h2 : x₁.1 - x₁.2 = x₂.1 - x₂.2 := congrArg Prod.snd h
            have h3 : x₁.1 = x₂.1 := by omega
            cases x₁; cases x₂; dsimp at h1 h3; subst h1; subst h3; rfl
          · intro p hp
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
            refine ⟨⟨p.1 + p.2, p.1⟩, ?_, ?_⟩
            · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega
            · ext
              · rfl
              · dsimp; omega
          · intro x hx
            simp only [Finset.mem_sigma, Finset.mem_range] at hx
            dsimp
            have : x.2 + (x.1 - x.2) = x.1 := by omega
            rw [this]
        rw [hpart]
        apply Finset.sum_congr rfl
        intro t _
        rw [← Finset.sum_smul]
        have hhs : ∑ j ∈ Finset.range (t + 1), ((q' + j).choose j : ℤ) =
            ((q' + 1 + t).choose t : ℤ) := by
          have hnat : ∀ u : ℕ, ∑ j ∈ Finset.range (u + 1), (q' + j).choose j =
              (q' + 1 + u).choose u := by
            intro u
            induction u with
            | zero => simp
            | succ u ihu =>
              rw [Finset.sum_range_succ, ihu,
                  show q' + 1 + (u + 1) = (q' + 1 + u) + 1 by omega,
                  Nat.choose_succ_succ, show q' + (u + 1) = q' + 1 + u by omega, add_comm]
          exact_mod_cast hnat t
        have hsum_eq : ∑ j ∈ Finset.range (t + 1),
            (-1 : ℤ) ^ t * ((q' + j).choose j : ℤ) * (5 : ℤ) ^ t =
            (-1 : ℤ) ^ t * ((q' + 1 + 1 + t - 1).choose t : ℤ) * (5 : ℤ) ^ t := by
          have hpull : ∑ j ∈ Finset.range (t + 1),
              (-1 : ℤ) ^ t * ((q' + j).choose j : ℤ) * (5 : ℤ) ^ t =
              ((-1 : ℤ) ^ t * (5 : ℤ) ^ t) * ∑ j ∈ Finset.range (t + 1), ((q' + j).choose j : ℤ) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
          rw [hpull, hhs, show q' + 1 + 1 + t - 1 = q' + 1 + t by omega]; ring
        rw [hsum_eq, show q' + 1 + 1 + t = q' + 2 + t by omega]
      obtain ⟨rem2, hrem2⟩ := hhi
      exact ⟨rem2, by rw [hlo, hrem2]⟩
    obtain ⟨rem2, hrem2⟩ := hprod
    refine ⟨rem2 + (S1 * rem0 + rem1 * S0 + (5 : ℤ) ^ M • (rem1 * rem0)), ?_⟩
    rw [hrem2, add_assoc, ← smul_add]

/-- The 5-generator pole-two Cartier subgroup `MSub M ≤ PowerSeries R`. -/
private def MGen (M : ℕ) : Set (PowerSeries R) :=
  { S |
    (∃ T : PowerSeries R, S = (5 : ℤ) ^ M • T) ∨
    (∃ c : ℤ, S = PowerSeries.C (AddMonoidAlgebra.single (0, 0, 0) c) * Qinv) ∨
    (∃ c : ℤ, S = PowerSeries.C (AddMonoidAlgebra.single (0, 0, 0) c) * Qinv ^ 2) ∨
    (∃ (a : ℤ) (W : R), InBox 1 W ∧ S = PowerSeries.X * PowerSeries.C (a • F + (5 : ℤ) • W) * Qinv ^ 2) ∨
    (∃ (k d : ℕ) (H : R), 3 ≤ k ∧ d < k ∧ InBox d H ∧
      S = (5 : ℤ) ^ (k - 2) • (PowerSeries.X ^ d * PowerSeries.C H * Qinv ^ k)) }

private noncomputable def MSub (M : ℕ) : AddSubgroup (PowerSeries R) :=
  AddSubgroup.closure (MGen M)

private lemma mem_MSub_of_mod5 {M : ℕ} (T : PowerSeries R) :
    (5 : ℤ) ^ M • T ∈ MSub M :=
  AddSubgroup.subset_closure (Or.inl ⟨T, rfl⟩)

private lemma mem_MSub_of_pole1 {M : ℕ} (c : ℤ) :
    PowerSeries.C (AddMonoidAlgebra.single (0, 0, 0) c) * Qinv ∈ MSub M :=
  AddSubgroup.subset_closure (Or.inr (Or.inl ⟨c, rfl⟩))

private lemma mem_MSub_of_pole2_const {M : ℕ} (c : ℤ) :
    PowerSeries.C (AddMonoidAlgebra.single (0, 0, 0) c) * Qinv ^ 2 ∈ MSub M :=
  AddSubgroup.subset_closure (Or.inr (Or.inr (Or.inl ⟨c, rfl⟩)))

private lemma mem_MSub_of_pole2_line {M : ℕ} (a : ℤ) {W : R} (hW : InBox 1 W) :
    PowerSeries.X * PowerSeries.C (a • F + (5 : ℤ) • W) * Qinv ^ 2 ∈ MSub M :=
  AddSubgroup.subset_closure (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, W, hW, rfl⟩))))

private lemma mem_MSub_of_poleK {M k d : ℕ} {H : R} (hk : 3 ≤ k) (hd : d < k) (hH : InBox d H) :
    (5 : ℤ) ^ (k - 2) • (PowerSeries.X ^ d * PowerSeries.C H * Qinv ^ k) ∈ MSub M :=
  AddSubgroup.subset_closure (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, d, H, hk, hd, hH, rfl⟩))))

private lemma mem_MSub_of_poleK_smul {M k d : ℕ} {H : R} (c : ℤ)
    (hk : 3 ≤ k) (hd : d < k) (hH : InBox d H) :
    (c * (5 : ℤ) ^ (k - 2)) • (PowerSeries.X ^ d * PowerSeries.C H * Qinv ^ k) ∈ MSub M := by
  rw [mul_smul]
  exact (MSub M).zsmul_mem (mem_MSub_of_poleK hk hd hH) c

private lemma Qinv_mem_MSub (M : ℕ) : Qinv ∈ MSub M := by
  have h1 : (AddMonoidAlgebra.single (0, 0, 0) (1 : ℤ) : R) = 1 := rfl
  have : Qinv = PowerSeries.C (AddMonoidAlgebra.single (0, 0, 0) 1) * Qinv := by
    rw [h1, map_one, one_mul]
  rw [this]
  exact mem_MSub_of_pole1 1

private lemma σPS_Q : σPS Q = 1 - PowerSeries.X ^ 5 * PowerSeries.C (σ F) := by
  apply PowerSeries.ext; intro n
  have hX5 : PowerSeries.coeff n (PowerSeries.X ^ 5 * PowerSeries.C (σ F)) =
      if n = 5 then σ F else 0 := by
    rw [mul_comm, PowerSeries.coeff_C_mul_X_pow]
  rw [map_sub, PowerSeries.coeff_one, hX5, coeff_σPS]
  by_cases h0 : n = 0
  · subst h0
    simp only [dvd_zero, ↓reduceIte, Nat.zero_div, OfNat.zero_ne_ofNat, sub_zero]
    rw [Q, map_sub, PowerSeries.coeff_one, if_pos rfl, ps_coeff_X_mul_zero, sub_zero, map_one]
  · by_cases h5 : n = 5
    · subst h5
      simp only [dvd_refl, ↓reduceIte, Nat.div_self (by decide : 0 < 5), OfNat.ofNat_ne_zero, zero_sub]
      rw [Q, map_sub, PowerSeries.coeff_one, if_neg (by decide), zero_sub,
          ps_coeff_X_mul_succ, PowerSeries.coeff_C, if_pos rfl, map_neg]
    · simp only [h0, ↓reduceIte, h5, sub_zero]
      split_ifs with hdvd
      · have hq0 : n / 5 ≠ 0 := by obtain ⟨q, rfl⟩ := hdvd; omega
        have hq1 : n / 5 ≠ 1 := by obtain ⟨q, rfl⟩ := hdvd; omega
        rw [Q, map_sub, PowerSeries.coeff_one, if_neg hq0]
        have h1 : PowerSeries.coeff (n / 5) (PowerSeries.X * PowerSeries.C F) = 0 := by
          rw [mul_comm, show (PowerSeries.X : PowerSeries R) = PowerSeries.X ^ 1 by simp,
              PowerSeries.coeff_C_mul_X_pow, if_neg hq1]
        rw [h1, sub_zero, map_zero]
      · rfl

/-- Core pole-two lifting step: `U4` maps `MSub (M + 1)` into `5 • MSub M`. -/
private lemma U4_maps_MSub (M : ℕ) :
    ∀ S ∈ MSub (M + 1), ∃ S' ∈ MSub M, U4 S = (5 : ℤ) • S' := by
  obtain ⟨E, W0, hEbox, hW0box, hEeq, hC5F4E⟩ := exists_E_and_invariant
  let Δ : PowerSeries R :=
    -(PowerSeries.X * PowerSeries.C F) +
    (2 : ℤ) • (PowerSeries.X ^ 2 * PowerSeries.C (F ^ 2)) -
    (2 : ℤ) • (PowerSeries.X ^ 3 * PowerSeries.C (F ^ 3)) +
    PowerSeries.X ^ 4 * PowerSeries.C (F ^ 4) -
    PowerSeries.X ^ 5 * PowerSeries.C E
  have hQ5 : Q ^ 5 = σPS Q + (5 : ℤ) • Δ := by
    rw [σPS_Q]
    have hF5 : PowerSeries.C (F ^ 5) = PowerSeries.C (σ F) + (5 : ℤ) • PowerSeries.C E := by
      rw [hEeq, map_add, map_zsmul]
    have hCpow : ∀ k : ℕ, (PowerSeries.C F) ^ k = PowerSeries.C (F ^ k) := fun k => (map_pow _ _ _).symm
    have hexp : Q ^ 5 =
        1 - (5 : ℤ) • (PowerSeries.X * PowerSeries.C F) +
        (10 : ℤ) • (PowerSeries.X ^ 2 * PowerSeries.C (F ^ 2)) -
        (10 : ℤ) • (PowerSeries.X ^ 3 * PowerSeries.C (F ^ 3)) +
        (5 : ℤ) • (PowerSeries.X ^ 4 * PowerSeries.C (F ^ 4)) -
        PowerSeries.X ^ 5 * PowerSeries.C (F ^ 5) := by
      unfold Q
      rw [← hCpow 2, ← hCpow 3, ← hCpow 4, ← hCpow 5]
      simp only [zsmul_eq_mul, Int.cast_ofNat]; ring
    rw [hexp, hF5]
    dsimp [Δ]
    simp only [zsmul_eq_mul, Int.cast_ofNat]; ring
  have hΔ_box : BoxGraded Δ := by
    refine BoxGraded_sub (BoxGraded_add (BoxGraded_sub (BoxGraded_add ?_ ?_) ?_) ?_) ?_
    · have : -(PowerSeries.X * PowerSeries.C F) = (-1 : ℤ) • (PowerSeries.X ^ 1 * PowerSeries.C F) := by simp
      rw [this]; exact BoxGraded_zsmul (-1) (BoxGraded_X_pow_C InBox_F)
    · exact BoxGraded_zsmul 2 (BoxGraded_X_pow_C (by simpa using InBox_pow InBox_F 2))
    · exact BoxGraded_zsmul 2 (BoxGraded_X_pow_C (by simpa using InBox_pow InBox_F 3))
    · exact BoxGraded_X_pow_C (by simpa using InBox_pow InBox_F 4)
    · exact BoxGraded_X_pow_C hEbox
  have hΔ_deg : HasDegLt Δ 6 := by
    refine HasDegLt_sub (HasDegLt_add (HasDegLt_sub (HasDegLt_add ?_ ?_) ?_) ?_) ?_
    · have : -(PowerSeries.X * PowerSeries.C F) = (-1 : ℤ) • (PowerSeries.X ^ 1 * PowerSeries.C F) := by simp
      rw [this]; exact HasDegLt_zsmul (-1) (HasDegLt_mono (by omega) (HasDegLt_X_pow_C 1 F))
    · exact HasDegLt_zsmul 2 (HasDegLt_mono (by omega) (HasDegLt_X_pow_C 2 (F ^ 2)))
    · exact HasDegLt_zsmul 2 (HasDegLt_mono (by omega) (HasDegLt_X_pow_C 3 (F ^ 3)))
    · exact HasDegLt_mono (by omega) (HasDegLt_X_pow_C 4 (F ^ 4))
    · exact HasDegLt_X_pow_C 5 E
  have hQ_deg : HasDegLt Q 2 := by
    unfold Q
    refine HasDegLt_sub ?_ ?_
    · intro n hn; rw [PowerSeries.coeff_one, if_neg (by omega)]
    · simpa using HasDegLt_X_pow_C 1 F
  have hQ5inv : Q ^ 5 * Qinv ^ 5 = 1 := by rw [← mul_pow, Q_mul_Qinv, one_pow]
  have hσQinv : σPS Q * σPS Qinv = 1 := by rw [← map_mul, Q_mul_Qinv, map_one]
  have hcoeff_Q4_4 : PowerSeries.coeff 4 (Q ^ 4) = F ^ 4 := by
    have hq4 : Q ^ 4 =
        1 - (4 : ℤ) • (PowerSeries.X * PowerSeries.C F) +
        (6 : ℤ) • (PowerSeries.X ^ 2 * PowerSeries.C (F ^ 2)) -
        (4 : ℤ) • (PowerSeries.X ^ 3 * PowerSeries.C (F ^ 3)) +
        PowerSeries.X ^ 4 * PowerSeries.C (F ^ 4) := by
      unfold Q
      have hC : ∀ k : ℕ, (PowerSeries.C F) ^ k = PowerSeries.C (F ^ k) := fun k => (map_pow _ _ _).symm
      rw [← hC 2, ← hC 3, ← hC 4]; simp only [zsmul_eq_mul, Int.cast_ofNat]; ring
    rw [hq4]
    have hX1 : PowerSeries.X * PowerSeries.C F = PowerSeries.C F * PowerSeries.X ^ 1 := by ring
    have hX2 : PowerSeries.X ^ 2 * PowerSeries.C (F ^ 2) = PowerSeries.C (F ^ 2) * PowerSeries.X ^ 2 := by ring
    have hX3 : PowerSeries.X ^ 3 * PowerSeries.C (F ^ 3) = PowerSeries.C (F ^ 3) * PowerSeries.X ^ 3 := by ring
    have hX4 : PowerSeries.X ^ 4 * PowerSeries.C (F ^ 4) = PowerSeries.C (F ^ 4) * PowerSeries.X ^ 4 := by ring
    rw [hX1, hX2, hX3, hX4]
    simp only [map_add, map_sub, map_zsmul, PowerSeries.coeff_one, PowerSeries.coeff_C_mul_X_pow]
    simp
  have hΔ5 : PowerSeries.coeff 5 Δ = -E := by
    dsimp [Δ]
    have hX1 : PowerSeries.X * PowerSeries.C F = PowerSeries.C F * PowerSeries.X ^ 1 := by ring
    have hX2 : PowerSeries.X ^ 2 * PowerSeries.C (F ^ 2) = PowerSeries.C (F ^ 2) * PowerSeries.X ^ 2 := by ring
    have hX3 : PowerSeries.X ^ 3 * PowerSeries.C (F ^ 3) = PowerSeries.C (F ^ 3) * PowerSeries.X ^ 3 := by ring
    have hX4 : PowerSeries.X ^ 4 * PowerSeries.C (F ^ 4) = PowerSeries.C (F ^ 4) * PowerSeries.X ^ 4 := by ring
    have hX5 : PowerSeries.X ^ 5 * PowerSeries.C E = PowerSeries.C E * PowerSeries.X ^ 5 := by ring
    rw [hX1, hX2, hX3, hX4, hX5]
    simp only [map_add, map_sub, map_neg, map_zsmul, PowerSeries.coeff_C_mul_X_pow]
    simp
  have hcoeff_Q4Δ_9 : PowerSeries.coeff 9 (Q ^ 4 * Δ) = -(F ^ 4 * E) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i (Q ^ 4) * PowerSeries.coeff j Δ)]
    rw [Finset.sum_eq_single 4]
    · rw [hcoeff_Q4_4, show 9 - 4 = 5 by rfl, hΔ5]; ring
    · intro i hi _
      rw [Finset.mem_range] at hi
      by_cases hi5 : 5 ≤ i
      · have hdeg4 : HasDegLt (Q ^ 4) 5 := by simpa using HasDegLt_pow hQ_deg 4
        rw [hdeg4 i hi5, zero_mul]
      · rw [hΔ_deg (9 - i) (by omega), mul_zero]
    · intro h; simp at h
  have hcoeff_Q3_3 : PowerSeries.coeff 3 (Q ^ 3) = -(F ^ 3) := by
    have hq3 : Q ^ 3 =
        1 - (3 : ℤ) • (PowerSeries.X * PowerSeries.C F) +
        (3 : ℤ) • (PowerSeries.X ^ 2 * PowerSeries.C (F ^ 2)) -
        PowerSeries.X ^ 3 * PowerSeries.C (F ^ 3) := by
      unfold Q
      have hC : ∀ k : ℕ, (PowerSeries.C F) ^ k = PowerSeries.C (F ^ k) := fun k => (map_pow _ _ _).symm
      rw [← hC 2, ← hC 3]; simp only [zsmul_eq_mul, Int.cast_ofNat]; ring
    rw [hq3]
    have hX1 : PowerSeries.X * PowerSeries.C F = PowerSeries.C F * PowerSeries.X ^ 1 := by ring
    have hX2 : PowerSeries.X ^ 2 * PowerSeries.C (F ^ 2) = PowerSeries.C (F ^ 2) * PowerSeries.X ^ 2 := by ring
    have hX3 : PowerSeries.X ^ 3 * PowerSeries.C (F ^ 3) = PowerSeries.C (F ^ 3) * PowerSeries.X ^ 3 := by ring
    rw [hX1, hX2, hX3]
    simp only [map_add, map_sub, map_zsmul, PowerSeries.coeff_one, PowerSeries.coeff_C_mul_X_pow]
    simp
  have hcoeff_Q3Δ_8 : PowerSeries.coeff 8 (Q ^ 3 * Δ) = F ^ 3 * E := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i (Q ^ 3) * PowerSeries.coeff j Δ)]
    rw [Finset.sum_eq_single 3]
    · rw [hcoeff_Q3_3, show 8 - 3 = 5 by rfl, hΔ5]; ring
    · intro i hi _
      rw [Finset.mem_range] at hi
      by_cases hi4 : 4 ≤ i
      · have hdeg3 : HasDegLt (Q ^ 3) 4 := by simpa using HasDegLt_pow hQ_deg 3
        rw [hdeg3 i hi4, zero_mul]
      · rw [hΔ_deg (8 - i) (by omega), mul_zero]
    · intro h; simp at h
  intro S hS
  induction hS using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨T, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨a, W, hW, rfl⟩ | ⟨k, d, H, hk, hd, hH, rfl⟩
    · -- Gen0
      refine ⟨(5 : ℤ) ^ M • U4 T, mem_MSub_of_mod5 _, ?_⟩
      rw [U4_zsmul, smul_smul, pow_succ']
    · -- Gen1: C (single 0 c) * Qinv
      obtain ⟨rem, hrem⟩ := inv_pow_mod5_expansion hQ5 hQ5inv hσQinv 1 (M + 1) le_rfl
      have hQinv_eq : Qinv = Q ^ 4 * Qinv ^ 5 := by
        calc Qinv = 1 * Qinv := (one_mul _).symm
          _ = (Q * Qinv) ^ 4 * Qinv := by rw [Q_mul_Qinv, one_pow]
          _ = Q ^ 4 * Qinv ^ 5 := by rw [mul_pow]; ring
      rw [hQinv_eq, show Qinv ^ 5 = (Qinv ^ 5) ^ 1 by simp, hrem]
      rw [mul_add, mul_add, map_add, Finset.mul_sum, Finset.mul_sum, map_sum]
      have hrem_in : ∃ r' ∈ MSub M,
          U4 (PowerSeries.C (AddMonoidAlgebra.single (0, 0, 0) c) * (Q ^ 4 * ((5 : ℤ) ^ (M + 1) • rem))) =
          (5 : ℤ) • r' := by
        rw [mul_smul_comm, mul_smul_comm, U4_zsmul]
        exact ⟨(5 : ℤ) ^ M • U4 _, mem_MSub_of_mod5 _, by rw [smul_smul, pow_succ']⟩
      have hterms : ∀ j ∈ Finset.range (M + 1), ∃ t' ∈ MSub M,
          U4 (PowerSeries.C (AddMonoidAlgebra.single (0, 0, 0) c) *
            (Q ^ 4 * (((-1 : ℤ) ^ j * ((1 + j - 1).choose j : ℤ) * (5 : ℤ) ^ j) •
              (Δ ^ j * (σPS Qinv) ^ (1 + j))))) = (5 : ℤ) • t' := by
        intro j _
        rw [mul_smul_comm, mul_smul_comm, U4_zsmul, ← mul_assoc, ← mul_assoc, ← map_pow, U4_mul_σPS]
        set N := PowerSeries.C (AddMonoidAlgebra.single (0, 0, 0) c) * Q ^ 4 * Δ ^ j
        have hC0_box : BoxGraded (PowerSeries.C (AddMonoidAlgebra.single (0, 0, 0) c)) := by
          simpa using BoxGraded_X_pow_C (d := 0) (InBox_single ⟨by norm_num, by norm_num, by norm_num⟩ c)
        have hN_box : BoxGraded N :=
          BoxGraded_mul (BoxGraded_mul hC0_box (BoxGraded_pow BoxGraded_Q 4))
            (BoxGraded_pow hΔ_box j)
        have hN_deg : HasDegLt N (5 * (1 + j)) := by
          have h1 : HasDegLt (PowerSeries.C (AddMonoidAlgebra.single (0, 0, 0) c)) 1 := by
            simpa using HasDegLt_X_pow_C 0 (AddMonoidAlgebra.single (0, 0, 0) c)
          have h2 : HasDegLt (Q ^ 4) 5 := by simpa using HasDegLt_pow hQ_deg 4
          have h3 : HasDegLt (Δ ^ j) (j * 5 + 1) := HasDegLt_pow hΔ_deg j
          have h12 : HasDegLt (PowerSeries.C (AddMonoidAlgebra.single (0, 0, 0) c) * Q ^ 4) (0 + 4 + 1) :=
            HasDegLt_mul h1 h2
          simpa [show 0 + 4 + j * 5 + 1 = 5 * (1 + j) by ring] using HasDegLt_mul h12 h3
        rw [U4_eq_finset_sum hN_deg, Finset.sum_mul, Finset.smul_sum]
        cases j with
        | zero =>
          simp only [add_zero, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul,
            Nat.choose_zero_right, Nat.cast_one, mul_one]
          have hcoeff4 : PowerSeries.coeff 4 N = AddMonoidAlgebra.single (0, 0, 0) c * F ^ 4 := by
            dsimp [N]; rw [pow_zero, mul_one, PowerSeries.coeff_C_mul, hcoeff_Q4_4]
          rw [hcoeff4]
          have hC5 : C5 (AddMonoidAlgebra.single (0, 0, 0) c * F ^ 4) =
              (5 : ℤ) • AddMonoidAlgebra.single (0, 0, 0) (c * 14558) := by
            rw [single_zero_mul, C5_zsmul, C5_F4_eq]
            apply AddMonoidAlgebra.coeff_injective; ext u
            simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_single_apply]
            split_ifs <;> ring
          rw [hC5, map_zsmul, smul_mul_assoc]
          exact ⟨_, mem_MSub_of_pole1 (c * 14558), by simp⟩
        | succ j' =>
          cases j' with
          | zero =>
            simp only [Nat.reduceAdd, pow_one, Nat.choose_self, Nat.cast_one, mul_one,
              Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
            have h0_eq := InBox_zero_eq_single (InBox_C5 (hN_box 4))
            have h9 : PowerSeries.coeff 9 N = -(AddMonoidAlgebra.single (0, 0, 0) c * (F ^ 4 * E)) := by
              dsimp [N]; rw [pow_one, mul_assoc, PowerSeries.coeff_C_mul, hcoeff_Q4Δ_9]; ring
            have hC5_9 : C5 (PowerSeries.coeff 9 N) = (-2 * c) • F + (5 : ℤ) • ((-c) • W0) := by
              rw [h9, map_neg, single_zero_mul, C5_zsmul, hC5F4E, smul_add, neg_add, smul_smul,
                  smul_smul, ← neg_smul, ← neg_smul]
              congr 1
              · congr 1; ring
              · rw [smul_smul]; congr 1; ring
            have hmem0 : PowerSeries.C (C5 (PowerSeries.coeff 4 N)) * Qinv ^ 2 ∈ MSub M := by
              rw [h0_eq]; exact mem_MSub_of_pole2_const _
            have hmem1 : PowerSeries.X * PowerSeries.C (C5 (PowerSeries.coeff 9 N)) * Qinv ^ 2 ∈ MSub M := by
              rw [hC5_9]; exact mem_MSub_of_pole2_line (-2 * c) (InBox_zsmul (-c) hW0box)
            refine ⟨-(PowerSeries.C (C5 (PowerSeries.coeff 4 N)) * Qinv ^ 2 +
              PowerSeries.X * PowerSeries.C (C5 (PowerSeries.coeff 9 N)) * Qinv ^ 2),
              (MSub M).neg_mem ((MSub M).add_mem hmem0 hmem1), ?_⟩
            simp only [pow_zero, one_mul, mul_zero, zero_add, smul_add, smul_neg]
            have h5neg : (-1 * 5 : ℤ) = -(5 : ℤ) := by norm_num
            rw [h5neg, neg_smul, neg_smul]; abel
          | succ j'' =>
            set k' := 1 + (j'' + 2)
            have hk' : 3 ≤ k' := by omega
            have hpow5 : (5 : ℤ) ^ (j'' + 2) = 5 * (5 : ℤ) ^ (k' - 2) := by
              rw [show k' - 2 = j'' + 1 by omega, pow_succ']
            refine ⟨∑ s ∈ Finset.range k',
              (((-1 : ℤ) ^ (j'' + 2) * ((1 + (j'' + 2) - 1).choose (j'' + 2) : ℤ)) *
                (5 : ℤ) ^ (k' - 2)) •
                (PowerSeries.X ^ s * PowerSeries.C (C5 (PowerSeries.coeff (5 * s + 4) N)) * Qinv ^ k'),
              (MSub M).sum_mem (fun s hs => mem_MSub_of_poleK_smul _ hk' (Finset.mem_range.mp hs)
                (InBox_C5 (hN_box (5 * s + 4)))), ?_⟩
            rw [Finset.smul_sum]
            apply Finset.sum_congr rfl; intro s _; rw [smul_smul, hpow5]; congr 1; ring
      choose f hf_mem hf_eq using hterms
      obtain ⟨r', hr'_mem, hr'_eq⟩ := hrem_in
      refine ⟨(∑ j ∈ Finset.range (M + 1), if h : j ∈ Finset.range (M + 1) then f j h else 0) + r',
        (MSub M).add_mem ((MSub M).sum_mem fun j hj => by rw [dif_pos hj]; exact hf_mem j hj) hr'_mem, ?_⟩
      rw [smul_add, Finset.smul_sum, hr'_eq]
      congr 1; apply Finset.sum_congr rfl; intro j hj; rw [dif_pos hj, hf_eq j hj]
    · -- Gen2a: C (single 0 c) * Qinv ^ 2
      obtain ⟨rem, hrem⟩ := inv_pow_mod5_expansion hQ5 hQ5inv hσQinv 1 (M + 1) le_rfl
      have hQinv2 : Qinv ^ 2 = Q ^ 3 * Qinv ^ 5 := by
        calc Qinv ^ 2 = 1 * Qinv ^ 2 := (one_mul _).symm
          _ = (Q * Qinv) ^ 3 * Qinv ^ 2 := by rw [Q_mul_Qinv, one_pow]
          _ = Q ^ 3 * Qinv ^ 5 := by rw [mul_pow]; ring
      rw [hQinv2, show Qinv ^ 5 = (Qinv ^ 5) ^ 1 by simp, hrem]
      rw [mul_add, mul_add, map_add, Finset.mul_sum, Finset.mul_sum, map_sum]
      have hrem_in : ∃ r' ∈ MSub M,
          U4 (PowerSeries.C (AddMonoidAlgebra.single (0, 0, 0) c) * (Q ^ 3 * ((5 : ℤ) ^ (M + 1) • rem))) =
          (5 : ℤ) • r' := by
        rw [mul_smul_comm, mul_smul_comm, U4_zsmul]
        exact ⟨(5 : ℤ) ^ M • U4 _, mem_MSub_of_mod5 _, by rw [smul_smul, pow_succ']⟩
      have hterms : ∀ j ∈ Finset.range (M + 1), ∃ t' ∈ MSub M,
          U4 (PowerSeries.C (AddMonoidAlgebra.single (0, 0, 0) c) *
            (Q ^ 3 * (((-1 : ℤ) ^ j * ((1 + j - 1).choose j : ℤ) * (5 : ℤ) ^ j) •
              (Δ ^ j * (σPS Qinv) ^ (1 + j))))) = (5 : ℤ) • t' := by
        intro j _
        rw [mul_smul_comm, mul_smul_comm, U4_zsmul, ← mul_assoc, ← mul_assoc, ← map_pow, U4_mul_σPS]
        set N := PowerSeries.C (AddMonoidAlgebra.single (0, 0, 0) c) * Q ^ 3 * Δ ^ j
        have hC0_box : BoxGraded (PowerSeries.C (AddMonoidAlgebra.single (0, 0, 0) c)) := by
          simpa using BoxGraded_X_pow_C (d := 0) (InBox_single ⟨by norm_num, by norm_num, by norm_num⟩ c)
        have hN_box : BoxGraded N :=
          BoxGraded_mul (BoxGraded_mul hC0_box (BoxGraded_pow BoxGraded_Q 3))
            (BoxGraded_pow hΔ_box j)
        have hN_deg_strict : HasDegLt N (5 * j + 4) := by
          have h1 : HasDegLt (PowerSeries.C (AddMonoidAlgebra.single (0, 0, 0) c)) 1 := by
            simpa using HasDegLt_X_pow_C 0 (AddMonoidAlgebra.single (0, 0, 0) c)
          have h2 : HasDegLt (Q ^ 3) 4 := by simpa using HasDegLt_pow hQ_deg 3
          have h3 : HasDegLt (Δ ^ j) (j * 5 + 1) := HasDegLt_pow hΔ_deg j
          have h12 : HasDegLt (PowerSeries.C (AddMonoidAlgebra.single (0, 0, 0) c) * Q ^ 3) (0 + 3 + 1) :=
            HasDegLt_mul h1 h2
          simpa [show 0 + 3 + j * 5 + 1 = 5 * j + 4 by ring] using HasDegLt_mul h12 h3
        have hN_deg : HasDegLt N (5 * (1 + j)) := HasDegLt_mono (by omega) hN_deg_strict
        rw [U4_eq_finset_sum hN_deg, Finset.sum_mul, Finset.smul_sum]
        cases j with
        | zero =>
          simp only [add_zero, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul,
            Nat.choose_zero_right, Nat.cast_one, mul_one]
          rw [hN_deg_strict 4 (by omega), map_zero, map_zero, zero_mul]
          exact ⟨0, (MSub M).zero_mem, by simp⟩
        | succ j' =>
          cases j' with
          | zero =>
            simp only [Nat.reduceAdd, pow_one, Nat.choose_self, Nat.cast_one, mul_one,
              Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
            have h9zero : PowerSeries.coeff (5 * 1 + 4) N = 0 := hN_deg_strict 9 (by omega)
            simp only [h9zero, map_zero, mul_zero, zero_mul, smul_zero, add_zero]
            have h0_eq := InBox_zero_eq_single (InBox_C5 (hN_box 4))
            refine ⟨-(PowerSeries.C (C5 (PowerSeries.coeff 4 N)) * Qinv ^ 2),
              (MSub M).neg_mem (by rw [h0_eq]; exact mem_MSub_of_pole2_const _), ?_⟩
            simp only [pow_zero, one_mul, zero_add, smul_neg]
            have h5neg : (-1 * 5 : ℤ) = -(5 : ℤ) := by norm_num
            rw [h5neg, neg_smul]
          | succ j'' =>
            set k' := 1 + (j'' + 2)
            have hk' : 3 ≤ k' := by omega
            have hpow5 : (5 : ℤ) ^ (j'' + 2) = 5 * (5 : ℤ) ^ (k' - 2) := by
              rw [show k' - 2 = j'' + 1 by omega, pow_succ']
            refine ⟨∑ s ∈ Finset.range k',
              (((-1 : ℤ) ^ (j'' + 2) * ((1 + (j'' + 2) - 1).choose (j'' + 2) : ℤ)) *
                (5 : ℤ) ^ (k' - 2)) •
                (PowerSeries.X ^ s * PowerSeries.C (C5 (PowerSeries.coeff (5 * s + 4) N)) * Qinv ^ k'),
              (MSub M).sum_mem (fun s hs => mem_MSub_of_poleK_smul _ hk' (Finset.mem_range.mp hs)
                (InBox_C5 (hN_box (5 * s + 4)))), ?_⟩
            rw [Finset.smul_sum]
            apply Finset.sum_congr rfl; intro s _; rw [smul_smul, hpow5]; congr 1; ring
      choose f hf_mem hf_eq using hterms
      obtain ⟨r', hr'_mem, hr'_eq⟩ := hrem_in
      refine ⟨(∑ j ∈ Finset.range (M + 1), if h : j ∈ Finset.range (M + 1) then f j h else 0) + r',
        (MSub M).add_mem ((MSub M).sum_mem fun j hj => by rw [dif_pos hj]; exact hf_mem j hj) hr'_mem, ?_⟩
      rw [smul_add, Finset.smul_sum, hr'_eq]
      congr 1; apply Finset.sum_congr rfl; intro j hj; rw [dif_pos hj, hf_eq j hj]
    · -- Gen2b: X * C (a • F + 5 • W) * Qinv ^ 2
      obtain ⟨rem, hrem⟩ := inv_pow_mod5_expansion hQ5 hQ5inv hσQinv 1 (M + 1) le_rfl
      have hQinv2 : Qinv ^ 2 = Q ^ 3 * Qinv ^ 5 := by
        calc Qinv ^ 2 = 1 * Qinv ^ 2 := (one_mul _).symm
          _ = (Q * Qinv) ^ 3 * Qinv ^ 2 := by rw [Q_mul_Qinv, one_pow]
          _ = Q ^ 3 * Qinv ^ 5 := by rw [mul_pow]; ring
      rw [hQinv2, show Qinv ^ 5 = (Qinv ^ 5) ^ 1 by simp, hrem]
      rw [mul_add, mul_add, map_add, Finset.mul_sum, Finset.mul_sum, map_sum]
      have hrem_in : ∃ r' ∈ MSub M,
          U4 (PowerSeries.X * PowerSeries.C (a • F + (5 : ℤ) • W) * (Q ^ 3 * ((5 : ℤ) ^ (M + 1) • rem))) =
          (5 : ℤ) • r' := by
        rw [mul_smul_comm, mul_smul_comm, U4_zsmul]
        exact ⟨(5 : ℤ) ^ M • U4 _, mem_MSub_of_mod5 _, by rw [smul_smul, pow_succ']⟩
      have hHbox : InBox 1 (a • F + (5 : ℤ) • W) :=
        InBox_add (InBox_zsmul a InBox_F) (InBox_zsmul 5 hW)
      have hterms : ∀ j ∈ Finset.range (M + 1), ∃ t' ∈ MSub M,
          U4 (PowerSeries.X * PowerSeries.C (a • F + (5 : ℤ) • W) *
            (Q ^ 3 * (((-1 : ℤ) ^ j * ((1 + j - 1).choose j : ℤ) * (5 : ℤ) ^ j) •
              (Δ ^ j * (σPS Qinv) ^ (1 + j))))) = (5 : ℤ) • t' := by
        intro j _
        rw [mul_smul_comm, mul_smul_comm, U4_zsmul, ← mul_assoc, ← mul_assoc, ← map_pow, U4_mul_σPS]
        set H1 : R := a • F + (5 : ℤ) • W
        set N := PowerSeries.X * PowerSeries.C H1 * Q ^ 3 * Δ ^ j
        have hX1_box : BoxGraded (PowerSeries.X * PowerSeries.C H1) := by
          simpa using BoxGraded_X_pow_C (d := 1) hHbox
        have hN_box : BoxGraded N :=
          BoxGraded_mul (BoxGraded_mul hX1_box (BoxGraded_pow BoxGraded_Q 3)) (BoxGraded_pow hΔ_box j)
        have hN_deg : HasDegLt N (5 * (1 + j)) := by
          have h1 : HasDegLt (PowerSeries.X * PowerSeries.C H1) 2 := by
            simpa using HasDegLt_X_pow_C 1 H1
          have h2 : HasDegLt (Q ^ 3) 4 := by simpa using HasDegLt_pow hQ_deg 3
          have h3 : HasDegLt (Δ ^ j) (j * 5 + 1) := HasDegLt_pow hΔ_deg j
          have h12 : HasDegLt (PowerSeries.X * PowerSeries.C H1 * Q ^ 3) (1 + 3 + 1) :=
            HasDegLt_mul h1 h2
          simpa [show 1 + 3 + j * 5 + 1 = 5 * (1 + j) by ring] using HasDegLt_mul h12 h3
        rw [U4_eq_finset_sum hN_deg, Finset.sum_mul, Finset.smul_sum]
        cases j with
        | zero =>
          simp only [add_zero, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul,
            Nat.choose_zero_right, Nat.cast_one, mul_one]
          have hcoeff4 : PowerSeries.coeff 4 N = -(H1 * F ^ 3) := by
            dsimp [N]
            rw [pow_zero, mul_one, mul_assoc PowerSeries.X, ps_coeff_X_mul_succ,
                PowerSeries.coeff_C_mul, hcoeff_Q3_3]; ring
          rw [hcoeff4]
          have hC5_0 : C5 (-(H1 * F ^ 3)) =
              (5 : ℤ) • AddMonoidAlgebra.single (0, 0, 0) (-(a * 14558 + (W * F ^ 3).coeff (0, 0, 0))) := by
            have hmul : H1 * F ^ 3 = a • F ^ 4 + (5 : ℤ) • (W * F ^ 3) := by
              dsimp [H1]; rw [add_mul, smul_mul_assoc, smul_mul_assoc]; congr 2; ring
            have hWF3_box : InBox 0 (C5 (W * F ^ 3)) :=
              InBox_C5 (by simpa using InBox_mul hW (InBox_pow InBox_F 3))
            have hWF3_eq : C5 (W * F ^ 3) = AddMonoidAlgebra.single (0, 0, 0) ((W * F ^ 3).coeff (0, 0, 0)) := by
              rw [InBox_zero_eq_single hWF3_box, CT_C5]
            rw [hmul, map_neg, map_add, C5_zsmul, C5_zsmul, C5_F4_eq, hWF3_eq]
            apply AddMonoidAlgebra.coeff_injective; ext u
            rw [coeff_neg_apply, coeff_add_apply,
                AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply,
                AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
                coeff_single_apply, coeff_single_apply, coeff_single_apply]
            split_ifs <;> ring
          rw [hC5_0, map_zsmul, smul_mul_assoc]
          exact ⟨_, mem_MSub_of_pole1 (-(a * 14558 + (W * F ^ 3).coeff (0, 0, 0))), by
            simp only [one_smul, pow_one]⟩
        | succ j' =>
          cases j' with
          | zero =>
            simp only [Nat.reduceAdd, pow_one, Nat.choose_self, Nat.cast_one, mul_one,
              Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
            have h0_eq := InBox_zero_eq_single (InBox_C5 (hN_box 4))
            have h9 : PowerSeries.coeff 9 N = H1 * (F ^ 3 * E) := by
              have hN_eq : N = PowerSeries.X * (PowerSeries.C H1 * (Q ^ 3 * Δ)) := by
                dsimp [N]; ring
              rw [hN_eq, ps_coeff_X_mul_succ, PowerSeries.coeff_C_mul, hcoeff_Q3Δ_8]
            have hC5_9 : C5 (PowerSeries.coeff 9 N) =
                (2 * a) • F + (5 : ℤ) • (a • W0 + C5 (W * (F ^ 3 * E))) := by
              rw [h9]
              have hmul : H1 * (F ^ 3 * E) = a • (F ^ 4 * E) + (5 : ℤ) • (W * (F ^ 3 * E)) := by
                dsimp [H1]; rw [add_mul, smul_mul_assoc, smul_mul_assoc]
                congr 2; ring
              rw [hmul, map_add, C5_zsmul, C5_zsmul, hC5F4E, smul_add, smul_smul, smul_smul, add_assoc]
              congr 1
              · congr 1; ring
              · rw [mul_comm a 5, mul_smul, ← smul_add]
            have hW1_box : InBox 1 (a • W0 + C5 (W * (F ^ 3 * E))) := by
              apply InBox_add (InBox_zsmul a hW0box)
              apply InBox_C5
              simpa using InBox_mul hW (InBox_mul (InBox_pow InBox_F 3) hEbox)
            have hmem0 : PowerSeries.C (C5 (PowerSeries.coeff 4 N)) * Qinv ^ 2 ∈ MSub M := by
              rw [h0_eq]; exact mem_MSub_of_pole2_const _
            have hmem1 : PowerSeries.X * PowerSeries.C (C5 (PowerSeries.coeff 9 N)) * Qinv ^ 2 ∈ MSub M := by
              rw [hC5_9]; exact mem_MSub_of_pole2_line (2 * a) hW1_box
            refine ⟨-(PowerSeries.C (C5 (PowerSeries.coeff 4 N)) * Qinv ^ 2 +
              PowerSeries.X * PowerSeries.C (C5 (PowerSeries.coeff 9 N)) * Qinv ^ 2),
              (MSub M).neg_mem ((MSub M).add_mem hmem0 hmem1), ?_⟩
            simp only [pow_zero, one_mul, mul_zero, zero_add, smul_add, smul_neg]
            have h5neg : (-1 * 5 : ℤ) = -(5 : ℤ) := by norm_num
            rw [h5neg, neg_smul, neg_smul]; abel
          | succ j'' =>
            set k' := 1 + (j'' + 2)
            have hk' : 3 ≤ k' := by omega
            have hpow5 : (5 : ℤ) ^ (j'' + 2) = 5 * (5 : ℤ) ^ (k' - 2) := by
              rw [show k' - 2 = j'' + 1 by omega, pow_succ']
            refine ⟨∑ s ∈ Finset.range k',
              (((-1 : ℤ) ^ (j'' + 2) * ((1 + (j'' + 2) - 1).choose (j'' + 2) : ℤ)) *
                (5 : ℤ) ^ (k' - 2)) •
                (PowerSeries.X ^ s * PowerSeries.C (C5 (PowerSeries.coeff (5 * s + 4) N)) * Qinv ^ k'),
              (MSub M).sum_mem (fun s hs => mem_MSub_of_poleK_smul _ hk' (Finset.mem_range.mp hs)
                (InBox_C5 (hN_box (5 * s + 4)))), ?_⟩
            rw [Finset.smul_sum]
            apply Finset.sum_congr rfl; intro s _; rw [smul_smul, hpow5]; congr 1; ring
      choose f hf_mem hf_eq using hterms
      obtain ⟨r', hr'_mem, hr'_eq⟩ := hrem_in
      refine ⟨(∑ j ∈ Finset.range (M + 1), if h : j ∈ Finset.range (M + 1) then f j h else 0) + r',
        (MSub M).add_mem ((MSub M).sum_mem fun j hj => by rw [dif_pos hj]; exact hf_mem j hj) hr'_mem, ?_⟩
      rw [smul_add, Finset.smul_sum, hr'_eq]
      congr 1; apply Finset.sum_congr rfl; intro j hj; rw [dif_pos hj, hf_eq j hj]
    · -- GenK: 5^(k - 2) • (X^d * C H * Qinv ^ k), k ≥ 3, d < k, InBox d H
      set q := (k - 1) / 5
      set r := (k - 1) % 5 + 1
      have hkr : k = 5 * q + r := by omega
      have hr1 : 1 ≤ r := by omega
      have hr5 : r ≤ 5 := by omega
      obtain ⟨rem, hrem⟩ := inv_pow_mod5_expansion hQ5 hQ5inv hσQinv (q + 1) (M + 1) (by omega)
      have hQinvk : Qinv ^ k = Q ^ (5 - r) * (Qinv ^ 5) ^ (q + 1) := by
        calc Qinv ^ k = 1 * Qinv ^ k := (one_mul _).symm
          _ = (Q * Qinv) ^ (5 - r) * Qinv ^ k := by rw [Q_mul_Qinv, one_pow]
          _ = Q ^ (5 - r) * Qinv ^ ((5 - r) + k) := by rw [mul_pow, mul_assoc, ← pow_add]
          _ = Q ^ (5 - r) * (Qinv ^ 5) ^ (q + 1) := by rw [← pow_mul]; congr 2; omega
      rw [hQinvk, hrem, mul_add, mul_add, smul_add, map_add, Finset.mul_sum,
          Finset.mul_sum, Finset.smul_sum, map_sum]
      have hrem_in : ∃ r' ∈ MSub M,
          U4 ((5 : ℤ) ^ (k - 2) • (PowerSeries.X ^ d * PowerSeries.C H * (Q ^ (5 - r) * ((5 : ℤ) ^ (M + 1) • rem)))) =
          (5 : ℤ) • r' := by
        rw [U4_zsmul, mul_smul_comm, mul_smul_comm, U4_zsmul, smul_smul]
        refine ⟨((5 : ℤ) ^ (k - 2)) • ((5 : ℤ) ^ M •
            U4 (PowerSeries.X ^ d * PowerSeries.C H * (Q ^ (5 - r) * rem))),
          (MSub M).zsmul_mem (mem_MSub_of_mod5 _) _, ?_⟩
        rw [smul_smul, smul_smul, pow_succ']; congr 1; ring
      have hterms : ∀ j ∈ Finset.range (M + 1), ∃ t' ∈ MSub M,
          U4 ((5 : ℤ) ^ (k - 2) • (PowerSeries.X ^ d * PowerSeries.C H *
            (Q ^ (5 - r) * (((-1 : ℤ) ^ j * ((q + 1 + j - 1).choose j : ℤ) * (5 : ℤ) ^ j) •
              (Δ ^ j * (σPS Qinv) ^ (q + 1 + j)))))) = (5 : ℤ) • t' := by
        intro j _
        rw [mul_smul_comm, mul_smul_comm, smul_smul, U4_zsmul, ← map_pow]
        simp only [← mul_assoc]
        rw [U4_mul_σPS]
        set k' := q + 1 + j
        set N := PowerSeries.X ^ d * PowerSeries.C H * Q ^ (5 - r) * Δ ^ j
        have hN_box : BoxGraded N :=
          BoxGraded_mul (BoxGraded_mul (BoxGraded_X_pow_C hH) (BoxGraded_pow BoxGraded_Q (5 - r)))
            (BoxGraded_pow hΔ_box j)
        have hN_deg : HasDegLt N (5 * k') := by
          have h1 : HasDegLt (PowerSeries.X ^ d * PowerSeries.C H) (d + 1) := HasDegLt_X_pow_C d H
          have h2 : HasDegLt (Q ^ (5 - r)) ((5 - r) + 1) := by simpa using HasDegLt_pow hQ_deg (5 - r)
          have h3 : HasDegLt (Δ ^ j) (j * 5 + 1) := HasDegLt_pow hΔ_deg j
          have h12 : HasDegLt (PowerSeries.X ^ d * PowerSeries.C H * Q ^ (5 - r)) (d + (5 - r) + 1) :=
            HasDegLt_mul h1 h2
          exact HasDegLt_mono (by omega) (HasDegLt_mul h12 h3)
        rw [U4_eq_finset_sum hN_deg, Finset.sum_mul, Finset.smul_sum]
        set coeffJ : ℤ := (-1 : ℤ) ^ j * ((q + 1 + j - 1).choose j : ℤ)
        have hscalar_eq :
            (5 : ℤ) ^ (k - 2) * (-1 : ℤ) ^ j * ((k' - 1).choose j : ℤ) * (5 : ℤ) ^ j =
            (5 : ℤ) ^ (k - 2) * (coeffJ * (5 : ℤ) ^ j) := by
          dsimp [coeffJ, k']; ring
        by_cases hk1 : k' = 1
        · have hpow : (5 : ℤ) ^ (k - 2) * (coeffJ * (5 : ℤ) ^ j) =
              5 * (coeffJ * (5 : ℤ) ^ (k - 3 + j)) := by
            have : (5 : ℤ) ^ (k - 2) * (5 : ℤ) ^ j = 5 * (5 : ℤ) ^ (k - 3 + j) := by
              rw [← pow_add, ← pow_succ']; congr 1; omega
            linear_combination coeffJ * this
          have hsum_in : ∀ s ∈ Finset.range k',
              ∃ u' ∈ MSub M,
                ((5 : ℤ) ^ (k - 2) * (coeffJ * (5 : ℤ) ^ j)) •
                  (PowerSeries.X ^ s * PowerSeries.C (C5 (PowerSeries.coeff (5 * s + 4) N)) * Qinv ^ k') =
                (5 : ℤ) • u' := by
            intro s hs
            have hs0 : s = 0 := by have := Finset.mem_range.mp hs; omega
            subst hs0
            have h0_eq := InBox_zero_eq_single (InBox_C5 (hN_box 4))
            refine ⟨(coeffJ * (5 : ℤ) ^ (k - 3 + j)) •
                (PowerSeries.C (C5 (PowerSeries.coeff 4 N)) * Qinv),
              (MSub M).zsmul_mem (by rw [h0_eq]; exact mem_MSub_of_pole1 _) _, ?_⟩
            rw [hpow, smul_smul, hk1, pow_one, pow_zero, one_mul, mul_zero, zero_add]
          choose g hg_mem hg_eq using hsum_in
          refine ⟨∑ s ∈ Finset.range k', if h : s ∈ Finset.range k' then g s h else 0,
            (MSub M).sum_mem (fun s hs => by rw [dif_pos hs]; exact hg_mem s hs), ?_⟩
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl; intro s hs; rw [dif_pos hs, hscalar_eq, hg_eq s hs]
        · by_cases hk2 : k' = 2
          · have hge2 : 2 ≤ (k - 2) + j := by omega
            have hpow : (5 : ℤ) ^ (k - 2) * (coeffJ * (5 : ℤ) ^ j) =
                5 * (coeffJ * (5 : ℤ) ^ ((k - 2) + j - 2) * 5) := by
              have : (5 : ℤ) ^ (k - 2) * (5 : ℤ) ^ j = 5 * ((5 : ℤ) ^ ((k - 2) + j - 2) * 5) := by
                rw [← pow_add, ← pow_succ, ← pow_succ']; congr 1; omega
              linear_combination coeffJ * this
            have hsum_in : ∀ s ∈ Finset.range k',
                ∃ u' ∈ MSub M,
                  ((5 : ℤ) ^ (k - 2) * (coeffJ * (5 : ℤ) ^ j)) •
                    (PowerSeries.X ^ s * PowerSeries.C (C5 (PowerSeries.coeff (5 * s + 4) N)) * Qinv ^ k') =
                  (5 : ℤ) • u' := by
              intro s hs
              have hlt : s < 2 := by have := Finset.mem_range.mp hs; omega
              interval_cases s
              · have h0_eq := InBox_zero_eq_single (InBox_C5 (hN_box 4))
                refine ⟨(coeffJ * (5 : ℤ) ^ ((k - 2) + j - 2) * 5) •
                    (PowerSeries.C (C5 (PowerSeries.coeff 4 N)) * Qinv ^ 2),
                  (MSub M).zsmul_mem (by rw [h0_eq]; exact mem_MSub_of_pole2_const _) _, ?_⟩
                rw [hpow, smul_smul, hk2, pow_zero, one_mul, mul_zero, zero_add]
              · have h1_box : InBox 1 (C5 (PowerSeries.coeff 9 N)) := InBox_C5 (hN_box 9)
                have hline : PowerSeries.X * PowerSeries.C ((0 : ℤ) • F + (5 : ℤ) • C5 (PowerSeries.coeff 9 N)) *
                    Qinv ^ 2 ∈ MSub M := mem_MSub_of_pole2_line 0 h1_box
                rw [zero_smul, zero_add, map_zsmul, mul_smul_comm, smul_mul_assoc] at hline
                refine ⟨(coeffJ * (5 : ℤ) ^ ((k - 2) + j - 2)) •
                    ((5 : ℤ) • (PowerSeries.X * PowerSeries.C (C5 (PowerSeries.coeff 9 N)) * Qinv ^ 2)),
                  (MSub M).zsmul_mem hline _, ?_⟩
                rw [hpow, hk2, pow_one, mul_one, show (5 : ℕ) + 4 = 9 by norm_num, smul_smul, smul_smul]
                congr 1; ring
            choose g hg_mem hg_eq using hsum_in
            refine ⟨∑ s ∈ Finset.range k', if h : s ∈ Finset.range k' then g s h else 0,
              (MSub M).sum_mem (fun s hs => by rw [dif_pos hs]; exact hg_mem s hs), ?_⟩
            rw [Finset.smul_sum]
            apply Finset.sum_congr rfl; intro s hs; rw [dif_pos hs, hscalar_eq, hg_eq s hs]
          · have hk3 : 3 ≤ k' := by omega
            have hge : 1 + (k' - 2) ≤ (k - 2) + j := by omega
            have hpow : (5 : ℤ) ^ (k - 2) * (coeffJ * (5 : ℤ) ^ j) =
                5 * ((coeffJ * (5 : ℤ) ^ ((k - 2) + j - (k' - 1))) * (5 : ℤ) ^ (k' - 2)) := by
              have : (5 : ℤ) ^ (k - 2) * (5 : ℤ) ^ j =
                  5 * ((5 : ℤ) ^ ((k - 2) + j - (k' - 1)) * (5 : ℤ) ^ (k' - 2)) := by
                rw [← pow_add, ← pow_add, ← pow_succ']; congr 1; omega
              linear_combination coeffJ * this
            refine ⟨∑ s ∈ Finset.range k',
              ((coeffJ * (5 : ℤ) ^ ((k - 2) + j - (k' - 1))) * (5 : ℤ) ^ (k' - 2)) •
                (PowerSeries.X ^ s * PowerSeries.C (C5 (PowerSeries.coeff (5 * s + 4) N)) * Qinv ^ k'),
              (MSub M).sum_mem (fun s hs => mem_MSub_of_poleK_smul _ hk3 (Finset.mem_range.mp hs)
                (InBox_C5 (hN_box (5 * s + 4)))), ?_⟩
            rw [Finset.smul_sum]
            apply Finset.sum_congr rfl; intro s _; rw [smul_smul, hscalar_eq, hpow]
      choose f hf_mem hf_eq using hterms
      obtain ⟨r', hr'_mem, hr'_eq⟩ := hrem_in
      refine ⟨(∑ j ∈ Finset.range (M + 1), if h : j ∈ Finset.range (M + 1) then f j h else 0) + r',
        (MSub M).add_mem ((MSub M).sum_mem fun j hj => by rw [dif_pos hj]; exact hf_mem j hj) hr'_mem, ?_⟩
      rw [smul_add, Finset.smul_sum, hr'_eq]
      congr 1; apply Finset.sum_congr rfl; intro j hj; rw [dif_pos hj, hf_eq j hj]
  | zero => exact ⟨0, (MSub M).zero_mem, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨x', hx', hx_eq⟩ := ihx
    obtain ⟨y', hy', hy_eq⟩ := ihy
    exact ⟨x' + y', (MSub M).add_mem hx' hy', by rw [map_add, hx_eq, hy_eq, smul_add]⟩
  | neg x _ ihx =>
    obtain ⟨x', hx', hx_eq⟩ := ihx
    exact ⟨-x', (MSub M).neg_mem hx', by rw [map_neg, hx_eq, smul_neg]⟩

/-- `U3 Qinv` lands inside `MSub M` for every `M`. -/
private lemma U3_Qinv_mem_MSub (M : ℕ) : U3 Qinv ∈ MSub M := by
  obtain ⟨E, _, hEbox, _, hEeq, _⟩ := exists_E_and_invariant
  let Δ : PowerSeries R :=
    -(PowerSeries.X * PowerSeries.C F) +
    (2 : ℤ) • (PowerSeries.X ^ 2 * PowerSeries.C (F ^ 2)) -
    (2 : ℤ) • (PowerSeries.X ^ 3 * PowerSeries.C (F ^ 3)) +
    PowerSeries.X ^ 4 * PowerSeries.C (F ^ 4) -
    PowerSeries.X ^ 5 * PowerSeries.C E
  have hQ5 : Q ^ 5 = σPS Q + (5 : ℤ) • Δ := by
    rw [σPS_Q]
    have hF5 : PowerSeries.C (F ^ 5) = PowerSeries.C (σ F) + (5 : ℤ) • PowerSeries.C E := by
      rw [hEeq, map_add, map_zsmul]
    have hCpow : ∀ k : ℕ, (PowerSeries.C F) ^ k = PowerSeries.C (F ^ k) := fun k => (map_pow _ _ _).symm
    have hexp : Q ^ 5 =
        1 - (5 : ℤ) • (PowerSeries.X * PowerSeries.C F) +
        (10 : ℤ) • (PowerSeries.X ^ 2 * PowerSeries.C (F ^ 2)) -
        (10 : ℤ) • (PowerSeries.X ^ 3 * PowerSeries.C (F ^ 3)) +
        (5 : ℤ) • (PowerSeries.X ^ 4 * PowerSeries.C (F ^ 4)) -
        PowerSeries.X ^ 5 * PowerSeries.C (F ^ 5) := by
      unfold Q
      rw [← hCpow 2, ← hCpow 3, ← hCpow 4, ← hCpow 5]
      simp only [zsmul_eq_mul, Int.cast_ofNat]; ring
    rw [hexp, hF5]
    dsimp [Δ]
    simp only [zsmul_eq_mul, Int.cast_ofNat]; ring
  have hΔ_box : BoxGraded Δ := by
    refine BoxGraded_sub (BoxGraded_add (BoxGraded_sub (BoxGraded_add ?_ ?_) ?_) ?_) ?_
    · have : -(PowerSeries.X * PowerSeries.C F) = (-1 : ℤ) • (PowerSeries.X ^ 1 * PowerSeries.C F) := by simp
      rw [this]; exact BoxGraded_zsmul (-1) (BoxGraded_X_pow_C InBox_F)
    · exact BoxGraded_zsmul 2 (BoxGraded_X_pow_C (by simpa using InBox_pow InBox_F 2))
    · exact BoxGraded_zsmul 2 (BoxGraded_X_pow_C (by simpa using InBox_pow InBox_F 3))
    · exact BoxGraded_X_pow_C (by simpa using InBox_pow InBox_F 4)
    · exact BoxGraded_X_pow_C hEbox
  have hΔ_deg : HasDegLt Δ 6 := by
    refine HasDegLt_sub (HasDegLt_add (HasDegLt_sub (HasDegLt_add ?_ ?_) ?_) ?_) ?_
    · have : -(PowerSeries.X * PowerSeries.C F) = (-1 : ℤ) • (PowerSeries.X ^ 1 * PowerSeries.C F) := by simp
      rw [this]; exact HasDegLt_zsmul (-1) (HasDegLt_mono (by omega) (HasDegLt_X_pow_C 1 F))
    · exact HasDegLt_zsmul 2 (HasDegLt_mono (by omega) (HasDegLt_X_pow_C 2 (F ^ 2)))
    · exact HasDegLt_zsmul 2 (HasDegLt_mono (by omega) (HasDegLt_X_pow_C 3 (F ^ 3)))
    · exact HasDegLt_mono (by omega) (HasDegLt_X_pow_C 4 (F ^ 4))
    · exact HasDegLt_X_pow_C 5 E
  have hQ_deg : HasDegLt Q 2 := by
    unfold Q
    refine HasDegLt_sub ?_ ?_
    · intro n hn; rw [PowerSeries.coeff_one, if_neg (by omega)]
    · simpa using HasDegLt_X_pow_C 1 F
  have hQ5inv : Q ^ 5 * Qinv ^ 5 = 1 := by rw [← mul_pow, Q_mul_Qinv, one_pow]
  have hσQinv : σPS Q * σPS Qinv = 1 := by rw [← map_mul, Q_mul_Qinv, map_one]
  obtain ⟨rem, hrem⟩ := inv_pow_mod5_expansion hQ5 hQ5inv hσQinv 1 M le_rfl
  have hQinv_eq : Qinv = Q ^ 4 * Qinv ^ 5 := by
    calc Qinv = 1 * Qinv := (one_mul _).symm
      _ = (Q * Qinv) ^ 4 * Qinv := by rw [Q_mul_Qinv, one_pow]
      _ = Q ^ 4 * Qinv ^ 5 := by rw [mul_pow]; ring
  rw [hQinv_eq, show Qinv ^ 5 = (Qinv ^ 5) ^ 1 by simp, hrem]
  rw [mul_add, map_add, Finset.mul_sum, map_sum]
  apply (MSub M).add_mem
  · apply (MSub M).sum_mem
    intro j _
    rw [mul_smul_comm, U3_zsmul, ← mul_assoc, ← map_pow, U3_mul_σPS]
    set N := Q ^ 4 * Δ ^ j
    have hN_box : BoxGraded N := BoxGraded_mul (BoxGraded_pow BoxGraded_Q 4) (BoxGraded_pow hΔ_box j)
    have hN_deg : HasDegLt N (5 * (1 + j)) := by
      have h2 : HasDegLt (Q ^ 4) 5 := by simpa using HasDegLt_pow hQ_deg 4
      have h3 : HasDegLt (Δ ^ j) (j * 5 + 1) := HasDegLt_pow hΔ_deg j
      simpa [show 4 + j * 5 + 1 = 5 * (1 + j) by ring] using HasDegLt_mul h2 h3
    rw [U3_eq_finset_sum hN_deg, Finset.sum_mul, Finset.smul_sum]
    cases j with
    | zero =>
      simp only [add_zero, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul,
        Nat.choose_zero_right, Nat.cast_one, mul_one, one_smul, pow_one]
      have h0_eq := InBox_zero_eq_single (InBox_C5 (InBox_mono (by omega) (hN_box 3)))
      rw [h0_eq]; exact mem_MSub_of_pole1 _
    | succ j' =>
      cases j' with
      | zero =>
        simp only [Nat.reduceAdd, pow_one, Nat.choose_self, Nat.cast_one, mul_one,
          Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, one_mul, mul_zero, mul_one]
        apply (MSub M).add_mem
        · have h0_eq := InBox_zero_eq_single (InBox_C5 (InBox_mono (by omega) (hN_box 3)))
          rw [h0_eq]; exact (MSub M).zsmul_mem (mem_MSub_of_pole2_const _) _
        · have h1_box : InBox 1 (C5 (PowerSeries.coeff 8 N)) :=
            InBox_C5 (InBox_mono (by omega) (hN_box 8))
          have hline := mem_MSub_of_pole2_line (M := M) 0 h1_box
          rw [zero_smul, zero_add, map_zsmul, mul_smul_comm, smul_mul_assoc] at hline
          have h5neg : (-1 * 5 : ℤ) = (-1) * 5 := rfl
          rw [h5neg, mul_smul]
          exact (MSub M).zsmul_mem hline (-1)
      | succ j'' =>
        set k' := 1 + (j'' + 2)
        have hk' : 3 ≤ k' := by omega
        have hpow5 : (-1 : ℤ) ^ (j'' + 2) * ((1 + (j'' + 2) - 1).choose (j'' + 2) : ℤ) *
            (5 : ℤ) ^ (j'' + 2) =
            ((-1 : ℤ) ^ (j'' + 2) * ((1 + (j'' + 2) - 1).choose (j'' + 2) : ℤ) * 5) *
              (5 : ℤ) ^ (k' - 2) := by
          have : (5 : ℤ) ^ (j'' + 2) = 5 * (5 : ℤ) ^ (k' - 2) := by
            rw [show k' - 2 = j'' + 1 by omega, pow_succ']
          linear_combination ((-1 : ℤ) ^ (j'' + 2) * ((1 + (j'' + 2) - 1).choose (j'' + 2) : ℤ)) * this
        apply (MSub M).sum_mem
        intro s hs
        rw [hpow5]
        exact mem_MSub_of_poleK_smul _ hk' (Finset.mem_range.mp hs)
          (InBox_C5 (InBox_mono (by omega) (hN_box (5 * s + 3))))
  · rw [mul_smul_comm, U3_zsmul]
    exact mem_MSub_of_mod5 _

private lemma U4_iter_maps_MSub :
    ∀ (s M : ℕ) (S : PowerSeries R), S ∈ MSub (M + s) →
      ∃ S' ∈ MSub M, U4^[s] S = (5 : ℤ) ^ s • S' := by
  intro s
  induction s with
  | zero => intro M S hS; exact ⟨S, hS, by simp⟩
  | succ s ih =>
    intro M S hS
    rw [show M + (s + 1) = (M + 1) + s by omega] at hS
    obtain ⟨S1, hS1_mem, hS1_eq⟩ := ih (M + 1) S hS
    obtain ⟨S2, hS2_mem, hS2_eq⟩ := U4_maps_MSub M S1 hS1_mem
    refine ⟨S2, hS2_mem, ?_⟩
    rw [Function.iterate_succ_apply', hS1_eq, U4_zsmul, hS2_eq, smul_smul, pow_succ]

/-- Divisibility (A): `5^s ∣ CT(F^(m * 5^s - 1))` for all `m ≥ 1, s ≥ 0`. -/
private lemma dvd_CT_F_sub_one (m s : ℕ) (hm : 1 ≤ m) :
    (5 : ℤ) ^ s ∣ (F ^ (m * 5 ^ s - 1)).coeff (0, 0, 0) := by
  obtain ⟨S', _, hS'⟩ := U4_iter_maps_MSub s 0 Qinv (Qinv_mem_MSub (0 + s))
  have hcoeff := congrArg (fun P => (PowerSeries.coeff (m - 1) P).coeff (0, 0, 0)) hS'
  rw [coeff_U4_iter, CT_C5_iter] at hcoeff
  simp only [Qinv, PowerSeries.coeff_mk, map_zsmul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hcoeff
  rw [show m - 1 + 1 = m by omega] at hcoeff
  exact ⟨(PowerSeries.coeff (m - 1) S').coeff (0, 0, 0), hcoeff⟩

/-- Divisibility (B): `5^(s - 1) ∣ CT(F^(m * 5^s - 2))` for all `m ≥ 1, s ≥ 1`. -/
private lemma dvd_CT_F_sub_two (m s : ℕ) (hm : 1 ≤ m) (hs : 1 ≤ s) :
    (5 : ℤ) ^ (s - 1) ∣ (F ^ (m * 5 ^ s - 2)).coeff (0, 0, 0) := by
  obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le' hs
  obtain ⟨S', _, hS'⟩ := U4_iter_maps_MSub s' 0 (U3 Qinv) (U3_Qinv_mem_MSub (0 + s'))
  have hcoeff := congrArg (fun P => (PowerSeries.coeff (m - 1) P).coeff (0, 0, 0)) hS'
  rw [coeff_U4_iter_U3, CT_C5_iter] at hcoeff
  simp only [Qinv, PowerSeries.coeff_mk, map_zsmul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hcoeff
  rw [show m - 1 + 1 = m by omega] at hcoeff
  rw [Nat.add_sub_cancel]
  exact ⟨(PowerSeries.coeff (m - 1) S').coeff (0, 0, 0), hcoeff⟩

/-! ### Section 4: Binomial F-expansion of `B(n)` and final proof of `OMA.solution` -/

private lemma sum_choose_Ico (j n : ℕ) :
    ∑ k ∈ Finset.Ico j n, k.choose j = n.choose (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : j ≤ n
    · rw [Finset.sum_Ico_succ_top h, ih, Nat.choose_succ_succ, add_comm]
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty,
          Nat.choose_eq_zero_of_lt (by omega)]

private lemma sum_mul_choose_Ico (j n : ℕ) :
    ∑ k ∈ Finset.Ico j n, k * k.choose j =
      (j + 1) * n.choose (j + 2) + j * n.choose (j + 1) := by
  have hterm : ∀ k : ℕ, k * k.choose j = (j + 1) * k.choose (j + 1) + j * k.choose j := by
    intro k
    have h1 := Nat.choose_succ_right_eq k j
    by_cases hjk : j ≤ k
    · have h2 : k * k.choose j = (k - j) * k.choose j + j * k.choose j := by
        rw [← add_mul, Nat.sub_add_cancel hjk]
      rw [h2]; linarith [h1]
    · rw [Nat.choose_eq_zero_of_lt (by omega : k < j),
          Nat.choose_eq_zero_of_lt (by omega : k < j + 1)]
      simp
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_choose_Ico j n]
  congr 1; congr 1
  by_cases h : j < n
  · rw [Finset.sum_eq_sum_Ico_succ_bot h, Nat.choose_eq_zero_of_lt (by omega), zero_add,
        sum_choose_Ico (j + 1) n]
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty,
        Nat.choose_eq_zero_of_lt (by omega)]

private lemma B_eq_F_expansion (n : ℕ) (hn : 1 ≤ n) :
    (-1 : ℤ) ^ (n - 1) *
      (∑ k ∈ Finset.range n, (40 * (k : ℤ) + 27) * (-6) ^ (n - 1 - k) * U k) =
    ∑ j ∈ Finset.range n,
      (6 : ℤ) ^ (n - 1 - j) *
        ((40 * (j : ℤ) + 27) * (n.choose (j + 1) : ℤ) +
          40 * ((j : ℤ) + 1) * (n.choose (j + 2) : ℤ)) *
        (F ^ j).coeff (0, 0, 0) := by
  rw [Finset.mul_sum]
  have hstep1 :
      ∑ k ∈ Finset.range n,
        (-1 : ℤ) ^ (n - 1) * ((40 * (k : ℤ) + 27) * (-6) ^ (n - 1 - k) * U k) =
      ∑ k ∈ Finset.range n,
        ∑ j ∈ Finset.range (k + 1),
          (40 * (k : ℤ) + 27) * (k.choose j : ℤ) * (6 : ℤ) ^ (n - 1 - j) * (F ^ j).coeff (0, 0, 0) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    have hsign : (-1 : ℤ) ^ (n - 1) * (-6) ^ (n - 1 - k) = (6 : ℤ) ^ (n - 1 - k) * (-1) ^ k := by
      rw [show (-6 : ℤ) = (-1) * 6 by ring, mul_pow]
      have hexp : (n - 1) + (n - 1 - k) = 2 * (n - 1 - k) + k := by omega
      calc (-1 : ℤ) ^ (n - 1) * ((-1) ^ (n - 1 - k) * 6 ^ (n - 1 - k))
          = ((-1) ^ (n - 1) * (-1) ^ (n - 1 - k)) * 6 ^ (n - 1 - k) := by ring
        _ = (-1) ^ ((n - 1) + (n - 1 - k)) * 6 ^ (n - 1 - k) := by rw [← pow_add]
        _ = (-1) ^ (2 * (n - 1 - k) + k) * 6 ^ (n - 1 - k) := by rw [hexp]
        _ = ((-1) ^ 2) ^ (n - 1 - k) * (-1) ^ k * 6 ^ (n - 1 - k) := by rw [pow_add, pow_mul]
        _ = 6 ^ (n - 1 - k) * (-1) ^ k := by norm_num; ring
    have hLam : Lam ^ k = ∑ j ∈ Finset.range (k + 1),
        F ^ j * AddMonoidAlgebra.single (0, 0, 0) ((6 : ℤ) ^ (k - j) * (k.choose j : ℤ)) := by
      have hLF : Lam = F + AddMonoidAlgebra.single (0, 0, 0) 6 := by unfold F; abel
      rw [hLF, add_pow]
      apply Finset.sum_congr rfl
      intro j _
      have hpow6 : (AddMonoidAlgebra.single ((0, 0, 0) : Idx) (6 : ℤ) : R) ^ (k - j) =
          AddMonoidAlgebra.single (0, 0, 0) (6 ^ (k - j)) := by
        induction (k - j) with
        | zero => rfl
        | succ m ihm =>
          rw [pow_succ, ihm, AddMonoidAlgebra.single_mul_single,
              show ((0, 0, 0) : Idx) + (0, 0, 0) = (0, 0, 0) by rfl, pow_succ]
      have hcast : ((k.choose j : ℕ) : R) = AddMonoidAlgebra.single (0, 0, 0) (k.choose j : ℤ) := by
        rw [single_zero_eq_zsmul_one]; simp
      rw [hpow6, hcast, mul_assoc, AddMonoidAlgebra.single_mul_single,
          show ((0, 0, 0) : Idx) + (0, 0, 0) = (0, 0, 0) by rfl]
    have hCT_Lam : (-1 : ℤ) ^ k * U k =
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) * (6 : ℤ) ^ (k - j) * (F ^ j).coeff (0, 0, 0) := by
      rw [← CT_Lam_pow k, hLam, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [coeff_mul_single_zero]; ring
    calc (-1 : ℤ) ^ (n - 1) * ((40 * (k : ℤ) + 27) * (-6) ^ (n - 1 - k) * U k)
        = (40 * (k : ℤ) + 27) * (6 : ℤ) ^ (n - 1 - k) * ((-1) ^ k * U k) := by
            linear_combination (40 * (k : ℤ) + 27) * U k * hsign
      _ = (40 * (k : ℤ) + 27) * (6 : ℤ) ^ (n - 1 - k) *
            ∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) * (6 : ℤ) ^ (k - j) * (F ^ j).coeff (0, 0, 0) := by
            rw [hCT_Lam]
      _ = ∑ j ∈ Finset.range (k + 1),
            (40 * (k : ℤ) + 27) * (k.choose j : ℤ) * (6 : ℤ) ^ (n - 1 - j) * (F ^ j).coeff (0, 0, 0) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j hj
            have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
            have h6 : (6 : ℤ) ^ (n - 1 - k) * (6 : ℤ) ^ (k - j) = (6 : ℤ) ^ (n - 1 - j) := by
              rw [← pow_add]; congr 1; omega
            linear_combination (40 * (k : ℤ) + 27) * (k.choose j : ℤ) * (F ^ j).coeff (0, 0, 0) * h6
  rw [hstep1]
  have hswap :
      ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1),
        (40 * (k : ℤ) + 27) * (k.choose j : ℤ) * (6 : ℤ) ^ (n - 1 - j) * (F ^ j).coeff (0, 0, 0) =
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.Ico j n,
        (40 * (k : ℤ) + 27) * (k.choose j : ℤ) * (6 : ℤ) ^ (n - 1 - j) * (F ^ j).coeff (0, 0, 0) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    apply Finset.sum_nbij (fun p : Σ _ : ℕ, ℕ => (⟨p.2, p.1⟩ : Σ _ : ℕ, ℕ))
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢; omega
    · intro p₁ _ p₂ _ h
      cases p₁; cases p₂; simp at h; rcases h with ⟨rfl, rfl⟩; rfl
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp
      exact ⟨⟨p.2, p.1⟩, by simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega, rfl⟩
    · intro p _; rfl
  rw [hswap]
  apply Finset.sum_congr rfl
  intro j _
  have hpull :
      ∑ k ∈ Finset.Ico j n,
        (40 * (k : ℤ) + 27) * (k.choose j : ℤ) * (6 : ℤ) ^ (n - 1 - j) * (F ^ j).coeff (0, 0, 0) =
      (6 : ℤ) ^ (n - 1 - j) *
        (40 * (∑ k ∈ Finset.Ico j n, ((k * k.choose j : ℕ) : ℤ)) +
          27 * (∑ k ∈ Finset.Ico j n, (k.choose j : ℤ))) * (F ^ j).coeff (0, 0, 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    push_cast; ring
  rw [hpull]
  have hs1 : ∑ k ∈ Finset.Ico j n, (k.choose j : ℤ) = (n.choose (j + 1) : ℤ) := by
    exact_mod_cast sum_choose_Ico j n
  have hs2 : ∑ k ∈ Finset.Ico j n, ((k * k.choose j : ℕ) : ℤ) =
      ((j : ℤ) + 1) * (n.choose (j + 2) : ℤ) + (j : ℤ) * (n.choose (j + 1) : ℤ) := by
    exact_mod_cast sum_mul_choose_Ico j n
  rw [hs1, hs2]; ring

/-- Standard 5-adic binomial divisibility: if `5^r ∣ n`, `m ≥ 1`, and `s = v_5(m)`,
then `5^(r - s) ∣ n.choose m`. -/
private lemma five_pow_dvd_choose {n r m : ℕ} (hn : 5 ^ r ∣ n) (hm : 1 ≤ m) :
    5 ^ (r - padicValNat 5 m) ∣ n.choose m := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  set s := padicValNat 5 m
  have hm0 : m ≠ 0 := by omega
  have h5s_dvd : 5 ^ s ∣ m := pow_padicValNat_dvd
  obtain ⟨u, hu⟩ := h5s_dvd
  have hcop : Nat.Coprime (5 ^ (r - s)) u := by
    apply Nat.Coprime.pow_left
    rw [Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)]
    intro h5u
    have h5s1 : 5 ^ (s + 1) ∣ m := by
      obtain ⟨u', rfl⟩ := h5u
      exact ⟨u', by rw [hu, pow_succ]; ring⟩
    have hle := (padicValNat_dvd_iff_le hm0).mp h5s1
    omega
  have hid : m * n.choose m = n * (n - 1).choose (m - 1) := by
    cases n with
    | zero => rw [Nat.choose_eq_zero_of_lt (by omega : 0 < m)]; simp
    | succ n' =>
      cases m with
      | zero => omega
      | succ m' =>
        simpa [Nat.succ_sub_one, mul_comm] using (Nat.add_one_mul_choose_eq n' m').symm
  have hdvd : 5 ^ r ∣ m * n.choose m := by
    rw [hid]; exact dvd_mul_of_dvd_left hn _
  by_cases hrs : r ≤ s
  · rw [Nat.sub_eq_zero_of_le hrs, pow_zero]; exact one_dvd _
  · have hmul : 5 ^ s * 5 ^ (r - s) ∣ 5 ^ s * (u * n.choose m) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega), ← mul_assoc, ← hu]
      exact hdvd
    have hmul' : 5 ^ (r - s) ∣ u * n.choose m :=
      (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 5 ^ s)).mp hmul
    exact hcop.dvd_of_dvd_mul_left hmul'

end OMA.Proof_oeis_a329073_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a329073_R1_H2_R1.H1 := by
  open OMA.Proof_oeis_a329073_R1_H2_R1_H1 in
  intro n r hn
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  have hunit : IsUnit ((-1 : ℤ) ^ (n - 1)) := (isUnit_one.neg).pow _
  rw [← hunit.dvd_mul_left]
  rw [B_eq_F_expansion n hn_pos]
  apply Finset.dvd_sum
  intro j _
  have hterm1 : (5 : ℤ) ^ r ∣ (n.choose (j + 1) : ℤ) * (F ^ j).coeff (0, 0, 0) := by
    set s := padicValNat 5 (j + 1)
    have hch : (5 : ℤ) ^ (r - s) ∣ (n.choose (j + 1) : ℤ) := by
      exact_mod_cast five_pow_dvd_choose hn (by omega : 1 ≤ j + 1)
    have h5s : 5 ^ s ∣ j + 1 := pow_padicValNat_dvd
    obtain ⟨m, hm⟩ := h5s
    have hm1 : 1 ≤ m := by
      by_contra h0; have : m = 0 := by omega
      rw [this, mul_zero] at hm; omega
    have hct : (5 : ℤ) ^ s ∣ (F ^ j).coeff (0, 0, 0) := by
      have hj : j = m * 5 ^ s - 1 := by rw [mul_comm, ← hm]; omega
      rw [hj]; exact dvd_CT_F_sub_one m s hm1
    have hmul := mul_dvd_mul hch hct
    rw [← pow_add] at hmul
    exact (pow_dvd_pow (5 : ℤ) (by omega : r ≤ (r - s) + s)).trans hmul
  have hterm2 : (5 : ℤ) ^ r ∣ 40 * ((j : ℤ) + 1) * (n.choose (j + 2) : ℤ) * (F ^ j).coeff (0, 0, 0) := by
    set s := padicValNat 5 (j + 2)
    have hch : (5 : ℤ) ^ (r - s) ∣ (n.choose (j + 2) : ℤ) := by
      exact_mod_cast five_pow_dvd_choose hn (by omega : 1 ≤ j + 2)
    rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
    · rw [hs0, Nat.sub_zero] at hch
      exact hch.trans ⟨40 * ((j : ℤ) + 1) * (F ^ j).coeff (0, 0, 0), by ring⟩
    · have h5s : 5 ^ s ∣ j + 2 := pow_padicValNat_dvd
      obtain ⟨m, hm⟩ := h5s
      have hm1 : 1 ≤ m := by
        by_contra h0; have : m = 0 := by omega
        rw [this, mul_zero] at hm; omega
      have hct : (5 : ℤ) ^ (s - 1) ∣ (F ^ j).coeff (0, 0, 0) := by
        have hj : j = m * 5 ^ s - 2 := by rw [mul_comm, ← hm]; omega
        rw [hj]; exact dvd_CT_F_sub_two m s hm1 hs_pos
      have h40 : (5 : ℤ) ∣ 40 := ⟨8, by norm_num⟩
      have hmul := mul_dvd_mul (mul_dvd_mul h40 hch) hct
      rw [← pow_succ', ← pow_add] at hmul
      have hle : r ≤ (r - s) + 1 + (s - 1) := by omega
      refine ((pow_dvd_pow (5 : ℤ) hle).trans hmul).trans ?_
      exact ⟨((j : ℤ) + 1), by ring⟩
  have h1 : (5 : ℤ) ^ r ∣
      (6 : ℤ) ^ (n - 1 - j) * ((40 * (j : ℤ) + 27) * (n.choose (j + 1) : ℤ)) * (F ^ j).coeff (0, 0, 0) :=
    hterm1.trans ⟨(6 : ℤ) ^ (n - 1 - j) * (40 * (j : ℤ) + 27), by ring⟩
  have h2 : (5 : ℤ) ^ r ∣
      (6 : ℤ) ^ (n - 1 - j) * (40 * ((j : ℤ) + 1) * (n.choose (j + 2) : ℤ)) * (F ^ j).coeff (0, 0, 0) :=
    hterm2.trans ⟨(6 : ℤ) ^ (n - 1 - j), by ring⟩
  have hsplit :
      (6 : ℤ) ^ (n - 1 - j) *
        ((40 * (j : ℤ) + 27) * (n.choose (j + 1) : ℤ) +
          40 * ((j : ℤ) + 1) * (n.choose (j + 2) : ℤ)) * (F ^ j).coeff (0, 0, 0) =
      (6 : ℤ) ^ (n - 1 - j) * ((40 * (j : ℤ) + 27) * (n.choose (j + 1) : ℤ)) * (F ^ j).coeff (0, 0, 0) +
      (6 : ℤ) ^ (n - 1 - j) * (40 * ((j : ℤ) + 1) * (n.choose (j + 2) : ℤ)) * (F ^ j).coeff (0, 0, 0) := by
    ring
  rw [hsplit]
  exact dvd_add h1 h2
