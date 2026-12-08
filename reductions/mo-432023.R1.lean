import OMAStatements.S_mo_432023

-- Reduction mo-432023.R1 of Inequality for support of plethysm: "slope" of partitions
-- Credit: @SirMacke
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here: every finitely supported integral Schur combination is expanded by an explicit
-- power-sum polynomial (Newton's identity for hpoly + Jacobi-Trudi), and Expands / supportSlope are
-- compatible with integral linear combinations. What remains:
--   H1: the slope bound for a product of two single Schur functions (Littlewood-Richardson length bound),
--   H2: the slope bound for the plethysm of a single Schur function with an arbitrary g
--       (including integrality of the Schur coefficients of the plethysm).

namespace OMA.R_mo_432023_R1

open MvPolynomial OMA.S_mo_432023

lemma hpoly_nat (n d : ℕ) : hpoly n (d : ℤ) =
    ∑ a ∈ Finset.univ.filter (fun a : Fin n → Fin (d + 1) => (∑ i, (a i).val) = d),
      ∏ i : Fin n, MvPolynomial.X i ^ (a i).val := by
  simp [hpoly]

lemma coeff_hpoly (n d : ℕ) (m : Fin n →₀ ℕ) :
    coeff m (hpoly n (d : ℤ)) = if (∑ i, m i) = d then 1 else 0 := by
  classical
  rw [hpoly_nat, coeff_sum]
  simp_rw [coeff_prod_X_pow]
  have key : ∀ a : Fin n → Fin (d + 1),
      (m = Finsupp.indicator Finset.univ (fun i _ => (a i).val)) ↔ ∀ i, m i = (a i).val := by
    intro a
    constructor
    · intro h i; rw [h]; simp [Finsupp.indicator_apply]
    · intro h; ext i; simp [Finsupp.indicator_apply, h i]
  simp_rw [key]
  split_ifs with hs
  · have hle : ∀ i, m i < d + 1 := by
      intro i
      have := Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    rw [Finset.sum_eq_single (fun i => ⟨m i, hle i⟩)]
    · simp [hs]
    · intro a _ hne
      rw [if_neg]
      intro h; apply hne; funext i; exact Fin.ext (h i).symm
    · intro h; exfalso; apply h; simp [hs]
  · apply Finset.sum_eq_zero
    intro a ha
    rw [if_neg]
    intro h
    simp only [Finset.mem_filter] at ha
    apply hs; rw [← ha.2]; exact Finset.sum_congr rfl (fun i _ => h i)


lemma sum_sub_single {n : ℕ} (m : Fin n →₀ ℕ) (i : Fin n) (k : ℕ) (hk : k ≤ m i) :
    (∑ j, (m - Finsupp.single i k) j) = (∑ j, m j) - k := by
  classical
  have h1 : (∑ j, (m - Finsupp.single i k) j) + k = ∑ j, m j := by
    have : ∀ j, (m - Finsupp.single i k) j + (Finsupp.single i k) j = m j := by
      intro j
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; omega
      · omega
    rw [← Finset.sum_congr rfl (fun j _ => this j), Finset.sum_add_distrib]
    simp [Finsupp.single_apply]
  omega

lemma newton_hpoly (n d : ℕ) :
    ((d + 1 : ℕ) : MvPolynomial (Fin n) ℚ) * hpoly n ((d + 1 : ℕ) : ℤ) =
      ∑ k ∈ Finset.range (d + 1),
        (∑ i : Fin n, X i ^ (k + 1)) * hpoly n ((d - k : ℕ) : ℤ) := by
  classical
  ext m
  rw [coeff_sum]
  simp_rw [Finset.sum_mul, coeff_sum, X_pow_eq_monomial, coeff_monomial_mul', coeff_hpoly]
  rw [show ((d + 1 : ℕ) : MvPolynomial (Fin n) ℚ) = C ((d + 1 : ℕ) : ℚ) by simp, coeff_C_mul,
    coeff_hpoly]
  have inner : ∀ k ∈ Finset.range (d + 1), ∀ i : Fin n,
      (if Finsupp.single i (k + 1) ≤ m then
        (1 : ℚ) * (if (∑ j, (m - Finsupp.single i (k + 1)) j) = d - k then 1 else 0) else 0)
      = if (k < m i ∧ (∑ j, m j) = d + 1) then 1 else 0 := by
    intro k hk i
    rw [Finset.mem_range] at hk
    by_cases hki : k + 1 ≤ m i
    · rw [if_pos (Finsupp.single_le_iff.mpr hki), sum_sub_single m i (k + 1) hki, one_mul]
      have : (∑ j, m j) ≥ m i :=
        Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      by_cases hs : (∑ j, m j) = d + 1
      · rw [if_pos (by omega), if_pos ⟨by omega, hs⟩]
      · rw [if_neg (by omega), if_neg (by tauto)]
    · rw [if_neg (fun h => hki (Finsupp.single_le_iff.mp h)), if_neg (by omega)]
  rw [Finset.sum_congr rfl (fun k hk => Finset.sum_congr rfl (fun i _ => inner k hk i))]
  by_cases hs : (∑ j, m j) = d + 1
  · simp only [hs, and_true, if_true, mul_one]
    rw [Finset.sum_comm]
    have : ∀ i : Fin n, (∑ k ∈ Finset.range (d + 1), (if k < m i then (1 : ℚ) else 0)) = (m i : ℚ) := by
      intro i
      have hle : m i ≤ d + 1 := by
        rw [← hs]; exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      rw [show (Finset.range (d + 1)).filter (fun k => k < m i) = Finset.range (m i) by
        ext k; simp; omega]
      simp
    rw [Finset.sum_congr rfl (fun i _ => this i)]
    rw [← hs]; push_cast; rfl
  · simp [hs]


lemma inVariables_X (n k : ℕ) : inVariables n (X k) = ∑ i : Fin n, X i ^ (k + 1) := by
  simp [inVariables]

lemma exists_H_le (D : ℕ) : ∃ H : ℕ → PowerSums, ∀ d ≤ D, ∀ n, inVariables n (H d) = hpoly n (d : ℤ) := by
  induction D with
  | zero =>
    refine ⟨fun _ => 1, ?_⟩
    intro d hd n
    obtain rfl : d = 0 := by omega
    rw [hpoly_nat]
    simp only [inVariables, map_one]
    rw [Finset.sum_eq_single (fun _ => 0)]
    · simp
    · intro a _ hne; exfalso; apply hne; funext i; exact Fin.ext (by have := (a i).isLt; simp)
    · intro h; exfalso; apply h; simp
  | succ D ih =>
    obtain ⟨H, hH⟩ := ih
    refine ⟨Function.update H (D + 1)
      (C (1 / ((D + 1 : ℕ) : ℚ)) * ∑ k ∈ Finset.range (D + 1), X k * H (D - k)), ?_⟩
    intro d hd n
    rcases Nat.lt_or_ge d (D + 1) with h | h
    · rw [Function.update_of_ne (by omega)]; exact hH d (by omega) n
    · obtain rfl : d = D + 1 := by omega
      rw [Function.update_self]
      have hN := newton_hpoly n D
      have hne : ((D + 1 : ℕ) : MvPolynomial (Fin n) ℚ) ≠ 0 := by
        rw [show ((D + 1 : ℕ) : MvPolynomial (Fin n) ℚ) = C ((D + 1 : ℕ) : ℚ) by simp]
        rw [Ne, C_eq_zero]; positivity
      apply mul_left_cancel₀ hne
      simp only [inVariables] at hH ⊢
      rw [hN, map_mul, map_sum]
      simp_rw [map_mul, aeval_X]
      rw [Finset.sum_congr rfl (fun k hk => by rw [hH (D - k) (by omega) n])]
      rw [← mul_assoc]
      have : ((D + 1 : ℕ) : MvPolynomial (Fin n) ℚ) * (aeval fun k : ℕ => ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℚ) ^ (k + 1)) (C (1 / ((D + 1 : ℕ) : ℚ))) = 1 := by
        rw [show ((D + 1 : ℕ) : MvPolynomial (Fin n) ℚ) = C ((D + 1 : ℕ) : ℚ) by simp]
        simp only [MvPolynomial.aeval_C, algebraMap_eq, ← C_mul]
        rw [mul_one_div_cancel (by positivity), C_1]
      rw [this, one_mul]

lemma exists_H : ∃ H : ℕ → PowerSums, ∀ d n, inVariables n (H d) = hpoly n (d : ℤ) := by
  choose H hH using exists_H_le
  exact ⟨fun d => H d d, fun d n => hH d d le_rfl n⟩

lemma exists_Hz : ∃ H : ℤ → PowerSums, ∀ z n, inVariables n (H z) = hpoly n z := by
  obtain ⟨H, hH⟩ := exists_H
  refine ⟨fun z => if z < 0 then 0 else H z.toNat, ?_⟩
  intro z n
  by_cases hz : z < 0
  · simp [hz, hpoly, inVariables]
  · simp only [hz, if_false]
    rw [hH]; congr 1; omega

lemma exists_schur (shape : Partition) : ∃ f : PowerSums, ∀ n, inVariables n f = schur n shape := by
  obtain ⟨H, hH⟩ := exists_Hz
  let parts := shape.2.parts.sort (fun a b => b ≤ a)
  refine ⟨Matrix.det (Matrix.of fun i j : Fin parts.length =>
    H ((parts.get i : ℤ) - (i.val : ℤ) + (j.val : ℤ))), ?_⟩
  intro n
  rw [schur, inVariables, AlgHom.map_det]
  congr 1
  funext i j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  exact hH _ n


lemma expands_lin {ι : Type*} (I : Finset ι) (w : ι → ℤ) (P : ι → PowerSums) (c : ι → SchurCoeffs)
    (h : ∀ i ∈ I, Expands (P i) (c i)) :
    Expands (∑ i ∈ I, ((w i : ℤ) : PowerSums) * P i) (∑ i ∈ I, w i • c i) := by
  classical
  have h' := (Filter.eventually_all_finset I).2 h
  filter_upwards [h'] with n hn
  rw [← Finsupp.sum_finset_sum_index (by intro s; simp) (by intro s x y; push_cast; ring)]
  simp only [inVariables] at hn ⊢
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [map_mul, map_intCast, hn i hi, Finsupp.sum_smul_index (by intro s; simp), Finsupp.mul_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  push_cast; ring

lemma slope_le_supportSlope (c : SchurCoeffs) (s : Partition) (hs : s ∈ c.support) :
    slope s ≤ supportSlope c := by
  apply le_csSup
  · exact (Set.Finite.insert 0 ((c.support.finite_toSet).image slope)).bddAbove
  · exact Set.mem_insert_of_mem _ ⟨s, hs, rfl⟩

lemma supportSlope_nonneg (c : SchurCoeffs) : 0 ≤ supportSlope c := by
  apply le_csSup
  · exact (Set.Finite.insert 0 ((c.support.finite_toSet).image slope)).bddAbove
  · exact Set.mem_insert _ _

lemma supportSlope_le (c : SchurCoeffs) (B : ℝ) (hB : 0 ≤ B) (h : ∀ s ∈ c.support, slope s ≤ B) :
    supportSlope c ≤ B := by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro x (rfl | ⟨s, hs, rfl⟩)
  · exact hB
  · exact h s hs

lemma supportSlope_lin {ι : Type*} (I : Finset ι) (w : ι → ℤ) (c : ι → SchurCoeffs) (B : ℝ)
    (hB : 0 ≤ B) (h : ∀ i ∈ I, supportSlope (c i) ≤ B) :
    supportSlope (∑ i ∈ I, w i • c i) ≤ B := by
  classical
  apply supportSlope_le _ _ hB
  intro s hs
  have := Finsupp.support_finsetSum hs
  simp only [Finset.mem_biUnion] at this
  obtain ⟨i, hi, hs'⟩ := this
  have hs'' : s ∈ (c i).support := Finsupp.support_smul hs'
  exact (slope_le_supportSlope _ _ hs'').trans (h i hi)


def H1 : Prop :=
  ∀ (lam mu : OMA.S_mo_432023.Partition) (f g : OMA.S_mo_432023.PowerSums),
    OMA.S_mo_432023.Expands f (Finsupp.single lam 1) →
    OMA.S_mo_432023.Expands g (Finsupp.single mu 1) →
    ∃ c : OMA.S_mo_432023.SchurCoeffs, OMA.S_mo_432023.Expands (f * g) c ∧
      OMA.S_mo_432023.supportSlope c ≤ max (OMA.S_mo_432023.slope lam) (OMA.S_mo_432023.slope mu)

def H2 : Prop :=
  ∀ (lam : OMA.S_mo_432023.Partition) (f g : OMA.S_mo_432023.PowerSums)
    (b : OMA.S_mo_432023.SchurCoeffs),
    OMA.S_mo_432023.Expands f (Finsupp.single lam 1) → OMA.S_mo_432023.Expands g b →
    ∃ c : OMA.S_mo_432023.SchurCoeffs, OMA.S_mo_432023.Expands (OMA.S_mo_432023.plethysm f g) c ∧
      OMA.S_mo_432023.supportSlope c ≤ OMA.S_mo_432023.supportSlope b

theorem main : H1 → H2 → type_of% @OMA.S_mo_432023.main := by
  intro h1 h2 a b
  classical
  choose F hF using exists_schur
  have hFe : ∀ s, Expands (F s) (Finsupp.single s 1) := fun s =>
    Filter.Eventually.of_forall (fun n => by rw [hF, Finsupp.sum_single_index (by simp)]; simp)
  have rep : ∀ a : SchurCoeffs, Expands (∑ s ∈ a.support, ((a s : ℤ) : PowerSums) * F s) a := by
    intro a
    have := expands_lin a.support (fun s => a s) F (fun s => Finsupp.single s 1) (fun s _ => hFe s)
    have e : (∑ s ∈ a.support, a s • Finsupp.single s (1 : ℤ)) = a := by
      simp_rw [Finsupp.smul_single_one]; exact Finsupp.sum_single a
    rwa [e] at this
  set f := ∑ s ∈ a.support, ((a s : ℤ) : PowerSums) * F s with hf
  set g := ∑ s ∈ b.support, ((b s : ℤ) : PowerSums) * F s with hg
  choose cP hcP using fun lam mu => h1 lam mu (F lam) (F mu) (hFe lam) (hFe mu)
  choose cQ hcQ using fun lam => h2 lam (F lam) g b (hFe lam) (rep b)
  refine ⟨f, g, rep a, rep b, ∑ p ∈ a.support ×ˢ b.support, (a p.1 * b p.2) • cP p.1 p.2,
    ∑ s ∈ a.support, a s • cQ s, ?_, ?_, ?_, ?_⟩
  · have e : f * g = ∑ p ∈ a.support ×ˢ b.support,
        ((a p.1 * b p.2 : ℤ) : PowerSums) * (F p.1 * F p.2) := by
      rw [hf, hg, Finset.sum_mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))
      push_cast; ring
    rw [e]
    exact expands_lin _ _ _ _ (fun p _ => (hcP p.1 p.2).1)
  · have e : plethysm f g = ∑ s ∈ a.support, ((a s : ℤ) : PowerSums) * plethysm (F s) g := by
      simp only [plethysm, hf, map_sum, map_mul, map_intCast]
    rw [e]
    exact expands_lin _ _ _ _ (fun s _ => (hcQ s).1)
  · apply supportSlope_lin _ _ _ _ (le_max_of_le_left (supportSlope_nonneg a))
    intro p hp
    rw [Finset.mem_product] at hp
    exact (hcP p.1 p.2).2.trans (max_le_max (slope_le_supportSlope _ _ hp.1)
      (slope_le_supportSlope _ _ hp.2))
  · exact supportSlope_lin _ _ _ _ (supportSlope_nonneg b) (fun s _ => (hcQ s).2)

end OMA.R_mo_432023_R1
