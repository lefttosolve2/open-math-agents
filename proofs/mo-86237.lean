import OMAStatements.S_mo_86237
import Mathlib

open scoped Classical
open MeasureTheory Filter Topology

namespace OMA_mo_86237_Proof

open OMA.S_mo_86237

/-! ### Section 1: Proper algebraic subgroups and rank-2 independence -/

lemma exists_proper_alg_subgroup_of_char_rel
    (Γ : Subgroup (TorusPoints ℚ))
    (g₁ g₂ : Γ)
    (hgen : ∀ x : Γ, ∃ k l : ℤ, x = g₁ ^ k * g₂ ^ l)
    (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0)
    (h1 : g₁.val.1 ^ m * g₁.val.2 ^ n = 1)
    (h2 : g₂.val.1 ^ m * g₂.val.2 ^ n = 1) :
    ∃ H : Subgroup (TorusPoints (AlgebraicClosure ℚ)),
      H ≠ ⊤ ∧ IsAlgebraicSubgroup H ∧ ∀ x : Γ, geometricPoint x.val ∈ H := by
  let charHom : TorusPoints (AlgebraicClosure ℚ) →* (AlgebraicClosure ℚ)ˣ :=
    { toFun := fun x => x.1 ^ m * x.2 ^ n
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [Prod.fst_mul, Prod.snd_mul, mul_zpow]
        ac_rfl }
  refine ⟨charHom.ker, ?_, ?_, ?_⟩
  · intro htop
    have hmem : ∀ x : TorusPoints (AlgebraicClosure ℚ), x.1 ^ m * x.2 ^ n = 1 := by
      intro x
      have hx : x ∈ charHom.ker := htop ▸ Subgroup.mem_top x
      exact hx
    have h2ne : (2 : AlgebraicClosure ℚ) ≠ 0 := by norm_num
    let u2 : (AlgebraicClosure ℚ)ˣ := Units.mk0 2 h2ne
    have h2pow : ∀ k : ℤ, k ≠ 0 → u2 ^ k ≠ 1 := by
      intro k hk hEq
      have hval : ((2 : ℚ) : AlgebraicClosure ℚ) ^ k = 1 := by
        have h1' : (u2 ^ k : (AlgebraicClosure ℚ)ˣ).val = (1 : (AlgebraicClosure ℚ)ˣ).val :=
          congrArg Units.val hEq
        simpa [u2] using h1'
      have hq : (2 : ℚ) ^ k = 1 := by
        apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
        simpa [map_zpow₀, map_one] using hval
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · have hpos : 0 < (-k).toNat := by omega
        have hk' : k = -((-k).toNat : ℤ) := by omega
        rw [hk', zpow_neg, zpow_natCast, inv_eq_one] at hq
        have : (1 : ℚ) < (2 : ℚ) ^ (-k).toNat := one_lt_pow₀ (by norm_num) (by omega)
        linarith
      · have hpos : 0 < k.toNat := by omega
        have hk' : k = (k.toNat : ℤ) := by omega
        rw [hk', zpow_natCast] at hq
        have : (1 : ℚ) < (2 : ℚ) ^ k.toNat := one_lt_pow₀ (by norm_num) (by omega)
        linarith
    rcases hmn with hm | hn
    · have := hmem (u2, 1)
      simp only [one_zpow, mul_one] at this
      exact h2pow m hm this
    · have := hmem (1, u2)
      simp only [one_zpow, one_mul] at this
      exact h2pow n hn this
  · let mp : ℕ := m.toNat
    let mm : ℕ := (-m).toNat
    let np : ℕ := n.toNat
    let nm : ℕ := (-n).toNat
    have hm_eq : m = (mp : ℤ) - (mm : ℤ) := by omega
    have hn_eq : n = (np : ℤ) - (nm : ℤ) := by omega
    let P : MvPolynomial (Fin 2) ℚ :=
      MvPolynomial.X 0 ^ mp * MvPolynomial.X 1 ^ np -
      MvPolynomial.X 0 ^ mm * MvPolynomial.X 1 ^ nm
    refine ⟨Ideal.span {P}, ?_⟩
    intro x
    simp only [MonoidHom.mem_ker, charHom, MonoidHom.coe_mk, OneHom.coe_mk,
      MvPolynomial.zeroLocus, Set.mem_setOf_eq, Ideal.mem_span_singleton]
    have hP_eval : MvPolynomial.aeval ![x.1.val, x.2.val] P =
        x.1.val ^ mp * x.2.val ^ np - x.1.val ^ mm * x.2.val ^ nm := by
      simp [P]
    constructor
    · intro hEq q hq
      rcases hq with ⟨r, rfl⟩
      rw [map_mul, hP_eval]
      have hval : x.1.val ^ m * x.2.val ^ n = 1 := by
        have h1' : (x.1 ^ m * x.2 ^ n : (AlgebraicClosure ℚ)ˣ).val = (1 : (AlgebraicClosure ℚ)ˣ).val :=
          congrArg Units.val hEq
        simpa using h1'
      have h1ne : x.1.val ≠ 0 := x.1.ne_zero
      have h2ne : x.2.val ≠ 0 := x.2.ne_zero
      rw [hm_eq, hn_eq, zpow_sub₀ h1ne, zpow_sub₀ h2ne, zpow_natCast, zpow_natCast,
        zpow_natCast, zpow_natCast] at hval
      have hden1 : x.1.val ^ mm ≠ 0 := pow_ne_zero mm h1ne
      have hden2 : x.2.val ^ nm ≠ 0 := pow_ne_zero nm h2ne
      have hmul : x.1.val ^ mp * x.2.val ^ np = x.1.val ^ mm * x.2.val ^ nm := by
        have hval' : (x.1.val ^ mp * x.2.val ^ np) / (x.1.val ^ mm * x.2.val ^ nm) = 1 := by
          rw [div_mul_div_comm] at hval
          exact hval
        exact (div_eq_one_iff_eq (mul_ne_zero hden1 hden2)).mp hval'
      rw [hmul, sub_self, zero_mul]
    · intro hzero
      have hP0 := hzero P ⟨1, by ring⟩
      rw [hP_eval, sub_eq_zero] at hP0
      apply Units.ext
      have h1ne : x.1.val ≠ 0 := x.1.ne_zero
      have h2ne : x.2.val ≠ 0 := x.2.ne_zero
      have hden1 : x.1.val ^ mm ≠ 0 := pow_ne_zero mm h1ne
      have hden2 : x.2.val ^ nm ≠ 0 := pow_ne_zero nm h2ne
      simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_one]
      rw [hm_eq, hn_eq, zpow_sub₀ h1ne, zpow_sub₀ h2ne, zpow_natCast, zpow_natCast,
        zpow_natCast, zpow_natCast, div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hden1 hden2)]
      exact hP0
  · intro x
    rcases hgen x with ⟨k, l, rfl⟩
    simp only [MonoidHom.mem_ker, charHom, MonoidHom.coe_mk, OneHom.coe_mk, geometricPoint]
    let f := Units.map (algebraMap ℚ (AlgebraicClosure ℚ)).toMonoidHom
    have hval1 : (g₁ ^ k * g₂ ^ l : Γ).val.1 = g₁.val.1 ^ k * g₂.val.1 ^ l := by
      simp [Subgroup.coe_mul]
    have hval2 : (g₁ ^ k * g₂ ^ l : Γ).val.2 = g₁.val.2 ^ k * g₂.val.2 ^ l := by
      simp [Subgroup.coe_mul]
    rw [hval1, hval2]
    have hcomm : (f (g₁.val.1 ^ k * g₂.val.1 ^ l)) ^ m * (f (g₁.val.2 ^ k * g₂.val.2 ^ l)) ^ n =
        f ((g₁.val.1 ^ m * g₁.val.2 ^ n) ^ k * (g₂.val.1 ^ m * g₂.val.2 ^ n) ^ l) := by
      simp only [map_mul, map_zpow, mul_zpow]
      rw [← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
        ← zpow_mul, ← zpow_mul, mul_comm k m, mul_comm l m, mul_comm k n, mul_comm l n]
      ac_rfl
    rw [hcomm, h1, h2, one_zpow, one_zpow, mul_one, map_one]

/-! ### Section 2: Elementary summation-by-parts and real-variable Dirichlet series bounds -/

lemma sum_Ico_sub_succ (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (f (n + 1) - f n) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [Finset.sum_Ico_succ_top hak, ih]
    ring

lemma exists_Ioo_of_eventually_nhdsGT {P : ℝ → Prop} (h : ∀ᶠ s in 𝓝[>] (1 : ℝ), P s) :
    ∃ δ > 0, ∀ s ∈ Set.Ioo (1 : ℝ) (1 + δ), P s := by
  have hmem : {s : ℝ | P s} ∈ 𝓝[>] (1 : ℝ) := h
  rw [Metric.mem_nhdsWithin_iff] at hmem
  rcases hmem with ⟨δ, hδ, hsub⟩
  refine ⟨δ, hδ, ?_⟩
  intro s hs
  apply hsub
  refine ⟨?_, hs.1⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith [hs.1])]
  linarith [hs.2]

lemma sum_Ico_mul_sub_succ (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (n : ℝ) * (f n - f (n + 1)) =
      (a : ℝ) * f a - (b : ℝ) * f b + ∑ n ∈ Finset.Ico a b, f (n + 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [Finset.sum_Ico_succ_top hak, Finset.sum_Ico_succ_top hak, ih]
    push_cast
    ring

lemma abel_sum_Ico_lt (A : ℕ → ℝ) (f : ℕ → ℝ) (a b : ℕ) (hab : a < b) :
    ∑ n ∈ Finset.Ico a b, (A (n + 1) - A n) * f (n + 1) =
      A b * f b - A a * f (a + 1) +
        ∑ n ∈ Finset.Ico (a + 1) b, A n * (f n - f (n + 1)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp
    ring
  | succ k hak ih =>
    have hle' : a + 1 ≤ k := hak
    rw [Finset.sum_Ico_succ_top (Nat.le_of_lt hak), Finset.sum_Ico_succ_top hle', ih]
    ring

lemma rpow_sum_lower_bound {s : ℝ} (hs : 1 < s) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    ((a : ℝ) ^ (1 - s) - ((b : ℝ) + 1) ^ (1 - s)) / (s - 1) ≤
      ∑ n ∈ Finset.Ico a (b + 1), ((n : ℝ) ^ s)⁻¹ := by
  have hs1 : 0 < s - 1 := sub_pos.mpr hs
  let F : ℝ → ℝ := fun t => -(t ^ (1 - s)) / (s - 1)
  have hstep : ∀ n ∈ Finset.Ico a (b + 1), F ((n : ℝ) + 1) - F (n : ℝ) ≤ ((n : ℝ) ^ s)⁻¹ := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans ha (Finset.mem_Ico.mp hn).1
    have hlt : (n : ℝ) < (n : ℝ) + 1 := by linarith
    have hderiv : ∀ x ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1), HasDerivAt F ((x ^ s)⁻¹) x := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le (by linarith) hx.1
      have h1 : HasDerivAt (fun t : ℝ => t ^ (1 - s)) ((1 - s) * x ^ ((1 - s) - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hxpos.ne')
      have h2 : HasDerivAt F (-((1 - s) * x ^ ((1 - s) - 1)) / (s - 1)) x := by
        exact (h1.neg).div_const (s - 1)
      convert h2 using 1
      have hsub : (1 - s) - 1 = -s := by ring
      rw [hsub, Real.rpow_neg hxpos.le]
      field_simp [hs1.ne']
      ring
    have hcont : ContinuousOn F (Set.Icc (n : ℝ) ((n : ℝ) + 1)) := fun x hx =>
      (hderiv x hx).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope F (fun x => (x ^ s)⁻¹) hlt hcont
      (fun x hx => hderiv x (Set.Ioo_subset_Icc_self hx))
    have hdiff : F ((n : ℝ) + 1) - F (n : ℝ) = (ξ ^ s)⁻¹ := by
      rw [show ((n : ℝ) + 1) - (n : ℝ) = 1 by ring, div_one] at hslope
      exact hslope.symm
    rw [hdiff]
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    have hpow_le : (n : ℝ) ^ s ≤ ξ ^ s := Real.rpow_le_rpow hnpos.le hξ.1.le (by linarith)
    exact inv_anti₀ (Real.rpow_pos_of_pos hnpos s) hpow_le
  have hsum : ∑ n ∈ Finset.Ico a (b + 1), (F ((n : ℝ) + 1) - F (n : ℝ)) ≤
      ∑ n ∈ Finset.Ico a (b + 1), ((n : ℝ) ^ s)⁻¹ :=
    Finset.sum_le_sum hstep
  have htele : ∑ n ∈ Finset.Ico a (b + 1), (F ((n : ℝ) + 1) - F (n : ℝ)) =
      F ((b : ℝ) + 1) - F (a : ℝ) := by
    have hcast : ∀ n : ℕ, F ((n : ℝ) + 1) - F (n : ℝ) = F ((n + 1 : ℕ) : ℝ) - F (n : ℝ) := by
      intro n; push_cast; rfl
    simp_rw [hcast]
    rw [sum_Ico_sub_succ (fun n => F (n : ℝ)) a (b + 1) (Nat.le_succ_of_le hab)]
    push_cast; rfl
  rw [htele] at hsum
  have hF : F ((b : ℝ) + 1) - F (a : ℝ) =
      ((a : ℝ) ^ (1 - s) - ((b : ℝ) + 1) ^ (1 - s)) / (s - 1) := by
    simp only [F]
    ring
  rwa [hF] at hsum

lemma log_rpow_anti {s : ℝ} (hs : 1 < s) {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    Real.log y * (y ^ s)⁻¹ ≤ Real.log x * (x ^ s)⁻¹ := by
  let g : ℝ → ℝ := fun t => Real.log t * t ^ (-s)
  have hderiv : ∀ t ∈ Set.Ici (3 : ℝ), HasDerivAt g ((1 - s * Real.log t) * t ^ (-s - 1)) t := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht
    have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log htpos.ne'
    have hpow : HasDerivAt (fun u : ℝ => u ^ (-s)) ((-s) * t ^ (-s - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl htpos.ne')
    refine (hlog.mul hpow).congr_deriv ?_
    have h1 : t⁻¹ * t ^ (-s) = t ^ (-s - 1) := by
      rw [← Real.rpow_neg_one t, ← Real.rpow_add htpos]
      congr 1; ring
    calc t⁻¹ * t ^ (-s) + Real.log t * (-s * t ^ (-s - 1))
        = t ^ (-s - 1) + Real.log t * (-s * t ^ (-s - 1)) := by rw [h1]
      _ = (1 - s * Real.log t) * t ^ (-s - 1) := by ring
  have hanti : AntitoneOn g (Set.Ici (3 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 3)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht3 : (3 : ℝ) ≤ t := interior_subset ht
      have htpos : 0 < t := by linarith
      rw [(hderiv t ht3).deriv]
      have hlog1 : (1 : ℝ) ≤ Real.log t := by
        have he3 : Real.exp 1 ≤ t := le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) ht3
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he3
      have hneg : 1 - s * Real.log t ≤ 0 := by nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg hneg (Real.rpow_nonneg htpos.le _)
  have hres := hanti hx (le_trans hx hxy) hxy
  have hxpos : 0 < x := by linarith
  have hypos : 0 < y := by linarith
  simpa [g, Real.rpow_neg hxpos.le, Real.rpow_neg hypos.le] using hres

lemma log_rpow_sum_upper_bound {s : ℝ} (hs : 1 < s) (a b : ℕ) (ha : 4 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a (b + 1), Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ ≤ 1 / (s - 1) ^ 2 := by
  have hs1 : 0 < s - 1 := sub_pos.mpr hs
  let G : ℝ → ℝ := fun t => -(((s - 1) * Real.log t + 1) / (s - 1) ^ 2) * t ^ (1 - s)
  have hGderiv : ∀ t : ℝ, 1 ≤ t → HasDerivAt G (Real.log t * (t ^ s)⁻¹) t := by
    intro t ht
    have htpos : 0 < t := by linarith
    have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log htpos.ne'
    have hnum : HasDerivAt (fun u : ℝ => -(((s - 1) * Real.log u + 1) / (s - 1) ^ 2))
        (-(((s - 1) * t⁻¹) / (s - 1) ^ 2)) t := by
      exact (((hlog.const_mul (s - 1)).add_const 1).div_const ((s - 1) ^ 2)).neg
    have hpow : HasDerivAt (fun u : ℝ => u ^ (1 - s)) ((1 - s) * t ^ ((1 - s) - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl htpos.ne')
    refine (hnum.mul hpow).congr_deriv ?_
    have h1 : t⁻¹ * t ^ (1 - s) = (t ^ s)⁻¹ := by
      rw [← Real.rpow_neg_one t, ← Real.rpow_add htpos, ← Real.rpow_neg htpos.le]
      congr 1; ring
    have h2 : t ^ ((1 - s) - 1) = (t ^ s)⁻¹ := by
      rw [show (1 - s) - 1 = -s by ring, Real.rpow_neg htpos.le]
    rw [h2]
    have h3 : -((s - 1) * t⁻¹ / (s - 1) ^ 2) * t ^ (1 - s) = -(1 / (s - 1)) * (t ^ s)⁻¹ := by
      rw [← h1]
      field_simp [hs1.ne']
    rw [h3]
    field_simp [hs1.ne']
    ring
  have hstep : ∀ n ∈ Finset.Ico a (b + 1),
      Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ ≤ G (n : ℝ) - G ((n : ℝ) - 1) := by
    intro n hn
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans ha (Finset.mem_Ico.mp hn).1
    have hlt : (n : ℝ) - 1 < (n : ℝ) := by linarith
    have hcont : ContinuousOn G (Set.Icc ((n : ℝ) - 1) (n : ℝ)) := fun x hx =>
      (hGderiv x (by linarith [hx.1])).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope G (fun x => Real.log x * (x ^ s)⁻¹) hlt
      hcont (fun x hx => hGderiv x (by linarith [hx.1]))
    have hdiff : G (n : ℝ) - G ((n : ℝ) - 1) = Real.log ξ * (ξ ^ s)⁻¹ := by
      rw [show (n : ℝ) - ((n : ℝ) - 1) = 1 by ring, div_one] at hslope
      exact hslope.symm
    rw [hdiff]
    exact log_rpow_anti hs (by linarith [hξ.1]) hξ.2.le
  have hsum : ∑ n ∈ Finset.Ico a (b + 1), Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ ≤
      ∑ n ∈ Finset.Ico a (b + 1), (G (n : ℝ) - G ((n : ℝ) - 1)) :=
    Finset.sum_le_sum hstep
  have htele : ∑ n ∈ Finset.Ico a (b + 1), (G (n : ℝ) - G ((n : ℝ) - 1)) =
      G (b : ℝ) - G ((a - 1 : ℕ) : ℝ) := by
    have hshift : ∑ n ∈ Finset.Ico a (b + 1), (G (n : ℝ) - G ((n : ℝ) - 1)) =
        ∑ k ∈ Finset.Ico (a - 1) b, (G ((k + 1 : ℕ) : ℝ) - G (k : ℝ)) := by
      apply Finset.sum_bij (fun n _ => n - 1)
      · intro n hn
        simp only [Finset.mem_Ico] at hn ⊢
        omega
      · intro n1 hn1 n2 hn2 heq
        simp only [Finset.mem_Ico] at hn1 hn2
        omega
      · intro k hk
        refine ⟨k + 1, ?_, by omega⟩
        simp only [Finset.mem_Ico] at hk ⊢
        omega
      · intro n hn
        simp only [Finset.mem_Ico] at hn
        have hn1 : 1 ≤ n := by omega
        have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub hn1
        have hadd : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by
          rw [Nat.sub_add_cancel hn1]
        rw [hsub, hadd]
    rw [hshift, sum_Ico_sub_succ (fun k => G (k : ℝ)) (a - 1) b (by omega)]
  have hGb_nonpos : G (b : ℝ) ≤ 0 := by
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_trans (by omega : 1 ≤ a) hab
    have hlog : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg hb1
    have hpos1 : 0 ≤ ((s - 1) * Real.log (b : ℝ) + 1) / (s - 1) ^ 2 := by positivity
    have hpos2 : 0 ≤ (b : ℝ) ^ (1 - s) := Real.rpow_nonneg (by linarith) _
    simp only [G]
    nlinarith
  have hGa_ge : G 1 ≤ G ((a - 1 : ℕ) : ℝ) := by
    have hmono : MonotoneOn G (Set.Ici (1 : ℝ)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
      · exact fun t ht => (hGderiv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hGderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht1 : (1 : ℝ) ≤ t := interior_subset ht
        rw [(hGderiv t ht1).deriv]
        exact mul_nonneg (Real.log_nonneg ht1) (inv_nonneg.mpr (Real.rpow_nonneg (by linarith) _))
    have ha1 : (1 : ℝ) ≤ ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ a - 1)
    exact hmono (Set.mem_Ici.mpr (le_refl 1)) (Set.mem_Ici.mpr ha1) ha1
  have hG1 : -G 1 = 1 / (s - 1) ^ 2 := by
    simp [G]
  linarith

lemma log_rpow_summable {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹) := by
  have hnonneg : ∀ n : ℕ, 0 ≤ Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      exact mul_nonneg (Real.log_nonneg hn1) (inv_nonneg.mpr (Real.rpow_nonneg (by linarith) _))
  refine summable_of_sum_range_le hnonneg
    (c := (∑ n ∈ Finset.range 4, Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹) + 1 / (s - 1) ^ 2) ?_
  intro N
  rcases le_or_gt N 4 with hN | hN
  · have hsub : ∑ n ∈ Finset.range N, Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ ≤
        ∑ n ∈ Finset.range 4, Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) (fun i _ _ => hnonneg i)
    have hpos : 0 ≤ 1 / (s - 1) ^ 2 := by positivity
    linarith
  · have hsplit : Finset.range N = Finset.range 4 ∪ Finset.Ico 4 N := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr (by intro x hx1 hx2; simp at hx1 hx2; omega))]
    have hN' : N = (N - 1) + 1 := by omega
    rw [hN']
    have hle := log_rpow_sum_upper_bound hs 4 (N - 1) (le_refl 4) (by omega)
    linarith

lemma prime_indicator_log_rpow_summable (S : Set ℕ) {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => if n.Prime ∧ n ∈ S then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (log_rpow_summable hs)
  · split_ifs with h
    · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.1.one_le
      exact mul_nonneg (Real.log_nonneg h1) (inv_nonneg.mpr (Real.rpow_nonneg (by linarith) _))
    · exact le_refl 0
  · split_ifs with h
    · exact le_refl _
    · rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        exact mul_nonneg (Real.log_nonneg h1) (inv_nonneg.mpr (Real.rpow_nonneg (by linarith) _))

/-! ### Section 3: Lower bound from HasPositivePrimeDensity via Chebyshev.pi_ge -/

lemma positive_density_dirichlet_lower_bound {S : Set ℕ} (hS : HasPositivePrimeDensity S) :
    ∃ c > 0, ∃ δ > 0, ∀ s ∈ Set.Ioo (1 : ℝ) (1 + δ),
      c ≤ (s - 1) * ∑' n : ℕ, if n.Prime ∧ n ∈ S then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0 := by
  rcases hS with ⟨d, hd, hlim⟩
  let piS : ℕ → ℕ := fun n => ((Finset.range (n + 1)).filter (fun p => p.Prime ∧ p ∈ S)).card
  have hpiS_ge : ∃ N₁ : ℕ, 8 ≤ N₁ ∧ ∀ n ≥ N₁,
      (d * Real.log 2 / 4) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (piS n : ℝ) := by
    have h1 : ∀ᶠ N in atTop, d / 2 ≤ (piS (N + 2) : ℝ) / (Nat.primeCounting (N + 2) : ℝ) := by
      have := hlim.eventually (Ici_mem_nhds (by linarith : d / 2 < d))
      filter_upwards [this] with N hN
      simpa [piS, Nat.add_assoc] using hN
    rcases Filter.eventually_atTop.mp h1 with ⟨M₁, hM₁⟩
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_small : ∀ᶠ n : ℕ in atTop,
        Real.log ((n : ℝ) + 1) ≤ (Real.log 2 / 2) * (n : ℝ) := by
      have htend : Tendsto (fun x : ℝ => Real.log (x + 1) / x) atTop (nhds 0) := by
        have h1' : Tendsto (fun x : ℝ => Real.log (x + 1) / (x + 1)) atTop (nhds 0) := by
          have h0 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
            (tendsto_atTop_add_const_right atTop 1 tendsto_id)
          simpa [Function.comp_def] using h0
        have h2' : Tendsto (fun x : ℝ => (x + 1) / x) atTop (nhds 1) := by
          have : ∀ᶠ x : ℝ in atTop, (x + 1) / x = 1 + 1 / x := by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
            field_simp [hx.ne']
          rw [tendsto_congr' this]
          have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
              (tendsto_id : Tendsto id atTop (atTop : Filter ℝ)))
          simpa using hadd
        have hmul := h1'.mul h2'
        rw [zero_mul] at hmul
        refine hmul.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        have hx1 : x + 1 ≠ 0 := by linarith
        field_simp [hx.ne', hx1]
      have hev := (htend.comp tendsto_natCast_atTop_atTop).eventually
        (Iic_mem_nhds (by positivity : (0 : ℝ) < Real.log 2 / 2))
      filter_upwards [hev, eventually_ge_atTop 1] with n hn hnpos
      have hnposR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
      exact (div_le_iff₀ hnposR).mp hn
    rcases Filter.eventually_atTop.mp hlog_small with ⟨M₂, hM₂⟩
    refine ⟨max (max (M₁ + 2) M₂) 8, le_max_right _ _, ?_⟩
    intro n hn
    have hnM1 : M₁ ≤ n - 2 := by omega
    have hnM2 : M₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn8 : 8 ≤ n := le_trans (le_max_right _ _) hn
    have hratio := hM₁ (n - 2) hnM1
    rw [Nat.sub_add_cancel (by omega : 2 ≤ n)] at hratio
    have hpc_pos : (0 : ℝ) < (Nat.primeCounting n : ℝ) := by
      have h2 : 2 ≤ n := by omega
      have hpc1 : 1 ≤ Nat.primeCounting n := by
        have h2mem : 2 ∈ (Finset.range (n + 1)).filter Nat.Prime := by
          simp [Nat.prime_two]; omega
        have hcard : 1 ≤ ((Finset.range (n + 1)).filter Nat.Prime).card :=
          Finset.one_le_card.mpr ⟨2, h2mem⟩
        have hpc_eq : Nat.primeCounting n = ((Finset.range (n + 1)).filter Nat.Prime).card := by
          rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
        omega
      exact_mod_cast hpc1
    have hpiS_ge_pc : (d / 2) * (Nat.primeCounting n : ℝ) ≤ (piS n : ℝ) :=
      (le_div_iff₀ hpc_pos).mp hratio
    have hcheb := Chebyshev.pi_ge n
    have hlog_le := hM₂ n hnM2
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hpc_ge : (Real.log 2 / 2) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (Nat.primeCounting n : ℝ) := by
      calc (Real.log 2 / 2) * ((n : ℝ) / Real.log (n : ℝ))
          = ((n : ℝ) * Real.log 2 - (Real.log 2 / 2) * (n : ℝ)) / Real.log (n : ℝ) := by ring
        _ ≤ ((n : ℝ) * Real.log 2 - Real.log ((n : ℝ) + 1)) / Real.log (n : ℝ) := by
            apply div_le_div_of_nonneg_right _ hlogn_pos.le
            linarith
        _ ≤ (Nat.primeCounting n : ℝ) := hcheb
    calc (d * Real.log 2 / 4) * ((n : ℝ) / Real.log (n : ℝ))
        = (d / 2) * ((Real.log 2 / 2) * ((n : ℝ) / Real.log (n : ℝ))) := by ring
      _ ≤ (d / 2) * (Nat.primeCounting n : ℝ) := mul_le_mul_of_nonneg_left hpc_ge (by linarith)
      _ ≤ (piS n : ℝ) := hpiS_ge_pc
  rcases hpiS_ge with ⟨N₁, hN1_8, hpiS_ge⟩
  set c₀ : ℝ := d * Real.log 2 / 4
  have hc0_pos : 0 < c₀ := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  let w : ℕ → ℝ → ℝ := fun n s =>
    if n.Prime ∧ n ∈ S then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0
  have htsum_ge : ∀ s : ℝ, 1 < s →
      -(piS (N₁ - 1) : ℝ) * (Real.log (N₁ : ℝ) * ((N₁ : ℝ) ^ s)⁻¹) +
        (c₀ / 4) * (((N₁ + 1 : ℕ) : ℝ) ^ (1 - s) / (s - 1)) ≤ ∑' n : ℕ, w n s := by
    intro s hs
    let f : ℕ → ℝ := fun n => Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹
    have hdiff_ge : ∀ n : ℕ, 8 ≤ n →
        (1 / 2 : ℝ) * Real.log (n : ℝ) * (((n : ℝ) + 1) ^ (s + 1))⁻¹ ≤ f n - f (n + 1) := by
      intro n hn8
      let g : ℝ → ℝ := fun t => Real.log t * t ^ (-s)
      have hderiv : ∀ t ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1),
          HasDerivAt g ((1 - s * Real.log t) * t ^ (-s - 1)) t := by
        intro t ht
        have htpos : 0 < t := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < n)) ht.1
        have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log htpos.ne'
        have hpow : HasDerivAt (fun u : ℝ => u ^ (-s)) ((-s) * t ^ (-s - 1)) t :=
          Real.hasDerivAt_rpow_const (Or.inl htpos.ne')
        refine (hlog.mul hpow).congr_deriv ?_
        have h1 : t⁻¹ * t ^ (-s) = t ^ (-s - 1) := by
          rw [← Real.rpow_neg_one t, ← Real.rpow_add htpos]
          congr 1; ring
        calc t⁻¹ * t ^ (-s) + Real.log t * (-s * t ^ (-s - 1))
            = t ^ (-s - 1) + Real.log t * (-s * t ^ (-s - 1)) := by rw [h1]
          _ = (1 - s * Real.log t) * t ^ (-s - 1) := by ring
      have hlt : (n : ℝ) < (n : ℝ) + 1 := by linarith
      have hcont : ContinuousOn g (Set.Icc (n : ℝ) ((n : ℝ) + 1)) := fun t ht =>
        (hderiv t ht).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g
        (fun t => (1 - s * Real.log t) * t ^ (-s - 1)) hlt hcont
        (fun t ht => hderiv t (Set.Ioo_subset_Icc_self ht))
      have hfn : f n - f (n + 1) = (s * Real.log ξ - 1) * (ξ ^ (s + 1))⁻¹ := by
        have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hn1pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
        have hξpos : 0 < ξ := lt_trans hnpos hξ.1
        rw [show ((n : ℝ) + 1) - (n : ℝ) = 1 by ring, div_one] at hslope
        have hfg : f n - f (n + 1) = -(g ((n : ℝ) + 1) - g (n : ℝ)) := by
          simp only [f, g, Nat.cast_add, Nat.cast_one, Real.rpow_neg hnpos.le,
            Real.rpow_neg hn1pos.le]
          ring
        rw [hfg, ← hslope, show -s - 1 = -(s + 1) by ring, Real.rpow_neg hξpos.le]
        ring
      rw [hfn]
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hξpos : 0 < ξ := lt_trans hnpos hξ.1
      have hlogn_gt2 : (2 : ℝ) < Real.log (n : ℝ) := by
        have he2 : Real.exp 2 < (n : ℝ) := by
          have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          have hn8R : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
          nlinarith [Real.exp_pos 1]
        simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) he2
      have hlogξ_ge : Real.log (n : ℝ) ≤ Real.log ξ := Real.log_le_log hnpos hξ.1.le
      have hlin : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ s * Real.log ξ - 1 := by nlinarith
      have hpow_le : (((n : ℝ) + 1) ^ (s + 1))⁻¹ ≤ (ξ ^ (s + 1))⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos hξpos _)
          (Real.rpow_le_rpow hξpos.le hξ.2.le (by linarith))
      exact mul_le_mul hlin hpow_le (by positivity) (by linarith)
    have hpartial : ∀ M : ℕ, N₁ + 1 ≤ M →
        -(piS (N₁ - 1) : ℝ) * f N₁ +
          (c₀ / 4) * ((((N₁ + 1 : ℕ) : ℝ) ^ (1 - s) - ((M : ℝ) + 1) ^ (1 - s)) / (s - 1)) ≤
          ∑' n : ℕ, w n s := by
      intro M hM
      have hpiS_step : ∀ n : ℕ, (piS (n + 1) : ℝ) - (piS n : ℝ) =
          if (n + 1).Prime ∧ (n + 1) ∈ S then 1 else 0 := by
        intro n
        have hfilt : (Finset.range (n + 2)).filter (fun p => p.Prime ∧ p ∈ S) =
            if (n + 1).Prime ∧ (n + 1) ∈ S then
              insert (n + 1) ((Finset.range (n + 1)).filter (fun p => p.Prime ∧ p ∈ S))
            else (Finset.range (n + 1)).filter (fun p => p.Prime ∧ p ∈ S) := by
          rw [Finset.range_add_one, Finset.filter_insert]
        have hnotmem : n + 1 ∉ (Finset.range (n + 1)).filter (fun p => p.Prime ∧ p ∈ S) := by
          simp
        simp only [piS, Nat.add_assoc, hfilt]
        split_ifs with h
        · rw [Finset.card_insert_of_notMem hnotmem]; push_cast; ring
        · ring
      have hsum_eq : ∑ n ∈ Finset.Ico (N₁ - 1) M, ((piS (n + 1) : ℝ) - (piS n : ℝ)) * f (n + 1) =
          ∑ n ∈ Finset.Ico (N₁ - 1) M, w (n + 1) s := by
        apply Finset.sum_congr rfl
        intro n _
        rw [hpiS_step n]
        simp only [w, f]
        split_ifs <;> ring
      have hsum_le_tsum : ∑ n ∈ Finset.Ico (N₁ - 1) M, w (n + 1) s ≤ ∑' n : ℕ, w n s := by
        have hbij : ∑ n ∈ Finset.Ico (N₁ - 1) M, w (n + 1) s =
            ∑ k ∈ Finset.Ico N₁ (M + 1), w k s := by
          apply Finset.sum_bij (fun n _ => n + 1)
          · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
          · intro _ _ _ _ h; omega
          · intro k hk
            simp only [Finset.mem_Ico] at hk
            refine ⟨k - 1, ?_, by omega⟩
            simp only [Finset.mem_Ico]; omega
          · intro _ _; rfl
        rw [hbij]
        exact (prime_indicator_log_rpow_summable S hs).sum_le_tsum _ (fun n _ => by
          simp only [w]
          split_ifs with h
          · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.1.one_le
            exact mul_nonneg (Real.log_nonneg h1) (inv_nonneg.mpr (Real.rpow_nonneg (by linarith) _))
          · exact le_refl 0)
      have habel := abel_sum_Ico_lt (fun n => (piS n : ℝ)) f (N₁ - 1) M (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ N₁)] at habel
      rw [hsum_eq] at habel
      have hterm_ge : ∀ n ∈ Finset.Ico N₁ M,
          (c₀ / 4) * (((n + 1 : ℕ) : ℝ) ^ s)⁻¹ ≤ (piS n : ℝ) * (f n - f (n + 1)) := by
        intro n hn
        have hn1 : N₁ ≤ n := (Finset.mem_Ico.mp hn).1
        have hn8 : 8 ≤ n := le_trans hN1_8 hn1
        have hpi := hpiS_ge n hn1
        have hdf := hdiff_ge n hn8
        have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        have hmul := mul_le_mul hpi hdf (by positivity) (by positivity)
        have hcancel : c₀ * ((n : ℝ) / Real.log (n : ℝ)) *
            ((1 / 2 : ℝ) * Real.log (n : ℝ) * (((n : ℝ) + 1) ^ (s + 1))⁻¹) =
            (c₀ / 2) * ((n : ℝ) / ((n : ℝ) + 1)) * (((n : ℝ) + 1) ^ s)⁻¹ := by
          have hn1pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          rw [Real.rpow_add hn1pos, Real.rpow_one, mul_inv]
          field_simp [hlogn_pos.ne', hn1pos.ne']
        have hhalf : (1 / 2 : ℝ) ≤ (n : ℝ) / ((n : ℝ) + 1) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          linarith
        have hstep2 : (c₀ / 4) * (((n + 1 : ℕ) : ℝ) ^ s)⁻¹ ≤
            (c₀ / 2) * ((n : ℝ) / ((n : ℝ) + 1)) * (((n : ℝ) + 1) ^ s)⁻¹ := by
          push_cast
          have hpos : 0 ≤ (((n : ℝ) + 1) ^ s)⁻¹ := by positivity
          have hcoef : c₀ / 4 ≤ (c₀ / 2) * ((n : ℝ) / ((n : ℝ) + 1)) := by nlinarith
          exact mul_le_mul_of_nonneg_right hcoef hpos
        linarith
      have hsum_mid : (c₀ / 4) * ∑ n ∈ Finset.Ico (N₁ + 1) (M + 1), ((n : ℝ) ^ s)⁻¹ ≤
          ∑ n ∈ Finset.Ico N₁ M, (piS n : ℝ) * (f n - f (n + 1)) := by
        have hshift : ∑ n ∈ Finset.Ico (N₁ + 1) (M + 1), ((n : ℝ) ^ s)⁻¹ =
            ∑ n ∈ Finset.Ico N₁ M, (((n + 1 : ℕ) : ℝ) ^ s)⁻¹ := by
          apply Finset.sum_bij (fun n _ => n - 1)
          · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
          · intro n1 hn1 n2 hn2 h; simp only [Finset.mem_Ico] at hn1 hn2; omega
          · intro k hk; refine ⟨k + 1, ?_, by omega⟩
            simp only [Finset.mem_Ico] at hk ⊢; omega
          · intro n hn; simp only [Finset.mem_Ico] at hn
            rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
        rw [hshift, Finset.mul_sum]
        exact Finset.sum_le_sum hterm_ge
      have hrpow := rpow_sum_lower_bound hs (N₁ + 1) M (by omega) hM
      have hpiM_nonneg : 0 ≤ (piS M : ℝ) * f M := by
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
        exact mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (Real.log_nonneg hM1) (inv_nonneg.mpr (Real.rpow_nonneg (by linarith) _)))
      nlinarith
    have hlimM : Tendsto (fun M : ℕ =>
        -(piS (N₁ - 1) : ℝ) * f N₁ +
          (c₀ / 4) * ((((N₁ + 1 : ℕ) : ℝ) ^ (1 - s) - ((M : ℝ) + 1) ^ (1 - s)) / (s - 1)))
        atTop
        (nhds (-(piS (N₁ - 1) : ℝ) * f N₁ +
          (c₀ / 4) * (((N₁ + 1 : ℕ) : ℝ) ^ (1 - s) / (s - 1)))) := by
      have hM0 : Tendsto (fun M : ℕ => ((M : ℝ) + 1) ^ (1 - s)) atTop (nhds 0) := by
        have h0 := (tendsto_rpow_neg_atTop (by linarith : 0 < -(1 - s))).comp
          ((tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).comp tendsto_natCast_atTop_atTop)
        simpa [Function.comp_def, neg_neg] using h0
      have hcomb := (((tendsto_const_nhds (x := ((N₁ + 1 : ℕ) : ℝ) ^ (1 - s))).sub hM0).div_const
        (s - 1)).const_mul (c₀ / 4) |>.const_add (-(piS (N₁ - 1) : ℝ) * f N₁)
      simpa using hcomb
    exact le_of_tendsto hlimM (Filter.eventually_atTop.mpr ⟨N₁ + 1, hpartial⟩)
  have hlim_lhs : Tendsto (fun s : ℝ =>
      (s - 1) * (-(piS (N₁ - 1) : ℝ) * (Real.log (N₁ : ℝ) * ((N₁ : ℝ) ^ s)⁻¹)) +
        (c₀ / 4) * ((N₁ + 1 : ℕ) : ℝ) ^ (1 - s))
      (𝓝[>] 1) (nhds (c₀ / 4)) := by
    have hN1pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (by omega : 0 < N₁)
    have hN11pos : (0 : ℝ) < ((N₁ + 1 : ℕ) : ℝ) := by positivity
    have h1 : Tendsto (fun s : ℝ =>
        (s - 1) * (-(piS (N₁ - 1) : ℝ) * (Real.log (N₁ : ℝ) * ((N₁ : ℝ) ^ s)⁻¹)))
        (𝓝[>] 1) (nhds 0) := by
      have hc : ContinuousAt (fun s : ℝ =>
          (s - 1) * (-(piS (N₁ - 1) : ℝ) * (Real.log (N₁ : ℝ) * ((N₁ : ℝ) ^ s)⁻¹))) 1 := by
        fun_prop (disch := positivity)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun s : ℝ => (c₀ / 4) * ((N₁ + 1 : ℕ) : ℝ) ^ (1 - s))
        (𝓝[>] 1) (nhds (c₀ / 4)) := by
      have hc : ContinuousAt (fun s : ℝ => (c₀ / 4) * ((N₁ + 1 : ℕ) : ℝ) ^ (1 - s)) 1 := by
        fun_prop (disch := positivity)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa using h1.add h2
  have hev := hlim_lhs.eventually (Ici_mem_nhds (by linarith : c₀ / 8 < c₀ / 4))
  obtain ⟨δ, hδ, hδ_prop⟩ := exists_Ioo_of_eventually_nhdsGT hev
  refine ⟨c₀ / 8, by linarith, δ, hδ, ?_⟩
  intro s hs
  have hs1 : 1 < s := hs.1
  have hval := hδ_prop s hs
  have hts := htsum_ge s hs1
  have hmul := mul_le_mul_of_nonneg_left hts (by linarith : 0 ≤ s - 1)
  have hsimpl : (s - 1) * (-(piS (N₁ - 1) : ℝ) * (Real.log (N₁ : ℝ) * ((N₁ : ℝ) ^ s)⁻¹) +
      c₀ / 4 * (((N₁ + 1 : ℕ) : ℝ) ^ (1 - s) / (s - 1))) =
      (s - 1) * (-(piS (N₁ - 1) : ℝ) * (Real.log (N₁ : ℝ) * ((N₁ : ℝ) ^ s)⁻¹)) +
        c₀ / 4 * ((N₁ + 1 : ℕ) : ℝ) ^ (1 - s) := by
    field_simp [(sub_pos.mpr hs1).ne']
  linarith

/-! ### Section 4: Upper bound on primes in residue classes via PrimesInAP -/

lemma residueClass_prime_dirichlet_upper_bound {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Set.Ioo (1 : ℝ) (1 + δ),
      (s - 1) * ∑' n : ℕ, (if n.Prime ∧ (n : ZMod q) = a then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
        ((q.totient : ℝ)⁻¹) + ε := by
  have hcont := ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux a
  have h1mem : (1 : ℂ) ∈ {s : ℂ | 1 ≤ s.re} := by simp
  have hlim_aux : Tendsto (fun s : ℝ =>
      ((s - 1 : ℝ) : ℂ) * ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux a (s : ℂ))
      (𝓝[>] (1 : ℝ)) (nhds 0) := by
    have hcomp : Tendsto (fun s : ℝ => ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux a (s : ℂ))
        (𝓝[>] (1 : ℝ)) (nhds (ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux a 1)) := by
      have hmaps : Set.MapsTo (fun s : ℝ => (s : ℂ)) (Set.Ioi (1 : ℝ)) {s : ℂ | 1 ≤ s.re} := by
        intro s hs
        show (1 : ℝ) ≤ (s : ℂ).re
        simpa using le_of_lt (Set.mem_Ioi.mp hs)
      have hct : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[{s : ℂ | 1 ≤ s.re}] 1) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall hmaps)
      exact (hcont 1 h1mem).tendsto.comp hct
    have hsub : Tendsto (fun s : ℝ => ((s - 1 : ℝ) : ℂ)) (𝓝[>] (1 : ℝ)) (nhds 0) := by
      have : ContinuousAt (fun s : ℝ => ((s - 1 : ℝ) : ℂ)) 1 := by fun_prop
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    simpa using hsub.mul hcomp
  have hlim_re : Tendsto (fun s : ℝ =>
      (((s - 1 : ℝ) : ℂ) * ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux a (s : ℂ)).re)
      (𝓝[>] (1 : ℝ)) (nhds 0) := by
    have h0 := (Complex.continuous_re.tendsto 0).comp hlim_aux
    simpa only [Function.comp_def, Complex.zero_re] using h0
  have hev := hlim_re.eventually (Iic_mem_nhds hε)
  obtain ⟨δ, hδ, hδ_prop⟩ := exists_Ioo_of_eventually_nhdsGT hev
  refine ⟨δ, hδ, ?_⟩
  intro s hs
  have hs1 : 1 < s := hs.1
  have haux_le : (((s - 1 : ℝ) : ℂ) *
      ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux a (s : ℂ)).re ≤ ε :=
    hδ_prop s hs
  have heq := ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux ha
    (show (1 : ℝ) < (s : ℂ).re by simpa using hs1)
  have hL_re : (s - 1) * (LSeries (fun n => (ArithmeticFunction.vonMangoldt.residueClass a n : ℂ)) (s : ℂ)).re =
      (q.totient : ℝ)⁻¹ +
        (((s - 1 : ℝ) : ℂ) * ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux a (s : ℂ)).re := by
    have h1 : (((s - 1 : ℝ) : ℂ) * ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux a (s : ℂ)) =
        ((s - 1 : ℝ) : ℂ) * LSeries (fun n => (ArithmeticFunction.vonMangoldt.residueClass a n : ℂ)) (s : ℂ) -
          ((q.totient : ℝ)⁻¹ : ℂ) := by
      rw [heq, mul_sub]
      congr 1
      have hne : ((s : ℂ) - 1) ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp at this; linarith
      have hcast : ((s - 1 : ℝ) : ℂ) = (s : ℂ) - 1 := by push_cast; rfl
      rw [hcast, mul_div_cancel₀ _ hne]
      push_cast; rfl
    have h2 := congrArg Complex.re h1
    rw [Complex.sub_re] at h2
    have hre_L : (((s - 1 : ℝ) : ℂ) *
        LSeries (fun n => (ArithmeticFunction.vonMangoldt.residueClass a n : ℂ)) (s : ℂ)).re =
        (s - 1) * (LSeries (fun n => (ArithmeticFunction.vonMangoldt.residueClass a n : ℂ)) (s : ℂ)).re := by
      simp [Complex.mul_re]
    have hre_inv : (((q.totient : ℝ) : ℂ)⁻¹).re = (q.totient : ℝ)⁻¹ := by
      rw [← Complex.ofReal_inv, Complex.ofReal_re]
    rw [hre_L, hre_inv] at h2
    linarith
  have hsum_le : ∑' n : ℕ, (if n.Prime ∧ (n : ZMod q) = a then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
      (LSeries (fun n => (ArithmeticFunction.vonMangoldt.residueClass a n : ℂ)) (s : ℂ)).re := by
    have hLsum : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt.residueClass a n : ℂ)) (s : ℂ) := by
      apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
      have hle := ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one a
      exact lt_of_le_of_lt hle (by exact_mod_cast hs1)
    have hre_tsum : (LSeries (fun n => (ArithmeticFunction.vonMangoldt.residueClass a n : ℂ)) (s : ℂ)).re =
        ∑' n : ℕ, (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt.residueClass a n : ℂ)) (s : ℂ) n).re := by
      rw [LSeries, Complex.re_tsum hLsum]
    rw [hre_tsum]
    have hre_summable : Summable (fun n : ℕ =>
        (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt.residueClass a n : ℂ)) (s : ℂ) n).re) :=
      Complex.reCLM.summable hLsum
    have hprime_sum : Summable (fun n : ℕ =>
        if n.Prime ∧ (n : ZMod q) = a then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) := by
      convert prime_indicator_log_rpow_summable {n : ℕ | (n : ZMod q) = a} hs1 using 1
      ext n; simp
    apply Summable.tsum_le_tsum _ hprime_sum hre_summable
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn0]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have hcpow : ((n : ℂ) ^ (s : ℂ)) = (((n : ℝ) ^ s : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn_pos.le]
      rw [hcpow, ← Complex.ofReal_div, Complex.ofReal_re, div_eq_mul_inv]
      split_ifs with h
      · have hmem : n ∈ {k : ℕ | (k : ZMod q) = a} := h.2
        change Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ ≤
          ({k : ℕ | (k : ZMod q) = a}.indicator (fun x => ArithmeticFunction.vonMangoldt x) n) * ((n : ℝ) ^ s)⁻¹
        rw [Set.indicator_of_mem hmem, ArithmeticFunction.vonMangoldt_apply_prime h.1]
      · exact mul_nonneg (ArithmeticFunction.vonMangoldt.residueClass_nonneg a n)
          (inv_nonneg.mpr (Real.rpow_nonneg hn_pos.le s))
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by linarith : 0 ≤ s - 1)
  linarith

/-! ### Section 5: Upper bound on completely splitting primes via NumberField.Ideal.tendsto_norm_le_div_atTop -/

lemma sum_Ico_a_rpow_ge (a : ℕ → ℕ) (ha0 : a 0 = 0)
    (c : ℝ) (hc : 0 ≤ c) (N₀ M : ℕ) (hN0 : 1 ≤ N₀) (hM : N₀ + 1 ≤ M)
    (hA_lo : ∀ n ≥ N₀, c * (n : ℝ) ≤ (∑ k ∈ Finset.range (n + 1), a k : ℕ))
    {s : ℝ} (hs : 1 < s) :
    c * (((N₀ : ℝ) ^ (1 - s) - ((M : ℝ) + 1) ^ (1 - s)) / (s - 1)) ≤
      ∑ n ∈ Finset.Ico 1 (M + 1), (a n : ℝ) * ((n : ℝ) ^ s)⁻¹ := by
  let A : ℕ → ℕ := fun N => ∑ k ∈ Finset.range (N + 1), a k
  have hstepA : ∀ n : ℕ, (A (n + 1) : ℝ) - (A n : ℝ) = (a (n + 1) : ℝ) := by
    intro n; simp only [A, Finset.sum_range_succ]; push_cast; ring
  have hsum_eq : ∑ n ∈ Finset.Ico 1 (M + 1), (a n : ℝ) * ((n : ℝ) ^ s)⁻¹ =
      ∑ n ∈ Finset.Ico 0 M, ((A (n + 1) : ℝ) - (A n : ℝ)) * (((n + 1 : ℕ) : ℝ) ^ s)⁻¹ := by
    apply Finset.sum_bij (fun n _ => n - 1)
    · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
    · intro n1 hn1 n2 hn2 h; simp only [Finset.mem_Ico] at hn1 hn2; omega
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      refine ⟨k + 1, ?_, by omega⟩
      simp only [Finset.mem_Ico]; omega
    · intro n hn; simp only [Finset.mem_Ico] at hn
      rw [hstepA, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  rw [hsum_eq, abel_sum_Ico_lt (fun n => (A n : ℝ)) (fun n => ((n : ℝ) ^ s)⁻¹) 0 M (by omega)]
  have hA0 : A 0 = 0 := by simp [A, ha0]
  rw [hA0, Nat.cast_zero, zero_mul, sub_zero]
  have hsub : ∑ n ∈ Finset.Ico N₀ M, (A n : ℝ) * (((n : ℝ) ^ s)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ s)⁻¹) ≤
      ∑ n ∈ Finset.Ico 1 M, (A n : ℝ) * (((n : ℝ) ^ s)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ s)⁻¹) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
    · intro n hn _
      have hnpos : (0 : ℝ) < (n : ℝ) := by simp at hn; exact_mod_cast (by omega : 0 < n)
      have hle : (((n + 1 : ℕ) : ℝ) ^ s)⁻¹ ≤ ((n : ℝ) ^ s)⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos hnpos s)
          (Real.rpow_le_rpow hnpos.le (by exact_mod_cast Nat.le_succ n) (by linarith))
      exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hle)
  have hlin_sub : c * ∑ n ∈ Finset.Ico N₀ M, (n : ℝ) * (((n : ℝ) ^ s)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ s)⁻¹) ≤
      ∑ n ∈ Finset.Ico N₀ M, (A n : ℝ) * (((n : ℝ) ^ s)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ s)⁻¹) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    have hnN0 : N₀ ≤ n := (Finset.mem_Ico.mp hn).1
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hle : (((n + 1 : ℕ) : ℝ) ^ s)⁻¹ ≤ ((n : ℝ) ^ s)⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos hnpos s)
        (Real.rpow_le_rpow hnpos.le (by exact_mod_cast Nat.le_succ n) (by linarith))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hA_lo n hnN0) (sub_nonneg.mpr hle)
  have hAM : c * (M : ℝ) * ((M : ℝ) ^ s)⁻¹ ≤ (A M : ℝ) * ((M : ℝ) ^ s)⁻¹ :=
    mul_le_mul_of_nonneg_right (hA_lo M (by omega))
      (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have htele := sum_Ico_mul_sub_succ (fun n => ((n : ℝ) ^ s)⁻¹) N₀ M (by omega)
  have hN0_ge : ∑ n ∈ Finset.Ico N₀ (M + 1), ((n : ℝ) ^ s)⁻¹ ≤
      (N₀ : ℝ) * ((N₀ : ℝ) ^ s)⁻¹ + ∑ n ∈ Finset.Ico N₀ M, (((n + 1 : ℕ) : ℝ) ^ s)⁻¹ := by
    have hsplit : ∑ n ∈ Finset.Ico N₀ (M + 1), ((n : ℝ) ^ s)⁻¹ =
        ((N₀ : ℝ) ^ s)⁻¹ + ∑ n ∈ Finset.Ico N₀ M, (((n + 1 : ℕ) : ℝ) ^ s)⁻¹ := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : N₀ < M + 1)]
      congr 1
      apply Finset.sum_bij (fun n _ => n - 1)
      · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
      · intro n1 hn1 n2 hn2 h; simp only [Finset.mem_Ico] at hn1 hn2; omega
      · intro k hk
        simp only [Finset.mem_Ico] at hk
        refine ⟨k + 1, ?_, by omega⟩
        simp only [Finset.mem_Ico]; omega
      · intro n hn; simp only [Finset.mem_Ico] at hn
        rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
    have hN0_1 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN0
    have hpos : 0 ≤ ((N₀ : ℝ) ^ s)⁻¹ := by positivity
    nlinarith
  have hrpow := rpow_sum_lower_bound hs N₀ M hN0 (by omega)
  have hc_mul := mul_le_mul_of_nonneg_left (le_trans hrpow hN0_ge) hc
  rw [htele] at hlin_sub
  linarith

lemma sum_Ico_a_log_rpow_le (a : ℕ → ℕ)
    (C : ℝ) (hC : 0 ≤ C) (N₀ B : ℕ) (hN0 : 4 ≤ N₀) (hB : N₀ + 1 ≤ B)
    (hA_hi : ∀ n ≥ N₀, ((∑ k ∈ Finset.range (n + 1), a k : ℕ) : ℝ) ≤ C * (n : ℝ))
    {s : ℝ} (hs : 1 < s) :
    ∑ n ∈ Finset.Ico 1 (B + 1), (a n : ℝ) * (Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹) ≤
      (∑ n ∈ Finset.range (N₀ + 1), (a n : ℝ) * Real.log (n : ℝ)) +
        C * ((N₀ + 1 : ℝ) * Real.log ((N₀ + 1 : ℕ) : ℝ) + 1 / (s - 1) ^ 2) := by
  let A : ℕ → ℕ := fun N => ∑ k ∈ Finset.range (N + 1), a k
  have hsplit : Finset.Ico 1 (B + 1) = Finset.Ico 1 (N₀ + 1) ∪ Finset.Ico (N₀ + 1) (B + 1) := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr (by intro x h1 h2; simp at h1 h2; omega))]
  have hpart1 : ∑ n ∈ Finset.Ico 1 (N₀ + 1), (a n : ℝ) * (Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹) ≤
      ∑ n ∈ Finset.range (N₀ + 1), (a n : ℝ) * Real.log (n : ℝ) := by
    have hsub : ∑ n ∈ Finset.Ico 1 (N₀ + 1), (a n : ℝ) * (Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹) ≤
        ∑ n ∈ Finset.Ico 1 (N₀ + 1), (a n : ℝ) * Real.log (n : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by simp at hn; exact_mod_cast (by omega : 1 ≤ n)
      have hpow_ge : (1 : ℝ) ≤ (n : ℝ) ^ s := Real.one_le_rpow hn1 (by linarith)
      have hinv_le : ((n : ℝ) ^ s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpow_ge
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
      have ha_nn : 0 ≤ (a n : ℝ) := Nat.cast_nonneg _
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hlog_nn hinv_le) ha_nn
    have hsub2 : ∑ n ∈ Finset.Ico 1 (N₀ + 1), (a n : ℝ) * Real.log (n : ℝ) ≤
        ∑ n ∈ Finset.range (N₀ + 1), (a n : ℝ) * Real.log (n : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn; simp only [Finset.mem_Ico, Finset.mem_range] at hn ⊢; omega
      · intro n _ _
        rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · exact mul_nonneg (Nat.cast_nonneg _)
            (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn0))
    exact le_trans hsub hsub2
  let f : ℕ → ℝ := fun n => Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹
  have hpart2 : ∑ n ∈ Finset.Ico (N₀ + 1) (B + 1), (a n : ℝ) * f n ≤
      C * ((N₀ + 1 : ℝ) * Real.log ((N₀ + 1 : ℕ) : ℝ) + 1 / (s - 1) ^ 2) := by
    have hstepA : ∀ n : ℕ, (A (n + 1) : ℝ) - (A n : ℝ) = (a (n + 1) : ℝ) := by
      intro n; simp only [A, Finset.sum_range_succ]; push_cast; ring
    have hsum_eq : ∑ n ∈ Finset.Ico (N₀ + 1) (B + 1), (a n : ℝ) * f n =
        ∑ n ∈ Finset.Ico N₀ B, ((A (n + 1) : ℝ) - (A n : ℝ)) * f (n + 1) := by
      apply Finset.sum_bij (fun n _ => n - 1)
      · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
      · intro n1 hn1 n2 hn2 h; simp only [Finset.mem_Ico] at hn1 hn2; omega
      · intro k hk
        simp only [Finset.mem_Ico] at hk
        refine ⟨k + 1, ?_, by omega⟩
        simp only [Finset.mem_Ico]; omega
      · intro n hn; simp only [Finset.mem_Ico] at hn
        rw [hstepA, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [hsum_eq, abel_sum_Ico_lt (fun n => (A n : ℝ)) f N₀ B (by omega)]
    have hAB : (A B : ℝ) * f B ≤ C * (B : ℝ) * f B := by
      apply mul_le_mul_of_nonneg_right (hA_hi B (by omega))
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 1 ≤ B)
      exact mul_nonneg (Real.log_nonneg hB1) (inv_nonneg.mpr (Real.rpow_nonneg (by linarith) _))
    have hAN0_nn : 0 ≤ (A N₀ : ℝ) * f (N₀ + 1) := by
      have h1 : (1 : ℝ) ≤ ((N₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N₀ + 1)
      exact mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (Real.log_nonneg h1) (inv_nonneg.mpr (Real.rpow_nonneg (by linarith) _)))
    have hmid : ∑ n ∈ Finset.Ico (N₀ + 1) B, (A n : ℝ) * (f n - f (n + 1)) ≤
        C * ∑ n ∈ Finset.Ico (N₀ + 1) B, (n : ℝ) * (f n - f (n + 1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro n hn
      have hnN0 : N₀ ≤ n := by simp at hn; omega
      have hanti : f (n + 1) ≤ f n := by
        have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
        simpa [f] using log_rpow_anti hs h3 (by exact_mod_cast Nat.le_succ n)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hA_hi n hnN0) (sub_nonneg.mpr hanti)
    have htele := sum_Ico_mul_sub_succ f (N₀ + 1) B hB
    have htail : ∑ n ∈ Finset.Ico (N₀ + 1) B, f (n + 1) ≤ 1 / (s - 1) ^ 2 := by
      rcases eq_or_lt_of_le hB with hEq | hLt
      · rw [hEq, Finset.Ico_self, Finset.sum_empty]; positivity
      · have hshift : ∑ n ∈ Finset.Ico (N₀ + 1) B, f (n + 1) =
            ∑ k ∈ Finset.Ico (N₀ + 2) (B + 1), f k := by
          apply Finset.sum_bij (fun n _ => n + 1)
          · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
          · intro _ _ _ _ h; omega
          · intro k hk
            simp only [Finset.mem_Ico] at hk
            refine ⟨k - 1, ?_, by omega⟩
            simp only [Finset.mem_Ico]; omega
          · intro _ _; rfl
        rw [hshift]
        exact log_rpow_sum_upper_bound hs (N₀ + 2) B (by omega) (by omega)
    have hfN0 : f (N₀ + 1) ≤ Real.log ((N₀ + 1 : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((N₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N₀ + 1)
      have hpow : (1 : ℝ) ≤ ((N₀ + 1 : ℕ) : ℝ) ^ s := Real.one_le_rpow h1 (by linarith)
      have hinv : (((N₀ + 1 : ℕ) : ℝ) ^ s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpow
      have hlog : 0 ≤ Real.log ((N₀ + 1 : ℕ) : ℝ) := Real.log_nonneg h1
      exact mul_le_of_le_one_right hlog hinv
    have hN01_nn : (0 : ℝ) ≤ (N₀ + 1 : ℝ) := by positivity
    have hN01_mul : (N₀ + 1 : ℝ) * f (N₀ + 1) ≤ (N₀ + 1 : ℝ) * Real.log ((N₀ + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hfN0 hN01_nn
    have hC_step : C * ((N₀ + 1 : ℝ) * f (N₀ + 1) + ∑ n ∈ Finset.Ico (N₀ + 1) B, f (n + 1)) ≤
        C * ((N₀ + 1 : ℝ) * Real.log ((N₀ + 1 : ℕ) : ℝ) + 1 / (s - 1) ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hN01_mul htail) hC
    have hcast : ((N₀ + 1 : ℕ) : ℝ) = (N₀ : ℝ) + 1 := by push_cast; rfl
    rw [htele, hcast] at hmid
    linarith
  linarith

lemma splitting_primes_dirichlet_upper_bound
    (L : Type) [Field L] [NumberField L]
    (S : Set ℕ)
    (hsplit : ∀ p ∈ S, p.Prime ∧
      ∃ f : Fin (Module.finrank ℚ L) ↪ Ideal (NumberField.RingOfIntegers L),
        ∀ i, (f i).IsPrime ∧ Ideal.absNorm (f i) = p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Set.Ioo (1 : ℝ) (1 + δ),
      (s - 1) * ∑' n : ℕ, (if n.Prime ∧ n ∈ S then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
        (Module.finrank ℚ L : ℝ)⁻¹ + ε := by
  let d : ℕ := Module.finrank ℚ L
  have hd_pos : 0 < d := Module.finrank_pos
  have hlim := NumberField.Ideal.tendsto_norm_le_div_atTop L
  set κ : ℝ :=
    2 ^ NumberField.InfinitePlace.nrRealPlaces L *
      (2 * Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces L *
      NumberField.Units.regulator L * ↑(NumberField.classNumber L) /
      (↑(NumberField.Units.torsionOrder L) * √|↑(NumberField.discr L)|)
  have hκ_pos : 0 < κ := by
    have hreg := NumberField.Units.regulator_pos L
    have hcl := NumberField.classNumber_pos L
    have htor := NumberField.Units.torsionOrder_pos L
    have hdisc : (NumberField.discr L : ℝ) ≠ 0 := by exact_mod_cast NumberField.discr_ne_zero L
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hfinite_le : ∀ N : ℕ, Set.Finite {I : Ideal (NumberField.RingOfIntegers L) | Ideal.absNorm I ≤ N} := by
    have hev := hlim.eventually (Ioi_mem_nhds (by linarith : κ / 2 < κ))
    rcases Filter.eventually_atTop.mp hev with ⟨M₀, hM₀⟩
    intro N
    let M : ℝ := max M₀ (max (N : ℝ) 1)
    have hM_ge : M₀ ≤ M := le_max_left _ _
    have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hcard_pos : 0 < (Nat.card {I : Ideal (NumberField.RingOfIntegers L) // (Ideal.absNorm I : ℝ) ≤ M} : ℝ) := by
      have := hM₀ M hM_ge
      have hdiv := (lt_div_iff₀ hM_pos).mp this
      nlinarith
    have hcard_ne : Nat.card {I : Ideal (NumberField.RingOfIntegers L) // (Ideal.absNorm I : ℝ) ≤ M} ≠ 0 := by
      intro h0; rw [h0] at hcard_pos; simp at hcard_pos
    have hfinM : Set.Finite {I : Ideal (NumberField.RingOfIntegers L) | (Ideal.absNorm I : ℝ) ≤ M} :=
      Set.finite_coe_iff.mp (Nat.finite_of_card_ne_zero hcard_ne)
    have hsub : {I : Ideal (NumberField.RingOfIntegers L) | Ideal.absNorm I ≤ N} ⊆
        {I : Ideal (NumberField.RingOfIntegers L) | (Ideal.absNorm I : ℝ) ≤ M} := by
      intro I hI
      have hIN : (Ideal.absNorm I : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hI
      exact le_trans hIN (le_trans (le_max_left _ _) (le_max_right _ _))
    exact hfinM.subset hsub
  let idealsOfNorm : ℕ → Finset (Ideal (NumberField.RingOfIntegers L)) := fun n =>
    ((hfinite_le n).subset (t := {I : Ideal (NumberField.RingOfIntegers L) | Ideal.absNorm I = n})
      (fun I hI => le_of_eq hI)).toFinset
  have hmem_ion : ∀ n I, I ∈ idealsOfNorm n ↔ Ideal.absNorm I = n := fun n I => by
    simp [idealsOfNorm]
  let a : ℕ → ℕ := fun n => if n = 0 then 0 else (idealsOfNorm n).card
  let A : ℕ → ℕ := fun N => ∑ n ∈ Finset.range (N + 1), a n
  have hA_eq : ∀ N : ℕ, (A N : ℝ) + 1 =
      (Nat.card {I : Ideal (NumberField.RingOfIntegers L) // (Ideal.absNorm I : ℝ) ≤ (N : ℝ)} : ℝ) := by
    intro N
    have hset : {I : Ideal (NumberField.RingOfIntegers L) | (Ideal.absNorm I : ℝ) ≤ (N : ℝ)} =
        {I : Ideal (NumberField.RingOfIntegers L) | Ideal.absNorm I ≤ N} := by
      ext I; simp
    have hfin := hfinite_le N
    have hcard_nat : A N + 1 = Nat.card {I : Ideal (NumberField.RingOfIntegers L) // (Ideal.absNorm I : ℝ) ≤ (N : ℝ)} := by
      change A N + 1 = Nat.card ↥{I : Ideal (NumberField.RingOfIntegers L) | (Ideal.absNorm I : ℝ) ≤ (N : ℝ)}
      rw [Nat.card_coe_set_eq, hset, Set.ncard_eq_toFinset_card _ hfin]
      have hdisj : ∀ n ∈ Finset.Ico 1 (N + 1), ∀ m ∈ Finset.Ico 1 (N + 1), n ≠ m →
          Disjoint (idealsOfNorm n) (idealsOfNorm m) := by
        intro n _ m _ hnm
        rw [Finset.disjoint_left]
        intro I h1 h2
        rw [hmem_ion] at h1 h2
        exact hnm (h1.symm.trans h2)
      have hunion : hfin.toFinset =
          insert ⊥ ((Finset.Ico 1 (N + 1)).biUnion idealsOfNorm) := by
        ext I
        simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, Finset.mem_insert,
          Finset.mem_biUnion, Finset.mem_Ico, hmem_ion]
        constructor
        · intro hle
          rcases eq_or_ne I ⊥ with rfl | hne
          · left; rfl
          · right
            have hpos : 0 < Ideal.absNorm I :=
              Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hne)
            exact ⟨Ideal.absNorm I, ⟨hpos, Nat.lt_succ_of_le hle⟩, rfl⟩
        · rintro (rfl | ⟨n, ⟨_, hn⟩, heq⟩)
          · simp
          · omega
      have hbot_not : (⊥ : Ideal (NumberField.RingOfIntegers L)) ∉
          (Finset.Ico 1 (N + 1)).biUnion idealsOfNorm := by
        simp only [Finset.mem_biUnion, Finset.mem_Ico, hmem_ion, Ideal.absNorm_bot]
        rintro ⟨n, ⟨hn1, _⟩, hn0⟩
        omega
      rw [hunion, Finset.card_insert_of_notMem hbot_not, Finset.card_biUnion (fun n hn m hm hnm => hdisj n hn m hm hnm)]
      have hA_ico : A N = ∑ n ∈ Finset.Ico 1 (N + 1), (idealsOfNorm n).card := by
        simp only [A]
        have hrange : Finset.range (N + 1) = Finset.Ico 0 (N + 1) := by ext x; simp
        rw [hrange, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N)]
        simp only [a, ↓reduceIte, zero_add]
        apply Finset.sum_congr rfl
        intro n hn
        have hn1 : n ≠ 0 := by simp at hn; omega
        simp [hn1]
      rw [hA_ico]
    exact_mod_cast hcard_nat
  have hA_tendsto : Tendsto (fun N : ℕ => (A N : ℝ) / (N : ℝ)) atTop (nhds κ) := by
    have hcomp := hlim.comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hsub := hcomp.sub h1
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    dsimp only [Function.comp_def]
    rw [← hA_eq N]
    field_simp [hNpos.ne']
    ring
  -- Now choose η > 0 small enough that (κ + η) / (κ - η) < 1 + (d : ℝ) * ε / 2
  have hη_exists : ∃ η : ℝ, 0 < η ∧ η < κ / 2 ∧
      (κ + η) / (κ - η) < 1 + (d : ℝ) * ε / 2 := by
    set δ₀ : ℝ := (d : ℝ) * ε / 2
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hδ₀ : 0 < δ₀ := by positivity
    have hκδ : 0 < κ * δ₀ := mul_pos hκ_pos hδ₀
    refine ⟨κ * δ₀ / (4 + 2 * δ₀), by positivity, ?_, ?_⟩
    · rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    · have hκsub : 0 < κ - κ * δ₀ / (4 + 2 * δ₀) := by
        rw [sub_pos, div_lt_iff₀ (by linarith)]
        nlinarith
      rw [div_lt_iff₀ hκsub]
      have hpos : 0 < 4 + 2 * δ₀ := by linarith
      have hstep : κ * (4 + 2 * δ₀) + κ * δ₀ < (1 + δ₀) * (κ * (4 + 2 * δ₀) - κ * δ₀) := by
        nlinarith [mul_pos hκδ hδ₀]
      have hdiv := div_lt_div_of_pos_right hstep hpos
      have hL : (κ * (4 + 2 * δ₀) + κ * δ₀) / (4 + 2 * δ₀) = κ + κ * δ₀ / (4 + 2 * δ₀) := by
        field_simp [hpos.ne']
      have hR : (1 + δ₀) * (κ * (4 + 2 * δ₀) - κ * δ₀) / (4 + 2 * δ₀) =
          (1 + δ₀) * (κ - κ * δ₀ / (4 + 2 * δ₀)) := by
        field_simp [hpos.ne']
      linarith
  rcases hη_exists with ⟨η, hη_pos, hη_lt, hη_ratio⟩
  have hA_bounds : ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀,
      (κ - η) * (n : ℝ) ≤ (A n : ℝ) ∧ (A n : ℝ) ≤ (κ + η) * (n : ℝ) := by
    have hev1 := hA_tendsto.eventually (Ici_mem_nhds (by linarith : κ - η < κ))
    have hev2 := hA_tendsto.eventually (Iic_mem_nhds (by linarith : κ < κ + η))
    rcases Filter.eventually_atTop.mp (hev1.and hev2) with ⟨M, hM⟩
    refine ⟨max M 4, le_max_right _ _, ?_⟩
    intro n hn
    have hnM : M ≤ n := le_trans (le_max_left _ _) hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rcases hM n hnM with ⟨hlo, hhi⟩
    exact ⟨(le_div_iff₀ hnpos).mp hlo, (div_le_iff₀ hnpos).mp hhi⟩
  rcases hA_bounds with ⟨N₀, hN0_4, hA_bounds⟩
  -- Key finite convolution inequality for any s > 1 and any finite set Fp of primes in S
  let C_init : ℝ := ∑ n ∈ Finset.range (N₀ + 1), (a n : ℝ) * Real.log (n : ℝ)
  have hconv : ∀ (s : ℝ), 1 < s → ∀ (Fp : Finset ℕ), (∀ p ∈ Fp, p.Prime ∧ p ∈ S) →
      (d : ℝ) * (∑ p ∈ Fp, Real.log (p : ℝ) * ((p : ℝ) ^ s)⁻¹) *
        ((κ - η) * ((N₀ : ℝ) ^ (1 - s) / (s - 1))) ≤
        C_init + (κ + η) * ((N₀ + 1 : ℝ) * Real.log ((N₀ + 1 : ℕ) : ℝ) + 1 / (s - 1) ^ 2) := by
    intro s hs Fp hFp
    -- Build the Finset of d * |Fp| distinct prime ideals of norm p ∈ Fp
    let primeIdealsOf : ℕ → Finset (Ideal (NumberField.RingOfIntegers L)) := fun p =>
      if hp : p ∈ S then
        Finset.univ.map (hsplit p hp).2.choose
      else ∅
    have hcard_pI : ∀ p ∈ Fp, (primeIdealsOf p).card = d := by
      intro p hp
      simp [primeIdealsOf, (hFp p hp).2, d]
    have hmem_pI : ∀ p ∈ Fp, ∀ P ∈ primeIdealsOf p, P.IsPrime ∧ Ideal.absNorm P = p := by
      intro p hp P hP
      simp only [primeIdealsOf, (hFp p hp).2, ↓reduceDIte, Finset.mem_map, Finset.mem_univ,
        true_and] at hP
      rcases hP with ⟨i, rfl⟩
      exact (hsplit p (hFp p hp).2).2.choose_spec i
    let FP : Finset (Ideal (NumberField.RingOfIntegers L)) := Fp.biUnion primeIdealsOf
    have hFP_sum : ∑ P ∈ FP, Real.log (Ideal.absNorm P : ℝ) * ((Ideal.absNorm P : ℝ) ^ s)⁻¹ =
        (d : ℝ) * ∑ p ∈ Fp, Real.log (p : ℝ) * ((p : ℝ) ^ s)⁻¹ := by
      have hdisj : ∀ p1 ∈ Fp, ∀ p2 ∈ Fp, p1 ≠ p2 → Disjoint (primeIdealsOf p1) (primeIdealsOf p2) := by
        intro p1 hp1 p2 hp2 hne
        rw [Finset.disjoint_left]
        intro P h1 h2
        exact hne ((hmem_pI p1 hp1 P h1).2.symm.trans (hmem_pI p2 hp2 P h2).2)
      rw [Finset.sum_biUnion (fun p1 hp1 p2 hp2 hne => hdisj p1 hp1 p2 hp2 hne), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      have hconst : ∑ P ∈ primeIdealsOf p, Real.log (Ideal.absNorm P : ℝ) * ((Ideal.absNorm P : ℝ) ^ s)⁻¹ =
          ∑ _P ∈ primeIdealsOf p, Real.log (p : ℝ) * ((p : ℝ) ^ s)⁻¹ :=
        Finset.sum_congr rfl (fun P hP => by rw [(hmem_pI p hp P hP).2])
      rw [hconst, Finset.sum_const, hcard_pI p hp, nsmul_eq_mul]
    -- For every M ≥ N₀ + 1, bound FP-sum * (∑_{n=1}^M a_n n^{-s}) by ∑_{n=1}^{B} a_n (log n) n^{-s}
    have hboundM : ∀ M : ℕ, N₀ + 1 ≤ M →
        (d : ℝ) * (∑ p ∈ Fp, Real.log (p : ℝ) * ((p : ℝ) ^ s)⁻¹) *
          ((κ - η) * (((N₀ : ℝ) ^ (1 - s) - ((M : ℝ) + 1) ^ (1 - s)) / (s - 1))) ≤
          C_init + (κ + η) * ((N₀ + 1 : ℝ) * Real.log ((N₀ + 1 : ℕ) : ℝ) + 1 / (s - 1) ^ 2) := by
      intro M hM
      let FJ : Finset (Ideal (NumberField.RingOfIntegers L)) :=
        (Finset.Ico 1 (M + 1)).biUnion idealsOfNorm
      have hFJ_disj : ∀ n1 ∈ Finset.Ico 1 (M + 1), ∀ n2 ∈ Finset.Ico 1 (M + 1), n1 ≠ n2 →
          Disjoint (idealsOfNorm n1) (idealsOfNorm n2) := by
        intro n1 _ n2 _ hne
        rw [Finset.disjoint_left]
        intro I h1 h2
        rw [hmem_ion] at h1 h2
        exact hne (h1.symm.trans h2)
      have hFJ_sum : ∑ J ∈ FJ, ((Ideal.absNorm J : ℝ) ^ s)⁻¹ =
          ∑ n ∈ Finset.Ico 1 (M + 1), (a n : ℝ) * ((n : ℝ) ^ s)⁻¹ := by
        rw [Finset.sum_biUnion (fun n1 hn1 n2 hn2 hne => hFJ_disj n1 hn1 n2 hn2 hne)]
        apply Finset.sum_congr rfl
        intro n hn
        have hn0 : n ≠ 0 := by simp at hn; omega
        have hconst : ∑ J ∈ idealsOfNorm n, ((Ideal.absNorm J : ℝ) ^ s)⁻¹ =
            ∑ _J ∈ idealsOfNorm n, ((n : ℝ) ^ s)⁻¹ :=
          Finset.sum_congr rfl (fun J hJ => by
            rw [hmem_ion] at hJ; rw [hJ])
        rw [hconst, Finset.sum_const, nsmul_eq_mul]
        simp [a, hn0]
      let B : ℕ := max (N₀ + 1) ((FP.sup Ideal.absNorm) * M)
      let FI : Finset (Ideal (NumberField.RingOfIntegers L)) :=
        (Finset.Ico 1 (B + 1)).biUnion idealsOfNorm
      have hprod_mem : ∀ P ∈ FP, ∀ J ∈ FJ, P * J ∈ FI := by
        intro P hP J hJ
        simp only [FP, Finset.mem_biUnion] at hP
        rcases hP with ⟨p, hp, hPp⟩
        have hPp_spec := hmem_pI p hp P hPp
        simp only [FJ, Finset.mem_biUnion, Finset.mem_Ico, hmem_ion] at hJ
        rcases hJ with ⟨n, ⟨hn1, hnM⟩, hJn⟩
        simp only [FI, Finset.mem_biUnion, Finset.mem_Ico, hmem_ion]
        refine ⟨Ideal.absNorm (P * J), ⟨?_, ?_⟩, rfl⟩
        · rw [map_mul, hPp_spec.2, hJn]
          exact Nat.mul_pos (hFp p hp).1.pos (by omega)
        · rw [map_mul, hJn]
          have hP_le : Ideal.absNorm P ≤ FP.sup Ideal.absNorm :=
            Finset.le_sup (f := Ideal.absNorm) (Finset.mem_biUnion.mpr ⟨p, hp, hPp⟩)
          have hmul_le : Ideal.absNorm P * n ≤ FP.sup Ideal.absNorm * M :=
            Nat.mul_le_mul hP_le (by omega)
          have : FP.sup Ideal.absNorm * M ≤ B := le_max_right _ _
          omega
      have hmul_eq : (∑ P ∈ FP, Real.log (Ideal.absNorm P : ℝ) * ((Ideal.absNorm P : ℝ) ^ s)⁻¹) *
          (∑ J ∈ FJ, ((Ideal.absNorm J : ℝ) ^ s)⁻¹) =
          ∑ x ∈ FP ×ˢ FJ, Real.log (Ideal.absNorm x.1 : ℝ) * ((Ideal.absNorm (x.1 * x.2) : ℝ) ^ s)⁻¹ := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        apply Finset.sum_congr rfl
        rintro ⟨P, J⟩ _
        rw [map_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_inv]
        ring
      have hfiber : ∑ x ∈ FP ×ˢ FJ, Real.log (Ideal.absNorm x.1 : ℝ) * ((Ideal.absNorm (x.1 * x.2) : ℝ) ^ s)⁻¹ ≤
          ∑ I ∈ FI, Real.log (Ideal.absNorm I : ℝ) * ((Ideal.absNorm I : ℝ) ^ s)⁻¹ := by
        rw [← Finset.sum_fiberwise_of_maps_to (fun x hx =>
          hprod_mem x.1 (Finset.mem_product.mp hx).1 x.2 (Finset.mem_product.mp hx).2)]
        apply Finset.sum_le_sum
        intro I hI
        have hI_ne : I ≠ ⊥ := by
          simp only [FI, Finset.mem_biUnion, Finset.mem_Ico, hmem_ion] at hI
          rcases hI with ⟨n, ⟨hn1, _⟩, hIn⟩
          intro hbot; rw [hbot, Ideal.absNorm_bot] at hIn; omega
        have hconst : ∑ x ∈ (FP ×ˢ FJ).filter (fun x => x.1 * x.2 = I),
            Real.log (Ideal.absNorm x.1 : ℝ) * ((Ideal.absNorm (x.1 * x.2) : ℝ) ^ s)⁻¹ =
            (∑ x ∈ (FP ×ˢ FJ).filter (fun x => x.1 * x.2 = I), Real.log (Ideal.absNorm x.1 : ℝ)) *
              ((Ideal.absNorm I : ℝ) ^ s)⁻¹ := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro x hx
          rw [(Finset.mem_filter.mp hx).2]
        rw [hconst]
        apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        -- Map fiber injectively via Prod.fst into (normalizedFactors I).toFinset
        let nf := (UniqueFactorizationMonoid.normalizedFactors I).toFinset
        let fib := (FP ×ˢ FJ).filter (fun x => x.1 * x.2 = I)
        have hfst_inj : Set.InjOn Prod.fst (↑fib : Set (Ideal (NumberField.RingOfIntegers L) × Ideal (NumberField.RingOfIntegers L))) := by
          intro x hx y hy hfst
          simp only [fib, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx hy
          have hP_ne : x.1 ≠ ⊥ := by
            rcases Finset.mem_biUnion.mp hx.1.1 with ⟨p, hp, hPp⟩
            have hnorm := (hmem_pI p hp x.1 hPp).2
            intro hbot; rw [hbot, Ideal.absNorm_bot] at hnorm
            exact (hFp p hp).1.ne_zero hnorm.symm
          have hmul_eq' : x.1 * x.2 = x.1 * y.2 := by rw [hx.2, ← hy.2, hfst]
          have hsnd : x.2 = y.2 := mul_left_cancel₀ hP_ne hmul_eq'
          exact Prod.ext hfst hsnd
        have hfst_maps : Set.MapsTo Prod.fst (↑fib : Set (Ideal (NumberField.RingOfIntegers L) × Ideal (NumberField.RingOfIntegers L))) (↑nf : Set (Ideal (NumberField.RingOfIntegers L))) := by
          intro x hx
          simp only [fib, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx
          simp only [nf, Finset.mem_coe, Multiset.mem_toFinset]
          rw [Ideal.mem_normalizedFactors_iff hI_ne]
          rcases Finset.mem_biUnion.mp hx.1.1 with ⟨p, hp, hPp⟩
          refine ⟨(hmem_pI p hp x.1 hPp).1, ?_⟩
          rw [← hx.2]
          exact Ideal.mul_le_left
        have hsum_le_nf : ∑ x ∈ fib, Real.log (Ideal.absNorm x.1 : ℝ) ≤
            ∑ P ∈ nf, Real.log (Ideal.absNorm P : ℝ) := by
          rw [← Finset.sum_image (f := fun P => Real.log (Ideal.absNorm P : ℝ)) hfst_inj]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro P hP
            rcases Finset.mem_image.mp hP with ⟨x, hx, rfl⟩
            exact hfst_maps hx
          · intro P hP _
            have hP_ne : P ≠ ⊥ := by
              simp only [nf, Multiset.mem_toFinset] at hP
              have hpr := (Ideal.mem_normalizedFactors_iff hI_ne).mp hP
              intro hbot; rw [hbot] at hpr
              exact hI_ne (le_antisymm hpr.2 bot_le)
            have hpos : 1 ≤ Ideal.absNorm P :=
              Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hP_ne)
            exact Real.log_nonneg (by exact_mod_cast hpos)
        have hprod_le : (∏ P ∈ nf, Ideal.absNorm P) ≤ Ideal.absNorm I := by
          have hsub : nf.val ≤ UniqueFactorizationMonoid.normalizedFactors I :=
            Multiset.dedup_le _
          have hnorm_prod : Ideal.absNorm I =
              ((UniqueFactorizationMonoid.normalizedFactors I).map Ideal.absNorm).prod := by
            calc Ideal.absNorm I
                = Ideal.absNorm (UniqueFactorizationMonoid.normalizedFactors I).prod := by
                    rw [Ideal.prod_normalizedFactors_eq_self hI_ne]
              _ = ((UniqueFactorizationMonoid.normalizedFactors I).map Ideal.absNorm).prod :=
                    map_multiset_prod _ _
          rw [hnorm_prod]
          have h1_le : ∀ q ∈ (UniqueFactorizationMonoid.normalizedFactors I).map Ideal.absNorm, 1 ≤ q := by
            intro q hq
            rcases Multiset.mem_map.mp hq with ⟨P, hP, rfl⟩
            have hP_ne : P ≠ ⊥ := by
              have hpr := (Ideal.mem_normalizedFactors_iff hI_ne).mp hP
              intro hbot; rw [hbot] at hpr
              exact hI_ne (le_antisymm hpr.2 bot_le)
            exact Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hP_ne)
          rcases Multiset.le_iff_exists_add.mp hsub with ⟨t, ht⟩
          have hprod_nf : (∏ P ∈ nf, Ideal.absNorm P) = (nf.val.map Ideal.absNorm).prod := rfl
          rw [hprod_nf, ht, Multiset.map_add, Multiset.prod_add]
          have ht_pos : 1 ≤ (t.map Ideal.absNorm).prod := by
            apply Multiset.one_le_prod
            intro q hq
            apply h1_le
            rw [ht, Multiset.map_add]
            exact Multiset.mem_add.mpr (Or.inr hq)
          exact Nat.le_mul_of_pos_right _ ht_pos
        have hlog_nf : ∑ P ∈ nf, Real.log (Ideal.absNorm P : ℝ) ≤ Real.log (Ideal.absNorm I : ℝ) := by
          have hne0 : ∀ P ∈ nf, (Ideal.absNorm P : ℝ) ≠ 0 := by
            intro P hP
            simp only [nf, Multiset.mem_toFinset] at hP
            have hpr := (Ideal.mem_normalizedFactors_iff hI_ne).mp hP
            have hP_ne : P ≠ ⊥ := by
              intro hbot; rw [hbot] at hpr; exact hI_ne (le_antisymm hpr.2 bot_le)
            exact_mod_cast (mt Ideal.absNorm_eq_zero_iff.mp hP_ne)
          rw [← Real.log_prod hne0]
          have hprod_pos : (0 : ℝ) < ∏ P ∈ nf, (Ideal.absNorm P : ℝ) := by
            apply Finset.prod_pos
            intro P hP
            have hne := hne0 P hP
            exact lt_of_le_of_ne (Nat.cast_nonneg _) hne.symm
          exact Real.log_le_log hprod_pos (by exact_mod_cast hprod_le)
        exact le_trans hsum_le_nf hlog_nf
      -- Lower bound ∑_{n=1}^M a_n n^{-s} using A(n) ≥ (κ - η) n for n ≥ N₀
      have hJ_lower : (κ - η) * (((N₀ : ℝ) ^ (1 - s) - ((M : ℝ) + 1) ^ (1 - s)) / (s - 1)) ≤
          ∑ n ∈ Finset.Ico 1 (M + 1), (a n : ℝ) * ((n : ℝ) ^ s)⁻¹ :=
        sum_Ico_a_rpow_ge a (by simp [a]) (κ - η) (by linarith) N₀ M (by omega) hM
          (fun n hn => (hA_bounds n hn).1) hs
      -- Upper bound ∑_{I ∈ FI} (log N(I)) N(I)^{-s} using A(n) ≤ (κ + η) n for n ≥ N₀
      have hI_upper : ∑ I ∈ FI, Real.log (Ideal.absNorm I : ℝ) * ((Ideal.absNorm I : ℝ) ^ s)⁻¹ ≤
          C_init + (κ + η) * ((N₀ + 1 : ℝ) * Real.log ((N₀ + 1 : ℕ) : ℝ) + 1 / (s - 1) ^ 2) := by
        have hFI_disj : ∀ n1 ∈ Finset.Ico 1 (B + 1), ∀ n2 ∈ Finset.Ico 1 (B + 1), n1 ≠ n2 →
            Disjoint (idealsOfNorm n1) (idealsOfNorm n2) := by
          intro n1 _ n2 _ hne
          rw [Finset.disjoint_left]
          intro I h1 h2
          rw [hmem_ion] at h1 h2
          exact hne (h1.symm.trans h2)
        have hFI_sum : ∑ I ∈ FI, Real.log (Ideal.absNorm I : ℝ) * ((Ideal.absNorm I : ℝ) ^ s)⁻¹ =
            ∑ n ∈ Finset.Ico 1 (B + 1), (a n : ℝ) * (Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹) := by
          rw [Finset.sum_biUnion (fun n1 hn1 n2 hn2 hne => hFI_disj n1 hn1 n2 hn2 hne)]
          apply Finset.sum_congr rfl
          intro n hn
          have hn0 : n ≠ 0 := by simp at hn; omega
          have hconst : ∑ I ∈ idealsOfNorm n, Real.log (Ideal.absNorm I : ℝ) * ((Ideal.absNorm I : ℝ) ^ s)⁻¹ =
              ∑ _I ∈ idealsOfNorm n, Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ :=
            Finset.sum_congr rfl (fun I hI => by rw [hmem_ion] at hI; rw [hI])
          rw [hconst, Finset.sum_const, nsmul_eq_mul]
          simp [a, hn0]
        rw [hFI_sum]
        exact sum_Ico_a_log_rpow_le a (κ + η) (by linarith) N₀ B hN0_4 (le_max_left _ _)
          (fun n hn => (hA_bounds n hn).2) hs
      have hFp_nn : 0 ≤ (d : ℝ) * ∑ p ∈ Fp, Real.log (p : ℝ) * ((p : ℝ) ^ s)⁻¹ := by
        apply mul_nonneg (Nat.cast_nonneg _)
        apply Finset.sum_nonneg
        intro p hp
        have h1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hFp p hp).1.one_le
        exact mul_nonneg (Real.log_nonneg h1) (inv_nonneg.mpr (Real.rpow_nonneg (by linarith) _))
      have hmul_le := mul_le_mul_of_nonneg_left hJ_lower hFp_nn
      rw [← hFP_sum] at hmul_le
      rw [← hFJ_sum] at hmul_le
      rw [hmul_eq] at hmul_le
      rw [hFP_sum] at hmul_le
      linarith
    have hlimM : Tendsto (fun M : ℕ =>
        (d : ℝ) * (∑ p ∈ Fp, Real.log (p : ℝ) * ((p : ℝ) ^ s)⁻¹) *
          ((κ - η) * (((N₀ : ℝ) ^ (1 - s) - ((M : ℝ) + 1) ^ (1 - s)) / (s - 1))))
        atTop
        (nhds ((d : ℝ) * (∑ p ∈ Fp, Real.log (p : ℝ) * ((p : ℝ) ^ s)⁻¹) *
          ((κ - η) * ((N₀ : ℝ) ^ (1 - s) / (s - 1))))) := by
      have hM0 : Tendsto (fun M : ℕ => ((M : ℝ) + 1) ^ (1 - s)) atTop (nhds 0) := by
        have h0 := (tendsto_rpow_neg_atTop (by linarith : 0 < -(1 - s))).comp
          ((tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).comp tendsto_natCast_atTop_atTop)
        simpa [Function.comp_def, neg_neg] using h0
      have hcomb := (((tendsto_const_nhds (x := (N₀ : ℝ) ^ (1 - s))).sub hM0).div_const
        (s - 1)).const_mul (κ - η) |>.const_mul ((d : ℝ) * ∑ p ∈ Fp, Real.log (p : ℝ) * ((p : ℝ) ^ s)⁻¹)
      simpa using hcomb
    exact le_of_tendsto hlimM (Filter.eventually_atTop.mpr ⟨N₀ + 1, hboundM⟩)
  -- Take supremum over all finite subsets Fp of S to bound the tsum
  have htsum_bound : ∀ s : ℝ, 1 < s →
      (s - 1) * ∑' n : ℕ, (if n.Prime ∧ n ∈ S then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
        ((s - 1) ^ 2 * C_init + (κ + η) * ((s - 1) ^ 2 * ((N₀ + 1 : ℝ) * Real.log ((N₀ + 1 : ℕ) : ℝ)) + 1)) /
          ((d : ℝ) * (κ - η) * (N₀ : ℝ) ^ (1 - s)) := by
    intro s hs
    have hs1 : 0 < s - 1 := sub_pos.mpr hs
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hκ_sub : 0 < κ - η := by linarith
    have hN0_pow : 0 < (N₀ : ℝ) ^ (1 - s) := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N₀)) _
    have hden_pos : 0 < (d : ℝ) * (κ - η) * (N₀ : ℝ) ^ (1 - s) := by positivity
    have hfin_le : ∀ t : Finset ℕ,
        ∑ n ∈ t, (if n.Prime ∧ n ∈ S then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
          ((s - 1) ^ 2 * C_init + (κ + η) * ((s - 1) ^ 2 * ((N₀ + 1 : ℝ) * Real.log ((N₀ + 1 : ℕ) : ℝ)) + 1)) /
            ((s - 1) * ((d : ℝ) * (κ - η) * (N₀ : ℝ) ^ (1 - s))) := by
      intro t
      let Fp := t.filter (fun p => p.Prime ∧ p ∈ S)
      have hsum_eq : ∑ n ∈ t, (if n.Prime ∧ n ∈ S then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) =
          ∑ p ∈ Fp, Real.log (p : ℝ) * ((p : ℝ) ^ s)⁻¹ := by
        rw [← Finset.sum_filter]
      rw [hsum_eq, le_div_iff₀ (mul_pos hs1 hden_pos)]
      have hc := hconv s hs Fp (fun p hp => (Finset.mem_filter.mp hp).2)
      have hmul := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (s - 1) ^ 2)
      have h1 : (s - 1) ^ 2 * ((d : ℝ) * (∑ p ∈ Fp, Real.log (p : ℝ) * ((p : ℝ) ^ s)⁻¹) *
          ((κ - η) * ((N₀ : ℝ) ^ (1 - s) / (s - 1)))) =
          (∑ p ∈ Fp, Real.log (p : ℝ) * ((p : ℝ) ^ s)⁻¹) *
            ((s - 1) * ((d : ℝ) * (κ - η) * (N₀ : ℝ) ^ (1 - s))) := by
        field_simp [hs1.ne']
      have h2 : (s - 1) ^ 2 * (C_init + (κ + η) * ((N₀ + 1 : ℝ) * Real.log ((N₀ + 1 : ℕ) : ℝ) + 1 / (s - 1) ^ 2)) =
          (s - 1) ^ 2 * C_init + (κ + η) * ((s - 1) ^ 2 * ((N₀ + 1 : ℝ) * Real.log ((N₀ + 1 : ℕ) : ℝ)) + 1) := by
        field_simp [hs1.ne']
      linarith
    have hts := (prime_indicator_log_rpow_summable S hs).tsum_le_of_sum_le hfin_le
    calc (s - 1) * ∑' n : ℕ, (if n.Prime ∧ n ∈ S then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0)
        ≤ (s - 1) * (((s - 1) ^ 2 * C_init +
            (κ + η) * ((s - 1) ^ 2 * ((N₀ + 1 : ℝ) * Real.log ((N₀ + 1 : ℕ) : ℝ)) + 1)) /
            ((s - 1) * ((d : ℝ) * (κ - η) * (N₀ : ℝ) ^ (1 - s)))) :=
          mul_le_mul_of_nonneg_left hts hs1.le
      _ = ((s - 1) ^ 2 * C_init + (κ + η) * ((s - 1) ^ 2 * ((N₀ + 1 : ℝ) * Real.log ((N₀ + 1 : ℕ) : ℝ)) + 1)) /
            ((d : ℝ) * (κ - η) * (N₀ : ℝ) ^ (1 - s)) := by
          field_simp [hs1.ne']
  -- Limit of RHS as s → 1⁺ is (κ + η) / (d * (κ - η)) < 1 / d + ε
  have hlim_rhs : Tendsto (fun s : ℝ =>
      ((s - 1) ^ 2 * C_init + (κ + η) * ((s - 1) ^ 2 * ((N₀ + 1 : ℝ) * Real.log ((N₀ + 1 : ℕ) : ℝ)) + 1)) /
        ((d : ℝ) * (κ - η) * (N₀ : ℝ) ^ (1 - s)))
      (𝓝[>] (1 : ℝ)) (nhds ((κ + η) / ((d : ℝ) * (κ - η)))) := by
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hκ_sub : 0 < κ - η := by linarith
    have hN0pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (by omega : 0 < N₀)
    have hden_ne : (d : ℝ) * (κ - η) * (N₀ : ℝ) ^ (1 - (1 : ℝ)) ≠ 0 := by
      simp [hdR.ne', hκ_sub.ne']
    have hc : ContinuousAt (fun s : ℝ =>
        ((s - 1) ^ 2 * C_init + (κ + η) * ((s - 1) ^ 2 * ((N₀ + 1 : ℝ) * Real.log ((N₀ + 1 : ℕ) : ℝ)) + 1)) /
          ((d : ℝ) * (κ - η) * (N₀ : ℝ) ^ (1 - s))) 1 := by
      fun_prop (disch := first | exact hden_ne | positivity)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_lt : (κ + η) / ((d : ℝ) * (κ - η)) < (d : ℝ)⁻¹ + ε := by
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have h1 : (κ + η) / ((d : ℝ) * (κ - η)) = (d : ℝ)⁻¹ * ((κ + η) / (κ - η)) := by
      field_simp [hdR.ne']
    rw [h1]
    calc (d : ℝ)⁻¹ * ((κ + η) / (κ - η))
        < (d : ℝ)⁻¹ * (1 + (d : ℝ) * ε / 2) := mul_lt_mul_of_pos_left hη_ratio (inv_pos.mpr hdR)
      _ = (d : ℝ)⁻¹ + ε / 2 := by field_simp [hdR.ne']
      _ < (d : ℝ)⁻¹ + ε := by linarith
  have hev := hlim_rhs.eventually (Iic_mem_nhds hlim_lt)
  obtain ⟨δ, hδ, hδ_prop⟩ := exists_Ioo_of_eventually_nhdsGT hev
  refine ⟨δ, hδ, ?_⟩
  intro s hs
  exact le_trans (htsum_bound s hs.1) (hδ_prop s hs)

/-! ### Section 6: Ring-hom extension to 𝓞 L and Kummer splitting-prime bounds -/

lemma dirichlet_finite_set_tendsto_zero (F : Finset ℕ) :
    Tendsto (fun s : ℝ =>
      (s - 1) * ∑' n : ℕ, (if n.Prime ∧ n ∈ (F : Set ℕ) then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0))
      (𝓝[>] (1 : ℝ)) (nhds 0) := by
  have heq : ∀ s : ℝ, 1 < s →
      (s - 1) * ∑' n : ℕ, (if n.Prime ∧ n ∈ (F : Set ℕ) then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) =
      (s - 1) * ∑ n ∈ F, (if n.Prime then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) := by
    intro s _
    congr 1
    rw [tsum_eq_sum (s := F)]
    · apply Finset.sum_congr rfl
      intro n hn
      simp [hn]
    · intro n hn
      simp [hn]
  have hcont : ContinuousAt (fun s : ℝ =>
      (s - 1) * ∑ n ∈ F, (if n.Prime then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0)) 1 := by
    have hsum_cont : ContinuousAt (fun s : ℝ =>
        ∑ n ∈ F, (if n.Prime then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0)) 1 := by
      clear heq
      induction F using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact continuousAt_const
      | insert a t ha ih =>
        simp only [Finset.sum_insert ha]
        refine ContinuousAt.add ?_ ih
        by_cases hn : a.Prime
        · simp only [hn, ↓reduceIte]
          have hn_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast hn.pos
          fun_prop (disch := positivity)
        · simp only [hn, ↓reduceIte]
          exact continuousAt_const
    exact (continuousAt_id.sub continuousAt_const).mul hsum_cont
  have hlim : Tendsto (fun s : ℝ =>
      (s - 1) * ∑ n ∈ F, (if n.Prime then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0))
      (𝓝[>] (1 : ℝ)) (nhds 0) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (heq s (Set.mem_Ioi.mp hs)).symm

lemma dirichlet_tsum_mono {S₁ S₂ : Set ℕ} (hsub : S₁ ⊆ S₂) {s : ℝ} (hs : 1 < s) :
    (∑' n : ℕ, if n.Prime ∧ n ∈ S₁ then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
      ∑' n : ℕ, if n.Prime ∧ n ∈ S₂ then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0 := by
  apply Summable.tsum_le_tsum _ (prime_indicator_log_rpow_summable S₁ hs)
    (prime_indicator_log_rpow_summable S₂ hs)
  intro n
  by_cases h1 : n.Prime ∧ n ∈ S₁
  · have h2 : n.Prime ∧ n ∈ S₂ := ⟨h1.1, hsub h1.2⟩
    rw [if_pos h1, if_pos h2]
  · by_cases h2 : n.Prime ∧ n ∈ S₂
    · rw [if_neg h1, if_pos h2]
      have h1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2.1.one_le
      exact mul_nonneg (Real.log_nonneg h1') (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) s))
    · rw [if_neg h1, if_neg h2]

lemma dirichlet_tsum_union_le (S₁ S₂ : Set ℕ) {s : ℝ} (hs : 1 < s) :
    (∑' n : ℕ, if n.Prime ∧ n ∈ S₁ ∪ S₂ then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
      (∑' n : ℕ, if n.Prime ∧ n ∈ S₁ then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) +
      (∑' n : ℕ, if n.Prime ∧ n ∈ S₂ then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) := by
  rw [← (prime_indicator_log_rpow_summable S₁ hs).tsum_add (prime_indicator_log_rpow_summable S₂ hs)]
  have hsumU : Summable (fun n : ℕ => if n.Prime ∧ n ∈ S₁ ∪ S₂ then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) := by
    convert prime_indicator_log_rpow_summable (S₁ ∪ S₂) hs
  apply Summable.tsum_le_tsum _ hsumU
    ((prime_indicator_log_rpow_summable S₁ hs).add (prime_indicator_log_rpow_summable S₂ hs))
  intro n
  by_cases hp : n.Prime
  · have hnn : 0 ≤ Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hp.one_le
      exact mul_nonneg (Real.log_nonneg h1) (inv_nonneg.mpr (Real.rpow_nonneg (by linarith) _))
    by_cases h1 : n ∈ S₁ <;> by_cases h2 : n ∈ S₂ <;> simp [hp, h1, h2, hnn]
  · simp [hp]

lemma dirichlet_tsum_finset_biUnion_le {α : Type*} (I : Finset α) (f : α → Set ℕ) {s : ℝ} (hs : 1 < s) :
    (∑' n : ℕ, if n.Prime ∧ n ∈ (⋃ i ∈ I, f i) then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
      ∑ i ∈ I, ∑' n : ℕ, if n.Prime ∧ n ∈ f i then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0 := by
  induction I using Finset.induction_on with
  | empty =>
    simp
  | insert a t ha ih =>
    have hunion : (⋃ i ∈ insert a t, f i) = f a ∪ ⋃ i ∈ t, f i := by
      ext x; simp
    have hcongr : (∑' n : ℕ, if n.Prime ∧ n ∈ (⋃ i ∈ insert a t, f i) then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) =
        (∑' n : ℕ, if n.Prime ∧ n ∈ f a ∪ ⋃ i ∈ t, f i then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) := by
      apply tsum_congr; intro n
      have hiff : (n.Prime ∧ n ∈ (⋃ i ∈ insert a t, f i)) ↔ (n.Prime ∧ n ∈ f a ∪ ⋃ i ∈ t, f i) := by
        rw [hunion]
      by_cases h : n.Prime ∧ n ∈ f a ∪ ⋃ i ∈ t, f i
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (mt hiff.mp h), if_neg h]
    rw [hcongr, Finset.sum_insert ha]
    exact le_trans (dirichlet_tsum_union_le (f a) (⋃ i ∈ t, f i) hs) (add_le_add le_rfl ih)

lemma prime_ideals_of_subring_homs
    (L : Type) [Field L] [NumberField L]
    {ι : Type} [Fintype ι] (B : Module.Basis ι ℚ L)
    (R₀ : Subring L)
    (hR₀_int : ∀ x ∈ R₀, IsIntegral ℤ x)
    (hR₀_span : ∀ x : L, (∀ i, ∃ m : ℤ, B.repr x i = (m : ℚ)) → x ∈ R₀) :
    ∃ D : ℕ, 0 < D ∧ ∀ (p : ℕ), p.Prime → ¬ (p ∣ D) →
      Nonempty (Fin (Module.finrank ℚ L) ↪ (R₀ →+* ZMod p)) →
      ∃ f : Fin (Module.finrank ℚ L) ↪ Ideal (NumberField.RingOfIntegers L),
        ∀ k, (f k).IsPrime ∧ Ideal.absNorm (f k) = p := by
  let e := NumberField.RingOfIntegers.basis L
  let κ := Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers L)
  haveI : Fintype κ := Fintype.ofFinite κ
  let D : ℕ := ∏ j : κ, ∏ i : ι, (B.repr (e j : L) i).den
  have hD_pos : 0 < D := by
    apply Finset.prod_pos
    intro j _
    apply Finset.prod_pos
    intro i _
    exact (B.repr (e j : L) i).pos
  have hD_mul_mem : ∀ x : NumberField.RingOfIntegers L, (D : L) * (x : L) ∈ R₀ := by
    intro x
    apply hR₀_span
    have hx_sum : x = ∑ j : κ, e.repr x j • e j := (e.sum_repr x).symm
    have hxL : (x : L) = ∑ j : κ, ((e.repr x j : ℤ) : ℚ) • (e j : L) := by
      have h1 := congrArg (algebraMap (NumberField.RingOfIntegers L) L) hx_sum
      simpa [map_sum, Algebra.smul_def] using h1
    intro i
    have hcoord : B.repr ((D : L) * (x : L)) i =
        ∑ j : κ, (e.repr x j : ℚ) * ((D : ℚ) * B.repr (e j : L) i) := by
      have hD_smul : (D : L) * (x : L) = (D : ℚ) • (x : L) := by
        rw [Algebra.smul_def]; simp
      rw [hD_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, hxL, map_sum,
        Finset.sum_apply', Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      ring
    have hdvd : ∀ j : κ, (B.repr (e j : L) i).den ∣ D := by
      intro j
      exact dvd_trans
        (Finset.dvd_prod_of_mem (fun i' : ι => (B.repr (e j : L) i').den) (Finset.mem_univ i))
        (Finset.dvd_prod_of_mem (fun j' : κ => ∏ i' : ι, (B.repr (e j' : L) i').den) (Finset.mem_univ j))
    have hint_j : ∀ j : κ, ∃ m : ℤ, (D : ℚ) * B.repr (e j : L) i = (m : ℚ) := by
      intro j
      rcases hdvd j with ⟨q, hq⟩
      refine ⟨(q : ℤ) * (B.repr (e j : L) i).num, ?_⟩
      have hden_ne : ((B.repr (e j : L) i).den : ℚ) ≠ 0 := by exact_mod_cast (B.repr (e j : L) i).pos.ne'
      have hrat : B.repr (e j : L) i = ((B.repr (e j : L) i).num : ℚ) / ((B.repr (e j : L) i).den : ℚ) :=
        (Rat.num_div_den _).symm
      conv_lhs => rw [hrat]
      rw [hq]
      push_cast
      field_simp [hden_ne]
    refine ⟨∑ j : κ, e.repr x j * (hint_j j).choose, ?_⟩
    rw [hcoord]
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg ((e.repr x j : ℚ) * ·) (hint_j j).choose_spec
  refine ⟨D, hD_pos, ?_⟩
  intro p hp hpD hne
  haveI : Fact p.Prime := ⟨hp⟩
  rcases hne with ⟨φemb⟩
  have hD_ne : (D : ZMod p) ≠ 0 := by
    intro h0
    exact hpD ((ZMod.natCast_eq_zero_iff D p).mp h0)
  let extendHom : (R₀ →+* ZMod p) → (NumberField.RingOfIntegers L →+* ZMod p) := fun φ =>
    { toFun := fun x => (D : ZMod p)⁻¹ * φ ⟨(D : L) * (x : L), hD_mul_mem x⟩
      map_one' := by
        have h1 : (⟨(D : L) * ((1 : NumberField.RingOfIntegers L) : L), hD_mul_mem 1⟩ : R₀) = (D : R₀) := by
          ext; simp
        rw [h1, map_natCast, inv_mul_cancel₀ hD_ne]
      map_zero' := by
        have h0 : (⟨(D : L) * ((0 : NumberField.RingOfIntegers L) : L), hD_mul_mem 0⟩ : R₀) = 0 := by
          ext; simp
        rw [h0, map_zero, mul_zero]
      map_add' := fun x y => by
        have hadd : (⟨(D : L) * ((x + y : NumberField.RingOfIntegers L) : L), hD_mul_mem (x + y)⟩ : R₀) =
            ⟨(D : L) * (x : L), hD_mul_mem x⟩ + ⟨(D : L) * (y : L), hD_mul_mem y⟩ := by
          ext; simp [mul_add]
        rw [hadd, map_add, mul_add]
      map_mul' := fun x y => by
        have hprod : (D : R₀) * ⟨(D : L) * ((x * y : NumberField.RingOfIntegers L) : L), hD_mul_mem (x * y)⟩ =
            ⟨(D : L) * (x : L), hD_mul_mem x⟩ * ⟨(D : L) * (y : L), hD_mul_mem y⟩ := by
          apply Subtype.ext
          change (D : L) * ((D : L) * ((x * y : NumberField.RingOfIntegers L) : L)) =
            ((D : L) * (x : L)) * ((D : L) * (y : L))
          have hm : ((x * y : NumberField.RingOfIntegers L) : L) = (x : L) * (y : L) := by simp
          rw [hm]; ring
        have hφ := congrArg φ hprod
        rw [map_mul, map_mul, map_natCast] at hφ
        have hmul := congrArg (fun z : ZMod p => (D : ZMod p)⁻¹ * (D : ZMod p)⁻¹ * z) hφ
        calc (D : ZMod p)⁻¹ * φ ⟨(D : L) * ((x * y : NumberField.RingOfIntegers L) : L), hD_mul_mem (x * y)⟩
            = (D : ZMod p)⁻¹ * (D : ZMod p)⁻¹ *
                ((D : ZMod p) * φ ⟨(D : L) * ((x * y : NumberField.RingOfIntegers L) : L), hD_mul_mem (x * y)⟩) := by
              rw [← mul_assoc, mul_assoc (D : ZMod p)⁻¹, inv_mul_cancel₀ hD_ne, mul_one]
          _ = (D : ZMod p)⁻¹ * (D : ZMod p)⁻¹ *
                (φ ⟨(D : L) * (x : L), hD_mul_mem x⟩ * φ ⟨(D : L) * (y : L), hD_mul_mem y⟩) := hmul
          _ = ((D : ZMod p)⁻¹ * φ ⟨(D : L) * (x : L), hD_mul_mem x⟩) *
                ((D : ZMod p)⁻¹ * φ ⟨(D : L) * (y : L), hD_mul_mem y⟩) := by ring }
  have hext_inj : Function.Injective extendHom := by
    intro φ₁ φ₂ hEq
    ext x
    let xO : NumberField.RingOfIntegers L := ⟨x.val, hR₀_int x.val x.property⟩
    have hval := congrArg (fun f : NumberField.RingOfIntegers L →+* ZMod p => f xO) hEq
    have hDx : (⟨(D : L) * (xO : L), hD_mul_mem xO⟩ : R₀) = (D : R₀) * x := by
      apply Subtype.ext
      change (D : L) * x.val = (D : L) * x.val
      rfl
    change (D : ZMod p)⁻¹ * φ₁ ⟨(D : L) * (xO : L), hD_mul_mem xO⟩ =
      (D : ZMod p)⁻¹ * φ₂ ⟨(D : L) * (xO : L), hD_mul_mem xO⟩ at hval
    rw [hDx, map_mul, map_mul, map_natCast, map_natCast, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ hD_ne, one_mul, one_mul] at hval
    exact hval
  have hker_inj : Function.Injective (fun ψ : NumberField.RingOfIntegers L →+* ZMod p => RingHom.ker ψ) := by
    intro ψ₁ ψ₂ hEq
    dsimp only at hEq
    ext x
    let n : ℕ := (ψ₁ x).val
    have hmem : x - (n : NumberField.RingOfIntegers L) ∈ RingHom.ker ψ₁ := by
      rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    rw [hEq, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero] at hmem
    exact hmem.symm
  let f : Fin (Module.finrank ℚ L) ↪ Ideal (NumberField.RingOfIntegers L) :=
    ⟨fun k => RingHom.ker (extendHom (φemb k)),
      hker_inj.comp (hext_inj.comp φemb.injective)⟩
  refine ⟨f, ?_⟩
  intro k
  let ψ := extendHom (φemb k)
  have hsurj : Function.Surjective ψ := by
    intro z
    refine ⟨(z.val : NumberField.RingOfIntegers L), ?_⟩
    rw [map_natCast, ZMod.natCast_zmod_val]
  let eQ : (NumberField.RingOfIntegers L ⧸ RingHom.ker ψ) ≃+* ZMod p :=
    RingHom.quotientKerEquivOfSurjective hsurj
  have hmax : (RingHom.ker ψ).IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    exact eQ.toMulEquiv.isField (Field.toIsField (ZMod p))
  refine ⟨hmax.isPrime, ?_⟩
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  change Nat.card (NumberField.RingOfIntegers L ⧸ RingHom.ker ψ) = p
  rw [Nat.card_congr eQ.toEquiv, Nat.card_zmod]

lemma irreducible_X_pow_sub_C_of_no_root {F : Type*} [Field F] [CharZero F]
    {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : F} (hζ : IsPrimitiveRoot ζ ℓ)
    {a : F} (ha : a ≠ 0) (hno : ∀ x : F, x ^ ℓ ≠ a) :
    Irreducible (Polynomial.X ^ ℓ - Polynomial.C a) := by
  let P : Polynomial F := Polynomial.X ^ ℓ - Polynomial.C a
  have hPmon : P.Monic := Polynomial.monic_X_pow_sub_C a hℓ.ne_zero
  have hPdeg : P.natDegree = ℓ := Polynomial.natDegree_X_pow_sub_C
  have hPnu : ¬ IsUnit P := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    have := hℓ.two_le
    omega
  rw [irreducible_iff]
  refine ⟨hPnu, ?_⟩
  intro g h hgh
  by_contra hnot
  push_neg at hnot
  rcases hnot with ⟨hgnu, hhnu⟩
  have hg0 : g ≠ 0 := by rintro rfl; rw [zero_mul] at hgh; exact hPmon.ne_zero hgh
  have hh0 : h ≠ 0 := by rintro rfl; rw [mul_zero] at hgh; exact hPmon.ne_zero hgh
  have hgdeg_pos : 0 < g.natDegree := by
    by_contra h0
    have hdeg0 : g.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hg0 hgnu
    exact hgnu (Polynomial.isUnit_C.mpr (Ne.isUnit (by simpa using hg0)))
  have hhdeg_pos : 0 < h.natDegree := by
    by_contra h0
    have hdeg0 : h.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hh0 hhnu
    exact hhnu (Polynomial.isUnit_C.mpr (Ne.isUnit (by simpa using hh0)))
  have hsum_deg : g.natDegree + h.natDegree = ℓ := by
    rw [← Polynomial.natDegree_mul hg0 hh0, ← hgh, hPdeg]
  have hgdeg_lt : g.natDegree < ℓ := by omega
  -- Rescale g to be monic: g₁ = C g.leadingCoeff⁻¹ * g
  let g₁ : Polynomial F := Polynomial.C g.leadingCoeff⁻¹ * g
  have hg1_mon : g₁.Monic := Polynomial.monic_mul_leadingCoeff_inv hg0 |> fun hm => by
    simpa [g₁, mul_comm] using hm
  have hg1_deg : g₁.natDegree = g.natDegree := by
    simp [g₁, Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg0))]
  have hg1_dvd : g₁ ∣ P := ⟨Polynomial.C g.leadingCoeff * h, by
    calc P = g * h := hgh
      _ = (Polynomial.C g.leadingCoeff⁻¹ * Polynomial.C g.leadingCoeff) * (g * h) := by
        rw [← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg0), map_one, one_mul]
      _ = (Polynomial.C g.leadingCoeff⁻¹ * g) * (Polynomial.C g.leadingCoeff * h) := by ring⟩
  -- Work inside K = AlgebraicClosure F
  let K := AlgebraicClosure F
  let ι : F →+* K := algebraMap F K
  have hPmap_deg : (P.map ι).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective ι.injective, Polynomial.degree_eq_natDegree hPmon.ne_zero, hPdeg]
    exact_mod_cast hℓ.ne_zero
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (P.map ι) hPmap_deg
  have hα_pow : α ^ ℓ = ι a := by
    have hr : Polynomial.eval α (Polynomial.X ^ ℓ - Polynomial.C (ι a)) = 0 := by
      simpa [P, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C] using hα
    simpa [sub_eq_zero] using hr
  have hα_ne : α ≠ 0 := by
    intro h0; rw [h0, zero_pow hℓ.ne_zero] at hα_pow
    exact ha (ι.injective (by simpa using hα_pow.symm))
  have hζK : IsPrimitiveRoot (ι ζ) ℓ := hζ.map_of_injective ι.injective
  have hroots_g1 : ∀ r ∈ (g₁.map ι).roots, ∃ j : ℕ, r = (ι ζ) ^ j * α := by
    intro r hr
    have hg1K_dvd : g₁.map ι ∣ P.map ι := Polynomial.map_dvd ι hg1_dvd
    have hP_ne : P.map ι ≠ 0 := (hPmon.map ι).ne_zero
    have hrP : r ∈ (P.map ι).roots := Multiset.mem_of_le (Polynomial.roots.le_of_dvd hP_ne hg1K_dvd) hr
    have hr_pow : r ^ ℓ = ι a := by
      have hev := (Polynomial.mem_roots hP_ne).mp hrP
      have : Polynomial.eval r (Polynomial.X ^ ℓ - Polynomial.C (ι a)) = 0 := by
        simpa [P, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C] using hev
      simpa [sub_eq_zero] using this
    have hdiv_pow : (r / α) ^ ℓ = 1 := by
      rw [div_pow, hr_pow, hα_pow, div_self (map_ne_zero_iff ι ι.injective |>.mpr ha)]
    -- Every ℓ-th root of unity is a power of ι ζ
    have hpow_ex : ∃ j : ℕ, (ι ζ) ^ j = r / α := by
      have : NeZero ℓ := ⟨hℓ.ne_zero⟩
      obtain ⟨j, _, hj⟩ := hζK.eq_pow_of_pow_eq_one hdiv_pow
      exact ⟨j, hj⟩
    rcases hpow_ex with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    rw [hj, div_mul_cancel₀ _ hα_ne]
  have hg1K_mon : (g₁.map ι).Monic := hg1_mon.map ι
  have hg1K_splits : (g₁.map ι).Splits := IsAlgClosed.splits (g₁.map ι)
  have hg1K_eq : g₁.map ι = ((g₁.map ι).roots.map (fun r => Polynomial.X - Polynomial.C r)).prod := by
    have hcard : (g₁.map ι).roots.card = (g₁.map ι).natDegree := hg1K_splits.natDegree_eq_card_roots.symm
    exact (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hg1K_mon hcard).symm
  have hconst_eval : ι (g₁.coeff 0) = (-1 : K) ^ (g₁.map ι).roots.card * (g₁.map ι).roots.prod := by
    have h0 := congrArg (Polynomial.eval 0) hg1K_eq
    simp only [Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.eval_multiset_prod,
      Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, zero_sub] at h0
    rw [h0]
    have hneg : ((g₁.map ι).roots.map (fun r => -r)).prod =
        (-1 : K) ^ (g₁.map ι).roots.card * (g₁.map ι).roots.prod := by
      induction (g₁.map ι).roots using Multiset.induction_on with
      | empty => simp
      | cons r s ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih, pow_succ]
        ring
    exact hneg
  -- Factor out powers of ι ζ from roots.prod
  have hprod_roots : ∃ k : ℕ, (g₁.map ι).roots.prod = (ι ζ) ^ k * α ^ (g₁.map ι).roots.card := by
    have hgen : ∀ s : Multiset K, (∀ r ∈ s, ∃ j : ℕ, r = (ι ζ) ^ j * α) →
        ∃ k : ℕ, s.prod = (ι ζ) ^ k * α ^ s.card := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | cons r t ih =>
        rcases hs r (Multiset.mem_cons_self r t) with ⟨j, rfl⟩
        rcases ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx)) with ⟨k, hk⟩
        refine ⟨j + k, ?_⟩
        rw [Multiset.prod_cons, hk, Multiset.card_cons, pow_add, pow_succ]
        ring
    exact hgen (g₁.map ι).roots hroots_g1
  rcases hprod_roots with ⟨k, hk⟩
  have hcard_eq : (g₁.map ι).roots.card = g.natDegree := by
    rw [← hg1_deg, ← Polynomial.natDegree_map_eq_of_injective ι.injective]
    exact hg1K_splits.natDegree_eq_card_roots.symm
  rw [hk, hcard_eq] at hconst_eval
  let c : F := g₁.coeff 0 / ((-1 : F) ^ g.natDegree * ζ ^ k)
  have hden_ne : (-1 : F) ^ g.natDegree * ζ ^ k ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (hζ.ne_zero hℓ.ne_zero))
  have hc_map : ι c = α ^ g.natDegree := by
    simp only [c, map_div₀, map_mul, map_pow, map_neg, map_one, hconst_eval]
    have hdenK : (-1 : K) ^ g.natDegree * (ι ζ) ^ k ≠ 0 := by
      have : ι ((-1 : F) ^ g.natDegree * ζ ^ k) ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hden_ne
      simpa using this
    rw [← mul_assoc, mul_div_cancel_left₀ _ hdenK]
  have hc_pow : c ^ ℓ = a ^ g.natDegree := by
    apply ι.injective
    rw [map_pow, map_pow, hc_map, ← pow_mul, mul_comm, pow_mul, hα_pow]
  have hcop : Nat.Coprime g.natDegree ℓ :=
    ((hℓ.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hgdeg_pos hgdeg_lt)).symm
  let x : ℤ := Nat.gcdA g.natDegree ℓ
  let y : ℤ := Nat.gcdB g.natDegree ℓ
  have hbez : (g.natDegree : ℤ) * x + (ℓ : ℤ) * y = 1 := by
    have h1 := Nat.gcd_eq_gcd_ab g.natDegree ℓ
    rw [hcop.gcd_eq_one] at h1
    simpa [x, y] using h1.symm
  have hc_ne : c ≠ 0 := by
    intro h0; rw [h0, zero_pow hℓ.ne_zero] at hc_pow
    exact pow_ne_zero _ ha hc_pow.symm
  let w : F := c ^ x * a ^ y
  have hw_pow : w ^ ℓ = a := by
    calc w ^ ℓ = (c ^ x) ^ (ℓ : ℤ) * (a ^ y) ^ (ℓ : ℤ) := by
          simp only [w, mul_pow, zpow_natCast]
      _ = (c ^ (ℓ : ℤ)) ^ x * a ^ ((ℓ : ℤ) * y) := by
          rw [← zpow_mul, ← zpow_mul, mul_comm x (ℓ : ℤ), zpow_mul, mul_comm y (ℓ : ℤ)]
      _ = (a ^ (g.natDegree : ℤ)) ^ x * a ^ ((ℓ : ℤ) * y) := by
          rw [zpow_natCast, hc_pow, zpow_natCast]
      _ = a ^ ((g.natDegree : ℤ) * x + (ℓ : ℤ) * y) := by
          rw [← zpow_mul, ← zpow_add₀ ha]
      _ = a := by rw [hbez, zpow_one]
  exact hno w hw_pow

lemma exists_prim_root_algClosure (ℓ : ℕ) (hℓ : ℓ.Prime) :
    ∃ ζ : AlgebraicClosure ℚ, IsPrimitiveRoot ζ ℓ := by
  have hdeg : (Polynomial.cyclotomic ℓ (AlgebraicClosure ℚ)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.cyclotomic_ne_zero ℓ _),
      Polynomial.natDegree_cyclotomic, Nat.totient_prime hℓ]
    have := hℓ.two_le
    exact_mod_cast (by omega : ℓ - 1 ≠ 0)
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic ℓ (AlgebraicClosure ℚ)) hdeg
  haveI : NeZero (ℓ : AlgebraicClosure ℚ) := ⟨by exact_mod_cast hℓ.ne_zero⟩
  exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff).mp hζ⟩

lemma kummer_cyclotomic_no_root {ℓ : ℕ} (hℓ : ℓ.Prime)
    {ζ : AlgebraicClosure ℚ} (hζ : IsPrimitiveRoot ζ ℓ)
    {u : ℚ} (hu0 : u ≠ 0) (hu : ∀ q : ℚ, q ^ ℓ ≠ u) :
    let K₀ : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.adjoin ℚ {ζ}
    ∀ x : K₀, x ^ ℓ ≠ algebraMap ℚ K₀ u := by
  intro K₀ x hx
  have hζ_int : IsIntegral ℚ ζ := by
    refine ⟨Polynomial.cyclotomic ℓ ℚ, Polynomial.cyclotomic.monic ℓ ℚ, ?_⟩
    rw [← Polynomial.eval_map, Polynomial.map_cyclotomic]
    exact hζ.isRoot_cyclotomic hℓ.pos
  have hmin : minpoly ℚ ζ = Polynomial.cyclotomic ℓ ℚ := by
    apply (minpoly.eq_of_irreducible_of_monic (Polynomial.cyclotomic.irreducible_rat hℓ.pos) _
      (Polynomial.cyclotomic.monic ℓ ℚ)).symm
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
    exact hζ.isRoot_cyclotomic hℓ.pos
  have hfin : Module.finrank ℚ K₀ = ℓ - 1 := by
    have h1 := IntermediateField.adjoin.finrank hζ_int
    rw [hmin, Polynomial.natDegree_cyclotomic, Nat.totient_prime hℓ] at h1
    exact h1
  have : FiniteDimensional ℚ K₀ := (IntermediateField.adjoin.powerBasis hζ_int).finite
  have hnorm : (Algebra.norm ℚ x) ^ ℓ = u ^ (ℓ - 1) := by
    rw [← map_pow, hx, Algebra.norm_algebraMap, hfin]
  have hnx_ne : Algebra.norm ℚ x ≠ 0 := by
    intro h0; rw [h0, zero_pow hℓ.ne_zero] at hnorm
    exact pow_ne_zero _ hu0 hnorm.symm
  have hq : (u / Algebra.norm ℚ x) ^ ℓ = u := by
    have hpow : u ^ ℓ = u ^ (ℓ - 1) * u := by
      have hsub : ℓ = (ℓ - 1) + 1 := by have := hℓ.two_le; omega
      conv_lhs => rw [hsub, pow_succ]
    rw [div_pow, hnorm, hpow, mul_div_cancel_left₀ _ (pow_ne_zero _ hu0)]
  exact hu (u / Algebra.norm ℚ x) hq

lemma kummer_step2_no_root {ℓ : ℕ} (hℓ : ℓ.Prime)
    {ζ α : AlgebraicClosure ℚ} (hζ : IsPrimitiveRoot ζ ℓ)
    {u v : ℚ} (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hu : ∀ q : ℚ, q ^ ℓ ≠ u)
    (hα : α ^ ℓ = algebraMap ℚ (AlgebraicClosure ℚ) u)
    (huv : ∀ c : ℕ, ∀ q : ℚ, q ^ ℓ ≠ v / u ^ c) :
    let K₀ : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.adjoin ℚ {ζ}
    let K₁ : IntermediateField K₀ (AlgebraicClosure ℚ) := IntermediateField.adjoin K₀ {α}
    ∀ y : K₁, y ^ ℓ ≠ algebraMap ℚ K₁ v := by
  intro K₀ K₁ y hy
  let ζ₀ : K₀ := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
  have hζ₀ : IsPrimitiveRoot ζ₀ ℓ := by
    have hinj : Function.Injective (algebraMap K₀ (AlgebraicClosure ℚ)) := Subtype.val_injective
    exact (IsPrimitiveRoot.map_iff_of_injective hinj).mp hζ
  have huK0 : ∀ x : K₀, x ^ ℓ ≠ algebraMap ℚ K₀ u := kummer_cyclotomic_no_root hℓ hζ hu0 hu
  have huK0_ne : algebraMap ℚ K₀ u ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ K₀).injective).mpr hu0
  have hirr : Irreducible (Polynomial.X ^ ℓ - Polynomial.C (algebraMap ℚ K₀ u)) :=
    irreducible_X_pow_sub_C_of_no_root hℓ hζ₀ huK0_ne huK0
  have hα_int : IsIntegral K₀ α := by
    refine ⟨Polynomial.X ^ ℓ - Polynomial.C (algebraMap ℚ K₀ u),
      Polynomial.monic_X_pow_sub_C _ hℓ.ne_zero, ?_⟩
    simp [hα]
  have hminα : minpoly K₀ α = Polynomial.X ^ ℓ - Polynomial.C (algebraMap ℚ K₀ u) := by
    apply (minpoly.eq_of_irreducible_of_monic hirr (by simp [hα])
      (Polynomial.monic_X_pow_sub_C _ hℓ.ne_zero)).symm
  let pb₁ := IntermediateField.adjoin.powerBasis hα_int
  let α₁ : K₁ := pb₁.gen
  let ζ₁ : K₁ := algebraMap K₀ K₁ ζ₀
  have hpb₁_dim : pb₁.dim = ℓ := by
    change (minpoly K₀ α).natDegree = ℓ
    rw [hminα, Polynomial.natDegree_X_pow_sub_C]
  have hα₁_val : (α₁ : AlgebraicClosure ℚ) = α := rfl
  have hα₁_pow : α₁ ^ ℓ = algebraMap ℚ K₁ u := by
    apply Subtype.ext
    rw [Subalgebra.coe_pow, hα₁_val, hα]
    rfl
  have hζ₁_pow : ζ₁ ^ ℓ = 1 := by
    rw [← map_pow, hζ₀.pow_eq_one, map_one]
  -- Define the K₀-automorphism σ : K₁ →ₐ[K₀] K₁ sending α₁ ↦ ζ₁ * α₁
  have hmin_gen : minpoly K₀ pb₁.gen = Polynomial.X ^ ℓ - Polynomial.C (algebraMap ℚ K₀ u) := by
    have heq : minpoly K₀ pb₁.gen = minpoly K₀ α :=
      (minpoly.algHom_eq (IntermediateField.val K₁) Subtype.val_injective pb₁.gen).symm
    rw [heq, hminα]
  have hroot_ζα : Polynomial.aeval (ζ₁ * α₁) (minpoly K₀ pb₁.gen) = 0 := by
    rw [hmin_gen]
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, mul_pow, hζ₁_pow,
      one_mul, hα₁_pow]
    change algebraMap ℚ K₁ u - algebraMap K₀ K₁ (algebraMap ℚ K₀ u) = 0
    rw [← IsScalarTower.algebraMap_apply ℚ K₀ K₁, sub_self]
  let σ : K₁ →ₐ[K₀] K₁ := pb₁.lift (ζ₁ * α₁) hroot_ζα
  have hσα : σ α₁ = ζ₁ * α₁ := pb₁.lift_gen _ _
  have hy_ne : y ≠ 0 := by
    intro h0; rw [h0, zero_pow hℓ.ne_zero] at hy
    exact hv0 ((algebraMap ℚ K₁).injective (by simpa using hy.symm))
  have hσy_pow : (σ y / y) ^ ℓ = 1 := by
    rw [div_pow, ← map_pow, hy]
    have hσv : σ (algebraMap ℚ K₁ v) = algebraMap ℚ K₁ v := by
      rw [IsScalarTower.algebraMap_apply ℚ K₀ K₁, AlgHom.commutes]
    rw [hσv, div_self ((map_ne_zero_iff _ (algebraMap ℚ K₁).injective).mpr hv0)]
  have hζ₁ : IsPrimitiveRoot ζ₁ ℓ := hζ₀.map_of_injective (algebraMap K₀ K₁).injective
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  obtain ⟨c, _, hc⟩ := hζ₁.eq_pow_of_pow_eq_one hσy_pow
  -- γ = y / α₁^c is fixed by σ
  have hα₁_ne : α₁ ≠ 0 := by
    intro h0; rw [h0, zero_pow hℓ.ne_zero] at hα₁_pow
    exact hu0 ((algebraMap ℚ K₁).injective (by simpa using hα₁_pow.symm))
  let γ : K₁ := y / α₁ ^ c
  have hσγ : σ γ = γ := by
    simp only [γ, map_div₀, map_pow, hσα, mul_pow]
    have hσy : σ y = ζ₁ ^ c * y := by
      rw [hc, div_mul_cancel₀ _ hy_ne]
    rw [hσy, mul_div_mul_left _ _ (pow_ne_zero c (hζ₁.ne_zero hℓ.ne_zero))]
  -- Since σ(∑ c_j α₁^j) = ∑ (c_j ζ₀^j) α₁^j, σ(γ) = γ implies γ ∈ K₀
  have hγ_sum : γ = ∑ j : Fin pb₁.dim, pb₁.basis.repr γ j • α₁ ^ (j : ℕ) := by
    conv_lhs => rw [← pb₁.basis.sum_repr γ]
    apply Finset.sum_congr rfl
    intro j _; rw [pb₁.basis_eq_pow]
  have hσ_sum : σ γ = ∑ j : Fin pb₁.dim, (pb₁.basis.repr γ j * ζ₀ ^ (j : ℕ)) • α₁ ^ (j : ℕ) := by
    conv_lhs => rw [hγ_sum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, AlgHom.commutes, map_pow, hσα, mul_pow,
      map_mul, map_pow]
    change algebraMap K₀ K₁ (pb₁.basis.repr γ j) * (ζ₁ ^ (j : ℕ) * α₁ ^ (j : ℕ)) =
      algebraMap K₀ K₁ (pb₁.basis.repr γ j) * ζ₁ ^ (j : ℕ) * α₁ ^ (j : ℕ)
    ring
  have hcoeff_eq : ∀ j : Fin pb₁.dim, pb₁.basis.repr γ j * ζ₀ ^ (j : ℕ) = pb₁.basis.repr γ j := by
    intro j
    have h1 := congrArg (fun z => pb₁.basis.repr z j) (hσγ.symm.trans hσ_sum)
    have h2 : pb₁.basis.repr (∑ k : Fin pb₁.dim, (pb₁.basis.repr γ k * ζ₀ ^ (k : ℕ)) • α₁ ^ (k : ℕ)) j =
        pb₁.basis.repr γ j * ζ₀ ^ (j : ℕ) := by
      have hconv : (∑ k : Fin pb₁.dim, (pb₁.basis.repr γ k * ζ₀ ^ (k : ℕ)) • α₁ ^ (k : ℕ)) =
          ∑ k : Fin pb₁.dim, (pb₁.basis.repr γ k * ζ₀ ^ (k : ℕ)) • pb₁.basis k := by
        apply Finset.sum_congr rfl; intro k _; rw [pb₁.basis_eq_pow]
      rw [hconv]
      exact congrFun (pb₁.basis.repr_sum_self _) j
    exact h2.symm.trans h1.symm
  have hcoeff_zero : ∀ j : Fin pb₁.dim, j.val ≠ 0 → pb₁.basis.repr γ j = 0 := by
    intro j hj
    have hlt : j.val < ℓ := by rw [← hpb₁_dim]; exact j.isLt
    have hζ_ne1 : ζ₀ ^ (j : ℕ) ≠ 1 := by
      intro h1
      have hdvd := hζ₀.dvd_of_pow_eq_one j.val h1
      exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hj) hlt hdvd
    have hmul0 : pb₁.basis.repr γ j * (ζ₀ ^ (j : ℕ) - 1) = 0 := by
      rw [mul_sub, mul_one, hcoeff_eq j, sub_self]
    exact (mul_eq_zero.mp hmul0).resolve_right (sub_ne_zero.mpr hζ_ne1)
  have hdim_pos : 0 < pb₁.dim := by rw [hpb₁_dim]; exact hℓ.pos
  let j0 : Fin pb₁.dim := ⟨0, hdim_pos⟩
  have hγ_eq_c0 : γ = algebraMap K₀ K₁ (pb₁.basis.repr γ j0) := by
    conv_lhs => rw [hγ_sum]
    rw [Finset.sum_eq_single j0]
    · rw [Algebra.smul_def]
      change algebraMap K₀ K₁ (pb₁.basis.repr γ j0) * α₁ ^ 0 = algebraMap K₀ K₁ (pb₁.basis.repr γ j0)
      rw [pow_zero, mul_one]
    · intro j _ hne
      have hj0 : j.val ≠ 0 := fun h => hne (Fin.ext h)
      rw [hcoeff_zero j hj0, zero_smul]
    · intro h; exact absurd (Finset.mem_univ j0) h
  have hc0_pow : (pb₁.basis.repr γ j0) ^ ℓ = algebraMap ℚ K₀ (v / u ^ c) := by
    apply (algebraMap K₀ K₁).injective
    rw [map_pow, ← hγ_eq_c0, ← IsScalarTower.algebraMap_apply ℚ K₀ K₁]
    simp only [γ, div_pow, hy, map_div₀, map_pow]
    rw [← pow_mul, mul_comm c ℓ, pow_mul, hα₁_pow]
  have hvu_ne : v / u ^ c ≠ 0 := div_ne_zero hv0 (pow_ne_zero c hu0)
  exact kummer_cyclotomic_no_root hℓ hζ hvu_ne (huv c) (pb₁.basis.repr γ j0) hc0_pow

lemma zmod_prim_root_of_modEq {ℓ p : ℕ} (hℓ : ℓ.Prime) (hp : p.Prime) (hmod : p ≡ 1 [MOD ℓ]) :
    ∃ ω₀ : (ZMod p)ˣ, orderOf ω₀ = ℓ := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hdvd : ℓ ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units]
    have h1le : 1 ≤ p := hp.one_le
    exact (Nat.modEq_iff_dvd' h1le).mp hmod.symm
  exact exists_prime_orderOf_dvd_card ℓ hdvd

lemma kummer1_splitting_of_basis
    (L : Type) [Field L] [NumberField L]
    {ℓ : ℕ} (hℓ : ℓ.Prime) {u : ℤ}
    (hfinrank : Module.finrank ℚ L = ℓ * (ℓ - 1))
    (B : Module.Basis (Fin (ℓ - 1) × Fin ℓ) ℚ L)
    (ζ₁ α₁ : L)
    (hB_apply : ∀ idx : Fin (ℓ - 1) × Fin ℓ, B idx = ζ₁ ^ idx.1.val * α₁ ^ idx.2.val)
    (hζ₁_pow : ζ₁ ^ ℓ = 1)
    (hζ₁_sum : ∑ i ∈ Finset.range ℓ, ζ₁ ^ i = 0)
    (hα₁_pow : α₁ ^ ℓ = (u : L))
    {ε : ℝ} (hε : 0 < ε) :
    let S₁ : Set ℕ := {p | p.Prime ∧ p ≡ 1 [MOD ℓ] ∧ ∃ r : ZMod p, r ≠ 0 ∧ r ^ ℓ = (u : ZMod p)}
    ∃ δ > 0, ∀ s ∈ Set.Ioo (1 : ℝ) (1 + δ),
      (s - 1) * ∑' n : ℕ, (if n.Prime ∧ n ∈ S₁ then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
        ((ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹ + ε := by
  intro S₁
  let isIntCoord : L → Prop := fun x => ∀ idx, ∃ m : ℤ, B.repr x idx = (m : ℚ)
  have hIC_zero : isIntCoord 0 := fun idx => ⟨0, by simp⟩
  have hIC_add : ∀ x y, isIntCoord x → isIntCoord y → isIntCoord (x + y) := by
    intro x y hx hy idx
    rcases hx idx with ⟨m, hm⟩; rcases hy idx with ⟨n, hn⟩
    exact ⟨m + n, by rw [map_add, Finsupp.add_apply, hm, hn]; push_cast; rfl⟩
  have hIC_neg : ∀ x, isIntCoord x → isIntCoord (-x) := by
    intro x hx idx
    rcases hx idx with ⟨m, hm⟩
    exact ⟨-m, by rw [map_neg, Finsupp.neg_apply, hm]; push_cast; rfl⟩
  have hIC_zsmul : ∀ (m : ℤ) (x : L), isIntCoord x → isIntCoord ((m : L) * x) := by
    intro m x hx idx
    rcases hx idx with ⟨n, hn⟩
    have hsm : (m : L) * x = (m : ℚ) • x := by rw [Algebra.smul_def]; simp
    exact ⟨m * n, by rw [hsm, map_smul, Finsupp.smul_apply, smul_eq_mul, hn]; push_cast; rfl⟩
  have hIC_basis : ∀ idx, isIntCoord (B idx) := by
    intro idx idx'
    rw [B.repr_self]
    by_cases h : idx = idx'
    · subst h; exact ⟨1, by simp⟩
    · exact ⟨0, by rw [Finsupp.single_eq_of_ne (Ne.symm h)]; simp⟩
  have hIC_one : isIntCoord 1 := by
    have h00 : B (⟨0, by have := hℓ.two_le; omega⟩, ⟨0, hℓ.pos⟩) = 1 := by
      rw [hB_apply]; simp
    rw [← h00]; exact hIC_basis _
  have hIC_sum : ∀ {α' : Type} (s : Finset α') (g : α' → L), (∀ a ∈ s, isIntCoord (g a)) →
      isIntCoord (∑ a ∈ s, g a) := by
    intro α' s g hg
    induction s using Finset.induction_on with
    | empty => simpa using hIC_zero
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact hIC_add _ _ (hg a (Finset.mem_insert_self a t)) (ih (fun b hb => hg b (Finset.mem_insert_of_mem hb)))
  have hIC_pow : ∀ k m : ℕ, isIntCoord (ζ₁ ^ k * α₁ ^ m) := by
    intro k m
    have hk : ζ₁ ^ k = ζ₁ ^ (k % ℓ) := by
      conv_lhs => rw [← Nat.div_add_mod k ℓ, pow_add, pow_mul, hζ₁_pow, one_pow, one_mul]
    have hm : α₁ ^ m = ((u ^ (m / ℓ) : ℤ) : L) * α₁ ^ (m % ℓ) := by
      conv_lhs => rw [← Nat.div_add_mod m ℓ, pow_add, pow_mul, hα₁_pow]
      push_cast; rfl
    rw [hk, hm]
    have hrearr : ζ₁ ^ (k % ℓ) * (((u ^ (m / ℓ) : ℤ) : L) * α₁ ^ (m % ℓ)) =
        ((u ^ (m / ℓ) : ℤ) : L) * (ζ₁ ^ (k % ℓ) * α₁ ^ (m % ℓ)) := by ring
    rw [hrearr]
    apply hIC_zsmul
    have hklt : k % ℓ < ℓ := Nat.mod_lt k hℓ.pos
    have hmlt : m % ℓ < ℓ := Nat.mod_lt m hℓ.pos
    by_cases hkl : k % ℓ < ℓ - 1
    · have heq : ζ₁ ^ (k % ℓ) * α₁ ^ (m % ℓ) = B (⟨k % ℓ, hkl⟩, ⟨m % ℓ, hmlt⟩) := by
        rw [hB_apply]
      rw [heq]; exact hIC_basis _
    · have hkeq : k % ℓ = ℓ - 1 := by have := hℓ.two_le; omega
      have hζlast : ζ₁ ^ (ℓ - 1) = -(∑ t ∈ Finset.range (ℓ - 1), ζ₁ ^ t) := by
        have hsplit : Finset.range ℓ = insert (ℓ - 1) (Finset.range (ℓ - 1)) := by
          have h1 : ℓ = (ℓ - 1) + 1 := by have := hℓ.two_le; omega
          conv_lhs => rw [h1, Finset.range_add_one]
        rw [hsplit, Finset.sum_insert (by simp)] at hζ₁_sum
        exact eq_neg_of_add_eq_zero_left hζ₁_sum
      rw [hkeq, hζlast, neg_mul, Finset.sum_mul]
      apply hIC_neg
      apply hIC_sum
      intro t ht
      have htlt : t < ℓ - 1 := Finset.mem_range.mp ht
      have heq : ζ₁ ^ t * α₁ ^ (m % ℓ) = B (⟨t, htlt⟩, ⟨m % ℓ, hmlt⟩) := by
        rw [hB_apply]
      rw [heq]; exact hIC_basis _
  have hIC_mul : ∀ x y, isIntCoord x → isIntCoord y → isIntCoord (x * y) := by
    intro x y hx hy
    have hx_eq : x = ∑ i, (((B.repr x i).num : ℤ) : L) * B i := by
      conv_lhs => rw [← B.sum_repr x]
      apply Finset.sum_congr rfl
      intro i _
      rcases hx i with ⟨m, hm⟩
      rw [hm, Rat.num_intCast, Algebra.smul_def]; simp
    have hy_eq : y = ∑ j, (((B.repr y j).num : ℤ) : L) * B j := by
      conv_lhs => rw [← B.sum_repr y]
      apply Finset.sum_congr rfl
      intro j _
      rcases hy j with ⟨n, hn⟩
      rw [hn, Rat.num_intCast, Algebra.smul_def]; simp
    rw [hx_eq, hy_eq, Finset.sum_mul]
    apply hIC_sum; intro i _
    rw [Finset.mul_sum]
    apply hIC_sum; intro j _
    have hrearr : (((B.repr x i).num : ℤ) : L) * B i * ((((B.repr y j).num : ℤ) : L) * B j) =
        (((B.repr x i).num * (B.repr y j).num : ℤ) : L) * (B i * B j) := by
      push_cast; ring
    rw [hrearr]
    apply hIC_zsmul
    rw [hB_apply i, hB_apply j]
    have hmul : ζ₁ ^ i.1.val * α₁ ^ i.2.val * (ζ₁ ^ j.1.val * α₁ ^ j.2.val) =
        ζ₁ ^ (i.1.val + j.1.val) * α₁ ^ (i.2.val + j.2.val) := by
      rw [pow_add, pow_add]; ring
    rw [hmul]
    exact hIC_pow _ _
  let R₀ : Subring L :=
    { carrier := {x | isIntCoord x}
      mul_mem' := fun hx hy => hIC_mul _ _ hx hy
      one_mem' := hIC_one
      add_mem' := fun hx hy => hIC_add _ _ hx hy
      zero_mem' := hIC_zero
      neg_mem' := fun hx => hIC_neg _ hx }
  have hζ₁_intZ : IsIntegral ℤ ζ₁ :=
    ⟨Polynomial.X ^ ℓ - 1, Polynomial.monic_X_pow_sub_C 1 hℓ.ne_zero, by simp [hζ₁_pow]⟩
  have hα₁_intZ : IsIntegral ℤ α₁ :=
    ⟨Polynomial.X ^ ℓ - Polynomial.C u, Polynomial.monic_X_pow_sub_C u hℓ.ne_zero,
      by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, eq_intCast, hα₁_pow, sub_self]⟩
  have hR₀_int : ∀ x ∈ R₀, IsIntegral ℤ x := by
    intro x hx
    have hx_eq : x = ∑ i, (((B.repr x i).num : ℤ) : L) * B i := by
      conv_lhs => rw [← B.sum_repr x]
      apply Finset.sum_congr rfl
      intro i _
      rcases hx i with ⟨m, hm⟩
      rw [hm, Rat.num_intCast, Algebra.smul_def]; simp
    rw [hx_eq]
    have hmem : (∑ i, (((B.repr x i).num : ℤ) : L) * B i) ∈ (integralClosure ℤ L : Subalgebra ℤ L) := by
      apply Subalgebra.sum_mem
      intro i _
      apply Subalgebra.mul_mem
      · exact Subalgebra.intCast_mem _ _
      · rw [hB_apply i]
        exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hζ₁_intZ _) (Subalgebra.pow_mem _ hα₁_intZ _)
    exact hmem
  obtain ⟨D, hD_pos, hD_spec⟩ := prime_ideals_of_subring_homs L B R₀ hR₀_int (fun _ hx => hx)
  let S₁' : Set ℕ := {p | p ∈ S₁ ∧ ¬ (p ∣ D)}
  have hsplit' : ∀ p ∈ S₁', p.Prime ∧
      ∃ f : Fin (Module.finrank ℚ L) ↪ Ideal (NumberField.RingOfIntegers L),
        ∀ k, (f k).IsPrime ∧ Ideal.absNorm (f k) = p := by
    intro p ⟨⟨hp, hmod, r, hr0, hrpow⟩, hpD⟩
    refine ⟨hp, hD_spec p hp hpD ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨ω₀, hω₀⟩ := zmod_prim_root_of_modEq hℓ hp hmod
    let mkHom : ∀ (ω r' : ZMod p), (∑ i ∈ Finset.range ℓ, ω ^ i = 0) → ω ^ ℓ = 1 → r' ^ ℓ = (u : ZMod p) →
        (R₀ →+* ZMod p) := fun ω r' hωsum hωpow hr'pow =>
      let fval : R₀ → ZMod p := fun x =>
        ∑ idx, ((B.repr x.val idx).num : ZMod p) * ω ^ idx.1.val * r' ^ idx.2.val
      have hf_add : ∀ x y : R₀, fval (x + y) = fval x + fval y := by
        intro x y
        simp only [fval, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro idx _
        rcases x.property idx with ⟨m, hm⟩
        rcases y.property idx with ⟨n, hn⟩
        have hxy : B.repr (x.val + y.val) idx = ((m + n : ℤ) : ℚ) := by
          rw [map_add, Finsupp.add_apply, hm, hn]; push_cast; rfl
        change ((B.repr (x.val + y.val) idx).num : ZMod p) * ω ^ idx.1.val * r' ^ idx.2.val = _
        rw [hxy, hm, hn, Rat.num_intCast, Rat.num_intCast, Rat.num_intCast]
        push_cast; ring
      have hf_neg : ∀ x : R₀, fval (-x) = -fval x := by
        intro x
        simp only [fval, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro idx _
        rcases x.property idx with ⟨m, hm⟩
        have hx' : B.repr (-x.val) idx = ((-m : ℤ) : ℚ) := by
          rw [map_neg, Finsupp.neg_apply, hm]; push_cast; rfl
        change ((B.repr (-x.val) idx).num : ZMod p) * ω ^ idx.1.val * r' ^ idx.2.val = _
        rw [hx', hm, Rat.num_intCast, Rat.num_intCast]
        push_cast; ring
      have hf_zsmul : ∀ (m : ℤ) (x : R₀), fval ((m : R₀) * x) = (m : ZMod p) * fval x := by
        intro m x
        simp only [fval, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro idx _
        rcases x.property idx with ⟨n, hn⟩
        have hmx : B.repr ((m : L) * x.val) idx = ((m * n : ℤ) : ℚ) := by
          have hsm : (m : L) * x.val = (m : ℚ) • x.val := by rw [Algebra.smul_def]; simp
          rw [hsm, map_smul, Finsupp.smul_apply, smul_eq_mul, hn]; push_cast; rfl
        change ((B.repr ((m : L) * x.val) idx).num : ZMod p) * ω ^ idx.1.val * r' ^ idx.2.val = _
        rw [hmx, hn, Rat.num_intCast, Rat.num_intCast]
        push_cast; ring
      have hf_sum : ∀ {α' : Type} (s : Finset α') (g : α' → R₀),
          fval (∑ a ∈ s, g a) = ∑ a ∈ s, fval (g a) := by
        intro α' s g
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty, fval]
          apply Finset.sum_eq_zero; intro idx _
          change ((B.repr 0 idx).num : ZMod p) * _ * _ = 0
          simp
        | insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, hf_add, ih]
      have hf_basis : ∀ idx, fval ⟨B idx, hIC_basis idx⟩ = ω ^ idx.1.val * r' ^ idx.2.val := by
        intro idx
        simp only [fval]
        rw [Finset.sum_eq_single idx]
        · simp [B.repr_self]
        · intro idx' _ hne
          rw [B.repr_self, Finsupp.single_eq_of_ne hne]; simp
        · intro h; exact absurd (Finset.mem_univ idx) h
      have hf_pow : ∀ k m : ℕ, fval ⟨ζ₁ ^ k * α₁ ^ m, hIC_pow k m⟩ = ω ^ k * r' ^ m := by
        intro k m
        have hk : ζ₁ ^ k = ζ₁ ^ (k % ℓ) := by
          conv_lhs => rw [← Nat.div_add_mod k ℓ, pow_add, pow_mul, hζ₁_pow, one_pow, one_mul]
        have hm : α₁ ^ m = ((u ^ (m / ℓ) : ℤ) : L) * α₁ ^ (m % ℓ) := by
          conv_lhs => rw [← Nat.div_add_mod m ℓ, pow_add, pow_mul, hα₁_pow]
          push_cast; rfl
        have hωk : ω ^ k = ω ^ (k % ℓ) := by
          conv_lhs => rw [← Nat.div_add_mod k ℓ, pow_add, pow_mul, hωpow, one_pow, one_mul]
        have hr'm : r' ^ m = ((u ^ (m / ℓ) : ℤ) : ZMod p) * r' ^ (m % ℓ) := by
          conv_lhs => rw [← Nat.div_add_mod m ℓ, pow_add, pow_mul, hr'pow]
          push_cast; rfl
        have heq_sub : (⟨ζ₁ ^ k * α₁ ^ m, hIC_pow k m⟩ : R₀) =
            ((u ^ (m / ℓ) : ℤ) : R₀) * ⟨ζ₁ ^ (k % ℓ) * α₁ ^ (m % ℓ), hIC_pow (k % ℓ) (m % ℓ)⟩ := by
          apply Subtype.ext
          change ζ₁ ^ k * α₁ ^ m = ((u ^ (m / ℓ) : ℤ) : L) * (ζ₁ ^ (k % ℓ) * α₁ ^ (m % ℓ))
          rw [hk, hm]; ring
        rw [heq_sub, hf_zsmul, hωk, hr'm]
        have hklt : k % ℓ < ℓ := Nat.mod_lt k hℓ.pos
        have hmlt : m % ℓ < ℓ := Nat.mod_lt m hℓ.pos
        by_cases hkl : k % ℓ < ℓ - 1
        · have heqB : (⟨ζ₁ ^ (k % ℓ) * α₁ ^ (m % ℓ), hIC_pow (k % ℓ) (m % ℓ)⟩ : R₀) =
              ⟨B (⟨k % ℓ, hkl⟩, ⟨m % ℓ, hmlt⟩), hIC_basis _⟩ := by
            apply Subtype.ext
            change ζ₁ ^ (k % ℓ) * α₁ ^ (m % ℓ) = B (⟨k % ℓ, hkl⟩, ⟨m % ℓ, hmlt⟩)
            rw [hB_apply]
          rw [heqB, hf_basis]; ring
        · have hkeq : k % ℓ = ℓ - 1 := by have := hℓ.two_le; omega
          have hζlast : ζ₁ ^ (ℓ - 1) = -(∑ t ∈ Finset.range (ℓ - 1), ζ₁ ^ t) := by
            have hsplit : Finset.range ℓ = insert (ℓ - 1) (Finset.range (ℓ - 1)) := by
              have h1 : ℓ = (ℓ - 1) + 1 := by have := hℓ.two_le; omega
              conv_lhs => rw [h1, Finset.range_add_one]
            rw [hsplit, Finset.sum_insert (by simp)] at hζ₁_sum
            exact eq_neg_of_add_eq_zero_left hζ₁_sum
          have hωlast : ω ^ (ℓ - 1) = -(∑ t ∈ Finset.range (ℓ - 1), ω ^ t) := by
            have hsplit : Finset.range ℓ = insert (ℓ - 1) (Finset.range (ℓ - 1)) := by
              have h1 : ℓ = (ℓ - 1) + 1 := by have := hℓ.two_le; omega
              conv_lhs => rw [h1, Finset.range_add_one]
            rw [hsplit, Finset.sum_insert (by simp)] at hωsum
            exact eq_neg_of_add_eq_zero_left hωsum
          have heq_neg : (⟨ζ₁ ^ (k % ℓ) * α₁ ^ (m % ℓ), hIC_pow (k % ℓ) (m % ℓ)⟩ : R₀) =
              -(∑ t ∈ (Finset.range (ℓ - 1)).attach,
                ⟨B (⟨t.val, Finset.mem_range.mp t.property⟩, ⟨m % ℓ, hmlt⟩), hIC_basis _⟩) := by
            have hsub_eq : R₀.subtype (⟨ζ₁ ^ (k % ℓ) * α₁ ^ (m % ℓ), hIC_pow (k % ℓ) (m % ℓ)⟩ : R₀) =
                R₀.subtype (-(∑ t ∈ (Finset.range (ℓ - 1)).attach,
                  ⟨B (⟨t.val, Finset.mem_range.mp t.property⟩, ⟨m % ℓ, hmlt⟩), hIC_basis _⟩)) := by
              simp only [map_neg, map_sum]
              change ζ₁ ^ (k % ℓ) * α₁ ^ (m % ℓ) = -(∑ t ∈ (Finset.range (ℓ - 1)).attach,
                B (⟨t.val, Finset.mem_range.mp t.property⟩, ⟨m % ℓ, hmlt⟩))
              rw [hkeq, hζlast, neg_mul, Finset.sum_mul]
              congr 1
              rw [← Finset.sum_attach (Finset.range (ℓ - 1)) (fun t => ζ₁ ^ t * α₁ ^ (m % ℓ))]
              apply Finset.sum_congr rfl
              intro t _; rw [hB_apply]
            exact Subtype.ext hsub_eq
          rw [heq_neg, hf_neg, hf_sum]
          have hsum_eval : (∑ t ∈ (Finset.range (ℓ - 1)).attach,
              fval ⟨B (⟨t.val, Finset.mem_range.mp t.property⟩, ⟨m % ℓ, hmlt⟩), hIC_basis _⟩) =
              (∑ t ∈ Finset.range (ℓ - 1), ω ^ t) * r' ^ (m % ℓ) := by
            rw [Finset.sum_mul, ← Finset.sum_attach (Finset.range (ℓ - 1)) (fun t => ω ^ t * r' ^ (m % ℓ))]
            apply Finset.sum_congr rfl
            intro t _; rw [hf_basis]
          rw [hsum_eval, hkeq, hωlast]; ring
      { toFun := fval
        map_one' := by
          have h1 : (1 : R₀) = ⟨ζ₁ ^ 0 * α₁ ^ 0, hIC_pow 0 0⟩ := by ext; simp
          rw [h1, hf_pow]; simp
        map_zero' := by
          simp only [fval]
          apply Finset.sum_eq_zero; intro idx _
          change ((B.repr 0 idx).num : ZMod p) * _ * _ = 0
          simp
        map_add' := hf_add
        map_mul' := fun x y => by
          have hx_eq : x = ∑ i, (((B.repr x.val i).num : ℤ) : R₀) * ⟨B i, hIC_basis i⟩ := by
            apply Subtype.ext
            change R₀.subtype _ = R₀.subtype _
            simp only [map_sum, map_mul, map_intCast]
            change x.val = ∑ i, (((B.repr x.val i).num : ℤ) : L) * B i
            conv_lhs => rw [← B.sum_repr x.val]
            apply Finset.sum_congr rfl
            intro i _
            rcases x.property i with ⟨m, hm⟩
            rw [hm, Rat.num_intCast, Algebra.smul_def]; simp
          have hy_eq : y = ∑ j, (((B.repr y.val j).num : ℤ) : R₀) * ⟨B j, hIC_basis j⟩ := by
            apply Subtype.ext
            change R₀.subtype _ = R₀.subtype _
            simp only [map_sum, map_mul, map_intCast]
            change y.val = ∑ j, (((B.repr y.val j).num : ℤ) : L) * B j
            conv_lhs => rw [← B.sum_repr y.val]
            apply Finset.sum_congr rfl
            intro j _
            rcases y.property j with ⟨n, hn⟩
            rw [hn, Rat.num_intCast, Algebra.smul_def]; simp
          conv_lhs => rw [hx_eq, hy_eq, Finset.sum_mul]
          rw [hf_sum]
          have hRHS : fval x * fval y =
              ∑ i, ∑ j, ((B.repr x.val i).num : ZMod p) * ((B.repr y.val j).num : ZMod p) *
                (ω ^ (i.1.val + j.1.val) * r' ^ (i.2.val + j.2.val)) := by
            dsimp only [fval]
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _
            rw [pow_add, pow_add]; ring
          rw [hRHS]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum, hf_sum]
          apply Finset.sum_congr rfl; intro j _
          have hterm : (((B.repr x.val i).num : ℤ) : R₀) * ⟨B i, hIC_basis i⟩ *
              ((((B.repr y.val j).num : ℤ) : R₀) * ⟨B j, hIC_basis j⟩) =
              (((B.repr x.val i).num * (B.repr y.val j).num : ℤ) : R₀) *
                ⟨ζ₁ ^ (i.1.val + j.1.val) * α₁ ^ (i.2.val + j.2.val), hIC_pow _ _⟩ := by
            apply Subtype.ext
            change (((B.repr x.val i).num : ℤ) : L) * B i *
                ((((B.repr y.val j).num : ℤ) : L) * B j) =
              (((B.repr x.val i).num * (B.repr y.val j).num : ℤ) : L) *
                (ζ₁ ^ (i.1.val + j.1.val) * α₁ ^ (i.2.val + j.2.val))
            rw [hB_apply i, hB_apply j, pow_add, pow_add]; push_cast; ring
          rw [hterm, hf_zsmul, hf_pow]; push_cast; rfl }
    have hω₀_pow : ω₀ ^ ℓ = 1 := by rw [← hω₀]; exact pow_orderOf_eq_one ω₀
    let mkPair : Fin (ℓ - 1) × Fin ℓ → (R₀ →+* ZMod p) := fun ⟨k, j⟩ =>
      let ω : ZMod p := ((ω₀ ^ (k.val + 1) : (ZMod p)ˣ) : ZMod p)
      let r' : ZMod p := ((ω₀ ^ j.val : (ZMod p)ˣ) : ZMod p) * r
      have hωpow : ω ^ ℓ = 1 := by
        have h1 : (ω₀ ^ (k.val + 1)) ^ ℓ = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, hω₀_pow, one_pow]
        simpa [ω] using congrArg Units.val h1
      have hωne1 : ω ≠ 1 := by
        intro h1
        have hu1 : ω₀ ^ (k.val + 1) = 1 := Units.ext (by simpa [ω] using h1)
        have hdvd := orderOf_dvd_of_pow_eq_one hu1
        rw [hω₀] at hdvd
        exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k.val) (by have := k.isLt; have := hℓ.two_le; omega) hdvd
      have hωsum : ∑ i ∈ Finset.range ℓ, ω ^ i = 0 := by
        have hgeom : (ω - 1) * ∑ i ∈ Finset.range ℓ, ω ^ i = ω ^ ℓ - 1 := by
          simpa [mul_comm] using geom_sum_mul ω ℓ
        rw [hωpow, sub_self] at hgeom
        exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hωne1)
      have hr'pow : r' ^ ℓ = (u : ZMod p) := by
        have h1 : ((ω₀ ^ j.val : (ZMod p)ˣ) : ZMod p) ^ ℓ = 1 := by
          have : (ω₀ ^ j.val) ^ ℓ = 1 := by
            rw [← pow_mul, mul_comm, pow_mul, hω₀_pow, one_pow]
          simpa using congrArg Units.val this
        simp only [r', mul_pow, h1, one_mul, hrpow]
      mkHom ω r' hωsum hωpow hr'pow
    have hmkPair_inj : Function.Injective mkPair := by
      rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ hEq
      have hζ_mem : isIntCoord ζ₁ := by simpa using hIC_pow 1 0
      have hα_mem : isIntCoord α₁ := by simpa using hIC_pow 0 1
      have hζ_eval : ∀ k j, mkPair (k, j) ⟨ζ₁, hζ_mem⟩ =
          ((ω₀ ^ (k.val + 1) : (ZMod p)ˣ) : ZMod p) := by
        intro k j
        by_cases h1lt : 1 < ℓ - 1
        · have hB1 : (⟨ζ₁, hζ_mem⟩ : R₀) =
              ⟨B (⟨1, h1lt⟩, ⟨0, hℓ.pos⟩), hIC_basis _⟩ := by
            apply Subtype.ext
            change ζ₁ = B (⟨1, h1lt⟩, ⟨0, hℓ.pos⟩)
            rw [hB_apply]; simp
          rw [hB1]
          change ∑ idx, _ = _
          rw [Finset.sum_eq_single (⟨1, h1lt⟩, ⟨0, hℓ.pos⟩)]
          · simp [B.repr_self]
          · intro idx' _ hne; rw [B.repr_self, Finsupp.single_eq_of_ne hne]; simp
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hℓ2 : ℓ = 2 := by have := hℓ.two_le; omega
          have hk0 : k.val = 0 := by have := k.isLt; omega
          have hζneg1 : ζ₁ = -1 := by
            rw [hℓ2] at hζ₁_sum
            simp [Finset.sum_range_succ] at hζ₁_sum
            exact eq_neg_of_add_eq_zero_right hζ₁_sum
          have hneg : (⟨ζ₁, hζ_mem⟩ : R₀) = -1 := by ext; exact hζneg1
          rw [hneg, map_neg, map_one, hk0, zero_add, pow_one]
          have hω2 : ((ω₀ : ZMod p)) ^ 2 = 1 := by
            have h1 : ω₀ ^ 2 = 1 := by rw [← hℓ2]; exact hω₀_pow
            simpa using congrArg Units.val h1
          have hωne1 : (ω₀ : ZMod p) ≠ 1 := by
            intro h1
            have : ω₀ = 1 := Units.ext h1
            rw [this, orderOf_one] at hω₀
            omega
          have hfac : ((ω₀ : ZMod p) - 1) * ((ω₀ : ZMod p) + 1) = 0 := by
            linear_combination hω2
          have hsum0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hωne1)
          exact (eq_neg_of_add_eq_zero_left hsum0).symm
      have hα_eval : ∀ k j, mkPair (k, j) ⟨α₁, hα_mem⟩ =
          ((ω₀ ^ j.val : (ZMod p)ˣ) : ZMod p) * r := by
        intro k j
        have hB2 : (⟨α₁, hα_mem⟩ : R₀) =
            ⟨B (⟨0, by have := hℓ.two_le; omega⟩, ⟨1, hℓ.one_lt⟩), hIC_basis _⟩ := by
          apply Subtype.ext
          change α₁ = B (⟨0, by have := hℓ.two_le; omega⟩, ⟨1, hℓ.one_lt⟩)
          rw [hB_apply]; simp
        rw [hB2]
        change ∑ idx, _ = _
        rw [Finset.sum_eq_single (⟨0, by have := hℓ.two_le; omega⟩, ⟨1, hℓ.one_lt⟩)]
        · simp [B.repr_self]
        · intro idx' _ hne; rw [B.repr_self, Finsupp.single_eq_of_ne hne]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      have hω_eq : ω₀ ^ (k₁.val + 1) = ω₀ ^ (k₂.val + 1) := by
        apply Units.ext
        have := congrArg (fun f : R₀ →+* ZMod p => f ⟨ζ₁, hζ_mem⟩) hEq
        rwa [hζ_eval, hζ_eval] at this
      have hr_eq : ω₀ ^ j₁.val = ω₀ ^ j₂.val := by
        apply Units.ext
        have := congrArg (fun f : R₀ →+* ZMod p => f ⟨α₁, hα_mem⟩) hEq
        rw [hα_eval, hα_eval] at this
        exact mul_right_cancel₀ hr0 this
      have hk_eq : k₁ = k₂ := by
        have hmod' : (k₁.val + 1) ≡ (k₂.val + 1) [MOD orderOf ω₀] := pow_eq_pow_iff_modEq.mp hω_eq
        rw [hω₀, Nat.ModEq, Nat.mod_eq_of_lt (by have := k₁.isLt; have := hℓ.two_le; omega),
          Nat.mod_eq_of_lt (by have := k₂.isLt; have := hℓ.two_le; omega)] at hmod'
        exact Fin.ext (by omega)
      have hj_eq : j₁ = j₂ := by
        have hmod' : j₁.val ≡ j₂.val [MOD orderOf ω₀] := pow_eq_pow_iff_modEq.mp hr_eq
        rw [hω₀, Nat.ModEq, Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at hmod'
        exact Fin.ext hmod'
      exact Prod.ext hk_eq hj_eq
    let eCard : Fin (Module.finrank ℚ L) ≃ Fin (ℓ - 1) × Fin ℓ :=
      (finCongr (by rw [hfinrank, mul_comm])).trans finProdFinEquiv.symm
    exact ⟨⟨fun k => mkPair (eCard k), hmkPair_inj.comp eCard.injective⟩⟩
  obtain ⟨δ₁, hδ₁, hbound₁⟩ := splitting_primes_dirichlet_upper_bound L S₁' hsplit' (by linarith : 0 < ε / 2)
  have hfin_lim := dirichlet_finite_set_tendsto_zero D.divisors
  obtain ⟨δ₂, hδ₂, hbound₂⟩ := exists_Ioo_of_eventually_nhdsGT
    (hfin_lim.eventually (Iic_mem_nhds (by linarith : 0 < ε / 2)))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro s hs
  have hs₁ : s ∈ Set.Ioo (1 : ℝ) (1 + δ₁) := ⟨hs.1, lt_of_lt_of_le hs.2 (by linarith [min_le_left δ₁ δ₂])⟩
  have hs₂ : s ∈ Set.Ioo (1 : ℝ) (1 + δ₂) := ⟨hs.1, lt_of_lt_of_le hs.2 (by linarith [min_le_right δ₁ δ₂])⟩
  have hsub : S₁ ⊆ S₁' ∪ (D.divisors : Set ℕ) := by
    intro p hp
    by_cases hpD : p ∣ D
    · right; simp [Nat.mem_divisors, hpD, hD_pos.ne']
    · left; exact ⟨hp, hpD⟩
  have hle1 := dirichlet_tsum_mono hsub hs.1
  have hle2 := dirichlet_tsum_union_le S₁' (D.divisors : Set ℕ) hs.1
  have hle12 : (∑' n : ℕ, if n.Prime ∧ n ∈ S₁ then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
      (∑' n : ℕ, if n.Prime ∧ n ∈ S₁' then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) +
      (∑' n : ℕ, if n.Prime ∧ n ∈ (D.divisors : Set ℕ) then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) := by
    have h1 : (∑' n : ℕ, if n.Prime ∧ n ∈ S₁ then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
        ∑' n : ℕ, if n.Prime ∧ n ∈ S₁' ∪ (D.divisors : Set ℕ) then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0 := by
      convert hle1
    have h2 : (∑' n : ℕ, if n.Prime ∧ n ∈ S₁' ∪ (D.divisors : Set ℕ) then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
        (∑' n : ℕ, if n.Prime ∧ n ∈ S₁' then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) +
        (∑' n : ℕ, if n.Prime ∧ n ∈ (D.divisors : Set ℕ) then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) := by
      convert hle2
    exact le_trans h1 h2
  have hb1 := hbound₁ s hs₁
  rw [hfinrank] at hb1
  have hb2 := hbound₂ s hs₂
  have hmul := mul_le_mul_of_nonneg_left hle12 (by linarith [hs.1] : 0 ≤ s - 1)
  rw [mul_add] at hmul
  have hb1' : (s - 1) * (∑' n : ℕ, if n.Prime ∧ n ∈ S₁' then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
      ((ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹ + ε / 2 := by convert hb1
  have hb2' : (s - 1) * (∑' n : ℕ, if n.Prime ∧ n ∈ (D.divisors : Set ℕ) then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
      ε / 2 := by convert hb2
  linarith

lemma kummer1_dirichlet_upper_bound {ℓ : ℕ} (hℓ : ℓ.Prime)
    {u : ℤ} (hu0 : u ≠ 0) (hu : ∀ q : ℚ, q ^ ℓ ≠ (u : ℚ))
    {ε : ℝ} (hε : 0 < ε) :
    let S₁ : Set ℕ := {p | p.Prime ∧ p ≡ 1 [MOD ℓ] ∧ ∃ r : ZMod p, r ≠ 0 ∧ r ^ ℓ = (u : ZMod p)}
    ∃ δ > 0, ∀ s ∈ Set.Ioo (1 : ℝ) (1 + δ),
      (s - 1) * ∑' n : ℕ, (if n.Prime ∧ n ∈ S₁ then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
        ((ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹ + ε := by
  obtain ⟨ζ, hζ⟩ := exists_prim_root_algClosure ℓ hℓ
  let K₀ : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.adjoin ℚ {ζ}
  have hdegα : (Polynomial.X ^ ℓ - Polynomial.C (algebraMap ℚ (AlgebraicClosure ℚ) (u : ℚ))).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.monic_X_pow_sub_C _ hℓ.ne_zero).ne_zero,
      Polynomial.natDegree_X_pow_sub_C]
    exact_mod_cast hℓ.ne_zero
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root _ hdegα
  have hα : α ^ ℓ = algebraMap ℚ (AlgebraicClosure ℚ) (u : ℚ) := by
    simpa [sub_eq_zero] using hα_root
  let K₁ : IntermediateField K₀ (AlgebraicClosure ℚ) := IntermediateField.adjoin K₀ {α}
  have hζ_int : IsIntegral ℚ ζ := by
    refine ⟨Polynomial.cyclotomic ℓ ℚ, Polynomial.cyclotomic.monic ℓ ℚ, ?_⟩
    rw [← Polynomial.eval_map, Polynomial.map_cyclotomic]
    exact hζ.isRoot_cyclotomic hℓ.pos
  have hminζ : minpoly ℚ ζ = Polynomial.cyclotomic ℓ ℚ := by
    apply (minpoly.eq_of_irreducible_of_monic (Polynomial.cyclotomic.irreducible_rat hℓ.pos) _
      (Polynomial.cyclotomic.monic ℓ ℚ)).symm
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
    exact hζ.isRoot_cyclotomic hℓ.pos
  let ζ₀ : K₀ := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
  have hζ₀ : IsPrimitiveRoot ζ₀ ℓ := by
    have hinj : Function.Injective (algebraMap K₀ (AlgebraicClosure ℚ)) := Subtype.val_injective
    exact (IsPrimitiveRoot.map_iff_of_injective hinj).mp hζ
  have huQ0 : (u : ℚ) ≠ 0 := by exact_mod_cast hu0
  have huK0 : ∀ x : K₀, x ^ ℓ ≠ algebraMap ℚ K₀ (u : ℚ) := kummer_cyclotomic_no_root hℓ hζ huQ0 hu
  have hirrα : Irreducible (Polynomial.X ^ ℓ - Polynomial.C (algebraMap ℚ K₀ (u : ℚ))) :=
    irreducible_X_pow_sub_C_of_no_root hℓ hζ₀
      ((map_ne_zero_iff _ (algebraMap ℚ K₀).injective).mpr huQ0) huK0
  have hα_eval : Polynomial.eval₂ (algebraMap K₀ (AlgebraicClosure ℚ)) α
      (Polynomial.X ^ ℓ - Polynomial.C (algebraMap ℚ K₀ (u : ℚ))) = 0 := by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hα,
      ← IsScalarTower.algebraMap_apply ℚ K₀ (AlgebraicClosure ℚ), sub_self]
  have hα_int : IsIntegral K₀ α :=
    ⟨Polynomial.X ^ ℓ - Polynomial.C (algebraMap ℚ K₀ (u : ℚ)),
      Polynomial.monic_X_pow_sub_C _ hℓ.ne_zero, hα_eval⟩
  have hminα : minpoly K₀ α = Polynomial.X ^ ℓ - Polynomial.C (algebraMap ℚ K₀ (u : ℚ)) :=
    (minpoly.eq_of_irreducible_of_monic hirrα (by rw [Polynomial.aeval_def]; exact hα_eval)
      (Polynomial.monic_X_pow_sub_C _ hℓ.ne_zero)).symm
  let pb₀ := IntermediateField.adjoin.powerBasis hζ_int
  let pb₁ := IntermediateField.adjoin.powerBasis hα_int
  have hdim₀ : pb₀.dim = ℓ - 1 := by
    change (minpoly ℚ ζ).natDegree = ℓ - 1
    rw [hminζ, Polynomial.natDegree_cyclotomic, Nat.totient_prime hℓ]
  have hdim₁ : pb₁.dim = ℓ := by
    change (minpoly K₀ α).natDegree = ℓ
    rw [hminα, Polynomial.natDegree_X_pow_sub_C]
  have : FiniteDimensional ℚ K₀ := pb₀.finite
  have : FiniteDimensional K₀ K₁ := pb₁.finite
  have : FiniteDimensional ℚ K₁ := Module.Finite.trans K₀ K₁
  have : NumberField K₁ := ⟨⟩
  let Braw := pb₀.basis.smulTower pb₁.basis
  let eIdx : (Fin pb₀.dim × Fin pb₁.dim) ≃ (Fin (ℓ - 1) × Fin ℓ) :=
    Equiv.prodCongr (finCongr hdim₀) (finCongr hdim₁)
  let B : Module.Basis (Fin (ℓ - 1) × Fin ℓ) ℚ K₁ := Braw.reindex eIdx
  have hfinrank : Module.finrank ℚ K₁ = ℓ * (ℓ - 1) := by
    rw [Module.finrank_eq_card_basis B]
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  let ζ₁ : K₁ := algebraMap K₀ K₁ ζ₀
  let α₁ : K₁ := pb₁.gen
  have hB_apply : ∀ idx : Fin (ℓ - 1) × Fin ℓ, B idx = ζ₁ ^ idx.1.val * α₁ ^ idx.2.val := by
    rintro ⟨i, j⟩
    simp only [B, Braw, eIdx, Module.Basis.reindex_apply, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, finCongr_symm, finCongr_apply, Prod.map_apply,
      Module.Basis.smulTower_apply, pb₀.basis_eq_pow, pb₁.basis_eq_pow,
      Algebra.smul_def, map_pow, Fin.val_cast]
    rfl
  have hζ₁_pow : ζ₁ ^ ℓ = 1 := by rw [← map_pow, hζ₀.pow_eq_one, map_one]
  have hζ₁_sum : ∑ i ∈ Finset.range ℓ, ζ₁ ^ i = 0 := by
    have : Fact ℓ.Prime := ⟨hℓ⟩
    have hζ_sum_alg : ∑ i ∈ Finset.range ℓ, ζ ^ i = 0 := by
      have hr := hζ.isRoot_cyclotomic hℓ.pos
      rw [Polynomial.IsRoot, Polynomial.cyclotomic_prime (AlgebraicClosure ℚ) ℓ, Polynomial.eval_finsetSum] at hr
      simpa using hr
    apply (IntermediateField.val K₁).injective
    rw [map_sum, map_zero, ← hζ_sum_alg]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_pow]; rfl
  have hα₁_pow : α₁ ^ ℓ = (u : K₁) := by
    apply (IntermediateField.val K₁).injective
    rw [map_pow, map_intCast]
    exact hα
  exact kummer1_splitting_of_basis K₁ hℓ hfinrank B ζ₁ α₁ hB_apply hζ₁_pow hζ₁_sum hα₁_pow hε

lemma kummer2_splitting_of_basis
    (L : Type) [Field L] [NumberField L]
    {ℓ : ℕ} (hℓ : ℓ.Prime)
    {u v : ℤ}
    (hfinrank : Module.finrank ℚ L = ℓ * ℓ * (ℓ - 1))
    (B : Module.Basis ((Fin (ℓ - 1) × Fin ℓ) × Fin ℓ) ℚ L)
    (ζ₂ α₂ β₂ : L)
    (hB_apply : ∀ idx : (Fin (ℓ - 1) × Fin ℓ) × Fin ℓ,
      B idx = ζ₂ ^ idx.1.1.val * α₂ ^ idx.1.2.val * β₂ ^ idx.2.val)
    (hζ₂_pow : ζ₂ ^ ℓ = 1)
    (hζ₂_sum : ∑ i ∈ Finset.range ℓ, ζ₂ ^ i = 0)
    (hα₂_pow : α₂ ^ ℓ = (u : L))
    (hβ₂_pow : β₂ ^ ℓ = (v : L))
    {ε : ℝ} (hε : 0 < ε) :
    let S₂ : Set ℕ := {p | p.Prime ∧ p ≡ 1 [MOD ℓ] ∧
      (∃ r : ZMod p, r ≠ 0 ∧ r ^ ℓ = (u : ZMod p)) ∧
      (∃ r' : ZMod p, r' ≠ 0 ∧ r' ^ ℓ = (v : ZMod p))}
    ∃ δ > 0, ∀ s ∈ Set.Ioo (1 : ℝ) (1 + δ),
      (s - 1) * ∑' n : ℕ, (if n.Prime ∧ n ∈ S₂ then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
        ((ℓ * ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹ + ε := by
  intro S₂
  let isIntCoord : L → Prop := fun x => ∀ idx, ∃ m : ℤ, B.repr x idx = (m : ℚ)
  have hIC_zero : isIntCoord 0 := fun idx => ⟨0, by simp⟩
  have hIC_add : ∀ x y, isIntCoord x → isIntCoord y → isIntCoord (x + y) := by
    intro x y hx hy idx
    rcases hx idx with ⟨m, hm⟩; rcases hy idx with ⟨n, hn⟩
    exact ⟨m + n, by rw [map_add, Finsupp.add_apply, hm, hn]; push_cast; rfl⟩
  have hIC_neg : ∀ x, isIntCoord x → isIntCoord (-x) := by
    intro x hx idx
    rcases hx idx with ⟨m, hm⟩
    exact ⟨-m, by rw [map_neg, Finsupp.neg_apply, hm]; push_cast; rfl⟩
  have hIC_zsmul : ∀ (m : ℤ) (x : L), isIntCoord x → isIntCoord ((m : L) * x) := by
    intro m x hx idx
    rcases hx idx with ⟨n, hn⟩
    have hsm : (m : L) * x = (m : ℚ) • x := by rw [Algebra.smul_def]; simp
    exact ⟨m * n, by rw [hsm, map_smul, Finsupp.smul_apply, smul_eq_mul, hn]; push_cast; rfl⟩
  have hIC_basis : ∀ idx, isIntCoord (B idx) := by
    intro idx idx'
    rw [B.repr_self]
    by_cases h : idx = idx'
    · subst h; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [Finsupp.single_eq_of_ne (Ne.symm h)]⟩
  have hIC_one : isIntCoord 1 := by
    have h00 : B ((⟨0, by have := hℓ.two_le; omega⟩,
        ⟨0, hℓ.pos⟩), ⟨0, hℓ.pos⟩) = 1 := by
      rw [hB_apply]; simp
    rw [← h00]; exact hIC_basis _
  have hIC_sum : ∀ {α' : Type} (s : Finset α') (g : α' → L), (∀ a ∈ s, isIntCoord (g a)) →
      isIntCoord (∑ a ∈ s, g a) := by
    intro α' s g hg
    induction s using Finset.induction_on with
    | empty => simpa using hIC_zero
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact hIC_add _ _ (hg a (Finset.mem_insert_self a t)) (ih (fun b hb => hg b (Finset.mem_insert_of_mem hb)))
  have hIC_pow : ∀ k m₁ m₂ : ℕ, isIntCoord (ζ₂ ^ k * α₂ ^ m₁ * β₂ ^ m₂) := by
    intro k m₁ m₂
    have hk : ζ₂ ^ k = ζ₂ ^ (k % ℓ) := by
      conv_lhs => rw [← Nat.div_add_mod k ℓ, pow_add, pow_mul, hζ₂_pow, one_pow, one_mul]
    have hm1 : α₂ ^ m₁ = ((u ^ (m₁ / ℓ) : ℤ) : L) * α₂ ^ (m₁ % ℓ) := by
      conv_lhs => rw [← Nat.div_add_mod m₁ ℓ, pow_add, pow_mul, hα₂_pow]
      push_cast; rfl
    have hm2 : β₂ ^ m₂ = ((v ^ (m₂ / ℓ) : ℤ) : L) * β₂ ^ (m₂ % ℓ) := by
      conv_lhs => rw [← Nat.div_add_mod m₂ ℓ, pow_add, pow_mul, hβ₂_pow]
      push_cast; rfl
    rw [hk, hm1, hm2]
    have hrearr : ζ₂ ^ (k % ℓ) * (((u ^ (m₁ / ℓ) : ℤ) : L) * α₂ ^ (m₁ % ℓ)) *
        (((v ^ (m₂ / ℓ) : ℤ) : L) * β₂ ^ (m₂ % ℓ)) =
        ((u ^ (m₁ / ℓ) * v ^ (m₂ / ℓ) : ℤ) : L) * (ζ₂ ^ (k % ℓ) * α₂ ^ (m₁ % ℓ) * β₂ ^ (m₂ % ℓ)) := by
      push_cast; ring
    rw [hrearr]
    apply hIC_zsmul
    have hklt : k % ℓ < ℓ := Nat.mod_lt k hℓ.pos
    have hm1lt : m₁ % ℓ < ℓ := Nat.mod_lt m₁ hℓ.pos
    have hm2lt : m₂ % ℓ < ℓ := Nat.mod_lt m₂ hℓ.pos
    by_cases hkl : k % ℓ < ℓ - 1
    · have heq : ζ₂ ^ (k % ℓ) * α₂ ^ (m₁ % ℓ) * β₂ ^ (m₂ % ℓ) =
          B ((⟨k % ℓ, hkl⟩, ⟨m₁ % ℓ, hm1lt⟩), ⟨m₂ % ℓ, hm2lt⟩) := by
        rw [hB_apply]
      rw [heq]; exact hIC_basis _
    · have hkeq : k % ℓ = ℓ - 1 := by have := hℓ.two_le; omega
      have hζlast : ζ₂ ^ (ℓ - 1) = -(∑ t ∈ Finset.range (ℓ - 1), ζ₂ ^ t) := by
        have hsplit : Finset.range ℓ = insert (ℓ - 1) (Finset.range (ℓ - 1)) := by
          have h1 : ℓ = (ℓ - 1) + 1 := by have := hℓ.two_le; omega
          conv_lhs => rw [h1, Finset.range_add_one]
        rw [hsplit, Finset.sum_insert (by simp)] at hζ₂_sum
        exact eq_neg_of_add_eq_zero_left hζ₂_sum
      rw [hkeq, hζlast, neg_mul, neg_mul, Finset.sum_mul, Finset.sum_mul]
      apply hIC_neg
      apply hIC_sum
      intro t ht
      have htlt : t < ℓ - 1 := Finset.mem_range.mp ht
      have heq : ζ₂ ^ t * α₂ ^ (m₁ % ℓ) * β₂ ^ (m₂ % ℓ) =
          B ((⟨t, htlt⟩, ⟨m₁ % ℓ, hm1lt⟩), ⟨m₂ % ℓ, hm2lt⟩) := by
        rw [hB_apply]
      rw [heq]; exact hIC_basis _
  have hIC_mul : ∀ x y, isIntCoord x → isIntCoord y → isIntCoord (x * y) := by
    intro x y hx hy
    have hx_eq : x = ∑ i, (((B.repr x i).num : ℤ) : L) * B i := by
      conv_lhs => rw [← B.sum_repr x]
      apply Finset.sum_congr rfl; intro i _
      rcases hx i with ⟨m, hm⟩
      rw [hm, Rat.num_intCast, Algebra.smul_def]; simp
    have hy_eq : y = ∑ j, (((B.repr y j).num : ℤ) : L) * B j := by
      conv_lhs => rw [← B.sum_repr y]
      apply Finset.sum_congr rfl; intro j _
      rcases hy j with ⟨n, hn⟩
      rw [hn, Rat.num_intCast, Algebra.smul_def]; simp
    rw [hx_eq, hy_eq, Finset.sum_mul]
    apply hIC_sum; intro i _
    rw [Finset.mul_sum]
    apply hIC_sum; intro j _
    have hrearr : (((B.repr x i).num : ℤ) : L) * B i * ((((B.repr y j).num : ℤ) : L) * B j) =
        (((B.repr x i).num * (B.repr y j).num : ℤ) : L) * (B i * B j) := by
      push_cast; ring
    rw [hrearr]
    apply hIC_zsmul
    rw [hB_apply i, hB_apply j]
    have hmul : ζ₂ ^ i.1.1.val * α₂ ^ i.1.2.val * β₂ ^ i.2.val *
        (ζ₂ ^ j.1.1.val * α₂ ^ j.1.2.val * β₂ ^ j.2.val) =
        ζ₂ ^ (i.1.1.val + j.1.1.val) * α₂ ^ (i.1.2.val + j.1.2.val) * β₂ ^ (i.2.val + j.2.val) := by
      rw [pow_add, pow_add, pow_add]; ring
    rw [hmul]
    exact hIC_pow _ _ _
  let R₀ : Subring L :=
    { carrier := {x | isIntCoord x}
      mul_mem' := fun hx hy => hIC_mul _ _ hx hy
      one_mem' := hIC_one
      add_mem' := fun hx hy => hIC_add _ _ hx hy
      zero_mem' := hIC_zero
      neg_mem' := fun hx => hIC_neg _ hx }
  have hζ₂_intZ : IsIntegral ℤ ζ₂ :=
    ⟨Polynomial.X ^ ℓ - 1, Polynomial.monic_X_pow_sub_C 1 hℓ.ne_zero, by simp [hζ₂_pow]⟩
  have hα₂_intZ : IsIntegral ℤ α₂ :=
    ⟨Polynomial.X ^ ℓ - Polynomial.C u, Polynomial.monic_X_pow_sub_C u hℓ.ne_zero,
      by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, eq_intCast, hα₂_pow, sub_self]⟩
  have hβ₂_intZ : IsIntegral ℤ β₂ :=
    ⟨Polynomial.X ^ ℓ - Polynomial.C v, Polynomial.monic_X_pow_sub_C v hℓ.ne_zero,
      by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, eq_intCast, hβ₂_pow, sub_self]⟩
  have hR₀_int : ∀ x ∈ R₀, IsIntegral ℤ x := by
    intro x hx
    have hx_eq : x = ∑ i, (((B.repr x i).num : ℤ) : L) * B i := by
      conv_lhs => rw [← B.sum_repr x]
      apply Finset.sum_congr rfl; intro i _
      rcases hx i with ⟨m, hm⟩
      rw [hm, Rat.num_intCast, Algebra.smul_def]; simp
    rw [hx_eq]
    have hmem : (∑ i, (((B.repr x i).num : ℤ) : L) * B i) ∈ (integralClosure ℤ L : Subalgebra ℤ L) := by
      apply Subalgebra.sum_mem
      intro i _
      apply Subalgebra.mul_mem
      · exact Subalgebra.intCast_mem _ _
      · rw [hB_apply i]
        exact Subalgebra.mul_mem _
          (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hζ₂_intZ _) (Subalgebra.pow_mem _ hα₂_intZ _))
          (Subalgebra.pow_mem _ hβ₂_intZ _)
    exact hmem
  obtain ⟨D, hD_pos, hD_spec⟩ := prime_ideals_of_subring_homs L B R₀ hR₀_int (fun _ hx => hx)
  let S₂' : Set ℕ := {p | p ∈ S₂ ∧ ¬ (p ∣ D)}
  have hsplit' : ∀ p ∈ S₂', p.Prime ∧
      ∃ f : Fin (Module.finrank ℚ L) ↪ Ideal (NumberField.RingOfIntegers L),
        ∀ k, (f k).IsPrime ∧ Ideal.absNorm (f k) = p := by
    intro p ⟨⟨hp, hmod, ⟨r₁, hr10, hr1pow⟩, ⟨r₂, hr20, hr2pow⟩⟩, hpD⟩
    refine ⟨hp, hD_spec p hp hpD ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨ω₀, hω₀⟩ := zmod_prim_root_of_modEq hℓ hp hmod
    let mkHom : ∀ (ω s₁ s₂ : ZMod p), (∑ i ∈ Finset.range ℓ, ω ^ i = 0) → ω ^ ℓ = 1 →
        s₁ ^ ℓ = (u : ZMod p) → s₂ ^ ℓ = (v : ZMod p) → (R₀ →+* ZMod p) :=
      fun ω s₁ s₂ hωsum hωpow hs1pow hs2pow =>
      let fval : R₀ → ZMod p := fun x =>
        ∑ idx, ((B.repr x.val idx).num : ZMod p) * ω ^ idx.1.1.val * s₁ ^ idx.1.2.val * s₂ ^ idx.2.val
      have hf_add : ∀ x y : R₀, fval (x + y) = fval x + fval y := by
        intro x y
        simp only [fval, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro idx _
        rcases x.property idx with ⟨m, hm⟩; rcases y.property idx with ⟨n, hn⟩
        have hxy : B.repr (x.val + y.val) idx = ((m + n : ℤ) : ℚ) := by
          rw [map_add, Finsupp.add_apply, hm, hn]; push_cast; rfl
        change ((B.repr (x.val + y.val) idx).num : ZMod p) * _ * _ * _ = _
        rw [hxy, hm, hn, Rat.num_intCast, Rat.num_intCast, Rat.num_intCast]; push_cast; ring
      have hf_neg : ∀ x : R₀, fval (-x) = -fval x := by
        intro x
        simp only [fval, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro idx _
        rcases x.property idx with ⟨m, hm⟩
        have hx' : B.repr (-x.val) idx = ((-m : ℤ) : ℚ) := by
          rw [map_neg, Finsupp.neg_apply, hm]; push_cast; rfl
        change ((B.repr (-x.val) idx).num : ZMod p) * _ * _ * _ = _
        rw [hx', hm, Rat.num_intCast, Rat.num_intCast]; push_cast; ring
      have hf_zsmul : ∀ (m : ℤ) (x : R₀), fval ((m : R₀) * x) = (m : ZMod p) * fval x := by
        intro m x
        simp only [fval, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro idx _
        rcases x.property idx with ⟨n, hn⟩
        have hmx : B.repr ((m : L) * x.val) idx = ((m * n : ℤ) : ℚ) := by
          have hsm : (m : L) * x.val = (m : ℚ) • x.val := by rw [Algebra.smul_def]; simp
          rw [hsm, map_smul, Finsupp.smul_apply, smul_eq_mul, hn]; push_cast; rfl
        change ((B.repr ((m : L) * x.val) idx).num : ZMod p) * _ * _ * _ = _
        rw [hmx, hn, Rat.num_intCast, Rat.num_intCast]; push_cast; ring
      have hf_sum : ∀ {α' : Type} (s : Finset α') (g : α' → R₀),
          fval (∑ a ∈ s, g a) = ∑ a ∈ s, fval (g a) := by
        intro α' s g
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty, fval]
          apply Finset.sum_eq_zero; intro idx _
          change ((B.repr 0 idx).num : ZMod p) * _ * _ * _ = 0; simp
        | insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, hf_add, ih]
      have hf_basis : ∀ idx, fval ⟨B idx, hIC_basis idx⟩ = ω ^ idx.1.1.val * s₁ ^ idx.1.2.val * s₂ ^ idx.2.val := by
        intro idx
        simp only [fval]
        rw [Finset.sum_eq_single idx]
        · simp [B.repr_self]
        · intro idx' _ hne; rw [B.repr_self, Finsupp.single_eq_of_ne hne]; simp
        · intro h; exact absurd (Finset.mem_univ idx) h
      have hf_pow : ∀ k m₁ m₂ : ℕ, fval ⟨ζ₂ ^ k * α₂ ^ m₁ * β₂ ^ m₂, hIC_pow k m₁ m₂⟩ =
          ω ^ k * s₁ ^ m₁ * s₂ ^ m₂ := by
        intro k m₁ m₂
        have hk : ζ₂ ^ k = ζ₂ ^ (k % ℓ) := by
          conv_lhs => rw [← Nat.div_add_mod k ℓ, pow_add, pow_mul, hζ₂_pow, one_pow, one_mul]
        have hm1 : α₂ ^ m₁ = ((u ^ (m₁ / ℓ) : ℤ) : L) * α₂ ^ (m₁ % ℓ) := by
          conv_lhs => rw [← Nat.div_add_mod m₁ ℓ, pow_add, pow_mul, hα₂_pow]
          push_cast; rfl
        have hm2 : β₂ ^ m₂ = ((v ^ (m₂ / ℓ) : ℤ) : L) * β₂ ^ (m₂ % ℓ) := by
          conv_lhs => rw [← Nat.div_add_mod m₂ ℓ, pow_add, pow_mul, hβ₂_pow]
          push_cast; rfl
        have hωk : ω ^ k = ω ^ (k % ℓ) := by
          conv_lhs => rw [← Nat.div_add_mod k ℓ, pow_add, pow_mul, hωpow, one_pow, one_mul]
        have hs1m : s₁ ^ m₁ = ((u ^ (m₁ / ℓ) : ℤ) : ZMod p) * s₁ ^ (m₁ % ℓ) := by
          conv_lhs => rw [← Nat.div_add_mod m₁ ℓ, pow_add, pow_mul, hs1pow]
          push_cast; rfl
        have hs2m : s₂ ^ m₂ = ((v ^ (m₂ / ℓ) : ℤ) : ZMod p) * s₂ ^ (m₂ % ℓ) := by
          conv_lhs => rw [← Nat.div_add_mod m₂ ℓ, pow_add, pow_mul, hs2pow]
          push_cast; rfl
        have heq_sub : (⟨ζ₂ ^ k * α₂ ^ m₁ * β₂ ^ m₂, hIC_pow k m₁ m₂⟩ : R₀) =
            ((u ^ (m₁ / ℓ) * v ^ (m₂ / ℓ) : ℤ) : R₀) *
              ⟨ζ₂ ^ (k % ℓ) * α₂ ^ (m₁ % ℓ) * β₂ ^ (m₂ % ℓ), hIC_pow (k % ℓ) (m₁ % ℓ) (m₂ % ℓ)⟩ := by
          ext
          change ζ₂ ^ k * α₂ ^ m₁ * β₂ ^ m₂ =
            ((u ^ (m₁ / ℓ) * v ^ (m₂ / ℓ) : ℤ) : L) * (ζ₂ ^ (k % ℓ) * α₂ ^ (m₁ % ℓ) * β₂ ^ (m₂ % ℓ))
          rw [hk, hm1, hm2]; push_cast; ring
        rw [heq_sub, hf_zsmul, hωk, hs1m, hs2m]
        have hklt : k % ℓ < ℓ := Nat.mod_lt k hℓ.pos
        have hm1lt : m₁ % ℓ < ℓ := Nat.mod_lt m₁ hℓ.pos
        have hm2lt : m₂ % ℓ < ℓ := Nat.mod_lt m₂ hℓ.pos
        by_cases hkl : k % ℓ < ℓ - 1
        · have heqB : (⟨ζ₂ ^ (k % ℓ) * α₂ ^ (m₁ % ℓ) * β₂ ^ (m₂ % ℓ), hIC_pow (k % ℓ) (m₁ % ℓ) (m₂ % ℓ)⟩ : R₀) =
              ⟨B ((⟨k % ℓ, hkl⟩, ⟨m₁ % ℓ, hm1lt⟩), ⟨m₂ % ℓ, hm2lt⟩), hIC_basis _⟩ := by
            apply Subtype.ext
            change ζ₂ ^ (k % ℓ) * α₂ ^ (m₁ % ℓ) * β₂ ^ (m₂ % ℓ) =
              B ((⟨k % ℓ, hkl⟩, ⟨m₁ % ℓ, hm1lt⟩), ⟨m₂ % ℓ, hm2lt⟩)
            rw [hB_apply]
          rw [heqB, hf_basis]; push_cast; ring
        · have hkeq : k % ℓ = ℓ - 1 := by have := hℓ.two_le; omega
          have hζlast : ζ₂ ^ (ℓ - 1) = -(∑ t ∈ Finset.range (ℓ - 1), ζ₂ ^ t) := by
            have hsplit : Finset.range ℓ = insert (ℓ - 1) (Finset.range (ℓ - 1)) := by
              have h1 : ℓ = (ℓ - 1) + 1 := by have := hℓ.two_le; omega
              conv_lhs => rw [h1, Finset.range_add_one]
            rw [hsplit, Finset.sum_insert (by simp)] at hζ₂_sum
            exact eq_neg_of_add_eq_zero_left hζ₂_sum
          have hωlast : ω ^ (ℓ - 1) = -(∑ t ∈ Finset.range (ℓ - 1), ω ^ t) := by
            have hsplit : Finset.range ℓ = insert (ℓ - 1) (Finset.range (ℓ - 1)) := by
              have h1 : ℓ = (ℓ - 1) + 1 := by have := hℓ.two_le; omega
              conv_lhs => rw [h1, Finset.range_add_one]
            rw [hsplit, Finset.sum_insert (by simp)] at hωsum
            exact eq_neg_of_add_eq_zero_left hωsum
          have heq_neg : (⟨ζ₂ ^ (k % ℓ) * α₂ ^ (m₁ % ℓ) * β₂ ^ (m₂ % ℓ),
                hIC_pow (k % ℓ) (m₁ % ℓ) (m₂ % ℓ)⟩ : R₀) =
              -(∑ t ∈ (Finset.range (ℓ - 1)).attach,
                ⟨B ((⟨t.val, Finset.mem_range.mp t.property⟩, ⟨m₁ % ℓ, hm1lt⟩),
                  ⟨m₂ % ℓ, hm2lt⟩), hIC_basis _⟩) := by
            have hsub_eq : R₀.subtype (⟨ζ₂ ^ (k % ℓ) * α₂ ^ (m₁ % ℓ) * β₂ ^ (m₂ % ℓ),
                  hIC_pow (k % ℓ) (m₁ % ℓ) (m₂ % ℓ)⟩ : R₀) =
                R₀.subtype (-(∑ t ∈ (Finset.range (ℓ - 1)).attach,
                  ⟨B ((⟨t.val, Finset.mem_range.mp t.property⟩, ⟨m₁ % ℓ, hm1lt⟩),
                    ⟨m₂ % ℓ, hm2lt⟩), hIC_basis _⟩)) := by
              simp only [map_neg, map_sum]
              change ζ₂ ^ (k % ℓ) * α₂ ^ (m₁ % ℓ) * β₂ ^ (m₂ % ℓ) =
                -(∑ t ∈ (Finset.range (ℓ - 1)).attach,
                  B ((⟨t.val, Finset.mem_range.mp t.property⟩, ⟨m₁ % ℓ, hm1lt⟩), ⟨m₂ % ℓ, hm2lt⟩))
              rw [hkeq, hζlast, neg_mul, neg_mul, Finset.sum_mul, Finset.sum_mul]
              congr 1
              rw [← Finset.sum_attach (Finset.range (ℓ - 1)) (fun t => ζ₂ ^ t * α₂ ^ (m₁ % ℓ) * β₂ ^ (m₂ % ℓ))]
              apply Finset.sum_congr rfl; intro t _; rw [hB_apply]
            exact Subtype.ext hsub_eq
          rw [heq_neg, hf_neg, hf_sum]
          have hsum_eval : (∑ t ∈ (Finset.range (ℓ - 1)).attach,
              fval ⟨B ((⟨t.val, Finset.mem_range.mp t.property⟩, ⟨m₁ % ℓ, hm1lt⟩),
                ⟨m₂ % ℓ, hm2lt⟩), hIC_basis _⟩) =
              (∑ t ∈ Finset.range (ℓ - 1), ω ^ t) * s₁ ^ (m₁ % ℓ) * s₂ ^ (m₂ % ℓ) := by
            rw [Finset.sum_mul, Finset.sum_mul,
              ← Finset.sum_attach (Finset.range (ℓ - 1)) (fun t => ω ^ t * s₁ ^ (m₁ % ℓ) * s₂ ^ (m₂ % ℓ))]
            apply Finset.sum_congr rfl; intro t _; rw [hf_basis]
          rw [hsum_eval, hkeq, hωlast]; push_cast; ring
      { toFun := fval
        map_one' := by
          have h1 : (1 : R₀) = ⟨ζ₂ ^ 0 * α₂ ^ 0 * β₂ ^ 0, hIC_pow 0 0 0⟩ := by ext; simp
          rw [h1, hf_pow]; simp
        map_zero' := by
          simp only [fval]
          apply Finset.sum_eq_zero; intro idx _
          change ((B.repr 0 idx).num : ZMod p) * _ * _ * _ = 0; simp
        map_add' := hf_add
        map_mul' := fun x y => by
          have hx_eq : x = ∑ i, (((B.repr x.val i).num : ℤ) : R₀) * ⟨B i, hIC_basis i⟩ := by
            apply Subtype.ext
            change R₀.subtype _ = R₀.subtype _
            simp only [map_sum, map_mul, map_intCast]
            change x.val = ∑ i, (((B.repr x.val i).num : ℤ) : L) * B i
            conv_lhs => rw [← B.sum_repr x.val]
            apply Finset.sum_congr rfl; intro i _
            rcases x.property i with ⟨m, hm⟩
            rw [hm, Rat.num_intCast, Algebra.smul_def]; simp
          have hy_eq : y = ∑ j, (((B.repr y.val j).num : ℤ) : R₀) * ⟨B j, hIC_basis j⟩ := by
            apply Subtype.ext
            change R₀.subtype _ = R₀.subtype _
            simp only [map_sum, map_mul, map_intCast]
            change y.val = ∑ j, (((B.repr y.val j).num : ℤ) : L) * B j
            conv_lhs => rw [← B.sum_repr y.val]
            apply Finset.sum_congr rfl; intro j _
            rcases y.property j with ⟨n, hn⟩
            rw [hn, Rat.num_intCast, Algebra.smul_def]; simp
          conv_lhs => rw [hx_eq, hy_eq, Finset.sum_mul]
          rw [hf_sum]
          have hRHS : fval x * fval y =
              ∑ i, ∑ j, ((B.repr x.val i).num : ZMod p) * ((B.repr y.val j).num : ZMod p) *
                (ω ^ (i.1.1.val + j.1.1.val) * s₁ ^ (i.1.2.val + j.1.2.val) * s₂ ^ (i.2.val + j.2.val)) := by
            dsimp only [fval]
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _
            rw [pow_add, pow_add, pow_add]; ring
          rw [hRHS]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum, hf_sum]
          apply Finset.sum_congr rfl; intro j _
          have hterm : (((B.repr x.val i).num : ℤ) : R₀) * ⟨B i, hIC_basis i⟩ *
              ((((B.repr y.val j).num : ℤ) : R₀) * ⟨B j, hIC_basis j⟩) =
              (((B.repr x.val i).num * (B.repr y.val j).num : ℤ) : R₀) *
                ⟨ζ₂ ^ (i.1.1.val + j.1.1.val) * α₂ ^ (i.1.2.val + j.1.2.val) * β₂ ^ (i.2.val + j.2.val),
                  hIC_pow _ _ _⟩ := by
            ext
            change (((B.repr x.val i).num : ℤ) : L) * B i *
                ((((B.repr y.val j).num : ℤ) : L) * B j) =
              (((B.repr x.val i).num * (B.repr y.val j).num : ℤ) : L) *
                (ζ₂ ^ (i.1.1.val + j.1.1.val) * α₂ ^ (i.1.2.val + j.1.2.val) * β₂ ^ (i.2.val + j.2.val))
            rw [hB_apply i, hB_apply j, pow_add, pow_add, pow_add]; push_cast; ring
          rw [hterm, hf_zsmul, hf_pow]; push_cast; rfl }
    have hω₀_pow : ω₀ ^ ℓ = 1 := by rw [← hω₀]; exact pow_orderOf_eq_one ω₀
    let mkTriple : (Fin (ℓ - 1) × Fin ℓ) × Fin ℓ → (R₀ →+* ZMod p) := fun ⟨⟨k, j₁⟩, j₂⟩ =>
      let ω : ZMod p := ((ω₀ ^ (k.val + 1) : (ZMod p)ˣ) : ZMod p)
      let s₁ : ZMod p := ((ω₀ ^ j₁.val : (ZMod p)ˣ) : ZMod p) * r₁
      let s₂ : ZMod p := ((ω₀ ^ j₂.val : (ZMod p)ˣ) : ZMod p) * r₂
      have hωpow : ω ^ ℓ = 1 := by
        have h1 : (ω₀ ^ (k.val + 1)) ^ ℓ = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, hω₀_pow, one_pow]
        simpa [ω] using congrArg Units.val h1
      have hωne1 : ω ≠ 1 := by
        intro h1
        have hu1 : ω₀ ^ (k.val + 1) = 1 := Units.ext (by simpa [ω] using h1)
        have hdvd := orderOf_dvd_of_pow_eq_one hu1
        rw [hω₀] at hdvd
        exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k.val) (by have := k.isLt; have := hℓ.two_le; omega) hdvd
      have hωsum : ∑ i ∈ Finset.range ℓ, ω ^ i = 0 := by
        have hgeom : (ω - 1) * ∑ i ∈ Finset.range ℓ, ω ^ i = ω ^ ℓ - 1 := by
          simpa [mul_comm] using geom_sum_mul ω ℓ
        rw [hωpow, sub_self] at hgeom
        exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hωne1)
      have hs1pow : s₁ ^ ℓ = (u : ZMod p) := by
        have h1 : ((ω₀ ^ j₁.val : (ZMod p)ˣ) : ZMod p) ^ ℓ = 1 := by
          have : (ω₀ ^ j₁.val) ^ ℓ = 1 := by
            rw [← pow_mul, mul_comm, pow_mul, hω₀_pow, one_pow]
          simpa using congrArg Units.val this
        simp only [s₁, mul_pow, h1, one_mul, hr1pow]
      have hs2pow : s₂ ^ ℓ = (v : ZMod p) := by
        have h1 : ((ω₀ ^ j₂.val : (ZMod p)ˣ) : ZMod p) ^ ℓ = 1 := by
          have : (ω₀ ^ j₂.val) ^ ℓ = 1 := by
            rw [← pow_mul, mul_comm, pow_mul, hω₀_pow, one_pow]
          simpa using congrArg Units.val this
        simp only [s₂, mul_pow, h1, one_mul, hr2pow]
      mkHom ω s₁ s₂ hωsum hωpow hs1pow hs2pow
    have hmkTriple_inj : Function.Injective mkTriple := by
      rintro ⟨⟨k₁, j₁⟩, m₁⟩ ⟨⟨k₂, j₂⟩, m₂⟩ hEq
      have hζ_mem : isIntCoord ζ₂ := by simpa using hIC_pow 1 0 0
      have hα_mem : isIntCoord α₂ := by simpa using hIC_pow 0 1 0
      have hβ_mem : isIntCoord β₂ := by simpa using hIC_pow 0 0 1
      have hζ_eval : ∀ k j m, mkTriple ((k, j), m) ⟨ζ₂, hζ_mem⟩ =
          ((ω₀ ^ (k.val + 1) : (ZMod p)ˣ) : ZMod p) := by
        intro k j m
        by_cases h1lt : 1 < ℓ - 1
        · have hB1 : (⟨ζ₂, hζ_mem⟩ : R₀) =
              ⟨B ((⟨1, h1lt⟩, ⟨0, hℓ.pos⟩), ⟨0, hℓ.pos⟩), hIC_basis _⟩ := by
            apply Subtype.ext
            change ζ₂ = B ((⟨1, h1lt⟩, ⟨0, hℓ.pos⟩), ⟨0, hℓ.pos⟩)
            rw [hB_apply]; simp
          rw [hB1]
          change ∑ idx, _ = _
          rw [Finset.sum_eq_single ((⟨1, h1lt⟩, ⟨0, hℓ.pos⟩), ⟨0, hℓ.pos⟩)]
          · simp [B.repr_self]
          · intro idx' _ hne; rw [B.repr_self, Finsupp.single_eq_of_ne hne]; simp
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hℓ2 : ℓ = 2 := by have := hℓ.two_le; omega
          have hk0 : k.val = 0 := by have := k.isLt; omega
          have hζneg1 : ζ₂ = -1 := by
            rw [hℓ2] at hζ₂_sum; simp [Finset.sum_range_succ] at hζ₂_sum
            exact eq_neg_of_add_eq_zero_right hζ₂_sum
          have hneg : (⟨ζ₂, hζ_mem⟩ : R₀) = -1 := by ext; exact hζneg1
          rw [hneg, map_neg, map_one, hk0, zero_add, pow_one]
          have hω2 : ((ω₀ : ZMod p)) ^ 2 = 1 := by
            have h1 : ω₀ ^ 2 = 1 := by rw [← hℓ2]; exact hω₀_pow
            simpa using congrArg Units.val h1
          have hωne1 : (ω₀ : ZMod p) ≠ 1 := by
            intro h1
            have : ω₀ = 1 := Units.ext h1
            rw [this, orderOf_one] at hω₀
            omega
          have hfac : ((ω₀ : ZMod p) - 1) * ((ω₀ : ZMod p) + 1) = 0 := by
            linear_combination hω2
          have hsum0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hωne1)
          exact (eq_neg_of_add_eq_zero_left hsum0).symm
      have hα_eval : ∀ k j m, mkTriple ((k, j), m) ⟨α₂, hα_mem⟩ =
          ((ω₀ ^ j.val : (ZMod p)ˣ) : ZMod p) * r₁ := by
        intro k j m
        have hB2 : (⟨α₂, hα_mem⟩ : R₀) =
            ⟨B ((⟨0, by have := hℓ.two_le; omega⟩, ⟨1, hℓ.one_lt⟩), ⟨0, hℓ.pos⟩), hIC_basis _⟩ := by
          apply Subtype.ext
          change α₂ = B ((⟨0, by have := hℓ.two_le; omega⟩, ⟨1, hℓ.one_lt⟩), ⟨0, hℓ.pos⟩)
          rw [hB_apply]; simp
        rw [hB2]
        change ∑ idx, _ = _
        rw [Finset.sum_eq_single ((⟨0, by have := hℓ.two_le; omega⟩, ⟨1, hℓ.one_lt⟩), ⟨0, hℓ.pos⟩)]
        · simp [B.repr_self]
        · intro idx' _ hne; rw [B.repr_self, Finsupp.single_eq_of_ne hne]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      have hβ_eval : ∀ k j m, mkTriple ((k, j), m) ⟨β₂, hβ_mem⟩ =
          ((ω₀ ^ m.val : (ZMod p)ˣ) : ZMod p) * r₂ := by
        intro k j m
        have hB3 : (⟨β₂, hβ_mem⟩ : R₀) =
            ⟨B ((⟨0, by have := hℓ.two_le; omega⟩, ⟨0, hℓ.pos⟩), ⟨1, hℓ.one_lt⟩), hIC_basis _⟩ := by
          apply Subtype.ext
          change β₂ = B ((⟨0, by have := hℓ.two_le; omega⟩, ⟨0, hℓ.pos⟩), ⟨1, hℓ.one_lt⟩)
          rw [hB_apply]; simp
        rw [hB3]
        change ∑ idx, _ = _
        rw [Finset.sum_eq_single ((⟨0, by have := hℓ.two_le; omega⟩, ⟨0, hℓ.pos⟩), ⟨1, hℓ.one_lt⟩)]
        · simp [B.repr_self]
        · intro idx' _ hne; rw [B.repr_self, Finsupp.single_eq_of_ne hne]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      have hω_eq : ω₀ ^ (k₁.val + 1) = ω₀ ^ (k₂.val + 1) := by
        apply Units.ext
        have := congrArg (fun f : R₀ →+* ZMod p => f ⟨ζ₂, hζ_mem⟩) hEq
        rwa [hζ_eval, hζ_eval] at this
      have hr1_eq : ω₀ ^ j₁.val = ω₀ ^ j₂.val := by
        apply Units.ext
        have := congrArg (fun f : R₀ →+* ZMod p => f ⟨α₂, hα_mem⟩) hEq
        rw [hα_eval, hα_eval] at this
        exact mul_right_cancel₀ hr10 this
      have hr2_eq : ω₀ ^ m₁.val = ω₀ ^ m₂.val := by
        apply Units.ext
        have := congrArg (fun f : R₀ →+* ZMod p => f ⟨β₂, hβ_mem⟩) hEq
        rw [hβ_eval, hβ_eval] at this
        exact mul_right_cancel₀ hr20 this
      have hk_eq : k₁ = k₂ := by
        have hmod' : (k₁.val + 1) ≡ (k₂.val + 1) [MOD orderOf ω₀] := pow_eq_pow_iff_modEq.mp hω_eq
        rw [hω₀, Nat.ModEq, Nat.mod_eq_of_lt (by have := k₁.isLt; have := hℓ.two_le; omega),
          Nat.mod_eq_of_lt (by have := k₂.isLt; have := hℓ.two_le; omega)] at hmod'
        exact Fin.ext (by omega)
      have hj_eq : j₁ = j₂ := by
        have hmod' : j₁.val ≡ j₂.val [MOD orderOf ω₀] := pow_eq_pow_iff_modEq.mp hr1_eq
        rw [hω₀, Nat.ModEq, Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at hmod'
        exact Fin.ext hmod'
      have hm_eq : m₁ = m₂ := by
        have hmod' : m₁.val ≡ m₂.val [MOD orderOf ω₀] := pow_eq_pow_iff_modEq.mp hr2_eq
        rw [hω₀, Nat.ModEq, Nat.mod_eq_of_lt m₁.isLt, Nat.mod_eq_of_lt m₂.isLt] at hmod'
        exact Fin.ext hmod'
      exact Prod.ext (Prod.ext hk_eq hj_eq) hm_eq
    let eCard : Fin (Module.finrank ℚ L) ≃ (Fin (ℓ - 1) × Fin ℓ) × Fin ℓ :=
      ((finCongr (by rw [hfinrank]; ring)).trans finProdFinEquiv.symm).trans
        (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))
    exact ⟨⟨fun k => mkTriple (eCard k), hmkTriple_inj.comp eCard.injective⟩⟩
  obtain ⟨δ₁, hδ₁, hbound₁⟩ := splitting_primes_dirichlet_upper_bound L S₂' hsplit' (by linarith : 0 < ε / 2)
  have hfin_lim := dirichlet_finite_set_tendsto_zero D.divisors
  obtain ⟨δ₂, hδ₂, hbound₂⟩ := exists_Ioo_of_eventually_nhdsGT
    (hfin_lim.eventually (Iic_mem_nhds (by linarith : 0 < ε / 2)))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro s hs
  have hs₁ : s ∈ Set.Ioo (1 : ℝ) (1 + δ₁) := ⟨hs.1, lt_of_lt_of_le hs.2 (by linarith [min_le_left δ₁ δ₂])⟩
  have hs₂ : s ∈ Set.Ioo (1 : ℝ) (1 + δ₂) := ⟨hs.1, lt_of_lt_of_le hs.2 (by linarith [min_le_right δ₁ δ₂])⟩
  have hsub : S₂ ⊆ S₂' ∪ (D.divisors : Set ℕ) := by
    intro p hp
    by_cases hpD : p ∣ D
    · right; simp [Nat.mem_divisors, hpD, hD_pos.ne']
    · left; exact ⟨hp, hpD⟩
  have hle1 := dirichlet_tsum_mono hsub hs.1
  have hle2 := dirichlet_tsum_union_le S₂' (D.divisors : Set ℕ) hs.1
  have hle12 : (∑' n : ℕ, if n.Prime ∧ n ∈ S₂ then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
      (∑' n : ℕ, if n.Prime ∧ n ∈ S₂' then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) +
      (∑' n : ℕ, if n.Prime ∧ n ∈ (D.divisors : Set ℕ) then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) := by
    have h1 : (∑' n : ℕ, if n.Prime ∧ n ∈ S₂ then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
        ∑' n : ℕ, if n.Prime ∧ n ∈ S₂' ∪ (D.divisors : Set ℕ) then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0 := by
      convert hle1
    have h2 : (∑' n : ℕ, if n.Prime ∧ n ∈ S₂' ∪ (D.divisors : Set ℕ) then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
        (∑' n : ℕ, if n.Prime ∧ n ∈ S₂' then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) +
        (∑' n : ℕ, if n.Prime ∧ n ∈ (D.divisors : Set ℕ) then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) := by
      convert hle2
    exact le_trans h1 h2
  have hb1 := hbound₁ s hs₁
  rw [hfinrank] at hb1
  have hb2 := hbound₂ s hs₂
  have hmul := mul_le_mul_of_nonneg_left hle12 (by linarith [hs.1] : 0 ≤ s - 1)
  rw [mul_add] at hmul
  have hb1' : (s - 1) * (∑' n : ℕ, if n.Prime ∧ n ∈ S₂' then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
      ((ℓ * ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹ + ε / 2 := by convert hb1
  have hb2' : (s - 1) * (∑' n : ℕ, if n.Prime ∧ n ∈ (D.divisors : Set ℕ) then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
      ε / 2 := by convert hb2
  linarith

lemma kummer2_dirichlet_upper_bound {ℓ : ℕ} (hℓ : ℓ.Prime)
    {u v : ℤ} (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hu : ∀ q : ℚ, q ^ ℓ ≠ (u : ℚ))
    (huv : ∀ c : ℕ, ∀ q : ℚ, q ^ ℓ ≠ (v : ℚ) / (u : ℚ) ^ c)
    {ε : ℝ} (hε : 0 < ε) :
    let S₂ : Set ℕ := {p | p.Prime ∧ p ≡ 1 [MOD ℓ] ∧
      (∃ r : ZMod p, r ≠ 0 ∧ r ^ ℓ = (u : ZMod p)) ∧
      (∃ r' : ZMod p, r' ≠ 0 ∧ r' ^ ℓ = (v : ZMod p))}
    ∃ δ > 0, ∀ s ∈ Set.Ioo (1 : ℝ) (1 + δ),
      (s - 1) * ∑' n : ℕ, (if n.Prime ∧ n ∈ S₂ then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
        ((ℓ * ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹ + ε := by
  obtain ⟨ζ, hζ⟩ := exists_prim_root_algClosure ℓ hℓ
  let K₀ : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.adjoin ℚ {ζ}
  have hdegα : (Polynomial.X ^ ℓ - Polynomial.C (algebraMap ℚ (AlgebraicClosure ℚ) (u : ℚ))).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.monic_X_pow_sub_C _ hℓ.ne_zero).ne_zero,
      Polynomial.natDegree_X_pow_sub_C]
    exact_mod_cast hℓ.ne_zero
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root _ hdegα
  have hα : α ^ ℓ = algebraMap ℚ (AlgebraicClosure ℚ) (u : ℚ) := by
    simpa [sub_eq_zero] using hα_root
  have hdegβ : (Polynomial.X ^ ℓ - Polynomial.C (algebraMap ℚ (AlgebraicClosure ℚ) (v : ℚ))).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.monic_X_pow_sub_C _ hℓ.ne_zero).ne_zero,
      Polynomial.natDegree_X_pow_sub_C]
    exact_mod_cast hℓ.ne_zero
  obtain ⟨β, hβ_root⟩ := IsAlgClosed.exists_root _ hdegβ
  have hβ : β ^ ℓ = algebraMap ℚ (AlgebraicClosure ℚ) (v : ℚ) := by
    simpa [sub_eq_zero] using hβ_root
  let K₁ : IntermediateField K₀ (AlgebraicClosure ℚ) := IntermediateField.adjoin K₀ {α}
  let K₂ : IntermediateField K₁ (AlgebraicClosure ℚ) := IntermediateField.adjoin K₁ {β}
  have hζ_int : IsIntegral ℚ ζ := by
    refine ⟨Polynomial.cyclotomic ℓ ℚ, Polynomial.cyclotomic.monic ℓ ℚ, ?_⟩
    rw [← Polynomial.eval_map, Polynomial.map_cyclotomic]
    exact hζ.isRoot_cyclotomic hℓ.pos
  have hminζ : minpoly ℚ ζ = Polynomial.cyclotomic ℓ ℚ := by
    apply (minpoly.eq_of_irreducible_of_monic (Polynomial.cyclotomic.irreducible_rat hℓ.pos) _
      (Polynomial.cyclotomic.monic ℓ ℚ)).symm
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
    exact hζ.isRoot_cyclotomic hℓ.pos
  let ζ₀ : K₀ := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
  have hζ₀ : IsPrimitiveRoot ζ₀ ℓ := by
    have hinj : Function.Injective (algebraMap K₀ (AlgebraicClosure ℚ)) := Subtype.val_injective
    exact (IsPrimitiveRoot.map_iff_of_injective hinj).mp hζ
  have huQ0 : (u : ℚ) ≠ 0 := by exact_mod_cast hu0
  have hvQ0 : (v : ℚ) ≠ 0 := by exact_mod_cast hv0
  have huK0 : ∀ x : K₀, x ^ ℓ ≠ algebraMap ℚ K₀ (u : ℚ) := kummer_cyclotomic_no_root hℓ hζ huQ0 hu
  have hirrα : Irreducible (Polynomial.X ^ ℓ - Polynomial.C (algebraMap ℚ K₀ (u : ℚ))) :=
    irreducible_X_pow_sub_C_of_no_root hℓ hζ₀
      ((map_ne_zero_iff _ (algebraMap ℚ K₀).injective).mpr huQ0) huK0
  have hα_eval : Polynomial.eval₂ (algebraMap K₀ (AlgebraicClosure ℚ)) α
      (Polynomial.X ^ ℓ - Polynomial.C (algebraMap ℚ K₀ (u : ℚ))) = 0 := by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hα,
      ← IsScalarTower.algebraMap_apply ℚ K₀ (AlgebraicClosure ℚ), sub_self]
  have hα_int : IsIntegral K₀ α :=
    ⟨Polynomial.X ^ ℓ - Polynomial.C (algebraMap ℚ K₀ (u : ℚ)),
      Polynomial.monic_X_pow_sub_C _ hℓ.ne_zero, hα_eval⟩
  have hminα : minpoly K₀ α = Polynomial.X ^ ℓ - Polynomial.C (algebraMap ℚ K₀ (u : ℚ)) :=
    (minpoly.eq_of_irreducible_of_monic hirrα (by rw [Polynomial.aeval_def]; exact hα_eval)
      (Polynomial.monic_X_pow_sub_C _ hℓ.ne_zero)).symm
  let ζ₁ : K₁ := algebraMap K₀ K₁ ζ₀
  have hζ₁ : IsPrimitiveRoot ζ₁ ℓ := hζ₀.map_of_injective (algebraMap K₀ K₁).injective
  have hvK1 : ∀ y : K₁, y ^ ℓ ≠ algebraMap ℚ K₁ (v : ℚ) :=
    kummer_step2_no_root hℓ hζ huQ0 hvQ0 hu hα huv
  have hirrβ : Irreducible (Polynomial.X ^ ℓ - Polynomial.C (algebraMap ℚ K₁ (v : ℚ))) :=
    irreducible_X_pow_sub_C_of_no_root hℓ hζ₁
      ((map_ne_zero_iff _ (algebraMap ℚ K₁).injective).mpr hvQ0) hvK1
  have hβ_eval : Polynomial.eval₂ (algebraMap K₁ (AlgebraicClosure ℚ)) β
      (Polynomial.X ^ ℓ - Polynomial.C (algebraMap ℚ K₁ (v : ℚ))) = 0 := by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hβ,
      ← IsScalarTower.algebraMap_apply ℚ K₁ (AlgebraicClosure ℚ), sub_self]
  have hβ_int : IsIntegral K₁ β :=
    ⟨Polynomial.X ^ ℓ - Polynomial.C (algebraMap ℚ K₁ (v : ℚ)),
      Polynomial.monic_X_pow_sub_C _ hℓ.ne_zero, hβ_eval⟩
  have hminβ : minpoly K₁ β = Polynomial.X ^ ℓ - Polynomial.C (algebraMap ℚ K₁ (v : ℚ)) :=
    (minpoly.eq_of_irreducible_of_monic hirrβ (by rw [Polynomial.aeval_def]; exact hβ_eval)
      (Polynomial.monic_X_pow_sub_C _ hℓ.ne_zero)).symm
  let pb₀ := IntermediateField.adjoin.powerBasis hζ_int
  let pb₁ := IntermediateField.adjoin.powerBasis hα_int
  let pb₂ := IntermediateField.adjoin.powerBasis hβ_int
  have hdim₀ : pb₀.dim = ℓ - 1 := by
    change (minpoly ℚ ζ).natDegree = ℓ - 1
    rw [hminζ, Polynomial.natDegree_cyclotomic, Nat.totient_prime hℓ]
  have hdim₁ : pb₁.dim = ℓ := by
    change (minpoly K₀ α).natDegree = ℓ
    rw [hminα, Polynomial.natDegree_X_pow_sub_C]
  have hdim₂ : pb₂.dim = ℓ := by
    change (minpoly K₁ β).natDegree = ℓ
    rw [hminβ, Polynomial.natDegree_X_pow_sub_C]
  have : FiniteDimensional ℚ K₀ := pb₀.finite
  have : FiniteDimensional K₀ K₁ := pb₁.finite
  have : FiniteDimensional ℚ K₁ := Module.Finite.trans K₀ K₁
  have : FiniteDimensional K₁ K₂ := pb₂.finite
  have : FiniteDimensional ℚ K₂ := Module.Finite.trans K₁ K₂
  have : NumberField K₂ := ⟨⟩
  let B01 := pb₀.basis.smulTower pb₁.basis
  let Braw := B01.smulTower pb₂.basis
  let eIdx : ((Fin pb₀.dim × Fin pb₁.dim) × Fin pb₂.dim) ≃ ((Fin (ℓ - 1) × Fin ℓ) × Fin ℓ) :=
    Equiv.prodCongr (Equiv.prodCongr (finCongr hdim₀) (finCongr hdim₁)) (finCongr hdim₂)
  let B : Module.Basis ((Fin (ℓ - 1) × Fin ℓ) × Fin ℓ) ℚ K₂ := Braw.reindex eIdx
  have hfinrank : Module.finrank ℚ K₂ = ℓ * ℓ * (ℓ - 1) := by
    rw [Module.finrank_eq_card_basis B]
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  let ζ₂ : K₂ := algebraMap K₁ K₂ ζ₁
  let α₂ : K₂ := algebraMap K₁ K₂ pb₁.gen
  let β₂ : K₂ := pb₂.gen
  have hB_apply : ∀ idx : (Fin (ℓ - 1) × Fin ℓ) × Fin ℓ,
      B idx = ζ₂ ^ idx.1.1.val * α₂ ^ idx.1.2.val * β₂ ^ idx.2.val := by
    rintro ⟨⟨i, j⟩, k⟩
    simp only [B, Braw, B01, eIdx, Module.Basis.reindex_apply, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, finCongr_symm, finCongr_apply, Prod.map_apply,
      Module.Basis.smulTower_apply, pb₀.basis_eq_pow, pb₁.basis_eq_pow, pb₂.basis_eq_pow,
      Algebra.smul_def, map_mul, map_pow, Fin.val_cast]
    rfl
  have hζ₂_pow : ζ₂ ^ ℓ = 1 := by
    rw [← map_pow, ← map_pow, hζ₀.pow_eq_one, map_one, map_one]
  have hζ₂_sum : ∑ i ∈ Finset.range ℓ, ζ₂ ^ i = 0 := by
    have : Fact ℓ.Prime := ⟨hℓ⟩
    have hζ_sum_alg : ∑ i ∈ Finset.range ℓ, ζ ^ i = 0 := by
      have hr := hζ.isRoot_cyclotomic hℓ.pos
      rw [Polynomial.IsRoot, Polynomial.cyclotomic_prime (AlgebraicClosure ℚ) ℓ, Polynomial.eval_finsetSum] at hr
      simpa using hr
    apply (IntermediateField.val K₂).injective
    rw [map_sum, map_zero, ← hζ_sum_alg]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_pow]; rfl
  have hα₂_pow : α₂ ^ ℓ = (u : K₂) := by
    apply (IntermediateField.val K₂).injective
    rw [map_pow, map_intCast]
    exact hα
  have hβ₂_pow : β₂ ^ ℓ = (v : K₂) := by
    apply (IntermediateField.val K₂).injective
    rw [map_pow, map_intCast]
    exact hβ
  exact kummer2_splitting_of_basis K₂ hℓ hfinrank B ζ₂ α₂ β₂ hB_apply hζ₂_pow hζ₂_sum hα₂_pow hβ₂_pow hε

/-! ### Section 7: Valuations, linear algebra mod ℓ, and Kummer covering of cyclic reduction primes -/

lemma padicValRat_eq_zero_of_not_dvd {p : ℕ} (hp : p.Prime) {q : ℚ}
    (hnum : ¬ (p ∣ q.num.natAbs)) (hden : ¬ (p ∣ q.den)) :
    padicValRat p q = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValRat]
  have h1 : padicValInt p q.num = 0 := by
    rw [padicValInt, padicValNat.eq_zero_of_not_dvd hnum]
  have h2 : padicValNat p q.den = 0 := padicValNat.eq_zero_of_not_dvd hden
  rw [h1, h2]; simp

lemma rat_sq_eq_one_of_padicValRat_zero {q : ℚ} (hq : q ≠ 0)
    (hval : ∀ p : ℕ, p.Prime → padicValRat p q = 0) :
    q ^ 2 = 1 := by
  have hnum1 : q.num.natAbs = 1 := by
    by_contra hne
    have hnum0 : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have : Fact p.Prime := ⟨hp⟩
    have hnotden : ¬ (p ∣ q.den) := by
      intro hd
      have hcop := q.reduced
      have h1 : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hpdvd hd
      rw [hcop] at h1
      exact hp.not_dvd_one h1
    have hv := hval p hp
    rw [padicValRat, padicValInt, padicValNat.eq_zero_of_not_dvd hnotden, Nat.cast_zero, sub_zero] at hv
    have hpos : 0 < padicValNat p q.num.natAbs := one_le_padicValNat_of_dvd hnum0 hpdvd
    omega
  have hden1 : q.den = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have : Fact p.Prime := ⟨hp⟩
    have hnotnum : ¬ (p ∣ q.num.natAbs) := by
      rw [hnum1]; exact hp.not_dvd_one
    have hv := hval p hp
    rw [padicValRat, padicValInt, padicValNat.eq_zero_of_not_dvd hnotnum, Nat.cast_zero, zero_sub] at hv
    have hpos : 0 < padicValNat p q.den := one_le_padicValNat_of_dvd q.pos.ne' hpdvd
    omega
  have hq_eq : q = (q.num : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    rw [hden1, Nat.cast_one, div_one]
  rw [hq_eq]
  have hnum_pm : q.num = 1 ∨ q.num = -1 := Int.natAbs_eq_iff.mp hnum1
  rcases hnum_pm with h1 | h1 <;> rw [h1] <;> norm_num

lemma padicValRat_zpow {p : ℕ} (hp : p.Prime) {q : ℚ} (hq : q ≠ 0) (k : ℤ) :
    padicValRat p (q ^ k) = k * padicValRat p q := by
  have : Fact p.Prime := ⟨hp⟩
  cases k with
  | ofNat n =>
    change padicValRat p (q ^ (n : ℤ)) = (n : ℤ) * padicValRat p q
    rw [zpow_natCast, padicValRat.pow q]
  | negSucc n =>
    rw [zpow_negSucc, padicValRat.inv, padicValRat.pow q, Int.negSucc_eq]
    push_cast; ring

lemma rat_exists_pow_iff_padicValRat_dvd {ℓ : ℕ} (hℓ : ℓ.Prime) (hodd : Odd ℓ)
    {q : ℚ} (hq : q ≠ 0) :
    (∃ r : ℚ, r ^ ℓ = q) ↔ (∀ p : ℕ, p.Prime → (ℓ : ℤ) ∣ padicValRat p q) := by
  constructor
  · rintro ⟨r, rfl⟩ p hp
    have : Fact p.Prime := ⟨hp⟩
    rw [padicValRat.pow r]
    exact dvd_mul_right _ _
  · intro hdvd
    let P : Finset ℕ := q.num.natAbs.primeFactors ∪ q.den.primeFactors
    let r₀ : ℚ := ∏ p ∈ P, (p : ℚ) ^ (padicValRat p q / (ℓ : ℤ))
    have hr0_pos : 0 < r₀ := by
      apply Finset.prod_pos
      intro p hp
      have hp_prime : p.Prime := by
        simp only [P, Finset.mem_union, Nat.mem_primeFactors] at hp
        rcases hp with h | h <;> exact h.1
      exact zpow_pos (by exact_mod_cast hp_prime.pos) _
    let r : ℚ := if 0 < q then r₀ else -r₀
    have hr_pow_eq : r ^ ℓ = (if 0 < q then 1 else -1) * r₀ ^ ℓ := by
      simp only [r]
      split_ifs
      · simp
      · rw [hodd.neg_pow]; ring
    have hr0_pow_val : ∀ p : ℕ, p.Prime → padicValRat p (r₀ ^ ℓ) = padicValRat p q := by
      intro p hp
      have : Fact p.Prime := ⟨hp⟩
      have hprod_val : ∀ (S : Finset ℕ) (e : ℕ → ℤ), (∀ a ∈ S, a.Prime) →
          padicValRat p (∏ a ∈ S, (a : ℚ) ^ e a) = if p ∈ S then e p else 0 := by
        intro S e hS
        induction S using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.prod_insert ha]
          have ha_p : a.Prime := hS a (Finset.mem_insert_self a t)
          have ha_ne : (a : ℚ) ^ e a ≠ 0 := zpow_ne_zero _ (by exact_mod_cast ha_p.ne_zero)
          have ht_ne : (∏ b ∈ t, (b : ℚ) ^ e b) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun b hb =>
            zpow_ne_zero _ (by exact_mod_cast (hS b (Finset.mem_insert_of_mem hb)).ne_zero))
          rw [padicValRat.mul ha_ne ht_ne, padicValRat_zpow hp (by exact_mod_cast ha_p.ne_zero),
            ih (fun b hb => hS b (Finset.mem_insert_of_mem hb))]
          by_cases hpa : p = a
          · subst hpa
            rw [padicValRat.self hp.one_lt, mul_one, if_neg ha, if_pos (Finset.mem_insert_self p t), add_zero]
          · have hnotdvd : ¬ (p ∣ a) := fun h => hpa ((Nat.prime_dvd_prime_iff_eq hp ha_p).mp h)
            have hv0 : padicValRat p (a : ℚ) = 0 := by
              rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hnotdvd]; simp
            rw [hv0, mul_zero, zero_add]
            by_cases hpt : p ∈ t
            · rw [if_pos hpt, if_pos (Finset.mem_insert_of_mem hpt)]
            · rw [if_neg hpt, if_neg (by simp [hpa, hpt])]
      have hP_prime : ∀ a ∈ P, a.Prime := by
        intro a ha
        simp only [P, Finset.mem_union, Nat.mem_primeFactors] at ha
        rcases ha with h | h <;> exact h.1
      rw [padicValRat.pow r₀, hprod_val P (fun a => padicValRat a q / (ℓ : ℤ)) hP_prime]
      by_cases hpP : p ∈ P
      · rw [if_pos hpP, Int.mul_ediv_cancel' (hdvd p hp)]
      · rw [if_neg hpP, mul_zero]
        have hnotnum : ¬ (p ∣ q.num.natAbs) := by
          intro h
          apply hpP
          simp only [P, Finset.mem_union, Nat.mem_primeFactors]
          exact Or.inl ⟨hp, h, Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)⟩
        have hnotden : ¬ (p ∣ q.den) := by
          intro h
          apply hpP
          simp only [P, Finset.mem_union, Nat.mem_primeFactors]
          exact Or.inr ⟨hp, h, q.pos.ne'⟩
        exact (padicValRat_eq_zero_of_not_dvd hp hnotnum hnotden).symm
    have hdiv_sq : (r ^ ℓ / q) ^ 2 = 1 := by
      have hr_ne : r ^ ℓ ≠ 0 := by
        rw [hr_pow_eq]
        refine mul_ne_zero (by split_ifs <;> norm_num) (pow_ne_zero _ hr0_pos.ne')
      apply rat_sq_eq_one_of_padicValRat_zero (div_ne_zero hr_ne hq)
      intro p hp
      have : Fact p.Prime := ⟨hp⟩
      rw [div_eq_mul_inv, padicValRat.mul hr_ne (inv_ne_zero hq), padicValRat.inv, hr_pow_eq]
      have hpm_val : padicValRat p ((if 0 < q then (1 : ℚ) else -1) * r₀ ^ ℓ) = padicValRat p (r₀ ^ ℓ) := by
        split_ifs
        · simp
        · simp [padicValRat.neg]
      rw [hpm_val, hr0_pow_val p hp, add_neg_cancel]
    have hdiv_pos : 0 < r ^ ℓ / q := by
      rw [hr_pow_eq]
      have hr0p : 0 < r₀ ^ ℓ := pow_pos hr0_pos ℓ
      split_ifs with hqpos
      · exact div_pos (by linarith) hqpos
      · have hqneg : q < 0 := lt_of_le_of_ne (not_lt.mp hqpos) hq
        exact div_pos_of_neg_of_neg (by linarith) hqneg
    have hdiv_one : r ^ ℓ / q = 1 := by
      have h1 : (r ^ ℓ / q - 1) * (r ^ ℓ / q + 1) = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h | h
      · linarith
      · linarith
    exact ⟨r, (div_eq_one_iff_eq hq).mp hdiv_one⟩

def clearDenom (ℓ : ℕ) (q : ℚ) : ℤ :=
  q.num * (q.den : ℤ) ^ (ℓ - 1)

lemma clearDenom_cast_rat {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (q : ℚ) :
    ((clearDenom ℓ q : ℤ) : ℚ) = q * (q.den : ℚ) ^ ℓ := by
  simp only [clearDenom, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.pos.ne'
  have hpow : (q.den : ℚ) ^ ℓ = (q.den : ℚ) * (q.den : ℚ) ^ (ℓ - 1) := by
    conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ']
  rw [hpow, ← mul_assoc, Rat.mul_den_eq_num]

lemma clearDenom_ne_zero {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {q : ℚ} (hq : q ≠ 0) :
    clearDenom ℓ q ≠ 0 := by
  intro h0
  have h1 : ((clearDenom ℓ q : ℤ) : ℚ) = 0 := by exact_mod_cast h0
  rw [clearDenom_cast_rat hℓ] at h1
  exact mul_ne_zero hq (pow_ne_zero ℓ (by exact_mod_cast q.pos.ne')) h1

lemma clearDenom_no_pow {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {q : ℚ}
    (hno : ∀ r : ℚ, r ^ ℓ ≠ q) :
    ∀ r : ℚ, r ^ ℓ ≠ (clearDenom ℓ q : ℚ) := by
  intro r hr
  rw [clearDenom_cast_rat hℓ] at hr
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.pos.ne'
  apply hno (r / (q.den : ℚ))
  rw [div_pow, hr, mul_div_cancel_right₀ _ (pow_ne_zero ℓ hden)]

lemma clearDenom_zmod_pow {ℓ p : ℕ} (hℓ : 1 ≤ ℓ) {q : ℚ} {z : (ZMod p)ˣ}
    (hred : ReducesCoordinateTo p q z.val)
    {w : (ZMod p)ˣ} (hw : w ^ ℓ = z) :
    ∃ r : ZMod p, r ≠ 0 ∧ r ^ ℓ = ((clearDenom ℓ q : ℤ) : ZMod p) := by
  have hmul_ne : w.val * (q.den : ZMod p) ≠ 0 := fun h0 =>
    hred.1 (by have := congrArg (w⁻¹.val * ·) h0; simpa [← mul_assoc] using this)
  refine ⟨w.val * (q.den : ZMod p), hmul_ne, ?_⟩
  simp only [clearDenom, Int.cast_mul, Int.cast_pow, Int.cast_natCast, mul_pow]
  have hwval : w.val ^ ℓ = z.val := by
    have := congrArg Units.val hw; simpa using this
  have hpow : (q.den : ZMod p) ^ ℓ = (q.den : ZMod p) * (q.den : ZMod p) ^ (ℓ - 1) := by
    conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ']
  rw [hwval, hpow, ← mul_assoc, hred.2]

lemma reducesCoordinateTo_mul {p : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ} {z₁ z₂ : (ZMod p)ˣ}
    (h1 : ReducesCoordinateTo p q₁ z₁.val) (h2 : ReducesCoordinateTo p q₂ z₂.val) :
    ReducesCoordinateTo p (q₁ * q₂) (z₁ * z₂).val := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hden_dvd : (q₁ * q₂).den ∣ q₁.den * q₂.den := Rat.mul_den_dvd q₁ q₂
  have hd_ne : ((q₁ * q₂).den : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ (q₁ * q₂).den := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hdvd2 : p ∣ q₁.den * q₂.den := dvd_trans hdvd hden_dvd
    rcases hp.dvd_mul.mp hdvd2 with h | h
    · exact h1.1 ((ZMod.natCast_eq_zero_iff _ _).mpr h)
    · exact h2.1 ((ZMod.natCast_eq_zero_iff _ _).mpr h)
  refine ⟨hd_ne, ?_⟩
  have hrat : ((q₁ * q₂).num : ℤ) * ((q₁.den : ℤ) * (q₂.den : ℤ)) =
      (q₁.num * q₂.num) * ((q₁ * q₂).den : ℤ) := by
    have hq : ((q₁ * q₂).num : ℚ) / ((q₁ * q₂).den : ℚ) =
        ((q₁.num : ℚ) / (q₁.den : ℚ)) * ((q₂.num : ℚ) / (q₂.den : ℚ)) := by
      rw [Rat.num_div_den, Rat.num_div_den, Rat.num_div_den]
    have hd1 : (q₁.den : ℚ) ≠ 0 := by exact_mod_cast q₁.pos.ne'
    have hd2 : (q₂.den : ℚ) ≠ 0 := by exact_mod_cast q₂.pos.ne'
    have hd12 : ((q₁ * q₂).den : ℚ) ≠ 0 := by exact_mod_cast (q₁ * q₂).pos.ne'
    have hcross : ((q₁ * q₂).num : ℚ) * ((q₁.den : ℚ) * (q₂.den : ℚ)) =
        ((q₁.num : ℚ) * (q₂.num : ℚ)) * ((q₁ * q₂).den : ℚ) := by
      field_simp [hd1, hd2, hd12] at hq
      linarith
    exact_mod_cast hcross
  have hcast := congrArg (Int.cast : ℤ → ZMod p) hrat
  simp only [Int.cast_mul, Int.cast_natCast] at hcast
  have hd12_ne : (q₁.den : ZMod p) * (q₂.den : ZMod p) ≠ 0 := mul_ne_zero h1.1 h2.1
  apply mul_right_cancel₀ hd12_ne
  calc (z₁ * z₂).val * ((q₁ * q₂).den : ZMod p) * ((q₁.den : ZMod p) * (q₂.den : ZMod p))
      = (z₁.val * (q₁.den : ZMod p)) * (z₂.val * (q₂.den : ZMod p)) * ((q₁ * q₂).den : ZMod p) := by
        simp only [Units.val_mul]; ring
    _ = ((q₁.num : ZMod p) * (q₂.num : ZMod p)) * ((q₁ * q₂).den : ZMod p) := by rw [h1.2, h2.2]
    _ = ((q₁ * q₂).num : ZMod p) * ((q₁.den : ZMod p) * (q₂.den : ZMod p)) := hcast.symm

lemma reducesCoordinateTo_pow {p : ℕ} (hp : p.Prime) {q : ℚ} {z : (ZMod p)ˣ}
    (h : ReducesCoordinateTo p q z.val) (k : ℕ) :
    ReducesCoordinateTo p (q ^ k) (z ^ k).val := by
  induction k with
  | zero =>
    haveI : Fact p.Prime := ⟨hp⟩
    simp [ReducesCoordinateTo]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact reducesCoordinateTo_mul hp ih h

lemma exists_nonzero_minor_of_indep {ι : Type*} (u v : ι → ℤ)
    (hind : ∀ m n : ℤ, (∀ i, m * u i + n * v i = 0) → m = 0 ∧ n = 0) :
    ∃ i j : ι, u i * v j - u j * v i ≠ 0 := by
  by_contra h
  push Not at h
  by_cases hu0 : ∀ i, u i = 0
  · have := hind 1 0 (fun i => by simp [hu0 i])
    omega
  · push Not at hu0
    rcases hu0 with ⟨i₀, hi₀⟩
    have := hind (v i₀) (-u i₀) (fun j => by
      have hij := h i₀ j
      linarith)
    exact hi₀ (by omega)

lemma at_most_two_dep_pairs {ι : Type*} [Fintype ι] {ℓ : ℕ} [Fact ℓ.Prime]
    (w₁ w₂ w₃ w₄ : ι → ZMod ℓ)
    (hH1 : ∀ m n : ZMod ℓ, (∀ i, m * w₁ i + n * w₂ i = 0) → (∀ i, m * w₃ i + n * w₄ i = 0) → m = 0 ∧ n = 0)
    (hH2 : ∀ k l : ZMod ℓ, (∀ i, k * w₁ i + l * w₃ i = 0) → (∀ i, k * w₂ i + l * w₄ i = 0) → k = 0 ∧ l = 0)
    (hnot1D : ¬ ∃ e : ι → ZMod ℓ,
      (∃ c, w₁ = fun i => c * e i) ∧ (∃ c, w₂ = fun i => c * e i) ∧
      (∃ c, w₃ = fun i => c * e i) ∧ (∃ c, w₄ = fun i => c * e i)) :
    let u : Option (Fin ℓ) → ι → ZMod ℓ := fun idx i =>
      match idx with | none => w₁ i | some c => (c.val : ZMod ℓ) * w₁ i + w₃ i
    let v : Option (Fin ℓ) → ι → ZMod ℓ := fun idx i =>
      match idx with | none => w₂ i | some c => (c.val : ZMod ℓ) * w₂ i + w₄ i
    let isDep : Option (Fin ℓ) → Prop := fun idx =>
      ∃ m n : ZMod ℓ, (m ≠ 0 ∨ n ≠ 0) ∧ ∀ i, m * u idx i + n * v idx i = 0
    (Finset.univ.filter isDep).card ≤ 2 := by
  intro u v isDep
  by_contra hgt
  have h3 : 3 ≤ (Finset.univ.filter isDep).card := by omega
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq h3
  have hdep_minor : ∀ idx ∈ s, ∀ α β : ι, u idx α * v idx β - u idx β * v idx α = 0 := by
    intro idx hidx α β
    rcases (Finset.mem_filter.mp (hs_sub hidx)).2 with ⟨m, n, hmn, heq⟩
    have hα := heq α
    have hβ := heq β
    rcases hmn with hm | hn
    · apply mul_left_cancel₀ hm
      calc m * (u idx α * v idx β - u idx β * v idx α)
          = (m * u idx α + n * v idx α) * v idx β - (m * u idx β + n * v idx β) * v idx α := by ring
        _ = 0 * v idx β - 0 * v idx α := by rw [hα, hβ]
        _ = m * 0 := by ring
    · apply mul_left_cancel₀ hn
      calc n * (u idx α * v idx β - u idx β * v idx α)
          = u idx α * (m * u idx β + n * v idx β) - u idx β * (m * u idx α + n * v idx α) := by ring
        _ = u idx α * 0 - u idx β * 0 := by rw [hα, hβ]
        _ = n * 0 := by ring
  -- Extract 3 distinct elements from s
  rcases Finset.card_eq_three.mp hs_card with ⟨x₁, x₂, x₃, h12, h13, h23, rfl⟩
  have hABC : ∀ α β : ι,
      w₁ α * w₂ β - w₁ β * w₂ α = 0 ∧
      (w₁ α * w₄ β - w₁ β * w₄ α) + (w₃ α * w₂ β - w₃ β * w₂ α) = 0 ∧
      w₃ α * w₄ β - w₃ β * w₄ α = 0 := by
    intro α β
    set A : ZMod ℓ := w₁ α * w₂ β - w₁ β * w₂ α
    set B : ZMod ℓ := (w₁ α * w₄ β - w₁ β * w₄ α) + (w₃ α * w₂ β - w₃ β * w₂ α)
    set C : ZMod ℓ := w₃ α * w₄ β - w₃ β * w₄ α
    have heval_none : none ∈ ({x₁, x₂, x₃} : Finset (Option (Fin ℓ))) → A = 0 := by
      intro hmem
      simpa [A, u, v] using hdep_minor none hmem α β
    have heval_some : ∀ c : Fin ℓ, some c ∈ ({x₁, x₂, x₃} : Finset (Option (Fin ℓ))) →
        A * (c.val : ZMod ℓ) ^ 2 + B * (c.val : ZMod ℓ) + C = 0 := by
      intro c hmem
      have h0 := hdep_minor (some c) hmem α β
      simp only [u, v] at h0
      calc A * (c.val : ZMod ℓ) ^ 2 + B * (c.val : ZMod ℓ) + C
          = ((c.val : ZMod ℓ) * w₁ α + w₃ α) * ((c.val : ZMod ℓ) * w₂ β + w₄ β) -
            ((c.val : ZMod ℓ) * w₁ β + w₃ β) * ((c.val : ZMod ℓ) * w₂ α + w₄ α) := by
              simp only [A, B, C]; ring
        _ = 0 := h0
    have hcast_ne : ∀ c₁ c₂ : Fin ℓ, c₁ ≠ c₂ → (c₁.val : ZMod ℓ) ≠ (c₂.val : ZMod ℓ) := by
      intro c₁ c₂ hne hEq
      have := congrArg ZMod.val hEq
      rw [ZMod.val_natCast_of_lt c₁.isLt, ZMod.val_natCast_of_lt c₂.isLt] at this
      exact hne (Fin.ext this)
    have htwo_lin : ∀ c₁ c₂ : Fin ℓ, c₁ ≠ c₂ → A = 0 →
        A * (c₁.val : ZMod ℓ) ^ 2 + B * (c₁.val : ZMod ℓ) + C = 0 →
        A * (c₂.val : ZMod ℓ) ^ 2 + B * (c₂.val : ZMod ℓ) + C = 0 →
        A = 0 ∧ B = 0 ∧ C = 0 := by
      intro c₁ c₂ hne hA h1 h2
      rw [hA, zero_mul, zero_add] at h1 h2
      have hdiff : B * ((c₁.val : ZMod ℓ) - (c₂.val : ZMod ℓ)) = 0 := by linear_combination h1 - h2
      have hB : B = 0 := (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr (hcast_ne c₁ c₂ hne))
      have hC : C = 0 := by rw [hB, zero_mul, zero_add] at h1; exact h1
      exact ⟨hA, hB, hC⟩
    cases x₁ with
    | none =>
      cases x₂ with
      | none => exact absurd rfl h12
      | some c₂ =>
        cases x₃ with
        | none => exact absurd rfl h13
        | some c₃ =>
          have hne : c₂ ≠ c₃ := fun h => h23 (congrArg some h)
          exact htwo_lin c₂ c₃ hne (heval_none (by simp))
            (heval_some c₂ (by simp)) (heval_some c₃ (by simp))
    | some c₁ =>
      cases x₂ with
      | none =>
        cases x₃ with
        | none => exact absurd rfl h23
        | some c₃ =>
          have hne : c₁ ≠ c₃ := fun h => h13 (congrArg some h)
          exact htwo_lin c₁ c₃ hne (heval_none (by simp))
            (heval_some c₁ (by simp)) (heval_some c₃ (by simp))
      | some c₂ =>
        cases x₃ with
        | none =>
          have hne : c₁ ≠ c₂ := fun h => h12 (congrArg some h)
          exact htwo_lin c₁ c₂ hne (heval_none (by simp))
            (heval_some c₁ (by simp)) (heval_some c₂ (by simp))
        | some c₃ =>
          have hc12 : c₁ ≠ c₂ := fun h => h12 (congrArg some h)
          have hc13 : c₁ ≠ c₃ := fun h => h13 (congrArg some h)
          have hc23 : c₂ ≠ c₃ := fun h => h23 (congrArg some h)
          have h1 := heval_some c₁ (by simp)
          have h2 := heval_some c₂ (by simp)
          have h3' := heval_some c₃ (by simp)
          have hd12 : (A * ((c₁.val : ZMod ℓ) + (c₂.val : ZMod ℓ)) + B) *
              ((c₁.val : ZMod ℓ) - (c₂.val : ZMod ℓ)) = 0 := by linear_combination h1 - h2
          have hd13 : (A * ((c₁.val : ZMod ℓ) + (c₃.val : ZMod ℓ)) + B) *
              ((c₁.val : ZMod ℓ) - (c₃.val : ZMod ℓ)) = 0 := by linear_combination h1 - h3'
          have hlin12 : A * ((c₁.val : ZMod ℓ) + (c₂.val : ZMod ℓ)) + B = 0 :=
            (mul_eq_zero.mp hd12).resolve_right (sub_ne_zero.mpr (hcast_ne c₁ c₂ hc12))
          have hlin13 : A * ((c₁.val : ZMod ℓ) + (c₃.val : ZMod ℓ)) + B = 0 :=
            (mul_eq_zero.mp hd13).resolve_right (sub_ne_zero.mpr (hcast_ne c₁ c₃ hc13))
          have hd23 : A * ((c₂.val : ZMod ℓ) - (c₃.val : ZMod ℓ)) = 0 := by
            linear_combination hlin12 - hlin13
          have hA : A = 0 := (mul_eq_zero.mp hd23).resolve_right (sub_ne_zero.mpr (hcast_ne c₂ c₃ hc23))
          exact htwo_lin c₁ c₂ hc12 hA h1 h2
  -- From A = 0, w₁ and w₂ are collinear; from C = 0, w₃ and w₄ are collinear
  have hcol : ∀ (x y : ι → ZMod ℓ), (∀ α β, x α * y β - x β * y α = 0) →
      (∃ i, x i ≠ 0 ∨ y i ≠ 0) →
      ∃ (e : ι → ZMod ℓ) (lam₁ lam₂ : ZMod ℓ), (lam₁ ≠ 0 ∨ lam₂ ≠ 0) ∧
        (∀ i, x i = lam₁ * e i) ∧ (∀ i, y i = lam₂ * e i) := by
    intro x y hmin hne
    rcases hne with ⟨i₀, hi₀⟩
    rcases hi₀ with hx0 | hy0
    · refine ⟨x, 1, y i₀ * (x i₀)⁻¹, Or.inl one_ne_zero, fun i => by simp, fun i => ?_⟩
      have h0 := hmin i₀ i
      have h1 : x i₀ * y i = x i * y i₀ := sub_eq_zero.mp h0
      calc y i = (x i₀)⁻¹ * (x i₀ * y i) := by rw [← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
        _ = (x i₀)⁻¹ * (x i * y i₀) := by rw [h1]
        _ = y i₀ * (x i₀)⁻¹ * x i := by ring
    · refine ⟨y, x i₀ * (y i₀)⁻¹, 1, Or.inr one_ne_zero, fun i => ?_, fun i => by simp⟩
      have h0 := hmin i i₀
      have h1 : x i * y i₀ = x i₀ * y i := sub_eq_zero.mp h0
      calc x i = (y i₀)⁻¹ * (x i * y i₀) := by rw [mul_comm (x i), ← mul_assoc, inv_mul_cancel₀ hy0, one_mul]
        _ = (y i₀)⁻¹ * (x i₀ * y i) := by rw [h1]
        _ = x i₀ * (y i₀)⁻¹ * y i := by ring
  have h12_ne : ∃ i, w₁ i ≠ 0 ∨ w₂ i ≠ 0 := by
    by_contra h0
    push Not at h0
    have := hH2 1 0 (fun i => by simp [(h0 i).1]) (fun i => by simp [(h0 i).2])
    exact one_ne_zero this.1
  have h34_ne : ∃ i, w₃ i ≠ 0 ∨ w₄ i ≠ 0 := by
    by_contra h0
    push Not at h0
    have := hH2 0 1 (fun i => by simp [(h0 i).1]) (fun i => by simp [(h0 i).2])
    exact one_ne_zero this.2
  obtain ⟨e, lam₁, lam₂, hlamne, hw1e, hw2e⟩ := hcol w₁ w₂ (fun α β => (hABC α β).1) h12_ne
  obtain ⟨f, μ₁, μ₂, hμne, hw3f, hw4f⟩ := hcol w₃ w₄ (fun α β => (hABC α β).2.2) h34_ne
  -- e and f cannot be collinear, else all 4 lie in 1D span
  have hef_not_col : ∃ α β, e α * f β - e β * f α ≠ 0 := by
    by_contra hcol_ef
    push Not at hcol_ef
    have he_ne : ∃ i, e i ≠ 0 := by
      rcases h12_ne with ⟨i, hi⟩
      refine ⟨i, fun h0 => ?_⟩
      rcases hi with h | h
      · rw [hw1e i, h0, mul_zero] at h; exact h rfl
      · rw [hw2e i, h0, mul_zero] at h; exact h rfl
    rcases he_ne with ⟨i₀, hi₀⟩
    have hf_eq : ∀ i, f i = (f i₀ * (e i₀)⁻¹) * e i := by
      intro i
      have h0 := sub_eq_zero.mp (hcol_ef i₀ i)
      calc f i = (e i₀)⁻¹ * (e i₀ * f i) := by rw [← mul_assoc, inv_mul_cancel₀ hi₀, one_mul]
        _ = (e i₀)⁻¹ * (e i * f i₀) := by rw [h0]
        _ = (f i₀ * (e i₀)⁻¹) * e i := by ring
    apply hnot1D
    refine ⟨e, ⟨lam₁, funext hw1e⟩, ⟨lam₂, funext hw2e⟩,
      ⟨μ₁ * (f i₀ * (e i₀)⁻¹), funext (fun i => by rw [hw3f i, hf_eq i]; ring)⟩,
      ⟨μ₂ * (f i₀ * (e i₀)⁻¹), funext (fun i => by rw [hw4f i, hf_eq i]; ring)⟩⟩
  rcases hef_not_col with ⟨α, β, hef_ne⟩
  have hB0 := (hABC α β).2.1
  have hB_fac : (w₁ α * w₄ β - w₁ β * w₄ α) + (w₃ α * w₂ β - w₃ β * w₂ α) =
      (lam₁ * μ₂ - lam₂ * μ₁) * (e α * f β - e β * f α) := by
    rw [hw1e α, hw1e β, hw2e α, hw2e β, hw3f α, hw3f β, hw4f α, hw4f β]
    ring
  rw [hB_fac] at hB0
  have hdet0 : lam₁ * μ₂ - lam₂ * μ₁ = 0 := (mul_eq_zero.mp hB0).resolve_right hef_ne
  have hH1_contra := hH1 lam₂ (-lam₁)
    (fun i => by rw [hw1e i, hw2e i]; ring)
    (fun i => by
      rw [hw3f i, hw4f i]
      calc lam₂ * (μ₁ * f i) + -lam₁ * (μ₂ * f i) = -(lam₁ * μ₂ - lam₂ * μ₁) * f i := by ring
        _ = 0 := by rw [hdet0]; ring)
  rcases hlamne with h | h
  · exact h (neg_eq_zero.mp hH1_contra.2)
  · exact h hH1_contra.1

/-! ### Section 8: CRT residue-class density, prime divergence, and OMA.solution -/

lemma sum_inv_mul_pred_le (P : Finset ℕ) (L : ℕ) (hL : 2 ≤ L) (hP : ∀ ℓ ∈ P, L ≤ ℓ) :
    ∑ ℓ ∈ P, ((ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹ ≤ ((L - 1 : ℕ) : ℝ)⁻¹ := by
  let M : ℕ := max L (P.sup id + 1)
  have hsub : P ⊆ Finset.Ico L M := by
    intro ℓ hℓ
    simp only [Finset.mem_Ico]
    refine ⟨hP ℓ hℓ, ?_⟩
    have hle : ℓ ≤ P.sup id := Finset.le_sup (f := id) hℓ
    have : P.sup id + 1 ≤ M := le_max_right _ _
    omega
  have hle1 : ∑ ℓ ∈ P, ((ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹ ≤ ∑ n ∈ Finset.Ico L M, ((n * (n - 1) : ℕ) : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hshift : ∑ n ∈ Finset.Ico L M, ((n * (n - 1) : ℕ) : ℝ)⁻¹ =
      ∑ k ∈ Finset.Ico (L - 1) (M - 1), (((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹)) := by
    apply Finset.sum_bij (fun n _ => n - 1)
    · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
    · intro n1 hn1 n2 hn2 h; simp only [Finset.mem_Ico] at hn1 hn2; omega
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      refine ⟨k + 1, ?_, by omega⟩
      simp only [Finset.mem_Ico]; omega
    · intro n hn
      simp only [Finset.mem_Ico] at hn
      have hn2 : 2 ≤ n := le_trans hL hn.1
      have h1 : (n - 1) + 1 = n := Nat.sub_add_cancel (by omega)
      rw [h1]
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - 1 ≠ 0)
      have hsub_cast : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
        have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub (by omega : 1 ≤ n)
        linarith
      push_cast
      field_simp [hn_ne, hn1_ne]
      linarith
  have htele : ∑ k ∈ Finset.Ico (L - 1) (M - 1), ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) =
      ((L - 1 : ℕ) : ℝ)⁻¹ - ((M - 1 : ℕ) : ℝ)⁻¹ := by
    have hneg := sum_Ico_sub_succ (fun k => -((k : ℝ)⁻¹)) (L - 1) (M - 1) (by omega)
    have hcongr : ∑ k ∈ Finset.Ico (L - 1) (M - 1), (-(((k + 1 : ℕ) : ℝ)⁻¹) - -((k : ℝ)⁻¹)) =
        ∑ k ∈ Finset.Ico (L - 1) (M - 1), ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) := by
      apply Finset.sum_congr rfl; intro k _; ring
    rw [← hcongr, hneg]; ring
  have hMnn : 0 ≤ ((M - 1 : ℕ) : ℝ)⁻¹ := by positivity
  linarith

lemma exists_prime_finset_prod_lt (L : ℕ) (hL : 5 ≤ L) {η : ℝ} (hη : 0 < η) :
    ∃ P : Finset ℕ, (∀ ℓ ∈ P, ℓ.Prime ∧ L ≤ ℓ) ∧
      (∏ ℓ ∈ P, (1 - 1 / ((ℓ : ℝ) - 1))) < η := by
  have hunbdd : ∃ P : Finset ℕ, (∀ ℓ ∈ P, ℓ.Prime ∧ L ≤ ℓ) ∧ Real.log η⁻¹ < ∑ ℓ ∈ P, (1 : ℝ) / (ℓ : ℝ) := by
    by_contra hbdd
    push Not at hbdd
    have hsum : Summable (fun p : Nat.Primes => (1 : ℝ) / (p : ℝ)) := by
      apply summable_of_sum_le (fun p => by positivity)
        (c := (∑ p ∈ (Finset.range L).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) + max (Real.log η⁻¹) 0)
      intro F
      let F_lo : Finset ℕ := (F.image (fun p : Nat.Primes => (p : ℕ))).filter (fun n => n < L)
      let F_hi : Finset ℕ := (F.image (fun p : Nat.Primes => (p : ℕ))).filter (fun n => L ≤ n)
      have hinj : Function.Injective (fun p : Nat.Primes => (p : ℕ)) := Subtype.val_injective
      have himg : ∑ p ∈ F, (1 : ℝ) / (p : ℝ) = ∑ n ∈ F.image (fun p : Nat.Primes => (p : ℕ)), (1 : ℝ) / (n : ℝ) :=
        (Finset.sum_image (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)) (g := fun p : Nat.Primes => (p : ℕ))
          (fun _ _ _ _ h => hinj h)).symm
      rw [himg]
      have hsplit : F.image (fun p : Nat.Primes => (p : ℕ)) = F_lo ∪ F_hi := by
        ext n; simp only [F_lo, F_hi, Finset.mem_union, Finset.mem_filter]; constructor
        · intro h; by_cases hlt : n < L
          · exact Or.inl ⟨h, hlt⟩
          · exact Or.inr ⟨h, not_lt.mp hlt⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr (by intro x h1 h2; simp [F_lo, F_hi] at h1 h2; omega))]
      have hlo_sub : F_lo ⊆ (Finset.range L).filter Nat.Prime := by
        intro n hn
        simp only [F_lo, Finset.mem_filter, Finset.mem_image] at hn
        rcases hn with ⟨⟨p, _, rfl⟩, hlt⟩
        simp [Finset.mem_filter, Finset.mem_range, hlt, p.prop]
      have hlo_le : ∑ n ∈ F_lo, (1 : ℝ) / (n : ℝ) ≤ ∑ p ∈ (Finset.range L).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hlo_sub (fun _ _ _ => by positivity)
      have hhi_spec : ∀ ℓ ∈ F_hi, ℓ.Prime ∧ L ≤ ℓ := by
        intro ℓ hℓ
        simp only [F_hi, Finset.mem_filter, Finset.mem_image] at hℓ
        rcases hℓ with ⟨⟨p, _, rfl⟩, hge⟩
        exact ⟨p.prop, hge⟩
      have hhi_le : ∑ ℓ ∈ F_hi, (1 : ℝ) / (ℓ : ℝ) ≤ max (Real.log η⁻¹) 0 :=
        le_trans (hbdd F_hi hhi_spec) (le_max_left _ _)
      linarith
    exact Nat.Primes.not_summable_one_div hsum
  rcases hunbdd with ⟨P, hP, hsum_gt⟩
  refine ⟨P, hP, ?_⟩
  have hprod_le : ∏ ℓ ∈ P, (1 - 1 / ((ℓ : ℝ) - 1)) ≤ ∏ ℓ ∈ P, Real.exp (-(1 / (ℓ : ℝ))) := by
    apply Finset.prod_le_prod
    · intro ℓ hℓ
      have h5 : (5 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast le_trans hL (hP ℓ hℓ).2
      have h1 : 1 / ((ℓ : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    · intro ℓ hℓ
      have h5 : (5 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast le_trans hL (hP ℓ hℓ).2
      have h1 : 1 / (ℓ : ℝ) ≤ 1 / ((ℓ : ℝ) - 1) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      have h2 := Real.add_one_le_exp (-(1 / (ℓ : ℝ)))
      linarith
  rw [← Real.exp_sum, Finset.sum_neg_distrib] at hprod_le
  have hexp_lt : Real.exp (-(∑ ℓ ∈ P, (1 : ℝ) / (ℓ : ℝ))) < η := by
    have hlt : -(∑ ℓ ∈ P, (1 : ℝ) / (ℓ : ℝ)) < -Real.log η⁻¹ := by linarith
    calc Real.exp (-(∑ ℓ ∈ P, (1 : ℝ) / (ℓ : ℝ)))
        < Real.exp (-Real.log η⁻¹) := Real.exp_lt_exp.mpr hlt
      _ = (Real.exp (Real.log η⁻¹))⁻¹ := Real.exp_neg _
      _ = (η⁻¹)⁻¹ := by rw [Real.exp_log (inv_pos.mpr hη)]
      _ = η := inv_inv η
  exact lt_of_le_of_lt hprod_le hexp_lt

lemma card_not_one_mod_primes (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime ∧ 3 ≤ ℓ)
    (Q : ℕ) [NeZero Q] (hQ : Q = ∏ ℓ ∈ P, ℓ) :
    Q.totient = ∏ ℓ ∈ P, (ℓ - 1) ∧
    (Finset.univ.filter (fun a : ZMod Q => IsUnit a ∧ ∀ ℓ ∈ P, (a.val : ZMod ℓ) ≠ 1)).card =
      ∏ ℓ ∈ P, (ℓ - 2) := by
  induction P using Finset.induction_on generalizing Q with
  | empty =>
    have hQ1 : Q = 1 := by simpa using hQ
    subst hQ1
    refine ⟨by simp, ?_⟩
    have huniv : Finset.univ.filter (fun a : ZMod 1 => IsUnit a ∧ ∀ ℓ ∈ (∅ : Finset ℕ), (a.val : ZMod ℓ) ≠ 1) =
        Finset.univ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, IsEmpty.forall_iff,
        implies_true, and_true]
      exact iff_true_intro (isUnit_of_subsingleton a)
    rw [huniv, Finset.card_univ, ZMod.card, Finset.prod_empty]
  | insert p t hp ih =>
    have hp_spec := hP p (Finset.mem_insert_self p t)
    have ht_spec : ∀ ℓ ∈ t, ℓ.Prime ∧ 3 ≤ ℓ := fun ℓ hℓ => hP ℓ (Finset.mem_insert_of_mem hℓ)
    let Qt : ℕ := ∏ ℓ ∈ t, ℓ
    have hQt_pos : 0 < Qt := Finset.prod_pos (fun ℓ hℓ => (ht_spec ℓ hℓ).1.pos)
    haveI : NeZero Qt := ⟨hQt_pos.ne'⟩
    rcases ih ht_spec Qt rfl with ⟨hQt_tot, hQt_card⟩
    have hQ_eq : Q = p * Qt := by rw [hQ, Finset.prod_insert hp]
    have hcop : Nat.Coprime p Qt := by
      apply Nat.Coprime.prod_right
      intro ℓ hℓ
      have hne : p ≠ ℓ := fun h => hp (h ▸ hℓ)
      exact (Nat.coprime_primes hp_spec.1 (ht_spec ℓ hℓ).1).mpr hne
    have hQ_tot : Q.totient = ∏ ℓ ∈ insert p t, (ℓ - 1) := by
      rw [hQ_eq, Nat.totient_mul hcop, Nat.totient_prime hp_spec.1, hQt_tot, Finset.prod_insert hp]
    refine ⟨hQ_tot, ?_⟩
    haveI : NeZero p := ⟨hp_spec.1.ne_zero⟩
    haveI : Fact p.Prime := ⟨hp_spec.1⟩
    let eCRT : ZMod Q ≃+* ZMod p × ZMod Qt :=
      (ZMod.ringEquivCongr hQ_eq).trans (ZMod.chineseRemainder hcop)
    let Ap : Finset (ZMod p) := Finset.univ.filter (fun x : ZMod p => IsUnit x ∧ x ≠ 1)
    let At : Finset (ZMod Qt) := Finset.univ.filter (fun y : ZMod Qt => IsUnit y ∧ ∀ ℓ ∈ t, (y.val : ZMod ℓ) ≠ 1)
    let A : Finset (ZMod Q) := Finset.univ.filter (fun a : ZMod Q => IsUnit a ∧ ∀ ℓ ∈ insert p t, (a.val : ZMod ℓ) ≠ 1)
    have heCRT_fst : ∀ a : ZMod Q, (eCRT a).1 = (a.val : ZMod p) := by
      intro a
      have h1 : eCRT (a.val : ZMod Q) = ((a.val : ZMod p), (a.val : ZMod Qt)) := by
        rw [map_natCast]; rfl
      rw [ZMod.natCast_zmod_val] at h1
      exact congrArg Prod.fst h1
    have heCRT_snd : ∀ a : ZMod Q, (eCRT a).2 = (a.val : ZMod Qt) := by
      intro a
      have h1 : eCRT (a.val : ZMod Q) = ((a.val : ZMod p), (a.val : ZMod Qt)) := by
        rw [map_natCast]; rfl
      rw [ZMod.natCast_zmod_val] at h1
      exact congrArg Prod.snd h1
    have hmod_compat : ∀ (a : ZMod Q) (ℓ : ℕ), ℓ ∈ t → (((eCRT a).2.val : ZMod ℓ) = (a.val : ZMod ℓ)) := by
      intro a ℓ hℓ
      have hdvd : ℓ ∣ Qt := Finset.dvd_prod_of_mem _ hℓ
      have hmod : (eCRT a).2.val % ℓ = a.val % ℓ := by
        rw [heCRT_snd a, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hdvd]
      rw [← ZMod.natCast_mod, ← ZMod.natCast_mod a.val, hmod]
    have hbij : A.card = (Ap ×ˢ At).card := by
      apply Finset.card_bij (fun a _ => eCRT a)
      · intro a ha
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        simp only [Ap, At, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        have hu_pair : IsUnit (eCRT a) := ha.1.map eCRT.toMonoidHom
        rcases Prod.isUnit_iff.mp hu_pair with ⟨hu1, hu2⟩
        refine ⟨⟨hu1, ?_⟩, ⟨hu2, ?_⟩⟩
        · rw [heCRT_fst]; exact ha.2 p (Finset.mem_insert_self p t)
        · intro ℓ hℓ
          rw [hmod_compat a ℓ hℓ]
          exact ha.2 ℓ (Finset.mem_insert_of_mem hℓ)
      · intro a₁ _ a₂ _ hEq; exact eCRT.injective hEq
      · intro b hb
        simp only [Ap, At, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        refine ⟨eCRT.symm b, ?_, eCRT.apply_symm_apply b⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        have hu_b : IsUnit b := Prod.isUnit_iff.mpr ⟨hb.1.1, hb.2.1⟩
        refine ⟨hu_b.map eCRT.symm.toMonoidHom, ?_⟩
        intro ℓ hℓ
        rcases Finset.mem_insert.mp hℓ with rfl | hℓt
        · rw [← heCRT_fst, eCRT.apply_symm_apply]; exact hb.1.2
        · rw [← hmod_compat (eCRT.symm b) ℓ hℓt, eCRT.apply_symm_apply]; exact hb.2.2 ℓ hℓt
    have hAp_card : Ap.card = p - 2 := by
      have h1 : Ap = (Finset.univ.erase (0 : ZMod p)).erase (1 : ZMod p) := by
        ext x
        simp only [Ap, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, isUnit_iff_ne_zero]
        tauto
      rw [h1, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      omega
    rw [Finset.prod_insert hp, ← hQt_card, ← hAp_card, ← Finset.card_product]
    exact hbij

lemma cyclic_mod_ell_dirichlet_upper_bound
    (Γ : Subgroup (TorusPoints ℚ))
    (g₁ g₂ : Γ)
    (S₀ : Finset ℕ)
    (hS₀_supp : ∀ p : ℕ, p.Prime → p ∉ S₀ →
      ¬ (p ∣ g₁.val.1.val.num.natAbs) ∧ ¬ (p ∣ g₁.val.1.val.den) ∧
      ¬ (p ∣ g₁.val.2.val.num.natAbs) ∧ ¬ (p ∣ g₁.val.2.val.den) ∧
      ¬ (p ∣ g₂.val.1.val.num.natAbs) ∧ ¬ (p ∣ g₂.val.1.val.den) ∧
      ¬ (p ∣ g₂.val.2.val.num.natAbs) ∧ ¬ (p ∣ g₂.val.2.val.den))
    (hS₀_prime : ∀ p ∈ S₀, p.Prime)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ)
    (hH1 : ∀ m n : ZMod ℓ,
      (∀ p : S₀, m * (padicValRat p.val g₁.val.1.val : ZMod ℓ) + n * (padicValRat p.val g₁.val.2.val : ZMod ℓ) = 0) →
      (∀ p : S₀, m * (padicValRat p.val g₂.val.1.val : ZMod ℓ) + n * (padicValRat p.val g₂.val.2.val : ZMod ℓ) = 0) →
      m = 0 ∧ n = 0)
    (hH2 : ∀ k l : ZMod ℓ,
      (∀ p : S₀, k * (padicValRat p.val g₁.val.1.val : ZMod ℓ) + l * (padicValRat p.val g₂.val.1.val : ZMod ℓ) = 0) →
      (∀ p : S₀, k * (padicValRat p.val g₁.val.2.val : ZMod ℓ) + l * (padicValRat p.val g₂.val.2.val : ZMod ℓ) = 0) →
      k = 0 ∧ l = 0)
    {ε : ℝ} (hε : 0 < ε) :
    let Bℓ : Set ℕ := {p | p ∈ cyclicReductionPrimes Γ ∧ p ≡ 1 [MOD ℓ] ∧ p ∉ S₀}
    ∃ δ > 0, ∀ s ∈ Set.Ioo (1 : ℝ) (1 + δ),
      (s - 1) * ∑' n : ℕ, (if n.Prime ∧ n ∈ Bℓ then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
        3 * ((ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹ + ε := by
  intro Bℓ
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  let a₁ : ℚ := g₁.val.1.val
  let b₁ : ℚ := g₁.val.2.val
  let a₂ : ℚ := g₂.val.1.val
  let b₂ : ℚ := g₂.val.2.val
  have ha1 : a₁ ≠ 0 := g₁.val.1.ne_zero
  have hb1 : b₁ ≠ 0 := g₁.val.2.ne_zero
  have ha2 : a₂ ≠ 0 := g₂.val.1.ne_zero
  have hb2 : b₂ ≠ 0 := g₂.val.2.ne_zero
  let w₁ : S₀ → ZMod ℓ := fun p => (padicValRat p.val a₁ : ZMod ℓ)
  let w₂ : S₀ → ZMod ℓ := fun p => (padicValRat p.val b₁ : ZMod ℓ)
  let w₃ : S₀ → ZMod ℓ := fun p => (padicValRat p.val a₂ : ZMod ℓ)
  let w₄ : S₀ → ZMod ℓ := fun p => (padicValRat p.val b₂ : ZMod ℓ)
  -- Rational combination helper: for (s, t) : ℕ × ℕ, q_u = a₁^s * a₂^t, q_v = b₁^s * b₂^t
  let pairOf : Option (Fin ℓ) → ℕ × ℕ := fun idx => match idx with | none => (1, 0) | some c => (c.val, 1)
  let qu : Option (Fin ℓ) → ℚ := fun idx => a₁ ^ (pairOf idx).1 * a₂ ^ (pairOf idx).2
  let qv : Option (Fin ℓ) → ℚ := fun idx => b₁ ^ (pairOf idx).1 * b₂ ^ (pairOf idx).2
  have hqu_ne : ∀ idx, qu idx ≠ 0 := fun idx => mul_ne_zero (pow_ne_zero _ ha1) (pow_ne_zero _ ha2)
  have hqv_ne : ∀ idx, qv idx ≠ 0 := fun idx => mul_ne_zero (pow_ne_zero _ hb1) (pow_ne_zero _ hb2)
  have hval_qu : ∀ idx (p : ℕ), p.Prime →
      padicValRat p (qu idx) = ((pairOf idx).1 : ℤ) * padicValRat p a₁ + ((pairOf idx).2 : ℤ) * padicValRat p a₂ := by
    intro idx p hp
    have : Fact p.Prime := ⟨hp⟩
    simp only [qu]
    rw [padicValRat.mul (pow_ne_zero _ ha1) (pow_ne_zero _ ha2), padicValRat.pow, padicValRat.pow]
  have hval_qv : ∀ idx (p : ℕ), p.Prime →
      padicValRat p (qv idx) = ((pairOf idx).1 : ℤ) * padicValRat p b₁ + ((pairOf idx).2 : ℤ) * padicValRat p b₂ := by
    intro idx p hp
    have : Fact p.Prime := ⟨hp⟩
    simp only [qv]
    rw [padicValRat.mul (pow_ne_zero _ hb1) (pow_ne_zero _ hb2), padicValRat.pow, padicValRat.pow]
  have hval_outside : ∀ p : ℕ, p.Prime → p ∉ S₀ →
      padicValRat p a₁ = 0 ∧ padicValRat p b₁ = 0 ∧ padicValRat p a₂ = 0 ∧ padicValRat p b₂ = 0 := by
    intro p hp hpS
    rcases hS₀_supp p hp hpS with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨padicValRat_eq_zero_of_not_dvd hp h1 h2, padicValRat_eq_zero_of_not_dvd hp h3 h4,
      padicValRat_eq_zero_of_not_dvd hp h5 h6, padicValRat_eq_zero_of_not_dvd hp h7 h8⟩
  -- Key reduction: every p ∈ Bℓ has some idx ∈ Option (Fin ℓ) where BOTH clearDenom ℓ (qu idx) and clearDenom ℓ (qv idx) are ℓ-th powers in (ZMod p)ˣ
  have hBℓ_cover : ∀ p ∈ Bℓ, ∃ idx : Option (Fin ℓ),
      (∃ r : ZMod p, r ≠ 0 ∧ r ^ ℓ = ((clearDenom ℓ (qu idx) : ℤ) : ZMod p)) ∧
      (∃ r' : ZMod p, r' ≠ 0 ∧ r' ^ ℓ = ((clearDenom ℓ (qv idx) : ℤ) : ZMod p)) := by
    intro p ⟨⟨hp, hred_all, hcyc⟩, hmod, hpS⟩
    obtain ⟨y₁, hy₁⟩ := hred_all g₁
    obtain ⟨y₂, hy₂⟩ := hred_all g₂
    let Gp := Subgroup.closure {y : TorusPoints (ZMod p) | ∃ x : Γ, ReducesTo x.val y}
    have hy1_mem : y₁ ∈ Gp := Subgroup.subset_closure ⟨g₁, hy₁⟩
    have hy2_mem : y₂ ∈ Gp := Subgroup.subset_closure ⟨g₂, hy₂⟩
    obtain ⟨z, hz⟩ := hcyc.exists_generator
    obtain ⟨k₁, hk₁⟩ := hz ⟨y₁, hy1_mem⟩
    obtain ⟨k₂, hk₂⟩ := hz ⟨y₂, hy2_mem⟩
    have hk1_val : z.val ^ k₁ = y₁ := by
      have := congrArg Subtype.val hk₁; simpa [Subgroup.coe_zpow] using this
    have hk2_val : z.val ^ k₂ = y₂ := by
      have := congrArg Subtype.val hk₂; simpa [Subgroup.coe_zpow] using this
    by_cases hdvd1 : (ℓ : ℤ) ∣ k₁
    · rcases hdvd1 with ⟨m, hm⟩
      refine ⟨none, ?_, ?_⟩
      · have hred1 : ReducesCoordinateTo p (qu none) y₁.1.val := by
          simpa [qu, pairOf, a₁] using hy₁.1
        have hw : (z.val.1 ^ m) ^ ℓ = y₁.1 := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm m ℓ, ← hm]
          exact congrArg Prod.fst hk1_val
        exact clearDenom_zmod_pow hℓ.one_le hred1 hw
      · have hred2 : ReducesCoordinateTo p (qv none) y₁.2.val := by
          simpa [qv, pairOf, b₁] using hy₁.2
        have hw : (z.val.2 ^ m) ^ ℓ = y₁.2 := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm m ℓ, ← hm]
          exact congrArg Prod.snd hk1_val
        exact clearDenom_zmod_pow hℓ.one_le hred2 hw
    · have hk1_ne : (k₁ : ZMod ℓ) ≠ 0 := by
        intro h0; exact hdvd1 ((ZMod.intCast_zmod_eq_zero_iff_dvd k₁ ℓ).mp h0)
      let c_z : ZMod ℓ := -(k₂ : ZMod ℓ) * (k₁ : ZMod ℓ)⁻¹
      let c : Fin ℓ := ⟨c_z.val, ZMod.val_lt c_z⟩
      have hdvd_comb : (ℓ : ℤ) ∣ ((c.val : ℤ) * k₁ + k₂) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        have hcval : (c.val : ZMod ℓ) = c_z := ZMod.natCast_zmod_val c_z
        rw [hcval]
        simp only [c_z, mul_assoc, inv_mul_cancel₀ hk1_ne, mul_one, neg_add_cancel]
      rcases hdvd_comb with ⟨m, hm⟩
      refine ⟨some c, ?_, ?_⟩
      · have hred1 : ReducesCoordinateTo p (qu (some c)) (y₁.1 ^ c.val * y₂.1).val := by
          simpa [qu, pairOf, a₁, a₂] using reducesCoordinateTo_mul hp
            (reducesCoordinateTo_pow hp hy₁.1 c.val) hy₂.1
        have hw : (z.val.1 ^ m) ^ ℓ = y₁.1 ^ c.val * y₂.1 := by
          have hz1 : z.val.1 ^ k₁ = y₁.1 := congrArg Prod.fst hk1_val
          have hz2 : z.val.1 ^ k₂ = y₂.1 := congrArg Prod.fst hk2_val
          rw [← hz1, ← hz2, ← zpow_natCast, ← zpow_mul, mul_comm m ℓ, ← hm, zpow_add,
            ← zpow_natCast (z.val.1 ^ k₁), ← zpow_mul, mul_comm (c.val : ℤ) k₁]
        exact clearDenom_zmod_pow hℓ.one_le hred1 hw
      · have hred2 : ReducesCoordinateTo p (qv (some c)) (y₁.2 ^ c.val * y₂.2).val := by
          simpa [qv, pairOf, b₁, b₂] using reducesCoordinateTo_mul hp
            (reducesCoordinateTo_pow hp hy₁.2 c.val) hy₂.2
        have hw : (z.val.2 ^ m) ^ ℓ = y₁.2 ^ c.val * y₂.2 := by
          have hz1 : z.val.2 ^ k₁ = y₁.2 := congrArg Prod.snd hk1_val
          have hz2 : z.val.2 ^ k₂ = y₂.2 := congrArg Prod.snd hk2_val
          rw [← hz1, ← hz2, ← zpow_natCast, ← zpow_mul, mul_comm m ℓ, ← hm, zpow_add,
            ← zpow_natCast (z.val.2 ^ k₁), ← zpow_mul, mul_comm (c.val : ℤ) k₁]
        exact clearDenom_zmod_pow hℓ.one_le hred2 hw
  -- Define vectors u idx and v idx in S₀ → ZMod ℓ
  let uV : Option (Fin ℓ) → S₀ → ZMod ℓ := fun idx p =>
    match idx with | none => w₁ p | some c => (c.val : ZMod ℓ) * w₁ p + w₃ p
  let vV : Option (Fin ℓ) → S₀ → ZMod ℓ := fun idx p =>
    match idx with | none => w₂ p | some c => (c.val : ZMod ℓ) * w₂ p + w₄ p
  have huV_eq : ∀ idx (p : S₀), (padicValRat p.val (qu idx) : ZMod ℓ) = uV idx p := by
    intro idx p
    rw [hval_qu idx p.val (hS₀_prime p.val p.property)]
    cases idx with
    | none => simp [pairOf, uV, w₁]
    | some c => simp [pairOf, uV, w₁, w₃]
  have hvV_eq : ∀ idx (p : S₀), (padicValRat p.val (qv idx) : ZMod ℓ) = vV idx p := by
    intro idx p
    rw [hval_qv idx p.val (hS₀_prime p.val p.property)]
    cases idx with
    | none => simp [pairOf, vV, w₂]
    | some c => simp [pairOf, vV, w₂, w₄]
  -- Split on whether {w₁, w₂, w₃, w₄} lie in a 1D span over ZMod ℓ
  by_cases h1D : ∃ e : S₀ → ZMod ℓ,
      (∃ c, w₁ = fun i => c * e i) ∧ (∃ c, w₂ = fun i => c * e i) ∧
      (∃ c, w₃ = fun i => c * e i) ∧ (∃ c, w₄ = fun i => c * e i)
  · -- Case 1: 1D span! Pick one generator among a₁, b₁, a₂, b₂ whose valuation vector is nonzero mod ℓ
    rcases h1D with ⟨e, ⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩, ⟨c₃, hc₃⟩, ⟨c₄, hc₄⟩⟩
    have hc_ne : c₁ ≠ 0 ∨ c₂ ≠ 0 := by
      by_contra h0; push Not at h0
      have := hH2 1 0
        (fun p => by
          have h1 : (padicValRat p.val (g₁.val.1 : ℚ) : ZMod ℓ) = c₁ * e p := congrFun hc₁ p
          rw [h1, h0.1]; simp)
        (fun p => by
          have h2 : (padicValRat p.val (g₁.val.2 : ℚ) : ZMod ℓ) = c₂ * e p := congrFun hc₂ p
          rw [h2, h0.2]; simp)
      exact one_ne_zero this.1
    have he_ne : ∃ p₀ : S₀, e p₀ ≠ 0 := by
      by_contra h0; push Not at h0
      have := hH2 1 0
        (fun p => by
          have h1 : (padicValRat p.val (g₁.val.1 : ℚ) : ZMod ℓ) = c₁ * e p := congrFun hc₁ p
          rw [h1, h0 p]; simp)
        (fun p => by
          have h2 : (padicValRat p.val (g₁.val.2 : ℚ) : ZMod ℓ) = c₂ * e p := congrFun hc₂ p
          rw [h2, h0 p]; simp)
      exact one_ne_zero this.1
    -- Let q₀ be a₁ if c₁ ≠ 0, else b₁ (so q₀ is NOT an ℓ-th power in ℚ!)
    let q₀ : ℚ := if c₁ ≠ 0 then a₁ else b₁
    let c₀ : ZMod ℓ := if c₁ ≠ 0 then c₁ else c₂
    have hc0_ne : c₀ ≠ 0 := by
      simp only [c₀]; split_ifs with h; exact h; exact hc_ne.resolve_left h
    have hq0_ne : q₀ ≠ 0 := by simp only [q₀]; split_ifs <;> assumption
    have hq0_val : ∀ p : S₀, (padicValRat p.val q₀ : ZMod ℓ) = c₀ * e p := by
      intro p; simp only [q₀, c₀]; split_ifs with h
      · exact congrFun hc₁ p
      · exact congrFun hc₂ p
    have hq0_no_pow : ∀ r : ℚ, r ^ ℓ ≠ q₀ := by
      intro r hr
      rcases he_ne with ⟨p₀, hp0⟩
      have hdvd := (rat_exists_pow_iff_padicValRat_dvd hℓ hℓ_odd hq0_ne).mp ⟨r, hr⟩ p₀.val (hS₀_prime _ p₀.property)
      have hz0 : (padicValRat p₀.val q₀ : ZMod ℓ) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mpr hdvd
      rw [hq0_val p₀] at hz0
      exact mul_ne_zero hc0_ne hp0 hz0
    -- Every p ∈ Bℓ has clearDenom ℓ q₀ an ℓ-th power in (ZMod p)ˣ
    have hBℓ_sub : Bℓ ⊆ {p | p.Prime ∧ p ≡ 1 [MOD ℓ] ∧ ∃ r : ZMod p, r ≠ 0 ∧ r ^ ℓ = ((clearDenom ℓ q₀ : ℤ) : ZMod p)} := by
      intro p hpB
      have hp : p.Prime := hpB.1.1
      have hmod : p ≡ 1 [MOD ℓ] := hpB.2.1
      have hpS : p ∉ S₀ := hpB.2.2
      refine ⟨hp, hmod, ?_⟩
      obtain ⟨y₁, hy₁⟩ := hpB.1.2.1 g₁
      obtain ⟨y₂, hy₂⟩ := hpB.1.2.1 g₂
      let Gp := Subgroup.closure {y : TorusPoints (ZMod p) | ∃ x : Γ, ReducesTo x.val y}
      obtain ⟨z, hz⟩ := hpB.1.2.2.exists_generator
      obtain ⟨k₁, hk₁⟩ := hz ⟨y₁, Subgroup.subset_closure ⟨g₁, hy₁⟩⟩
      obtain ⟨k₂, hk₂⟩ := hz ⟨y₂, Subgroup.subset_closure ⟨g₂, hy₂⟩⟩
      have hk1_val : z.val ^ k₁ = y₁ := by have := congrArg Subtype.val hk₁; simpa [Subgroup.coe_zpow] using this
      have hk2_val : z.val ^ k₂ = y₂ := by have := congrArg Subtype.val hk₂; simpa [Subgroup.coe_zpow] using this
      -- Since q_u = a₁^s a₂^t and q_v = b₁^s b₂^t have valuations (s c₁ + t c₃) e and (s c₂ + t c₄) e,
      -- and by H2 they can't BOTH be zero, one of them has coefficient d ≠ 0 times c₀ e!
      obtain ⟨idx, ⟨r₁, hr10, hr1pow⟩, ⟨r₂, hr20, hr2pow⟩⟩ := hBℓ_cover p hpB
      let cu : ZMod ℓ := ((pairOf idx).1 : ZMod ℓ) * c₁ + ((pairOf idx).2 : ZMod ℓ) * c₃
      let cv : ZMod ℓ := ((pairOf idx).1 : ZMod ℓ) * c₂ + ((pairOf idx).2 : ZMod ℓ) * c₄
      have hcuv_ne : cu ≠ 0 ∨ cv ≠ 0 := by
        by_contra h0; push Not at h0
        have hH2_app := hH2 ((pairOf idx).1 : ZMod ℓ) ((pairOf idx).2 : ZMod ℓ)
          (fun q => by
            have h1 := congrFun hc₁ q; have h3 := congrFun hc₃ q
            simp only [w₁, w₃, a₁, a₂] at h1 h3
            rw [h1, h3]
            calc ((pairOf idx).1 : ZMod ℓ) * (c₁ * e q) + ((pairOf idx).2 : ZMod ℓ) * (c₃ * e q)
                = cu * e q := by simp only [cu]; ring
              _ = 0 := by rw [h0.1, zero_mul])
          (fun q => by
            have h2 := congrFun hc₂ q; have h4 := congrFun hc₄ q
            simp only [w₂, w₄, b₁, b₂] at h2 h4
            rw [h2, h4]
            calc ((pairOf idx).1 : ZMod ℓ) * (c₂ * e q) + ((pairOf idx).2 : ZMod ℓ) * (c₄ * e q)
                = cv * e q := by simp only [cv]; ring
              _ = 0 := by rw [h0.2, zero_mul])
        cases idx with
        | none => exact (one_ne_zero : (1 : ZMod ℓ) ≠ 0) (by simpa [pairOf] using hH2_app.1)
        | some c => exact (one_ne_zero : (1 : ZMod ℓ) ≠ 0) (by simpa [pairOf] using hH2_app.2)
      -- Helper: if q_comb has valuation d * (c₀ e) with d ≠ 0 and clearDenom ℓ q_comb is an ℓ-th power mod p,
      -- then q₀ / q_comb^{inv d} is an ℓ-th power in ℚ (with prime support in S₀, hence coprime to p!), so q₀ is an ℓ-th power mod p!
      have htransfer : ∀ (q_c : ℚ) (d_c : ZMod ℓ), q_c ≠ 0 → d_c ≠ 0 →
          (∀ q : S₀, (padicValRat q.val q_c : ZMod ℓ) = d_c * e q) →
          (∀ q : ℕ, q.Prime → q ∉ S₀ → padicValRat q q_c = 0) →
          (∃ r : ZMod p, r ≠ 0 ∧ r ^ ℓ = ((clearDenom ℓ q_c : ℤ) : ZMod p)) →
          ∃ r : ZMod p, r ≠ 0 ∧ r ^ ℓ = ((clearDenom ℓ q₀ : ℤ) : ZMod p) := by
        intro q_c d_c hqc_ne hdc_ne hqc_S hqc_out ⟨rc, hrc0, hrcpow⟩
        let inv_z : ZMod ℓ := c₀ * d_c⁻¹
        let m : ℕ := inv_z.val
        have hratio_pow : ∃ t : ℚ, t ^ ℓ = q₀ * (q_c ^ m)⁻¹ := by
          rw [rat_exists_pow_iff_padicValRat_dvd hℓ hℓ_odd (mul_ne_zero hq0_ne (inv_ne_zero (pow_ne_zero m hqc_ne)))]
          intro q hq_prime
          have : Fact q.Prime := ⟨hq_prime⟩
          rw [padicValRat.mul hq0_ne (inv_ne_zero (pow_ne_zero m hqc_ne)), padicValRat.inv, padicValRat.pow]
          by_cases hqS : q ∈ S₀
          · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast
            have hm_cast : (m : ZMod ℓ) = c₀ * d_c⁻¹ := ZMod.natCast_zmod_val inv_z
            rw [hq0_val ⟨q, hqS⟩, hqc_S ⟨q, hqS⟩, hm_cast]
            have hcalc : c₀ * e ⟨q, hqS⟩ + -(c₀ * d_c⁻¹ * (d_c * e ⟨q, hqS⟩)) = 0 := by
              rw [← mul_assoc (c₀ * d_c⁻¹), mul_assoc c₀, inv_mul_cancel₀ hdc_ne, mul_one]; ring
            exact hcalc
          · have hq0_out : padicValRat q q₀ = 0 := by
              have ho := hval_outside q hq_prime hqS
              simp only [q₀]; split_ifs
              · exact ho.1
              · exact ho.2.1
            rw [hq0_out, hqc_out q hq_prime hqS]; simp
        rcases hratio_pow with ⟨t, ht⟩
        have ht_ne : t ≠ 0 := by
          intro h0; rw [h0, zero_pow hℓ.ne_zero] at ht
          exact mul_ne_zero hq0_ne (inv_ne_zero (pow_ne_zero m hqc_ne)) ht.symm
        haveI : Fact p.Prime := ⟨hp⟩
        -- Both t.num and t.den are not divisible by p (since padicValRat p t = 0!)
        have ht_val0 : padicValRat p t = 0 := by
          have h1 : (ℓ : ℤ) * padicValRat p t = padicValRat p (q₀ * (q_c ^ m)⁻¹) := by
            rw [← ht, padicValRat.pow]
          have hq0_p : padicValRat p q₀ = 0 := by
            have ho := hval_outside p hp hpS
            simp only [q₀]; split_ifs; exact ho.1; exact ho.2.1
          rw [padicValRat.mul hq0_ne (inv_ne_zero (pow_ne_zero m hqc_ne)), padicValRat.inv,
            padicValRat.pow, hq0_p, hqc_out p hp hpS] at h1
          simp at h1
          exact h1.resolve_left hℓ.ne_zero
        have ht_nd : ¬ (p ∣ t.num.natAbs) ∧ ¬ (p ∣ t.den) := by
          constructor
          · intro hdvd
            have hnotden : ¬ (p ∣ t.den) := fun hd =>
              hp.not_dvd_one (t.reduced ▸ Nat.dvd_gcd hdvd hd)
            rw [padicValRat, padicValInt, padicValNat.eq_zero_of_not_dvd hnotden, Nat.cast_zero, sub_zero] at ht_val0
            have hpos := one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr ht_ne)) hdvd
            omega
          · intro hdvd
            have hnotnum : ¬ (p ∣ t.num.natAbs) := fun hn =>
              hp.not_dvd_one (t.reduced ▸ Nat.dvd_gcd hn hdvd)
            rw [padicValRat, padicValInt, padicValNat.eq_zero_of_not_dvd hnotnum, Nat.cast_zero, zero_sub] at ht_val0
            have hpos := one_le_padicValNat_of_dvd t.pos.ne' hdvd
            omega
        have ht_num_ne : (t.num : ZMod p) ≠ 0 := by
          intro h0; exact ht_nd.1 (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0))
        have ht_den_ne : (t.den : ZMod p) ≠ 0 := by
          intro h0; exact ht_nd.2 ((ZMod.natCast_eq_zero_iff _ p).mp h0)
        have hq0_den_ne : (q₀.den : ZMod p) ≠ 0 := by
          have ho := hS₀_supp p hp hpS
          intro h0
          have hdvd := (ZMod.natCast_eq_zero_iff _ p).mp h0
          simp only [q₀] at hdvd; split_ifs at hdvd
          · exact ho.2.1 hdvd
          · exact ho.2.2.2.1 hdvd
        have hqc_den_ne : (q_c.den : ZMod p) ≠ 0 := by
          intro h0
          have hdvd := (ZMod.natCast_eq_zero_iff _ p).mp h0
          have hnotnum : ¬ (p ∣ q_c.num.natAbs) := fun hn =>
            hp.not_dvd_one (q_c.reduced ▸ Nat.dvd_gcd hn hdvd)
          have hv := hqc_out p hp hpS
          rw [padicValRat, padicValInt, padicValNat.eq_zero_of_not_dvd hnotnum, Nat.cast_zero, zero_sub] at hv
          have hpos := one_le_padicValNat_of_dvd q_c.pos.ne' hdvd
          omega
        -- Integer identity: (clearDenom ℓ q₀) * (t.den)^ℓ * (q_c.den)^(m*ℓ) = (t.num)^ℓ * (clearDenom ℓ q_c)^m * (q₀.den)^ℓ
        have hint_id : (clearDenom ℓ q₀ : ℤ) * (t.den : ℤ) ^ ℓ * ((q_c.den : ℤ) ^ m) ^ ℓ =
            t.num ^ ℓ * (clearDenom ℓ q_c : ℤ) ^ m * (q₀.den : ℤ) ^ ℓ := by
          have hq_eq : q₀ = t ^ ℓ * q_c ^ m := by
            rw [ht, mul_assoc, inv_mul_cancel₀ (pow_ne_zero m hqc_ne), mul_one]
          have hrat_id : ((clearDenom ℓ q₀ : ℤ) : ℚ) * (t.den : ℚ) ^ ℓ * ((q_c.den : ℚ) ^ m) ^ ℓ =
              (t.num : ℚ) ^ ℓ * ((clearDenom ℓ q_c : ℤ) : ℚ) ^ m * (q₀.den : ℚ) ^ ℓ := by
            rw [clearDenom_cast_rat hℓ.one_le q₀, clearDenom_cast_rat hℓ.one_le q_c, hq_eq, mul_pow]
            have htn : (t.num : ℚ) = t * (t.den : ℚ) := (Rat.mul_den_eq_num t).symm
            rw [htn, mul_pow, ← pow_mul, mul_comm m ℓ, pow_mul]
            ring
          exact_mod_cast hrat_id
        have hcast := congrArg (Int.cast : ℤ → ZMod p) hint_id
        simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast] at hcast
        let r_fin : ZMod p := (t.num : ZMod p) * rc ^ m * (q₀.den : ZMod p) *
            ((t.den : ZMod p) * (q_c.den : ZMod p) ^ m)⁻¹
        have hr_fin_ne : r_fin ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero (mul_ne_zero ht_num_ne (pow_ne_zero m hrc0)) hq0_den_ne)
            (inv_ne_zero (mul_ne_zero ht_den_ne (pow_ne_zero m hqc_den_ne)))
        refine ⟨r_fin, hr_fin_ne, ?_⟩
        simp only [r_fin, mul_pow, inv_pow]
        rw [← pow_mul, mul_comm m ℓ, pow_mul, hrcpow]
        have hden_pow_ne : (t.den : ZMod p) ^ ℓ * ((q_c.den : ZMod p) ^ m) ^ ℓ ≠ 0 :=
          mul_ne_zero (pow_ne_zero ℓ ht_den_ne) (pow_ne_zero ℓ (pow_ne_zero m hqc_den_ne))
        apply mul_right_cancel₀ hden_pow_ne
        calc (t.num : ZMod p) ^ ℓ * ((clearDenom ℓ q_c : ℤ) : ZMod p) ^ m * (q₀.den : ZMod p) ^ ℓ *
              ((t.den : ZMod p) ^ ℓ * ((q_c.den : ZMod p) ^ m) ^ ℓ)⁻¹ *
              ((t.den : ZMod p) ^ ℓ * ((q_c.den : ZMod p) ^ m) ^ ℓ)
            = (t.num : ZMod p) ^ ℓ * ((clearDenom ℓ q_c : ℤ) : ZMod p) ^ m * (q₀.den : ZMod p) ^ ℓ := by
              rw [mul_assoc, inv_mul_cancel₀ hden_pow_ne, mul_one]
          _ = ((clearDenom ℓ q₀ : ℤ) : ZMod p) * (t.den : ZMod p) ^ ℓ * ((q_c.den : ZMod p) ^ m) ^ ℓ := hcast.symm
          _ = ((clearDenom ℓ q₀ : ℤ) : ZMod p) * ((t.den : ZMod p) ^ ℓ * ((q_c.den : ZMod p) ^ m) ^ ℓ) := by ring
      rcases hcuv_ne with hcu | hcv
      · exact htransfer (qu idx) cu (hqu_ne idx) hcu
          (fun q => by
            rw [huV_eq idx q]
            have h1 := congrFun hc₁ q; have h3 := congrFun hc₃ q
            cases idx with
            | none => simpa [uV, cu, pairOf] using h1
            | some c =>
              simp only [uV, cu, pairOf]
              rw [h1, h3]; ring)
          (fun q hqp hqS => by
            rw [hval_qu idx q hqp, (hval_outside q hqp hqS).1, (hval_outside q hqp hqS).2.2.1]; simp)
          ⟨r₁, hr10, hr1pow⟩
      · exact htransfer (qv idx) cv (hqv_ne idx) hcv
          (fun q => by
            rw [hvV_eq idx q]
            have h2 := congrFun hc₂ q; have h4 := congrFun hc₄ q
            cases idx with
            | none => simpa [vV, cv, pairOf] using h2
            | some c =>
              simp only [vV, cv, pairOf]
              rw [h2, h4]; ring)
          (fun q hqp hqS => by
            rw [hval_qv idx q hqp, (hval_outside q hqp hqS).2.1, (hval_outside q hqp hqS).2.2.2]; simp)
          ⟨r₂, hr20, hr2pow⟩
    obtain ⟨δ, hδ, hbound⟩ := kummer1_dirichlet_upper_bound hℓ (clearDenom_ne_zero hℓ.one_le hq0_ne)
      (clearDenom_no_pow hℓ.one_le hq0_no_pow) hε
    refine ⟨δ, hδ, ?_⟩
    intro s hs
    have hle := dirichlet_tsum_mono hBℓ_sub hs.1
    have hb := hbound s hs
    have hinv_nn : (0 : ℝ) ≤ ((ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹ := by positivity
    have hmul' : (s - 1) * ∑' n : ℕ, (if n.Prime ∧ n ∈ Bℓ then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
        ((ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹ + ε := by
      have hle' : (∑' n : ℕ, if n.Prime ∧ n ∈ Bℓ then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
          (∑' n : ℕ, if n.Prime ∧ n ∈ {p | p.Prime ∧ p ≡ 1 [MOD ℓ] ∧ ∃ r : ZMod p, r ≠ 0 ∧ r ^ ℓ = ((clearDenom ℓ q₀ : ℤ) : ZMod p)} then
            Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) := by convert hle
      have hmul1 := mul_le_mul_of_nonneg_left hle' (by linarith [hs.1] : 0 ≤ s - 1)
      have hb1 : (s - 1) * ∑' n : ℕ, (if n.Prime ∧ n ∈ {p | p.Prime ∧ p ≡ 1 [MOD ℓ] ∧ ∃ r : ZMod p, r ≠ 0 ∧ r ^ ℓ = ((clearDenom ℓ q₀ : ℤ) : ZMod p)} then
            Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤ ((ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹ + ε := by convert hb
      exact le_trans hmul1 hb1
    linarith
  · -- Case 2: NOT 1D span! At most 2 dependent pairs in Option (Fin ℓ)!
    let isDep : Option (Fin ℓ) → Prop := fun idx =>
      ∃ m n : ZMod ℓ, (m ≠ 0 ∨ n ≠ 0) ∧ ∀ p : S₀, m * uV idx p + n * vV idx p = 0
    have hcard_dep : (Finset.univ.filter isDep).card ≤ 2 :=
      at_most_two_dep_pairs w₁ w₂ w₃ w₄ hH1 hH2 h1D
    let S_idx : Option (Fin ℓ) → Set ℕ := fun idx =>
      {p | p.Prime ∧ p ≡ 1 [MOD ℓ] ∧
        (∃ r : ZMod p, r ≠ 0 ∧ r ^ ℓ = ((clearDenom ℓ (qu idx) : ℤ) : ZMod p)) ∧
        (∃ r' : ZMod p, r' ≠ 0 ∧ r' ^ ℓ = ((clearDenom ℓ (qv idx) : ℤ) : ZMod p))}
    have hBℓ_biUnion : Bℓ ⊆ ⋃ idx ∈ (Finset.univ : Finset (Option (Fin ℓ))), S_idx idx := by
      intro p hpB
      obtain ⟨idx, h1, h2⟩ := hBℓ_cover p hpB
      exact Set.mem_iUnion₂.mpr ⟨idx, Finset.mem_univ idx, ⟨hpB.1.1, hpB.2.1, h1, h2⟩⟩
    -- Per-index Dirichlet upper bound
    let eps_i : ℝ := ε / ((ℓ + 1 : ℕ) : ℝ)
    have heps_i : 0 < eps_i := by positivity
    have hbound_idx : ∀ idx : Option (Fin ℓ),
        ∃ δ > 0, ∀ s ∈ Set.Ioo (1 : ℝ) (1 + δ),
          (s - 1) * ∑' n : ℕ, (if n.Prime ∧ n ∈ S_idx idx then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
            (if isDep idx then ((ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹ else ((ℓ * ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹) + eps_i := by
      intro idx
      by_cases hdep : isDep idx
      · -- At least one of uV idx or vV idx is nonzero by H2
        have huv_ne : (∃ p : S₀, uV idx p ≠ 0) ∨ (∃ p : S₀, vV idx p ≠ 0) := by
          by_contra h0; push Not at h0
          have hH2_app := hH2 ((pairOf idx).1 : ZMod ℓ) ((pairOf idx).2 : ZMod ℓ)
            (fun p => by
              have hp0 := h0.1 p
              cases idx with
              | none => simpa [uV, pairOf] using hp0
              | some c => simpa [uV, pairOf] using hp0)
            (fun p => by
              have hp0 := h0.2 p
              cases idx with
              | none => simpa [vV, pairOf] using hp0
              | some c => simpa [vV, pairOf] using hp0)
          cases idx with
          | none => exact (one_ne_zero : (1 : ZMod ℓ) ≠ 0) (by simpa [pairOf] using hH2_app.1)
          | some c => exact (one_ne_zero : (1 : ZMod ℓ) ≠ 0) (by simpa [pairOf] using hH2_app.2)
        rcases huv_ne with ⟨p₀, hp0⟩ | ⟨p₀, hp0⟩
        · have hno : ∀ r : ℚ, r ^ ℓ ≠ qu idx := by
            intro r hr
            have hdvd := (rat_exists_pow_iff_padicValRat_dvd hℓ hℓ_odd (hqu_ne idx)).mp ⟨r, hr⟩
              p₀.val (hS₀_prime _ p₀.property)
            have hz0 : (padicValRat p₀.val (qu idx) : ZMod ℓ) = 0 :=
              (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mpr hdvd
            rw [huV_eq idx p₀] at hz0; exact hp0 hz0
          obtain ⟨δ, hδ, hb⟩ := kummer1_dirichlet_upper_bound hℓ (clearDenom_ne_zero hℓ.one_le (hqu_ne idx))
            (clearDenom_no_pow hℓ.one_le hno) heps_i
          refine ⟨δ, hδ, fun s hs => ?_⟩
          simp only [hdep, ↓reduceIte]
          have hsub : S_idx idx ⊆ {p | p.Prime ∧ p ≡ 1 [MOD ℓ] ∧ ∃ r : ZMod p, r ≠ 0 ∧ r ^ ℓ = ((clearDenom ℓ (qu idx) : ℤ) : ZMod p)} :=
            fun p hp => ⟨hp.1, hp.2.1, hp.2.2.1⟩
          have hle0 := dirichlet_tsum_mono hsub hs.1
          have hle0' : (∑' n : ℕ, if n.Prime ∧ n ∈ S_idx idx then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
              (∑' n : ℕ, if n.Prime ∧ n ∈ {p | p.Prime ∧ p ≡ 1 [MOD ℓ] ∧ ∃ r : ZMod p, r ≠ 0 ∧ r ^ ℓ = ((clearDenom ℓ (qu idx) : ℤ) : ZMod p)} then
                Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) := by convert hle0
          have hle' := mul_le_mul_of_nonneg_left hle0' (by linarith [hs.1] : 0 ≤ s - 1)
          have hb' : (s - 1) * ∑' n : ℕ, (if n.Prime ∧ n ∈ {p | p.Prime ∧ p ≡ 1 [MOD ℓ] ∧ ∃ r : ZMod p, r ≠ 0 ∧ r ^ ℓ = ((clearDenom ℓ (qu idx) : ℤ) : ZMod p)} then
                Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤ ((ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹ + eps_i := by convert hb s hs
          exact le_trans hle' hb'
        · have hno : ∀ r : ℚ, r ^ ℓ ≠ qv idx := by
            intro r hr
            have hdvd := (rat_exists_pow_iff_padicValRat_dvd hℓ hℓ_odd (hqv_ne idx)).mp ⟨r, hr⟩
              p₀.val (hS₀_prime _ p₀.property)
            have hz0 : (padicValRat p₀.val (qv idx) : ZMod ℓ) = 0 :=
              (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mpr hdvd
            rw [hvV_eq idx p₀] at hz0; exact hp0 hz0
          obtain ⟨δ, hδ, hb⟩ := kummer1_dirichlet_upper_bound hℓ (clearDenom_ne_zero hℓ.one_le (hqv_ne idx))
            (clearDenom_no_pow hℓ.one_le hno) heps_i
          refine ⟨δ, hδ, fun s hs => ?_⟩
          simp only [hdep, ↓reduceIte]
          have hsub : S_idx idx ⊆ {p | p.Prime ∧ p ≡ 1 [MOD ℓ] ∧ ∃ r : ZMod p, r ≠ 0 ∧ r ^ ℓ = ((clearDenom ℓ (qv idx) : ℤ) : ZMod p)} :=
            fun p hp => ⟨hp.1, hp.2.1, hp.2.2.2⟩
          have hle0 := dirichlet_tsum_mono hsub hs.1
          have hle0' : (∑' n : ℕ, if n.Prime ∧ n ∈ S_idx idx then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
              (∑' n : ℕ, if n.Prime ∧ n ∈ {p | p.Prime ∧ p ≡ 1 [MOD ℓ] ∧ ∃ r : ZMod p, r ≠ 0 ∧ r ^ ℓ = ((clearDenom ℓ (qv idx) : ℤ) : ZMod p)} then
                Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) := by convert hle0
          have hle' := mul_le_mul_of_nonneg_left hle0' (by linarith [hs.1] : 0 ≤ s - 1)
          have hb' : (s - 1) * ∑' n : ℕ, (if n.Prime ∧ n ∈ {p | p.Prime ∧ p ≡ 1 [MOD ℓ] ∧ ∃ r : ZMod p, r ≠ 0 ∧ r ^ ℓ = ((clearDenom ℓ (qv idx) : ℤ) : ZMod p)} then
                Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤ ((ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹ + eps_i := by convert hb s hs
          exact le_trans hle' hb'
      · -- Independent pair! Use kummer2_dirichlet_upper_bound!
        have hno_u : ∀ r : ℚ, r ^ ℓ ≠ qu idx := by
          intro r hr
          apply hdep
          refine ⟨1, 0, Or.inl one_ne_zero, fun p => ?_⟩
          have hdvd := (rat_exists_pow_iff_padicValRat_dvd hℓ hℓ_odd (hqu_ne idx)).mp ⟨r, hr⟩
            p.val (hS₀_prime _ p.property)
          have hz0 : (padicValRat p.val (qu idx) : ZMod ℓ) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mpr hdvd
          rw [huV_eq idx p] at hz0; simp [hz0]
        have hno_uv : ∀ (c : ℕ) (r : ℚ), r ^ ℓ ≠ (clearDenom ℓ (qv idx) : ℚ) / (clearDenom ℓ (qu idx) : ℚ) ^ c := by
          intro c r hr
          rw [clearDenom_cast_rat hℓ.one_le (qv idx), clearDenom_cast_rat hℓ.one_le (qu idx), mul_pow] at hr
          have hden_v : ((qv idx).den : ℚ) ≠ 0 := by exact_mod_cast (qv idx).pos.ne'
          have hden_u : ((qu idx).den : ℚ) ≠ 0 := by exact_mod_cast (qu idx).pos.ne'
          let r' : ℚ := r * ((qu idx).den : ℚ) ^ c / ((qv idx).den : ℚ)
          have hr'_pow : r' ^ ℓ = qv idx / (qu idx) ^ c := by
            simp only [r', div_pow, mul_pow, hr]
            rw [← pow_mul, ← pow_mul, mul_comm c ℓ]
            field_simp [hden_v, hden_u, hqu_ne idx]
          apply hdep
          refine ⟨-(c : ZMod ℓ), 1, Or.inr one_ne_zero, fun p => ?_⟩
          have hp_pr := hS₀_prime p.val p.property
          have : Fact p.val.Prime := ⟨hp_pr⟩
          have hdvd := (rat_exists_pow_iff_padicValRat_dvd hℓ hℓ_odd
            (div_ne_zero (hqv_ne idx) (pow_ne_zero c (hqu_ne idx)))).mp ⟨r', hr'_pow⟩ p.val hp_pr
          have hz0 : (padicValRat p.val (qv idx / (qu idx) ^ c) : ZMod ℓ) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mpr hdvd
          rw [div_eq_mul_inv, padicValRat.mul (hqv_ne idx) (inv_ne_zero (pow_ne_zero c (hqu_ne idx))),
            padicValRat.inv, padicValRat.pow] at hz0
          push_cast at hz0
          rw [huV_eq idx p, hvV_eq idx p] at hz0
          linear_combination hz0
        obtain ⟨δ, hδ, hb⟩ := kummer2_dirichlet_upper_bound hℓ
          (clearDenom_ne_zero hℓ.one_le (hqu_ne idx)) (clearDenom_ne_zero hℓ.one_le (hqv_ne idx))
          (clearDenom_no_pow hℓ.one_le hno_u) hno_uv heps_i
        refine ⟨δ, hδ, fun s hs => ?_⟩
        simp only [hdep, ↓reduceIte]
        convert hb s hs
    -- Take min of the ℓ + 1 deltas
    let δ_of : Option (Fin ℓ) → ℝ := fun idx => (hbound_idx idx).choose
    have hδ_pos : ∀ idx, 0 < δ_of idx := fun idx => (hbound_idx idx).choose_spec.1
    have hδ_spec : ∀ idx s, s ∈ Set.Ioo (1 : ℝ) (1 + δ_of idx) →
        (s - 1) * ∑' n : ℕ, (if n.Prime ∧ n ∈ S_idx idx then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
          (if isDep idx then ((ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹ else ((ℓ * ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹) + eps_i :=
      fun idx => (hbound_idx idx).choose_spec.2
    let δ : ℝ := (Finset.univ : Finset (Option (Fin ℓ))).inf' Finset.univ_nonempty δ_of
    have hδ : 0 < δ := by
      rw [Finset.lt_inf'_iff]; intro idx _; exact hδ_pos idx
    refine ⟨δ, hδ, ?_⟩
    intro s hs
    have hsum_le : (s - 1) * ∑' n : ℕ, (if n.Prime ∧ n ∈ Bℓ then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
        ∑ idx : Option (Fin ℓ), ((if isDep idx then ((ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹ else ((ℓ * ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹) + eps_i) := by
      have h1 := dirichlet_tsum_mono hBℓ_biUnion hs.1
      have h2 := dirichlet_tsum_finset_biUnion_le (Finset.univ : Finset (Option (Fin ℓ))) S_idx hs.1
      have h12 : (∑' n : ℕ, if n.Prime ∧ n ∈ Bℓ then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
          ∑ idx : Option (Fin ℓ), ∑' n : ℕ, (if n.Prime ∧ n ∈ S_idx idx then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) := by
        have h1' : (∑' n : ℕ, if n.Prime ∧ n ∈ Bℓ then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
            ∑' n : ℕ, if n.Prime ∧ n ∈ (⋃ idx ∈ (Finset.univ : Finset (Option (Fin ℓ))), S_idx idx) then
              Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0 := by convert h1
        have h2' : (∑' n : ℕ, if n.Prime ∧ n ∈ (⋃ idx ∈ (Finset.univ : Finset (Option (Fin ℓ))), S_idx idx) then
              Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
            ∑ idx : Option (Fin ℓ), ∑' n : ℕ, (if n.Prime ∧ n ∈ S_idx idx then Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) := by convert h2
        exact le_trans h1' h2'
      have hmul := mul_le_mul_of_nonneg_left h12 (by linarith [hs.1] : 0 ≤ s - 1)
      rw [Finset.mul_sum] at hmul
      refine le_trans hmul (Finset.sum_le_sum fun idx _ => ?_)
      have hsi : s ∈ Set.Ioo (1 : ℝ) (1 + δ_of idx) :=
        ⟨hs.1, lt_of_lt_of_le hs.2 (by linarith [Finset.inf'_le δ_of (Finset.mem_univ idx)])⟩
      exact hδ_spec idx s hsi
    -- Bound the sum of reciprocals by 3 / (ℓ * (ℓ - 1)) + ε
    have hcard_univ : (Finset.univ : Finset (Option (Fin ℓ))).card = ℓ + 1 := by simp
    have hsum_eps : ∑ _idx : Option (Fin ℓ), eps_i = ε := by
      rw [Finset.sum_const, hcard_univ, nsmul_eq_mul]
      simp only [eps_i]
      field_simp [(by positivity : ((ℓ + 1 : ℕ) : ℝ) ≠ 0)]
    have hsum_deg : ∑ idx : Option (Fin ℓ),
        (if isDep idx then ((ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹ else ((ℓ * ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹) ≤
        3 * ((ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹ := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ isDep]
      have hpart1 : ∑ idx ∈ Finset.univ.filter isDep,
          (if isDep idx then ((ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹ else ((ℓ * ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹) =
          ((Finset.univ.filter isDep).card : ℝ) * ((ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹ := by
        have hc : ∑ idx ∈ Finset.univ.filter isDep,
            (if isDep idx then ((ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹ else ((ℓ * ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹) =
            ∑ _idx ∈ Finset.univ.filter isDep, ((ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹ :=
          Finset.sum_congr rfl (fun idx hidx => by simp [(Finset.mem_filter.mp hidx).2])
        rw [hc, Finset.sum_const, nsmul_eq_mul]
      have hpart2 : ∑ idx ∈ Finset.univ.filter (fun idx => ¬ isDep idx),
          (if isDep idx then ((ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹ else ((ℓ * ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹) =
          ((Finset.univ.filter (fun idx => ¬ isDep idx)).card : ℝ) * ((ℓ * ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹ := by
        have hc : ∑ idx ∈ Finset.univ.filter (fun idx => ¬ isDep idx),
            (if isDep idx then ((ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹ else ((ℓ * ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹) =
            ∑ _idx ∈ Finset.univ.filter (fun idx => ¬ isDep idx), ((ℓ * ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹ :=
          Finset.sum_congr rfl (fun idx hidx => by simp [(Finset.mem_filter.mp hidx).2])
        rw [hc, Finset.sum_const, nsmul_eq_mul]
      rw [hpart1, hpart2]
      have hcard_not : (Finset.univ.filter (fun idx => ¬ isDep idx)).card ≤ ℓ + 1 := by
        have hle := Finset.card_filter_le (Finset.univ : Finset (Option (Fin ℓ))) (fun idx => ¬ isDep idx)
        rwa [hcard_univ] at hle
      have hcard_not_le : ((Finset.univ.filter (fun idx => ¬ isDep idx)).card : ℝ) * ((ℓ * ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹ ≤
          ((ℓ + 1 : ℕ) : ℝ) * ((ℓ * ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_not) (by positivity)
      have hcard_dep_le : ((Finset.univ.filter isDep).card : ℝ) * ((ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹ ≤
          2 * ((ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_dep) (by positivity)
      -- Wait: if (ℓ + 1) / ℓ ≤ 2 (true for ℓ ≥ 1) and dep ≤ 2: wait, (ℓ+1)/ℓ can be > 1!
      -- Tighter bound: let k = card(dep) ≤ 2, then card(¬dep) = ℓ + 1 - k!
      -- Check: k + (ℓ + 1 - k)/ℓ ≤ 3 iff k * ℓ + ℓ + 1 - k ≤ 3 * ℓ iff (k - 2) * ℓ + (1 - k) ≤ 0!
      -- For k = 0: -2ℓ + 1 ≤ 0 (true for ℓ ≥ 1)!
      -- For k = 1: -ℓ ≤ 0!
      -- For k = 2: -1 ≤ 0!
      have hcard_sum : (Finset.univ.filter isDep).card + (Finset.univ.filter (fun idx => ¬ isDep idx)).card = ℓ + 1 := by
        rw [Finset.card_filter_add_card_filter_not, hcard_univ]
      set k : ℕ := (Finset.univ.filter isDep).card
      have hk_le : k ≤ 2 := hcard_dep
      have hnot_eq : (Finset.univ.filter (fun idx => ¬ isDep idx)).card = ℓ + 1 - k := by omega
      rw [hnot_eq]
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ.pos
      have hℓ1_pos : (0 : ℝ) < ((ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast (by have := hℓ.two_le; omega : 0 < ℓ - 1)
      have hden_pos : (0 : ℝ) < (ℓ : ℝ) * (ℓ : ℝ) * ((ℓ - 1 : ℕ) : ℝ) := by positivity
      have hcast1 : ((ℓ * (ℓ - 1) : ℕ) : ℝ) = (ℓ : ℝ) * ((ℓ - 1 : ℕ) : ℝ) := by push_cast; rfl
      have hcast2 : ((ℓ * ℓ * (ℓ - 1) : ℕ) : ℝ) = (ℓ : ℝ) * (ℓ : ℝ) * ((ℓ - 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast1, hcast2]
      have hnum_le : ((k : ℝ) * (ℓ : ℝ) + ((ℓ + 1 - k : ℕ) : ℝ)) ≤ 3 * (ℓ : ℝ) := by
        have hk_sub : ((ℓ + 1 - k : ℕ) : ℝ) = (ℓ : ℝ) + 1 - (k : ℝ) := by
          have hk_le' : k ≤ ℓ + 1 := by have := hℓ.two_le; omega
          have := (Nat.cast_sub hk_le' : ((ℓ + 1 - k : ℕ) : ℝ) = ((ℓ + 1 : ℕ) : ℝ) - (k : ℝ))
          push_cast at this ⊢
          linarith
        rw [hk_sub]
        have hkR : (k : ℝ) ≤ 2 := by exact_mod_cast hk_le
        have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ.two_le
        nlinarith
      have hdiv := div_le_div_of_nonneg_right hnum_le hden_pos.le
      have hL_eq : (k : ℝ) * ((ℓ : ℝ) * ((ℓ - 1 : ℕ) : ℝ))⁻¹ +
          ((ℓ + 1 - k : ℕ) : ℝ) * ((ℓ : ℝ) * (ℓ : ℝ) * ((ℓ - 1 : ℕ) : ℝ))⁻¹ =
          ((k : ℝ) * (ℓ : ℝ) + ((ℓ + 1 - k : ℕ) : ℝ)) / ((ℓ : ℝ) * (ℓ : ℝ) * ((ℓ - 1 : ℕ) : ℝ)) := by
        field_simp [hℓ_pos.ne', hℓ1_pos.ne']
      have hR_eq : 3 * ((ℓ : ℝ) * ((ℓ - 1 : ℕ) : ℝ))⁻¹ =
          (3 * (ℓ : ℝ)) / ((ℓ : ℝ) * (ℓ : ℝ) * ((ℓ - 1 : ℕ) : ℝ)) := by
        field_simp [hℓ_pos.ne', hℓ1_pos.ne']
      linarith
    rw [Finset.sum_add_distrib, hsum_eps] at hsum_le
    linarith

end OMA_mo_86237_Proof

theorem OMA.solution : type_of% @OMA.S_mo_86237.main := by
  intro Γ ⟨e⟩ hpos
  by_contra hno_H
  let g₁ : Γ := e (Multiplicative.ofAdd (1, 0))
  let g₂ : Γ := e (Multiplicative.ofAdd (0, 1))
  have hgen : ∀ x : Γ, ∃ k l : ℤ, x = g₁ ^ k * g₂ ^ l := by
    intro x
    let p : ℤ × ℤ := Multiplicative.toAdd (e.symm x)
    refine ⟨p.1, p.2, ?_⟩
    have h1 : e.symm x = Multiplicative.ofAdd (p.1, p.2) := by
      simp [p]
    have h2 : (Multiplicative.ofAdd (p.1, p.2) : Multiplicative (ℤ × ℤ)) =
        (Multiplicative.ofAdd (1, 0)) ^ p.1 * (Multiplicative.ofAdd (0, 1)) ^ p.2 := by
      rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
      congr 1; ext <;> simp
    calc x = e (e.symm x) := (e.apply_symm_apply x).symm
      _ = e ((Multiplicative.ofAdd (1, 0)) ^ p.1 * (Multiplicative.ofAdd (0, 1)) ^ p.2) := by rw [h1, h2]
      _ = g₁ ^ p.1 * g₂ ^ p.2 := by rw [map_mul, map_zpow, map_zpow]
  -- Support of primes dividing numerators or denominators of g₁, g₂
  let S₀ : Finset ℕ :=
    (g₁.val.1.val.num.natAbs.primeFactors ∪ g₁.val.1.val.den.primeFactors) ∪
    (g₁.val.2.val.num.natAbs.primeFactors ∪ g₁.val.2.val.den.primeFactors) ∪
    (g₂.val.1.val.num.natAbs.primeFactors ∪ g₂.val.1.val.den.primeFactors) ∪
    (g₂.val.2.val.num.natAbs.primeFactors ∪ g₂.val.2.val.den.primeFactors)
  have hS₀_prime : ∀ p ∈ S₀, p.Prime := by
    intro p hp
    simp only [S₀, Finset.mem_union, Nat.mem_primeFactors] at hp
    rcases hp with (((h | h) | (h | h)) | (h | h)) | (h | h) <;> exact h.1
  have hS₀_supp : ∀ p : ℕ, p.Prime → p ∉ S₀ →
      ¬ (p ∣ g₁.val.1.val.num.natAbs) ∧ ¬ (p ∣ g₁.val.1.val.den) ∧
      ¬ (p ∣ g₁.val.2.val.num.natAbs) ∧ ¬ (p ∣ g₁.val.2.val.den) ∧
      ¬ (p ∣ g₂.val.1.val.num.natAbs) ∧ ¬ (p ∣ g₂.val.1.val.den) ∧
      ¬ (p ∣ g₂.val.2.val.num.natAbs) ∧ ¬ (p ∣ g₂.val.2.val.den) := by
    intro p hp hpS
    have h1n : g₁.val.1.val.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr g₁.val.1.ne_zero)
    have h1d : g₁.val.1.val.den ≠ 0 := g₁.val.1.val.pos.ne'
    have h2n : g₁.val.2.val.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr g₁.val.2.ne_zero)
    have h2d : g₁.val.2.val.den ≠ 0 := g₁.val.2.val.pos.ne'
    have h3n : g₂.val.1.val.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr g₂.val.1.ne_zero)
    have h3d : g₂.val.1.val.den ≠ 0 := g₂.val.1.val.pos.ne'
    have h4n : g₂.val.2.val.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr g₂.val.2.ne_zero)
    have h4d : g₂.val.2.val.den ≠ 0 := g₂.val.2.val.pos.ne'
    simp only [S₀, Finset.mem_union, Nat.mem_primeFactors, not_or] at hpS
    refine ⟨fun h => hpS.1.1.1.1 ⟨hp, h, h1n⟩, fun h => hpS.1.1.1.2 ⟨hp, h, h1d⟩,
      fun h => hpS.1.1.2.1 ⟨hp, h, h2n⟩, fun h => hpS.1.1.2.2 ⟨hp, h, h2d⟩,
      fun h => hpS.1.2.1 ⟨hp, h, h3n⟩, fun h => hpS.1.2.2 ⟨hp, h, h3d⟩,
      fun h => hpS.2.1 ⟨hp, h, h4n⟩, fun h => hpS.2.2 ⟨hp, h, h4d⟩⟩
  -- Build nonzero integer minors D₁ (for H1) and D₂ (for H2)
  let w₁ : S₀ → ℤ := fun p => padicValRat p.val g₁.val.1.val
  let w₂ : S₀ → ℤ := fun p => padicValRat p.val g₁.val.2.val
  let w₃ : S₀ → ℤ := fun p => padicValRat p.val g₂.val.1.val
  let w₄ : S₀ → ℤ := fun p => padicValRat p.val g₂.val.2.val
  have hH1_Z : ∀ m n : ℤ, (∀ i : S₀ ⊕ S₀, m * Sum.elim w₁ w₃ i + n * Sum.elim w₂ w₄ i = 0) → m = 0 ∧ n = 0 := by
    intro m n h0
    by_contra hne
    have hmn : 2 * m ≠ 0 ∨ 2 * n ≠ 0 := by
      by_contra h'; push Not at h'; exact hne ⟨by omega, by omega⟩
    have hsq1 : (g₁.val.1.val ^ m * g₁.val.2.val ^ n) ^ 2 = 1 := by
      apply OMA_mo_86237_Proof.rat_sq_eq_one_of_padicValRat_zero
        (mul_ne_zero (zpow_ne_zero m g₁.val.1.ne_zero) (zpow_ne_zero n g₁.val.2.ne_zero))
      intro p hp
      have : Fact p.Prime := ⟨hp⟩
      rw [padicValRat.mul (zpow_ne_zero m g₁.val.1.ne_zero) (zpow_ne_zero n g₁.val.2.ne_zero),
        OMA_mo_86237_Proof.padicValRat_zpow hp g₁.val.1.ne_zero,
        OMA_mo_86237_Proof.padicValRat_zpow hp g₁.val.2.ne_zero]
      by_cases hpS : p ∈ S₀
      · exact h0 (Sum.inl ⟨p, hpS⟩)
      · rcases hS₀_supp p hp hpS with ⟨h1, h2, h3, h4, _⟩
        rw [OMA_mo_86237_Proof.padicValRat_eq_zero_of_not_dvd hp h1 h2,
          OMA_mo_86237_Proof.padicValRat_eq_zero_of_not_dvd hp h3 h4]; simp
    have hsq2 : (g₂.val.1.val ^ m * g₂.val.2.val ^ n) ^ 2 = 1 := by
      apply OMA_mo_86237_Proof.rat_sq_eq_one_of_padicValRat_zero
        (mul_ne_zero (zpow_ne_zero m g₂.val.1.ne_zero) (zpow_ne_zero n g₂.val.2.ne_zero))
      intro p hp
      have : Fact p.Prime := ⟨hp⟩
      rw [padicValRat.mul (zpow_ne_zero m g₂.val.1.ne_zero) (zpow_ne_zero n g₂.val.2.ne_zero),
        OMA_mo_86237_Proof.padicValRat_zpow hp g₂.val.1.ne_zero,
        OMA_mo_86237_Proof.padicValRat_zpow hp g₂.val.2.ne_zero]
      by_cases hpS : p ∈ S₀
      · exact h0 (Sum.inr ⟨p, hpS⟩)
      · rcases hS₀_supp p hp hpS with ⟨_, _, _, _, h5, h6, h7, h8⟩
        rw [OMA_mo_86237_Proof.padicValRat_eq_zero_of_not_dvd hp h5 h6,
          OMA_mo_86237_Proof.padicValRat_eq_zero_of_not_dvd hp h7 h8]; simp
    have hu1 : g₁.val.1 ^ (2 * m) * g₁.val.2 ^ (2 * n) = 1 := by
      apply Units.ext
      simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_one]
      calc g₁.val.1.val ^ (2 * m) * g₁.val.2.val ^ (2 * n)
          = (g₁.val.1.val ^ m * g₁.val.2.val ^ n) ^ 2 := by
            rw [mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
            congr 1 <;> congr 1 <;> omega
        _ = 1 := hsq1
    have hu2 : g₂.val.1 ^ (2 * m) * g₂.val.2 ^ (2 * n) = 1 := by
      apply Units.ext
      simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_one]
      calc g₂.val.1.val ^ (2 * m) * g₂.val.2.val ^ (2 * n)
          = (g₂.val.1.val ^ m * g₂.val.2.val ^ n) ^ 2 := by
            rw [mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
            congr 1 <;> congr 1 <;> omega
        _ = 1 := hsq2
    exact hno_H (OMA_mo_86237_Proof.exists_proper_alg_subgroup_of_char_rel Γ g₁ g₂ hgen (2 * m) (2 * n) hmn hu1 hu2)
  have hH2_Z : ∀ k l : ℤ, (∀ i : S₀ ⊕ S₀, k * Sum.elim w₁ w₂ i + l * Sum.elim w₃ w₄ i = 0) → k = 0 ∧ l = 0 := by
    intro k l h0
    have hsq1 : (g₁.val.1.val ^ k * g₂.val.1.val ^ l) ^ 2 = 1 := by
      apply OMA_mo_86237_Proof.rat_sq_eq_one_of_padicValRat_zero
        (mul_ne_zero (zpow_ne_zero k g₁.val.1.ne_zero) (zpow_ne_zero l g₂.val.1.ne_zero))
      intro p hp
      have : Fact p.Prime := ⟨hp⟩
      rw [padicValRat.mul (zpow_ne_zero k g₁.val.1.ne_zero) (zpow_ne_zero l g₂.val.1.ne_zero),
        OMA_mo_86237_Proof.padicValRat_zpow hp g₁.val.1.ne_zero,
        OMA_mo_86237_Proof.padicValRat_zpow hp g₂.val.1.ne_zero]
      by_cases hpS : p ∈ S₀
      · exact h0 (Sum.inl ⟨p, hpS⟩)
      · rcases hS₀_supp p hp hpS with ⟨h1, h2, _, _, h5, h6, _, _⟩
        rw [OMA_mo_86237_Proof.padicValRat_eq_zero_of_not_dvd hp h1 h2,
          OMA_mo_86237_Proof.padicValRat_eq_zero_of_not_dvd hp h5 h6]; simp
    have hsq2 : (g₁.val.2.val ^ k * g₂.val.2.val ^ l) ^ 2 = 1 := by
      apply OMA_mo_86237_Proof.rat_sq_eq_one_of_padicValRat_zero
        (mul_ne_zero (zpow_ne_zero k g₁.val.2.ne_zero) (zpow_ne_zero l g₂.val.2.ne_zero))
      intro p hp
      have : Fact p.Prime := ⟨hp⟩
      rw [padicValRat.mul (zpow_ne_zero k g₁.val.2.ne_zero) (zpow_ne_zero l g₂.val.2.ne_zero),
        OMA_mo_86237_Proof.padicValRat_zpow hp g₁.val.2.ne_zero,
        OMA_mo_86237_Proof.padicValRat_zpow hp g₂.val.2.ne_zero]
      by_cases hpS : p ∈ S₀
      · exact h0 (Sum.inr ⟨p, hpS⟩)
      · rcases hS₀_supp p hp hpS with ⟨_, _, h3, h4, _, _, h7, h8⟩
        rw [OMA_mo_86237_Proof.padicValRat_eq_zero_of_not_dvd hp h3 h4,
          OMA_mo_86237_Proof.padicValRat_eq_zero_of_not_dvd hp h7 h8]; simp
    have hpow_one : g₁ ^ (2 * k) * g₂ ^ (2 * l) = 1 := by
      apply Subtype.ext
      apply Prod.ext
      · apply Units.ext
        have hf : ((g₁ ^ (2 * k) * g₂ ^ (2 * l) : Γ).val.1).val =
            g₁.val.1.val ^ (2 * k) * g₂.val.1.val ^ (2 * l) := by
          simp only [Subgroup.coe_mul, Subgroup.coe_zpow, Prod.fst_mul]
          have h1 : (g₁.val ^ (2 * k)).1 = g₁.val.1 ^ (2 * k) := rfl
          have h2 : (g₂.val ^ (2 * l)).1 = g₂.val.1 ^ (2 * l) := rfl
          rw [h1, h2]; simp
        rw [hf, Subgroup.coe_one, Prod.fst_one, Units.val_one]
        calc g₁.val.1.val ^ (2 * k) * g₂.val.1.val ^ (2 * l)
            = (g₁.val.1.val ^ k * g₂.val.1.val ^ l) ^ 2 := by
              rw [mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
              congr 1 <;> congr 1 <;> omega
          _ = 1 := hsq1
      · apply Units.ext
        have hs : ((g₁ ^ (2 * k) * g₂ ^ (2 * l) : Γ).val.2).val =
            g₁.val.2.val ^ (2 * k) * g₂.val.2.val ^ (2 * l) := by
          simp only [Subgroup.coe_mul, Subgroup.coe_zpow, Prod.snd_mul]
          have h1 : (g₁.val ^ (2 * k)).2 = g₁.val.2 ^ (2 * k) := rfl
          have h2 : (g₂.val ^ (2 * l)).2 = g₂.val.2 ^ (2 * l) := rfl
          rw [h1, h2]; simp
        rw [hs, Subgroup.coe_one, Prod.snd_one, Units.val_one]
        calc g₁.val.2.val ^ (2 * k) * g₂.val.2.val ^ (2 * l)
            = (g₁.val.2.val ^ k * g₂.val.2.val ^ l) ^ 2 := by
              rw [mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
              congr 1 <;> congr 1 <;> omega
          _ = 1 := hsq2
    have hpair : e (Multiplicative.ofAdd (2 * k, 2 * l)) = e 1 := by
      have h2 : (Multiplicative.ofAdd (2 * k, 2 * l) : Multiplicative (ℤ × ℤ)) =
          (Multiplicative.ofAdd (1, 0)) ^ (2 * k) * (Multiplicative.ofAdd (0, 1)) ^ (2 * l) := by
        rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]; congr 1; ext <;> simp
      rw [h2, map_mul, map_zpow, map_zpow, map_one]
      exact hpow_one
    have hinj := e.injective hpair
    have hadd := congrArg Multiplicative.toAdd hinj
    simp only [toAdd_ofAdd, toAdd_one, Prod.mk_eq_zero] at hadd
    omega
  obtain ⟨α₁, β₁, hD1⟩ := OMA_mo_86237_Proof.exists_nonzero_minor_of_indep
    (Sum.elim w₁ w₃) (Sum.elim w₂ w₄) hH1_Z
  obtain ⟨α₂, β₂, hD2⟩ := OMA_mo_86237_Proof.exists_nonzero_minor_of_indep
    (Sum.elim w₁ w₂) (Sum.elim w₃ w₄) hH2_Z
  let D₁ : ℤ := Sum.elim w₁ w₃ α₁ * Sum.elim w₂ w₄ β₁ - Sum.elim w₁ w₃ β₁ * Sum.elim w₂ w₄ α₁
  let D₂ : ℤ := Sum.elim w₁ w₂ α₂ * Sum.elim w₃ w₄ β₂ - Sum.elim w₁ w₂ β₂ * Sum.elim w₃ w₄ α₂
  -- Positive lower bound from HasPositivePrimeDensity
  obtain ⟨c, hc_pos, δ_lo, hδ_lo, hlower⟩ := OMA_mo_86237_Proof.positive_density_dirichlet_lower_bound hpos
  let L : ℕ := max (max (max D₁.natAbs D₂.natAbs + 1) 5) (Nat.ceil (16 / c) + 2)
  have hL5 : 5 ≤ L := le_trans (le_max_right _ _) (le_max_left _ _)
  have h3_div_L : 3 * ((L - 1 : ℕ) : ℝ)⁻¹ < c / 4 := by
    have hL_ge : (16 / c : ℝ) + 1 ≤ ((L - 1 : ℕ) : ℝ) := by
      have h1 : Nat.ceil (16 / c) + 1 ≤ L - 1 := by
        have := le_max_right (max (max D₁.natAbs D₂.natAbs + 1) 5) (Nat.ceil (16 / c) + 2)
        omega
      have h2 : (16 / c : ℝ) ≤ (Nat.ceil (16 / c) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (16 / c) : ℝ) + 1 ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    have hpos : (0 : ℝ) < ((L - 1 : ℕ) : ℝ) := by linarith [div_pos (by norm_num : (0 : ℝ) < 16) hc_pos]
    rw [← div_eq_mul_inv, div_lt_iff₀ hpos]
    have hmul : (c / 4) * (16 / c + 1) = 4 + c / 4 := by field_simp [hc_pos.ne']; ring
    nlinarith
  obtain ⟨P, hP, hP_prod⟩ := OMA_mo_86237_Proof.exists_prime_finset_prod_lt L hL5 (by linarith : 0 < c / 4)
  -- Check H1 and H2 hold mod ℓ for every ℓ ∈ P
  have hH1_mod : ∀ ℓ ∈ P, ∀ m n : ZMod ℓ,
      (∀ p : S₀, m * (w₁ p : ZMod ℓ) + n * (w₂ p : ZMod ℓ) = 0) →
      (∀ p : S₀, m * (w₃ p : ZMod ℓ) + n * (w₄ p : ZMod ℓ) = 0) → m = 0 ∧ n = 0 := by
    intro ℓ hℓP m n h1 h2
    have hℓ_pr := (hP ℓ hℓP).1
    haveI : Fact ℓ.Prime := ⟨hℓ_pr⟩
    have hall : ∀ i : S₀ ⊕ S₀, m * ((Sum.elim w₁ w₃ i : ℤ) : ZMod ℓ) + n * ((Sum.elim w₂ w₄ i : ℤ) : ZMod ℓ) = 0 := by
      intro i; cases i with | inl p => exact h1 p | inr p => exact h2 p
    have hD1_ne : (D₁ : ZMod ℓ) ≠ 0 := by
      intro h0
      have hdvd : ℓ ∣ D₁.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd D₁ ℓ).mp h0)
      have hpos : 0 < D₁.natAbs := Int.natAbs_pos.mpr hD1
      have hle := Nat.le_of_dvd hpos hdvd
      have hℓ_ge : D₁.natAbs + 1 ≤ ℓ := by
        have h1' := (hP ℓ hℓP).2
        have h2' : D₁.natAbs + 1 ≤ L :=
          le_trans (Nat.add_le_add_right (le_max_left _ _) 1) (le_trans (le_max_left _ _) (le_max_left _ _))
        omega
      omega
    have hm_zero : m * (D₁ : ZMod ℓ) = 0 := by
      have hα := hall α₁; have hβ := hall β₁
      calc m * (D₁ : ZMod ℓ)
          = (m * ((Sum.elim w₁ w₃ α₁ : ℤ) : ZMod ℓ) + n * ((Sum.elim w₂ w₄ α₁ : ℤ) : ZMod ℓ)) *
              ((Sum.elim w₂ w₄ β₁ : ℤ) : ZMod ℓ) -
            (m * ((Sum.elim w₁ w₃ β₁ : ℤ) : ZMod ℓ) + n * ((Sum.elim w₂ w₄ β₁ : ℤ) : ZMod ℓ)) *
              ((Sum.elim w₂ w₄ α₁ : ℤ) : ZMod ℓ) := by
              simp only [D₁]; push_cast; ring
        _ = 0 := by rw [hα, hβ]; ring
    have hn_zero : n * (D₁ : ZMod ℓ) = 0 := by
      have hα := hall α₁; have hβ := hall β₁
      calc n * (D₁ : ZMod ℓ)
          = ((Sum.elim w₁ w₃ α₁ : ℤ) : ZMod ℓ) *
              (m * ((Sum.elim w₁ w₃ β₁ : ℤ) : ZMod ℓ) + n * ((Sum.elim w₂ w₄ β₁ : ℤ) : ZMod ℓ)) -
            ((Sum.elim w₁ w₃ β₁ : ℤ) : ZMod ℓ) *
              (m * ((Sum.elim w₁ w₃ α₁ : ℤ) : ZMod ℓ) + n * ((Sum.elim w₂ w₄ α₁ : ℤ) : ZMod ℓ)) := by
              simp only [D₁]; push_cast; ring
        _ = 0 := by rw [hα, hβ]; ring
    exact ⟨(mul_eq_zero.mp hm_zero).resolve_right hD1_ne, (mul_eq_zero.mp hn_zero).resolve_right hD1_ne⟩
  have hH2_mod : ∀ ℓ ∈ P, ∀ k l : ZMod ℓ,
      (∀ p : S₀, k * (w₁ p : ZMod ℓ) + l * (w₃ p : ZMod ℓ) = 0) →
      (∀ p : S₀, k * (w₂ p : ZMod ℓ) + l * (w₄ p : ZMod ℓ) = 0) → k = 0 ∧ l = 0 := by
    intro ℓ hℓP k l h1 h2
    have hℓ_pr := (hP ℓ hℓP).1
    have : Fact ℓ.Prime := ⟨hℓ_pr⟩
    have hall : ∀ i : S₀ ⊕ S₀, k * ((Sum.elim w₁ w₂ i : ℤ) : ZMod ℓ) + l * ((Sum.elim w₃ w₄ i : ℤ) : ZMod ℓ) = 0 := by
      intro i; cases i with | inl p => exact h1 p | inr p => exact h2 p
    have hD2_ne : (D₂ : ZMod ℓ) ≠ 0 := by
      intro h0
      have hdvd : ℓ ∣ D₂.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd D₂ ℓ).mp h0)
      have hpos : 0 < D₂.natAbs := Int.natAbs_pos.mpr hD2
      have hle := Nat.le_of_dvd hpos hdvd
      have hℓ_ge : D₂.natAbs + 1 ≤ ℓ := by
        have h1' := (hP ℓ hℓP).2
        have h2' : D₂.natAbs + 1 ≤ L :=
          le_trans (Nat.add_le_add_right (le_max_right _ _) 1) (le_trans (le_max_left _ _) (le_max_left _ _))
        omega
      omega
    have hk_zero : k * (D₂ : ZMod ℓ) = 0 := by
      have hα := hall α₂; have hβ := hall β₂
      calc k * (D₂ : ZMod ℓ)
          = (k * ((Sum.elim w₁ w₂ α₂ : ℤ) : ZMod ℓ) + l * ((Sum.elim w₃ w₄ α₂ : ℤ) : ZMod ℓ)) *
              ((Sum.elim w₃ w₄ β₂ : ℤ) : ZMod ℓ) -
            (k * ((Sum.elim w₁ w₂ β₂ : ℤ) : ZMod ℓ) + l * ((Sum.elim w₃ w₄ β₂ : ℤ) : ZMod ℓ)) *
              ((Sum.elim w₃ w₄ α₂ : ℤ) : ZMod ℓ) := by
              simp only [D₂]; push_cast; ring
        _ = 0 := by rw [hα, hβ]; ring
    have hl_zero : l * (D₂ : ZMod ℓ) = 0 := by
      have hα := hall α₂; have hβ := hall β₂
      calc l * (D₂ : ZMod ℓ)
          = ((Sum.elim w₁ w₂ α₂ : ℤ) : ZMod ℓ) *
              (k * ((Sum.elim w₁ w₂ β₂ : ℤ) : ZMod ℓ) + l * ((Sum.elim w₃ w₄ β₂ : ℤ) : ZMod ℓ)) -
            ((Sum.elim w₁ w₂ β₂ : ℤ) : ZMod ℓ) *
              (k * ((Sum.elim w₁ w₂ α₂ : ℤ) : ZMod ℓ) + l * ((Sum.elim w₃ w₄ α₂ : ℤ) : ZMod ℓ)) := by
              simp only [D₂]; push_cast; ring
        _ = 0 := by rw [hα, hβ]; ring
    exact ⟨(mul_eq_zero.mp hk_zero).resolve_right hD2_ne, (mul_eq_zero.mp hl_zero).resolve_right hD2_ne⟩
  -- Piece 1: Finite bad set S₀ ∪ P
  have hfin_lim := OMA_mo_86237_Proof.dirichlet_finite_set_tendsto_zero (S₀ ∪ P)
  obtain ⟨δ_fin, hδ_fin, hbound_fin⟩ := OMA_mo_86237_Proof.exists_Ioo_of_eventually_nhdsGT
    (hfin_lim.eventually (Iic_mem_nhds (by linarith : 0 < c / 8)))
  -- Piece 2: Residue classes mod Q = ∏ ℓ ∈ P, ℓ where a ≢ 1 (mod ℓ)
  let Q : ℕ := ∏ ℓ ∈ P, ℓ
  have hP3 : ∀ ℓ ∈ P, ℓ.Prime ∧ 3 ≤ ℓ := fun ℓ hℓ => ⟨(hP ℓ hℓ).1, le_trans (by omega) (hP ℓ hℓ).2⟩
  have hQ_pos : 0 < Q := Finset.prod_pos (fun ℓ hℓ => (hP3 ℓ hℓ).1.pos)
  haveI : NeZero Q := ⟨hQ_pos.ne'⟩
  rcases OMA_mo_86237_Proof.card_not_one_mod_primes P hP3 Q rfl with ⟨hQ_tot, hA_card⟩
  let A : Finset (ZMod Q) := Finset.univ.filter (fun a : ZMod Q => IsUnit a ∧ ∀ ℓ ∈ P, (a.val : ZMod ℓ) ≠ 1)
  have hA_ratio : (A.card : ℝ) / (Q.totient : ℝ) < c / 4 := by
    have hrat_eq : (A.card : ℝ) / (Q.totient : ℝ) = ∏ ℓ ∈ P, (1 - 1 / ((ℓ : ℝ) - 1)) := by
      rw [hA_card, hQ_tot]
      push_cast
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro ℓ hℓ
      have hℓ3 : 3 ≤ ℓ := (hP3 ℓ hℓ).2
      have h1 : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by simpa using Nat.cast_sub (by omega : 1 ≤ ℓ)
      have h2 : ((ℓ - 2 : ℕ) : ℝ) = (ℓ : ℝ) - 2 := by simpa using Nat.cast_sub (by omega : 2 ≤ ℓ)
      have hne : (ℓ : ℝ) - 1 ≠ 0 := by
        have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
        linarith
      rw [h1, h2]
      field_simp [hne]; ring
    rwa [hrat_eq]
  have hbound_A : ∃ δ > 0, ∀ s ∈ Set.Ioo (1 : ℝ) (1 + δ),
      (s - 1) * ∑' n : ℕ, (if n.Prime ∧ n ∈ (⋃ a ∈ A, {p : ℕ | (p : ZMod Q) = a}) then
        Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤ (A.card : ℝ) / (Q.totient : ℝ) + c / 8 := by
    by_cases hA_empty : A = ∅
    · refine ⟨1, one_pos, fun s hs => ?_⟩
      simp [hA_empty]
      positivity
    · have hA_ne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA_empty
      let epsA : ℝ := (c / 8) / (A.card : ℝ)
      have hepsA : 0 < epsA := div_pos (by linarith) (by exact_mod_cast hA_ne.card_pos)
      have hper : ∀ a : A, ∃ δ > 0, ∀ s ∈ Set.Ioo (1 : ℝ) (1 + δ),
          (s - 1) * ∑' n : ℕ, (if n.Prime ∧ (n : ZMod Q) = a.val then
            Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤ (Q.totient : ℝ)⁻¹ + epsA := fun a =>
        OMA_mo_86237_Proof.residueClass_prime_dirichlet_upper_bound a.val (Finset.mem_filter.mp a.property).2.1 hepsA
      let δ_of : A → ℝ := fun a => (hper a).choose
      have : Nonempty A := ⟨⟨hA_ne.choose, hA_ne.choose_spec⟩⟩
      let δA : ℝ := (Finset.univ : Finset A).inf' Finset.univ_nonempty δ_of
      have hδA : 0 < δA := by rw [Finset.lt_inf'_iff]; intro a _; exact (hper a).choose_spec.1
      refine ⟨δA, hδA, fun s hs => ?_⟩
      have hbi := OMA_mo_86237_Proof.dirichlet_tsum_finset_biUnion_le A (fun a => {p : ℕ | (p : ZMod Q) = a}) hs.1
      have hmul := mul_le_mul_of_nonneg_left hbi (by linarith [hs.1] : 0 ≤ s - 1)
      rw [Finset.mul_sum] at hmul
      have hmul' : (s - 1) * ∑' n : ℕ, (if n.Prime ∧ n ∈ (⋃ a ∈ A, {p : ℕ | (p : ZMod Q) = a}) then
          Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
          ∑ a ∈ A, (s - 1) * ∑' n : ℕ, (if n.Prime ∧ n ∈ {p : ℕ | (p : ZMod Q) = a} then
            Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) := by
        refine le_trans hmul (le_of_eq ?_)
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1; apply tsum_congr; intro n
        by_cases h : n.Prime ∧ n ∈ {p : ℕ | (p : ZMod Q) = a}
        · rw [if_pos h, if_pos h]
        · rw [if_neg h, if_neg h]
      have hsum_le : ∑ a ∈ A, (s - 1) * ∑' n : ℕ, (if n.Prime ∧ n ∈ {p : ℕ | (p : ZMod Q) = a} then
          Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤ ∑ _a ∈ A, ((Q.totient : ℝ)⁻¹ + epsA) := by
        rw [← Finset.sum_attach A]
        rw [← Finset.sum_attach A (fun _ => (Q.totient : ℝ)⁻¹ + epsA)]
        apply Finset.sum_le_sum
        intro a _
        have hsa : s ∈ Set.Ioo (1 : ℝ) (1 + δ_of a) :=
          ⟨hs.1, lt_of_lt_of_le hs.2 (by linarith [Finset.inf'_le δ_of (Finset.mem_univ a)])⟩
        have hb := (hper a).choose_spec.2 s hsa
        simpa only [Set.mem_ofPred_eq] using hb
      have hconst_sum : ∑ _a ∈ A, ((Q.totient : ℝ)⁻¹ + epsA) = (A.card : ℝ) / (Q.totient : ℝ) + c / 8 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_add, div_eq_mul_inv]
        congr 1
        simp only [epsA]
        have hcard_ne : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA_ne.card_pos.ne'
        field_simp [hcard_ne]
      exact le_trans hmul' (le_trans hsum_le (le_of_eq hconst_sum))
  obtain ⟨δ_A, hδ_A, hbound_A⟩ := hbound_A
  -- Piece 3: Kummer covering for each ℓ ∈ P
  let B_of : ℕ → Set ℕ := fun ℓ => {p | p ∈ OMA.S_mo_86237.cyclicReductionPrimes Γ ∧ p ≡ 1 [MOD ℓ] ∧ p ∉ S₀}
  have hbound_P : ∃ δ > 0, ∀ s ∈ Set.Ioo (1 : ℝ) (1 + δ),
      (s - 1) * ∑' n : ℕ, (if n.Prime ∧ n ∈ (⋃ ℓ ∈ P, B_of ℓ) then
        Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤ 3 * ((L - 1 : ℕ) : ℝ)⁻¹ + c / 8 := by
    by_cases hP_empty : P = ∅
    · refine ⟨1, one_pos, fun s hs => ?_⟩
      simp [hP_empty]; positivity
    · have hP_ne : P.Nonempty := Finset.nonempty_iff_ne_empty.mpr hP_empty
      let epsP : ℝ := (c / 8) / (P.card : ℝ)
      have hepsP : 0 < epsP := div_pos (by linarith) (by exact_mod_cast hP_ne.card_pos)
      have hper : ∀ ℓ : P, ∃ δ > 0, ∀ s ∈ Set.Ioo (1 : ℝ) (1 + δ),
          (s - 1) * ∑' n : ℕ, (if n.Prime ∧ n ∈ B_of ℓ.val then
            Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤ 3 * ((ℓ.val * (ℓ.val - 1) : ℕ) : ℝ)⁻¹ + epsP := by
        intro ℓ
        have hℓ_pr := (hP ℓ.val ℓ.property).1
        have hℓ_ge5 : 5 ≤ ℓ.val := le_trans hL5 (hP ℓ.val ℓ.property).2
        have hℓ_odd : Odd ℓ.val := hℓ_pr.odd_of_ne_two (by omega)
        exact OMA_mo_86237_Proof.cyclic_mod_ell_dirichlet_upper_bound Γ g₁ g₂ S₀ hS₀_supp hS₀_prime
          hℓ_pr hℓ_odd (hH1_mod ℓ.val ℓ.property) (hH2_mod ℓ.val ℓ.property) hepsP
      let δ_of : P → ℝ := fun ℓ => (hper ℓ).choose
      have : Nonempty P := ⟨⟨hP_ne.choose, hP_ne.choose_spec⟩⟩
      let δP : ℝ := (Finset.univ : Finset P).inf' Finset.univ_nonempty δ_of
      have hδP : 0 < δP := by rw [Finset.lt_inf'_iff]; intro ℓ _; exact (hper ℓ).choose_spec.1
      refine ⟨δP, hδP, fun s hs => ?_⟩
      have hbi := OMA_mo_86237_Proof.dirichlet_tsum_finset_biUnion_le P B_of hs.1
      have hmul := mul_le_mul_of_nonneg_left hbi (by linarith [hs.1] : 0 ≤ s - 1)
      rw [Finset.mul_sum] at hmul
      have hmul' : (s - 1) * ∑' n : ℕ, (if n.Prime ∧ n ∈ (⋃ ℓ ∈ P, B_of ℓ) then
          Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
          ∑ ℓ ∈ P, (s - 1) * ∑' n : ℕ, (if n.Prime ∧ n ∈ B_of ℓ then
            Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) := by
        refine le_trans hmul (le_of_eq ?_)
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        congr 1; apply tsum_congr; intro n
        by_cases h : n.Prime ∧ n ∈ B_of ℓ
        · rw [if_pos h, if_pos h]
        · rw [if_neg h, if_neg h]
      have hsum_le : ∑ ℓ ∈ P, (s - 1) * ∑' n : ℕ, (if n.Prime ∧ n ∈ B_of ℓ then
          Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0) ≤
          ∑ ℓ ∈ P, (3 * ((ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹ + epsP) := by
        rw [← Finset.sum_attach P]
        rw [← Finset.sum_attach P (fun ℓ => 3 * ((ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹ + epsP)]
        apply Finset.sum_le_sum
        intro ℓ _
        have hsℓ : s ∈ Set.Ioo (1 : ℝ) (1 + δ_of ℓ) :=
          ⟨hs.1, lt_of_lt_of_le hs.2 (by linarith [Finset.inf'_le δ_of (Finset.mem_univ ℓ)])⟩
        exact (hper ℓ).choose_spec.2 s hsℓ
      have hsum_rhs : ∑ ℓ ∈ P, (3 * ((ℓ * (ℓ - 1) : ℕ) : ℝ)⁻¹ + epsP) ≤ 3 * ((L - 1 : ℕ) : ℝ)⁻¹ + c / 8 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        have h1 := OMA_mo_86237_Proof.sum_inv_mul_pred_le P L (by omega) (fun ℓ hℓ => (hP ℓ hℓ).2)
        have h2 : (P.card : ℝ) * epsP = c / 8 := by
          simp only [epsP]
          have hcard_ne : (P.card : ℝ) ≠ 0 := by exact_mod_cast hP_ne.card_pos.ne'
          field_simp [hcard_ne]
        linarith
      exact le_trans hmul' (le_trans hsum_le hsum_rhs)
  obtain ⟨δ_P, hδ_P, hbound_P⟩ := hbound_P
  -- Cover cyclicReductionPrimes Γ by the three pieces!
  have hcover : OMA.S_mo_86237.cyclicReductionPrimes Γ ⊆
      ((S₀ ∪ P : Finset ℕ) : Set ℕ) ∪
      ((⋃ a ∈ A, {p : ℕ | (p : ZMod Q) = a}) ∪ (⋃ ℓ ∈ P, B_of ℓ)) := by
    intro p hpC
    by_cases hpBad : p ∈ S₀ ∪ P
    · exact Or.inl hpBad
    · right
      have hpS0 : p ∉ S₀ := fun h => hpBad (Finset.mem_union_left P h)
      have hpP : p ∉ P := fun h => hpBad (Finset.mem_union_right S₀ h)
      by_cases hex : ∃ ℓ ∈ P, p ≡ 1 [MOD ℓ]
      · rcases hex with ⟨ℓ, hℓP, hmod⟩
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨ℓ, hℓP, ⟨hpC, hmod, hpS0⟩⟩)
      · push Not at hex
        left
        refine Set.mem_iUnion₂.mpr ⟨(p : ZMod Q), ?_, rfl⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        have hcop : Nat.Coprime p Q := by
          apply Nat.Coprime.prod_right
          intro ℓ hℓP
          have hne : p ≠ ℓ := fun h => hpP (h ▸ hℓP)
          exact (Nat.coprime_primes hpC.1 (hP ℓ hℓP).1).mpr hne
        refine ⟨(ZMod.isUnit_iff_coprime p Q).mpr hcop, ?_⟩
        intro ℓ hℓP h1
        apply hex ℓ hℓP
        have hdvd : ℓ ∣ Q := Finset.dvd_prod_of_mem _ hℓP
        have hmod : (p : ZMod Q).val % ℓ = p % ℓ := by
          rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ hdvd]
        have hcast : ((p : ZMod Q).val : ZMod ℓ) = (p : ZMod ℓ) := by
          calc ((p : ZMod Q).val : ZMod ℓ)
              = (((p : ZMod Q).val % ℓ : ℕ) : ZMod ℓ) := (ZMod.natCast_mod _ ℓ).symm
            _ = ((p % ℓ : ℕ) : ZMod ℓ) := by rw [hmod]
            _ = (p : ZMod ℓ) := ZMod.natCast_mod p ℓ
        rw [hcast] at h1
        exact (ZMod.natCast_eq_natCast_iff p 1 ℓ).mp (by simpa using h1)
  -- Pick s in the intersection of all four intervals Ioo 1 (1 + δ_i)
  let δ_all : ℝ := min (min δ_lo δ_fin) (min δ_A δ_P)
  have hδ_all : 0 < δ_all := lt_min (lt_min hδ_lo hδ_fin) (lt_min hδ_A hδ_P)
  let s : ℝ := 1 + δ_all / 2
  have hs_eq : s = 1 + δ_all / 2 := rfl
  have hle_lo : δ_all ≤ δ_lo := le_trans (min_le_left _ _) (min_le_left _ _)
  have hle_fin : δ_all ≤ δ_fin := le_trans (min_le_left _ _) (min_le_right _ _)
  have hle_A : δ_all ≤ δ_A := le_trans (min_le_right _ _) (min_le_left _ _)
  have hle_P : δ_all ≤ δ_P := le_trans (min_le_right _ _) (min_le_right _ _)
  have hs_lo : s ∈ Set.Ioo (1 : ℝ) (1 + δ_lo) := ⟨by linarith, by linarith⟩
  have hs_fin : s ∈ Set.Ioo (1 : ℝ) (1 + δ_fin) := ⟨by linarith, by linarith⟩
  have hs_A : s ∈ Set.Ioo (1 : ℝ) (1 + δ_A) := ⟨by linarith, by linarith⟩
  have hs_P : s ∈ Set.Ioo (1 : ℝ) (1 + δ_P) := ⟨by linarith, by linarith⟩
  have h1 := OMA_mo_86237_Proof.dirichlet_tsum_mono hcover hs_lo.1
  have h2 := OMA_mo_86237_Proof.dirichlet_tsum_union_le ((S₀ ∪ P : Finset ℕ) : Set ℕ)
    ((⋃ a ∈ A, {p : ℕ | (p : ZMod Q) = a}) ∪ (⋃ ℓ ∈ P, B_of ℓ)) hs_lo.1
  have h3 := OMA_mo_86237_Proof.dirichlet_tsum_union_le
    (⋃ a ∈ A, {p : ℕ | (p : ZMod Q) = a}) (⋃ ℓ ∈ P, B_of ℓ) hs_lo.1
  set T_all : ℝ := ∑' n : ℕ, if n.Prime ∧ n ∈ OMA.S_mo_86237.cyclicReductionPrimes Γ then
      Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0
  set T_fin : ℝ := ∑' n : ℕ, if n.Prime ∧ n ∈ ((S₀ ∪ P : Finset ℕ) : Set ℕ) then
      Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0
  set T_A : ℝ := ∑' n : ℕ, if n.Prime ∧ n ∈ (⋃ a ∈ A, {p : ℕ | (p : ZMod Q) = a}) then
      Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0
  set T_P : ℝ := ∑' n : ℕ, if n.Prime ∧ n ∈ (⋃ ℓ ∈ P, B_of ℓ) then
      Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0
  set T_AP : ℝ := ∑' n : ℕ, if n.Prime ∧ n ∈ ((⋃ a ∈ A, {p : ℕ | (p : ZMod Q) = a}) ∪ (⋃ ℓ ∈ P, B_of ℓ)) then
      Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0
  set T_tot : ℝ := ∑' n : ℕ, if n.Prime ∧ n ∈ (((S₀ ∪ P : Finset ℕ) : Set ℕ) ∪
      ((⋃ a ∈ A, {p : ℕ | (p : ZMod Q) = a}) ∪ (⋃ ℓ ∈ P, B_of ℓ))) then
      Real.log (n : ℝ) * ((n : ℝ) ^ s)⁻¹ else 0
  have h1' : T_all ≤ T_tot := by convert h1
  have h2' : T_tot ≤ T_fin + T_AP := by convert h2
  have h3' : T_AP ≤ T_A + T_P := by convert h3
  have hcomb : T_all ≤ T_fin + T_A + T_P := by linarith
  have hmul : (s - 1) * T_all ≤ (s - 1) * T_fin + (s - 1) * T_A + (s - 1) * T_P := by
    have := mul_le_mul_of_nonneg_left hcomb (by linarith [hs_lo.1] : 0 ≤ s - 1)
    linarith
  have hlo : c ≤ (s - 1) * T_all := by convert hlower s hs_lo
  have hfin : (s - 1) * T_fin ≤ c / 8 := by convert hbound_fin s hs_fin
  have hA : (s - 1) * T_A ≤ (A.card : ℝ) / (Q.totient : ℝ) + c / 8 := by convert hbound_A s hs_A
  have hP' : (s - 1) * T_P ≤ 3 * ((L - 1 : ℕ) : ℝ)⁻¹ + c / 8 := by convert hbound_P s hs_P
  linarith
