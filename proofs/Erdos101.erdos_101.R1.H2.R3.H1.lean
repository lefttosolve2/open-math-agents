import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3
import Mathlib

/-!
# Pre-verified proof of PR #42012 H1 (`Erdos101.erdos_101.R1.H2.R3.H1`)
Credit: @DPS0340
-/

namespace Scratch42012H1

open EuclideanGeometry MvPolynomial
open scoped Classical Finset

private def det2 (u v : ℝ²) : ℝ := u 0 * v 1 - u 1 * v 0

private lemma mem_line_of_det2_eq_zero {x y p : ℝ²} (hxy : x ≠ y)
    (hdet : det2 (p - x) (y - x) = 0) : p ∈ line[ℝ, x, y] := by
  have hsub_ne : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hor : (y - x) 0 ≠ 0 ∨ (y - x) 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hsub_ne
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  rcases hor with h0 | h1
  · refine ⟨(p - x) 0 / (y - x) 0, ?_⟩
    rw [AffineMap.lineMap_apply_module]
    ext i
    fin_cases i
    · change (1 - (p 0 - x 0) / (y 0 - x 0)) * x 0 + (p 0 - x 0) / (y 0 - x 0) * y 0 = p 0
      have h0' : y 0 - x 0 ≠ 0 := by simpa using h0
      field_simp [h0']
      ring
    · change (1 - (p 0 - x 0) / (y 0 - x 0)) * x 1 + (p 0 - x 0) / (y 0 - x 0) * y 1 = p 1
      have h0' : y 0 - x 0 ≠ 0 := by simpa using h0
      have hdet' : (p 0 - x 0) * (y 1 - x 1) - (p 1 - x 1) * (y 0 - x 0) = 0 := by
        simpa [det2] using hdet
      field_simp [h0']
      nlinarith
  · refine ⟨(p - x) 1 / (y - x) 1, ?_⟩
    rw [AffineMap.lineMap_apply_module]
    ext i
    fin_cases i
    · change (1 - (p 1 - x 1) / (y 1 - x 1)) * x 0 + (p 1 - x 1) / (y 1 - x 1) * y 0 = p 0
      have h1' : y 1 - x 1 ≠ 0 := by simpa using h1
      have hdet' : (p 0 - x 0) * (y 1 - x 1) - (p 1 - x 1) * (y 0 - x 0) = 0 := by
        simpa [det2] using hdet
      field_simp [h1']
      nlinarith
    · change (1 - (p 1 - x 1) / (y 1 - x 1)) * x 1 + (p 1 - x 1) / (y 1 - x 1) * y 1 = p 1
      have h1' : y 1 - x 1 ≠ 0 := by simpa using h1
      field_simp [h1']
      ring

private lemma eval_restrict_line (F : MvPolynomial (Fin 2) ℝ) (p0 v : ℝ²) :
    let g : Polynomial ℝ :=
      MvPolynomial.aeval (fun i : Fin 2 => Polynomial.C (p0 i) + Polynomial.C (v i) * Polynomial.X) F
    (∀ t : ℝ, g.eval t = MvPolynomial.eval (fun i => (p0 + t • v) i) F) ∧
    g.natDegree ≤ F.totalDegree := by
  intro g
  constructor
  · intro t
    have hcomp :
        (Polynomial.evalRingHom t).comp
          (MvPolynomial.aeval (R := ℝ) (fun i : Fin 2 => Polynomial.C (p0 i) + Polynomial.C (v i) * Polynomial.X)).toRingHom =
        MvPolynomial.eval (fun i => (p0 + t • v) i) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          MvPolynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.coe_evalRingHom,
          Polynomial.eval_C, MvPolynomial.eval_C]
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          MvPolynomial.aeval_X, Polynomial.coe_evalRingHom, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_comm]
    exact RingHom.congr_fun hcomp F
  · have hlin : ∀ i : Fin 2,
        (Polynomial.C (p0 i) + Polynomial.C (v i) * Polynomial.X).natDegree ≤ 1 := by
      intro i
      calc (Polynomial.C (p0 i) + Polynomial.C (v i) * Polynomial.X).natDegree
          ≤ max (Polynomial.C (p0 i)).natDegree (Polynomial.C (v i) * Polynomial.X).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ max 0 1 := by
            apply max_le_max
            · simp
            · calc (Polynomial.C (v i) * Polynomial.X).natDegree
                  ≤ (Polynomial.X : Polynomial ℝ).natDegree := Polynomial.natDegree_C_mul_le _ _
                _ = 1 := Polynomial.natDegree_X
        _ = 1 := by norm_num
    have hsum : g = ∑ m ∈ F.support,
        Polynomial.C (F.coeff m) *
          ∏ i : Fin 2, (Polynomial.C (p0 i) + Polynomial.C (v i) * Polynomial.X) ^ (m i) := by
      conv_lhs => rw [show g = MvPolynomial.aeval _ F from rfl, F.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Polynomial.smul_eq_C_mul, mul_one]
      congr 1
      rw [Finsupp.prod_fintype]
      intro i
      simp
    rw [hsum]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun m hm => ?_
    have hterm :
        (Polynomial.C (F.coeff m) *
          ∏ i : Fin 2, (Polynomial.C (p0 i) + Polynomial.C (v i) * Polynomial.X) ^ (m i)).natDegree ≤
          ∑ i : Fin 2, m i := by
      calc (Polynomial.C (F.coeff m) *
            ∏ i : Fin 2, (Polynomial.C (p0 i) + Polynomial.C (v i) * Polynomial.X) ^ (m i)).natDegree
          ≤ (∏ i : Fin 2, (Polynomial.C (p0 i) + Polynomial.C (v i) * Polynomial.X) ^ (m i)).natDegree :=
            Polynomial.natDegree_C_mul_le _ _
        _ ≤ ∑ i : Fin 2, ((Polynomial.C (p0 i) + Polynomial.C (v i) * Polynomial.X) ^ (m i)).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ i : Fin 2, m i := by
            refine Finset.sum_le_sum fun i _ => ?_
            calc ((Polynomial.C (p0 i) + Polynomial.C (v i) * Polynomial.X) ^ (m i)).natDegree
                ≤ m i * (Polynomial.C (p0 i) + Polynomial.C (v i) * Polynomial.X).natDegree :=
                  Polynomial.natDegree_pow_le
              _ ≤ m i * 1 := Nat.mul_le_mul_left _ (hlin i)
              _ = m i := mul_one _
    have hdeg_le : ∑ i : Fin 2, m i ≤ F.totalDegree := by
      have hm_sum : m.sum (fun _ e => e) = ∑ i : Fin 2, m i :=
        Finsupp.sum_fintype _ _ (fun _ => rfl)
      rw [← hm_sum]
      exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum (fun _ e => e)) hm
    exact hterm.trans hdeg_le

private lemma lines_on_curve_le_deg :
    ∀ d : ℕ, ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
      ∀ A : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A, (∃ x y : ℝ², x ≠ y ∧ L = line[ℝ, x, y]) ∧
          ∀ p : ℝ², p ∈ L → eval (fun i => p i) F = 0) →
        A.card ≤ d := by
  intro d F hF hFd A hA
  have hp0_ex : ∃ p0 : ℝ², eval (fun i => p0 i) F ≠ 0 := by
    by_contra h
    push Not at h
    apply hF
    apply MvPolynomial.funext
    intro x
    have hp := h (WithLp.toLp 2 x)
    simpa using hp
  obtain ⟨p0, hp0⟩ := hp0_ex
  have hp0_not_mem : ∀ L ∈ A, p0 ∉ L := fun L hL hp0L => hp0 ((hA L hL).2 p0 hp0L)
  let xof (L : AffineSubspace ℝ ℝ²) : ℝ² :=
    if h : L ∈ A then (hA L h).1.choose else 0
  let yof (L : AffineSubspace ℝ ℝ²) : ℝ² :=
    if h : L ∈ A then (hA L h).1.choose_spec.choose else 0
  have hxy_spec : ∀ L ∈ A, xof L ≠ yof L ∧ L = line[ℝ, xof L, yof L] := by
    intro L hL
    simp only [xof, yof, dif_pos hL]
    exact (hA L hL).1.choose_spec.choose_spec
  let bad1 : Finset ℝ := A.image (fun L => (yof L - xof L) 1 / (yof L - xof L) 0)
  let bad2 : Finset ℝ := (A ×ˢ A).image (fun pair =>
    if h : ∃ r : ℝ², r ∈ pair.1 ∧ r ∈ pair.2 then (h.choose - p0) 1 / (h.choose - p0) 0 else 0)
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (bad1 ∪ bad2)
  have hs1 : s ∉ bad1 := fun h => hs (Finset.mem_union_left _ h)
  have hs2 : s ∉ bad2 := fun h => hs (Finset.mem_union_right _ h)
  let v : ℝ² := WithLp.toLp 2 ![1, s]
  have hv0 : v 0 = 1 := rfl
  have hv1 : v 1 = s := rfl
  have hdet_ne : ∀ L ∈ A, det2 v (yof L - xof L) ≠ 0 := by
    intro L hL hzero
    have hxy := (hxy_spec L hL).1
    have hdet' : (yof L - xof L) 1 - s * (yof L - xof L) 0 = 0 := by
      simpa [det2, hv0, hv1] using hzero
    by_cases h0 : (yof L - xof L) 0 = 0
    · have h1 : (yof L - xof L) 1 = 0 := by rw [h0] at hdet'; linarith
      apply hxy
      have hsub0 : yof L - xof L = 0 := by
        ext i; fin_cases i
        · exact h0
        · exact h1
      exact (sub_eq_zero.mp hsub0).symm
    · have hs_eq : s = (yof L - xof L) 1 / (yof L - xof L) 0 := by
        field_simp [h0]; linarith
      exact hs1 (Finset.mem_image.mpr ⟨L, hL, hs_eq.symm⟩)
  let tL (L : AffineSubspace ℝ ℝ²) : ℝ :=
    - det2 (p0 - xof L) (yof L - xof L) / det2 v (yof L - xof L)
  have htL_mem : ∀ L ∈ A, p0 + tL L • v ∈ L := by
    intro L hL
    obtain ⟨hxy, hLeq⟩ := hxy_spec L hL
    have hmem : p0 + tL L • v ∈ line[ℝ, xof L, yof L] := by
      apply mem_line_of_det2_eq_zero hxy
      have hd := hdet_ne L hL
      have hlin : det2 (p0 + tL L • v - xof L) (yof L - xof L) =
          det2 (p0 - xof L) (yof L - xof L) + tL L * det2 v (yof L - xof L) := by
        simp only [det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hlin]
      dsimp only [tL]
      field_simp [hd]
      ring
    set pt := p0 + tL L • v
    rw [hLeq]
    exact hmem
  have htL_inj : Set.InjOn tL (A : Set (AffineSubspace ℝ ℝ²)) := by
    intro L₁ hL₁ L₂ hL₂ heq
    by_contra hne
    let q := p0 + tL L₁ • v
    have hq1 : q ∈ L₁ := htL_mem L₁ hL₁
    have hq2 : q ∈ L₂ := by dsimp only [q]; rw [heq]; exact htL_mem L₂ hL₂
    have hex : ∃ r : ℝ², r ∈ L₁ ∧ r ∈ L₂ := ⟨q, hq1, hq2⟩
    let r := hex.choose
    have hr1 : r ∈ L₁ := hex.choose_spec.1
    have hr2 : r ∈ L₂ := hex.choose_spec.2
    have hqr : q = r := by
      by_contra hqne
      obtain ⟨_, hL1eq⟩ := hxy_spec L₁ hL₁
      obtain ⟨_, hL2eq⟩ := hxy_spec L₂ hL₂
      have h1 : line[ℝ, q, r] = L₁ := by
        rw [hL1eq] at hq1 hr1 ⊢
        exact affineSpan_pair_eq_of_mem_of_mem_of_ne hq1 hr1 hqne
      have h2 : line[ℝ, q, r] = L₂ := by
        rw [hL2eq] at hq2 hr2 ⊢
        exact affineSpan_pair_eq_of_mem_of_mem_of_ne hq2 hr2 hqne
      exact hne (h1.symm.trans h2)
    have hrp0 : r - p0 = tL L₁ • v := by
      rw [← hqr]
      dsimp only [q]
      abel
    have hdetr : det2 v (r - p0) = 0 := by
      rw [hrp0]
      simp only [det2, PiLp.smul_apply, smul_eq_mul]
      ring
    have hdetr' : (r - p0) 1 - s * (r - p0) 0 = 0 := by
      simpa [det2, hv0, hv1] using hdetr
    have hr_ne_p0 : r ≠ p0 := fun h => hp0_not_mem L₁ hL₁ (h ▸ hr1)
    by_cases h0 : (r - p0) 0 = 0
    · have h1 : (r - p0) 1 = 0 := by rw [h0] at hdetr'; linarith
      apply hr_ne_p0
      apply sub_eq_zero.mp
      ext i; fin_cases i
      · exact h0
      · exact h1
    · have hs_eq : s = (r - p0) 1 / (r - p0) 0 := by
        field_simp [h0]; linarith
      apply hs2
      refine Finset.mem_image.mpr ⟨(L₁, L₂), Finset.mem_product.mpr ⟨hL₁, hL₂⟩, ?_⟩
      simp only [dif_pos hex]
      exact hs_eq.symm
  let g : Polynomial ℝ :=
    MvPolynomial.aeval (fun i : Fin 2 => Polynomial.C (p0 i) + Polynomial.C (v i) * Polynomial.X) F
  have hg_props := eval_restrict_line F p0 v
  have hg_eval : ∀ t : ℝ, g.eval t = MvPolynomial.eval (fun i => (p0 + t • v) i) F := hg_props.1
  have hg_deg : g.natDegree ≤ F.totalDegree := hg_props.2
  have hg_ne : g ≠ 0 := by
    intro h0
    have hval := hg_eval 0
    rw [h0, Polynomial.eval_zero, zero_smul, add_zero] at hval
    exact hp0 hval.symm
  have himg_sub : A.image tL ⊆ g.roots.toFinset := by
    intro t ht
    obtain ⟨L, hLA, rfl⟩ := Finset.mem_image.mp ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hg_ne, Polynomial.IsRoot, hg_eval]
    exact (hA L hLA).2 _ (htL_mem L hLA)
  calc A.card = (A.image tL).card := (Finset.card_image_of_injOn htL_inj).symm
    _ ≤ g.roots.toFinset.card := Finset.card_le_card himg_sub
    _ ≤ g.roots.card := Multiset.toFinset_card_le g.roots
    _ ≤ g.natDegree := Polynomial.card_roots' g
    _ ≤ F.totalDegree := hg_deg
    _ ≤ d := hFd


private lemma at_most_four {S : Finset ℝ²} (hcap : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra h
  have h5 : 5 ≤ (S.filter (fun p => p ∈ line[ℝ, a, b])).card := by omega
  obtain ⟨U, hUsub, hU5⟩ := Finset.exists_subset_card_eq h5
  apply hcap (U : Set ℝ²) (Finset.coe_subset.mpr (hUsub.trans (Finset.filter_subset _ S)))
    U.finite_toSet (by simpa using hU5)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hUsub hp)).2
  exact ⟨u, hu.symm⟩

theorem h1 :
    ∀ d : ℕ, ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
      ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
        (S.filter (fun p => ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
          ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) F = 0)).card ≤ 4 * d := by
  intro d F hF hFd S hcap
  let S1 := S.filter (fun p => ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
    ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) F = 0)
  let lineOf (p : ℝ²) : AffineSubspace ℝ ℝ² :=
    if h : p ∈ S1 then
      let hp := (Finset.mem_filter.mp h).2
      line[ℝ, hp.choose, hp.choose_spec.choose]
    else ⊥
  let A := S1.image lineOf
  have hA : ∀ L ∈ A, (∃ x y : ℝ², x ≠ y ∧ L = line[ℝ, x, y]) ∧
      ∀ q : ℝ², q ∈ L → eval (fun i => q i) F = 0 := by
    intro L hLA
    obtain ⟨p, hpS1, rfl⟩ := Finset.mem_image.mp hLA
    simp only [lineOf, dif_pos hpS1]
    have hp := (Finset.mem_filter.mp hpS1).2
    refine ⟨⟨hp.choose, hp.choose_spec.choose, hp.choose_spec.choose_spec.1, rfl⟩,
      hp.choose_spec.choose_spec.2.2⟩
  have hAd : A.card ≤ d := lines_on_curve_le_deg d F hF hFd A hA
  have hsub : S1 ⊆ A.biUnion (fun L => S.filter (fun p => p ∈ L)) := by
    intro p hpS1
    have hpS : p ∈ S := (Finset.mem_filter.mp hpS1).1
    have hp := (Finset.mem_filter.mp hpS1).2
    refine Finset.mem_biUnion.mpr ⟨lineOf p, Finset.mem_image_of_mem lineOf hpS1,
      Finset.mem_filter.mpr ⟨hpS, ?_⟩⟩
    simp only [lineOf, dif_pos hpS1]
    exact hp.choose_spec.choose_spec.2.1
  have h4 : ∀ L ∈ A, (S.filter (fun p => p ∈ L)).card ≤ 4 := by
    intro L hLA
    obtain ⟨⟨x, y, _, rfl⟩, _⟩ := hA L hLA
    exact at_most_four hcap x y
  calc S1.card
      ≤ (A.biUnion (fun L => S.filter (fun p => p ∈ L))).card := Finset.card_le_card hsub
    _ ≤ ∑ L ∈ A, (S.filter (fun p => p ∈ L)).card := Finset.card_biUnion_le
    _ ≤ ∑ _L ∈ A, 4 := Finset.sum_le_sum h4
    _ = A.card * 4 := by simp
    _ ≤ 4 * d := by omega

end Scratch42012H1


theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3.H1 := Scratch42012H1.h1
