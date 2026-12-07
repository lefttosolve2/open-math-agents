import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H3_R1
import Mathlib

namespace Erdos114H3Proof

open Polynomial Complex MeasureTheory Filter Set Metric Finset
open scoped Topology ENNReal
open OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1
section SliceDeficitAndRolle

noncomputable def imPoly (R : ℂ[X]) : ℝ[X] :=
  ∑ j ∈ Finset.range (R.natDegree + 1), Polynomial.C ((R.coeff j).im) * X ^ j

lemma imPoly_coeff (R : ℂ[X]) (j : ℕ) : (imPoly R).coeff j = (R.coeff j).im := by
  unfold imPoly
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : j < R.natDegree + 1
  · simp_rw [eq_comm (a := j)]
    rw [Finset.sum_ite_eq' (Finset.range (R.natDegree + 1)) j, if_pos (Finset.mem_range.mpr hj)]
  · rw [Finset.sum_eq_zero (fun r hr => if_neg (by have := Finset.mem_range.mp hr; omega)),
      coeff_eq_zero_of_natDegree_lt (by omega), Complex.zero_im]

lemma imPoly_eval (R : ℂ[X]) (x : ℝ) : (imPoly R).eval x = (R.eval (x : ℂ)).im := by
  unfold imPoly
  rw [eval_finsetSum, R.eval_eq_sum_range, Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X, ← Complex.ofReal_pow]
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

lemma imPoly_natDegree_le (R : ℂ[X]) : (imPoly R).natDegree ≤ R.natDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [imPoly_coeff, coeff_eq_zero_of_natDegree_lt hj, Complex.zero_im]

lemma imPoly_derivative (R : ℂ[X]) : (imPoly R).derivative = imPoly R.derivative := by
  ext j
  rw [coeff_derivative, imPoly_coeff, imPoly_coeff, coeff_derivative]
  simp only [Complex.mul_im, Complex.natCast_im, zero_mul, zero_add, Complex.natCast_re,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
  ring

lemma imPoly_iterate_derivative (R : ℂ[X]) (k : ℕ) :
    Polynomial.derivative^[k] (imPoly R) = imPoly (Polynomial.derivative^[k] R) := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    rw [imPoly_derivative, ih]

lemma imPoly_C_ofReal_mul (r : ℝ) (R : ℂ[X]) :
    imPoly (Polynomial.C (r : ℂ) * R) = Polynomial.C r * imPoly R := by
  ext j
  simp only [imPoly_coeff, coeff_C_mul, Complex.im_ofReal_mul]

noncomputable def slicePoly (Q : ℂ[X]) (α θ h : ℝ) : ℝ[X] :=
  imPoly (Polynomial.C (Complex.exp ((α : ℂ) * Complex.I)) *
    Q.comp (Polynomial.C (Complex.exp ((θ : ℂ) * Complex.I)) * (X + Polynomial.C ((h : ℂ) * Complex.I))))

lemma slicePoly_eval (Q : ℂ[X]) (α θ h x : ℝ) :
    (slicePoly Q α θ h).eval x =
      (Complex.exp ((α : ℂ) * Complex.I) *
        Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  simp [slicePoly, imPoly_eval, eval_comp]

private lemma iterate_derivative_comp_linear (Q : ℂ[X]) (a b : ℂ) (k : ℕ) :
    Polynomial.derivative^[k] (Q.comp (Polynomial.C a * (X + Polynomial.C b))) =
      Polynomial.C (a ^ k) * (Polynomial.derivative^[k] Q).comp (Polynomial.C a * (X + Polynomial.C b)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    have hL : (Polynomial.C a * (X + Polynomial.C b)).derivative = Polynomial.C a := by
      simp [derivative_C_mul]
    rw [derivative_C_mul, derivative_comp, hL]
    rw [← mul_assoc, ← C_mul, ← pow_succ]

private lemma iterate_derivative_C_mul (c : ℂ) (Q : ℂ[X]) (k : ℕ) :
    Polynomial.derivative^[k] (Polynomial.C c * Q) = Polynomial.C c * Polynomial.derivative^[k] Q := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, derivative_C_mul]

lemma slicePoly_iterated_deriv_eq {n k : ℕ} (hk : k ≤ n) (G : ℂ[X]) (θ h : ℝ) :
    let P : ℂ[X] := Polynomial.C (n.descFactorial k : ℂ)⁻¹ * Polynomial.derivative^[k] G
    Polynomial.derivative^[k] (slicePoly G 0 θ h) =
      Polynomial.C (n.descFactorial k : ℝ) * slicePoly P ((k : ℝ) * θ) θ h := by
  intro P
  have hdf : (n.descFactorial k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hk).ne'
  dsimp only [slicePoly]
  rw [imPoly_iterate_derivative]
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, Polynomial.C_1, one_mul]
  rw [iterate_derivative_comp_linear]
  rw [← imPoly_C_ofReal_mul, ← mul_assoc, ← C_mul]
  congr 1
  dsimp only [P]
  rw [← Complex.exp_nat_mul]
  have hcomp : (Polynomial.C (n.descFactorial k : ℂ)⁻¹ * Polynomial.derivative^[k] G).comp
      (Polynomial.C (Complex.exp ((θ : ℂ) * Complex.I)) * (X + Polynomial.C ((h : ℂ) * Complex.I))) =
      Polynomial.C (n.descFactorial k : ℂ)⁻¹ *
        (Polynomial.derivative^[k] G).comp
          (Polynomial.C (Complex.exp ((θ : ℂ) * Complex.I)) * (X + Polynomial.C ((h : ℂ) * Complex.I))) := by
    simp [mul_comp]
  rw [hcomp]
  have hexp : ((k : ℂ) * ((θ : ℂ) * Complex.I)) = (((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I)) := by
    push_cast; ring
  rw [hexp]
  have hscalar :
      Polynomial.C ((n.descFactorial k : ℂ) * Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I)) *
        (Polynomial.C (n.descFactorial k : ℂ)⁻¹ *
          (Polynomial.derivative^[k] G).comp
            (Polynomial.C (Complex.exp ((θ : ℂ) * Complex.I)) * (X + Polynomial.C ((h : ℂ) * Complex.I)))) =
      Polynomial.C (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I)) *
        (Polynomial.derivative^[k] G).comp
          (Polynomial.C (Complex.exp ((θ : ℂ) * Complex.I)) * (X + Polynomial.C ((h : ℂ) * Complex.I))) := by
    rw [C_mul, mul_assoc, mul_left_comm (Polynomial.C (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I))),
      ← mul_assoc (Polynomial.C (n.descFactorial k : ℂ)), ← C_mul]
    have hs2 : (n.descFactorial k : ℂ) * (n.descFactorial k : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hdf
    rw [hs2, Polynomial.C_1, one_mul]
  exact hscalar.symm

lemma slicePoly_natDegree_le_and_coeff {Q : ℂ[X]} {d : ℕ} (hQ : Q.Monic) (hd : Q.natDegree = d)
    (α θ h : ℝ) :
    (slicePoly Q α θ h).natDegree ≤ d ∧ (slicePoly Q α θ h).coeff d = Real.sin (α + (d : ℝ) * θ) := by
  let u : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  let v : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let L : ℂ[X] := Polynomial.C v * (X + Polynomial.C ((h : ℂ) * Complex.I))
  let R : ℂ[X] := Polynomial.C u * Q.comp L
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  have hv0 : v ≠ 0 := Complex.exp_ne_zero _
  have hL_eq : L = Polynomial.C v * X + Polynomial.C (v * ((h : ℂ) * Complex.I)) := by
    dsimp [L]; rw [mul_add, ← C_mul]
  have hL_deg : L.natDegree = 1 := by
    rw [hL_eq, natDegree_add_C, natDegree_C_mul_X v hv0]
  have hL_lc : L.leadingCoeff = v := by
    rw [← coeff_natDegree, hL_deg, hL_eq, coeff_add, coeff_C_mul_X, coeff_C]
    simp
  have hR_deg : R.natDegree = d := by
    dsimp [R]
    rw [natDegree_C_mul hu0, natDegree_comp, hd, hL_deg, mul_one]
  have hR_coeff : R.coeff d = Complex.exp (((α + (d : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    nth_rw 1 [← hR_deg]
    rw [coeff_natDegree]
    dsimp [R]
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by rw [hL_deg]; exact one_ne_zero),
      hQ.leadingCoeff, one_mul, hL_lc, hd]
    dsimp [u, v]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  refine ⟨(imPoly_natDegree_le R).trans hR_deg.le, ?_⟩
  change (imPoly R).coeff d = Real.sin (α + (d : ℝ) * θ)
  rw [imPoly_coeff, hR_coeff, Complex.exp_ofReal_mul_I_im]

lemma slicePoly_ncard_le {Q : ℂ[X]} {d : ℕ} (hQ : Q.Monic) (hd : Q.natDegree = d)
    {α θ h : ℝ} (hsin : Real.sin (α + (d : ℝ) * θ) ≠ 0) :
    (slicePoly Q α θ h ≠ 0) ∧
      {x : ℝ | (slicePoly Q α θ h).eval x = 0}.Finite ∧
      {x : ℝ | (slicePoly Q α θ h).eval x = 0}.ncard ≤ d := by
  obtain ⟨hdeg, hcoeff⟩ := slicePoly_natDegree_le_and_coeff hQ hd α θ h
  have hne : slicePoly Q α θ h ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hcoeff
    exact hsin hcoeff.symm
  have hsub : {x : ℝ | (slicePoly Q α θ h).eval x = 0} ⊆ ((slicePoly Q α θ h).roots.toFinset : Set ℝ) := by
    intro x hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact hx
  have hfin : {x : ℝ | (slicePoly Q α θ h).eval x = 0}.Finite :=
    ((slicePoly Q α θ h).roots.toFinset.finite_toSet).subset hsub
  have hcard : {x : ℝ | (slicePoly Q α θ h).eval x = 0}.ncard ≤ d := by
    calc {x : ℝ | (slicePoly Q α θ h).eval x = 0}.ncard
        ≤ ((slicePoly Q α θ h).roots.toFinset : Set ℝ).ncard :=
          Set.ncard_le_ncard hsub (slicePoly Q α θ h).roots.toFinset.finite_toSet
      _ = (slicePoly Q α θ h).roots.toFinset.card := Set.ncard_coe_finset _
      _ ≤ (slicePoly Q α θ h).roots.card := Multiset.toFinset_card_le _
      _ ≤ (slicePoly Q α θ h).natDegree := Polynomial.card_roots' _
      _ ≤ d := hdeg
  exact ⟨hne, hfin, hcard⟩

private def QPair (r : ℕ) : Type :=
  {p : Fin r → ℚ × ℚ // (∀ i : Fin r, (p i).1 ≤ (p i).2) ∧
    (∀ i j : Fin r, i < j → (p i).2 < (p j).1)}

private lemma rat_separation {r : ℕ} (hr : 1 ≤ r) (x : Fin r → ℝ) (hx : StrictMono x) :
    ∃ p : QPair r, ∀ i : Fin r, x i ∈ Set.Icc ((p.1 i).1 : ℝ) ((p.1 i).2 : ℝ) := by
  have hstep : ∀ i : Fin r,
      ∃ a b : ℚ, (a : ℝ) < x i ∧ x i < (b : ℝ) ∧
        (∀ hlt : i.1 + 1 < r, (b : ℝ) < (x i + x ⟨i.1 + 1, hlt⟩) / 2) ∧
        (∀ hpos : 0 < i.1, (x ⟨i.1 - 1, by omega⟩ + x i) / 2 < (a : ℝ)) := by
    intro i
    have ha : ∃ a : ℚ,
        (if hpos : 0 < i.1 then (x ⟨i.1 - 1, by omega⟩ + x i) / 2 else x i - 1) < (a : ℝ) ∧
        (a : ℝ) < x i := by
      apply exists_rat_btwn
      split_ifs with hpos
      · have hlt := hx (show (⟨i.1 - 1, by omega⟩ : Fin r) < i by rw [Fin.lt_def]; dsimp only; omega)
        linarith
      · linarith
    have hb : ∃ b : ℚ, x i < (b : ℝ) ∧
        (b : ℝ) < (if hlt : i.1 + 1 < r then (x i + x ⟨i.1 + 1, hlt⟩) / 2 else x i + 1) := by
      apply exists_rat_btwn
      split_ifs with hlt
      · have hgt := hx (show i < ⟨i.1 + 1, hlt⟩ by rw [Fin.lt_def]; dsimp only; omega)
        linarith
      · linarith
    rcases ha with ⟨a, ha1, ha2⟩
    rcases hb with ⟨b, hb1, hb2⟩
    refine ⟨a, b, ha2, hb1, ?_, ?_⟩
    · intro hlt; simpa [hlt] using hb2
    · intro hpos; simpa [hpos] using ha1
  choose a b ha hb hbu hbl using hstep
  have hle : ∀ i : Fin r, a i ≤ b i := fun i => by
    exact_mod_cast ((ha i).trans (hb i)).le
  have hadj : ∀ k : ℕ, ∀ hk : k + 1 < r,
      b ⟨k, by omega⟩ < a ⟨k + 1, hk⟩ := by
    intro k hk
    have h1 := hbu ⟨k, by omega⟩ hk
    have h2 := hbl ⟨k + 1, hk⟩ (Nat.succ_pos k)
    dsimp only at h1 h2
    have hk_sub : (⟨k + 1 - 1, by omega⟩ : Fin r) = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hk_sub] at h2
    exact_mod_cast (h1.trans h2)
  have hsep : ∀ i j : Fin r, i < j → b i < a j := by
    intro i j hij
    have hd : ∀ d : ℕ, ∀ i j : Fin r, j.1 = i.1 + d → 0 < d → b i < a j := by
      intro d
      induction d with
      | zero => intro _ _ _ h0; omega
      | succ d ih =>
        intro i j hij' _
        by_cases hd0 : d = 0
        · subst hd0
          have heq1 : i = ⟨i.1, i.2⟩ := rfl
          have heq2 : j = ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [heq1, heq2]
          exact hadj i.1 (by omega)
        · have hprev := ih i ⟨i.1 + d, by omega⟩ rfl (by omega)
          have hcur0 := hadj (i.1 + d) (by omega)
          have hcur : b ⟨i.1 + d, by omega⟩ < a j := by
            convert hcur0 using 2
            exact (Fin.ext (by dsimp only; omega)).symm
          have hmid : a ⟨i.1 + d, by omega⟩ ≤ b ⟨i.1 + d, by omega⟩ := hle _
          exact hprev.trans (hmid.trans_lt hcur)
    exact hd (j.1 - i.1) i j (by rw [Fin.lt_def] at hij; omega)
      (by rw [Fin.lt_def] at hij; omega)
  exact ⟨⟨fun i => (a i, b i), hle, hsep⟩, fun i => ⟨(ha i).le, (hb i).le⟩⟩

lemma measurableSet_ncard_ge_of_continuous {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (F : Ω × ℝ → ℝ) (hF : Continuous F) (S : Set Ω)
    (hS : MeasurableSet S) (hfin : ∀ ω ∈ S, {x : ℝ | F (ω, x) = 0}.Finite) (r : ℕ) :
    MeasurableSet (S ∩ {ω : Ω | r ≤ ({x : ℝ | F (ω, x) = 0}).ncard}) := by
  by_cases hr : r = 0
  · subst hr; simp [hS]
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr
  let K : ℚ → ℚ → Set Ω := fun a b => {ω : Ω | ∃ x ∈ Set.Icc (a : ℝ) (b : ℝ), F (ω, x) = 0}
  have hK_closed : ∀ a b : ℚ, IsClosed (K a b) := by
    intro a b
    haveI : CompactSpace (Set.Icc (a : ℝ) (b : ℝ)) := isCompact_iff_compactSpace.mp isCompact_Icc
    let Cset : Set (Ω × Set.Icc (a : ℝ) (b : ℝ)) := {p | F (p.1, p.2.1) = 0}
    have hC_closed : IsClosed Cset := by
      have hcont : Continuous (fun p : Ω × Set.Icc (a : ℝ) (b : ℝ) => F (p.1, p.2.1)) :=
        hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      exact isClosed_singleton.preimage hcont
    have himg : K a b = Prod.fst '' Cset := by
      ext ω
      simp only [K, Cset, Set.mem_setOf_eq, Set.mem_image, Prod.exists, Subtype.exists]
      exact ⟨fun ⟨x, hx, h0⟩ => ⟨ω, x, hx, h0, rfl⟩,
        fun ⟨_, x, hx, h0, hω⟩ => ⟨x, hx, hω ▸ h0⟩⟩
    rw [himg]
    exact isClosedMap_fst_of_compactSpace _ hC_closed
  have heq : S ∩ {ω : Ω | r ≤ ({x : ℝ | F (ω, x) = 0}).ncard} =
      S ∩ ⋃ p : QPair r, ⋂ i : Fin r, K (p.1 i).1 (p.1 i).2 := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨hωS, hcard⟩
      refine ⟨hωS, ?_⟩
      have hω_fin := hfin ω hωS
      let T : Finset ℝ := hω_fin.toFinset
      have hT_card : r ≤ T.card := by
        rw [← Set.ncard_coe_finset T, Set.Finite.coe_toFinset hω_fin]
        exact hcard
      let e := T.orderEmbOfFin rfl
      let x : Fin r → ℝ := fun i => e ⟨i.1, lt_of_lt_of_le i.2 hT_card⟩
      have hx_strict : StrictMono x := fun i j hij =>
        e.strictMono (by rw [Fin.lt_def] at hij ⊢; exact hij)
      obtain ⟨p, hp⟩ := rat_separation hr_pos x hx_strict
      refine ⟨p, fun i => ⟨x i, hp i, ?_⟩⟩
      have hmem : x i ∈ T := Finset.orderEmbOfFin_mem T rfl ⟨i.1, lt_of_lt_of_le i.2 hT_card⟩
      exact (hω_fin.mem_toFinset).mp hmem
    · rintro ⟨hωS, p, hp⟩
      refine ⟨hωS, ?_⟩
      choose x hxi hx0 using hp
      have hx_strict : StrictMono x := fun i j hij => by
        have hb : (x i : ℝ) ≤ ((p.1 i).2 : ℝ) := (hxi i).2
        have hlt : ((p.1 i).2 : ℝ) < ((p.1 j).1 : ℝ) := by exact_mod_cast p.2.2 i j hij
        have ha : ((p.1 j).1 : ℝ) ≤ x j := (hxi j).1
        linarith
      have hx_inj : Function.Injective x := hx_strict.injective
      have hsub : (Finset.univ.image x : Set ℝ) ⊆ {x : ℝ | F (ω, x) = 0} := by
        rintro _ hmem
        rw [Finset.mem_coe, Finset.mem_image] at hmem
        obtain ⟨i, _, rfl⟩ := hmem
        exact hx0 i
      calc r = (Finset.univ.image x).card := by rw [Finset.card_image_of_injective _ hx_inj, Finset.card_fin]
        _ = ((Finset.univ.image x : Set ℝ)).ncard := (Set.ncard_coe_finset _).symm
        _ ≤ ({x : ℝ | F (ω, x) = 0}).ncard := Set.ncard_le_ncard hsub (hfin ω hωS)
  rw [heq]
  have : Countable (QPair r) := inferInstanceAs (Countable {p : Fin r → ℚ × ℚ // _})
  exact hS.inter (MeasurableSet.iUnion fun p => MeasurableSet.iInter fun i => (hK_closed _ _).measurableSet)

lemma aestronglyMeasurable_ncard_eq_zero {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (F : Ω × ℝ → ℝ) (hF : Continuous F) (S : Set Ω)
    (hS : MeasurableSet S) (d : ℕ)
    (hfin : ∀ ω ∈ S, {x : ℝ | F (ω, x) = 0}.Finite ∧ ({x : ℝ | F (ω, x) = 0}).ncard ≤ d) :
    ∀ k ≤ d, MeasurableSet (S ∩ {ω : Ω | ({x : ℝ | F (ω, x) = 0}).ncard = k}) := by
  intro k _
  have h1 := measurableSet_ncard_ge_of_continuous F hF S hS (fun ω hω => (hfin ω hω).1) k
  have h2 := measurableSet_ncard_ge_of_continuous F hF S hS (fun ω hω => (hfin ω hω).1) (k + 1)
  have heq : S ∩ {ω : Ω | ({x : ℝ | F (ω, x) = 0}).ncard = k} =
      (S ∩ {ω : Ω | k ≤ ({x : ℝ | F (ω, x) = 0}).ncard}) \
        (S ∩ {ω : Ω | k + 1 ≤ ({x : ℝ | F (ω, x) = 0}).ncard}) := by
    ext ω
    by_cases hω : ω ∈ S
    · simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, hω, true_and]; omega
    · simp [hω]
  rw [heq]
  exact h1.diff h2

private lemma slice_remainder_bound (Q : ℂ[X]) {d : ℕ} (hd : Q.natDegree = d)
    (u h : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) Real.pi) (hh : 1 ≤ |h|) :
    let v : ℂ := Complex.exp ((u : ℂ) * Complex.I)
    let x : ℝ := |h| * Real.cos u / Real.sin u
    let z : ℂ := (x : ℂ) + (h : ℂ) * Complex.I
    ‖∑ r ∈ Finset.range d, Q.coeff r * z ^ r‖ ≤
      (|h| / Real.sin u) ^ (d - 1) * ∑ r ∈ Finset.range d, ‖Q.coeff r‖ := by
  intro _ x z
  have hsu_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2
  have hsu_le1 : Real.sin u ≤ 1 := Real.sin_le_one u
  have hz_norm : ‖z‖ = |h| / Real.sin u := by
    have hz_sq : ‖z‖ ^ 2 = (|h| / Real.sin u) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp only [z, x]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, add_zero, zero_mul, mul_one]
      have hsc := Real.sin_sq_add_cos_sq u
      field_simp [hsu_pos.ne']
      nlinarith [sq_abs h, hsc]
    have hrhs_nn : 0 ≤ |h| / Real.sin u := div_nonneg (abs_nonneg h) hsu_pos.le
    nlinarith [norm_nonneg z]
  have hratio_ge1 : 1 ≤ |h| / Real.sin u := (one_le_div hsu_pos).mpr (hsu_le1.trans hh)
  calc ‖∑ r ∈ Finset.range d, Q.coeff r * z ^ r‖
      ≤ ∑ r ∈ Finset.range d, ‖Q.coeff r * z ^ r‖ := norm_sum_le _ _
    _ = ∑ r ∈ Finset.range d, ‖Q.coeff r‖ * (|h| / Real.sin u) ^ r := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [norm_mul, norm_pow, hz_norm]
    _ ≤ ∑ r ∈ Finset.range d, ‖Q.coeff r‖ * (|h| / Real.sin u) ^ (d - 1) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hrd : r ≤ d - 1 := by have := Finset.mem_range.mp hr; omega
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hratio_ge1 hrd) (norm_nonneg _)
    _ = (|h| / Real.sin u) ^ (d - 1) * ∑ r ∈ Finset.range d, ‖Q.coeff r‖ := by
        rw [← Finset.sum_mul, mul_comm]

private lemma slicePoly_xpt_alternating (Q : ℂ[X]) {d : ℕ} (hd2 : 2 ≤ d)
    (hQ : Q.Monic) (hd : Q.natDegree = d) (α θ : ℝ) (hsin : Real.sin (α + (d : ℝ) * θ) ≠ 0)
    (h : ℝ)
    (hh : 1 + 2 * (∑ r ∈ Finset.range d, ‖Q.coeff r‖) / Real.sin (Real.pi / (2 * (d : ℝ))) ≤ |h|) :
    ∃ xpt : ℕ → ℝ, StrictAntiOn xpt (Finset.range (d - 1)) ∧
      ∀ j < d - 1,
        0 < ((-1 : ℝ) ^ (⌊(α + (d : ℝ) * θ) / Real.pi⌋ + 1 + (j : ℤ))) *
          (slicePoly Q α θ h).eval (xpt j) := by
  let Hstar : ℝ := 1 + 2 * (∑ r ∈ Finset.range d, ‖Q.coeff r‖) / Real.sin (Real.pi / (2 * (d : ℝ)))
  have hd_pos : 1 ≤ d := by omega
  have hd_posR : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hpi2d_pos : 0 < Real.pi / (2 * (d : ℝ)) := by positivity
  have hpi2d_lt : Real.pi / (2 * (d : ℝ)) < Real.pi := by
    apply div_lt_self Real.pi_pos
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
    linarith
  have hsin_min_pos : 0 < Real.sin (Real.pi / (2 * (d : ℝ))) :=
    Real.sin_pos_of_pos_of_lt_pi hpi2d_pos hpi2d_lt
  have hHstar_ge1 : 1 ≤ Hstar := by
    dsimp [Hstar]
    have : 0 ≤ 2 * (∑ r ∈ Finset.range d, ‖Q.coeff r‖) / Real.sin (Real.pi / (2 * (d : ℝ))) :=
      div_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => norm_nonneg _)) hsin_min_pos.le
    linarith
  have hh1 : 1 ≤ |h| := hHstar_ge1.trans hh
  have hh_pos : 0 < |h| := zero_lt_one.trans_le hh1
  have hh_ne : h ≠ 0 := abs_pos.mp hh_pos
  let σ : ℝ := if 0 < h then 1 else -1
  have hh_eq : h = σ * |h| := by
    dsimp [σ]
    split_ifs with hp
    · rw [one_mul, abs_of_pos hp]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) hh_ne)]; ring
  let φ₀ : ℝ := α + (d : ℝ) * θ
  let q : ℤ := ⌊φ₀ / Real.pi⌋
  let δ : ℝ := φ₀ - (q : ℝ) * Real.pi
  have hδ0 : 0 ≤ δ := by
    dsimp [δ, q]
    have hfl : (⌊φ₀ / Real.pi⌋ : ℝ) * Real.pi ≤ φ₀ := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le _)
    linarith
  have hδpi : δ < Real.pi := by
    dsimp [δ, q]
    have hfl : φ₀ < ((⌊φ₀ / Real.pi⌋ : ℝ) + 1) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one _)
    linarith
  let u : ℕ → ℝ := fun j =>
    if 0 < h then (((j : ℝ) + 1) * Real.pi + Real.pi / 2 - δ) / (d : ℝ)
    else (δ + (j : ℝ) * Real.pi + Real.pi / 2) / (d : ℝ)
  have hu_mem : ∀ j < d - 1, u j ∈ Set.Icc (Real.pi / (2 * (d : ℝ))) (Real.pi - Real.pi / (2 * (d : ℝ))) := by
    intro j hj
    have hjR : (j : ℝ) ≤ (d : ℝ) - 2 := by exact_mod_cast (show j ≤ d - 2 by omega)
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    dsimp only [u]
    split_ifs
    · constructor
      · rw [div_le_div_iff₀ (by positivity) hd_posR]
        have hnum : Real.pi / 2 ≤ ((j : ℝ) + 1) * Real.pi + Real.pi / 2 - δ := by
          nlinarith [Real.pi_pos, hδpi, hj0]
        nlinarith [hnum, hd_posR]
      · rw [le_sub_iff_add_le]
        calc (((j : ℝ) + 1) * Real.pi + Real.pi / 2 - δ) / (d : ℝ) + Real.pi / (2 * (d : ℝ))
            = (2 * (((j : ℝ) + 1) * Real.pi + Real.pi / 2 - δ) + Real.pi) / (2 * (d : ℝ)) := by
              ring
          _ ≤ (2 * (d : ℝ) * Real.pi) / (2 * (d : ℝ)) := by
              gcongr; nlinarith [Real.pi_pos, hδ0, hjR]
          _ = Real.pi := by field_simp [hd_posR.ne']
    · constructor
      · rw [div_le_div_iff₀ (by positivity) hd_posR]
        have hnum : Real.pi / 2 ≤ δ + (j : ℝ) * Real.pi + Real.pi / 2 := by
          nlinarith [Real.pi_pos, hδ0, hj0]
        nlinarith [hnum, hd_posR]
      · rw [le_sub_iff_add_le]
        calc (δ + (j : ℝ) * Real.pi + Real.pi / 2) / (d : ℝ) + Real.pi / (2 * (d : ℝ))
            = (2 * (δ + (j : ℝ) * Real.pi + Real.pi / 2) + Real.pi) / (2 * (d : ℝ)) := by
              ring
          _ ≤ (2 * (d : ℝ) * Real.pi) / (2 * (d : ℝ)) := by
              gcongr; nlinarith [Real.pi_pos, hδpi, hjR]
          _ = Real.pi := by field_simp [hd_posR.ne']
  have hu_strict : StrictMonoOn u (Finset.range (d - 1)) := by
    intro i hi j hj hij
    dsimp only [u]
    have hijR : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    split_ifs <;> exact div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) hd_posR
  have hu_Ioo : ∀ j < d - 1, u j ∈ Set.Ioo (0 : ℝ) Real.pi := fun j hj =>
    ⟨lt_of_lt_of_le hpi2d_pos (hu_mem j hj).1, lt_of_le_of_lt (hu_mem j hj).2 (by linarith)⟩
  have hsin_u_ge : ∀ j < d - 1, Real.sin (Real.pi / (2 * (d : ℝ))) ≤ Real.sin (u j) := by
    intro j hj
    have hm := hu_mem j hj
    rcases le_total (u j) (Real.pi / 2) with hle | hge
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hpi2d_pos]) hle hm.1
    · have heq : Real.sin (u j) = Real.sin (Real.pi - u j) := (Real.sin_pi_sub _).symm
      rw [heq]
      refine Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hpi2d_pos]) (by linarith) (by linarith [hm.2])
  let xpt : ℕ → ℝ := fun j => |h| * Real.cos (u j) / Real.sin (u j)
  have hxpt_anti : StrictAntiOn xpt (Finset.range (d - 1)) := by
    intro i hi j hj hij
    have hui := hu_Ioo i (Finset.mem_range.mp hi)
    have huj := hu_Ioo j (Finset.mem_range.mp hj)
    have hus := hu_strict hi hj hij
    have hsi := Real.sin_pos_of_pos_of_lt_pi hui.1 hui.2
    have hsj := Real.sin_pos_of_pos_of_lt_pi huj.1 huj.2
    dsimp only [xpt]
    rw [mul_div_assoc, mul_div_assoc]
    refine mul_lt_mul_of_pos_left ?_ hh_pos
    rw [div_lt_div_iff₀ hsj hsi]
    have hsub : Real.cos (u j) * Real.sin (u i) - Real.sin (u j) * Real.cos (u i) =
        -Real.sin (u j - u i) := by
      rw [Real.sin_sub]; ring
    have hsin_pos : 0 < Real.sin (u j - u i) :=
      Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hus) (by linarith [hui.1, huj.2])
    linarith
  have heval_sign : ∀ j < d - 1,
      0 < ((-1 : ℝ) ^ (q + 1 + (j : ℤ))) * (slicePoly Q α θ h).eval (xpt j) := by
    intro j hj
    have hj_Ioo := hu_Ioo j hj
    have hsu_pos := Real.sin_pos_of_pos_of_lt_pi hj_Ioo.1 hj_Ioo.2
    have harg_eq : Complex.exp ((θ : ℂ) * Complex.I) * ((xpt j : ℂ) + (h : ℂ) * Complex.I) =
        ((|h| / Real.sin (u j) : ℝ) : ℂ) *
          Complex.exp (((θ + σ * u j : ℝ) : ℂ) * Complex.I) := by
      have hdecomp : ((xpt j : ℂ) + (h : ℂ) * Complex.I) =
          ((|h| / Real.sin (u j) : ℝ) : ℂ) * Complex.exp (((σ * u j : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.exp_ofReal_mul_I]
        have hcos : Real.cos (σ * u j) = Real.cos (u j) := by
          dsimp [σ]; split_ifs <;> simp
        have hsin_s : Real.sin (σ * u j) = σ * Real.sin (u j) := by
          dsimp [σ]; split_ifs <;> simp
        rw [hcos, hsin_s]
        nth_rw 1 [hh_eq]
        dsimp [xpt]
        apply Complex.ext
        · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero]
          ring
        · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
            Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
          field_simp [hsu_pos.ne']
          ring
      rw [hdecomp, ← mul_assoc, mul_comm (Complex.exp ((θ : ℂ) * Complex.I)), mul_assoc]
      congr 1
      push_cast
      rw [← Complex.exp_add]
      congr 1
      ring
    have hQ_decomp : Q = X ^ d + ∑ r ∈ Finset.range d, Polynomial.C (Q.coeff r) * X ^ r := by
      have hs := Q.as_sum_range
      rw [hd, Finset.sum_range_succ] at hs
      have htop : (monomial d) (Q.coeff d) = X ^ d := by
        rw [← hd, hQ.coeff_natDegree, hd, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_1, one_mul]
      rw [htop] at hs
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_1, one_mul] at hs
      rw [add_comm] at hs
      exact hs
    rw [slicePoly_eval]
    have hpow_z : (Complex.exp ((θ : ℂ) * Complex.I) * ((xpt j : ℂ) + (h : ℂ) * Complex.I)) ^ d =
        (((|h| / Real.sin (u j)) ^ d : ℝ) : ℂ) *
          Complex.exp (((d : ℝ) * (θ + σ * u j) : ℝ) * Complex.I) := by
      rw [harg_eq, mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
      congr 2
      push_cast; ring
    let Z : ℂ := Complex.exp ((θ : ℂ) * Complex.I) * ((xpt j : ℂ) + (h : ℂ) * Complex.I)
    have hZ_norm : ‖Z‖ = |h| / Real.sin (u j) := by
      dsimp [Z]
      rw [harg_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hh_pos.le hsu_pos.le),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hmain_im : (Complex.exp ((α : ℂ) * Complex.I) * Z ^ d).im =
        (|h| / Real.sin (u j)) ^ d * Real.sin (φ₀ + σ * (d : ℝ) * u j) := by
      change (Complex.exp ((α : ℂ) * Complex.I) *
        (Complex.exp ((θ : ℂ) * Complex.I) * ((xpt j : ℂ) + (h : ℂ) * Complex.I)) ^ d).im = _
      rw [hpow_z, mul_left_comm, ← Complex.exp_add]
      have hexp : ((α : ℂ) * Complex.I + (((d : ℝ) * (θ + σ * u j) : ℝ) : ℂ) * Complex.I) =
          (((φ₀ + σ * (d : ℝ) * u j : ℝ) : ℂ) * Complex.I) := by
        dsimp [φ₀]; push_cast; ring
      rw [hexp, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    have hrem_bd : |(Complex.exp ((α : ℂ) * Complex.I) *
        (∑ r ∈ Finset.range d, Q.coeff r * Z ^ r)).im| ≤
        (|h| / Real.sin (u j)) ^ (d - 1) * ∑ r ∈ Finset.range d, ‖Q.coeff r‖ := by
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      calc ‖∑ r ∈ Finset.range d, Q.coeff r * Z ^ r‖
          ≤ ∑ r ∈ Finset.range d, ‖Q.coeff r * Z ^ r‖ := norm_sum_le _ _
        _ = ∑ r ∈ Finset.range d, ‖Q.coeff r‖ * (|h| / Real.sin (u j)) ^ r := by
            refine Finset.sum_congr rfl fun r _ => by rw [norm_mul, norm_pow, hZ_norm]
        _ ≤ ∑ r ∈ Finset.range d, ‖Q.coeff r‖ * (|h| / Real.sin (u j)) ^ (d - 1) := by
            have hge1 : 1 ≤ |h| / Real.sin (u j) :=
              (one_le_div hsu_pos).mpr ((Real.sin_le_one (u j)).trans hh1)
            refine Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hge1 (by have := Finset.mem_range.mp hr; omega)) (norm_nonneg _)
        _ = (|h| / Real.sin (u j)) ^ (d - 1) * ∑ r ∈ Finset.range d, ‖Q.coeff r‖ := by
            rw [← Finset.sum_mul, mul_comm]
    have heval_split : (Complex.exp ((α : ℂ) * Complex.I) * Q.eval Z).im =
        (Complex.exp ((α : ℂ) * Complex.I) * Z ^ d).im +
        (Complex.exp ((α : ℂ) * Complex.I) *
          (∑ r ∈ Finset.range d, Q.coeff r * Z ^ r)).im := by
      nth_rw 1 [hQ_decomp]
      simp only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, mul_add, Complex.add_im]
    have hsin_u_exact : Real.sin (φ₀ + σ * (d : ℝ) * u j) = (-1 : ℝ) ^ (q + 1 + (j : ℤ)) := by
      dsimp only [σ, u, φ₀, δ]
      split_ifs with hp
      · have heq : α + (d : ℝ) * θ + 1 * (d : ℝ) * ((((j : ℝ) + 1) * Real.pi + Real.pi / 2 -
            (α + (d : ℝ) * θ - (q : ℝ) * Real.pi)) / (d : ℝ)) =
            Real.pi / 2 + ((q + 1 + (j : ℤ) : ℤ) : ℝ) * Real.pi := by
          push_cast; field_simp [hd_posR.ne']; ring
        rw [heq, Real.sin_add_int_mul_pi, Real.sin_pi_div_two, mul_one]
      · have heq : α + (d : ℝ) * θ + (-1) * (d : ℝ) *
            (((α + (d : ℝ) * θ - (q : ℝ) * Real.pi) + (j : ℝ) * Real.pi + Real.pi / 2) / (d : ℝ)) =
            Real.pi / 2 + ((q - (j : ℤ) - 1 : ℤ) : ℝ) * Real.pi := by
          push_cast; field_simp [hd_posR.ne']; ring
        rw [heq, Real.sin_add_int_mul_pi, Real.sin_pi_div_two, mul_one]
        have heqp : (-1 : ℝ) ^ (q - (j : ℤ) - 1) * (-1 : ℝ) ^ (2 * ((j : ℤ) + 1)) =
            (-1 : ℝ) ^ (q + 1 + (j : ℤ)) := by
          rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
            show q - (j : ℤ) - 1 + 2 * ((j : ℤ) + 1) = q + 1 + (j : ℤ) by ring]
        rw [zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, mul_one] at heqp
        exact heqp
    have hmag_dom : (|h| / Real.sin (u j)) ^ (d - 1) * ∑ r ∈ Finset.range d, ‖Q.coeff r‖ <
        (1 / 2 : ℝ) * (|h| / Real.sin (u j)) ^ d := by
      have hpow_d : (|h| / Real.sin (u j)) ^ d =
          (|h| / Real.sin (u j)) ^ (d - 1) * (|h| / Real.sin (u j)) := by
        rw [← pow_succ, Nat.sub_add_cancel hd_pos]
      rw [hpow_d]
      have hpos_p : 0 < (|h| / Real.sin (u j)) ^ (d - 1) := pow_pos (div_pos hh_pos hsu_pos) _
      have hsum_strict : ∑ r ∈ Finset.range d, ‖Q.coeff r‖ < (1 / 2 : ℝ) * (|h| / Real.sin (u j)) := by
        have hs_le := hsin_u_ge j hj
        have h1 : 2 * (∑ r ∈ Finset.range d, ‖Q.coeff r‖) / Real.sin (Real.pi / (2 * (d : ℝ))) < |h| := by
          linarith only [hh, hHstar_ge1, hd_posR]
        have h2 := (div_lt_iff₀ hsin_min_pos).mp h1
        have h4 : |h| * Real.sin (Real.pi / (2 * (d : ℝ))) ≤ |h| * Real.sin (u j) :=
          mul_le_mul_of_nonneg_left hs_le hh_pos.le
        have h5 : 2 * (∑ r ∈ Finset.range d, ‖Q.coeff r‖) < |h| * Real.sin (u j) := h2.trans_le h4
        have h6 : 2 * (∑ r ∈ Finset.range d, ‖Q.coeff r‖) < |h| / Real.sin (u j) := by
          have hle_div : |h| * Real.sin (u j) ≤ |h| / Real.sin (u j) := by
            rw [le_div_iff₀ hsu_pos, mul_assoc]
            have hsq1 : Real.sin (u j) * Real.sin (u j) ≤ 1 := by
              nlinarith [Real.sin_le_one (u j), hsu_pos]
            exact mul_le_of_le_one_right hh_pos.le hsq1
          exact h5.trans_le hle_div
        linarith only [h6]
      calc (|h| / Real.sin (u j)) ^ (d - 1) * ∑ r ∈ Finset.range d, ‖Q.coeff r‖
          < (|h| / Real.sin (u j)) ^ (d - 1) * ((1 / 2 : ℝ) * (|h| / Real.sin (u j))) :=
            mul_lt_mul_of_pos_left hsum_strict hpos_p
        _ = (1 / 2 : ℝ) * ((|h| / Real.sin (u j)) ^ (d - 1) * (|h| / Real.sin (u j))) := by ring
    change 0 < ((-1 : ℝ) ^ (q + 1 + (j : ℤ))) * (Complex.exp ((α : ℂ) * Complex.I) * Q.eval Z).im
    rw [heval_split, hmain_im, hsin_u_exact, mul_add]
    have hp1 : ((-1 : ℝ) ^ (q + 1 + (j : ℤ))) * (((|h| / Real.sin (u j)) ^ d) * ((-1 : ℝ) ^ (q + 1 + (j : ℤ)))) =
        (|h| / Real.sin (u j)) ^ d := by
      have hsq1 : ((-1 : ℝ) ^ (q + 1 + (j : ℤ))) * ((-1 : ℝ) ^ (q + 1 + (j : ℤ))) = 1 := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul,
          show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
      calc ((-1 : ℝ) ^ (q + 1 + (j : ℤ))) * ((|h| / Real.sin (u j)) ^ d * (-1 : ℝ) ^ (q + 1 + (j : ℤ)))
          = (((-1 : ℝ) ^ (q + 1 + (j : ℤ))) * (-1 : ℝ) ^ (q + 1 + (j : ℤ))) * (|h| / Real.sin (u j)) ^ d := by ring
        _ = (|h| / Real.sin (u j)) ^ d := by rw [hsq1, one_mul]
    rw [hp1]
    have habs_m : |(-1 : ℝ) ^ (q + 1 + (j : ℤ))| = 1 := by
      rw [abs_zpow, abs_neg, abs_one, one_zpow]
    have hneg_rem : |((-1 : ℝ) ^ (q + 1 + (j : ℤ))) *
        (Complex.exp ((α : ℂ) * Complex.I) *
          (∑ r ∈ Finset.range d, Q.coeff r * Z ^ r)).im| <
        (|h| / Real.sin (u j)) ^ d := by
      rw [abs_mul, habs_m, one_mul]
      have hpos_pow : 0 < (|h| / Real.sin (u j)) ^ d := pow_pos (div_pos hh_pos hsu_pos) d
      linarith only [hrem_bd, hmag_dom, hpos_pow]
    linarith only [(abs_lt.mp hneg_rem).1]
  exact ⟨xpt, hxpt_anti, heval_sign⟩

lemma slicePoly_ncard_eq_deg_of_abs_ge (Q : ℂ[X]) {d : ℕ} (hd_pos : 1 ≤ d)
    (hQ : Q.Monic) (hd : Q.natDegree = d) (α θ : ℝ) (hsin : Real.sin (α + (d : ℝ) * θ) ≠ 0) :
    let Hstar : ℝ := 1 + 2 * (∑ r ∈ Finset.range d, ‖Q.coeff r‖) / Real.sin (Real.pi / (2 * (d : ℝ)))
    ∀ h : ℝ, Hstar ≤ |h| →
      ({x : ℝ | (slicePoly Q α θ h).eval x = 0}).ncard = d := by
  intro Hstar h hh
  have hd_posR : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hpi2d_pos : 0 < Real.pi / (2 * (d : ℝ)) := by positivity
  have hpi2d_lt : Real.pi / (2 * (d : ℝ)) < Real.pi := by
    apply div_lt_self Real.pi_pos
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
    linarith
  have hsin_min_pos : 0 < Real.sin (Real.pi / (2 * (d : ℝ))) :=
    Real.sin_pos_of_pos_of_lt_pi hpi2d_pos hpi2d_lt
  have hHstar_ge1 : 1 ≤ Hstar := by
    dsimp [Hstar]
    have : 0 ≤ 2 * (∑ r ∈ Finset.range d, ‖Q.coeff r‖) / Real.sin (Real.pi / (2 * (d : ℝ))) :=
      div_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => norm_nonneg _)) hsin_min_pos.le
    linarith
  have hh1 : 1 ≤ |h| := hHstar_ge1.trans hh
  have hh_pos : 0 < |h| := zero_lt_one.trans_le hh1
  have hh_ne : h ≠ 0 := abs_pos.mp hh_pos
  obtain ⟨hne, hfin, hcard_le⟩ := slicePoly_ncard_le hQ hd hsin
  refine le_antisymm hcard_le ?_
  let σ : ℝ := if 0 < h then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hh_eq : h = σ * |h| := by
    dsimp [σ]
    split_ifs with hp
    · rw [one_mul, abs_of_pos hp]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) hh_ne)]; ring
  let φ₀ : ℝ := α + (d : ℝ) * θ
  let q : ℤ := ⌊φ₀ / Real.pi⌋
  let δ : ℝ := φ₀ - (q : ℝ) * Real.pi
  have hδ0 : 0 ≤ δ := by
    dsimp [δ, q]
    have hfl : (⌊φ₀ / Real.pi⌋ : ℝ) * Real.pi ≤ φ₀ := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le _)
    linarith
  have hδpi : δ < Real.pi := by
    dsimp [δ, q]
    have hfl : φ₀ < ((⌊φ₀ / Real.pi⌋ : ℝ) + 1) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one _)
    linarith
  have hδ_pos : 0 < δ := by
    refine lt_of_le_of_ne hδ0 ?_
    intro h0
    apply hsin
    have heq : α + (d : ℝ) * θ = (q : ℝ) * Real.pi := by dsimp [φ₀, δ] at h0 ⊢; linarith
    rw [heq, Real.sin_int_mul_pi]
  let evalSign : ℤ := (-1 : ℤ) ^ q.natAbs
  have hsin_φ₀_sign : 0 < ((-1 : ℝ) ^ q) * Real.sin φ₀ := by
    have heq : φ₀ = δ + (q : ℝ) * Real.pi := by dsimp [δ]; ring
    rw [heq, Real.sin_add_int_mul_pi]
    have hp : ((-1 : ℝ) ^ q) * ((-1 : ℝ) ^ q) = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul,
        show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
    calc ((-1 : ℝ) ^ q) * (((-1 : ℝ) ^ q) * Real.sin δ)
        = (((-1 : ℝ) ^ q) * ((-1 : ℝ) ^ q)) * Real.sin δ := by ring
      _ = Real.sin δ := by rw [hp, one_mul]
      _ > 0 := Real.sin_pos_of_pos_of_lt_pi hδ_pos hδpi
  by_cases hd1 : d = 1
  · subst hd1
    have hcoeff1 : (slicePoly Q α θ h).coeff 1 = Real.sin (α + (1 : ℕ) * θ) :=
      (slicePoly_natDegree_le_and_coeff hQ hd α θ h).2
    have hdeg1 : (slicePoly Q α θ h).natDegree = 1 :=
      le_antisymm (slicePoly_natDegree_le_and_coeff hQ hd α θ h).1
        (Polynomial.le_natDegree_of_ne_zero (by simpa [hcoeff1] using hsin))
    have hlin : slicePoly Q α θ h =
        Polynomial.C ((slicePoly Q α θ h).coeff 1) * X + Polynomial.C ((slicePoly Q α θ h).coeff 0) := by
      exact Polynomial.eq_X_add_C_of_natDegree_le_one hdeg1.le
    let x₀ : ℝ := -((slicePoly Q α θ h).coeff 0) / ((slicePoly Q α θ h).coeff 1)
    have hx₀ : (slicePoly Q α θ h).eval x₀ = 0 := by
      rw [hlin]
      simp only [eval_add, eval_mul, eval_C, eval_X, x₀]
      have hc1 : (slicePoly Q α θ h).coeff 1 ≠ 0 := by simpa [hcoeff1] using hsin
      field_simp [hc1]
      ring
    have h1le : 1 ≤ ({x : ℝ | (slicePoly Q α θ h).eval x = 0}).ncard :=
      Nat.succ_le_of_lt ((Set.ncard_pos hfin).mpr ⟨x₀, hx₀⟩)
    exact h1le
  · have hd2 : 2 ≤ d := by omega
    obtain ⟨xpt, hxpt_anti, heval_sign⟩ :=
      slicePoly_xpt_alternating Q hd2 hQ hd α θ hsin h hh
    -- Complete the d zeros from d - 1 alternating sign points plus +-infty limits
    let f : ℝ → ℝ := fun x => (slicePoly Q α θ h).eval x
    have hf_cont : Continuous f := (slicePoly Q α θ h).continuous
    have hf_deg : (slicePoly Q α θ h).natDegree = d :=
      le_antisymm (slicePoly_natDegree_le_and_coeff hQ hd α θ h).1
        (Polynomial.le_natDegree_of_ne_zero (by rw [(slicePoly_natDegree_le_and_coeff hQ hd α θ h).2]; exact hsin))
    have hf_lc : (slicePoly Q α θ h).leadingCoeff = Real.sin φ₀ := by
      rw [← coeff_natDegree, hf_deg, (slicePoly_natDegree_le_and_coeff hQ hd α θ h).2]
    have hpos_inf : ∀ M : ℝ, ∃ X : ℝ, M < X ∧ 0 < ((-1 : ℝ) ^ q) * f X := by
      intro M
      let S : ℝ[X] := Polynomial.C ((-1 : ℝ) ^ q) * slicePoly Q α θ h
      have hS_lc : S.leadingCoeff = ((-1 : ℝ) ^ q) * Real.sin φ₀ := by
        dsimp [S]
        rw [leadingCoeff_mul, leadingCoeff_C, hf_lc]
      have hS_pos : 0 < S.leadingCoeff := by rw [hS_lc]; exact hsin_φ₀_sign
      have hS_deg : 0 < S.degree := by
        have hS0 : (-1 : ℝ) ^ q ≠ 0 := zpow_ne_zero _ (by norm_num)
        dsimp [S]
        rw [degree_C_mul hS0, degree_eq_natDegree hne, hf_deg]
        exact_mod_cast hd_pos
      have htend := S.tendsto_atTop_of_leadingCoeff_nonneg hS_deg hS_pos.le
      obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp htend 1)
      refine ⟨max X₀ (M + 1), by linarith [le_max_right X₀ (M + 1)], ?_⟩
      have h1 : 1 ≤ S.eval (max X₀ (M + 1)) := hX₀ (max X₀ (M + 1)) (le_max_left _ _)
      have h2 : S.eval (max X₀ (M + 1)) = ((-1 : ℝ) ^ q) * f (max X₀ (M + 1)) := by simp [S, f]
      linarith
    have hneg_inf : ∀ M : ℝ, ∃ X₀ : ℝ, X₀ < M ∧ 0 < ((-1 : ℝ) ^ (q + (d : ℤ))) * f X₀ := by
      intro M
      let S : ℝ[X] := Polynomial.C ((-1 : ℝ) ^ (q + (d : ℤ))) * (slicePoly Q α θ h).comp (-X)
      have hS_eval : ∀ x : ℝ, S.eval x = ((-1 : ℝ) ^ (q + (d : ℤ))) * f (-x) := by
        intro x; simp [S, f, eval_comp]
      have hcomp_deg : ((slicePoly Q α θ h).comp (-X)).natDegree = d := by
        rw [natDegree_comp, hf_deg, natDegree_neg, natDegree_X, mul_one]
      have hcomp_lc : ((slicePoly Q α θ h).comp (-X)).leadingCoeff = (-1 : ℝ) ^ d * Real.sin φ₀ := by
        rw [leadingCoeff_comp (by simp), hf_lc, hf_deg]
        simp [mul_comm]
      have hS_lc : S.leadingCoeff = ((-1 : ℝ) ^ q) * Real.sin φ₀ := by
        dsimp [S]
        rw [leadingCoeff_mul, leadingCoeff_C, hcomp_lc]
        have h1 : ((-1 : ℝ) ^ (q + (d : ℤ))) * ((-1 : ℝ) ^ d) = (-1 : ℝ) ^ q := by
          rw [← zpow_natCast (-1 : ℝ) d, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
            show q + (d : ℤ) + (d : ℤ) = q + 2 * (d : ℤ) by ring,
            zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul,
            show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, mul_one]
        calc ((-1 : ℝ) ^ (q + (d : ℤ))) * ((-1 : ℝ) ^ d * Real.sin φ₀)
            = (((-1 : ℝ) ^ (q + (d : ℤ))) * (-1 : ℝ) ^ d) * Real.sin φ₀ := by ring
          _ = (-1 : ℝ) ^ q * Real.sin φ₀ := by rw [h1]
      have hS_pos : 0 < S.leadingCoeff := by rw [hS_lc]; exact hsin_φ₀_sign
      have hS_deg : 0 < S.degree := by
        have hS0 : (-1 : ℝ) ^ (q + (d : ℤ)) ≠ 0 := zpow_ne_zero _ (by norm_num)
        have hcomp_ne : (slicePoly Q α θ h).comp (-X) ≠ 0 := by
          intro h0; rw [h0, natDegree_zero] at hcomp_deg; omega
        dsimp [S]
        rw [degree_C_mul hS0, degree_eq_natDegree hcomp_ne, hcomp_deg]
        exact_mod_cast hd_pos
      have htend := S.tendsto_atTop_of_leadingCoeff_nonneg hS_deg hS_pos.le
      obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp htend 1)
      let X₁ := -(max Y₀ (-M + 1))
      refine ⟨X₁, ?_, ?_⟩
      · dsimp [X₁]; linarith [le_max_right Y₀ (-M + 1)]
      · have h1 : 1 ≤ S.eval (max Y₀ (-M + 1)) := hY₀ (max Y₀ (-M + 1)) (le_max_left _ _)
        rw [hS_eval] at h1
        simpa [X₁, neg_neg] using by linarith
    obtain ⟨Xhi, hXhi_gt, hXhi_pos⟩ := hpos_inf (xpt 0)
    obtain ⟨Xlo, hXlo_lt, hXlo_pos⟩ := hneg_inf (xpt (d - 2))
    let y : ℕ → ℝ := fun j => if j = 0 then Xlo else if j ≤ d - 1 then xpt (d - 1 - j) else Xhi
    have hy_strict : StrictMonoOn y (Finset.range (d + 1)) := by
      intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
      · have hj_pos : 1 ≤ j := hij
        dsimp [y]
        rw [if_neg (by omega : j ≠ 0)]
        split_ifs with hjd
        · rcases eq_or_lt_of_le (show d - 1 - j ≤ d - 2 by omega) with h_eq | h_lt
          · rw [h_eq]; exact hXlo_lt
          · exact hXlo_lt.trans (hxpt_anti (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
              (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) h_lt)
        · have hd0 : xpt (d - 2) ≤ xpt 0 := by
            by_cases h2 : d = 2
            · rw [show d - 2 = 0 by omega]
            · exact (hxpt_anti (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
                (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) (by omega)).le
          exact hXlo_lt.trans (hd0.trans_lt hXhi_gt)
      · have hj_pos : 1 ≤ j := hi_pos.trans hij
        dsimp [y]
        rw [if_neg hi_pos.ne', if_neg (by omega : j ≠ 0), if_pos (by omega)]
        split_ifs with hjd
        · exact hxpt_anti (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) (by omega)
        · have hj_eq : j = d := by omega
          by_cases hi1 : i = d - 1
          · subst hi1; simpa using hXhi_gt
          · have hlt := hxpt_anti (Finset.mem_coe.mpr (Finset.mem_range.mpr (show 0 < d - 1 by omega)))
              (Finset.mem_coe.mpr (Finset.mem_range.mpr (show d - 1 - i < d - 1 by omega)))
              (by omega : 0 < d - 1 - i)
            exact hlt.trans hXhi_gt
    have hy_sign : ∀ j ≤ d, 0 < ((-1 : ℝ) ^ (q + (d : ℤ) - (j : ℤ))) * f (y j) := by
      intro j hj
      dsimp only [y]
      by_cases hj0 : j = 0
      · subst hj0; simpa using hXlo_pos
      · rw [if_neg hj0]
        by_cases hjd : j ≤ d - 1
        · rw [if_pos hjd]
          have hsub : q + 1 + ((d - 1 - j : ℕ) : ℤ) = q + (d : ℤ) - (j : ℤ) := by omega
          have he := heval_sign (d - 1 - j) (by omega)
          rw [hsub] at he
          exact he
        · rw [if_neg hjd]
          have hjeq : j = d := by omega
          subst hjeq
          simpa using hXhi_pos
    have hroots_in : ∀ j < d, ∃ r ∈ Set.Ioo (y j) (y (j + 1)), f r = 0 := by
      intro j hj
      have hlt := hy_strict (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) (Nat.lt_succ_self j)
      have hs1 := hy_sign j hj.le
      have hs2 := hy_sign (j + 1) (by omega)
      have hneg_prod : f (y j) * f (y (j + 1)) < 0 := by
        let s1 : ℝ := (-1 : ℝ) ^ (q + (d : ℤ) - (j : ℤ))
        let s2 : ℝ := (-1 : ℝ) ^ (q + (d : ℤ) - ((j + 1 : ℕ) : ℤ))
        have hs12 : s1 * s2 = -1 := by
          dsimp [s1, s2]
          push_cast
          have hexp : q + (d : ℤ) - (j : ℤ) + (q + (d : ℤ) - ((j : ℤ) + 1)) =
              2 * (q + (d : ℤ) - (j : ℤ) - 1) + 1 := by ring
          rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), hexp,
            zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul,
            show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul, zpow_one]
        have hpos_m : 0 < (s1 * f (y j)) * (s2 * f (y (j + 1))) := mul_pos hs1 hs2
        have heq_m : (s1 * f (y j)) * (s2 * f (y (j + 1))) = -(f (y j) * f (y (j + 1))) := by
          calc (s1 * f (y j)) * (s2 * f (y (j + 1)))
              = (s1 * s2) * (f (y j) * f (y (j + 1))) := by ring
            _ = -(f (y j) * f (y (j + 1))) := by rw [hs12]; ring
        linarith only [hpos_m, heq_m]
      rcases lt_or_gt_of_ne (show f (y j) ≠ 0 from fun h0 => by
          rw [h0, zero_mul] at hneg_prod; exact lt_irrefl 0 hneg_prod) with hj_neg | hj_pos
      · have hj1_pos : 0 < f (y (j + 1)) :=
          (mul_neg_iff.mp hneg_prod).elim
            (fun ⟨hp, _⟩ => absurd (hp.trans hj_neg) (lt_irrefl 0)) (fun ⟨_, hp⟩ => hp)
        obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Ioo hlt.le hf_cont.continuousOn ⟨hj_neg, hj1_pos⟩
        exact ⟨r, hr_mem, hr0⟩
      · have hj1_neg : f (y (j + 1)) < 0 :=
          (mul_neg_iff.mp hneg_prod).elim
            (fun ⟨_, hn⟩ => hn) (fun ⟨hn, _⟩ => absurd (hj_pos.trans hn) (lt_irrefl 0))
        obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Ioo' hlt.le hf_cont.continuousOn ⟨hj1_neg, hj_pos⟩
        exact ⟨r, hr_mem, hr0⟩
    let z : ℕ → ℝ := fun j => if hj : j < d then Classical.choose (hroots_in j hj) else 0
    have hz_mem : ∀ j (hj : j < d), z j ∈ Set.Ioo (y j) (y (j + 1)) := fun j hj => by
      dsimp [z]; rw [dif_pos hj]; exact (Classical.choose_spec (hroots_in j hj)).1
    have hz0 : ∀ j (hj : j < d), f (z j) = 0 := fun j hj => by
      dsimp [z]; rw [dif_pos hj]; exact (Classical.choose_spec (hroots_in j hj)).2
    have hz_strict : StrictMonoOn z (Finset.range d : Set ℕ) := by
      intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      have h1 : z i < y (i + 1) := (hz_mem i hi).2
      have h2 : y (i + 1) ≤ y j := hy_strict.monotoneOn
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) (by omega)
      have h3 : y j < z j := (hz_mem j hj).1
      linarith
    have hsub_z : ((Finset.range d).image z : Set ℝ) ⊆ {x : ℝ | (slicePoly Q α θ h).eval x = 0} := by
      intro _ hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact hz0 i (Finset.mem_range.mp hi)
    calc d = (Finset.range d).card := (Finset.card_range d).symm
      _ = ((Finset.range d).image z).card := (Finset.card_image_of_injOn hz_strict.injOn).symm
      _ = ((Finset.range d).image z : Set ℝ).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ ({x : ℝ | (slicePoly Q α θ h).eval x = 0}).ncard := Set.ncard_le_ncard hsub_z hfin

lemma ncard_zeros_le_ncard_deriv_zeros_add_one (p : ℝ[X]) (hp : p ≠ 0) (hpd : p.derivative ≠ 0) :
    ({x : ℝ | p.eval x = 0}).ncard ≤ ({x : ℝ | p.derivative.eval x = 0}).ncard + 1 := by
  have hfin : {x : ℝ | p.eval x = 0}.Finite := by
    refine (p.roots.toFinset.finite_toSet).subset fun x hx => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hx
  have hfin_d : {x : ℝ | p.derivative.eval x = 0}.Finite := by
    refine (p.derivative.roots.toFinset.finite_toSet).subset fun x hx => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpd]
    exact hx
  by_cases hle1 : hfin.toFinset.card ≤ 1
  · have hnc : ({x : ℝ | p.eval x = 0}).ncard = hfin.toFinset.card := by
      rw [← Set.ncard_coe_finset hfin.toFinset, Set.Finite.coe_toFinset hfin]
    omega
  · have hge2 : 2 ≤ hfin.toFinset.card := by omega
    let T := hfin.toFinset
    let e := T.orderEmbOfFin rfl
    have hrolle : ∀ i : Fin (T.card - 1),
        ∃ c ∈ Set.Ioo (e ⟨i.1, by omega⟩) (e ⟨i.1 + 1, by omega⟩), p.derivative.eval c = 0 := by
      intro i
      have hlt : e ⟨i.1, by omega⟩ < e ⟨i.1 + 1, by omega⟩ :=
        e.strictMono (by rw [Fin.lt_def]; dsimp only; omega)
      have hx1 : p.eval (e ⟨i.1, by omega⟩) = 0 :=
        hfin.mem_toFinset.mp (Finset.orderEmbOfFin_mem T rfl _)
      have hx2 : p.eval (e ⟨i.1 + 1, by omega⟩) = 0 :=
        hfin.mem_toFinset.mp (Finset.orderEmbOfFin_mem T rfl _)
      obtain ⟨c, hc_mem, hcd⟩ := exists_deriv_eq_zero hlt p.continuous.continuousOn (hx1.trans hx2.symm)
      refine ⟨c, hc_mem, ?_⟩
      rwa [← (p.hasDerivAt c).deriv]
    choose c hc_mem hc0 using hrolle
    have hc_strict : StrictMono c := by
      intro i j hij
      have h1 : c i < e ⟨i.1 + 1, by omega⟩ := (hc_mem i).2
      have h2 : e ⟨i.1 + 1, by omega⟩ ≤ e ⟨j.1, by omega⟩ :=
        e.monotone (by rw [Fin.le_def]; exact hij)
      have h3 : e ⟨j.1, by omega⟩ < c j := (hc_mem j).1
      linarith
    have hsub : (Finset.univ.image c : Set ℝ) ⊆ {x : ℝ | p.derivative.eval x = 0} := by
      rintro _ hmem
      rw [Finset.mem_coe, Finset.mem_image] at hmem
      obtain ⟨i, _, rfl⟩ := hmem
      exact hc0 i
    have hcard_le : T.card - 1 ≤ ({x : ℝ | p.derivative.eval x = 0}).ncard := by
      calc T.card - 1 = (Finset.univ : Finset (Fin (T.card - 1))).card := (Fintype.card_fin _).symm
        _ = (Finset.univ.image c).card := (Finset.card_image_of_injective _ hc_strict.injective).symm
        _ = ((Finset.univ.image c : Set ℝ)).ncard := (Set.ncard_coe_finset _).symm
        _ ≤ ({x : ℝ | p.derivative.eval x = 0}).ncard := Set.ncard_le_ncard hsub hfin_d
    have hnc : ({x : ℝ | p.eval x = 0}).ncard = T.card := by
      rw [← Set.ncard_coe_finset T, Set.Finite.coe_toFinset hfin]
    omega

lemma slicePoly_ncard_iterated_deriv_le {n k : ℕ} (hk : k < n) {G : ℂ[X]} (hG : G.Monic)
    (hdG : G.natDegree = n) {θ h : ℝ} (hsin : Real.sin ((n : ℝ) * θ) ≠ 0) :
    let P : ℂ[X] := Polynomial.C (n.descFactorial k : ℂ)⁻¹ * Polynomial.derivative^[k] G
    ((n - k : ℕ) : ℝ) - ({x : ℝ | (slicePoly P ((k : ℝ) * θ) θ h).eval x = 0}).ncard ≤
      (n : ℝ) - ({x : ℝ | (slicePoly G 0 θ h).eval x = 0}).ncard := by
  intro P
  have htop_j : ∀ j ≤ k, (Polynomial.derivative^[j] (slicePoly G 0 θ h)) ≠ 0 := by
    intro j hj h0
    have hc : (Polynomial.derivative^[j] (slicePoly G 0 θ h)).coeff (n - j) =
        ((n.descFactorial j : ℕ) : ℝ) * Real.sin ((n : ℝ) * θ) := by
      rw [coeff_iterate_derivative, Nat.sub_add_cancel (by omega : j ≤ n),
        (slicePoly_natDegree_le_and_coeff hG hdG 0 θ h).2, zero_add, nsmul_eq_mul]
    rw [h0, coeff_zero] at hc
    have hdf : (n.descFactorial j : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
    rcases mul_eq_zero.mp hc.symm with h1 | h2
    · exact hdf h1
    · exact hsin h2
  have hrolle_ind : ∀ j ≤ k,
      ({x : ℝ | (slicePoly G 0 θ h).eval x = 0}).ncard ≤
        ({x : ℝ | (Polynomial.derivative^[j] (slicePoly G 0 θ h)).eval x = 0}).ncard + j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (Nat.le_of_succ_le hj)
      have h2 := ncard_zeros_le_ncard_deriv_zeros_add_one (Polynomial.derivative^[j] (slicePoly G 0 θ h))
        (htop_j j (Nat.le_of_succ_le hj))
        (by simpa [Function.iterate_succ_apply'] using htop_j (j + 1) hj)
      have h2' : ({x : ℝ | (Polynomial.derivative^[j] (slicePoly G 0 θ h)).eval x = 0}).ncard ≤
          ({x : ℝ | (Polynomial.derivative^[j + 1] (slicePoly G 0 θ h)).eval x = 0}).ncard + 1 := by
        simpa only [← Function.iterate_succ_apply'] using h2
      omega
  have hk_bd := hrolle_ind k le_rfl
  have heq_roots : {x : ℝ | (Polynomial.derivative^[k] (slicePoly G 0 θ h)).eval x = 0} =
      {x : ℝ | (slicePoly P ((k : ℝ) * θ) θ h).eval x = 0} := by
    ext x
    have hs : (Polynomial.derivative^[k] (slicePoly G 0 θ h)).eval x =
        (n.descFactorial k : ℝ) * (slicePoly P ((k : ℝ) * θ) θ h).eval x := by
      rw [slicePoly_iterated_deriv_eq hk.le G θ h, Polynomial.eval_mul, Polynomial.eval_C]
    have hdf : (n.descFactorial k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hk.le).ne'
    simp [Set.mem_setOf_eq, hs, hdf]
  rw [heq_roots] at hk_bd
  have hnc_R : (({x : ℝ | (slicePoly G 0 θ h).eval x = 0}).ncard : ℝ) ≤
      (({x : ℝ | (slicePoly P ((k : ℝ) * θ) θ h).eval x = 0}).ncard : ℝ) + (k : ℝ) := by
    exact_mod_cast hk_bd
  have hnkR : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by exact_mod_cast Nat.cast_sub hk.le
  linarith

lemma measurableSet_badAngles (d : ℕ) (_hd : 1 ≤ d) (α : ℝ) :
    MeasurableSet {θ ∈ Set.Ioo (0 : ℝ) Real.pi | Real.sin (α + (d : ℝ) * θ) = 0} := by
  have hcl : IsClosed {θ : ℝ | Real.sin (α + (d : ℝ) * θ) = 0} :=
    isClosed_singleton.preimage (by fun_prop)
  exact measurableSet_Ioo.inter hcl.measurableSet

lemma badAngles_volume_zero (d : ℕ) (hd : 1 ≤ d) (α : ℝ) :
    volume {θ ∈ Set.Ioo (0 : ℝ) Real.pi | Real.sin (α + (d : ℝ) * θ) = 0} = 0 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let Z : ℝ → ℂ := fun θ => Complex.exp (((2 * (α + (d : ℝ) * θ) : ℝ) : ℂ) * Complex.I) - 1
  have hfin : {θ ∈ Set.Ioo (0 : ℝ) Real.pi | Real.sin (α + (d : ℝ) * θ) = 0}.Finite := by
    let f : ℤ → ℝ := fun k => ((k : ℝ) * Real.pi - α) / (d : ℝ)
    have hsub : {θ ∈ Set.Ioo (0 : ℝ) Real.pi | Real.sin (α + (d : ℝ) * θ) = 0} ⊆
        f '' (Finset.Icc ⌊α / Real.pi⌋ ⌈(α + (d : ℝ) * Real.pi) / Real.pi⌉ : Set ℤ) := by
      intro θ ⟨hθ, hsin⟩
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
      have hk_lo : ⌊α / Real.pi⌋ ≤ k := by
        have h1 : α / Real.pi < (k : ℝ) := (div_lt_iff₀ Real.pi_pos).mpr (by
          have := hθ.1
          have : (0 : ℝ) < (d : ℝ) * θ := by positivity
          linarith)
        have hfl : (⌊α / Real.pi⌋ : ℝ) ≤ α / Real.pi := Int.floor_le _
        exact_mod_cast (hfl.trans_lt h1).le
      have hk_hi : k ≤ ⌈(α + (d : ℝ) * Real.pi) / Real.pi⌉ := by
        have h1 : (k : ℝ) < (α + (d : ℝ) * Real.pi) / Real.pi := (lt_div_iff₀ Real.pi_pos).mpr (by
          have := hθ.2
          have : (d : ℝ) * θ < (d : ℝ) * Real.pi := by gcongr
          linarith)
        have hce : (k : ℝ) ≤ (⌈(α + (d : ℝ) * Real.pi) / Real.pi⌉ : ℝ) :=
          h1.le.trans (Int.le_ceil _)
        exact_mod_cast hce
      refine ⟨k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩), ?_⟩
      dsimp [f]
      field_simp [hd_ne]
      linarith
    exact ((Finset.Icc _ _).finite_toSet.image f).subset hsub
  exact hfin.measure_zero volume

lemma slice_integrable_and_rolle_le {n k : ℕ} (hk : k < n) (hk1 : 1 ≤ n - k) {G : ℂ[X]}
    (hG : G.Monic) (hdG : G.natDegree = n) :
    let P : ℂ[X] := Polynomial.C (n.descFactorial k : ℂ)⁻¹ * Polynomial.derivative^[k] G
    (∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      Integrable (fun h : ℝ => ((n - k : ℕ) : ℝ) -
        (({x : ℝ | (slicePoly P ((k : ℝ) * θ) θ h).eval x = 0}).ncard : ℝ))) ∧
    IntegrableOn (fun θ : ℝ => ∫ h : ℝ, ((n - k : ℕ) : ℝ) -
        (({x : ℝ | (slicePoly P ((k : ℝ) * θ) θ h).eval x = 0}).ncard : ℝ))
      (Set.Ioo (0 : ℝ) Real.pi) ∧
    (∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n - k : ℕ) : ℝ) -
        (({x : ℝ | (slicePoly P ((k : ℝ) * θ) θ h).eval x = 0}).ncard : ℝ)) ≤
      ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (slicePoly G 0 θ h).eval x = 0}).ncard : ℝ)) := by
  intro P
  have hm_eq : P.Monic ∧ P.natDegree = n - k := by
    have hdf : (n.descFactorial k : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hk.le).ne'
    have htop : (Polynomial.derivative^[k] G).coeff (n - k) = (n.descFactorial k : ℂ) := by
      rw [coeff_iterate_derivative, Nat.sub_add_cancel hk.le, ← hdG, hG.coeff_natDegree, nsmul_eq_mul, mul_one]
    have hdeg : P.natDegree = n - k := by
      dsimp [P]; rw [natDegree_C_mul (inv_ne_zero hdf)]
      exact natDegree_eq_of_le_of_coeff_ne_zero (by simpa [hdG] using natDegree_iterate_derivative G k)
        (by rw [htop]; exact hdf)
    have hmon : P.Monic := by
      change P.leadingCoeff = 1
      rw [← coeff_natDegree, hdeg]
      dsimp [P]; rw [coeff_C_mul, htop, inv_mul_cancel₀ hdf]
    exact ⟨hmon, hdeg⟩
  obtain ⟨hP_mon, hP_deg⟩ := hm_eq
  let H₀ : ℝ := 1 + 2 * (∑ r ∈ Finset.range n, ‖G.coeff r‖) / Real.sin (Real.pi / (2 * (n : ℝ)))
  let Hₖ : ℝ := 1 + 2 * (∑ r ∈ Finset.range (n - k), ‖P.coeff r‖) / Real.sin (Real.pi / (2 * ((n - k : ℕ) : ℝ)))
  let Bad := {θ ∈ Set.Ioo (0 : ℝ) Real.pi | Real.sin ((n : ℝ) * θ) = 0}
  have hBad_null : volume Bad = 0 := by
    simpa [Bad] using badAngles_volume_zero n (by omega) 0
  have hGood_ae : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      θ ∈ Set.Ioo (0 : ℝ) Real.pi ∧ Real.sin ((n : ℝ) * θ) ≠ 0 := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [compl_mem_ae_iff.mpr hBad_null] with θ hθ hIoo
    refine ⟨hIoo, fun h0 => hθ ⟨hIoo, ?_⟩⟩
    simpa using h0
  let fg : ℝ × ℝ → ℝ := fun p =>
    (({x : ℝ | (slicePoly G 0 p.1 p.2).eval x = 0}).ncard : ℝ)
  let fp : ℝ × ℝ → ℝ := fun p =>
    (({x : ℝ | (slicePoly P ((k : ℝ) * p.1) p.1 p.2).eval x = 0}).ncard : ℝ)
  have hInt_slice : ∀ (Q : ℂ[X]) (d : ℕ) (hd1 : 1 ≤ d) (hQ : Q.Monic) (hdQ : Q.natDegree = d)
      (α : ℝ → ℝ) (hα_cont : Continuous α)
      (Hstar : ℝ) (hHstar : Hstar = 1 + 2 * (∑ r ∈ Finset.range d, ‖Q.coeff r‖) / Real.sin (Real.pi / (2 * (d : ℝ))))
      (hgood : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi \ Bad, Real.sin (α θ + (d : ℝ) * θ) ≠ 0),
      (∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi \ Bad,
        Integrable (fun h : ℝ => (d : ℝ) - (({x : ℝ | (slicePoly Q (α θ) θ h).eval x = 0}).ncard : ℝ))) ∧
      IntegrableOn (fun θ : ℝ => ∫ h : ℝ, (d : ℝ) -
        (({x : ℝ | (slicePoly Q (α θ) θ h).eval x = 0}).ncard : ℝ)) (Set.Ioo (0 : ℝ) Real.pi) := by
    intro Q d hd1 hQ hdQ α hα_cont Hstar hHstar hgood
    let Good := Set.Ioo (0 : ℝ) Real.pi \ Bad
    have hGood_meas : MeasurableSet Good :=
      measurableSet_Ioo.diff (by simpa [Bad] using measurableSet_badAngles n (by omega) 0)
    have hF_cont : Continuous (fun q : (ℝ × ℝ) × ℝ => (slicePoly Q (α q.1.1) q.1.1 q.1.2).eval q.2) := by
      have hev : (fun q : (ℝ × ℝ) × ℝ => (slicePoly Q (α q.1.1) q.1.1 q.1.2).eval q.2) =
          fun q => (Complex.exp ((α q.1.1 : ℂ) * Complex.I) *
            Q.eval (Complex.exp ((q.1.1 : ℂ) * Complex.I) * ((q.2 : ℂ) + (q.1.2 : ℂ) * Complex.I))).im := by
        ext q; exact slicePoly_eval Q (α q.1.1) q.1.1 q.1.2 q.2
      rw [hev]
      exact Complex.continuous_im.comp ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (hα_cont.comp continuous_fst.fst)).mul continuous_const)).mul
        (Q.continuous.comp ((Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp continuous_fst.fst).mul continuous_const)).mul
          ((Complex.continuous_ofReal.comp continuous_snd).add
            ((Complex.continuous_ofReal.comp continuous_fst.snd).mul continuous_const)))))
    have hfin_G : ∀ p ∈ Good ×ˢ (Set.univ : Set ℝ),
        {x : ℝ | (slicePoly Q (α p.1) p.1 p.2).eval x = 0}.Finite ∧
        ({x : ℝ | (slicePoly Q (α p.1) p.1 p.2).eval x = 0}).ncard ≤ d := by
      rintro ⟨θ, h⟩ ⟨hθ, _⟩
      exact ⟨(slicePoly_ncard_le hQ hdQ (hgood θ hθ)).2.1, (slicePoly_ncard_le hQ hdQ (hgood θ hθ)).2.2⟩
    have hjoint_meas : ∀ j ≤ d,
        MeasurableSet ((Good ×ˢ (Set.univ : Set ℝ)) ∩
          {p : ℝ × ℝ | ({x : ℝ | (slicePoly Q (α p.1) p.1 p.2).eval x = 0}).ncard = j}) :=
      aestronglyMeasurable_ncard_eq_zero _ hF_cont (Good ×ˢ Set.univ)
        (hGood_meas.prod MeasurableSet.univ) d hfin_G
    have hjoint_aem : AEStronglyMeasurable
        (fun p : ℝ × ℝ => (d : ℝ) - (({x : ℝ | (slicePoly Q (α p.1) p.1 p.2).eval x = 0}).ncard : ℝ))
        ((volume.restrict Good).prod volume) := by
      let S : Set (ℝ × ℝ) := Good ×ˢ (Set.univ : Set ℝ)
      let g : ℝ × ℝ → ℝ := fun p =>
        if p ∈ S then (d : ℝ) - ∑ j ∈ Finset.range (d + 1),
          (if p ∈ S ∩ {q | ({x : ℝ | (slicePoly Q (α q.1) q.1 q.2).eval x = 0}).ncard = j}
           then (j : ℝ) else 0) else 0
      have hg_meas : Measurable g := by
        refine Measurable.ite (hGood_meas.prod MeasurableSet.univ) ?_ measurable_const
        refine measurable_const.sub (Finset.measurable_sum _ fun j hj => ?_)
        exact Measurable.ite (hjoint_meas j (by have := Finset.mem_range.mp hj; omega))
          measurable_const measurable_const
      refine hg_meas.aestronglyMeasurable.congr ?_
      rw [Measure.restrict_prod_eq_prod_univ]
      rw [Filter.EventuallyEq, ae_restrict_iff' (hGood_meas.prod MeasurableSet.univ)]
      refine Filter.Eventually.of_forall fun p hp => ?_
      dsimp only [g]
      rw [if_pos hp]
      have hcard_le := (hfin_G p hp).2
      have hsum : ∑ j ∈ Finset.range (d + 1),
          (if p ∈ S ∩ {q | ({x : ℝ | (slicePoly Q (α q.1) q.1 q.2).eval x = 0}).ncard = j}
           then (j : ℝ) else 0) =
          (({x : ℝ | (slicePoly Q (α p.1) p.1 p.2).eval x = 0}).ncard : ℝ) := by
        rw [Finset.sum_eq_single ({x : ℝ | (slicePoly Q (α p.1) p.1 p.2).eval x = 0}).ncard]
        · rw [if_pos ⟨hp, rfl⟩]
        · intro j _ hjne; rw [if_neg (fun hm => hjne hm.2.symm)]
        · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hcard_le)) hmem
      rw [hsum]
    have hHstar_pos : 0 ≤ Hstar := by
      rw [hHstar]
      have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hpi_lt : Real.pi / (2 * (d : ℝ)) < Real.pi :=
        div_lt_self Real.pi_pos (by linarith)
      have hsp := Real.sin_pos_of_pos_of_lt_pi (by positivity) hpi_lt
      have : 0 ≤ 2 * (∑ r ∈ Finset.range d, ‖Q.coeff r‖) / Real.sin (Real.pi / (2 * (d : ℝ))) :=
        div_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => norm_nonneg _)) hsp.le
      linarith
    have hsupp : ∀ θ ∈ Good, ∀ h : ℝ, Hstar ≤ |h| →
        (d : ℝ) - (({x : ℝ | (slicePoly Q (α θ) θ h).eval x = 0}).ncard : ℝ) = 0 := by
      intro θ hθ h hh
      have hnc := slicePoly_ncard_eq_deg_of_abs_ge Q hd1 hQ hdQ (α θ) θ (hgood θ hθ) h (hHstar ▸ hh)
      rw [hnc, sub_self]
    have hnn_pt : ∀ θ ∈ Good, ∀ h : ℝ,
        0 ≤ (d : ℝ) - (({x : ℝ | (slicePoly Q (α θ) θ h).eval x = 0}).ncard : ℝ) ∧
        (d : ℝ) - (({x : ℝ | (slicePoly Q (α θ) θ h).eval x = 0}).ncard : ℝ) ≤ (d : ℝ) := by
      intro θ hθ h
      have hle := (slicePoly_ncard_le hQ hdQ (h := h) (hgood θ hθ)).2.2
      have hleR : (({x : ℝ | (slicePoly Q (α θ) θ h).eval x = 0}).ncard : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast hle
      exact ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) ({x : ℝ | (slicePoly Q (α θ) θ h).eval x = 0}).ncard]⟩
    have hjoint_int : Integrable
        (fun p : ℝ × ℝ => (d : ℝ) - (({x : ℝ | (slicePoly Q (α p.1) p.1 p.2).eval x = 0}).ncard : ℝ))
        ((volume.restrict Good).prod volume) := by
      have hdom : Integrable
          ((Set.univ ×ˢ Set.Icc (-Hstar) Hstar).indicator (fun _ : ℝ × ℝ => (d : ℝ)))
          ((volume.restrict Good).prod volume) := by
        have hmeas_p : (((volume.restrict Good).prod volume) (Set.univ ×ˢ Set.Icc (-Hstar) Hstar)) < ⊤ := by
          rw [Measure.prod_prod, Measure.restrict_apply_univ]
          exact ENNReal.mul_lt_top ((measure_mono Set.sdiff_subset).trans_lt measure_Ioo_lt_top)
            measure_Icc_lt_top
        exact (integrableOn_const (C := (d : ℝ)) (hs := hmeas_p.ne)).integrable_indicator
          (MeasurableSet.univ.prod measurableSet_Icc)
      refine hdom.mono hjoint_aem ?_
      rw [Measure.restrict_prod_eq_prod_univ, ae_restrict_iff' (hGood_meas.prod MeasurableSet.univ)]
      refine Filter.Eventually.of_forall fun p hp => ?_
      by_cases hh : p.2 ∈ Set.Icc (-Hstar) Hstar
      · rw [Set.indicator_of_mem (show p ∈ Set.univ ×ˢ Set.Icc (-Hstar) Hstar from ⟨Set.mem_univ p.1, hh⟩)]
        have hpt := hnn_pt p.1 hp.1 p.2
        rw [Real.norm_of_nonneg hpt.1, Real.norm_of_nonneg (Nat.cast_nonneg d)]
        exact hpt.2
      · rw [Set.indicator_of_notMem (fun hm => hh hm.2)]
        have hgt : Hstar ≤ |p.2| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hh
          rcases hh with hlt | hgt
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; exact hgt.le
        rw [hsupp p.1 hp.1 p.2 hgt, norm_zero]
    have hslice_int : ∀ θ ∈ Good,
        Integrable (fun h : ℝ => (d : ℝ) - (({x : ℝ | (slicePoly Q (α θ) θ h).eval x = 0}).ncard : ℝ)) := by
      intro θ hθ
      have hsec_meas : Measurable (fun h : ℝ => (d : ℝ) -
          (({x : ℝ | (slicePoly Q (α θ) θ h).eval x = 0}).ncard : ℝ)) := by
        have hFθ : Continuous (fun p : ℝ × ℝ => (slicePoly Q (α θ) θ p.1).eval p.2) := by
          have hev : (fun p : ℝ × ℝ => (slicePoly Q (α θ) θ p.1).eval p.2) =
              fun p => (Complex.exp ((α θ : ℂ) * Complex.I) *
                Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((p.2 : ℂ) + (p.1 : ℂ) * Complex.I))).im := by
            ext p; exact slicePoly_eval Q (α θ) θ p.1 p.2
          rw [hev]; fun_prop
        have hm_j : ∀ j ≤ d,
            MeasurableSet (Set.univ ∩ {h : ℝ | ({x : ℝ | (slicePoly Q (α θ) θ h).eval x = 0}).ncard = j}) :=
          aestronglyMeasurable_ncard_eq_zero _ hFθ Set.univ MeasurableSet.univ d fun h _ =>
            ⟨(slicePoly_ncard_le hQ hdQ (hgood θ hθ)).2.1, (slicePoly_ncard_le hQ hdQ (hgood θ hθ)).2.2⟩
        let g : ℝ → ℝ := fun h => (d : ℝ) - ∑ j ∈ Finset.range (d + 1),
          (if ({x : ℝ | (slicePoly Q (α θ) θ h).eval x = 0}).ncard = j then (j : ℝ) else 0)
        have hg_meas : Measurable g := by
          refine measurable_const.sub (Finset.measurable_sum _ fun j hj => ?_)
          have hm0 := hm_j j (by have := Finset.mem_range.mp hj; omega)
          rw [Set.univ_inter] at hm0
          exact Measurable.ite hm0 measurable_const measurable_const
        have hg_eq : g = fun h : ℝ => (d : ℝ) -
            (({x : ℝ | (slicePoly Q (α θ) θ h).eval x = 0}).ncard : ℝ) := by
          ext h
          dsimp only [g]
          have hle := (slicePoly_ncard_le hQ hdQ (h := h) (hgood θ hθ)).2.2
          rw [Finset.sum_eq_single ({x : ℝ | (slicePoly Q (α θ) θ h).eval x = 0}).ncard]
          · rw [if_pos rfl]
          · intro j _ hjne; rw [if_neg hjne.symm]
          · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hmem
        rwa [← hg_eq]
      have hdom_h : Integrable ((Set.Icc (-Hstar) Hstar).indicator (fun _ : ℝ => (d : ℝ))) volume :=
        (integrableOn_const (C := (d : ℝ)) (hs := measure_Icc_lt_top.ne)).integrable_indicator
          measurableSet_Icc
      refine hdom_h.mono hsec_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun h => ?_)
      by_cases hh : h ∈ Set.Icc (-Hstar) Hstar
      · rw [Set.indicator_of_mem hh]
        have hpt := hnn_pt θ hθ h
        rw [Real.norm_of_nonneg hpt.1, Real.norm_of_nonneg (Nat.cast_nonneg d)]
        exact hpt.2
      · rw [Set.indicator_of_notMem hh]
        have hgt : Hstar ≤ |h| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hh
          rcases hh with hlt | hgt
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; exact hgt.le
        rw [hsupp θ hθ h hgt, norm_zero]
    have houter_good : Integrable (fun θ : ℝ => ∫ h : ℝ, (d : ℝ) -
        (({x : ℝ | (slicePoly Q (α θ) θ h).eval x = 0}).ncard : ℝ)) (volume.restrict Good) :=
      hjoint_int.integral_prod_left
    have hcongr_set : (Good : Set ℝ) =ᵐ[volume] Set.Ioo (0 : ℝ) Real.pi := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨by simp [Good], ?_⟩
      refine measure_mono_null (fun θ hθ => ?_) hBad_null
      exact Classical.byContradiction fun hnB => hθ.2 ⟨hθ.1, hnB⟩
    exact ⟨hslice_int, (integrableOn_congr_set_ae hcongr_set).mp houter_good⟩
  obtain ⟨hP_slice, hP_outer⟩ := hInt_slice P (n - k) hk1 hP_mon hP_deg (fun θ => (k : ℝ) * θ)
    (continuous_const.mul continuous_id) Hₖ rfl (fun θ hθ => by
      have heq : (k : ℝ) * θ + ((n - k : ℕ) : ℝ) * θ = (n : ℝ) * θ := by
        have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by exact_mod_cast Nat.cast_sub hk.le
        rw [hnk]; ring
      rw [heq]
      exact fun h0 => hθ.2 ⟨hθ.1, by simpa using h0⟩)
  obtain ⟨hG_slice, hG_outer⟩ := hInt_slice G n (by omega) hG hdG (fun _ => 0) continuous_const
    H₀ rfl (fun θ hθ => by
      rw [zero_add]
      exact fun h0 => hθ.2 ⟨hθ.1, by simpa using h0⟩)
  refine ⟨?_, hP_outer, ?_⟩
  · filter_upwards [hGood_ae] with θ hθ
    exact hP_slice θ ⟨hθ.1, fun hb => hθ.2 (by simpa using hb.2)⟩
  · refine setIntegral_mono_ae_restrict hP_outer hG_outer ?_
    filter_upwards [hGood_ae] with θ hθ
    have hθG : θ ∈ Set.Ioo (0 : ℝ) Real.pi \ Bad := ⟨hθ.1, fun hb => hθ.2 (by simpa using hb.2)⟩
    refine integral_mono (hP_slice θ hθG) (hG_slice θ hθG) fun h => ?_
    exact slicePoly_ncard_iterated_deriv_le hk hG hdG hθ.2

end SliceDeficitAndRolle

section H3ExtraHelpers

lemma badAngles_Ioo_volume_zero (a b : ℝ) (d : ℕ) (hd : 1 ≤ d) (α : ℝ) :
    volume {θ ∈ Set.Ioo a b | Real.sin (α + (d : ℝ) * θ) = 0} = 0 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let f : ℤ → ℝ := fun m => ((m : ℝ) * Real.pi - α) / (d : ℝ)
  have hsub : {θ ∈ Set.Ioo a b | Real.sin (α + (d : ℝ) * θ) = 0} ⊆
      f '' (Finset.Icc ⌊(α + (d : ℝ) * a) / Real.pi⌋ ⌈(α + (d : ℝ) * b) / Real.pi⌉ : Set ℤ) := by
    intro θ ⟨hθ, hsin⟩
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
    have hm_lo : ⌊(α + (d : ℝ) * a) / Real.pi⌋ ≤ m := by
      have h1 : (α + (d : ℝ) * a) / Real.pi < (m : ℝ) :=
        (div_lt_iff₀ Real.pi_pos).mpr (by nlinarith [hθ.1, hd_pos])
      exact_mod_cast (Int.floor_le ((α + (d : ℝ) * a) / Real.pi)).trans_lt h1 |>.le
    have hm_hi : m ≤ ⌈(α + (d : ℝ) * b) / Real.pi⌉ := by
      have h1 : (m : ℝ) < (α + (d : ℝ) * b) / Real.pi :=
        (lt_div_iff₀ Real.pi_pos).mpr (by nlinarith [hθ.2, hd_pos])
      exact_mod_cast h1.le.trans (Int.le_ceil _)
    refine ⟨m, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩), ?_⟩
    dsimp [f]
    field_simp [hd_ne]
    linarith
  exact ((Finset.Icc _ _).finite_toSet.image f).subset hsub |>.measure_zero volume

lemma arctan_sub_log_pos {u : ℝ} (hu : 0 < u) :
    0 < 2 * u * Real.arctan u - Real.log (1 + u ^ 2) := by
  let g : ℝ → ℝ := fun t => 2 * t * Real.arctan t - Real.log (1 + t ^ 2)
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ t : ℝ, HasDerivAt g (2 * Real.arctan t) t := by
    intro t
    have h1t : 1 + t ^ 2 ≠ 0 := by positivity
    have h_mul := ((hasDerivAt_id t).const_mul 2).mul (Real.hasDerivAt_arctan t)
    have h_log := ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).pow 2)).log h1t
    exact (h_mul.sub h_log).congr_deriv (by
      dsimp
      simp only [Pi.add_apply, Pi.pow_apply, id_eq, Function.comp_apply, Nat.cast_ofNat,
        pow_one, mul_one, zero_add]
      field_simp [h1t]
      ring)
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
  have hg_pos_d : ∀ t ∈ interior (Set.Ici (0 : ℝ)), 0 < deriv g t := by
    intro t ht
    rw [interior_Ici] at ht
    rw [(hderiv t).deriv]
    have h0 : Real.arctan 0 < Real.arctan t := Real.arctan_strictMono ht
    rw [Real.arctan_zero] at h0
    linarith
  have hstrict : StrictMonoOn g (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hg_cont hg_pos_d
  have hlt := hstrict (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu.le) hu
  rwa [hg0] at hlt

end H3ExtraHelpers

section RayRolleAndTelescoping

lemma ncard_zeros_lt_le_deriv_add_one (p : ℝ[X]) (hp : p ≠ 0) (hpd : p.derivative ≠ 0) (s : ℝ) :
    ({x : ℝ | x < -s ∧ p.eval x = 0}).ncard ≤
      ({x : ℝ | x < -s ∧ p.derivative.eval x = 0}).ncard + 1 := by
  have hfin : {x : ℝ | x < -s ∧ p.eval x = 0}.Finite := by
    refine (p.roots.toFinset.finite_toSet).subset fun x hx => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hx.2
  have hfin_d : {x : ℝ | x < -s ∧ p.derivative.eval x = 0}.Finite := by
    refine (p.derivative.roots.toFinset.finite_toSet).subset fun x hx => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpd]
    exact hx.2
  by_cases hle1 : hfin.toFinset.card ≤ 1
  · have hnc : ({x : ℝ | x < -s ∧ p.eval x = 0}).ncard = hfin.toFinset.card := by
      rw [← Set.ncard_coe_finset hfin.toFinset, Set.Finite.coe_toFinset hfin]
    omega
  · let T := hfin.toFinset
    let e := T.orderEmbOfFin rfl
    have hrolle : ∀ i : Fin (T.card - 1),
        ∃ c ∈ Set.Ioo (e ⟨i.1, by omega⟩) (e ⟨i.1 + 1, by omega⟩), p.derivative.eval c = 0 := by
      intro i
      have hlt : e ⟨i.1, by omega⟩ < e ⟨i.1 + 1, by omega⟩ :=
        e.strictMono (by rw [Fin.lt_def]; dsimp only; omega)
      have hx1 : p.eval (e ⟨i.1, by omega⟩) = 0 :=
        (hfin.mem_toFinset.mp (Finset.orderEmbOfFin_mem T rfl _)).2
      have hx2 : p.eval (e ⟨i.1 + 1, by omega⟩) = 0 :=
        (hfin.mem_toFinset.mp (Finset.orderEmbOfFin_mem T rfl _)).2
      obtain ⟨c, hc_mem, hcd⟩ := exists_deriv_eq_zero hlt p.continuous.continuousOn (hx1.trans hx2.symm)
      refine ⟨c, hc_mem, ?_⟩
      rwa [← (p.hasDerivAt c).deriv]
    choose c hc_mem hc0 using hrolle
    have hc_strict : StrictMono c := by
      intro i j hij
      have h1 : c i < e ⟨i.1 + 1, by omega⟩ := (hc_mem i).2
      have h2 : e ⟨i.1 + 1, by omega⟩ ≤ e ⟨j.1, by omega⟩ :=
        e.monotone (by rw [Fin.le_def]; exact hij)
      have h3 : e ⟨j.1, by omega⟩ < c j := (hc_mem j).1
      linarith
    have hsub : (Finset.univ.image c : Set ℝ) ⊆ {x : ℝ | x < -s ∧ p.derivative.eval x = 0} := by
      rintro _ hmem
      rw [Finset.mem_coe, Finset.mem_image] at hmem
      obtain ⟨i, _, rfl⟩ := hmem
      have hi_lt : e ⟨i.1 + 1, by omega⟩ < -s :=
        (hfin.mem_toFinset.mp (Finset.orderEmbOfFin_mem T rfl _)).1
      exact ⟨(hc_mem i).2.trans hi_lt, hc0 i⟩
    have hcard_le : T.card - 1 ≤ ({x : ℝ | x < -s ∧ p.derivative.eval x = 0}).ncard := by
      calc T.card - 1 = (Finset.univ : Finset (Fin (T.card - 1))).card := (Fintype.card_fin _).symm
        _ = (Finset.univ.image c).card := (Finset.card_image_of_injective _ hc_strict.injective).symm
        _ = ((Finset.univ.image c : Set ℝ)).ncard := (Set.ncard_coe_finset _).symm
        _ ≤ ({x : ℝ | x < -s ∧ p.derivative.eval x = 0}).ncard := Set.ncard_le_ncard hsub hfin_d
    have hnc : ({x : ℝ | x < -s ∧ p.eval x = 0}).ncard = T.card := by
      rw [← Set.ncard_coe_finset T, Set.Finite.coe_toFinset hfin]
    omega

lemma ncard_zeros_gt_le_deriv_add_one (p : ℝ[X]) (hp : p ≠ 0) (hpd : p.derivative ≠ 0) (s : ℝ) :
    ({x : ℝ | s < x ∧ p.eval x = 0}).ncard ≤
      ({x : ℝ | s < x ∧ p.derivative.eval x = 0}).ncard + 1 := by
  have hfin : {x : ℝ | s < x ∧ p.eval x = 0}.Finite := by
    refine (p.roots.toFinset.finite_toSet).subset fun x hx => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hx.2
  have hfin_d : {x : ℝ | s < x ∧ p.derivative.eval x = 0}.Finite := by
    refine (p.derivative.roots.toFinset.finite_toSet).subset fun x hx => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpd]
    exact hx.2
  by_cases hle1 : hfin.toFinset.card ≤ 1
  · have hnc : ({x : ℝ | s < x ∧ p.eval x = 0}).ncard = hfin.toFinset.card := by
      rw [← Set.ncard_coe_finset hfin.toFinset, Set.Finite.coe_toFinset hfin]
    omega
  · let T := hfin.toFinset
    let e := T.orderEmbOfFin rfl
    have hrolle : ∀ i : Fin (T.card - 1),
        ∃ c ∈ Set.Ioo (e ⟨i.1, by omega⟩) (e ⟨i.1 + 1, by omega⟩), p.derivative.eval c = 0 := by
      intro i
      have hlt : e ⟨i.1, by omega⟩ < e ⟨i.1 + 1, by omega⟩ :=
        e.strictMono (by rw [Fin.lt_def]; dsimp only; omega)
      have hx1 : p.eval (e ⟨i.1, by omega⟩) = 0 :=
        (hfin.mem_toFinset.mp (Finset.orderEmbOfFin_mem T rfl _)).2
      have hx2 : p.eval (e ⟨i.1 + 1, by omega⟩) = 0 :=
        (hfin.mem_toFinset.mp (Finset.orderEmbOfFin_mem T rfl _)).2
      obtain ⟨c, hc_mem, hcd⟩ := exists_deriv_eq_zero hlt p.continuous.continuousOn (hx1.trans hx2.symm)
      refine ⟨c, hc_mem, ?_⟩
      rwa [← (p.hasDerivAt c).deriv]
    choose c hc_mem hc0 using hrolle
    have hc_strict : StrictMono c := by
      intro i j hij
      have h1 : c i < e ⟨i.1 + 1, by omega⟩ := (hc_mem i).2
      have h2 : e ⟨i.1 + 1, by omega⟩ ≤ e ⟨j.1, by omega⟩ :=
        e.monotone (by rw [Fin.le_def]; exact hij)
      have h3 : e ⟨j.1, by omega⟩ < c j := (hc_mem j).1
      linarith
    have hsub : (Finset.univ.image c : Set ℝ) ⊆ {x : ℝ | s < x ∧ p.derivative.eval x = 0} := by
      rintro _ hmem
      rw [Finset.mem_coe, Finset.mem_image] at hmem
      obtain ⟨i, _, rfl⟩ := hmem
      have hi_gt : s < e ⟨i.1, by omega⟩ :=
        (hfin.mem_toFinset.mp (Finset.orderEmbOfFin_mem T rfl _)).1
      exact ⟨hi_gt.trans (hc_mem i).1, hc0 i⟩
    have hcard_le : T.card - 1 ≤ ({x : ℝ | s < x ∧ p.derivative.eval x = 0}).ncard := by
      calc T.card - 1 = (Finset.univ : Finset (Fin (T.card - 1))).card := (Fintype.card_fin _).symm
        _ = (Finset.univ.image c).card := (Finset.card_image_of_injective _ hc_strict.injective).symm
        _ = ((Finset.univ.image c : Set ℝ)).ncard := (Set.ncard_coe_finset _).symm
        _ ≤ ({x : ℝ | s < x ∧ p.derivative.eval x = 0}).ncard := Set.ncard_le_ncard hsub hfin_d
    have hnc : ({x : ℝ | s < x ∧ p.eval x = 0}).ncard = T.card := by
      rw [← Set.ncard_coe_finset T, Set.Finite.coe_toFinset hfin]
    omega

private lemma poly_ncard_split (q : ℝ[X]) (hq : q ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    ({x : ℝ | q.eval x = 0}).ncard =
      ({x : ℝ | x < -s ∧ q.eval x = 0}).ncard +
      ({x : ℝ | -s ≤ x ∧ x ≤ s ∧ q.eval x = 0}).ncard +
      ({x : ℝ | s < x ∧ q.eval x = 0}).ncard ∧
    ({x : ℝ | q.eval x = 0}).ncard ≤ q.natDegree := by
  have hfin_all : {x : ℝ | q.eval x = 0}.Finite := by
    refine (q.roots.toFinset.finite_toSet).subset fun x hx => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq]
    exact hx
  have hfin1 : {x : ℝ | x < -s ∧ q.eval x = 0}.Finite := hfin_all.subset fun _ h => h.2
  have hfin2 : {x : ℝ | -s ≤ x ∧ x ≤ s ∧ q.eval x = 0}.Finite := hfin_all.subset fun _ h => h.2.2
  have hfin3 : {x : ℝ | s < x ∧ q.eval x = 0}.Finite := hfin_all.subset fun _ h => h.2
  have hd12 : Disjoint {x : ℝ | x < -s ∧ q.eval x = 0} {x : ℝ | -s ≤ x ∧ x ≤ s ∧ q.eval x = 0} :=
    Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.1, h2.1]
  have hd123 : Disjoint ({x : ℝ | x < -s ∧ q.eval x = 0} ∪ {x : ℝ | -s ≤ x ∧ x ≤ s ∧ q.eval x = 0})
      {x : ℝ | s < x ∧ q.eval x = 0} :=
    Set.disjoint_left.mpr fun x h12 h3 => by
      simp only [Set.mem_union, Set.mem_setOf_eq] at h12 h3
      rcases h12 with h1 | h2
      · linarith [h1.1, h3.1, hs]
      · linarith [h2.2.1, h3.1]
  have hunion : {x : ℝ | q.eval x = 0} =
      ({x : ℝ | x < -s ∧ q.eval x = 0} ∪ {x : ℝ | -s ≤ x ∧ x ≤ s ∧ q.eval x = 0}) ∪
        {x : ℝ | s < x ∧ q.eval x = 0} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_union]
    constructor
    · intro hx
      rcases lt_or_ge x (-s) with hlt | hge
      · exact Or.inl (Or.inl ⟨hlt, hx⟩)
      · rcases le_or_gt x s with hle | hgt
        · exact Or.inl (Or.inr ⟨hge, hle, hx⟩)
        · exact Or.inr ⟨hgt, hx⟩
    · rintro ((h | h) | h)
      · exact h.2
      · exact h.2.2
      · exact h.2
  constructor
  · rw [hunion, Set.ncard_union_eq hd123 (hfin1.union hfin2) hfin3,
      Set.ncard_union_eq hd12 hfin1 hfin2]
  · have hsub : {x : ℝ | q.eval x = 0} ⊆ (q.roots.toFinset : Set ℝ) := fun x hx => by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq]; exact hx
    calc ({x : ℝ | q.eval x = 0}).ncard
        ≤ (q.roots.toFinset : Set ℝ).ncard := Set.ncard_le_ncard hsub q.roots.toFinset.finite_toSet
      _ = q.roots.toFinset.card := Set.ncard_coe_finset _
      _ ≤ q.roots.card := Multiset.toFinset_card_le _
      _ ≤ q.natDegree := Polynomial.card_roots' _

lemma slicePoly_iterated_in_interval_zeros {n k : ℕ} (hk : k < n) {G : ℂ[X]}
    (hG : G.Monic) (hdG : G.natDegree = n) {θ h s : ℝ} (hs : 0 < s)
    (hsin : Real.sin ((n : ℝ) * θ) ≠ 0) :
    let P : ℂ[X] := Polynomial.C (n.descFactorial k : ℂ)⁻¹ * Polynomial.derivative^[k] G
    let P_h : ℝ[X] := slicePoly G 0 θ h
    let Q_h : ℝ[X] := slicePoly P ((k : ℝ) * θ) θ h
    (k + 1 + (n - ({x : ℝ | P_h.eval x = 0}).ncard) ≤
      ({x : ℝ | -s ≤ x ∧ x ≤ s ∧ Q_h.eval x = 0}).ncard) →
    ∀ j < k, 1 + j ≤ ({x : ℝ | -s ≤ x ∧ x ≤ s ∧ (Polynomial.derivative^[j] P_h).eval x = 0}).ncard := by
  intro P P_h Q_h hk_bd j hj
  have hdeg0 : P_h.natDegree ≤ n := (slicePoly_natDegree_le_and_coeff hG hdG 0 θ h).1
  have htop_j : ∀ i ≤ k, (Polynomial.derivative^[i] P_h) ≠ 0 ∧ (Polynomial.derivative^[i] P_h).natDegree ≤ n - i := by
    intro i hi
    have hcoeff : (Polynomial.derivative^[i] P_h).coeff (n - i) =
        (n.descFactorial i : ℝ) * Real.sin ((n : ℝ) * θ) := by
      dsimp [P_h]
      rw [coeff_iterate_derivative, Nat.sub_add_cancel (by omega : i ≤ n),
        (slicePoly_natDegree_le_and_coeff hG hdG 0 θ h).2, zero_add, nsmul_eq_mul]
    have hdf : (n.descFactorial i : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
    have hne : Polynomial.derivative^[i] P_h ≠ 0 := by
      intro h0
      rw [h0, coeff_zero] at hcoeff
      exact hsin ((mul_eq_zero.mp hcoeff.symm).resolve_left hdf)
    have hdeg_le : (Polynomial.derivative^[i] P_h).natDegree ≤ n - i := by
      have h1 := Polynomial.natDegree_iterate_derivative P_h i
      omega
    exact ⟨hne, hdeg_le⟩
  have htot_mono : ∀ i ≤ k,
      (n - i) - ({x : ℝ | (Polynomial.derivative^[i] P_h).eval x = 0}).ncard ≤
        n - ({x : ℝ | P_h.eval x = 0}).ncard := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 := ih (by omega)
      have hlt_step := ncard_zeros_le_ncard_deriv_zeros_add_one (Polynomial.derivative^[i] P_h)
        (htop_j i (by omega)).1 (by simpa [Function.iterate_succ_apply'] using (htop_j (i + 1) hi).1)
      have hlt_step' : ({x : ℝ | (Polynomial.derivative^[i] P_h).eval x = 0}).ncard ≤
          ({x : ℝ | (Polynomial.derivative^[i + 1] P_h).eval x = 0}).ncard + 1 := by
        simpa only [← Function.iterate_succ_apply'] using hlt_step
      omega
  have hstep_rel : ∀ i < k,
      ({x : ℝ | -s ≤ x ∧ x ≤ s ∧ (Polynomial.derivative^[i + 1] P_h).eval x = 0}).ncard +
          ((n - (i + 1)) - ({x : ℝ | (Polynomial.derivative^[i + 1] P_h).eval x = 0}).ncard) ≤
        ({x : ℝ | -s ≤ x ∧ x ≤ s ∧ (Polynomial.derivative^[i] P_h).eval x = 0}).ncard +
          ((n - i) - ({x : ℝ | (Polynomial.derivative^[i] P_h).eval x = 0}).ncard) + 1 := by
    intro i hi
    have hp := (htop_j i (by omega)).1
    have hpd : (Polynomial.derivative^[i] P_h).derivative ≠ 0 := by
      simpa [Function.iterate_succ_apply'] using (htop_j (i + 1) (by omega)).1
    have hsp := poly_ncard_split (Polynomial.derivative^[i] P_h) hp hs.le
    have hsd := poly_ncard_split (Polynomial.derivative^[i] P_h).derivative hpd hs.le
    have hlt := ncard_zeros_lt_le_deriv_add_one (Polynomial.derivative^[i] P_h) hp hpd s
    have hgt := ncard_zeros_gt_le_deriv_add_one (Polynomial.derivative^[i] P_h) hp hpd s
    have hdp := (htop_j i (by omega)).2
    have hdd : (Polynomial.derivative^[i] P_h).derivative.natDegree ≤ n - (i + 1) := by
      simpa [Function.iterate_succ_apply'] using (htop_j (i + 1) (by omega)).2
    have hrew_in : {x : ℝ | -s ≤ x ∧ x ≤ s ∧ (Polynomial.derivative^[i] P_h).derivative.eval x = 0} =
        {x : ℝ | -s ≤ x ∧ x ≤ s ∧ (Polynomial.derivative^[i + 1] P_h).eval x = 0} := by
      ext x; simp [Function.iterate_succ_apply']
    have hrew_lt : {x : ℝ | x < -s ∧ (Polynomial.derivative^[i] P_h).derivative.eval x = 0} =
        {x : ℝ | x < -s ∧ (Polynomial.derivative^[i + 1] P_h).eval x = 0} := by
      ext x; simp [Function.iterate_succ_apply']
    have hrew_gt : {x : ℝ | s < x ∧ (Polynomial.derivative^[i] P_h).derivative.eval x = 0} =
        {x : ℝ | s < x ∧ (Polynomial.derivative^[i + 1] P_h).eval x = 0} := by
      ext x; simp [Function.iterate_succ_apply']
    have hrew_tot : {x : ℝ | (Polynomial.derivative^[i] P_h).derivative.eval x = 0} =
        {x : ℝ | (Polynomial.derivative^[i + 1] P_h).eval x = 0} := by
      ext x; simp [Function.iterate_succ_apply']
    have hin_p : ({x : ℝ | (Polynomial.derivative^[i] P_h).eval x = 0}).ncard ≤ n - i := hsp.2.trans hdp
    have hin_d : ({x : ℝ | (Polynomial.derivative^[i + 1] P_h).eval x = 0}).ncard ≤ n - (i + 1) := by
      rw [← hrew_tot]; exact hsd.2.trans hdd
    rw [hrew_in, hrew_lt, hrew_gt, hrew_tot] at hsd
    rw [hrew_lt] at hlt
    rw [hrew_gt] at hgt
    omega
  have htele : ∀ r ≤ k - j,
      ({x : ℝ | -s ≤ x ∧ x ≤ s ∧ (Polynomial.derivative^[j + r] P_h).eval x = 0}).ncard +
          ((n - (j + r)) - ({x : ℝ | (Polynomial.derivative^[j + r] P_h).eval x = 0}).ncard) ≤
        ({x : ℝ | -s ≤ x ∧ x ≤ s ∧ (Polynomial.derivative^[j] P_h).eval x = 0}).ncard +
          ((n - j) - ({x : ℝ | (Polynomial.derivative^[j] P_h).eval x = 0}).ncard) + r := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have h1 := ih (by omega)
      have h2 := hstep_rel (j + r) (by omega)
      rw [show j + (r + 1) = j + r + 1 by omega]
      omega
  have hfinal := htele (k - j) le_rfl
  rw [show j + (k - j) = k by omega] at hfinal
  have hQ_eq : {x : ℝ | -s ≤ x ∧ x ≤ s ∧ (Polynomial.derivative^[k] P_h).eval x = 0} =
      {x : ℝ | -s ≤ x ∧ x ≤ s ∧ Q_h.eval x = 0} := by
    ext x
    have hs_eval : (Polynomial.derivative^[k] P_h).eval x = (n.descFactorial k : ℝ) * Q_h.eval x := by
      dsimp [P_h, Q_h, P]
      rw [slicePoly_iterated_deriv_eq hk.le G θ h, Polynomial.eval_mul, Polynomial.eval_C]
    have hdf : (n.descFactorial k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hk.le).ne'
    simp [Set.mem_setOf_eq, hs_eval, hdf]
  rw [hQ_eq] at hfinal
  have htot_j := htot_mono j hj.le
  omega

end RayRolleAndTelescoping

section UnwrappedPhaseAndIVT

noncomputable def factorDelta (s h : ℝ) (w : ℂ) : ℝ :=
  if w.im = h then 0
  else (1 / Real.pi) * (Real.arctan ((s - w.re) / (h - w.im)) + Real.arctan ((s + w.re) / (h - w.im)))

lemma abs_factorDelta_le_one (s h : ℝ) (w : ℂ) : |factorDelta s h w| ≤ 1 := by
  unfold factorDelta
  split_ifs with hw
  · simp
  · have ha := abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan ((s - w.re) / (h - w.im)),
      Real.arctan_lt_pi_div_two ((s - w.re) / (h - w.im))⟩
    have hb := abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan ((s + w.re) / (h - w.im)),
      Real.arctan_lt_pi_div_two ((s + w.re) / (h - w.im))⟩
    have hsum : |Real.arctan ((s - w.re) / (h - w.im)) + Real.arctan ((s + w.re) / (h - w.im))| ≤ Real.pi := by
      calc |Real.arctan ((s - w.re) / (h - w.im)) + Real.arctan ((s + w.re) / (h - w.im))|
          ≤ |Real.arctan ((s - w.re) / (h - w.im))| + |Real.arctan ((s + w.re) / (h - w.im))| := abs_add_le _ _
        _ ≤ Real.pi / 2 + Real.pi / 2 := add_le_add ha.le hb.le
        _ = Real.pi := by ring
    rw [abs_mul, abs_of_nonneg (one_div_nonneg.mpr Real.pi_pos.le)]
    calc (1 / Real.pi) * |Real.arctan ((s - w.re) / (h - w.im)) + Real.arctan ((s + w.re) / (h - w.im))|
        ≤ (1 / Real.pi) * Real.pi := mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr Real.pi_pos.le)
      _ = 1 := one_div_mul_cancel Real.pi_pos.ne'

lemma one_sub_factorDelta_bounds (s h : ℝ) (w : ℂ) :
    0 ≤ 1 - factorDelta s h w ∧ 1 - factorDelta s h w ≤ 2 := by
  have h1 := abs_le.mp (abs_factorDelta_le_one s h w)
  exact ⟨by linarith, by linarith⟩

noncomputable def factorPhase (w : ℂ) (h x : ℝ) : ℝ :=
  if w.im < h then Real.pi / 2 - Real.arctan ((x - w.re) / (h - w.im))
  else -Real.pi / 2 + Real.arctan ((x - w.re) / (w.im - h))

lemma continuous_factorPhase (w : ℂ) (h : ℝ) : Continuous (fun x : ℝ => factorPhase w h x) := by
  unfold factorPhase
  split_ifs <;> fun_prop

lemma complex_sub_eq_sqrt_mul_exp (w : ℂ) {h : ℝ} (hw : w.im ≠ h) (x : ℝ) :
    ((x : ℂ) + (h : ℂ) * Complex.I) - w =
      (Real.sqrt ((x - w.re) ^ 2 + (h - w.im) ^ 2) : ℂ) *
        Complex.exp ((factorPhase w h x : ℂ) * Complex.I) := by
  rw [Complex.exp_ofReal_mul_I]
  unfold factorPhase
  split_ifs with hlt
  · have hd : 0 < h - w.im := sub_pos.mpr hlt
    let t : ℝ := (x - w.re) / (h - w.im)
    have hsqrt : Real.sqrt ((x - w.re) ^ 2 + (h - w.im) ^ 2) = (h - w.im) * Real.sqrt (1 + t ^ 2) := by
      have hsq : (x - w.re) ^ 2 + (h - w.im) ^ 2 = (h - w.im) ^ 2 * (1 + t ^ 2) := by
        dsimp [t]; field_simp [hd.ne']; ring
      rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd.le]
    rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.sin_arctan, Real.cos_arctan, hsqrt]
    let R : ℝ := Real.sqrt (1 + t ^ 2)
    have hR_ne : R ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    change ((x : ℂ) + (h : ℂ) * Complex.I) - w =
      (((h - w.im) * R : ℝ) : ℂ) *
        (((t / R : ℝ) : ℂ) + ((1 / R : ℝ) : ℂ) * Complex.I)
    rw [Complex.ext_iff]
    constructor
    · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul, mul_one]
      dsimp [t]; field_simp [hd.ne', hR_ne]
    · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul, mul_one]
      field_simp [hR_ne]; try ring
  · have hgt : h < w.im := lt_of_le_of_ne (not_lt.mp hlt) hw.symm
    have hd : 0 < w.im - h := sub_pos.mpr hgt
    let t : ℝ := (x - w.re) / (w.im - h)
    have hsqrt : Real.sqrt ((x - w.re) ^ 2 + (h - w.im) ^ 2) = (w.im - h) * Real.sqrt (1 + t ^ 2) := by
      have hsq : (x - w.re) ^ 2 + (h - w.im) ^ 2 = (w.im - h) ^ 2 * (1 + t ^ 2) := by
        dsimp [t]; field_simp [hd.ne']; ring
      rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd.le]
    have heq_neg : -Real.pi / 2 + Real.arctan t = -(Real.pi / 2 - Real.arctan t) := by ring
    rw [heq_neg, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
      Real.sin_arctan, Real.cos_arctan, hsqrt]
    let R : ℝ := Real.sqrt (1 + t ^ 2)
    have hR_ne : R ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    change ((x : ℂ) + (h : ℂ) * Complex.I) - w =
      (((w.im - h) * R : ℝ) : ℂ) *
        (((t / R : ℝ) : ℂ) + ((-(1 / R) : ℝ) : ℂ) * Complex.I)
    rw [Complex.ext_iff]
    constructor
    · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul, mul_one]
      dsimp [t]; field_simp [hd.ne', hR_ne]
    · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul, mul_one]
      field_simp [hR_ne]; try ring

lemma factorPhase_diff (w : ℂ) (s : ℝ) {h : ℝ} (hw : w.im ≠ h) :
    factorPhase w h (-s) - factorPhase w h s = Real.pi * factorDelta s h w := by
  unfold factorPhase factorDelta
  rw [if_neg hw]
  have hpi : Real.pi * ((1 / Real.pi) * (Real.arctan ((s - w.re) / (h - w.im)) +
      Real.arctan ((s + w.re) / (h - w.im)))) =
      Real.arctan ((s - w.re) / (h - w.im)) + Real.arctan ((s + w.re) / (h - w.im)) := by
    field_simp [Real.pi_pos.ne']
  rw [hpi]
  split_ifs
  · have harg : (-s - w.re) / (h - w.im) = -((s + w.re) / (h - w.im)) := by ring
    rw [harg, Real.arctan_neg]
    ring
  · have ha : (-s - w.re) / (w.im - h) = (s + w.re) / (h - w.im) := by
      field_simp [sub_ne_zero.mpr hw.symm, sub_ne_zero.mpr hw]; ring
    have hb : (s - w.re) / (w.im - h) = -((s - w.re) / (h - w.im)) := by
      field_simp [sub_ne_zero.mpr hw.symm, sub_ne_zero.mpr hw]; ring
    rw [ha, hb, Real.arctan_neg]
    ring

lemma slicePoly_deriv_phase_ivt {n k : ℕ} (hk : k ≤ n) (G : ℂ[X]) (hP_mon : (Polynomial.C (n.descFactorial k : ℂ)⁻¹ * Polynomial.derivative^[k] G).Monic)
    (hP_deg : (Polynomial.C (n.descFactorial k : ℂ)⁻¹ * Polynomial.derivative^[k] G).natDegree = n - k)
    (ξ : Fin (n - k) → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ) = (Polynomial.C (n.descFactorial k : ℂ)⁻¹ * Polynomial.derivative^[k] G).roots)
    {θ h s : ℝ} (hs : 0 < s) (hsin : Real.sin ((n : ℝ) * θ) ≠ 0)
    (hw_ne : ∀ i : Fin (n - k), (Complex.exp (-(θ : ℂ) * Complex.I) * ξ i).im ≠ h)
    {K : ℕ} (hK : (K : ℝ) ≤ ∑ i : Fin (n - k), factorDelta s h (Complex.exp (-(θ : ℂ) * Complex.I) * ξ i)) :
    let P := Polynomial.C (n.descFactorial k : ℂ)⁻¹ * Polynomial.derivative^[k] G
    K ≤ ({x : ℝ | -s ≤ x ∧ x ≤ s ∧ (slicePoly P ((k : ℝ) * θ) θ h).eval x = 0}).ncard := by
  intro P
  by_cases hK0 : K = 0
  · subst hK0; exact Nat.zero_le _
  have hK_pos : 1 ≤ K := Nat.pos_of_ne_zero hK0
  let w : Fin (n - k) → ℂ := fun i => Complex.exp (-(θ : ℂ) * Complex.I) * ξ i
  let Φ : ℝ → ℝ := fun x => (n : ℝ) * θ + ∑ i : Fin (n - k), factorPhase (w i) h x
  have hΦ_cont : Continuous Φ := continuous_const.add (continuous_finset_sum _ fun i _ => continuous_factorPhase (w i) h)
  have hP_fac : P = ∏ i : Fin (n - k), (X - Polynomial.C (ξ i)) := by
    have hs1 := (IsAlgClosed.splits P).eq_prod_roots_of_monic hP_mon
    rw [← hξ, Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn] at hs1
    exact hs1
  have hEval_eq : ∀ x : ℝ, (slicePoly P ((k : ℝ) * θ) θ h).eval x =
      (∏ i : Fin (n - k), Real.sqrt ((x - (w i).re) ^ 2 + (h - (w i).im) ^ 2)) * Real.sin (Φ x) := by
    intro x
    rw [slicePoly_eval, hP_fac, eval_prod]
    let v : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hfac : ∀ i : Fin (n - k),
        (v * ((x : ℂ) + (h : ℂ) * Complex.I) - ξ i) =
          v * (((x : ℂ) + (h : ℂ) * Complex.I) - w i) := by
      intro i
      dsimp [v, w]
      rw [mul_sub, ← mul_assoc, ← Complex.exp_add]
      have h0 : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
      rw [h0, Complex.exp_zero, one_mul]
    simp_rw [eval_sub, eval_X, eval_C]
    change (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) *
        ∏ i : Fin (n - k), (v * ((x : ℂ) + (h : ℂ) * Complex.I) - ξ i)).im = _
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hprod_sub : (∏ i : Fin (n - k), (((x : ℂ) + (h : ℂ) * Complex.I) - w i)) =
        ((∏ i : Fin (n - k), Real.sqrt ((x - (w i).re) ^ 2 + (h - (w i).im) ^ 2) : ℝ) : ℂ) *
          Complex.exp (((∑ i : Fin (n - k), factorPhase (w i) h x : ℝ) : ℂ) * Complex.I) := by
      have hterm : ∀ i : Fin (n - k), (((x : ℂ) + (h : ℂ) * Complex.I) - w i) =
          (Real.sqrt ((x - (w i).re) ^ 2 + (h - (w i).im) ^ 2) : ℂ) *
            Complex.exp ((factorPhase (w i) h x : ℂ) * Complex.I) := fun i =>
        complex_sub_eq_sqrt_mul_exp (w i) (hw_ne i) x
      simp_rw [hterm, Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Complex.exp_sum,
        ← Finset.sum_mul, ← Complex.ofReal_sum]
    rw [hprod_sub]
    have hv_pow : Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) * v ^ (n - k) =
        Complex.exp (((n : ℝ) * θ : ℝ) * Complex.I) := by
      dsimp [v]
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      have hknC : (k : ℂ) + ((n - k : ℕ) : ℂ) = (n : ℂ) := by
        exact_mod_cast Nat.add_sub_cancel' hk
      push_cast
      calc ((k : ℂ) * (θ : ℂ)) * Complex.I + ((n - k : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)
          = (((k : ℂ) + ((n - k : ℕ) : ℂ)) * (θ : ℂ)) * Complex.I := by ring
        _ = ((n : ℂ) * (θ : ℂ)) * Complex.I := by rw [hknC]
    have hrearr : Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) *
        (v ^ (n - k) * (((∏ i : Fin (n - k), Real.sqrt ((x - (w i).re) ^ 2 + (h - (w i).im) ^ 2) : ℝ) : ℂ) *
          Complex.exp (((∑ i : Fin (n - k), factorPhase (w i) h x : ℝ) : ℂ) * Complex.I))) =
        ((∏ i : Fin (n - k), Real.sqrt ((x - (w i).re) ^ 2 + (h - (w i).im) ^ 2) : ℝ) : ℂ) *
          Complex.exp ((Φ x : ℂ) * Complex.I) := by
      calc Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) *
            (v ^ (n - k) * (((∏ i : Fin (n - k), Real.sqrt ((x - (w i).re) ^ 2 + (h - (w i).im) ^ 2) : ℝ) : ℂ) *
              Complex.exp (((∑ i : Fin (n - k), factorPhase (w i) h x : ℝ) : ℂ) * Complex.I)))
          = (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) * v ^ (n - k)) *
              (((∏ i : Fin (n - k), Real.sqrt ((x - (w i).re) ^ 2 + (h - (w i).im) ^ 2) : ℝ) : ℂ) *
                Complex.exp (((∑ i : Fin (n - k), factorPhase (w i) h x : ℝ) : ℂ) * Complex.I)) := by ring
        _ = ((∏ i : Fin (n - k), Real.sqrt ((x - (w i).re) ^ 2 + (h - (w i).im) ^ 2) : ℝ) : ℂ) *
              (Complex.exp (((n : ℝ) * θ : ℝ) * Complex.I) *
                Complex.exp (((∑ i : Fin (n - k), factorPhase (w i) h x : ℝ) : ℂ) * Complex.I)) := by
            rw [hv_pow]; ring
        _ = ((∏ i : Fin (n - k), Real.sqrt ((x - (w i).re) ^ 2 + (h - (w i).im) ^ 2) : ℝ) : ℂ) *
              Complex.exp ((Φ x : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]
            congr 2
            dsimp [Φ]; push_cast; ring
    rw [hrearr, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hΦ_diff : (K : ℝ) * Real.pi ≤ Φ (-s) - Φ s := by
    calc (K : ℝ) * Real.pi
        ≤ (∑ i : Fin (n - k), factorDelta s h (w i)) * Real.pi :=
          mul_le_mul_of_nonneg_right hK Real.pi_pos.le
      _ = ∑ i : Fin (n - k), (Real.pi * factorDelta s h (w i)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = ∑ i : Fin (n - k), (factorPhase (w i) h (-s) - factorPhase (w i) h s) :=
          Finset.sum_congr rfl fun i _ => (factorPhase_diff (w i) s (hw_ne i)).symm
      _ = Φ (-s) - Φ s := by
          dsimp [Φ]; rw [Finset.sum_sub_distrib]; ring
  let L : ℤ := ⌈Φ s / Real.pi⌉
  have hIVT : ∀ r : ℕ, r < K → ∃ x ∈ Set.Icc (-s) s, Φ x = ((L + (r : ℤ) : ℤ) : ℝ) * Real.pi := by
    intro r hr
    have hL_lo : Φ s ≤ (L : ℝ) * Real.pi := (div_le_iff₀ Real.pi_pos).mp (Int.le_ceil _)
    have hL_hi : (L : ℝ) * Real.pi < Φ s + Real.pi := by
      have h1 : (L : ℝ) < Φ s / Real.pi + 1 := Int.ceil_lt_add_one _
      have h2 := mul_lt_mul_of_pos_right h1 Real.pi_pos
      rwa [add_mul, one_mul, div_mul_cancel₀ _ Real.pi_pos.ne'] at h2
    have hlo_mem : Φ s ≤ ((L + (r : ℤ) : ℤ) : ℝ) * Real.pi := by
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have hlr : (L : ℝ) * Real.pi ≤ ((L + (r : ℤ) : ℤ) : ℝ) * Real.pi := by
        push_cast; nlinarith [Real.pi_pos, hr0]
      exact hL_lo.trans hlr
    have hhi_mem : ((L + (r : ℤ) : ℤ) : ℝ) * Real.pi ≤ Φ (-s) := by
      have hr_le : (r : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hr
      calc ((L + (r : ℤ) : ℤ) : ℝ) * Real.pi
          = (L : ℝ) * Real.pi + (r : ℝ) * Real.pi := by push_cast; ring
        _ ≤ (Φ s + Real.pi) + (r : ℝ) * Real.pi := by linarith
        _ = Φ s + ((r : ℝ) + 1) * Real.pi := by ring
        _ ≤ Φ s + (K : ℝ) * Real.pi := by gcongr
        _ ≤ Φ (-s) := by linarith
    have hmem : ((L + (r : ℤ) : ℤ) : ℝ) * Real.pi ∈ Set.uIcc (Φ (-s)) (Φ s) := by
      rw [Set.uIcc_of_ge (by linarith [hlo_mem, hhi_mem])]
      exact ⟨hlo_mem, hhi_mem⟩
    obtain ⟨x, hx_u, hfx⟩ := intermediate_value_uIcc hΦ_cont.continuousOn hmem
    rw [Set.uIcc_of_le (by linarith : -s ≤ s)] at hx_u
    exact ⟨x, hx_u, hfx⟩
  choose xr hxr_mem hxr_eq using fun r : Fin K => hIVT r.1 r.2
  have hxr_inj : Function.Injective xr := by
    intro a b hab
    have heq : ((L + (a.1 : ℤ) : ℤ) : ℝ) * Real.pi = ((L + (b.1 : ℤ) : ℤ) : ℝ) * Real.pi := by
      rw [← hxr_eq a, ← hxr_eq b, hab]
    have heq2 : (a.1 : ℝ) = (b.1 : ℝ) := by
      have h1 := (mul_right_cancel₀ Real.pi_pos.ne' heq)
      push_cast at h1
      linarith
    exact Fin.ext (by exact_mod_cast heq2)
  have hsin_nk : Real.sin ((k : ℝ) * θ + ((n - k : ℕ) : ℝ) * θ) ≠ 0 := by
    have hnk : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.add_sub_cancel' hk
    rwa [← add_mul, hnk]
  have hfin_Q : {x : ℝ | -s ≤ x ∧ x ≤ s ∧ (slicePoly P ((k : ℝ) * θ) θ h).eval x = 0}.Finite :=
    (slicePoly_ncard_le hP_mon hP_deg hsin_nk).2.1.subset fun _ hx => hx.2.2
  have hsub_Q : (Finset.univ.image xr : Set ℝ) ⊆
      {x : ℝ | -s ≤ x ∧ x ≤ s ∧ (slicePoly P ((k : ℝ) * θ) θ h).eval x = 0} := by
    rintro _ hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨r, _, rfl⟩ := hx
    refine ⟨(hxr_mem r).1, (hxr_mem r).2, ?_⟩
    rw [hEval_eq, hxr_eq r, Real.sin_int_mul_pi, mul_zero]
  calc K = (Finset.univ : Finset (Fin K)).card := (Fintype.card_fin K).symm
    _ = (Finset.univ.image xr).card := (Finset.card_image_of_injective _ hxr_inj).symm
    _ = (Finset.univ.image xr : Set ℝ).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ ({x : ℝ | -s ≤ x ∧ x ≤ s ∧ (slicePoly P ((k : ℝ) * θ) θ h).eval x = 0}).ncard :=
        Set.ncard_le_ncard hsub_Q hfin_Q

end UnwrappedPhaseAndIVT

section CircleIntegralAndMean

private noncomputable def diskKernel (r h x φ : ℝ) : ℝ :=
  (1 / Real.pi) * ((h - r * Real.sin φ) / ((x - r * Real.cos φ) ^ 2 + (h - r * Real.sin φ) ^ 2))

private lemma circle_kernel_integral {r h x : ℝ} (hr : 0 < r) (hh : 0 < h) (hne : x ^ 2 + h ^ 2 ≠ r ^ 2) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), diskKernel r h x φ =
      if r ^ 2 < x ^ 2 + h ^ 2 then 2 * h / (x ^ 2 + h ^ 2) else 0 := by
  let z : ℂ := (x : ℂ) + (h : ℂ) * Complex.I
  have hz0 : z ≠ 0 := by
    intro h0
    have him : z.im = 0 := by rw [h0, Complex.zero_im]
    simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add] at him
    linarith
  have hz_sq : ‖z‖ ^ 2 = x ^ 2 + h ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [z, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
      add_zero, zero_mul, mul_one]
    ring
  have hnorm_ne : ‖z‖ ≠ r := by
    intro heq
    apply hne
    rw [← hz_sq, heq]
  have hcircle_pt : ∀ φ : ℝ,
      ((deriv (circleMap 0 r) φ • ((circleMap 0 r φ)⁻¹ * (z - circleMap 0 r φ)⁻¹)).re) =
        Real.pi * diskKernel r h x φ := by
    intro φ
    have hw_ne : circleMap 0 r φ ≠ 0 := circleMap_ne_center hr.ne'
    have hderiv : deriv (circleMap 0 r) φ = Complex.I * circleMap 0 r φ := by
      have hh0 := (hasDerivAt_circleMap 0 r φ).deriv
      rw [hh0]; ring
    rw [hderiv, smul_eq_mul, ← mul_assoc (Complex.I * circleMap 0 r φ),
      mul_assoc Complex.I (circleMap 0 r φ) (circleMap 0 r φ)⁻¹,
      mul_inv_cancel₀ hw_ne, mul_one]
    have hcm : circleMap 0 r φ = ((r * Real.cos φ : ℝ) : ℂ) + ((r * Real.sin φ : ℝ) : ℂ) * Complex.I := by
      rw [circleMap_zero, Complex.exp_ofReal_mul_I]
      push_cast; ring
    have hsub : z - circleMap 0 r φ =
        ((x - r * Real.cos φ : ℝ) : ℂ) + ((h - r * Real.sin φ : ℝ) : ℂ) * Complex.I := by
      rw [hcm]; dsimp [z]; push_cast; ring
    rw [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
      Complex.inv_im, hsub]
    dsimp [diskKernel]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
      sub_zero, add_zero, zero_add, Complex.normSq_apply]
    field_simp [Real.pi_pos.ne']
  have hcont_sphere : ContinuousOn (fun w : ℂ => w⁻¹ * (z - w)⁻¹) (Metric.sphere 0 r) := by
    intro w hw
    have hw_norm : ‖w‖ = r := by simpa [Metric.mem_sphere, dist_zero_right, abs_of_pos hr] using hw
    have hw0 : w ≠ 0 := fun h0 => by simp [h0] at hw_norm; linarith
    have hwz : z - w ≠ 0 := by
      intro h0
      have heq : z = w := sub_eq_zero.mp h0
      rw [heq] at hnorm_ne
      exact hnorm_ne hw_norm
    exact (continuousAt_inv₀ hw0).mul (continuousAt_const.sub continuousAt_id |>.inv₀ hwz) |>.continuousWithinAt
  have hci : CircleIntegrable (fun w : ℂ => w⁻¹ * (z - w)⁻¹) 0 r := by
    have hcont_abs : ContinuousOn (fun w : ℂ => w⁻¹ * (z - w)⁻¹) (Metric.sphere 0 |r|) := by
      rwa [abs_of_pos hr]
    exact hcont_abs.circleIntegrable'
  have hsplit : (∮ w in C(0, r), w⁻¹ * (z - w)⁻¹) =
      z⁻¹ * (∮ w in C(0, r), (w - 0)⁻¹) - z⁻¹ * (∮ w in C(0, r), (w - z)⁻¹) := by
    have hci1 : CircleIntegrable (fun w : ℂ => z⁻¹ * (w - 0)⁻¹) 0 r := by
      refine ContinuousOn.circleIntegrable' ?_
      intro w hw
      have hw_norm : ‖w‖ = r := by simpa [Metric.mem_sphere, dist_zero_right, abs_of_pos hr] using hw
      have hw0 : w ≠ 0 := fun h0 => by simp [h0] at hw_norm; linarith
      exact continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀ (by simpa using hw0)) |>.continuousWithinAt
    have hci2 : CircleIntegrable (fun w : ℂ => z⁻¹ * (w - z)⁻¹) 0 r := by
      refine ContinuousOn.circleIntegrable' ?_
      intro w hw
      have hw_norm : ‖w‖ = r := by simpa [Metric.mem_sphere, dist_zero_right, abs_of_pos hr] using hw
      have hwz : w - z ≠ 0 := by
        intro h0
        have heq : w = z := sub_eq_zero.mp h0
        rw [heq] at hw_norm
        exact hnorm_ne hw_norm
      exact continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀ hwz) |>.continuousWithinAt
    have hcongr : (∮ w in C(0, r), w⁻¹ * (z - w)⁻¹) =
        ∮ w in C(0, r), (z⁻¹ * (w - 0)⁻¹ - z⁻¹ * (w - z)⁻¹) := by
      refine circleIntegral.integral_congr hr.le fun w hw => ?_
      have hw_norm : ‖w‖ = r := by simpa [Metric.mem_sphere, dist_zero_right, abs_of_pos hr] using hw
      have hw0 : w ≠ 0 := fun h0 => by simp [h0] at hw_norm; linarith
      have hwz : w - z ≠ 0 := by
        intro h0
        have heq : w = z := sub_eq_zero.mp h0
        rw [heq] at hw_norm
        exact hnorm_ne hw_norm
      have hzw : z - w ≠ 0 := fun h0 => hwz (sub_eq_zero.mpr (sub_eq_zero.mp h0).symm)
      rw [sub_zero]
      field_simp [hz0, hw0, hwz, hzw]
      ring
    rw [hcongr, circleIntegral.integral_sub hci1 hci2,
      circleIntegral.integral_const_mul, circleIntegral.integral_const_mul]
  have hterm1 : (∮ w in C(0, r), (w - (0 : ℂ))⁻¹) = 2 * Real.pi * Complex.I :=
    circleIntegral.integral_sub_inv_of_mem_ball (by simpa [Metric.mem_ball, dist_self] using hr)
  have hval : (∮ w in C(0, r), w⁻¹ * (z - w)⁻¹).re =
      if r ^ 2 < x ^ 2 + h ^ 2 then 2 * Real.pi * h / (x ^ 2 + h ^ 2) else 0 := by
    rw [hsplit, hterm1]
    split_ifs with hlt
    · have hnorm_gt : r < ‖z‖ := by
        have : r ^ 2 < ‖z‖ ^ 2 := by rwa [hz_sq]
        nlinarith [norm_nonneg z]
      have hterm2 : (∮ w in C(0, r), (w - z)⁻¹) = 0 := by
        refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le
          Set.countable_empty ?_ ?_
        · intro w hw
          have hw_le : ‖w‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
          have hwz : w - z ≠ 0 := fun h0 => by
            have heq : w = z := sub_eq_zero.mp h0
            rw [heq] at hw_le
            linarith
          exact ((continuousAt_id.sub continuousAt_const).inv₀ hwz).continuousWithinAt
        · intro w hw
          have hw_lt : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw.1
          have hwz : w - z ≠ 0 := fun h0 => by
            have heq : w = z := sub_eq_zero.mp h0
            rw [heq] at hw_lt
            linarith
          exact (differentiableAt_id.sub (differentiableAt_const z)).inv hwz
      rw [hterm2, mul_zero, sub_zero]
      have hz_inv : z⁻¹ = ((x : ℂ) - (h : ℂ) * Complex.I) / ((x ^ 2 + h ^ 2 : ℝ) : ℂ) := by
        have hsqC : ((x ^ 2 + h ^ 2 : ℝ) : ℂ) ≠ 0 := by
          have : 0 < x ^ 2 + h ^ 2 := by positivity
          exact_mod_cast this.ne'
        rw [inv_eq_one_div, div_eq_div_iff hz0 hsqC, one_mul]
        dsimp [z]
        rw [Complex.ext_iff]
        constructor <;> simp [sq] <;> ring
      rw [hz_inv]
      have hprod : ((x : ℂ) - (h : ℂ) * Complex.I) / ((x ^ 2 + h ^ 2 : ℝ) : ℂ) *
          (2 * Real.pi * Complex.I) =
          ((2 * Real.pi * h / (x ^ 2 + h ^ 2) : ℝ) : ℂ) +
            ((2 * Real.pi * x / (x ^ 2 + h ^ 2) : ℝ) : ℂ) * Complex.I := by
        have hnum : ((x : ℂ) - (h : ℂ) * Complex.I) * (2 * Real.pi * Complex.I) =
            ((2 * Real.pi * h : ℝ) : ℂ) + ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
          rw [Complex.ext_iff]; constructor <;> simp <;> ring
        rw [div_mul_eq_mul_div, hnum, add_div, mul_div_right_comm]
        push_cast; ring
      rw [hprod]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero]
      ring
    · have hlt2 : x ^ 2 + h ^ 2 < r ^ 2 := lt_of_le_of_ne (not_lt.mp hlt) hne
      have hnorm_lt : ‖z‖ < r := by
        have : ‖z‖ ^ 2 < r ^ 2 := by rwa [hz_sq]
        nlinarith [norm_nonneg z]
      have hterm2 : (∮ w in C(0, r), (w - z)⁻¹) = 2 * Real.pi * Complex.I :=
        circleIntegral.integral_sub_inv_of_mem_ball (by simpa [Metric.mem_ball, dist_zero_right] using hnorm_lt)
      rw [hterm2, sub_self, Complex.zero_re]
  have hint_c : IntervalIntegrable
      (fun φ => deriv (circleMap 0 r) φ • ((circleMap 0 r φ)⁻¹ * (z - circleMap 0 r φ)⁻¹))
      volume 0 (2 * Real.pi) :=
    (circleIntegrable_iff r).mp hci
  have hre_comm : (∮ w in C(0, r), w⁻¹ * (z - w)⁻¹).re =
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (deriv (circleMap 0 r) φ • ((circleMap 0 r φ)⁻¹ * (z - circleMap 0 r φ)⁻¹)).re := by
    change Complex.reCLM (∫ φ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap 0 r) φ • ((circleMap 0 r φ)⁻¹ * (z - circleMap 0 r φ)⁻¹)) = _
    exact (ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hint_c).symm
  rw [hre_comm] at hval
  simp_rw [hcircle_pt] at hval
  rw [intervalIntegral.integral_const_mul, mul_comm] at hval
  rw [(eq_div_iff Real.pi_pos.ne').mpr hval]
  split_ifs with hlt
  · field_simp [Real.pi_pos.ne']; try ring
  · simp

private lemma integral_Icc_atan_kernel (s h a b : ℝ) (hs : 0 ≤ s) (hbh : b ≠ h) :
    ∫ x in Set.Icc (-s) s, (1 / Real.pi) * ((h - b) / ((x - a) ^ 2 + (h - b) ^ 2)) =
      factorDelta s h ((a : ℂ) + (b : ℂ) * Complex.I) := by
  have hd : h - b ≠ 0 := sub_ne_zero.mpr hbh.symm
  have hcont : Continuous (fun x : ℝ => (1 / Real.pi) * ((h - b) / ((x - a) ^ 2 + (h - b) ^ 2))) := by
    refine continuous_const.mul (continuous_const.div ?_ fun x => ?_)
    · fun_prop
    · positivity
  have hI : ∫ x in Set.Icc (-s) s, (1 / Real.pi) * ((h - b) / ((x - a) ^ 2 + (h - b) ^ 2)) =
      ∫ x in (-s)..s, (1 / Real.pi) * ((h - b) / ((x - a) ^ 2 + (h - b) ^ 2)) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  let F : ℝ → ℝ := fun x => (1 / Real.pi) * Real.arctan ((x - a) / (h - b))
  have hderiv : ∀ x ∈ Set.uIcc (-s) s,
      HasDerivAt F ((1 / Real.pi) * ((h - b) / ((x - a) ^ 2 + (h - b) ^ 2))) x := by
    intro x _
    have hsub : HasDerivAt (fun t : ℝ => (t - a) / (h - b)) (1 / (h - b)) x := by
      simpa using ((hasDerivAt_id x).sub_const a).div_const (h - b)
    have harctan := (Real.hasDerivAt_arctan ((x - a) / (h - b))).comp x hsub
    exact (harctan.const_mul (1 / Real.pi)).congr_deriv (by
      have hden : (x - a) ^ 2 + (h - b) ^ 2 ≠ 0 := by positivity
      field_simp [hd, hden]
      ring)
  rw [hI, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  unfold factorDelta
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    mul_zero, sub_zero, add_zero, Complex.add_im, Complex.ofReal_im, Complex.mul_im, mul_one,
    zero_add]
  rw [if_neg hbh]
  dsimp [F]
  have har : (-s - a) / (h - b) = -((s + a) / (h - b)) := by ring
  rw [har, Real.arctan_neg]
  ring

private lemma bad_sin_Ioo_volume_zero (r h : ℝ) (hr : 0 < r) :
    volume {φ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) | r * Real.sin φ = h} = 0 := by
  have hsub : {φ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) | r * Real.sin φ = h} ⊆
      ({φ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) | Real.sin φ = h / r} ∪
       {φ ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2) | Real.sin φ = h / r}) ∪
       {φ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi) | Real.sin φ = h / r} := by
    intro φ ⟨hφ, hsin⟩
    have hsr : Real.sin φ = h / r := (eq_div_iff hr.ne').mpr (by linarith)
    rcases le_total φ (Real.pi / 2) with h1 | h1
    · exact Or.inl (Or.inl ⟨⟨hφ.1.le, h1⟩, hsr⟩)
    · rcases le_total φ (3 * Real.pi / 2) with h2 | h2
      · exact Or.inl (Or.inr ⟨⟨h1, h2⟩, hsr⟩)
      · exact Or.inr ⟨⟨h2, hφ.2.le⟩, hsr⟩
  have hf1 : {φ ∈ Set.Icc (0 : ℝ) (Real.pi / 2) | Real.sin φ = h / r}.Subsingleton := by
    rintro a ⟨⟨ha_lo, ha_hi⟩, ha_s⟩ b ⟨⟨hb_lo, hb_hi⟩, hb_s⟩
    exact Real.strictMonoOn_sin.injOn ⟨by linarith [Real.pi_pos], ha_hi⟩
      ⟨by linarith [Real.pi_pos], hb_hi⟩ (ha_s.trans hb_s.symm)
  have hf2 : {φ ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2) | Real.sin φ = h / r}.Subsingleton := by
    rintro a ⟨⟨ha_lo, ha_hi⟩, ha_s⟩ b ⟨⟨hb_lo, hb_hi⟩, hb_s⟩
    have h1 := Real.strictMonoOn_sin.injOn
      (show Real.pi - a ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith, by linarith⟩)
      (show Real.pi - b ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith, by linarith⟩)
      (by rw [Real.sin_pi_sub, Real.sin_pi_sub]; exact ha_s.trans hb_s.symm)
    linarith
  have hf3 : {φ ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi) | Real.sin φ = h / r}.Subsingleton := by
    rintro a ⟨⟨ha_lo, ha_hi⟩, ha_s⟩ b ⟨⟨hb_lo, hb_hi⟩, hb_s⟩
    have hsm : StrictMonoOn Real.sin (Set.Icc (3 * Real.pi / 2) (2 * Real.pi)) := by
      intro x hx y hy hxy
      have := Real.strictMonoOn_sin (show x - 2 * Real.pi ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
        ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        (show y - 2 * Real.pi ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
        ⟨by linarith [hy.1], by linarith [hy.2]⟩) (by linarith)
      simpa [Real.sin_sub_two_pi] using this
    exact hsm.injOn ⟨ha_lo, ha_hi⟩ ⟨hb_lo, hb_hi⟩ (ha_s.trans hb_s.symm)
  exact ((hf1.finite.union hf2.finite).union hf3.finite).subset hsub |>.measure_zero volume

private lemma eq_circle_Icc_volume_zero (h r : ℝ) :
    volume {x : ℝ | x ^ 2 + h ^ 2 = r ^ 2} = 0 := by
  let t : ℝ := Real.sqrt (max (r ^ 2 - h ^ 2) 0)
  have hsub : {x : ℝ | x ^ 2 + h ^ 2 = r ^ 2} ⊆ ({t, -t} : Set ℝ) := by
    intro x hx
    have hxeq : x ^ 2 + h ^ 2 = r ^ 2 := hx
    have hx2 : x ^ 2 = t ^ 2 := by
      have hnn : 0 ≤ r ^ 2 - h ^ 2 := by nlinarith [sq_nonneg x]
      dsimp [t]
      rw [max_eq_left hnn, Real.sq_sqrt hnn]
      linarith
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hx2
  exact ((Set.finite_singleton (-t)).insert t |>.subset hsub).measure_zero volume

lemma factorDelta_circle_mean_eq {s h : ℝ} (hs : 0 < s) (hh : 0 < h) (ξ₀ : ℂ) :
    ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        (1 - factorDelta s h (Complex.exp (-(θ : ℂ) * Complex.I) * ξ₀)) =
      4 * Real.arctan (h / s) +
        2 * ∫ x in {x ∈ Set.Icc (-s) s | x ^ 2 + h ^ 2 ≤ ‖ξ₀‖ ^ 2}, h / (x ^ 2 + h ^ 2) := by
  by_cases hξ0 : ξ₀ = 0
  · subst hξ0
    have hfd : ∀ θ : ℝ, factorDelta s h (Complex.exp (-(θ : ℂ) * Complex.I) * 0) =
        (2 / Real.pi) * Real.arctan (s / h) := by
      intro θ
      rw [mul_zero]
      unfold factorDelta
      rw [Complex.zero_im, Complex.zero_re, if_neg hh.ne, sub_zero, add_zero, sub_zero]
      ring
    have hat : 1 - (2 / Real.pi) * Real.arctan (s / h) = (2 / Real.pi) * Real.arctan (h / s) := by
      have hinv := Real.arctan_inv_of_pos (div_pos hs hh)
      rw [inv_div] at hinv
      rw [hinv]
      field_simp [Real.pi_pos.ne']
    have hconst : ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        (1 - factorDelta s h (Complex.exp (-(θ : ℂ) * Complex.I) * 0)) =
        (2 * Real.pi) * ((2 / Real.pi) * Real.arctan (h / s)) := by
      simp_rw [hfd, hat]
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal (by positivity)]
    have hemp : {x ∈ Set.Icc (-s) s | x ^ 2 + h ^ 2 ≤ ‖(0 : ℂ)‖ ^ 2} = ∅ := by
      ext x; simp only [Set.mem_setOf_eq, norm_zero, Set.mem_empty_iff_false, iff_false, not_and]
      intro _; nlinarith [sq_pos_of_pos hh]
    rw [hconst, hemp, MeasureTheory.setIntegral_empty, mul_zero, add_zero]
    field_simp [Real.pi_pos.ne']
    ring
  · let r : ℝ := ‖ξ₀‖
    have hr : 0 < r := norm_pos_iff.mpr hξ0
    let α : ℝ := Complex.arg ξ₀
    let ψ : ℝ → ℝ := fun φ => factorDelta s h ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
    have hψ_per : Function.Periodic ψ (2 * Real.pi) := by
      intro φ
      dsimp [ψ]
      have heq : Complex.exp (((φ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((φ : ℂ) * Complex.I) := by
        push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      rw [heq]
    have hθ_rew : ∀ θ : ℝ, factorDelta s h (Complex.exp (-(θ : ℂ) * Complex.I) * ξ₀) = ψ (α - θ) := by
      intro θ
      dsimp [ψ, r, α]
      have hξ_polar := Complex.norm_mul_exp_arg_mul_I ξ₀
      nth_rw 1 [← hξ_polar]
      congr 1
      calc Complex.exp (-(θ : ℂ) * Complex.I) *
            ((‖ξ₀‖ : ℂ) * Complex.exp ((Complex.arg ξ₀ : ℂ) * Complex.I))
          = (‖ξ₀‖ : ℂ) * (Complex.exp (-(θ : ℂ) * Complex.I) *
              Complex.exp ((Complex.arg ξ₀ : ℂ) * Complex.I)) := by ring
        _ = (‖ξ₀‖ : ℂ) * Complex.exp (((Complex.arg ξ₀ - θ : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]
            congr 2; push_cast; ring
    have h_shift : ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ψ (α - θ) =
        ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi), ψ φ := by
      have h1 : ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ψ (α - θ) =
          ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ψ (θ + (α - 2 * Real.pi)) := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by positivity), ← intervalIntegral.integral_of_le (by positivity)]
        have hs1 := intervalIntegral.integral_comp_sub_left (fun u => ψ (α - u)) (2 * Real.pi)
          (a := (0 : ℝ)) (b := 2 * Real.pi)
        rw [sub_zero, sub_self] at hs1
        rw [← hs1]
        refine intervalIntegral.integral_congr fun u _ => ?_
        congr 1; ring
      rw [h1]
      exact integral_Ioo_periodic_add (by positivity) ψ hψ_per (α - 2 * Real.pi)
    have hψ_bd : ∀ φ : ℝ, |ψ φ| ≤ 1 := fun φ => abs_factorDelta_le_one s h _
    let K : ℕ → Set ℝ := fun q =>
      {x ∈ Set.Icc (-s) s | (1 : ℝ) / ((q : ℝ) + 1) ≤ |x ^ 2 + h ^ 2 - r ^ 2|}
    have hK_meas : ∀ q : ℕ, MeasurableSet (K q) := fun q =>
      measurableSet_Icc.inter (isClosed_Ici.preimage (by fun_prop : Continuous fun x : ℝ => |x ^ 2 + h ^ 2 - r ^ 2|) |>.measurableSet)
    have hK_sub : ∀ q : ℕ, K q ⊆ Set.Icc (-s) s := fun _ _ hx => hx.1
    have hF_dom : ∀ φ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) \
        {φ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) | r * Real.sin φ = h},
        (∀ q : ℕ, ‖∫ x in K q, diskKernel r h x φ‖ ≤ 1) ∧
        Tendsto (fun q : ℕ => ∫ x in K q, diskKernel r h x φ) atTop (𝓝 (ψ φ)) := by
      intro φ ⟨hφ_Ioo, hne_sin⟩
      have hne_rh : r * Real.sin φ ≠ h := fun heq => hne_sin ⟨hφ_Ioo, heq⟩
      have hdiff_ne : h - r * Real.sin φ ≠ 0 := sub_ne_zero.mpr hne_rh.symm
      have hdiff_pos : 0 < |h - r * Real.sin φ| := abs_pos.mpr hdiff_ne
      let M : ℝ := (|h - r * Real.sin φ|)⁻¹ / Real.pi
      have hker_bd : ∀ x : ℝ, ‖diskKernel r h x φ‖ ≤ M := by
        intro x
        rw [Real.norm_eq_abs]
        dsimp [diskKernel, M]
        rw [abs_mul, abs_of_nonneg (one_div_nonneg.mpr Real.pi_pos.le),
          abs_div, abs_of_nonneg (by positivity : 0 ≤ (x - r * Real.cos φ) ^ 2 + (h - r * Real.sin φ) ^ 2)]
        have hden : |h - r * Real.sin φ| ^ 2 ≤ (x - r * Real.cos φ) ^ 2 + (h - r * Real.sin φ) ^ 2 := by
          rw [sq_abs]; linarith [sq_nonneg (x - r * Real.cos φ)]
        have hfrac : |h - r * Real.sin φ| / ((x - r * Real.cos φ) ^ 2 + (h - r * Real.sin φ) ^ 2) ≤
            (|h - r * Real.sin φ|)⁻¹ := by
          rw [div_le_iff₀ (by positivity)]
          calc |h - r * Real.sin φ|
              = (|h - r * Real.sin φ|)⁻¹ * |h - r * Real.sin φ| ^ 2 := by
                  field_simp [hdiff_pos.ne']
            _ ≤ (|h - r * Real.sin φ|)⁻¹ * ((x - r * Real.cos φ) ^ 2 + (h - r * Real.sin φ) ^ 2) :=
                mul_le_mul_of_nonneg_left hden (by positivity)
        calc (1 / Real.pi) * (|h - r * Real.sin φ| / ((x - r * Real.cos φ) ^ 2 + (h - r * Real.sin φ) ^ 2))
            ≤ (1 / Real.pi) * (|h - r * Real.sin φ|)⁻¹ :=
              mul_le_mul_of_nonneg_left hfrac (one_div_nonneg.mpr Real.pi_pos.le)
          _ = M := by ring
      have hint_ker : IntegrableOn (fun x => diskKernel r h x φ) (Set.Icc (-s) s) := by
        have hm : Continuous (fun x => diskKernel r h x φ) := by
          dsimp [diskKernel]
          refine continuous_const.mul (continuous_const.div ?_ fun x => ?_)
          · fun_prop
          · have : 0 < (h - r * Real.sin φ) ^ 2 := sq_pos_iff.mpr hdiff_ne
            linarith [sq_nonneg (x - r * Real.cos φ)]
        exact hm.continuousOn.integrableOn_Icc
      have hnorm_le_1 : ∀ q : ℕ, ‖∫ x in K q, diskKernel r h x φ‖ ≤ 1 := by
        intro q
        let σ : ℝ := if 0 ≤ h - r * Real.sin φ then 1 else -1
        have hσ_abs : ∀ x : ℝ, σ * diskKernel r h x φ = |diskKernel r h x φ| := by
          intro x
          have hden_nn : 0 ≤ (x - r * Real.cos φ) ^ 2 + (h - r * Real.sin φ) ^ 2 := by positivity
          dsimp [σ]
          split_ifs with hnn
          · have hd_nn : 0 ≤ diskKernel r h x φ := by
              dsimp [diskKernel]
              exact mul_nonneg (one_div_nonneg.mpr Real.pi_pos.le) (div_nonneg hnn hden_nn)
            rw [one_mul, abs_of_nonneg hd_nn]
          · have hneg : h - r * Real.sin φ ≤ 0 := (not_le.mp hnn).le
            have hd_neg : diskKernel r h x φ ≤ 0 := by
              dsimp [diskKernel]
              exact mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr Real.pi_pos.le)
                (div_nonpos_of_nonpos_of_nonneg hneg hden_nn)
            rw [abs_of_nonpos hd_neg]; ring
        have habs_int_K : ∫ x in K q, |diskKernel r h x φ| ≤ ∫ x in Set.Icc (-s) s, |diskKernel r h x φ| :=
          MeasureTheory.setIntegral_mono_set hint_ker.abs (ae_of_all _ fun _ => abs_nonneg _)
            (HasSubset.Subset.eventuallyLE (hK_sub q))
        have hnorm_le : ‖∫ x in K q, diskKernel r h x φ‖ ≤ ∫ x in K q, |diskKernel r h x φ| := by
          simpa only [Real.norm_eq_abs] using
            (MeasureTheory.norm_integral_le_integral_norm (fun x => diskKernel r h x φ) : _)
        have hfull_eq : ∫ x in Set.Icc (-s) s, |diskKernel r h x φ| = σ * ψ φ := by
          simp_rw [← hσ_abs, MeasureTheory.integral_const_mul]
          congr 1
          have hcm : (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) =
              ((r * Real.cos φ : ℝ) : ℂ) + ((r * Real.sin φ : ℝ) : ℂ) * Complex.I := by
            rw [Complex.exp_ofReal_mul_I]; push_cast; ring
          have heq_f : (fun x : ℝ => diskKernel r h x φ) =
              fun x => (1 / Real.pi) * ((h - r * Real.sin φ) / ((x - r * Real.cos φ) ^ 2 + (h - r * Real.sin φ) ^ 2)) := rfl
          dsimp [ψ]
          rw [hcm, ← integral_Icc_atan_kernel s h (r * Real.cos φ) (r * Real.sin φ) hs.le hne_rh, heq_f]
        calc ‖∫ x in K q, diskKernel r h x φ‖
            ≤ ∫ x in K q, |diskKernel r h x φ| := hnorm_le
          _ ≤ ∫ x in Set.Icc (-s) s, |diskKernel r h x φ| := habs_int_K
          _ = σ * ψ φ := hfull_eq
          _ ≤ |σ * ψ φ| := le_abs_self _
          _ = |ψ φ| := by
              rw [abs_mul]
              have : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
              rw [this, one_mul]
          _ ≤ 1 := hψ_bd φ
      refine ⟨hnorm_le_1, ?_⟩
      let G : ℕ → ℝ → ℝ := fun q => (K q).indicator (fun x => diskKernel r h x φ)
      have hG_eq : ∀ q : ℕ, ∫ x in K q, diskKernel r h x φ =
          ∫ x in Set.Icc (-s) s, G q x := by
        intro q
        rw [← MeasureTheory.integral_indicator (hK_meas q),
          ← MeasureTheory.integral_indicator measurableSet_Icc]
        congr 1; funext x
        dsimp [G]
        by_cases hxK : x ∈ K q
        · rw [Set.indicator_of_mem hxK, Set.indicator_of_mem (hK_sub q hxK), Set.indicator_of_mem hxK]
        · rw [Set.indicator_of_notMem hxK]
          by_cases hxI : x ∈ Set.Icc (-s) s
          · rw [Set.indicator_of_mem hxI, Set.indicator_of_notMem hxK]
          · rw [Set.indicator_of_notMem hxI]
      have hψ_eq : ψ φ = ∫ x in Set.Icc (-s) s, diskKernel r h x φ := by
        have hcm : (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) =
            ((r * Real.cos φ : ℝ) : ℂ) + ((r * Real.sin φ : ℝ) : ℂ) * Complex.I := by
          rw [Complex.exp_ofReal_mul_I]; push_cast; ring
        dsimp [ψ]
        rw [hcm, ← integral_Icc_atan_kernel s h (r * Real.cos φ) (r * Real.sin φ) hs.le hne_rh]
        rfl
      simp_rw [hG_eq]
      rw [hψ_eq]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => M)
        (fun q => hint_ker.aestronglyMeasurable.indicator (hK_meas q))
        (integrableOn_const (C := M) measure_Icc_lt_top.ne)
        (fun q => ae_of_all _ fun x => ?_) ?_
      · dsimp [G]
        by_cases hxK : x ∈ K q
        · rw [Set.indicator_of_mem hxK]; exact hker_bd x
        · simp only [Set.indicator_of_notMem hxK, norm_zero, abs_zero]
          dsimp [M]; positivity
      · rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
        filter_upwards [compl_mem_ae_iff.mpr (eq_circle_Icc_volume_zero h r)] with x hx_ne hx_Icc
        have hdiff_c : 0 < |x ^ 2 + h ^ 2 - r ^ 2| := abs_pos.mpr (sub_ne_zero.mpr fun heq => hx_ne heq)
        obtain ⟨q₀, hq₀⟩ := exists_nat_one_div_lt hdiff_c
        refine tendsto_atTop_of_eventually_const (i₀ := q₀) fun q hq => ?_
        have hq_le : (1 : ℝ) / ((q : ℝ) + 1) ≤ (1 : ℝ) / ((q₀ : ℝ) + 1) := by gcongr
        have hxK : x ∈ K q := ⟨hx_Icc, hq_le.trans hq₀.le⟩
        dsimp [G]
        rw [Set.indicator_of_mem hxK]
    have hswap : ∀ q : ℕ,
        ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi), (∫ x in K q, diskKernel r h x φ) =
          ∫ x in K q, (if r ^ 2 < x ^ 2 + h ^ 2 then 2 * h / (x ^ 2 + h ^ 2) else 0) := by
      intro q
      let δq : ℝ := (1 : ℝ) / ((q : ℝ) + 1) / (Real.sqrt (s ^ 2 + h ^ 2) + r)
      have hδq_pos : 0 < δq := by
        have : 0 < Real.sqrt (s ^ 2 + h ^ 2) + r := by positivity
        positivity
      have hker_contOn : ContinuousOn (fun p : ℝ × ℝ => diskKernel r h p.2 p.1)
          (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ K q) := by
        intro p hp
        dsimp [diskKernel]
        have hne_den : (p.2 - r * Real.cos p.1) ^ 2 + (h - r * Real.sin p.1) ^ 2 ≠ 0 := by
          intro h0
          have hxK := hp.2
          have h1 : p.2 - r * Real.cos p.1 = 0 := by nlinarith [sq_nonneg (p.2 - r * Real.cos p.1), sq_nonneg (h - r * Real.sin p.1)]
          have h2 : h - r * Real.sin p.1 = 0 := by nlinarith [sq_nonneg (p.2 - r * Real.cos p.1), sq_nonneg (h - r * Real.sin p.1)]
          have hsq : p.2 ^ 2 + h ^ 2 = r ^ 2 := by
            have hsc := Real.sin_sq_add_cos_sq p.1
            have : p.2 = r * Real.cos p.1 := by linarith
            have : h = r * Real.sin p.1 := by linarith
            rw [‹p.2 = r * Real.cos p.1›, ‹h = r * Real.sin p.1›]
            nlinarith
          have hge := hxK.2
          rw [hsq, sub_self, abs_zero] at hge
          linarith [show (0 : ℝ) < 1 / ((q : ℝ) + 1) by positivity]
        refine ContinuousAt.continuousWithinAt ?_
        exact continuousAt_const.mul ((continuousAt_const.sub (continuousAt_const.mul (Real.continuous_sin.comp continuous_fst).continuousAt)).div
          (by fun_prop) hne_den)
      have hker_bd_q : ∀ p ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ K q,
          ‖diskKernel r h p.2 p.1‖ ≤ (h + r) / δq ^ 2 / Real.pi := by
        intro p hp
        have hxI := (hp.2).1
        have hxq := (hp.2).2
        let z : ℂ := (p.2 : ℂ) + (h : ℂ) * Complex.I
        let w : ℂ := (r : ℂ) * Complex.exp ((p.1 : ℂ) * Complex.I)
        have hzw_sq : ‖z - w‖ ^ 2 = (p.2 - r * Real.cos p.1) ^ 2 + (h - r * Real.sin p.1) ^ 2 := by
          have hw_eq : w = ((r * Real.cos p.1 : ℝ) : ℂ) + ((r * Real.sin p.1 : ℝ) : ℂ) * Complex.I := by
            dsimp [w]; rw [Complex.exp_ofReal_mul_I]; push_cast; ring
          have hsub : z - w = ((p.2 - r * Real.cos p.1 : ℝ) : ℂ) + ((h - r * Real.sin p.1 : ℝ) : ℂ) * Complex.I := by
            dsimp [z]; rw [hw_eq]; push_cast; ring
          rw [hsub, Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul, mul_one]
          ring
        have hz_norm : ‖z‖ ≤ Real.sqrt (s ^ 2 + h ^ 2) := by
          have hz_sq : ‖z‖ ^ 2 = p.2 ^ 2 + h ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            simp only [z, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul, mul_one]
            ring
          have hx_sq : p.2 ^ 2 ≤ s ^ 2 := sq_le_sq' hxI.1 hxI.2
          have hle : ‖z‖ ^ 2 ≤ Real.sqrt (s ^ 2 + h ^ 2) ^ 2 := by
            rw [hz_sq, Real.sq_sqrt (by positivity)]; linarith
          exact (abs_le_of_sq_le_sq' hle (Real.sqrt_nonneg _)).2
        have hw_norm : ‖w‖ = r := by
          dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        have hdiff_norm : δq ≤ ‖z - w‖ := by
          have hz_sq : ‖z‖ ^ 2 = p.2 ^ 2 + h ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            simp only [z, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul, mul_one]
            ring
          have h1 : |‖z‖ - r| * (‖z‖ + r) = |p.2 ^ 2 + h ^ 2 - r ^ 2| := by
            rw [← abs_of_nonneg (by positivity : 0 ≤ ‖z‖ + r), ← abs_mul, ← hz_sq]
            congr 1; ring
          have h2 : δq * (‖z‖ + r) ≤ |p.2 ^ 2 + h ^ 2 - r ^ 2| := by
            calc δq * (‖z‖ + r)
                ≤ δq * (Real.sqrt (s ^ 2 + h ^ 2) + r) := by gcongr
              _ = 1 / ((q : ℝ) + 1) := by dsimp [δq]; field_simp [(by positivity : Real.sqrt (s ^ 2 + h ^ 2) + r ≠ 0)]
              _ ≤ |p.2 ^ 2 + h ^ 2 - r ^ 2| := hxq
          have hzr : 0 < ‖z‖ + r := by positivity
          have h3 : δq ≤ |‖z‖ - r| := by nlinarith [h1, h2]
          exact h3.trans (by rw [← hw_norm]; exact abs_norm_sub_norm_le z w)
        have hden_ge : δq ^ 2 ≤ (p.2 - r * Real.cos p.1) ^ 2 + (h - r * Real.sin p.1) ^ 2 := by
          rw [← hzw_sq]; exact sq_le_sq' (by linarith [norm_nonneg (z - w)]) hdiff_norm
        have hnum_le : |h - r * Real.sin p.1| ≤ h + r := by
          calc |h - r * Real.sin p.1| ≤ |h| + |r * Real.sin p.1| := abs_sub _ _
            _ = h + r * |Real.sin p.1| := by rw [abs_of_pos hh, abs_mul, abs_of_pos hr]
            _ ≤ h + r * 1 := by gcongr; exact Real.abs_sin_le_one _
            _ = h + r := by ring
        calc ‖diskKernel r h p.2 p.1‖
            = |(1 / Real.pi) * ((h - r * Real.sin p.1) / ((p.2 - r * Real.cos p.1) ^ 2 + (h - r * Real.sin p.1) ^ 2))| :=
              Real.norm_eq_abs _
          _ = (1 / Real.pi) * (|h - r * Real.sin p.1| / ((p.2 - r * Real.cos p.1) ^ 2 + (h - r * Real.sin p.1) ^ 2)) := by
              rw [abs_mul, abs_of_nonneg (one_div_nonneg.mpr Real.pi_pos.le),
                abs_div, abs_of_nonneg (by positivity : 0 ≤ (p.2 - r * Real.cos p.1) ^ 2 + (h - r * Real.sin p.1) ^ 2)]
          _ ≤ (1 / Real.pi) * ((h + r) / δq ^ 2) :=
              mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hnum_le (sq_pos_of_pos hδq_pos) hden_ge)
                (one_div_nonneg.mpr Real.pi_pos.le)
          _ = (h + r) / δq ^ 2 / Real.pi := by ring
      have hint_prod : IntegrableOn (fun p : ℝ × ℝ => diskKernel r h p.2 p.1)
          (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ K q) (volume.prod volume) := by
        have hvol_lt : (volume.prod volume) (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ K q) < ⊤ := by
          rw [Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_Ioo_lt_top ((measure_mono (hK_sub q)).trans_lt measure_Icc_lt_top)
        have hm_aesm : AEStronglyMeasurable (fun p : ℝ × ℝ => diskKernel r h p.2 p.1)
            ((volume.prod volume).restrict (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ K q)) :=
          hker_contOn.aestronglyMeasurable (measurableSet_Ioo.prod (hK_meas q))
        refine MeasureTheory.Integrable.mono (integrableOn_const (C := (h + r) / δq ^ 2 / Real.pi) hvol_lt.ne) hm_aesm ?_
        rw [MeasureTheory.ae_restrict_iff' (measurableSet_Ioo.prod (hK_meas q))]
        exact Filter.Eventually.of_forall fun p hp =>
          (hker_bd_q p hp).trans (by rw [Real.norm_of_nonneg (by positivity)])
      have hLHS := MeasureTheory.setIntegral_prod (fun p : ℝ × ℝ => diskKernel r h p.2 p.1) hint_prod
      have hint_prod' : IntegrableOn (fun p : ℝ × ℝ => diskKernel r h p.1 p.2)
          (K q ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) (volume.prod volume) := by
        have hswap_meas := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
        have hemb := (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ).measurableEmbedding
        have hpre : (Prod.swap : ℝ × ℝ → ℝ × ℝ) ⁻¹' (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ K q) =
            K q ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi) := by
          ext p; simp [Prod.swap]
        rw [IntegrableOn, ← hpre]
        exact (hswap_meas.integrableOn_comp_preimage hemb).mpr hint_prod
      have hRHS := MeasureTheory.setIntegral_prod (fun p : ℝ × ℝ => diskKernel r h p.1 p.2) hint_prod'
      have h_eq_prod : ∫ p in Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ K q, diskKernel r h p.2 p.1 ∂(volume.prod volume) =
          ∫ p in K q ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi), diskKernel r h p.1 p.2 ∂(volume.prod volume) := by
        have hswap_meas := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
        have hemb := (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ).measurableEmbedding
        have hpre : (Prod.swap : ℝ × ℝ → ℝ × ℝ) ⁻¹' (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ K q) =
            K q ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi) := by
          ext p; simp [Prod.swap]
        have hs1 := hswap_meas.setIntegral_preimage_emb hemb (fun p : ℝ × ℝ => diskKernel r h p.2 p.1)
          (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ K q)
        rw [hpre] at hs1
        exact hs1.symm
      rw [← hLHS, h_eq_prod, hRHS]
      refine MeasureTheory.setIntegral_congr_fun (hK_meas q) fun x hx => ?_
      have hne_c : x ^ 2 + h ^ 2 ≠ r ^ 2 := by
        intro heq
        have h1 := hx.2
        rw [heq, sub_self, abs_zero] at h1
        linarith [show (0 : ℝ) < 1 / ((q : ℝ) + 1) by positivity]
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity)]
      exact circle_kernel_integral hr hh hne_c
    have hψ_meas : AEStronglyMeasurable ψ (volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))) := by
      let Goodφ := Set.Ioo (0 : ℝ) (2 * Real.pi) \ {φ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) | r * Real.sin φ = h}
      have hGoodφ_meas : MeasurableSet Goodφ :=
        measurableSet_Ioo.diff (measurableSet_Ioo.inter (isClosed_singleton.preimage (by fun_prop)).measurableSet)
      have hcont_ψ : ContinuousOn ψ Goodφ := by
        intro φ hφ
        have hne_sin : r * Real.sin φ ≠ h := fun heq => hφ.2 ⟨hφ.1, heq⟩
        have hEq : Set.EqOn ψ (fun t => (1 / Real.pi) * (Real.arctan ((s - r * Real.cos t) / (h - r * Real.sin t)) +
            Real.arctan ((s + r * Real.cos t) / (h - r * Real.sin t)))) Goodφ := by
          intro t ht
          have hne_t : r * Real.sin t ≠ h := fun heq => ht.2 ⟨ht.1, heq⟩
          dsimp [ψ]
          have hcm : (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) =
              ((r * Real.cos t : ℝ) : ℂ) + ((r * Real.sin t : ℝ) : ℂ) * Complex.I := by
            rw [Complex.exp_ofReal_mul_I]; push_cast; ring
          rw [hcm]
          unfold factorDelta
          rw [if_neg (by
            simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
              Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
            exact hne_t)]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im,
            Complex.mul_im, mul_one, zero_add]
        refine (ContinuousAt.continuousWithinAt ?_).congr_of_eventuallyEq
          (eventually_nhdsWithin_of_forall hEq) (hEq hφ)
        have hsub_ne : h - r * Real.sin φ ≠ 0 := sub_ne_zero.mpr hne_sin.symm
        refine continuousAt_const.mul (ContinuousAt.add ?_ ?_)
        · exact Real.continuous_arctan.continuousAt.comp ((continuousAt_const.sub (continuousAt_const.mul Real.continuous_cos.continuousAt)).div
            (continuousAt_const.sub (continuousAt_const.mul Real.continuous_sin.continuousAt)) hsub_ne)
        · exact Real.continuous_arctan.continuousAt.comp ((continuousAt_const.add (continuousAt_const.mul Real.continuous_cos.continuousAt)).div
            (continuousAt_const.sub (continuousAt_const.mul Real.continuous_sin.continuousAt)) hsub_ne)
      have hcongr_vol : (Goodφ : Set ℝ) =ᵐ[volume] Set.Ioo (0 : ℝ) (2 * Real.pi) := by
        rw [MeasureTheory.ae_eq_set]
        refine ⟨measure_mono_null (fun φ hφ => absurd hφ.1.1 hφ.2) measure_empty, ?_⟩
        refine measure_mono_null (fun φ hφ => ?_) (bad_sin_Ioo_volume_zero r h hr)
        exact Classical.byContradiction fun hnot => hφ.2 ⟨hφ.1, hnot⟩
      rw [Measure.restrict_congr_set hcongr_vol.symm]
      exact hcont_ψ.aestronglyMeasurable hGoodφ_meas
    have hFq_meas : ∀ q : ℕ, AEStronglyMeasurable (fun φ => ∫ x in K q, diskKernel r h x φ)
        (volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))) := by
      intro q
      let δq : ℝ := (1 : ℝ) / ((q : ℝ) + 1) / (Real.sqrt (s ^ 2 + h ^ 2) + r)
      have hδq_pos : 0 < δq := div_pos (by positivity) (by positivity)
      have hker_contOn : ContinuousOn (fun p : ℝ × ℝ => diskKernel r h p.2 p.1)
          (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ K q) := by
        intro p hp
        dsimp [diskKernel]
        have hne_den : (p.2 - r * Real.cos p.1) ^ 2 + (h - r * Real.sin p.1) ^ 2 ≠ 0 := by
          intro h0
          have h1 : p.2 - r * Real.cos p.1 = 0 := by nlinarith [sq_nonneg (p.2 - r * Real.cos p.1), sq_nonneg (h - r * Real.sin p.1)]
          have h2 : h - r * Real.sin p.1 = 0 := by nlinarith [sq_nonneg (p.2 - r * Real.cos p.1), sq_nonneg (h - r * Real.sin p.1)]
          have hsq : p.2 ^ 2 + h ^ 2 = r ^ 2 := by
            have hsc := Real.sin_sq_add_cos_sq p.1
            have : p.2 = r * Real.cos p.1 := by linarith
            have : h = r * Real.sin p.1 := by linarith
            rw [‹p.2 = r * Real.cos p.1›, ‹h = r * Real.sin p.1›]; nlinarith
          have hge := (hp.2).2
          rw [hsq, sub_self, abs_zero] at hge
          linarith [show (0 : ℝ) < 1 / ((q : ℝ) + 1) by positivity]
        refine ContinuousAt.continuousWithinAt ?_
        exact continuousAt_const.mul ((continuousAt_const.sub (continuousAt_const.mul (Real.continuous_sin.comp continuous_fst).continuousAt)).div
          (by fun_prop) hne_den)
      have hvol_lt : volume (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ K q) < ⊤ := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_lt_top measure_Ioo_lt_top ((measure_mono (hK_sub q)).trans_lt measure_Icc_lt_top)
      have hint_prod : Integrable (fun p : ℝ × ℝ => diskKernel r h p.2 p.1)
          ((volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))).prod (volume.restrict (K q))) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        refine MeasureTheory.Integrable.mono (integrableOn_const (C := (h + r) / δq ^ 2 / Real.pi) hvol_lt.ne)
          (hker_contOn.aestronglyMeasurable (measurableSet_Ioo.prod (hK_meas q))) ?_
        rw [MeasureTheory.ae_restrict_iff' (measurableSet_Ioo.prod (hK_meas q))]
        refine Filter.Eventually.of_forall fun p hp => ?_
        have hxI := (hp.2).1
        have hxq := (hp.2).2
        let z : ℂ := (p.2 : ℂ) + (h : ℂ) * Complex.I
        let w : ℂ := (r : ℂ) * Complex.exp ((p.1 : ℂ) * Complex.I)
        have hzw_sq : ‖z - w‖ ^ 2 = (p.2 - r * Real.cos p.1) ^ 2 + (h - r * Real.sin p.1) ^ 2 := by
          have hw_eq : w = ((r * Real.cos p.1 : ℝ) : ℂ) + ((r * Real.sin p.1 : ℝ) : ℂ) * Complex.I := by
            dsimp [w]; rw [Complex.exp_ofReal_mul_I]; push_cast; ring
          have hsub : z - w = ((p.2 - r * Real.cos p.1 : ℝ) : ℂ) + ((h - r * Real.sin p.1 : ℝ) : ℂ) * Complex.I := by
            dsimp [z]; rw [hw_eq]; push_cast; ring
          rw [hsub, Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul, mul_one]
          ring
        have hz_norm : ‖z‖ ≤ Real.sqrt (s ^ 2 + h ^ 2) := by
          have hz_sq : ‖z‖ ^ 2 = p.2 ^ 2 + h ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            simp only [z, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul, mul_one]
            ring
          have hx_sq : p.2 ^ 2 ≤ s ^ 2 := sq_le_sq' hxI.1 hxI.2
          have hle : ‖z‖ ^ 2 ≤ Real.sqrt (s ^ 2 + h ^ 2) ^ 2 := by
            rw [hz_sq, Real.sq_sqrt (by positivity)]; linarith
          exact (abs_le_of_sq_le_sq' hle (Real.sqrt_nonneg _)).2
        have hw_norm : ‖w‖ = r := by
          dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        have hdiff_norm : δq ≤ ‖z - w‖ := by
          have hz_sq : ‖z‖ ^ 2 = p.2 ^ 2 + h ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            simp only [z, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul, mul_one]
            ring
          have h1 : |‖z‖ - r| * (‖z‖ + r) = |p.2 ^ 2 + h ^ 2 - r ^ 2| := by
            rw [← abs_of_nonneg (by positivity : 0 ≤ ‖z‖ + r), ← abs_mul, ← hz_sq]
            congr 1; ring
          have h2 : δq * (‖z‖ + r) ≤ |p.2 ^ 2 + h ^ 2 - r ^ 2| := by
            calc δq * (‖z‖ + r)
                ≤ δq * (Real.sqrt (s ^ 2 + h ^ 2) + r) := by gcongr
              _ = 1 / ((q : ℝ) + 1) := by dsimp [δq]; field_simp [(by positivity : Real.sqrt (s ^ 2 + h ^ 2) + r ≠ 0)]
              _ ≤ |p.2 ^ 2 + h ^ 2 - r ^ 2| := hxq
          have hzr : 0 < ‖z‖ + r := by positivity
          have h3 : δq ≤ |‖z‖ - r| := by nlinarith [h1, h2]
          exact h3.trans (by rw [← hw_norm]; exact abs_norm_sub_norm_le z w)
        have hden_ge : δq ^ 2 ≤ (p.2 - r * Real.cos p.1) ^ 2 + (h - r * Real.sin p.1) ^ 2 := by
          rw [← hzw_sq]; exact sq_le_sq' (by linarith [norm_nonneg (z - w)]) hdiff_norm
        have hnum_le : |h - r * Real.sin p.1| ≤ h + r := by
          calc |h - r * Real.sin p.1| ≤ |h| + |r * Real.sin p.1| := abs_sub _ _
            _ = h + r * |Real.sin p.1| := by rw [abs_of_pos hh, abs_mul, abs_of_pos hr]
            _ ≤ h + r * 1 := by gcongr; exact Real.abs_sin_le_one _
            _ = h + r := by ring
        calc ‖diskKernel r h p.2 p.1‖
            = |(1 / Real.pi) * ((h - r * Real.sin p.1) / ((p.2 - r * Real.cos p.1) ^ 2 + (h - r * Real.sin p.1) ^ 2))| :=
              Real.norm_eq_abs _
          _ = (1 / Real.pi) * (|h - r * Real.sin p.1| / ((p.2 - r * Real.cos p.1) ^ 2 + (h - r * Real.sin p.1) ^ 2)) := by
              rw [abs_mul, abs_of_nonneg (one_div_nonneg.mpr Real.pi_pos.le),
                abs_div, abs_of_nonneg (by positivity : 0 ≤ (p.2 - r * Real.cos p.1) ^ 2 + (h - r * Real.sin p.1) ^ 2)]
          _ ≤ (1 / Real.pi) * ((h + r) / δq ^ 2) :=
              mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hnum_le (sq_pos_of_pos hδq_pos) hden_ge)
                (one_div_nonneg.mpr Real.pi_pos.le)
          _ = (h + r) / δq ^ 2 / Real.pi := by ring
          _ ≤ ‖(h + r) / δq ^ 2 / Real.pi‖ := by rw [Real.norm_of_nonneg (by positivity)]
      exact hint_prod.integral_prod_left.aestronglyMeasurable
    have hT1 : Tendsto (fun q : ℕ => ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi), (∫ x in K q, diskKernel r h x φ))
        atTop (𝓝 (∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi), ψ φ)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        hFq_meas (integrableOn_const (C := (1 : ℝ)) measure_Ioo_lt_top.ne) ?_ ?_
      · intro q
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
        filter_upwards [compl_mem_ae_iff.mpr (bad_sin_Ioo_volume_zero r h hr)] with φ hφ_ne hφ_Ioo
        exact (hF_dom φ ⟨hφ_Ioo, hφ_ne⟩).1 q
      · rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
        filter_upwards [compl_mem_ae_iff.mpr (bad_sin_Ioo_volume_zero r h hr)] with φ hφ_ne hφ_Ioo
        exact (hF_dom φ ⟨hφ_Ioo, hφ_ne⟩).2
    let g_out : ℝ → ℝ := fun x => if r ^ 2 < x ^ 2 + h ^ 2 then 2 * h / (x ^ 2 + h ^ 2) else 0
    have hg_cont_base : Continuous (fun x : ℝ => 2 * h / (x ^ 2 + h ^ 2)) :=
      continuous_const.div (by fun_prop) (fun x => by positivity)
    have hg_meas : Measurable g_out :=
      Measurable.ite (isOpen_lt continuous_const (by fun_prop) |>.measurableSet)
        hg_cont_base.measurable measurable_const
    have hg_int : IntegrableOn g_out (Set.Icc (-s) s) := by
      refine MeasureTheory.Integrable.mono (integrableOn_const (C := 2 / h) measure_Icc_lt_top.ne) hg_meas.aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ 2 / h)]
      dsimp [g_out]
      split_ifs
      · rw [abs_of_nonneg (by positivity)]
        have hden : h ^ 2 ≤ x ^ 2 + h ^ 2 := by linarith [sq_nonneg x]
        calc 2 * h / (x ^ 2 + h ^ 2) ≤ 2 * h / h ^ 2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hh) hden
          _ = 2 / h := by field_simp [hh.ne']
      · rw [abs_zero]; positivity
    have hT2 : Tendsto (fun q : ℕ => ∫ x in K q, g_out x) atTop (𝓝 (∫ x in Set.Icc (-s) s, g_out x)) := by
      have hG_eq : ∀ q : ℕ, ∫ x in K q, g_out x = ∫ x in Set.Icc (-s) s, (K q).indicator g_out x := by
        intro q
        rw [← MeasureTheory.integral_indicator (hK_meas q), ← MeasureTheory.integral_indicator measurableSet_Icc]
        congr 1; funext x
        by_cases hxK : x ∈ K q
        · rw [Set.indicator_of_mem hxK, Set.indicator_of_mem (hK_sub q hxK), Set.indicator_of_mem hxK]
        · rw [Set.indicator_of_notMem hxK]
          by_cases hxI : x ∈ Set.Icc (-s) s
          · rw [Set.indicator_of_mem hxI, Set.indicator_of_notMem hxK]
          · rw [Set.indicator_of_notMem hxI]
      simp_rw [hG_eq]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => 2 / h)
        (fun q => hg_int.aestronglyMeasurable.indicator (hK_meas q))
        (integrableOn_const (C := 2 / h) measure_Icc_lt_top.ne) ?_ ?_
      · intro q
        refine Filter.Eventually.of_forall fun x => ?_
        by_cases hxK : x ∈ K q
        · rw [Set.indicator_of_mem hxK, Real.norm_eq_abs]
          dsimp [g_out]
          split_ifs
          · rw [abs_of_nonneg (by positivity)]
            have hden : h ^ 2 ≤ x ^ 2 + h ^ 2 := by linarith [sq_nonneg x]
            calc 2 * h / (x ^ 2 + h ^ 2) ≤ 2 * h / h ^ 2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hh) hden
              _ = 2 / h := by field_simp [hh.ne']
          · rw [abs_zero]; positivity
        · rw [Set.indicator_of_notMem hxK, norm_zero]; positivity
      · rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
        filter_upwards [compl_mem_ae_iff.mpr (eq_circle_Icc_volume_zero h r)] with x hx_ne hx_Icc
        have hdiff_c : 0 < |x ^ 2 + h ^ 2 - r ^ 2| := abs_pos.mpr (sub_ne_zero.mpr fun heq => hx_ne heq)
        obtain ⟨q₀, hq₀⟩ := exists_nat_one_div_lt hdiff_c
        refine tendsto_atTop_of_eventually_const (i₀ := q₀) fun q hq => ?_
        have hq_le : (1 : ℝ) / ((q : ℝ) + 1) ≤ (1 : ℝ) / ((q₀ : ℝ) + 1) := by gcongr
        rw [Set.indicator_of_mem (show x ∈ K q from ⟨hx_Icc, hq_le.trans hq₀.le⟩)]
    have hT1_swap : Tendsto (fun q : ℕ => ∫ x in K q, g_out x) atTop (𝓝 (∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi), ψ φ)) := by
      convert hT1 using 1
      funext q
      exact (hswap q).symm
    have hψ_int_val : ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi), ψ φ = ∫ x in Set.Icc (-s) s, g_out x :=
      tendsto_nhds_unique hT1_swap hT2
    have hfull_x : ∫ x in Set.Icc (-s) s, (2 * h / (x ^ 2 + h ^ 2)) = 4 * Real.arctan (s / h) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      let F : ℝ → ℝ := fun x => 2 * Real.arctan (x / h)
      have hderiv : ∀ x ∈ Set.uIcc (-s) s, HasDerivAt F (2 * h / (x ^ 2 + h ^ 2)) x := by
        intro x _
        have hsub : HasDerivAt (fun t : ℝ => t / h) (1 / h) x := by
          simpa using (hasDerivAt_id x).div_const h
        have ha := (Real.hasDerivAt_arctan (x / h)).comp x hsub
        exact (ha.const_mul 2).congr_deriv (by
          have hden : x ^ 2 + h ^ 2 ≠ 0 := by positivity
          field_simp [hh.ne', hden]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont_base.intervalIntegrable _ _)]
      dsimp [F]
      rw [neg_div, Real.arctan_neg]
      ring
    have hsplit_x : (∫ x in Set.Icc (-s) s, (2 * h / (x ^ 2 + h ^ 2))) =
        (∫ x in Set.Icc (-s) s, g_out x) +
        (2 * ∫ x in {x ∈ Set.Icc (-s) s | x ^ 2 + h ^ 2 ≤ r ^ 2}, h / (x ^ 2 + h ^ 2)) := by
      let S_le : Set ℝ := {x ∈ Set.Icc (-s) s | x ^ 2 + h ^ 2 ≤ r ^ 2}
      have hS_le_meas : MeasurableSet S_le :=
        measurableSet_Icc.inter (isClosed_Iic.preimage (by fun_prop : Continuous fun x : ℝ => x ^ 2 + h ^ 2) |>.measurableSet)
      have hind_eq : ∫ x in S_le, h / (x ^ 2 + h ^ 2) =
          ∫ x in Set.Icc (-s) s, (if x ^ 2 + h ^ 2 ≤ r ^ 2 then h / (x ^ 2 + h ^ 2) else 0) := by
        rw [← MeasureTheory.integral_indicator hS_le_meas, ← MeasureTheory.integral_indicator measurableSet_Icc]
        congr 1; funext x
        by_cases hxI : x ∈ Set.Icc (-s) s
        · by_cases hx_le : x ^ 2 + h ^ 2 ≤ r ^ 2
          · rw [Set.indicator_of_mem (show x ∈ S_le from ⟨hxI, hx_le⟩), Set.indicator_of_mem hxI, if_pos hx_le]
          · rw [Set.indicator_of_notMem (fun hm => hx_le hm.2), Set.indicator_of_mem hxI, if_neg hx_le]
        · rw [Set.indicator_of_notMem (fun hm => hxI hm.1), Set.indicator_of_notMem hxI]
      rw [hind_eq, ← MeasureTheory.integral_const_mul]
      have hint_base : IntegrableOn (fun x : ℝ => 2 * h / (x ^ 2 + h ^ 2)) (Set.Icc (-s) s) :=
        hg_cont_base.continuousOn.integrableOn_Icc
      have hint_le : IntegrableOn (fun x : ℝ => 2 * (if x ^ 2 + h ^ 2 ≤ r ^ 2 then h / (x ^ 2 + h ^ 2) else 0))
          (Set.Icc (-s) s) := by
        have hm_le : Measurable (fun x : ℝ => 2 * (if x ^ 2 + h ^ 2 ≤ r ^ 2 then h / (x ^ 2 + h ^ 2) else 0)) :=
          measurable_const.mul (Measurable.ite (isClosed_Iic.preimage (by fun_prop : Continuous fun x : ℝ => x ^ 2 + h ^ 2) |>.measurableSet)
            (measurable_const.div (by fun_prop)) measurable_const)
        refine MeasureTheory.Integrable.mono hint_base hm_le.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
        split_ifs
        · rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), mul_div_assoc]
        · rw [mul_zero, norm_zero]; exact norm_nonneg _
      rw [← MeasureTheory.integral_add hg_int hint_le]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
      dsimp [g_out]
      by_cases hgt : r ^ 2 < x ^ 2 + h ^ 2
      · rw [if_pos hgt, if_neg (not_le.mpr hgt), mul_zero, add_zero]
      · rw [if_neg hgt, if_pos (not_lt.mp hgt), zero_add]; ring
    have hψ_int : IntegrableOn ψ (Set.Ioo (0 : ℝ) (2 * Real.pi)) :=
      MeasureTheory.Integrable.mono (integrableOn_const (C := (1 : ℝ)) measure_Ioo_lt_top.ne) hψ_meas
        (Filter.Eventually.of_forall fun φ => by simpa [Real.norm_eq_abs] using hψ_bd φ)
    have h_rew_all : (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        (1 - factorDelta s h (Complex.exp (-(θ : ℂ) * Complex.I) * ξ₀))) =
        (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), (1 : ℝ)) -
          ∫ φ in Set.Ioo (0 : ℝ) (2 * Real.pi), ψ φ := by
      simp_rw [hθ_rew]
      have hm_fd : Measurable (fun w : ℂ => factorDelta s h w) := by
        unfold factorDelta
        refine Measurable.ite (isClosed_singleton.preimage Complex.continuous_im).measurableSet
          measurable_const ?_
        refine measurable_const.mul (Measurable.add ?_ ?_)
        · exact Real.continuous_arctan.measurable.comp
            ((measurable_const.sub Complex.continuous_re.measurable).div
              (measurable_const.sub Complex.continuous_im.measurable))
        · exact Real.continuous_arctan.measurable.comp
            ((measurable_const.add Complex.continuous_re.measurable).div
              (measurable_const.sub Complex.continuous_im.measurable))
      have hm_sub : Measurable (fun θ : ℝ => ψ (α - θ)) := by
        refine hm_fd.comp (measurable_const.mul ?_)
        exact Complex.continuous_exp.measurable.comp
          (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).measurable)
      have hψ_shift_int : IntegrableOn (fun θ => ψ (α - θ)) (Set.Ioo (0 : ℝ) (2 * Real.pi)) :=
        MeasureTheory.Integrable.mono (integrableOn_const (C := (1 : ℝ)) measure_Ioo_lt_top.ne) hm_sub.aestronglyMeasurable
          (Filter.Eventually.of_forall fun θ => by simpa [Real.norm_eq_abs] using hψ_bd (α - θ))
      rw [MeasureTheory.integral_sub (integrableOn_const (C := (1 : ℝ)) measure_Ioo_lt_top.ne)
        hψ_shift_int, h_shift]
    have hconst2pi : (∫ _θ in Set.Ioo (0 : ℝ) (2 * Real.pi), (1 : ℝ)) = 2 * Real.pi := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (by positivity), sub_zero]
    have hat_inv := Real.arctan_inv_of_pos (div_pos hs hh)
    rw [inv_div] at hat_inv
    rw [h_rew_all, hconst2pi, hψ_int_val]
    dsimp [r] at hsplit_x ⊢
    linarith [hfull_x, hsplit_x, hat_inv]

lemma measurable_factorDelta_prod (s : ℝ) (ξ₀ : ℂ) :
    Measurable (fun p : ℝ × ℝ =>
      (1 : ℝ) - factorDelta s p.2 (Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ₀)) := by
  refine measurable_const.sub ?_
  have hw_cont : Continuous (fun p : ℝ × ℝ => Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ₀) :=
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp continuous_fst).neg.mul continuous_const)).mul continuous_const
  have hcond : MeasurableSet {p : ℝ × ℝ | (Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ₀).im = p.2} :=
    isClosed_eq (Complex.continuous_im.comp hw_cont) continuous_snd |>.measurableSet
  change Measurable (fun p : ℝ × ℝ =>
    if (Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ₀).im = p.2 then 0
    else (1 / Real.pi) *
      (Real.arctan ((s - (Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ₀).re) /
        (p.2 - (Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ₀).im)) +
       Real.arctan ((s + (Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ₀).re) /
        (p.2 - (Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ₀).im))))
  refine Measurable.ite hcond measurable_const (measurable_const.mul (Measurable.add ?_ ?_))
  · exact Real.continuous_arctan.measurable.comp
      ((measurable_const.sub (Complex.continuous_re.comp hw_cont).measurable).div
        (continuous_snd.measurable.sub (Complex.continuous_im.comp hw_cont).measurable))
  · exact Real.continuous_arctan.measurable.comp
      ((measurable_const.add (Complex.continuous_re.comp hw_cont).measurable).div
        (continuous_snd.measurable.sub (Complex.continuous_im.comp hw_cont).measurable))

lemma integrableOn_factorDelta_prod (s h_top : ℝ) (ξ₀ : ℂ) :
    IntegrableOn (fun p : ℝ × ℝ =>
        (1 : ℝ) - factorDelta s p.2 (Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ₀))
      (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) h_top) := by
  have hvol_lt : volume (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) h_top) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top
  refine MeasureTheory.Integrable.mono (integrableOn_const (C := (2 : ℝ)) hvol_lt.ne)
    (measurable_factorDelta_prod s ξ₀).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun p => ?_
  have hb := one_sub_factorDelta_bounds s p.2 (Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ₀)
  rw [Real.norm_of_nonneg hb.1, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact hb.2

end CircleIntegralAndMean

section HeightIntegralsFTC

lemma arctan_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  let g : ℝ → ℝ := fun t => t - Real.arctan t
  have hg0 : g 0 = 0 := by dsimp only [g]; simp
  have hderiv : ∀ t : ℝ, HasDerivAt g (t ^ 2 / (1 + t ^ 2)) t := by
    intro t
    have h1t : 1 + t ^ 2 ≠ 0 := by positivity
    exact ((hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)).congr_deriv (by
      field_simp [h1t]; ring)
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    fun t _ => (hderiv t).continuousAt.continuousWithinAt
  have hg_nn : ∀ t ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv g t := by
    intro t _
    rw [(hderiv t).deriv]
    positivity
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hg_cont
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt) hg_nn
  have hle := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  rw [hg0] at hle
  dsimp [g] at hle
  linarith

lemma integral_four_arctan_div {s h_top : ℝ} (hs : 0 < s) (hh : 0 < h_top) :
    ∫ h in Set.Ioo (0 : ℝ) h_top, 4 * Real.arctan (h / s) =
      2 * h_top * ((2 * (h_top / s) * Real.arctan (h_top / s) - Real.log (1 + (h_top / s) ^ 2)) / (h_top / s)) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hh.le]
  let F : ℝ → ℝ := fun h => 4 * h * Real.arctan (h / s) - 2 * s * Real.log (1 + (h / s) ^ 2)
  have hderiv : ∀ h ∈ Set.uIcc 0 h_top, HasDerivAt F (4 * Real.arctan (h / s)) h := by
    intro h _
    have h1 : 1 + (h / s) ^ 2 ≠ 0 := by positivity
    have hsub : HasDerivAt (fun t : ℝ => t / s) (1 / s) h := by
      simpa using (hasDerivAt_id h).div_const s
    have harctan := (Real.hasDerivAt_arctan (h / s)).comp h hsub
    have hmul := ((hasDerivAt_id h).const_mul 4).mul harctan
    have hsq : HasDerivAt (fun t : ℝ => 1 + (t / s) ^ 2) (2 * (h / s) * (1 / s)) h :=
      ((hasDerivAt_const h (1 : ℝ)).add (hsub.pow 2)).congr_deriv (by
        simp only [Nat.cast_ofNat, pow_one, zero_add]; ring)
    have hlog := (hsq.log h1).const_mul (2 * s)
    exact (hmul.sub hlog).congr_deriv (by
      simp only [id_eq, Function.comp_apply, mul_one]; field_simp [hs.ne', h1]; ring)
  have hcont : Continuous (fun h : ℝ => 4 * Real.arctan (h / s)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  dsimp [F]
  have hf0 : 4 * (0 : ℝ) * Real.arctan (0 / s) - 2 * s * Real.log (1 + (0 / s) ^ 2) = 0 := by simp
  rw [hf0, sub_zero]
  field_simp [hs.ne', hh.ne']
  ring

lemma integral_sub_disk_le_four_norm {s h_top : ℝ} (hs : 0 < s) (hh : 0 < h_top) (ξ₀ : ℂ) :
    ∫ h in Set.Ioo (0 : ℝ) h_top,
        (2 * ∫ x in {x ∈ Set.Icc (-s) s | x ^ 2 + h ^ 2 ≤ ‖ξ₀‖ ^ 2}, h / (x ^ 2 + h ^ 2)) ≤
      4 * ‖ξ₀‖ := by
  let r : ℝ := ‖ξ₀‖
  by_cases hr0 : r = 0
  · have hemp : ∀ h ∈ Set.Ioo (0 : ℝ) h_top, {x ∈ Set.Icc (-s) s | x ^ 2 + h ^ 2 ≤ r ^ 2} = ∅ := by
      intro h hhIoo
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, hr0]
      intro _; linarith [sq_nonneg x, sq_pos_of_pos hhIoo.1]
    have hrew : ∫ h in Set.Ioo (0 : ℝ) h_top,
        (2 * ∫ x in {x ∈ Set.Icc (-s) s | x ^ 2 + h ^ 2 ≤ r ^ 2}, h / (x ^ 2 + h ^ 2)) = 0 := by
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun h hhIoo => by
        rw [hemp h hhIoo, MeasureTheory.setIntegral_empty (μ := volume), mul_zero])]
      exact MeasureTheory.integral_zero _ _
    change ∫ h in Set.Ioo (0 : ℝ) h_top,
        (2 * ∫ x in {x ∈ Set.Icc (-s) s | x ^ 2 + h ^ 2 ≤ r ^ 2}, h / (x ^ 2 + h ^ 2)) ≤ 4 * r
    rw [hrew, hr0, mul_zero]
  have hr : 0 < r := lt_of_le_of_ne (norm_nonneg ξ₀) (Ne.symm hr0)
  let G_θh : ℝ × ℝ → ℝ := fun p =>
    (1 : ℝ) - factorDelta s p.2 (Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ₀)
  have hint_prod := integrableOn_factorDelta_prod s h_top ξ₀
  have hint_right : IntegrableOn (fun h => ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), G_θh (θ, h))
      (Set.Ioo (0 : ℝ) h_top) := by
    have hswap_meas := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
    have hemb := (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ).measurableEmbedding
    have hpre : (Prod.swap : ℝ × ℝ → ℝ × ℝ) ⁻¹' (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) h_top) =
        Set.Ioo (0 : ℝ) h_top ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi) := by
      ext p; simp [Prod.swap]
    have hint_prod_p : IntegrableOn G_θh
        (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) h_top) (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.volume_eq_prod]; exact hint_prod
    have hint_sw : IntegrableOn (fun p : ℝ × ℝ => G_θh (p.2, p.1))
        (Set.Ioo (0 : ℝ) h_top ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) (volume.prod volume) := by
      rw [← hpre]
      exact (hswap_meas.integrableOn_comp_preimage hemb).mpr hint_prod_p
    rw [IntegrableOn, ← Measure.prod_restrict] at hint_sw
    exact hint_sw.integral_prod_left
  let diskVal : ℝ → ℝ := fun h =>
    2 * ∫ x in {x ∈ Set.Icc (-s) s | x ^ 2 + h ^ 2 ≤ r ^ 2}, h / (x ^ 2 + h ^ 2)
  have hEq_disk : ∀ h ∈ Set.Ioo (0 : ℝ) h_top,
      diskVal h = (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), G_θh (θ, h)) - 4 * Real.arctan (h / s) := by
    intro h hhIoo
    have hm := factorDelta_circle_mean_eq hs hhIoo.1 ξ₀
    dsimp [diskVal, G_θh, r]
    linarith [hm]
  have hcont_at : IntegrableOn (fun h : ℝ => 4 * Real.arctan (h / s)) (Set.Ioo (0 : ℝ) h_top) :=
    (by fun_prop : Continuous fun h : ℝ => 4 * Real.arctan (h / s)).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hint_disk : IntegrableOn diskVal (Set.Ioo (0 : ℝ) h_top) :=
    (hint_right.sub hcont_at).congr_fun (fun h hhIoo => (hEq_disk h hhIoo).symm) measurableSet_Ioo
  let m : ℝ := min h_top r
  have hm_pos : 0 < m := lt_min hh hr
  have hm_le_h : m ≤ h_top := min_le_left _ _
  have hm_le_r : m ≤ r := min_le_right _ _
  have hpt_bd : ∀ h ∈ Set.Ioo (0 : ℝ) m,
      diskVal h ≤ 4 * Real.arctan (Real.sqrt (r ^ 2 - h ^ 2) / h) := by
    intro h hhIoo
    have hh0 : 0 < h := hhIoo.1
    have hhr : h < r := hhIoo.2.trans_le hm_le_r
    let u : ℝ := Real.sqrt (r ^ 2 - h ^ 2)
    have hu_pos : 0 < u := Real.sqrt_pos.mpr (by nlinarith)
    have hu_sq : u ^ 2 = r ^ 2 - h ^ 2 := Real.sq_sqrt (by nlinarith)
    have hsub : {x ∈ Set.Icc (-s) s | x ^ 2 + h ^ 2 ≤ r ^ 2} ⊆ Set.Icc (-u) u := by
      intro x hx
      have hx2 : x ^ 2 ≤ u ^ 2 := by linarith [hx.2, hu_sq]
      exact abs_le_of_sq_le_sq' hx2 hu_pos.le
    have hint_u : IntegrableOn (fun x : ℝ => h / (x ^ 2 + h ^ 2)) (Set.Icc (-u) u) :=
      (continuous_const.div (by fun_prop) (fun x => by positivity)).continuousOn.integrableOn_Icc
    have hmono : ∫ x in {x ∈ Set.Icc (-s) s | x ^ 2 + h ^ 2 ≤ r ^ 2}, h / (x ^ 2 + h ^ 2) ≤
        ∫ x in Set.Icc (-u) u, h / (x ^ 2 + h ^ 2) :=
      MeasureTheory.setIntegral_mono_set hint_u (ae_of_all _ fun x => by positivity)
        (HasSubset.Subset.eventuallyLE hsub)
    have hu_val : 2 * ∫ x in Set.Icc (-u) u, h / (x ^ 2 + h ^ 2) = 4 * Real.arctan (u / h) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      let F_u : ℝ → ℝ := fun x => Real.arctan (x / h)
      have hderiv : ∀ x ∈ Set.uIcc (-u) u, HasDerivAt F_u (h / (x ^ 2 + h ^ 2)) x := by
        intro x _
        have hd : HasDerivAt (fun t : ℝ => t / h) (1 / h) x := by
          simpa using (hasDerivAt_id x).div_const h
        have ha := (Real.hasDerivAt_arctan (x / h)).comp x hd
        exact ha.congr_deriv (by
          have hden : x ^ 2 + h ^ 2 ≠ 0 := by positivity
          field_simp [hh0.ne', hden]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.div (by fun_prop) (fun x => by positivity)).intervalIntegrable _ _)]
      dsimp [F_u]; rw [neg_div, Real.arctan_neg]; ring
    calc diskVal h
        = 2 * ∫ x in {x ∈ Set.Icc (-s) s | x ^ 2 + h ^ 2 ≤ r ^ 2}, h / (x ^ 2 + h ^ 2) := rfl
      _ ≤ 2 * ∫ x in Set.Icc (-u) u, h / (x ^ 2 + h ^ 2) := mul_le_mul_of_nonneg_left hmono (by norm_num)
      _ = 4 * Real.arctan (u / h) := hu_val
  have hzero_hi : ∀ h ∈ Set.Ioo m h_top, diskVal h = 0 := by
    intro h hhIoo
    have hr_lt : r < h := by
      rcases min_cases h_top r with ⟨hm1, _⟩ | ⟨hm1, _⟩
      · linarith [hhIoo.1, hhIoo.2]
      · linarith [hhIoo.1]
    have hemp : {x ∈ Set.Icc (-s) s | x ^ 2 + h ^ 2 ≤ r ^ 2} = ∅ := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _; nlinarith [sq_nonneg x]
    dsimp [diskVal]; rw [hemp, MeasureTheory.setIntegral_empty, mul_zero]
  have hsplit_top : ∫ h in Set.Ioo (0 : ℝ) h_top, diskVal h =
      ∫ h in Set.Ioo (0 : ℝ) m, diskVal h := by
    rcases eq_or_lt_of_le hm_le_h with hmeq | hmlt
    · rw [hmeq]
    · have hae := Ioo_split_ae_eq hm_pos hmlt
      have hdisj : Disjoint (Set.Ioo (0 : ℝ) m) (Set.Ioo m h_top) :=
        Set.disjoint_left.mpr fun x hx1 hx2 => by linarith [hx1.2, hx2.1]
      have hi1 : IntegrableOn diskVal (Set.Ioo (0 : ℝ) m) :=
        hint_disk.mono_set (Set.Ioo_subset_Ioo_right hmlt.le)
      have hi2 : IntegrableOn diskVal (Set.Ioo m h_top) :=
        hint_disk.mono_set (Set.Ioo_subset_Ioo_left hm_pos.le)
      rw [← MeasureTheory.setIntegral_congr_set hae,
        MeasureTheory.setIntegral_union hdisj measurableSet_Ioo hi1 hi2,
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hzero_hi,
        MeasureTheory.integral_zero, add_zero]
  let g_arc : ℝ → ℝ := fun h => 4 * Real.arctan (Real.sqrt (r ^ 2 - h ^ 2) / h)
  have hg_meas : Measurable g_arc :=
    measurable_const.mul (Real.continuous_arctan.measurable.comp
      ((Real.continuous_sqrt.measurable.comp (by fun_prop)).div measurable_id))
  have hg_int : IntegrableOn g_arc (Set.Ioo (0 : ℝ) m) := by
    refine MeasureTheory.Integrable.mono (integrableOn_const (C := 2 * Real.pi) measure_Ioo_lt_top.ne)
      hg_meas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun h => ?_
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    dsimp [g_arc]
    have ha := abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan (Real.sqrt (r ^ 2 - h ^ 2) / h),
      Real.arctan_lt_pi_div_two (Real.sqrt (r ^ 2 - h ^ 2) / h)⟩
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    linarith
  have hle_g : ∫ h in Set.Ioo (0 : ℝ) m, diskVal h ≤ ∫ h in Set.Ioo (0 : ℝ) m, g_arc h := by
    refine MeasureTheory.setIntegral_mono_on (hint_disk.mono_set (Set.Ioo_subset_Ioo_right hm_le_h))
      hg_int measurableSet_Ioo hpt_bd
  let K_h : ℕ → Set ℝ := fun q =>
    Set.Icc (m / ((q : ℝ) + 2)) (m * ((q : ℝ) + 1) / ((q : ℝ) + 2))
  have hK_sub : ∀ q : ℕ, K_h q ⊆ Set.Ioo (0 : ℝ) m := by
    intro q h hh_mem
    have hq2 : (0 : ℝ) < (q : ℝ) + 2 := by positivity
    have hq1 : (0 : ℝ) < m / ((q : ℝ) + 2) := div_pos hm_pos hq2
    have hqm : m * ((q : ℝ) + 1) / ((q : ℝ) + 2) < m := by
      rw [div_lt_iff₀ hq2]; nlinarith [hm_pos]
    exact ⟨hq1.trans_le hh_mem.1, hh_mem.2.trans_lt hqm⟩
  have hT_g : Tendsto (fun q : ℕ => ∫ h in K_h q, g_arc h) atTop
      (𝓝 (∫ h in Set.Ioo (0 : ℝ) m, g_arc h)) := by
    have hrew : ∀ q : ℕ, ∫ h in K_h q, g_arc h =
        ∫ h in Set.Ioo (0 : ℝ) m, (K_h q).indicator g_arc h := by
      intro q
      rw [← MeasureTheory.integral_indicator measurableSet_Icc,
        ← MeasureTheory.integral_indicator measurableSet_Ioo]
      congr 1; funext h
      by_cases hk : h ∈ K_h q
      · rw [Set.indicator_of_mem hk, Set.indicator_of_mem (hK_sub q hk), Set.indicator_of_mem hk]
      · rw [Set.indicator_of_notMem hk]
        by_cases hi : h ∈ Set.Ioo (0 : ℝ) m
        · rw [Set.indicator_of_mem hi, Set.indicator_of_notMem hk]
        · rw [Set.indicator_of_notMem hi]
    simp_rw [hrew]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => 2 * Real.pi)
      (fun q => hg_int.aestronglyMeasurable.indicator measurableSet_Icc)
      (integrableOn_const (C := 2 * Real.pi) (hs := measure_Ioo_lt_top.ne)) ?_ ?_
    · intro q
      refine Filter.Eventually.of_forall fun h => ?_
      by_cases hk : h ∈ K_h q
      · calc ‖(K_h q).indicator g_arc h‖ = |g_arc h| := by rw [Set.indicator_of_mem hk, Real.norm_eq_abs]
          _ = 4 * |Real.arctan (Real.sqrt (r ^ 2 - h ^ 2) / h)| := by
            dsimp [g_arc]; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
          _ ≤ 2 * Real.pi := by
            have ha := abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan (Real.sqrt (r ^ 2 - h ^ 2) / h),
              Real.arctan_lt_pi_div_two (Real.sqrt (r ^ 2 - h ^ 2) / h)⟩
            linarith
      · rw [Set.indicator_of_notMem hk, norm_zero]; positivity
    · rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
      refine Filter.Eventually.of_forall fun h hhIoo => ?_
      obtain ⟨q₁, hq₁⟩ := exists_nat_one_div_lt (show 0 < h / m from div_pos hhIoo.1 hm_pos)
      obtain ⟨q₂, hq₂⟩ := exists_nat_one_div_lt (show 0 < (m - h) / m from div_pos (sub_pos.mpr hhIoo.2) hm_pos)
      refine tendsto_atTop_of_eventually_const (i₀ := max q₁ q₂) fun q hq => ?_
      have hq1_le : (q₁ : ℝ) + 1 ≤ (q : ℝ) + 2 := by exact_mod_cast (by omega : q₁ + 1 ≤ q + 2)
      have hq2_le : (q₂ : ℝ) + 1 ≤ (q : ℝ) + 2 := by exact_mod_cast (by omega : q₂ + 1 ≤ q + 2)
      have hlo : m / ((q : ℝ) + 2) ≤ h := by
        have h1 : (1 : ℝ) / ((q : ℝ) + 2) ≤ (1 : ℝ) / ((q₁ : ℝ) + 1) := by gcongr
        have h2 := h1.trans hq₁.le
        rw [div_le_div_iff₀ (by positivity) hm_pos] at h2
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hhi : h ≤ m * ((q : ℝ) + 1) / ((q : ℝ) + 2) := by
        have h1 : (1 : ℝ) / ((q : ℝ) + 2) ≤ (1 : ℝ) / ((q₂ : ℝ) + 1) := by gcongr
        have h2 := h1.trans hq₂.le
        rw [div_le_div_iff₀ (by positivity) hm_pos] at h2
        rw [le_div_iff₀ (by positivity)]
        linarith
      rw [Set.indicator_of_mem (show h ∈ K_h q from ⟨hlo, hhi⟩)]
  have hKq_le : ∀ q : ℕ, ∫ h in K_h q, g_arc h ≤ 4 * r := by
    intro q
    let a : ℝ := m / ((q : ℝ) + 2)
    let b : ℝ := m * ((q : ℝ) + 1) / ((q : ℝ) + 2)
    have ha_pos : 0 < a := div_pos hm_pos (by positivity)
    have hab : a ≤ b := by
      dsimp [a, b]
      have hq1 : (1 : ℝ) ≤ (q : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) q]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hm_pos.le hq1) (by positivity)
    have hb_lt_r : b < r := by
      have hbm : b < m := by dsimp [b]; rw [div_lt_iff₀ (by positivity)]; nlinarith [hm_pos]
      exact hbm.trans_le hm_le_r
    have hI : ∫ h in K_h q, g_arc h = ∫ h in a..b, g_arc h := by
      change ∫ h in Set.Icc a b, g_arc h = ∫ h in a..b, g_arc h
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]
    let G : ℝ → ℝ := fun h => 4 * h * Real.arctan (Real.sqrt (r ^ 2 - h ^ 2) / h) - 4 * Real.sqrt (r ^ 2 - h ^ 2)
    have hderiv : ∀ h ∈ Set.uIcc a b, HasDerivAt G (g_arc h) h := by
      intro h hhIcc
      rw [Set.uIcc_of_le hab] at hhIcc
      have hh0 : 0 < h := ha_pos.trans_le hhIcc.1
      have hhr : h < r := hhIcc.2.trans_lt hb_lt_r
      have hr2_pos : 0 < r ^ 2 - h ^ 2 := by nlinarith
      have hr2_ne : r ^ 2 - h ^ 2 ≠ 0 := hr2_pos.ne'
      let u : ℝ := Real.sqrt (r ^ 2 - h ^ 2)
      have hu_pos : 0 < u := Real.sqrt_pos.mpr hr2_pos
      have hu_sq : u ^ 2 = r ^ 2 - h ^ 2 := Real.sq_sqrt hr2_pos.le
      have h_in : HasDerivAt (fun t : ℝ => r ^ 2 - t ^ 2) (-2 * h) h :=
        ((hasDerivAt_const h (r ^ 2)).sub ((hasDerivAt_id h).pow 2)).congr_deriv (by
          simp only [Nat.cast_ofNat, pow_one, id_eq]; ring)
      have h_sqrt : HasDerivAt (fun t : ℝ => Real.sqrt (r ^ 2 - t ^ 2)) (-h / u) h :=
        (h_in.sqrt hr2_ne).congr_deriv (by dsimp [u]; ring)
      have h_div : HasDerivAt (fun t : ℝ => Real.sqrt (r ^ 2 - t ^ 2) / t) ((-r ^ 2) / (h ^ 2 * u)) h :=
        (h_sqrt.div (hasDerivAt_id h) hh0.ne').congr_deriv (by
          simp only [id_eq]; field_simp [hh0.ne', hu_pos.ne']; nlinarith [hu_sq])
      have h_arc : HasDerivAt (fun t : ℝ => Real.arctan (Real.sqrt (r ^ 2 - t ^ 2) / t)) (-1 / u) h :=
        h_div.arctan.congr_deriv (by
          have hr_ne : r ≠ 0 := hr.ne'
          have hden : 1 + (Real.sqrt (r ^ 2 - h ^ 2) / h) ^ 2 ≠ 0 := by positivity
          have hu_def : Real.sqrt (r ^ 2 - h ^ 2) = u := rfl
          rw [hu_def]
          field_simp [hh0.ne', hu_pos.ne', hr_ne, hden]
          nlinarith [hu_sq])
      have h_prod := ((hasDerivAt_id h).const_mul 4).mul h_arc
      exact (h_prod.sub (h_sqrt.const_mul 4)).congr_deriv (by
        simp only [id_eq]; dsimp [g_arc]; field_simp [hu_pos.ne']; ring)
    have hcont_g : ContinuousOn g_arc (Set.Icc a b) := by
      intro h hhIcc
      have hh0 : 0 < h := ha_pos.trans_le hhIcc.1
      refine ContinuousAt.continuousWithinAt ?_
      dsimp [g_arc]
      exact continuousAt_const.mul (Real.continuous_arctan.continuousAt.comp
        ((Real.continuous_sqrt.continuousAt.comp (by fun_prop)).div continuousAt_id hh0.ne'))
    rw [hI, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_g.intervalIntegrable_of_Icc hab)]
    have hGb : G b ≤ 0 := by
      dsimp [G]
      have h_nn : 0 ≤ Real.sqrt (r ^ 2 - b ^ 2) / b := div_nonneg (Real.sqrt_nonneg _) (ha_pos.trans_le hab).le
      have h_le := arctan_le_self_of_nonneg h_nn
      have h1 : b * Real.arctan (Real.sqrt (r ^ 2 - b ^ 2) / b) ≤ Real.sqrt (r ^ 2 - b ^ 2) := by
        calc b * Real.arctan (Real.sqrt (r ^ 2 - b ^ 2) / b)
            ≤ b * (Real.sqrt (r ^ 2 - b ^ 2) / b) := mul_le_mul_of_nonneg_left h_le (ha_pos.trans_le hab).le
          _ = Real.sqrt (r ^ 2 - b ^ 2) := mul_div_cancel₀ _ (ha_pos.trans_le hab).ne'
      linarith
    have hGa : -4 * r ≤ G a := by
      dsimp [G]
      have h_nn : 0 ≤ Real.sqrt (r ^ 2 - a ^ 2) / a := div_nonneg (Real.sqrt_nonneg _) ha_pos.le
      have ha_arc_nn : 0 ≤ Real.arctan (Real.sqrt (r ^ 2 - a ^ 2) / a) := by
        have h0 := Real.arctan_mono h_nn
        rwa [Real.arctan_zero] at h0
      have h_prod_nn : 0 ≤ 4 * a * Real.arctan (Real.sqrt (r ^ 2 - a ^ 2) / a) := by positivity
      have hsq_le : Real.sqrt (r ^ 2 - a ^ 2) ≤ r := by
        rw [Real.sqrt_le_iff]
        exact ⟨hr.le, by linarith [sq_nonneg a]⟩
      linarith
    linarith
  have hg_le_4r : ∫ h in Set.Ioo (0 : ℝ) m, g_arc h ≤ 4 * r :=
    le_of_tendsto hT_g (Filter.Eventually.of_forall hKq_le)
  exact hsplit_top.symm ▸ hle_g.trans hg_le_4r

end HeightIntegralsFTC

section MainH3Assembly

private lemma sliceDeficit_eval_neg (G : ℂ[X]) (θ h : ℝ) :
    (({x : ℝ | (slicePoly G 0 (θ + Real.pi) h).eval x = 0}).ncard : ℝ) =
      (({x : ℝ | (slicePoly G 0 θ (-h)).eval x = 0}).ncard : ℝ) := by
  have heq : {x : ℝ | (slicePoly G 0 (θ + Real.pi) h).eval x = 0} =
      {x : ℝ | (slicePoly G 0 θ (-h)).eval (-x) = 0} := by
    ext x
    simp only [Set.mem_setOf_eq, slicePoly_eval, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    have hpt : Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) * (((-x : ℝ) : ℂ) + ((-h : ℝ) : ℂ) * Complex.I) := by
      push_cast; rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    rw [hpt]
  rw [heq]
  exact congrArg (Nat.cast (R := ℝ)) (ncard_neg_preimage fun x => (slicePoly G 0 θ (-h)).eval x = 0)

private lemma hd₀_int_rect_aux {n : ℕ} (hn1 : 1 ≤ n) (G : ℂ[X]) (hG : G.Monic)
    (hdG : G.natDegree = n) {h_top : ℝ} (htop_pos : 0 < h_top) :
    let d₀ : ℝ → ℝ → ℝ := fun θ h =>
      (n : ℝ) - (({x : ℝ | (slicePoly G 0 θ h).eval x = 0}).ncard : ℝ)
    IntegrableOn (fun p : ℝ × ℝ => d₀ p.1 p.2)
      (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) h_top) := by
  intro d₀
  let Bad2π : Set ℝ := {θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) | Real.sin ((n : ℝ) * θ) = 0}
  have hBad2π_null : volume Bad2π = 0 := by
    simpa [Bad2π] using badAngles_Ioo_volume_zero 0 (2 * Real.pi) n hn1 0
  let Good2π : Set ℝ := Set.Ioo (0 : ℝ) (2 * Real.pi) \ Bad2π
  have hBad2π_meas : MeasurableSet Bad2π :=
    measurableSet_Ioo.inter (isClosed_singleton.preimage (by fun_prop) |>.measurableSet)
  have hGood2π_meas : MeasurableSet Good2π := measurableSet_Ioo.diff hBad2π_meas
  have hF_G_cont : Continuous (fun q : (ℝ × ℝ) × ℝ => (slicePoly G 0 q.1.1 q.1.2).eval q.2) := by
    have hev : (fun q : (ℝ × ℝ) × ℝ => (slicePoly G 0 q.1.1 q.1.2).eval q.2) =
        fun q => (G.eval (Complex.exp ((q.1.1 : ℂ) * Complex.I) * ((q.2 : ℂ) + (q.1.2 : ℂ) * Complex.I))).im := by
      ext q; simp [slicePoly_eval]
    rw [hev]
    exact Complex.continuous_im.comp (G.continuous.comp
      ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_fst.fst).mul continuous_const)).mul
        ((Complex.continuous_ofReal.comp continuous_snd).add
          ((Complex.continuous_ofReal.comp continuous_fst.snd).mul continuous_const))))
  have hfin_G2π : ∀ p ∈ Good2π ×ˢ (Set.univ : Set ℝ),
      {x : ℝ | (slicePoly G 0 p.1 p.2).eval x = 0}.Finite ∧
      ({x : ℝ | (slicePoly G 0 p.1 p.2).eval x = 0}).ncard ≤ n := by
    rintro ⟨θ, h⟩ ⟨hθ, _⟩
    have hsin : Real.sin (0 + (n : ℝ) * θ) ≠ 0 := by
      rw [zero_add]; exact fun h0 => hθ.2 ⟨hθ.1, h0⟩
    exact ⟨(slicePoly_ncard_le hG hdG hsin).2.1, (slicePoly_ncard_le hG hdG hsin).2.2⟩
  have hjoint_meas := aestronglyMeasurable_ncard_eq_zero _ hF_G_cont (Good2π ×ˢ Set.univ)
    (hGood2π_meas.prod MeasurableSet.univ) n hfin_G2π
  have hd₀_prod_aesm : AEStronglyMeasurable (fun p : ℝ × ℝ => d₀ p.1 p.2)
      ((volume : Measure (ℝ × ℝ)).restrict (Good2π ×ˢ Set.univ)) := by
    let S_all : Set (ℝ × ℝ) := Good2π ×ˢ (Set.univ : Set ℝ)
    let g : ℝ × ℝ → ℝ := fun p =>
      if p ∈ S_all then (n : ℝ) - ∑ j ∈ Finset.range (n + 1),
        (if p ∈ S_all ∩ {q | ({x : ℝ | (slicePoly G 0 q.1 q.2).eval x = 0}).ncard = j}
         then (j : ℝ) else 0) else 0
    have hg_meas : Measurable g := by
      refine Measurable.ite (hGood2π_meas.prod MeasurableSet.univ) ?_ measurable_const
      refine measurable_const.sub (Finset.measurable_sum _ fun j hj => ?_)
      exact Measurable.ite (hjoint_meas j (by have := Finset.mem_range.mp hj; omega))
        measurable_const measurable_const
    refine hg_meas.aestronglyMeasurable.congr ?_
    change ∀ᵐ p : ℝ × ℝ ∂volume.restrict (Good2π ×ˢ Set.univ), g p = d₀ p.1 p.2
    rw [MeasureTheory.ae_restrict_iff' (hGood2π_meas.prod MeasurableSet.univ)]
    refine Filter.Eventually.of_forall fun p hp => ?_
    dsimp only [g, d₀]
    rw [if_pos hp]
    have hcard := (hfin_G2π p hp).2
    have hsum : ∑ j ∈ Finset.range (n + 1),
        (if p ∈ S_all ∩ {q | ({x : ℝ | (slicePoly G 0 q.1 q.2).eval x = 0}).ncard = j}
         then (j : ℝ) else 0) = (({x : ℝ | (slicePoly G 0 p.1 p.2).eval x = 0}).ncard : ℝ) := by
      rw [Finset.sum_eq_single ({x : ℝ | (slicePoly G 0 p.1 p.2).eval x = 0}).ncard]
      · rw [if_pos ⟨hp, rfl⟩]
      · intro j _ hjne; rw [if_neg fun hm => hjne hm.2.symm]
      · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hcard)) hm
    rw [hsum]
  have hvol_Good2π : volume Good2π < ⊤ :=
    (measure_mono Set.diff_subset).trans_lt measure_Ioo_lt_top
  have hprod_ae : ((Good2π ×ˢ Set.Ioo (0 : ℝ) h_top : Set (ℝ × ℝ))) =ᵐ[volume]
      (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) h_top : Set (ℝ × ℝ)) := by
    rw [MeasureTheory.ae_eq_set]
    constructor
    · refine measure_mono_null (fun p hp => ?_) (by simp : volume (∅ : Set (ℝ × ℝ)) = 0)
      exfalso
      exact hp.2 ⟨hp.1.1.1, hp.1.2⟩
    · have hsub : (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) h_top) \
          (Good2π ×ˢ Set.Ioo (0 : ℝ) h_top) ⊆ Bad2π ×ˢ Set.Ioo (0 : ℝ) h_top := by
        rintro ⟨θ, h⟩ ⟨⟨hθ, hh⟩, hnot⟩
        refine ⟨⟨hθ, Classical.byContradiction fun hnb => hnot ⟨⟨hθ, fun hb => hnb hb.2⟩, hh⟩⟩, hh⟩
      refine measure_mono_null hsub ?_
      rw [Measure.volume_eq_prod, Measure.prod_prod, hBad2π_null, zero_mul]
  rw [IntegrableOn, Measure.restrict_congr_set hprod_ae.symm]
  have hvol_rect : volume (Good2π ×ˢ Set.Ioo (0 : ℝ) h_top) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top hvol_Good2π measure_Ioo_lt_top
  have haesm : AEStronglyMeasurable (fun p : ℝ × ℝ => d₀ p.1 p.2)
      (volume.restrict (Good2π ×ˢ Set.Ioo (0 : ℝ) h_top)) := by
    refine hd₀_prod_aesm.mono_measure ?_
    exact Measure.restrict_mono (Set.prod_mono_right (Set.subset_univ _)) le_rfl
  refine MeasureTheory.Integrable.mono (integrableOn_const (C := (n : ℝ)) hvol_rect.ne) haesm ?_
  rw [MeasureTheory.ae_restrict_iff' (hGood2π_meas.prod measurableSet_Ioo)]
  refine Filter.Eventually.of_forall fun p hp => ?_
  have hbd := (hfin_G2π p ⟨hp.1, Set.mem_univ p.2⟩).2
  have hbdR : (({x : ℝ | (slicePoly G 0 p.1 p.2).eval x = 0}).ncard : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hbd
  have hnn : 0 ≤ d₀ p.1 p.2 := by dsimp [d₀]; linarith
  have hle : d₀ p.1 p.2 ≤ (n : ℝ) := by
    dsimp [d₀]
    linarith [Nat.cast_nonneg (α := ℝ) ({x : ℝ | (slicePoly G 0 p.1 p.2).eval x = 0}).ncard]
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Nat.cast_nonneg n)]
  exact hle

private lemma hd₀_2pi_le_aux {n : ℕ} (hn1 : 1 ≤ n) (G : ℂ[X]) (hG : G.Monic)
    (hdG : G.natDegree = n)
    (hD : (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
      (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) ≤ (4 : ℝ) / 5)
    {h_top : ℝ} (htop_pos : 0 < h_top) :
    let d₀ : ℝ → ℝ → ℝ := fun θ h =>
      (n : ℝ) - (({x : ℝ | (slicePoly G 0 θ h).eval x = 0}).ncard : ℝ)
    IntegrableOn (fun p : ℝ × ℝ => d₀ p.1 p.2)
      (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) h_top) →
    (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ∫ h in Set.Ioo (0 : ℝ) h_top, d₀ θ h) ≤
      (8 : ℝ) / 5 := by
  intro d₀ hd₀_int_rect
  have hd₀_full := slice_integrable_and_rolle_le (k := 0) (by omega : 0 < n) (by omega : 1 ≤ n - 0) hG hdG
  have hd₀_slice_int : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      Integrable (fun h : ℝ => d₀ θ h) := by
    filter_upwards [hd₀_full.1] with θ hθ
    simpa [d₀, slicePoly] using hθ
  have hd₀_outer_int : IntegrableOn (fun θ : ℝ => ∫ h : ℝ, d₀ θ h) (Set.Ioo (0 : ℝ) Real.pi) := by
    simpa [d₀, slicePoly] using hd₀_full.2.1
  have hae_split := Ioo_split_ae_eq Real.pi_pos (by linarith [Real.pi_pos] : Real.pi < 2 * Real.pi)
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) Real.pi) (Set.Ioo Real.pi (2 * Real.pi)) :=
    Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, h2.1]
  have hint_outer_2pi : IntegrableOn (fun θ : ℝ => ∫ h in Set.Ioo (0 : ℝ) h_top, d₀ θ h)
      (Set.Ioo (0 : ℝ) (2 * Real.pi)) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hd₀_int_rect
    exact hd₀_int_rect.integral_prod_left
  have hi1 : IntegrableOn (fun θ : ℝ => ∫ h in Set.Ioo (0 : ℝ) h_top, d₀ θ h) (Set.Ioo (0 : ℝ) Real.pi) :=
    hint_outer_2pi.mono_set (Set.Ioo_subset_Ioo_right (by linarith [Real.pi_pos]))
  have hi2 : IntegrableOn (fun θ : ℝ => ∫ h in Set.Ioo (0 : ℝ) h_top, d₀ θ h) (Set.Ioo Real.pi (2 * Real.pi)) :=
    hint_outer_2pi.mono_set (Set.Ioo_subset_Ioo_left Real.pi_pos.le)
  have hsplit_2pi : ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ∫ h in Set.Ioo (0 : ℝ) h_top, d₀ θ h =
      (∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h in Set.Ioo (0 : ℝ) h_top, d₀ θ h) +
      (∫ θ in Set.Ioo Real.pi (2 * Real.pi), ∫ h in Set.Ioo (0 : ℝ) h_top, d₀ θ h) := by
    rw [← MeasureTheory.setIntegral_congr_set hae_split,
      MeasureTheory.setIntegral_union hdisj measurableSet_Ioo hi1 hi2]
  have hshift_pi : (∫ θ in Set.Ioo Real.pi (2 * Real.pi), ∫ h in Set.Ioo (0 : ℝ) h_top, d₀ θ h) =
      ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h in Set.Ioo (-h_top) 0, d₀ θ h := by
    have mp_add := measurePreserving_add_right (volume : Measure ℝ) Real.pi
    have emb_add := (MeasurableEquiv.addRight Real.pi).measurableEmbedding
    have hpre_add : (fun θ : ℝ => θ + Real.pi) ⁻¹' Set.Ioo Real.pi (2 * Real.pi) = Set.Ioo (0 : ℝ) Real.pi := by
      ext θ; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro hh <;> exact ⟨by linarith [hh.1, hh.2], by linarith [hh.1, hh.2]⟩
    have h1 := mp_add.setIntegral_preimage_emb emb_add
      (fun θ : ℝ => ∫ h in Set.Ioo (0 : ℝ) h_top, d₀ θ h) (Set.Ioo Real.pi (2 * Real.pi))
    rw [hpre_add] at h1
    rw [← h1]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    have hcon : ∀ h : ℝ, d₀ (θ + Real.pi) h = d₀ θ (-h) := fun h => by
      dsimp [d₀]; rw [sliceDeficit_eval_neg G θ h]
    simp_rw [hcon]
    have mp_neg := Measure.measurePreserving_neg (volume : Measure ℝ)
    have emb_neg := (MeasurableEquiv.neg ℝ).measurableEmbedding
    have hpre_neg : (fun h : ℝ => -h) ⁻¹' Set.Ioo (-h_top) 0 = Set.Ioo (0 : ℝ) h_top := by
      ext h; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro hh <;> exact ⟨by linarith [hh.1, hh.2], by linarith [hh.1, hh.2]⟩
    have h2 := mp_neg.setIntegral_preimage_emb emb_neg (fun h : ℝ => d₀ θ h) (Set.Ioo (-h_top) 0)
    rw [hpre_neg] at h2
    exact h2
  have hBadπ_null : volume {θ ∈ Set.Ioo (0 : ℝ) Real.pi | Real.sin ((n : ℝ) * θ) = 0} = 0 := by
    simpa using badAngles_Ioo_volume_zero 0 Real.pi n hn1 0
  have hae_pi : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      θ ∈ Set.Ioo (0 : ℝ) Real.pi ∧ Real.sin ((n : ℝ) * θ) ≠ 0 := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [compl_mem_ae_iff.mpr hBadπ_null] with θ hθ hIoo
    refine ⟨hIoo, fun h0 => hθ ⟨hIoo, h0⟩⟩
  have hi2_shift : IntegrableOn (fun θ : ℝ => ∫ h in Set.Ioo (-h_top) 0, d₀ θ h) (Set.Ioo (0 : ℝ) Real.pi) := by
    have mp_add := measurePreserving_add_right (volume : Measure ℝ) Real.pi
    have emb_add := (MeasurableEquiv.addRight Real.pi).measurableEmbedding
    have hpre_add : (fun θ : ℝ => θ + Real.pi) ⁻¹' Set.Ioo Real.pi (2 * Real.pi) = Set.Ioo (0 : ℝ) Real.pi := by
      ext θ; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro hh <;> exact ⟨by linarith [hh.1, hh.2], by linarith [hh.1, hh.2]⟩
    have hi_pre : IntegrableOn (fun θ : ℝ => ∫ h in Set.Ioo (0 : ℝ) h_top, d₀ (θ + Real.pi) h) (Set.Ioo (0 : ℝ) Real.pi) := by
      rw [IntegrableOn, ← hpre_add]
      exact (mp_add.integrableOn_comp_preimage emb_add).mpr hi2
    refine hi_pre.congr_fun (fun θ _ => ?_) measurableSet_Ioo
    have hcon : ∀ h : ℝ, d₀ (θ + Real.pi) h = d₀ θ (-h) := fun h => by
      dsimp [d₀]; rw [sliceDeficit_eval_neg G θ h]
    simp_rw [hcon]
    have mp_neg := Measure.measurePreserving_neg (volume : Measure ℝ)
    have emb_neg := (MeasurableEquiv.neg ℝ).measurableEmbedding
    have hpre_neg : (fun h : ℝ => -h) ⁻¹' Set.Ioo (-h_top) 0 = Set.Ioo (0 : ℝ) h_top := by
      ext h; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro hh <;> exact ⟨by linarith [hh.1, hh.2], by linarith [hh.1, hh.2]⟩
    have h2 := mp_neg.setIntegral_preimage_emb emb_neg (fun h : ℝ => d₀ θ h) (Set.Ioo (-h_top) 0)
    rw [hpre_neg] at h2
    exact h2
  have hpt_le : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      (∫ h in Set.Ioo (0 : ℝ) h_top, d₀ θ h) + (∫ h in Set.Ioo (-h_top) 0, d₀ θ h) ≤
        ∫ h : ℝ, d₀ θ h := by
    filter_upwards [hae_pi, hd₀_slice_int] with θ hθ hθ_int
    have hsin : Real.sin (0 + (n : ℝ) * θ) ≠ 0 := by rw [zero_add]; exact hθ.2
    have hnn : ∀ h : ℝ, 0 ≤ d₀ θ h := fun h => by
      have hle := (slicePoly_ncard_le hG hdG hsin (h := h)).2.2
      have hleR : (({x : ℝ | (slicePoly G 0 θ h).eval x = 0}).ncard : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
      dsimp [d₀]; linarith
    have hdisj_h : Disjoint (Set.Ioo (0 : ℝ) h_top) (Set.Ioo (-h_top) 0) :=
      Set.disjoint_left.mpr fun h h1 h2 => by linarith [h1.1, h2.2]
    rw [← MeasureTheory.setIntegral_union hdisj_h measurableSet_Ioo hθ_int.integrableOn hθ_int.integrableOn]
    exact MeasureTheory.setIntegral_le_integral hθ_int (ae_of_all _ hnn)
  rw [hsplit_2pi, hshift_pi, ← MeasureTheory.integral_add hi1 hi2_shift]
  have hmono_int := MeasureTheory.integral_mono_ae (hi1.add hi2_shift) hd₀_outer_int hpt_le
  have hD_85 : (∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, d₀ θ h) ≤ 8 / 5 := by
    have heq_f : ∀ θ h : ℝ, d₀ θ h =
        (n : ℝ) - (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ) := fun θ h => by
      dsimp [d₀]; simp_rw [slicePoly_eval, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    simp_rw [heq_f] at hmono_int ⊢
    linarith
  exact hmono_int.trans hD_85

private lemma factorDelta_double_term_le {s h_top : ℝ} (hs : 0 < s) (hh : 0 < h_top) (ξ₀ : ℂ) :
    (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ∫ h in Set.Ioo (0 : ℝ) h_top,
      (1 - factorDelta s h (Complex.exp (-(θ : ℂ) * Complex.I) * ξ₀))) ≤
    2 * h_top * ((2 * (h_top / s) * Real.arctan (h_top / s) - Real.log (1 + (h_top / s) ^ 2)) /
      (h_top / s)) + 4 * ‖ξ₀‖ := by
  let g : ℝ × ℝ → ℝ := fun p => 1 - factorDelta s p.2 (Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ₀)
  have hg_int : IntegrableOn g (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) h_top)
      (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.volume_eq_prod]
    exact integrableOn_factorDelta_prod s h_top ξ₀
  have hLHS_p := MeasureTheory.setIntegral_prod g hg_int
  have hswap_meas := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
  have hemb := (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ).measurableEmbedding
  have hpre : (Prod.swap : ℝ × ℝ → ℝ × ℝ) ⁻¹' (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) h_top) =
      Set.Ioo (0 : ℝ) h_top ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi) := by
    ext p; simp [Prod.swap]
  have hg_int_sw : IntegrableOn (fun p : ℝ × ℝ => g (p.2, p.1))
      (Set.Ioo (0 : ℝ) h_top ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) (volume.prod volume) := by
    rw [IntegrableOn, ← hpre]
    exact (hswap_meas.integrableOn_comp_preimage hemb).mpr hg_int
  have hRHS_p := MeasureTheory.setIntegral_prod (fun p : ℝ × ℝ => g (p.2, p.1)) hg_int_sw
  have h_eq_prod : ∫ p in Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) h_top, g p ∂(volume.prod volume) =
      ∫ p in Set.Ioo (0 : ℝ) h_top ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi), g (p.2, p.1) ∂(volume.prod volume) := by
    have hs1 := hswap_meas.setIntegral_preimage_emb hemb g
      (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) h_top)
    rw [hpre] at hs1
    exact hs1.symm
  change ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ∫ h in Set.Ioo (0 : ℝ) h_top, g (θ, h) ≤ _
  rw [← hLHS_p, h_eq_prod, hRHS_p]
  have hinner_eq : ∀ h ∈ Set.Ioo (0 : ℝ) h_top,
      (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), g (θ, h)) =
        4 * Real.arctan (h / s) +
          2 * ∫ x in {x ∈ Set.Icc (-s) s | x ^ 2 + h ^ 2 ≤ ‖ξ₀‖ ^ 2}, h / (x ^ 2 + h ^ 2) :=
    fun h hhIoo => factorDelta_circle_mean_eq hs hhIoo.1 ξ₀
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hinner_eq]
  have hcont_at : IntegrableOn (fun h : ℝ => 4 * Real.arctan (h / s)) (Set.Ioo (0 : ℝ) h_top) :=
    (by fun_prop : Continuous fun h : ℝ => 4 * Real.arctan (h / s)).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hsum_int : IntegrableOn (fun h : ℝ => 4 * Real.arctan (h / s) +
      2 * ∫ x in {x ∈ Set.Icc (-s) s | x ^ 2 + h ^ 2 ≤ ‖ξ₀‖ ^ 2}, h / (x ^ 2 + h ^ 2))
      (Set.Ioo (0 : ℝ) h_top) := by
    have hg_left : IntegrableOn (fun h : ℝ => ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), g (θ, h))
        (Set.Ioo (0 : ℝ) h_top) := by
      rw [IntegrableOn, ← Measure.prod_restrict] at hg_int_sw
      exact hg_int_sw.integral_prod_left
    exact hg_left.congr_fun hinner_eq measurableSet_Ioo
  have hdisk_int : IntegrableOn (fun h : ℝ =>
      2 * ∫ x in {x ∈ Set.Icc (-s) s | x ^ 2 + h ^ 2 ≤ ‖ξ₀‖ ^ 2}, h / (x ^ 2 + h ^ 2))
      (Set.Ioo (0 : ℝ) h_top) :=
    (hsum_int.sub hcont_at).congr_fun (fun h _ => by dsimp; ring) measurableSet_Ioo
  rw [MeasureTheory.integral_add hcont_at hdisk_int, integral_four_arctan_div hs hh]
  exact add_le_add le_rfl (integral_sub_disk_le_four_norm hs hh ξ₀)

private lemma integrableOn_sum_factorDelta_prod {m : ℕ} (s h_top : ℝ) (ξ : Fin m → ℂ) :
    IntegrableOn (fun p : ℝ × ℝ => ∑ i : Fin m,
        (1 - factorDelta s p.2 (Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ i)))
      (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) h_top) := by
  have hgen : ∀ S : Finset (Fin m),
      IntegrableOn (fun p : ℝ × ℝ => ∑ i ∈ S,
        (1 - factorDelta s p.2 (Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ i)))
        (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) h_top) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [integrableOn_zero]
    | @insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (integrableOn_factorDelta_prod s h_top (ξ a)).add ih
  exact hgen Finset.univ

private lemma hd₀_meas_θ_aux {n : ℕ} (G : ℂ[X]) (hG : G.Monic) (hdG : G.natDegree = n)
    {θ : ℝ} (hsin : Real.sin ((n : ℝ) * θ) ≠ 0) :
    Measurable (fun h : ℝ => (n : ℝ) - (({x : ℝ | (slicePoly G 0 θ h).eval x = 0}).ncard : ℝ)) := by
  have hF_θ_cont : Continuous (fun p : ℝ × ℝ => (slicePoly G 0 θ p.1).eval p.2) := by
    have hev : (fun p : ℝ × ℝ => (slicePoly G 0 θ p.1).eval p.2) =
        fun p => (G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((p.2 : ℂ) + (p.1 : ℂ) * Complex.I))).im := by
      ext p; simp [slicePoly_eval]
    rw [hev]; fun_prop
  have hsin' : Real.sin (0 + (n : ℝ) * θ) ≠ 0 := by simpa using hsin
  have hm_j := aestronglyMeasurable_ncard_eq_zero _ hF_θ_cont Set.univ MeasurableSet.univ n
    (fun h _ => ⟨(slicePoly_ncard_le hG hdG hsin').2.1, (slicePoly_ncard_le hG hdG hsin').2.2⟩)
  let g : ℝ → ℝ := fun h => (n : ℝ) - ∑ j ∈ Finset.range (n + 1),
    (if ({x : ℝ | (slicePoly G 0 θ h).eval x = 0}).ncard = j then (j : ℝ) else 0)
  have hg_meas : Measurable g := by
    refine measurable_const.sub (Finset.measurable_sum _ fun j hj => ?_)
    have hm0 := hm_j j (by have := Finset.mem_range.mp hj; omega)
    rw [Set.univ_inter] at hm0
    exact Measurable.ite hm0 measurable_const measurable_const
  have hg_eq : g = fun h => (n : ℝ) - (({x : ℝ | (slicePoly G 0 θ h).eval x = 0}).ncard : ℝ) := by
    ext h; dsimp only [g]
    have hle := (slicePoly_ncard_le hG hdG (h := h) hsin').2.2
    rw [Finset.sum_eq_single ({x : ℝ | (slicePoly G 0 θ h).eval x = 0}).ncard]
    · rw [if_pos rfl]
    · intro j _ hjne; rw [if_neg hjne.symm]
    · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hm
  rwa [← hg_eq]

private lemma hF_double_le_aux {n k : ℕ} (hn1 : 1 ≤ n) (G : ℂ[X]) (hG : G.Monic) (hdG : G.natDegree = n)
    (hD : (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
      (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) ≤ (4 : ℝ) / 5)
    (ξ : Fin (n - k) → ℂ) {S s h_top γ : ℝ} (hξ_S : (∑ i : Fin (n - k), ‖ξ i‖) ≤ S)
    (hs_pos : 0 < s) (htop_pos : 0 < h_top) (hγ1 : γ < 1)
    (hcond : ((n - k : ℕ) : ℝ) *
        ((2 * (h_top / s) * Real.arctan (h_top / s) - Real.log (1 + (h_top / s) ^ 2)) /
          (Real.pi * (h_top / s))) +
        (2 * S + 4 / 5) / (Real.pi * h_top) <
      (1 - γ) * (((n - k : ℕ) : ℝ) - (k : ℝ) - 1)) :
    let m : ℕ := n - k
    let T : ℝ := (m : ℝ) - (k : ℝ) - 1
    let d₀ : ℝ → ℝ → ℝ := fun θ h =>
      (n : ℝ) - (({x : ℝ | (slicePoly G 0 θ h).eval x = 0}).ncard : ℝ)
    let F : ℝ → ℝ → ℝ := fun θ h =>
      (∑ i : Fin m, (1 - factorDelta s h (Complex.exp (-(θ : ℂ) * Complex.I) * ξ i))) + d₀ θ h
    IntegrableOn (fun θ : ℝ => ∫ h in Set.Ioo (0 : ℝ) h_top, F θ h) (Set.Ioo (0 : ℝ) (2 * Real.pi)) ∧
    (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ∫ h in Set.Ioo (0 : ℝ) h_top, F θ h) <
      (2 * Real.pi * h_top) * ((1 - γ) * T) := by
  intro m T d₀ F
  have hu_pos : 0 < h_top / s := div_pos htop_pos hs_pos
  have hd₀_int_rect : IntegrableOn (fun p : ℝ × ℝ => d₀ p.1 p.2)
      (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) h_top) :=
    hd₀_int_rect_aux hn1 G hG hdG htop_pos
  have hd₀_2pi_le : (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ∫ h in Set.Ioo (0 : ℝ) h_top, d₀ θ h) ≤
      (8 : ℝ) / 5 :=
    hd₀_2pi_le_aux hn1 G hG hdG hD htop_pos hd₀_int_rect
  have hsum_int_rect : IntegrableOn (fun p : ℝ × ℝ => ∑ i : Fin m,
      (1 - factorDelta s p.2 (Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ i)))
      (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) h_top) :=
    integrableOn_sum_factorDelta_prod s h_top ξ
  have hF_int_rect : IntegrableOn (fun p : ℝ × ℝ => F p.1 p.2)
      (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) h_top) :=
    hsum_int_rect.add hd₀_int_rect
  have hF_outer_int : IntegrableOn (fun θ : ℝ => ∫ h in Set.Ioo (0 : ℝ) h_top, F θ h)
      (Set.Ioo (0 : ℝ) (2 * Real.pi)) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hF_int_rect
    exact hF_int_rect.integral_prod_left
  refine ⟨hF_outer_int, ?_⟩
  have hsplit_F : (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ∫ h in Set.Ioo (0 : ℝ) h_top, F θ h) =
      (∑ i : Fin m, ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ∫ h in Set.Ioo (0 : ℝ) h_top,
        (1 - factorDelta s h (Complex.exp (-(θ : ℂ) * Complex.I) * ξ i))) +
      (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ∫ h in Set.Ioo (0 : ℝ) h_top, d₀ θ h) := by
    have hF_p : IntegrableOn (fun p : ℝ × ℝ => F p.1 p.2)
        (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) h_top) (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.volume_eq_prod]; exact hF_int_rect
    have hs_p : IntegrableOn (fun p : ℝ × ℝ => ∑ i : Fin m,
        (1 - factorDelta s p.2 (Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ i)))
        (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) h_top) (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.volume_eq_prod]; exact hsum_int_rect
    have hd_p : IntegrableOn (fun p : ℝ × ℝ => d₀ p.1 p.2)
        (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) h_top) (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.volume_eq_prod]; exact hd₀_int_rect
    have h_eq_add : ∫ p in Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) h_top, F p.1 p.2 ∂(volume.prod volume) =
        (∫ p in Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) h_top,
          ∑ i : Fin m, (1 - factorDelta s p.2 (Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ i)) ∂(volume.prod volume)) +
        (∫ p in Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) h_top, d₀ p.1 p.2 ∂(volume.prod volume)) :=
      MeasureTheory.integral_add hs_p hd_p
    have h_eq_sum : (∫ p in Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) h_top,
          ∑ i : Fin m, (1 - factorDelta s p.2 (Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ i)) ∂(volume.prod volume)) =
        ∑ i : Fin m, ∫ p in Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) h_top,
          (1 - factorDelta s p.2 (Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ i)) ∂(volume.prod volume) := by
      have hS : ∀ S_fin : Finset (Fin m),
          (∫ p in Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) h_top,
            ∑ i ∈ S_fin, (1 - factorDelta s p.2 (Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ i)) ∂(volume.prod volume)) =
          ∑ i ∈ S_fin, ∫ p in Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) h_top,
            (1 - factorDelta s p.2 (Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ i)) ∂(volume.prod volume) := by
        intro S_fin
        induction S_fin using Finset.induction_on with
        | empty => simp
        | @insert a S_rest ha ih =>
          simp_rw [Finset.sum_insert ha]
          have ha_i : IntegrableOn (fun p : ℝ × ℝ => 1 - factorDelta s p.2 (Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ a))
              (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) h_top) (volume.prod volume) := by
            rw [IntegrableOn, ← Measure.volume_eq_prod]; exact integrableOn_factorDelta_prod s h_top (ξ a)
          have hS_i : IntegrableOn (fun p : ℝ × ℝ => ∑ i ∈ S_rest, (1 - factorDelta s p.2 (Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ i)))
              (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) h_top) (volume.prod volume) := by
            clear ih ha
            induction S_rest using Finset.induction_on with
            | empty => simp [integrableOn_zero]
            | @insert b S' hb ih' =>
              simp_rw [Finset.sum_insert hb]
              have hb_i : IntegrableOn (fun p : ℝ × ℝ => 1 - factorDelta s p.2 (Complex.exp (-(p.1 : ℂ) * Complex.I) * ξ b))
                  (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) h_top) (volume.prod volume) := by
                rw [IntegrableOn, ← Measure.volume_eq_prod]; exact integrableOn_factorDelta_prod s h_top (ξ b)
              exact hb_i.add ih'
          rw [MeasureTheory.integral_add ha_i hS_i, ih]
      exact hS Finset.univ
    rw [← MeasureTheory.setIntegral_prod (fun p : ℝ × ℝ => F p.1 p.2) hF_p, h_eq_add, h_eq_sum,
      MeasureTheory.setIntegral_prod (fun p : ℝ × ℝ => d₀ p.1 p.2) hd_p]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact MeasureTheory.setIntegral_prod _ (by
      rw [IntegrableOn, ← Measure.volume_eq_prod]; exact integrableOn_factorDelta_prod s h_top (ξ i))
  have hsum_all := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    factorDelta_double_term_le hs_pos htop_pos (ξ i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at hsum_all
  have hS_bd : (m : ℝ) * (2 * h_top * ((2 * (h_top / s) * Real.arctan (h_top / s) -
        Real.log (1 + (h_top / s) ^ 2)) / (h_top / s))) + 4 * (∑ i : Fin m, ‖ξ i‖) + 8 / 5 ≤
      (2 * Real.pi * h_top) * (((n - k : ℕ) : ℝ) *
        ((2 * (h_top / s) * Real.arctan (h_top / s) - Real.log (1 + (h_top / s) ^ 2)) /
          (Real.pi * (h_top / s))) + (2 * S + 4 / 5) / (Real.pi * h_top)) := by
    have hm_eq : (m : ℝ) = ((n - k : ℕ) : ℝ) := rfl
    have hsum_le_S : 4 * (∑ i : Fin m, ‖ξ i‖) ≤ 4 * S := by linarith
    have hid : (2 * Real.pi * h_top) * (((n - k : ℕ) : ℝ) *
          ((2 * (h_top / s) * Real.arctan (h_top / s) - Real.log (1 + (h_top / s) ^ 2)) /
            (Real.pi * (h_top / s))) + (2 * S + 4 / 5) / (Real.pi * h_top)) =
        ((n - k : ℕ) : ℝ) * (2 * h_top * ((2 * (h_top / s) * Real.arctan (h_top / s) -
          Real.log (1 + (h_top / s) ^ 2)) / (h_top / s))) + 4 * S + 8 / 5 := by
      field_simp [Real.pi_pos.ne', htop_pos.ne', hu_pos.ne']
      ring
    linarith
  have h_strict_2pi : (2 * Real.pi * h_top) * (((n - k : ℕ) : ℝ) *
        ((2 * (h_top / s) * Real.arctan (h_top / s) - Real.log (1 + (h_top / s) ^ 2)) /
          (Real.pi * (h_top / s))) + (2 * S + 4 / 5) / (Real.pi * h_top)) <
      (2 * Real.pi * h_top) * ((1 - γ) * T) :=
    mul_lt_mul_of_pos_left hcond (by positivity)
  linarith [hsplit_F, hsum_all, hd₀_2pi_le, hS_bd, h_strict_2pi]

private lemma measurable_factorDelta_section (s θ : ℝ) (ξ₀ : ℂ) :
    Measurable (fun h : ℝ => (1 : ℝ) - factorDelta s h (Complex.exp (-(θ : ℂ) * Complex.I) * ξ₀)) := by
  let w : ℂ := Complex.exp (-(θ : ℂ) * Complex.I) * ξ₀
  change Measurable (fun h : ℝ => (1 : ℝ) - factorDelta s h w)
  refine measurable_const.sub ?_
  unfold factorDelta
  refine Measurable.ite (isClosed_eq continuous_const continuous_id).measurableSet
    measurable_const (measurable_const.mul (Measurable.add ?_ ?_))
  · exact Real.continuous_arctan.measurable.comp
      (measurable_const.div (measurable_id.sub measurable_const))
  · exact Real.continuous_arctan.measurable.comp
      (measurable_const.div (measurable_id.sub measurable_const))

set_option maxHeartbeats 800000 in
theorem h3_solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1.H3 := by
  intro n k hk2 hk2n G hG hdG hcG hD ξ hξ S s h_top γ hS0 hξ_S hs_pos htop_pos hγ0 hγ1 hcond
  have hn1 : 1 ≤ n := by omega
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hu_pos : 0 < h_top / s := div_pos htop_pos hs_pos
  have hat_pos : 0 < (2 * (h_top / s) * Real.arctan (h_top / s) - Real.log (1 + (h_top / s) ^ 2)) /
      (Real.pi * (h_top / s)) :=
    div_pos (arctan_sub_log_pos hu_pos) (mul_pos Real.pi_pos hu_pos)
  have hSterm_pos : 0 < (2 * S + 4 / 5) / (Real.pi * h_top) :=
    div_pos (by linarith) (mul_pos Real.pi_pos htop_pos)
  have hLHS_pos : 0 < ((n - k : ℕ) : ℝ) *
      ((2 * (h_top / s) * Real.arctan (h_top / s) - Real.log (1 + (h_top / s) ^ 2)) /
        (Real.pi * (h_top / s))) +
      (2 * S + 4 / 5) / (Real.pi * h_top) :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) hat_pos.le) hSterm_pos
  have hRHS_pos : 0 < (1 - γ) * (((n - k : ℕ) : ℝ) - (k : ℝ) - 1) := hLHS_pos.trans hcond
  have hT_pos : 0 < ((n - k : ℕ) : ℝ) - (k : ℝ) - 1 := by
    nlinarith
  have hk_lt_n : k < n := by omega
  let m : ℕ := n - k
  let T : ℝ := (m : ℝ) - (k : ℝ) - 1
  let d₀ : ℝ → ℝ → ℝ := fun θ h =>
    (n : ℝ) - (({x : ℝ | (slicePoly G 0 θ h).eval x = 0}).ncard : ℝ)
  let Bad2π : Set ℝ := {θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) | Real.sin ((n : ℝ) * θ) = 0}
  have hBad2π_null : volume Bad2π = 0 := by
    simpa [Bad2π] using badAngles_Ioo_volume_zero 0 (2 * Real.pi) n hn1 0
  let Good2π : Set ℝ := Set.Ioo (0 : ℝ) (2 * Real.pi) \ Bad2π
  let F : ℝ → ℝ → ℝ := fun θ h =>
    (∑ i : Fin m, (1 - factorDelta s h (Complex.exp (-(θ : ℂ) * Complex.I) * ξ i))) + d₀ θ h
  obtain ⟨hF_outer_int, hF_double_le⟩ :=
    hF_double_le_aux hn1 G hG hdG hD ξ hξ_S hs_pos htop_pos hγ1 hcond
  have hθ_ex : ∃ θ ∈ Good2π, (∫ h in Set.Ioo (0 : ℝ) h_top, F θ h) < h_top * ((1 - γ) * T) := by
    by_contra! h_all
    have hge_const : (2 * Real.pi) * (h_top * ((1 - γ) * T)) ≤
        ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ∫ h in Set.Ioo (0 : ℝ) h_top, F θ h := by
      have h1 : (2 * Real.pi) * (h_top * ((1 - γ) * T)) =
          ∫ _θ in Set.Ioo (0 : ℝ) (2 * Real.pi), (h_top * ((1 - γ) * T)) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal (by positivity)]
      rw [h1]
      refine MeasureTheory.integral_mono_ae (integrableOn_const (C := h_top * ((1 - γ) * T))
        (hs := measure_Ioo_lt_top.ne)) hF_outer_int ?_
      rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [compl_mem_ae_iff.mpr hBad2π_null] with θ hθ hIoo
      exact h_all θ ⟨hIoo, fun hb => hθ ⟨hIoo, hb.2⟩⟩
    linarith
  obtain ⟨θ, hθ_good, hθ_lt⟩ := hθ_ex
  have hθ_Ioo : θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := hθ_good.1
  have hsin : Real.sin ((n : ℝ) * θ) ≠ 0 := fun h0 => hθ_good.2 ⟨hθ_Ioo, h0⟩
  have hsin0 : Real.sin (0 + (n : ℝ) * θ) ≠ 0 := by rwa [zero_add]
  have hd₀_meas_θ : Measurable (fun h : ℝ => d₀ θ h) :=
    hd₀_meas_θ_aux G hG hdG hsin
  have hF_meas_θ : Measurable (fun h : ℝ => F θ h) :=
    (Finset.measurable_sum _ fun i _ => measurable_factorDelta_section s θ (ξ i)).add hd₀_meas_θ
  have hF_nn_θ : ∀ h : ℝ, 0 ≤ F θ h := fun h => by
    have hs_nn : 0 ≤ ∑ i : Fin m, (1 - factorDelta s h (Complex.exp (-(θ : ℂ) * Complex.I) * ξ i)) :=
      Finset.sum_nonneg fun i _ => (one_sub_factorDelta_bounds s h _).1
    have hd_nn : 0 ≤ d₀ θ h := by
      have hle := (slicePoly_ncard_le (α := 0) (θ := θ) (h := h) hG hdG hsin0).2.2
      have hleR : (({x : ℝ | (slicePoly G 0 θ h).eval x = 0}).ncard : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
      dsimp [d₀]; linarith
    exact add_nonneg hs_nn hd_nn
  have hF_int_θ : IntegrableOn (fun h : ℝ => F θ h) (Set.Ioo (0 : ℝ) h_top) := by
    have hbd_θ : ∀ h : ℝ, F θ h ≤ 2 * (m : ℝ) + (n : ℝ) := fun h => by
      have hs_le : ∑ i : Fin m, (1 - factorDelta s h (Complex.exp (-(θ : ℂ) * Complex.I) * ξ i)) ≤ 2 * (m : ℝ) := by
        calc ∑ i : Fin m, (1 - factorDelta s h (Complex.exp (-(θ : ℂ) * Complex.I) * ξ i))
            ≤ ∑ _i : Fin m, (2 : ℝ) := Finset.sum_le_sum fun i _ => (one_sub_factorDelta_bounds s h _).2
          _ = 2 * (m : ℝ) := by simp [Finset.sum_const, mul_comm]
      have hd_le : d₀ θ h ≤ (n : ℝ) := by
        dsimp [d₀]
        linarith [Nat.cast_nonneg (α := ℝ) ({x : ℝ | (slicePoly G 0 θ h).eval x = 0}).ncard]
      linarith
    refine MeasureTheory.Integrable.mono
      (integrableOn_const (C := 2 * (m : ℝ) + (n : ℝ)) (hs := measure_Ioo_lt_top.ne))
      hF_meas_θ.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun h => ?_
    rw [Real.norm_of_nonneg (hF_nn_θ h), Real.norm_of_nonneg (by positivity)]
    exact hbd_θ h
  let N_θ : Set ℝ := {h ∈ Set.Ioo (0 : ℝ) h_top | ∃ i : Fin m, (Complex.exp (-(θ : ℂ) * Complex.I) * ξ i).im = h}
  have hN_fin : N_θ.Finite := by
    have hsub : N_θ ⊆ (Finset.univ.image (fun i : Fin m => (Complex.exp (-(θ : ℂ) * Complex.I) * ξ i).im) : Set ℝ) := by
      intro h hh
      obtain ⟨_, i, hi⟩ := hh
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
    exact (Finset.finite_toSet _).subset hsub
  have hN_meas : MeasurableSet N_θ := hN_fin.measurableSet
  have hN_null : volume N_θ = 0 := hN_fin.measure_zero volume
  let M_θ : Set ℝ := {h ∈ Set.Ioo (0 : ℝ) h_top | T < F θ h}
  have hM_meas : MeasurableSet M_θ :=
    measurableSet_Ioo.inter (hF_meas_θ measurableSet_Ioi)
  have hM_vol_lt : volume M_θ < ENNReal.ofReal ((1 - γ) * h_top) := by
    have hmark := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (μ := volume.restrict (Set.Ioo (0 : ℝ) h_top))
      (ae_of_all _ hF_nn_θ) hF_int_θ T
    have hsub_ge : M_θ ⊆ {h : ℝ | T ≤ F θ h} := fun _ hh => hh.2.le
    have hmeas_le : volume.real M_θ ≤ (volume.restrict (Set.Ioo (0 : ℝ) h_top)).real {h : ℝ | T ≤ F θ h} := by
      have hM_eq : (volume.restrict (Set.Ioo (0 : ℝ) h_top)) M_θ = volume M_θ := by
        rw [Measure.restrict_apply hM_meas, Set.inter_eq_left.mpr fun _ hh => hh.1]
      rw [Measure.real_def, Measure.real_def, ← hM_eq]
      exact ENNReal.toReal_mono (by
        rw [Measure.restrict_apply' measurableSet_Ioo]
        exact (measure_mono Set.inter_subset_right).trans_lt measure_Ioo_lt_top |>.ne)
        (measure_mono hsub_ge)
    have hmul_lt : T * volume.real M_θ < h_top * ((1 - γ) * T) := by
      have h1 : T * volume.real M_θ ≤
          T * (volume.restrict (Set.Ioo (0 : ℝ) h_top)).real {h : ℝ | T ≤ F θ h} :=
        mul_le_mul_of_nonneg_left hmeas_le hT_pos.le
      exact h1.trans_lt (hmark.trans_lt hθ_lt)
    have hreal_lt : volume.real M_θ < (1 - γ) * h_top := by
      have : T * volume.real M_θ < T * ((1 - γ) * h_top) := by linarith
      exact (mul_lt_mul_iff_right₀ hT_pos).mp this
    have hM_ne_top : volume M_θ ≠ ⊤ :=
      ((measure_mono (fun _ hh => hh.1)).trans_lt measure_Ioo_lt_top).ne
    rw [← ENNReal.ofReal_toReal hM_ne_top]
    exact ENNReal.ofReal_lt_ofReal_iff (mul_pos h1γ htop_pos) |>.mpr hreal_lt
  let h_set : Set ℝ := Set.Ioo (0 : ℝ) h_top \ (M_θ ∪ N_θ)
  have hh_meas : MeasurableSet h_set := measurableSet_Ioo.diff (hM_meas.union hN_meas)
  have hh_sub : h_set ⊆ Set.Ioo (0 : ℝ) h_top := Set.diff_subset
  have hh_vol : ENNReal.ofReal (γ * h_top) ≤ volume h_set := by
    have hunion_le : volume (M_θ ∪ N_θ) ≤ volume M_θ := by
      calc volume (M_θ ∪ N_θ) ≤ volume M_θ + volume N_θ := measure_union_le M_θ N_θ
        _ = volume M_θ := by rw [hN_null, add_zero]
    have hcompl : volume (Set.Ioo (0 : ℝ) h_top) ≤ volume h_set + volume (M_θ ∪ N_θ) := by
      calc volume (Set.Ioo (0 : ℝ) h_top)
          ≤ volume (h_set ∪ (M_θ ∪ N_θ)) := measure_mono (fun x hx => by
              by_cases hm : x ∈ M_θ ∪ N_θ
              · exact Or.inr hm
              · exact Or.inl ⟨hx, hm⟩)
        _ ≤ volume h_set + volume (M_θ ∪ N_θ) := measure_union_le _ _
    have hmn_ne : volume (M_θ ∪ N_θ) ≠ ⊤ :=
      (hunion_le.trans_lt (hM_vol_lt.trans ENNReal.ofReal_lt_top)).ne
    have h_diff_ge : volume (Set.Ioo (0 : ℝ) h_top) - volume (M_θ ∪ N_θ) ≤ volume h_set :=
      tsub_le_iff_right.mpr hcompl
    have hIoo_vol : volume (Set.Ioo (0 : ℝ) h_top) = ENNReal.ofReal h_top := by
      rw [Real.volume_Ioo, sub_zero]
    have h_calc : ENNReal.ofReal (γ * h_top) = ENNReal.ofReal h_top - ENNReal.ofReal ((1 - γ) * h_top) := by
      have heq : γ * h_top = h_top - (1 - γ) * h_top := by ring
      rw [heq, ENNReal.ofReal_sub _ (mul_pos h1γ htop_pos).le]
    rw [h_calc]
    refine le_trans ?_ h_diff_ge
    rw [hIoo_vol]
    exact tsub_le_tsub_left (hunion_le.trans hM_vol_lt.le) _
  refine ⟨θ, h_set, hh_meas, hh_sub, hh_vol, fun h hh => ?_⟩
  have hh_Ioo : h ∈ Set.Ioo (0 : ℝ) h_top := hh.1
  have hh_notM : ¬ T < F θ h := fun hm => hh.2 (Or.inl ⟨hh_Ioo, hm⟩)
  have hh_notN : ¬ ∃ i : Fin m, (Complex.exp (-(θ : ℂ) * Complex.I) * ξ i).im = h :=
    fun hn => hh.2 (Or.inr ⟨hh_Ioo, hn⟩)
  have hF_le_T : F θ h ≤ T := not_lt.mp hh_notM
  have hsum_delta : (k : ℝ) + 1 + d₀ θ h ≤
      ∑ i : Fin m, factorDelta s h (Complex.exp (-(θ : ℂ) * Complex.I) * ξ i) := by
    have hrew : ∑ i : Fin m, (1 - factorDelta s h (Complex.exp (-(θ : ℂ) * Complex.I) * ξ i)) =
        (m : ℝ) - ∑ i : Fin m, factorDelta s h (Complex.exp (-(θ : ℂ) * Complex.I) * ξ i) := by
      simp [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    dsimp [F, T] at hF_le_T
    linarith
  obtain ⟨hP_mon, hP_deg, _, _⟩ := monicIteratedDerivative_props hk_lt_n G hG hdG hcG
  let P_h : ℝ[X] := slicePoly G 0 θ h
  let D_nat : ℕ := n - ({x : ℝ | P_h.eval x = 0}).ncard
  have hnc_le : ({x : ℝ | P_h.eval x = 0}).ncard ≤ n :=
    (slicePoly_ncard_le (α := 0) (θ := θ) (h := h) hG hdG hsin0).2.2
  have hD_cast : (D_nat : ℝ) = d₀ θ h := by
    dsimp [D_nat, d₀, P_h]
    rw [Nat.cast_sub hnc_le]
  let K : ℕ := k + 1 + D_nat
  have hK_le : (K : ℝ) ≤ ∑ i : Fin m, factorDelta s h (Complex.exp (-(θ : ℂ) * Complex.I) * ξ i) := by
    dsimp [K]
    push_cast
    linarith [hD_cast, hsum_delta]
  have hw_ne : ∀ i : Fin (n - k), (Complex.exp (-(θ : ℂ) * Complex.I) * ξ i).im ≠ h :=
    fun i hi => hh_notN ⟨i, hi⟩
  have hIVT_K := slicePoly_deriv_phase_ivt hk_lt_n.le G hP_mon hP_deg ξ hξ hs_pos hsin hw_ne hK_le
  have hRolle := slicePoly_iterated_in_interval_zeros hk_lt_n hG hdG hs_pos hsin hIVT_K
  refine ⟨P_h, fun x => ?_, hRolle⟩
  dsimp [P_h]
  simp [slicePoly_eval]

end MainH3Assembly

end Erdos114H3Proof

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1.H3 :=
  Erdos114H3Proof.h3_solution
