import OMAStatements.S_mo_150536
import Mathlib

-- Problem: mo-150536
-- Upstream: https://mathoverflow.net/questions/150536
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_150536
open Polynomial LaurentPolynomial OMA.S_mo_150536

variable {k : Type} [Field k]

lemma posMon (n : ℕ) (a : k) :
    Polynomial.toLaurentAlg (Polynomial.monomial n a) =
      AddMonoidAlgebra.single (n : ℤ) a := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.toLaurentAlg_apply,
    Polynomial.toLaurent_C_mul_X_pow, ← LaurentPolynomial.single_eq_C_mul_T]

lemma twistMon (m : ℤ) (n : ℕ) (a : k) :
    twistChartMap k m (Polynomial.monomial n a) =
      AddMonoidAlgebra.single (m - n) a := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [twistChartMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.mulLeft_apply, invChartMap, map_mul, map_pow, Polynomial.aeval_C,
    Polynomial.aeval_X, LaurentPolynomial.T_pow, ← LaurentPolynomial.C_eq_algebraMap]
  rw [mul_left_comm, ← LaurentPolynomial.T_add, ← LaurentPolynomial.single_eq_C_mul_T]
  congr 1
  ring

lemma posCoeff (p : Polynomial k) (j : ℤ) :
    (Polynomial.toLaurentAlg p).coeff j = if 0 ≤ j then p.coeff j.toNat else 0 := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq,
      Polynomial.coeff_add]
    split <;> simp
  | monomial n a =>
    rw [posMon, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Polynomial.coeff_monomial]
    by_cases hj : 0 ≤ j
    · rw [if_pos hj]
      simp only [show ((n : ℤ) = j) ↔ n = j.toNat by omega]
    · rw [if_neg hj, if_neg (by omega)]

lemma twistCoeff (m : ℤ) (p : Polynomial k) (j : ℤ) :
    (twistChartMap k m p).coeff j = if j ≤ m then p.coeff (m-j).toNat else 0 := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq,
      Polynomial.coeff_add]
    split <;> simp
  | monomial n a =>
    rw [twistMon, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Polynomial.coeff_monomial]
    by_cases hj : j ≤ m
    · rw [if_pos hj]
      simp only [show (m - (n : ℤ) = j) ↔ n = (m-j).toNat by omega]
    · rw [if_neg hj, if_neg (by omega)]

lemma cechApply (m : ℤ) (p : Polynomial k × Polynomial k) :
    cechDiff k m p = Polynomial.toLaurentAlg p.1 - twistChartMap k m p.2 := rfl

lemma memH0 (m : ℤ) (p : Polynomial k × Polynomial k) :
    p ∈ H0P1 k m ↔ Polynomial.toLaurentAlg p.1 = twistChartMap k m p.2 := by
  rw [LinearMap.mem_ker, cechApply, sub_eq_zero]

lemma pairCoeff (m : ℤ) (p : H0P1 k m) (j : ℤ) :
    (if 0 ≤ j then p.val.1.coeff j.toNat else 0) =
      (if j ≤ m then p.val.2.coeff (m-j).toNat else 0) := by
  rw [← posCoeff, ← twistCoeff, (memH0 m p.val).mp p.property]

noncomputable def h0Map (m : ℤ) : H0P1 k m →ₗ[k] (Fin (m+1).toNat → k) where
  toFun p i := p.val.1.coeff i
  map_add' p q := by ext i; exact Polynomial.coeff_add _ _ _
  map_smul' a p := by ext i; exact Polynomial.coeff_smul _ _ _

lemma h0inj (m : ℤ) : Function.Injective (h0Map (k := k) m) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro p hp
  have hz : ∀ i : Fin (m+1).toNat, p.val.1.coeff i = 0 :=
    fun i => congrFun (LinearMap.mem_ker.mp hp) i
  have hf : p.val.1 = 0 := by
    ext n
    by_cases hn : (n : ℤ) ≤ m
    · exact hz ⟨n, by omega⟩
    · have h := pairCoeff m p n
      simpa [show (0 : ℤ) ≤ n by omega, hn] using h
  have hg : p.val.2 = 0 := by
    ext n
    have h := pairCoeff m p (m - n)
    rw [hf] at h
    simpa [show m - (n : ℤ) ≤ m by omega, show (m - (m - (n : ℤ))).toNat = n by omega] using h.symm
  apply Subtype.ext
  exact Prod.ext hf hg

noncomputable def h0Mon (m : ℤ) (i : Fin (m+1).toNat) (a : k) : H0P1 k m :=
  ⟨(Polynomial.monomial i a, Polynomial.monomial (m - (i : ℕ)).toNat a), by
    rw [memH0, posMon, twistMon]
    congr 1
    have hi := i.isLt
    omega⟩

lemma h0MonCoeff (m : ℤ) (i j : Fin (m+1).toNat) (a : k) :
    (h0Map m (h0Mon m i a)) j = if i = j then a else 0 := by
  classical
  change (Polynomial.monomial (i : ℕ) a).coeff j = _
  rw [Polynomial.coeff_monomial]
  simp [Fin.ext_iff]

lemma h0surj (m : ℤ) : Function.Surjective (h0Map (k := k) m) := by
  classical
  intro f
  refine ⟨∑ i, h0Mon m i (f i), ?_⟩
  ext j
  rw [map_sum, Finset.sum_apply]
  simp [h0MonCoeff]

noncomputable def h0Equiv (m : ℤ) :
    H0P1 k m ≃ₗ[k] (Fin (m+1).toNat → k) :=
  LinearEquiv.ofBijective (h0Map m) ⟨h0inj m, h0surj m⟩

lemma h0dim (m : ℤ) :
    Module.finrank k (H0P1 k m) = (m+1).toNat := by
  rw [(h0Equiv (k := k) m).finrank_eq, Module.finrank_pi, Fintype.card_fin]

lemma h0sub (m : ℤ) (hm : m < 0) : Subsingleton (H0P1 k m) := by
  have hz : (m+1).toNat = 0 := by omega
  have : IsEmpty (Fin (m+1).toNat) := by rw [hz]; infer_instance
  exact (h0Equiv (k := k) m).injective.subsingleton

end OMA.Aux_mo_150536

namespace OMA.Aux_mo_150536
open Polynomial LaurentPolynomial OMA.S_mo_150536
variable {k : Type} [Field k]

noncomputable def h1Map (m : ℤ) : LaurentPolynomial k →ₗ[k] (Fin (-m-1).toNat → k) where
  toFun p i := p.coeff ((i : ℕ) + m + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def h1Mon (m : ℤ) (i : Fin (-m-1).toNat) (a : k) : LaurentPolynomial k :=
  AddMonoidAlgebra.single ((i : ℕ) + m + 1 : ℤ) a

lemma h1MonCoeff (m : ℤ) (i j : Fin (-m-1).toNat) (a : k) :
    h1Map m (h1Mon m i a) j = if i = j then a else 0 := by
  classical
  change (AddMonoidAlgebra.single ((i : ℕ) + m + 1 : ℤ) a).coeff
    ((j : ℕ) + m + 1) = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp [Fin.ext_iff]

noncomputable def h1Lift (m : ℤ) : (Fin (-m-1).toNat → k) →ₗ[k] LaurentPolynomial k :=
  ∑ i, (show k →ₗ[k] LaurentPolynomial k from
    { toFun := h1Mon m i
      map_add' := by intros; simp only [h1Mon, AddMonoidAlgebra.single_add]
      map_smul' := by intros; simp only [h1Mon, AddMonoidAlgebra.smul_single, RingHom.id_apply] }).comp
    (LinearMap.proj i)

lemma h1LiftApply (m : ℤ) (f : Fin (-m-1).toNat → k) :
    h1Lift m f = ∑ i, h1Mon m i (f i) := by
  simp only [h1Lift, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  rfl

lemma h1right (m : ℤ) (f : Fin (-m-1).toNat → k) :
    h1Map m (h1Lift m f) = f := by
  classical
  ext j
  rw [h1LiftApply, map_sum, Finset.sum_apply]
  simp [h1MonCoeff]

lemma h1range (m : ℤ) :
    LinearMap.range (cechDiff k m) = LinearMap.ker (h1Map m) := by
  classical
  apply le_antisymm
  · rintro p ⟨q, rfl⟩
    rw [LinearMap.mem_ker]
    ext i
    change (cechDiff k m q).coeff ((i : ℕ) + m + 1) = 0
    have hi := i.isLt
    rw [cechApply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, posCoeff, twistCoeff,
      if_neg (by omega), if_neg (by omega), sub_zero]
  · intro p hp
    have h : p - h1Lift m (h1Map m p) ∈ LinearMap.range (cechDiff k m) := by
      clear hp
      induction p using LaurentPolynomial.induction_on' with
      | add p q hp hq =>
        rw [map_add, map_add, add_sub_add_comm]
        exact Submodule.add_mem _ hp hq
      | C_mul_T n a =>
        rw [← LaurentPolynomial.single_eq_C_mul_T]
        by_cases hg : m < n ∧ n < 0
        · let i : Fin (-m-1).toNat := ⟨(n-m-1).toNat, by omega⟩
          have he : (i : ℕ) + m + 1 = n := by dsimp [i]; omega
          have ha : (AddMonoidAlgebra.single n a : LaurentPolynomial k) = h1Mon m i a := by
            simp [h1Mon, he]
          rw [ha, h1LiftApply]
          simp only [h1MonCoeff]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj
            simp [Ne.symm hj, h1Mon]
          · simp
        · have hz : h1Map m (AddMonoidAlgebra.single n a : LaurentPolynomial k) = 0 := by
            ext i
            change (AddMonoidAlgebra.single n a : LaurentPolynomial k).coeff
              ((i : ℕ) + m + 1) = 0
            rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
            have hi := i.isLt
            omega
          rw [hz, map_zero, sub_zero]
          by_cases hn : 0 ≤ n
          · refine ⟨(Polynomial.monomial n.toNat a, 0), ?_⟩
            rw [cechApply, map_zero, sub_zero, posMon, Int.toNat_of_nonneg hn]
          · refine ⟨(0, Polynomial.monomial (m-n).toNat (-a)), ?_⟩
            rw [cechApply, map_zero, zero_sub, twistMon]
            rw [show m - ((m-n).toNat : ℤ) = n by omega]
            simp
    rw [LinearMap.mem_ker.mp hp, map_zero, sub_zero] at h
    exact h

noncomputable def h1Equiv (m : ℤ) :
    H1P1 k m ≃ₗ[k] (Fin (-m-1).toNat → k) := by
  change (LaurentPolynomial k ⧸ LinearMap.range (cechDiff k m)) ≃ₗ[k] _
  rw [h1range (k := k) m]
  exact (h1Map (k := k) m).quotKerEquivOfSurjective (fun f => ⟨h1Lift m f, h1right m f⟩)

lemma h1dim (m : ℤ) :
    Module.finrank k (H1P1 k m) = (-m-1).toNat := by
  rw [(h1Equiv (k := k) m).finrank_eq, Module.finrank_pi, Fintype.card_fin]

lemma h1sub (m : ℤ) (hm : -1 ≤ m) : Subsingleton (H1P1 k m) := by
  have hz : (-m-1).toNat = 0 := by omega
  have : IsEmpty (Fin (-m-1).toNat) := by rw [hz]; infer_instance
  exact (h1Equiv (k := k) m).injective.subsingleton

end OMA.Aux_mo_150536

namespace OMA.Aux_mo_150536
open Polynomial LaurentPolynomial OMA.S_mo_150536
variable {k : Type} [Field k]

lemma twistZero (p : Polynomial k) : twistChartMap k 0 p = invChartMap k p := by
  simp [twistChartMap, LaurentPolynomial.T_zero]

lemma ribMem (m : ℤ) (p : DualNumber (Polynomial k) × DualNumber (Polynomial k)) :
    p ∈ RibbonGlobalSections k m ↔
      (p.1.fst, p.2.fst) ∈ H0P1 k 0 ∧ (p.1.snd, p.2.snd) ∈ H0P1 k m := by
  change (_ ∧ _) ↔ _
  rw [memH0, memH0, twistZero]

noncomputable def ribEquiv (m : ℤ) :
    RibbonGlobalSections k m ≃ₗ[k] H0P1 k 0 × H0P1 k m where
  toFun p := (⟨(p.val.1.fst, p.val.2.fst), ((ribMem m p.val).mp p.property).1⟩,
    ⟨(p.val.1.snd, p.val.2.snd), ((ribMem m p.val).mp p.property).2⟩)
  invFun p := ⟨(⟨p.1.val.1, p.2.val.1⟩, ⟨p.1.val.2, p.2.val.2⟩),
    (ribMem m _).mpr ⟨p.1.property, p.2.property⟩⟩
  left_inv p := by apply Subtype.ext; exact Prod.ext (TrivSqZeroExt.ext rfl rfl) (TrivSqZeroExt.ext rfl rfl)
  right_inv p := by apply Prod.ext <;> apply Subtype.ext <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma ribdim (m : ℤ) :
    Module.finrank k (RibbonGlobalSections k m) = if m < 0 then 1 else (m+2).toNat := by
  let : Module.Finite k (H0P1 k 0) := Module.Finite.of_injective
    (h0Equiv (k := k) 0).toLinearMap (h0Equiv 0).injective
  let : Module.Finite k (H0P1 k m) := Module.Finite.of_injective
    (h0Equiv (k := k) m).toLinearMap (h0Equiv m).injective
  rw [(ribEquiv (k := k) m).finrank_eq, Module.finrank_prod, h0dim, h0dim]
  split <;> omega

lemma rible (m : ℤ) :
    Module.finrank k (RibbonGlobalSections k m) ≤ 1 ↔ m < 0 := by
  rw [ribdim]
  split <;> omega

lemma ribReduced (m : ℤ) :
    IsReduced (RibbonGlobalSections k m) ↔ m < 0 := by
  constructor
  · intro hr
    by_contra hm
    let i : Fin (m+1).toNat := ⟨0, by omega⟩
    let q : H0P1 k m := h0Mon m i 1
    let p : RibbonGlobalSections k m := (ribEquiv m).symm (0, q)
    have hp : p ^ 2 = 0 := by
      have ha : p.val.1.fst = 0 := rfl
      have hb : p.val.2.fst = 0 := rfl
      apply Subtype.ext
      apply Prod.ext <;> apply TrivSqZeroExt.ext
      · change (p.val.1 ^ 2).fst = 0
        rw [TrivSqZeroExt.fst_pow, ha]
        simp
      · change (p.val.1 ^ 2).snd = 0
        rw [pow_two, TrivSqZeroExt.snd_mul, ha]
        simp
      · change (p.val.2 ^ 2).fst = 0
        rw [TrivSqZeroExt.fst_pow, hb]
        simp
      · change (p.val.2 ^ 2).snd = 0
        rw [pow_two, TrivSqZeroExt.snd_mul, hb]
        simp
    have hp0 := (isReduced_iff (RibbonGlobalSections k m)).mp hr p ⟨2, hp⟩
    have hq : q = 0 := by
      have h := congrArg (fun x => (ribEquiv m x).2) hp0
      simpa [p] using h
    have h := congrArg (fun x : H0P1 k m => (h0Map m x) i) hq
    simp [q, h0MonCoeff] at h
  · intro hm
    have : Subsingleton (H0P1 k m) := h0sub m hm
    rw [isReduced_iff]
    intro p hp
    obtain ⟨n, hn⟩ := hp
    have hp1 : p.val.1.fst ^ n = 0 := by
      have h := congrArg (fun x : RibbonGlobalSections k m => x.val.1.fst) hn
      simpa only [Subalgebra.coe_pow, Prod.pow_fst, TrivSqZeroExt.fst_pow, Subalgebra.coe_zero,
        Prod.fst_zero, TrivSqZeroExt.fst_zero] using h
    have hp2 : p.val.2.fst ^ n = 0 := by
      have h := congrArg (fun x : RibbonGlobalSections k m => x.val.2.fst) hn
      simpa only [Subalgebra.coe_pow, Prod.pow_snd, TrivSqZeroExt.fst_pow, Subalgebra.coe_zero,
        Prod.snd_zero, TrivSqZeroExt.fst_zero] using h
    have hs : (ribEquiv m p).2 = 0 := Subsingleton.elim _ _
    have hss : (p.val.1.snd, p.val.2.snd) = (0, 0) := congrArg Subtype.val hs
    have hs1 : p.val.1.snd = 0 := congrArg Prod.fst hss
    have hs2 : p.val.2.snd = 0 := congrArg Prod.snd hss
    apply Subtype.ext
    apply Prod.ext <;> apply TrivSqZeroExt.ext
    · exact eq_zero_of_pow_eq_zero hp1
    · exact hs1
    · exact eq_zero_of_pow_eq_zero hp2
    · exact hs2

end OMA.Aux_mo_150536

namespace OMA.Aux_mo_150536
open Polynomial LaurentPolynomial OMA.S_mo_150536
variable {k : Type} [Field k]

lemma exactCriterion (d r : ℕ) (hd : 1 ≤ d)
    (V_C V_red : Type) [AddCommGroup V_C] [Module k V_C] [Module.Finite k V_C]
    [AddCommGroup V_red] [Module k V_red] [Module.Finite k V_red]
    (ι : H0P1 k ((d : ℤ) - 2 - (r : ℤ)) →ₗ[k] V_C)
    (ρ : V_C →ₗ[k] V_red)
    (δ : V_red →ₗ[k] H1P1 k ((d : ℤ) - 2 - (r : ℤ)))
    (hi : Function.Injective ι) (hker : LinearMap.ker ρ = LinearMap.range ι)
    (hker' : LinearMap.ker δ = LinearMap.range ρ) :
    (d - 1 ≤ r → Module.finrank k V_C ≤ Module.finrank k V_red) ∧
    (r ≤ d - 1 → Function.Surjective ρ ∧
      Module.finrank k V_C = Module.finrank k V_red + (d - 1 - r)) ∧
    (Module.finrank k V_red = 1 → r ≤ d - 1 →
      (Module.finrank k V_C ≤ 1 ↔ r = d - 1)) := by
  have he := ρ.finrank_range_add_finrank_ker
  rw [hker, LinearMap.finrank_range_of_inj hi, h0dim] at he
  have hel : Module.finrank k (LinearMap.range ρ) ≤ Module.finrank k V_red :=
    Submodule.finrank_le _
  have hsurj (hr : r ≤ d - 1) : Function.Surjective ρ := by
    have : Subsingleton (H1P1 k ((d : ℤ) - 2 - (r : ℤ))) := h1sub _ (by omega)
    apply LinearMap.range_eq_top.mp
    rw [← hker']
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_top, iff_true]
    exact Subsingleton.elim _ _
  have hformula (hr : r ≤ d - 1) :
      Module.finrank k V_C = Module.finrank k V_red + (d - 1 - r) := by
    rw [LinearMap.range_eq_top.mpr (hsurj hr), finrank_top] at he
    omega
  refine ⟨?_, fun hr => ⟨hsurj hr, hformula hr⟩, ?_⟩
  · intro hr
    omega
  · intro hv hr
    rw [hformula hr, hv]
    omega

lemma surfHom (d : ℕ) (hd : 1 ≤ d) : MvPolynomial.IsHomogeneous (surfacePoly k d) d := by
  have he : 1 + 1 * (d-1) = d := by omega
  have h := ( (MvPolynomial.isHomogeneous_X k (2 : Fin 4)).mul
    ((MvPolynomial.isHomogeneous_X k (0 : Fin 4)).pow (d-1))).sub
    ((MvPolynomial.isHomogeneous_X k (3 : Fin 4)).mul
    ((MvPolynomial.isHomogeneous_X k (1 : Fin 4)).pow (d-1)))
  rw [he] at h
  exact h

lemma surfEval (d : ℕ) (a b : k) :
    MvPolynomial.eval ![a,b,0,0] (surfacePoly k d) = 0 := by
  simp [surfacePoly, Matrix.cons_val_two, Matrix.cons_val_three]

lemma surfDeriv (d : ℕ) (a b : k) (h : a ≠ 0 ∨ b ≠ 0) :
    MvPolynomial.eval ![a,b,0,0] (MvPolynomial.pderiv 2 (surfacePoly k d)) ≠ 0 ∨
    MvPolynomial.eval ![a,b,0,0] (MvPolynomial.pderiv 3 (surfacePoly k d)) ≠ 0 := by
  have h2 : MvPolynomial.pderiv 2 (surfacePoly k d) = MvPolynomial.X 0 ^ (d-1) := by
    simp [surfacePoly, MvPolynomial.pderiv_X]
  have h3 : MvPolynomial.pderiv 3 (surfacePoly k d) = -(MvPolynomial.X 1 ^ (d-1)) := by
    simp [surfacePoly, MvPolynomial.pderiv_X]
  rw [h2, h3]
  simp only [map_pow, map_neg, MvPolynomial.eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, neg_ne_zero]
  exact h.imp (fun ha => pow_ne_zero _ ha) (fun hb => pow_ne_zero _ hb)

end OMA.Aux_mo_150536

open OMA.S_mo_150536 OMA.Aux_mo_150536 in
theorem OMA.solution : type_of% @OMA.S_mo_150536.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ m
    refine ⟨?_, ?_, h0sub m, h1sub m⟩
    · rw [h0dim]
      split <;> omega
    · rw [h1dim]
      split <;> omega
  · intro k _ m
    exact ⟨ribdim m, rible m, ribReduced m⟩
  · intro k _ d r hd V_C V_red _ _ _ _ _ _ ι ρ δ hi hker hker'
    exact exactCriterion d r hd V_C V_red ι ρ δ hi hker hker'
  · intro k _ d hd
    refine ⟨surfHom d hd, surfEval d, surfDeriv d, ?_, ?_, ?_⟩
    · rw [ribdim]
      norm_num
    · rw [ribdim]
      norm_num
      rfl
    · intro h
      rw [ribdim, ribReduced]
      split <;> omega
