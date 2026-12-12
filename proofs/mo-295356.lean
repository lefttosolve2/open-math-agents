import OMAStatements.S_mo_295356

open OMA.S_mo_295356
open scoped TensorProduct
open CategoryTheory

namespace OMA.P_mo_295356

section WeylBasis

variable (n : ℕ)

noncomputable def pderivOp (i : Fin n) : Weyl n :=
  ⟨(MvPolynomial.pderiv i).toLinearMap, Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩

lemma pderivOp_apply (i : Fin n) (p : Polynomials n) :
    (pderivOp n i).1 p = MvPolynomial.pderiv i p := rfl

lemma multiplyPolynomial_apply (p q : Polynomials n) :
    (multiplyPolynomial n p).1 q = p * q := rfl

lemma pderivOp_commute (i j : Fin n) : Commute (pderivOp n i) (pderivOp n j) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro p
  change MvPolynomial.pderiv i (MvPolynomial.pderiv j p) =
    MvPolynomial.pderiv j (MvPolynomial.pderiv i p)
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    simp only [MvPolynomial.pderiv_monomial]
    by_cases h : i = j
    · subst h; rfl
    · rw [tsub_right_comm]
      congr 1
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne h,
        Finsupp.single_eq_of_ne (Ne.symm h), Nat.sub_zero]
      ring
  | add p q hp hq =>
    simp only [map_add, hp, hq]

lemma pderivOp_mul_multiplyPolynomial (i : Fin n) (p : Polynomials n) :
    pderivOp n i * multiplyPolynomial n p =
      multiplyPolynomial n (MvPolynomial.pderiv i p) +
        multiplyPolynomial n p * pderivOp n i := by
  apply Subtype.ext
  apply LinearMap.ext
  intro q
  change MvPolynomial.pderiv i (p * q) = MvPolynomial.pderiv i p * q + p * MvPolynomial.pderiv i q
  exact MvPolynomial.pderiv_mul

noncomputable def pderivMon (α : Fin n →₀ ℕ) : Weyl n :=
  ((List.finRange n).map (fun i => pderivOp n i ^ (α i))).prod

lemma pderivMon_zero : pderivMon n 0 = 1 := by
  simp only [pderivMon, Finsupp.coe_zero, Pi.zero_apply, pow_zero]
  exact List.prod_eq_one (by simp)

lemma pderivMon_add (α β : Fin n →₀ ℕ) :
    pderivMon n (α + β) = pderivMon n α * pderivMon n β := by
  have h : ∀ l : List (Fin n),
      (l.map (fun i => pderivOp n i ^ (α i + β i))).prod =
        (l.map (fun i => pderivOp n i ^ α i)).prod *
          (l.map (fun i => pderivOp n i ^ β i)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [pow_add, ih]
      have hcomm : Commute (pderivOp n i ^ β i) (l.map (fun j => pderivOp n j ^ α j)).prod := by
        refine Commute.list_prod_right _ _ fun x hx => ?_
        rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
        exact (pderivOp_commute n i j).pow_pow (β i) (α j)
      calc
        pderivOp n i ^ α i * pderivOp n i ^ β i *
            ((l.map (fun j => pderivOp n j ^ α j)).prod *
              (l.map (fun j => pderivOp n j ^ β j)).prod)
          = pderivOp n i ^ α i *
              (pderivOp n i ^ β i * (l.map (fun j => pderivOp n j ^ α j)).prod) *
              (l.map (fun j => pderivOp n j ^ β j)).prod := by simp only [mul_assoc]
        _ = pderivOp n i ^ α i *
              ((l.map (fun j => pderivOp n j ^ α j)).prod * pderivOp n i ^ β i) *
              (l.map (fun j => pderivOp n j ^ β j)).prod := by rw [hcomm.eq]
        _ = pderivOp n i ^ α i * (l.map (fun j => pderivOp n j ^ α j)).prod *
              (pderivOp n i ^ β i * (l.map (fun j => pderivOp n j ^ β j)).prod) := by
            simp only [mul_assoc]
  simpa only [pderivMon, Finsupp.add_apply] using h (List.finRange n)

lemma pderivOp_mul_pderivMon (i : Fin n) (α : Fin n →₀ ℕ) :
    pderivOp n i * pderivMon n α = pderivMon n (Finsupp.single i 1 + α) := by
  rw [pderivMon_add]
  congr 1
  have h : ∀ l : List (Fin n), l.Nodup → i ∈ l →
      (l.map (fun j => pderivOp n j ^ (Finsupp.single i 1 j))).prod = pderivOp n i := by
    intro l hnd hi
    induction l with
    | nil => simp at hi
    | cons j l ih =>
      rcases List.nodup_cons.mp hnd with ⟨hjl, hnd'⟩
      simp only [List.map_cons, List.prod_cons]
      by_cases hji : j = i
      · subst hji
        have h1 : (l.map (fun k => pderivOp n k ^ (Finsupp.single j 1 k))).prod = 1 := by
          refine List.prod_eq_one ?_
          intro x hx
          rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
          have hkj : k ≠ j := fun h => hjl (h ▸ hk)
          simp [Finsupp.single_eq_of_ne hkj]
        rw [Finsupp.single_eq_same, pow_one, h1, mul_one]
      · have hil : i ∈ l := (List.mem_cons.mp hi).resolve_left (Ne.symm hji)
        rw [Finsupp.single_eq_of_ne hji, pow_zero, one_mul, ih hnd' hil]
  exact (h (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i)).symm

lemma pderivOp_pow_monomial (i : Fin n) (k : ℕ) (s : Fin n →₀ ℕ) (a : ℂ) :
    ((pderivOp n i) ^ k).1 (MvPolynomial.monomial s a) =
      MvPolynomial.monomial (s - Finsupp.single i k) (a * ((s i).descFactorial k : ℂ)) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ']
    change MvPolynomial.pderiv i (((pderivOp n i) ^ k).1 (MvPolynomial.monomial s a)) = _
    rw [ih, MvPolynomial.pderiv_monomial]
    have hsub : s - Finsupp.single i k - Finsupp.single i 1 = s - Finsupp.single i (k + 1) := by
      ext j
      rw [Finsupp.single_add]
      simp only [Finsupp.tsub_apply, Finsupp.add_apply, Nat.sub_sub]
    rw [hsub]
    congr 1
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.descFactorial_succ, Nat.cast_mul]
    ring

lemma pderivMon_monomial (α s : Fin n →₀ ℕ) (a : ℂ) :
    (pderivMon n α).1 (MvPolynomial.monomial s a) =
      MvPolynomial.monomial (s - α) (a * ∏ i : Fin n, ((s i).descFactorial (α i) : ℂ)) := by
  have h : ∀ (l : List (Fin n)), l.Nodup → ∀ (s : Fin n →₀ ℕ) (a : ℂ),
      (l.map (fun i => pderivOp n i ^ α i)).prod.1 (MvPolynomial.monomial s a) =
        MvPolynomial.monomial (s - (l.map (fun i => Finsupp.single i (α i))).sum)
          (a * (l.map (fun i => ((s i).descFactorial (α i) : ℂ))).prod) := by
    intro l hnd
    induction l with
    | nil =>
      intro s a
      simp
    | cons i l ih =>
      intro s a
      rcases List.nodup_cons.mp hnd with ⟨hil, hnd'⟩
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      change (pderivOp n i ^ α i).1
        ((l.map (fun j => pderivOp n j ^ α j)).prod.1 (MvPolynomial.monomial s a)) = _
      rw [ih hnd', pderivOp_pow_monomial]
      have hsub : s - (l.map (fun j => Finsupp.single j (α j))).sum - Finsupp.single i (α i) =
          s - (Finsupp.single i (α i) + (l.map (fun j => Finsupp.single j (α j))).sum) := by
        ext j
        simp only [Finsupp.tsub_apply, Finsupp.add_apply, Nat.sub_sub, add_comm]
      rw [hsub]
      congr 1
      have hsi : (s - (l.map (fun j => Finsupp.single j (α j))).sum) i = s i := by
        have h0 : ∀ m : List (Fin n), i ∉ m →
            ((m.map (fun j => Finsupp.single j (α j))).sum) i = 0 := by
          intro m hm
          induction m with
          | nil => simp
          | cons j m ihm =>
            simp only [List.map_cons, List.sum_cons, Finsupp.add_apply]
            have hij : i ≠ j := fun h => hm (h ▸ List.mem_cons_self)
            have him : i ∉ m := fun h => hm (List.mem_cons_of_mem j h)
            rw [Finsupp.single_eq_of_ne hij, ihm him, add_zero]
        rw [Finsupp.tsub_apply, h0 l hil, Nat.sub_zero]
      rw [hsi]
      ring
  have hsum_list : ∀ (l : List (Fin n)), l.Nodup → ∀ j : Fin n,
      ((l.map (fun i => Finsupp.single i (α i))).sum) j = if j ∈ l then α j else 0 := by
    intro l hnd j
    induction l with
    | nil => simp
    | cons i l ih =>
      rcases List.nodup_cons.mp hnd with ⟨hil, hnd'⟩
      simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, ih hnd', List.mem_cons]
      by_cases hji : j = i
      · subst hji
        simp [hil]
      · simp [Finsupp.single_eq_of_ne hji, hji]
  have hsum : ((List.finRange n).map (fun i => Finsupp.single i (α i))).sum = α := by
    ext j
    rw [hsum_list (List.finRange n) (List.nodup_finRange n) j]
    simp [List.mem_finRange]
  have hprod : ((List.finRange n).map (fun i => ((s i).descFactorial (α i) : ℂ))).prod =
      ∏ i : Fin n, ((s i).descFactorial (α i) : ℂ) := by
    simp [Fin.prod_univ_def]
  simpa only [pderivMon, hsum, hprod] using h (List.finRange n) (List.nodup_finRange n) s a

noncomputable def weylEval : ((Fin n →₀ ℕ) →₀ Polynomials n) →ₗ[ℂ] Weyl n :=
  Finsupp.lsum ℂ fun α =>
    { toFun := fun p => multiplyPolynomial n p * pderivMon n α
      map_add' := fun p q => by rw [map_add, add_mul]
      map_smul' := fun c p => by simp [Algebra.smul_mul_assoc] }

lemma weylEval_single (α : Fin n →₀ ℕ) (p : Polynomials n) :
    weylEval n (Finsupp.single α p) = multiplyPolynomial n p * pderivMon n α := by
  simp [weylEval]

lemma weylEval_smul_poly (p : Polynomials n) (f : (Fin n →₀ ℕ) →₀ Polynomials n) :
    weylEval n (p • f) = multiplyPolynomial n p * weylEval n f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [smul_add, map_add, mul_add, hf, hg]
  | single α q =>
    rw [Finsupp.smul_single, smul_eq_mul, weylEval_single, weylEval_single, map_mul, mul_assoc]

lemma weylEval_surjective : Function.Surjective (weylEval n) := by
  let S : Subalgebra ℂ (Module.End ℂ (Polynomials n)) :=
    { carrier := { T | ∀ f, ∃ g, T * (weylEval n f).1 = (weylEval n g).1 }
      mul_mem' := fun {T₁ T₂} h₁ h₂ f => by
        rcases h₂ f with ⟨g, hg⟩
        rcases h₁ g with ⟨h, hh⟩
        exact ⟨h, by rw [mul_assoc, hg, hh]⟩
      one_mem' := fun f => ⟨f, one_mul _⟩
      add_mem' := fun {T₁ T₂} h₁ h₂ f => by
        rcases h₁ f with ⟨g₁, hg₁⟩
        rcases h₂ f with ⟨g₂, hg₂⟩
        exact ⟨g₁ + g₂, by rw [add_mul, hg₁, hg₂, map_add]; rfl⟩
      zero_mem' := fun _ => ⟨0, by simp⟩
      algebraMap_mem' := fun c f => ⟨c • f, by
        rw [map_smul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        rfl⟩ }
  have hle : weylSubalgebra n ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro T (⟨p, rfl⟩ | ⟨i, rfl⟩)
    · intro f
      refine ⟨p • f, ?_⟩
      rw [weylEval_smul_poly]
      rfl
    · intro f
      induction f using Finsupp.induction_linear with
      | zero => exact ⟨0, by simp⟩
      | add f₁ f₂ h₁ h₂ =>
        rcases h₁ with ⟨g₁, hg₁⟩
        rcases h₂ with ⟨g₂, hg₂⟩
        refine ⟨g₁ + g₂, ?_⟩
        rw [map_add, Subalgebra.coe_add, mul_add, hg₁, hg₂, map_add]
        rfl
      | single α p =>
        refine ⟨Finsupp.single α (MvPolynomial.pderiv i p) +
            Finsupp.single (Finsupp.single i 1 + α) p, ?_⟩
        have hmul : pderivOp n i * weylEval n (Finsupp.single α p) =
            weylEval n (Finsupp.single α (MvPolynomial.pderiv i p) +
              Finsupp.single (Finsupp.single i 1 + α) p) := by
          rw [map_add, weylEval_single, weylEval_single, weylEval_single, ← mul_assoc,
            pderivOp_mul_multiplyPolynomial, add_mul, mul_assoc, pderivOp_mul_pderivMon]
        exact congrArg Subtype.val hmul
  intro w
  have hw : w.1 ∈ S := hle w.2
  rcases hw (Finsupp.single 0 1) with ⟨g, hg⟩
  refine ⟨g, Subtype.ext ?_⟩
  have h1 : (weylEval n (Finsupp.single 0 1)).1 = 1 := by
    rw [weylEval_single, map_one, pderivMon_zero, mul_one]
    rfl
  rw [← hg, h1, mul_one]

lemma weylEval_injective : Function.Injective (weylEval n) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hne
  have hsupp : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  obtain ⟨α₀, hα₀, hmin⟩ := Finset.exists_min_image f.support (fun α => α.sum fun _ k => k) hsupp
  have heval : (weylEval n f).1 (MvPolynomial.monomial α₀ (1 : ℂ)) = 0 := by
    rw [hf]
    rfl
  have hsum : (weylEval n f).1 (MvPolynomial.monomial α₀ (1 : ℂ)) =
      ∑ α ∈ f.support, f α * (pderivMon n α).1 (MvPolynomial.monomial α₀ (1 : ℂ)) := by
    have hweyl : weylEval n f = ∑ α ∈ f.support, multiplyPolynomial n (f α) * pderivMon n α := by
      simp [weylEval, Finsupp.lsum, Finsupp.sum]
    rw [hweyl, AddSubmonoidClass.coe_finset_sum]
    simp [LinearMap.sum_apply, multiplyPolynomial_apply]
  rw [hsum] at heval
  have hsingle : ∑ α ∈ f.support, f α * (pderivMon n α).1 (MvPolynomial.monomial α₀ (1 : ℂ)) =
      f α₀ * (pderivMon n α₀).1 (MvPolynomial.monomial α₀ (1 : ℂ)) := by
    refine Finset.sum_eq_single α₀ (fun α hα hneα => ?_) (fun hnot => absurd hα₀ hnot)
    have hnotle : ¬ α ≤ α₀ := by
      intro hle
      have hlt : α.sum (fun _ k => k) < α₀.sum (fun _ k => k) := by
        have hsum_eq : ∀ β : Fin n →₀ ℕ, β.sum (fun _ k => k) = ∑ i : Fin n, β i := fun β =>
          Finsupp.sum_fintype _ _ (fun _ => rfl)
        rw [hsum_eq, hsum_eq]
        refine Finset.sum_lt_sum (fun i _ => hle i) ?_
        have hex : ∃ i : Fin n, α i ≠ α₀ i := by
          by_contra hall
          push_neg at hall
          exact hneα (Finsupp.ext hall)
        rcases hex with ⟨i, hi⟩
        exact ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i) hi⟩
      exact not_lt_of_ge (hmin α hα) hlt
    have hex : ∃ i : Fin n, α₀ i < α i := by
      by_contra hall
      push_neg at hall
      exact hnotle hall
    rcases hex with ⟨i, hi⟩
    rw [pderivMon_monomial]
    have hprod0 : ∏ j : Fin n, ((α₀ j).descFactorial (α j) : ℂ) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hi, Nat.cast_zero]
    rw [hprod0, mul_zero, MvPolynomial.monomial_zero, mul_zero]
  rw [hsingle, pderivMon_monomial, tsub_self, one_mul, MvPolynomial.monomial_zero'] at heval
  have hfac_ne : (MvPolynomial.C (∏ i : Fin n, ((α₀ i).descFactorial (α₀ i) : ℂ)) :
      Polynomials n) ≠ 0 := by
    rw [ne_eq, MvPolynomial.C_eq_zero]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    rw [Nat.descFactorial_self, Nat.cast_ne_zero]
    exact Nat.factorial_ne_zero _
  have hf0 : f α₀ = 0 := (mul_eq_zero.mp heval).resolve_right hfac_ne
  exact Finsupp.mem_support_iff.mp hα₀ hf0

noncomputable def weylEquivFinsupp :
    Weyl n ≃ₗ[ℂ] ((Fin n →₀ ℕ) →₀ Polynomials n) :=
  (LinearEquiv.ofBijective (weylEval n) ⟨weylEval_injective n, weylEval_surjective n⟩).symm

lemma weylEquivFinsupp_mul_poly (p : Polynomials n) (w : Weyl n) :
    weylEquivFinsupp n (multiplyPolynomial n p * w) = p • weylEquivFinsupp n w := by
  apply (weylEquivFinsupp n).symm.injective
  simp only [LinearEquiv.symm_apply_apply]
  change multiplyPolynomial n p * w = weylEval n (p • weylEquivFinsupp n w)
  rw [weylEval_smul_poly]
  congr 1
  exact ((weylEquivFinsupp n).symm_apply_apply w).symm

noncomputable def forwardEquivFinsuppLinear :
    Forward n ≃ₗ[ℂ] ((Fin n →₀ ℕ) →₀ Functions n) :=
  (TensorProduct.congr (weylEquivFinsupp n) (LinearEquiv.refl ℂ (Polynomials n))).trans
    (TensorProduct.finsuppLeft ℂ ℂ (Polynomials n) (Polynomials n) (Fin n →₀ ℕ))

lemma forwardEquivFinsuppLinear_smul (r : Functions n) (x : Forward n) :
    forwardEquivFinsuppLinear n (r • x) = r • forwardEquivFinsuppLinear n x := by
  induction r using TensorProduct.induction_on with
  | zero =>
    have h1 : (0 : Functions n) • x = 0 := zero_smul (Functions n) x
    have h2 : (0 : Functions n) • forwardEquivFinsuppLinear n x = 0 :=
      zero_smul (Functions n) (forwardEquivFinsuppLinear n x)
    rw [h1, h2, LinearEquiv.map_zero]
  | add r₁ r₂ h₁ h₂ =>
    rw [add_smul, add_smul, LinearEquiv.map_add, h₁, h₂]
  | tmul a b =>
    induction x using TensorProduct.induction_on with
    | zero =>
      rw [smul_zero, LinearEquiv.map_zero, smul_zero]
    | add x₁ x₂ h₁ h₂ =>
      rw [smul_add, LinearEquiv.map_add, LinearEquiv.map_add, smul_add, h₁, h₂]
    | tmul w g =>
      have hsmul : (a ⊗ₜ[ℂ] b : Functions n) • (w ⊗ₜ[ℂ] g : Forward n) =
          (multiplyPolynomial n a * w) ⊗ₜ[ℂ] (b * g) := by
        change (forwardFunctions n (a ⊗ₜ[ℂ] b)) * (w ⊗ₜ[ℂ] g) = _
        rw [forwardFunctions, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          Algebra.TensorProduct.tmul_mul_tmul]
      rw [hsmul]
      simp only [forwardEquivFinsuppLinear, LinearEquiv.trans_apply,
        TensorProduct.congr_tmul, LinearEquiv.refl_apply, weylEquivFinsupp_mul_poly]
      ext α
      simp [TensorProduct.finsuppLeft_apply_tmul_apply, Algebra.TensorProduct.tmul_mul_tmul]

noncomputable def forwardEquivFinsupp :
    Forward n ≃ₗ[Functions n] ((Fin n →₀ ℕ) →₀ Functions n) :=
  { toLinearMap :=
      { toFun := forwardEquivFinsuppLinear n
        map_add' := map_add _
        map_smul' := forwardEquivFinsuppLinear_smul n }
    invFun := (forwardEquivFinsuppLinear n).symm
    left_inv := (forwardEquivFinsuppLinear n).left_inv
    right_inv := (forwardEquivFinsuppLinear n).right_inv }

universe u

noncomputable def uliftForwardBasis :
    letI : AddCommGroup (Forward n) :=
      TensorProduct.addCommGroup (R := ℂ) (M := Weyl n) (N := Polynomials n)
    letI : Module (ULift.{u} (Functions n)) (Forward n) := ULift.module
    letI : AddCommGroup (ULift.{u} (Forward n)) := ULift.addCommGroup
    letI : Module (ULift.{u} (Functions n)) (ULift.{u} (Forward n)) := ULift.module'
    Module.Basis (Fin n →₀ ℕ) (ULift.{u} (Functions n)) (ULift.{u} (Forward n)) := by
  letI : AddCommGroup (Forward n) :=
    TensorProduct.addCommGroup (R := ℂ) (M := Weyl n) (N := Polynomials n)
  letI : Module (ULift.{u} (Functions n)) (Forward n) := ULift.module
  letI : AddCommGroup (ULift.{u} (Forward n)) := ULift.addCommGroup
  letI : Module (ULift.{u} (Functions n)) (ULift.{u} (Forward n)) := ULift.module'
  refine Module.Basis.ofRepr
    { toFun := fun x =>
        (forwardEquivFinsupp n x.down).mapRange ULift.up rfl
      map_add' := fun x y => by
        ext α
        simp
      map_smul' := fun r x => by
        ext α
        dsimp only [Finsupp.mapRange_apply, Finsupp.coe_smul, Pi.smul_apply, RingHom.id_apply]
        change ((forwardEquivFinsupp n (r.down • x.down)) α) =
          r.down * ((forwardEquivFinsupp n x.down) α)
        rw [LinearEquiv.map_smul]
        rfl
      invFun := fun f =>
        ULift.up ((forwardEquivFinsupp n).symm (f.mapRange ULift.down rfl))
      left_inv := fun x => by
        apply ULift.ext
        dsimp only
        have h : ((forwardEquivFinsupp n x.down).mapRange ULift.up rfl).mapRange ULift.down rfl =
            forwardEquivFinsupp n x.down := by
          ext α
          simp
        rw [h, LinearEquiv.symm_apply_apply]
      right_inv := fun f => by
        ext α
        simp }

lemma prove_positiveTorVanishes (V : Type u) [AddCommGroup V] [Module ℂ V] :
    positiveTorVanishes V := by
  unfold positiveTorVanishes
  dsimp only
  let n := Module.finrank ℂ V
  letI : AddCommGroup (Forward n) :=
    TensorProduct.addCommGroup (R := ℂ) (M := Weyl n) (N := Polynomials n)
  letI : Module (ULift.{u} (Functions n)) (Backward V) := ULift.module
  letI : Module (ULift.{u} (Functions n)) (Forward n) := ULift.module
  letI : AddCommGroup (ULift.{u} (Forward n)) := ULift.addCommGroup
  letI : Module (ULift.{u} (Functions n)) (ULift.{u} (Forward n)) := ULift.module'
  haveI : CategoryTheory.Projective
      (ModuleCat.of (ULift.{u} (Functions n)) (ULift.{u} (Forward n))) :=
    ModuleCat.projective_of_free (uliftForwardBasis.{u} n)
  intro i
  exact isZero_Tor_succ_of_projective (ModuleCat (ULift.{u} (Functions n)))
    (ModuleCat.of (ULift.{u} (Functions n)) (Backward V))
    (ModuleCat.of (ULift.{u} (Functions n)) (ULift.{u} (Forward n))) i

end WeylBasis

section Iso

instance instIsScalarTowerForward (n : ℕ) : IsScalarTower ℂ (Functions n) (Forward n) :=
  multiplicationScalarTower (R := Functions n) (A := Forward n) (forwardFunctions n)

variable (V : Type*) [AddCommGroup V] [Module ℂ V]

noncomputable def coreBilinC (n : ℕ) :
    BackwardCore n →ₗ[ℂ] Forward n →ₗ[ℂ] ProductWeylCoordinates n :=
  TensorProduct.lift
    { toFun := fun f =>
        { toFun := fun d₂ =>
            TensorProduct.lift
              { toFun := fun d₁ =>
                  { toFun := fun g =>
                      (multiplyPolynomial n f * d₁) ⊗ₜ[ℂ] (multiplyPolynomialOpposite n g * d₂)
                    map_add' := fun g₁ g₂ => by rw [map_add, add_mul, TensorProduct.tmul_add]
                    map_smul' := fun c g => by
                      simp [Algebra.smul_mul_assoc, TensorProduct.tmul_smul] }
                map_add' := fun d₁ d₁' => by
                  ext g
                  simp [mul_add, TensorProduct.add_tmul]
                map_smul' := fun c d₁ => by
                  ext g
                  simp [Algebra.mul_smul_comm, TensorProduct.smul_tmul'] }
          map_add' := fun d₂ d₂' => by
            ext d₁ g
            simp [mul_add, TensorProduct.tmul_add]
          map_smul' := fun c d₂ => by
            ext d₁ g
            simp [Algebra.mul_smul_comm, TensorProduct.tmul_smul] }
      map_add' := fun f₁ f₂ => by
        ext d₂ d₁ g
        simp [map_add, add_mul, TensorProduct.add_tmul]
      map_smul' := fun c f => by
        ext d₂ d₁ g
        simp [Algebra.smul_mul_assoc, TensorProduct.smul_tmul'] }

@[simp]
lemma coreBilinC_tmul (n : ℕ) (f : Polynomials n) (d₂ : (Weyl n)ᵐᵒᵖ)
    (d₁ : Weyl n) (g : Polynomials n) :
    coreBilinC n (f ⊗ₜ[ℂ] d₂) (d₁ ⊗ₜ[ℂ] g) =
      (multiplyPolynomial n f * d₁) ⊗ₜ[ℂ] (multiplyPolynomialOpposite n g * d₂) := rfl

lemma smul_backwardCore_tmul (n : ℕ) (a b f : Polynomials n) (d₂ : (Weyl n)ᵐᵒᵖ) :
    (a ⊗ₜ[ℂ] b : Functions n) • (f ⊗ₜ[ℂ] d₂ : BackwardCore n) =
      (a * f) ⊗ₜ[ℂ] (multiplyPolynomialOpposite n b * d₂) := by
  change (backwardFunctions n (a ⊗ₜ[ℂ] b)) * (f ⊗ₜ[ℂ] d₂) = _
  rw [backwardFunctions, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    Algebra.TensorProduct.tmul_mul_tmul]

lemma smul_forwardCore_tmul (n : ℕ) (a b g : Polynomials n) (d₁ : Weyl n) :
    (a ⊗ₜ[ℂ] b : Functions n) • (d₁ ⊗ₜ[ℂ] g : Forward n) =
      (multiplyPolynomial n a * d₁) ⊗ₜ[ℂ] (b * g) := by
  change (forwardFunctions n (a ⊗ₜ[ℂ] b)) * (d₁ ⊗ₜ[ℂ] g) = _
  rw [forwardFunctions, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    Algebra.TensorProduct.tmul_mul_tmul]

lemma smul_productCore_tmul (n : ℕ) (a b : Polynomials n) (d₁ : Weyl n) (d₂ : (Weyl n)ᵐᵒᵖ) :
    (a ⊗ₜ[ℂ] b : Functions n) • (d₁ ⊗ₜ[ℂ] d₂ : ProductWeylCoordinates n) =
      (multiplyPolynomial n a * d₁) ⊗ₜ[ℂ] (multiplyPolynomialOpposite n b * d₂) := by
  change (productFunctions n (a ⊗ₜ[ℂ] b)) * (d₁ ⊗ₜ[ℂ] d₂) = _
  rw [productFunctions, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul]

lemma coreBilinC_smul_left (n : ℕ) (r : Functions n) (x : BackwardCore n) (y : Forward n) :
    coreBilinC n (r • x) y = r • coreBilinC n x y := by
  induction r using TensorProduct.induction_on with
  | zero =>
    have h1 : (0 : Functions n) • x = 0 := zero_smul (Functions n) x
    have h2 : (0 : Functions n) • coreBilinC n x y = 0 :=
      zero_smul (Functions n) (coreBilinC n x y)
    rw [h1, h2, LinearMap.map_zero, LinearMap.zero_apply]
  | add r₁ r₂ h₁ h₂ =>
    rw [add_smul, add_smul, LinearMap.map_add, LinearMap.add_apply, h₁, h₂]
  | tmul a b =>
    induction x using TensorProduct.induction_on with
    | zero => rw [smul_zero, LinearMap.map_zero, LinearMap.zero_apply, smul_zero]
    | add x₁ x₂ h₁ h₂ =>
      rw [smul_add, LinearMap.map_add, LinearMap.add_apply, LinearMap.map_add,
        LinearMap.add_apply, smul_add, h₁, h₂]
    | tmul f d₂ =>
      induction y using TensorProduct.induction_on with
      | zero => rw [LinearMap.map_zero, LinearMap.map_zero, smul_zero]
      | add y₁ y₂ h₁ h₂ =>
        rw [LinearMap.map_add, LinearMap.map_add, smul_add, h₁, h₂]
      | tmul d₁ g =>
        rw [smul_backwardCore_tmul, coreBilinC_tmul, coreBilinC_tmul, smul_productCore_tmul,
          map_mul, mul_assoc, ← mul_assoc (multiplyPolynomialOpposite n g),
          ← map_mul, mul_comm g b, map_mul, mul_assoc]

lemma coreBilinC_smul_right (n : ℕ) (r : Functions n) (x : BackwardCore n) (y : Forward n) :
    coreBilinC n x (r • y) = r • coreBilinC n x y := by
  induction r using TensorProduct.induction_on with
  | zero =>
    have h1 : (0 : Functions n) • y = 0 := zero_smul (Functions n) y
    have h2 : (0 : Functions n) • coreBilinC n x y = 0 :=
      zero_smul (Functions n) (coreBilinC n x y)
    rw [h1, h2, LinearMap.map_zero]
  | add r₁ r₂ h₁ h₂ =>
    rw [add_smul, add_smul, LinearMap.map_add, h₁, h₂]
  | tmul a b =>
    induction x using TensorProduct.induction_on with
    | zero => rw [LinearMap.map_zero, LinearMap.zero_apply, LinearMap.zero_apply, smul_zero]
    | add x₁ x₂ h₁ h₂ =>
      rw [LinearMap.map_add, LinearMap.add_apply, LinearMap.add_apply, smul_add, h₁, h₂]
    | tmul f d₂ =>
      induction y using TensorProduct.induction_on with
      | zero => rw [smul_zero, LinearMap.map_zero, smul_zero]
      | add y₁ y₂ h₁ h₂ =>
        rw [smul_add, LinearMap.map_add, LinearMap.map_add, smul_add, h₁, h₂]
      | tmul d₁ g =>
        rw [smul_forwardCore_tmul, coreBilinC_tmul, coreBilinC_tmul, smul_productCore_tmul,
          ← mul_assoc, ← map_mul, mul_comm f a, map_mul, mul_assoc, map_mul, mul_assoc]

noncomputable def twistedBilinC :
    Backward V →ₗ[ℂ] Forward (Module.finrank ℂ V) →ₗ[ℂ] TwistedWeyl V :=
  TensorProduct.lift
    { toFun := fun x =>
        { toFun := fun ω =>
            { toFun := fun y => coreBilinC (Module.finrank ℂ V) x y ⊗ₜ[ℂ] ω
              map_add' := fun y₁ y₂ => by
                rw [LinearMap.map_add, TensorProduct.add_tmul]
              map_smul' := fun c y => by
                dsimp only [RingHom.id_apply]
                rw [LinearMap.map_smul, ← TensorProduct.smul_tmul'] }
          map_add' := fun ω₁ ω₂ =>
            LinearMap.ext fun y => TensorProduct.tmul_add _ _ _
          map_smul' := fun c ω =>
            LinearMap.ext fun y => TensorProduct.tmul_smul _ _ _ }
      map_add' := fun x₁ x₂ =>
        LinearMap.ext fun ω => LinearMap.ext fun y => by
          change coreBilinC (Module.finrank ℂ V) (x₁ + x₂) y ⊗ₜ[ℂ] ω =
            coreBilinC (Module.finrank ℂ V) x₁ y ⊗ₜ[ℂ] ω +
              coreBilinC (Module.finrank ℂ V) x₂ y ⊗ₜ[ℂ] ω
          rw [LinearMap.map_add, LinearMap.add_apply, TensorProduct.add_tmul]
      map_smul' := fun c x =>
        LinearMap.ext fun ω => LinearMap.ext fun y => by
          change coreBilinC (Module.finrank ℂ V) (c • x) y ⊗ₜ[ℂ] ω =
            c • (coreBilinC (Module.finrank ℂ V) x y ⊗ₜ[ℂ] ω)
          rw [LinearMap.map_smul, LinearMap.smul_apply, ← TensorProduct.smul_tmul'] }

@[simp]
lemma twistedBilinC_tmul (x : BackwardCore (Module.finrank ℂ V)) (ω : Determinant V)
    (y : Forward (Module.finrank ℂ V)) :
    twistedBilinC V (x ⊗ₜ[ℂ] ω) y = coreBilinC (Module.finrank ℂ V) x y ⊗ₜ[ℂ] ω := rfl

lemma twistedBilinC_smul_left (r : Functions (Module.finrank ℂ V)) (z : Backward V)
    (y : Forward (Module.finrank ℂ V)) :
    twistedBilinC V (r • z) y = r • twistedBilinC V z y := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z₁ z₂ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
  | tmul x ω =>
    change twistedBilinC V ((r • x) ⊗ₜ[ℂ] ω) y = (r • coreBilinC _ x y) ⊗ₜ[ℂ] ω
    rw [twistedBilinC_tmul, coreBilinC_smul_left]

lemma twistedBilinC_smul_right (r : Functions (Module.finrank ℂ V)) (z : Backward V)
    (y : Forward (Module.finrank ℂ V)) :
    twistedBilinC V z (r • y) = r • twistedBilinC V z y := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z₁ z₂ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
  | tmul x ω =>
    change twistedBilinC V (x ⊗ₜ[ℂ] ω) (r • y) = (r • coreBilinC _ x y) ⊗ₜ[ℂ] ω
    rw [twistedBilinC_tmul, coreBilinC_smul_right]

noncomputable def toTwisted :
    Backward V ⊗[Functions (Module.finrank ℂ V)] Forward (Module.finrank ℂ V) →ₗ[Functions (Module.finrank ℂ V)]
      TwistedWeyl V :=
  TensorProduct.lift
    { toFun := fun z =>
        { toFun := fun y => twistedBilinC V z y
          map_add' := fun y₁ y₂ => map_add _ y₁ y₂
          map_smul' := fun r y => twistedBilinC_smul_right V r z y }
      map_add' := fun z₁ z₂ => by
        ext y
        simp
      map_smul' := fun r z => by
        ext y
        exact twistedBilinC_smul_left V r z y }

@[simp]
lemma toTwisted_tmul (x : BackwardCore (Module.finrank ℂ V)) (ω : Determinant V)
    (y : Forward (Module.finrank ℂ V)) :
    toTwisted V ((x ⊗ₜ[ℂ] ω) ⊗ₜ[Functions (Module.finrank ℂ V)] y) =
      coreBilinC (Module.finrank ℂ V) x y ⊗ₜ[ℂ] ω := rfl

lemma c_smul_tmul_left (c : ℂ) (b : Backward V) (y : Forward (Module.finrank ℂ V)) :
    (c • b) ⊗ₜ[Functions (Module.finrank ℂ V)] y =
      c • (b ⊗ₜ[Functions (Module.finrank ℂ V)] y) := by
  rw [← algebraMap_smul (Functions (Module.finrank ℂ V)) c b,
    TensorProduct.smul_tmul', algebraMap_smul]

lemma c_smul_tmul_right (c : ℂ) (b : Backward V) (y : Forward (Module.finrank ℂ V)) :
    b ⊗ₜ[Functions (Module.finrank ℂ V)] (c • y) =
      c • (b ⊗ₜ[Functions (Module.finrank ℂ V)] y) := by
  rw [← algebraMap_smul (Functions (Module.finrank ℂ V)) c y,
    TensorProduct.tmul_smul, algebraMap_smul]

noncomputable def fromCoreC (ω : Determinant V) :
    ProductWeylCoordinates (Module.finrank ℂ V) →ₗ[ℂ]
      Backward V ⊗[Functions (Module.finrank ℂ V)] Forward (Module.finrank ℂ V) :=
  TensorProduct.lift
    { toFun := fun d₁ =>
        { toFun := fun d₂ =>
            (((1 : Polynomials _) ⊗ₜ[ℂ] d₂) ⊗ₜ[ℂ] ω) ⊗ₜ[Functions (Module.finrank ℂ V)]
              (d₁ ⊗ₜ[ℂ] (1 : Polynomials _))
          map_add' := fun d₂ d₂' => by
            rw [TensorProduct.tmul_add, TensorProduct.add_tmul, TensorProduct.add_tmul]
          map_smul' := fun c d₂ => by
            dsimp only [RingHom.id_apply]
            rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', c_smul_tmul_left] }
      map_add' := fun d₁ d₁' => by
        ext d₂
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [TensorProduct.add_tmul, TensorProduct.tmul_add]
      map_smul' := fun c d₁ => by
        ext d₂
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        rw [← TensorProduct.smul_tmul', c_smul_tmul_right] }

@[simp]
lemma fromCoreC_tmul (ω : Determinant V) (d₁ : Weyl (Module.finrank ℂ V))
    (d₂ : (Weyl (Module.finrank ℂ V))ᵐᵒᵖ) :
    fromCoreC V ω (d₁ ⊗ₜ[ℂ] d₂) =
      (((1 : Polynomials _) ⊗ₜ[ℂ] d₂) ⊗ₜ[ℂ] ω) ⊗ₜ[Functions (Module.finrank ℂ V)]
        (d₁ ⊗ₜ[ℂ] (1 : Polynomials _)) := rfl

noncomputable def fromTwistedC :
    TwistedWeyl V →ₗ[ℂ]
      Backward V ⊗[Functions (Module.finrank ℂ V)] Forward (Module.finrank ℂ V) :=
  TensorProduct.lift
    { toFun := fun w =>
        { toFun := fun ω => fromCoreC V ω w
          map_add' := fun ω₁ ω₂ => by
            induction w using TensorProduct.induction_on with
            | zero => rw [LinearMap.map_zero, LinearMap.map_zero, LinearMap.map_zero, add_zero]
            | add w₁ w₂ h₁ h₂ =>
              rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, h₁, h₂, add_add_add_comm]
            | tmul d₁ d₂ =>
              rw [fromCoreC_tmul, fromCoreC_tmul, fromCoreC_tmul,
                TensorProduct.tmul_add, TensorProduct.add_tmul]
          map_smul' := fun c ω => by
            dsimp only [RingHom.id_apply]
            induction w using TensorProduct.induction_on with
            | zero => rw [LinearMap.map_zero, LinearMap.map_zero, smul_zero]
            | add w₁ w₂ h₁ h₂ =>
              rw [LinearMap.map_add, LinearMap.map_add, h₁, h₂, smul_add]
            | tmul d₁ d₂ =>
              rw [fromCoreC_tmul, fromCoreC_tmul, TensorProduct.tmul_smul, c_smul_tmul_left] }
      map_add' := fun w₁ w₂ => by
        ext ω
        exact LinearMap.map_add (fromCoreC V ω) w₁ w₂
      map_smul' := fun c w => by
        ext ω
        exact LinearMap.map_smul (fromCoreC V ω) c w }

@[simp]
lemma fromTwistedC_tmul (d₁ : Weyl (Module.finrank ℂ V)) (d₂ : (Weyl (Module.finrank ℂ V))ᵐᵒᵖ)
    (ω : Determinant V) :
    fromTwistedC V ((d₁ ⊗ₜ[ℂ] d₂) ⊗ₜ[ℂ] ω) =
      (((1 : Polynomials _) ⊗ₜ[ℂ] d₂) ⊗ₜ[ℂ] ω) ⊗ₜ[Functions (Module.finrank ℂ V)]
        (d₁ ⊗ₜ[ℂ] (1 : Polynomials _)) := rfl

lemma smul_backward_tmul (a b f : Polynomials (Module.finrank ℂ V))
    (d₂ : (Weyl (Module.finrank ℂ V))ᵐᵒᵖ) (ω : Determinant V) :
    (a ⊗ₜ[ℂ] b : Functions (Module.finrank ℂ V)) • ((f ⊗ₜ[ℂ] d₂) ⊗ₜ[ℂ] ω) =
      ((a * f) ⊗ₜ[ℂ] (multiplyPolynomialOpposite _ b * d₂)) ⊗ₜ[ℂ] ω := by
  change ((backwardFunctions _ (a ⊗ₜ[ℂ] b)) * (f ⊗ₜ[ℂ] d₂)) ⊗ₜ[ℂ] ω = _
  rw [backwardFunctions, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    Algebra.TensorProduct.tmul_mul_tmul]

lemma smul_forward_tmul (a b g : Polynomials (Module.finrank ℂ V))
    (d₁ : Weyl (Module.finrank ℂ V)) :
    (a ⊗ₜ[ℂ] b : Functions (Module.finrank ℂ V)) • (d₁ ⊗ₜ[ℂ] g) =
      (multiplyPolynomial _ a * d₁) ⊗ₜ[ℂ] (b * g) := by
  change (forwardFunctions _ (a ⊗ₜ[ℂ] b)) * (d₁ ⊗ₜ[ℂ] g) = _
  rw [forwardFunctions, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    Algebra.TensorProduct.tmul_mul_tmul]

lemma smul_twisted_tmul (a b : Polynomials (Module.finrank ℂ V))
    (d₁ : Weyl (Module.finrank ℂ V)) (d₂ : (Weyl (Module.finrank ℂ V))ᵐᵒᵖ) (ω : Determinant V) :
    (a ⊗ₜ[ℂ] b : Functions (Module.finrank ℂ V)) • ((d₁ ⊗ₜ[ℂ] d₂) ⊗ₜ[ℂ] ω) =
      ((multiplyPolynomial _ a * d₁) ⊗ₜ[ℂ] (multiplyPolynomialOpposite _ b * d₂)) ⊗ₜ[ℂ] ω := by
  change ((productFunctions _ (a ⊗ₜ[ℂ] b)) * (d₁ ⊗ₜ[ℂ] d₂)) ⊗ₜ[ℂ] ω = _
  rw [productFunctions, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul]

lemma tmul_smul_left (r : Functions (Module.finrank ℂ V)) (b : Backward V)
    (y : Forward (Module.finrank ℂ V)) :
    (r • b) ⊗ₜ[Functions (Module.finrank ℂ V)] y =
      r • (b ⊗ₜ[Functions (Module.finrank ℂ V)] y) :=
  (TensorProduct.smul_tmul' r b y).symm

lemma tmul_smul_right (r : Functions (Module.finrank ℂ V)) (b : Backward V)
    (y : Forward (Module.finrank ℂ V)) :
    b ⊗ₜ[Functions (Module.finrank ℂ V)] (r • y) =
      r • (b ⊗ₜ[Functions (Module.finrank ℂ V)] y) :=
  TensorProduct.tmul_smul r b y

lemma fromTwistedC_smul_tmul (a b : Polynomials (Module.finrank ℂ V))
    (d₁ : Weyl (Module.finrank ℂ V)) (d₂ : (Weyl (Module.finrank ℂ V))ᵐᵒᵖ) (ω : Determinant V) :
    fromTwistedC V ((a ⊗ₜ[ℂ] b : Functions (Module.finrank ℂ V)) • ((d₁ ⊗ₜ[ℂ] d₂) ⊗ₜ[ℂ] ω)) =
      (a ⊗ₜ[ℂ] b : Functions (Module.finrank ℂ V)) • fromTwistedC V ((d₁ ⊗ₜ[ℂ] d₂) ⊗ₜ[ℂ] ω) := by
  rw [smul_twisted_tmul, fromTwistedC_tmul, fromTwistedC_tmul]
  have hL : (((1 : Polynomials (Module.finrank ℂ V)) ⊗ₜ[ℂ]
        (multiplyPolynomialOpposite (Module.finrank ℂ V) b * d₂)) ⊗ₜ[ℂ] ω) =
      ((1 : Polynomials (Module.finrank ℂ V)) ⊗ₜ[ℂ] b : Functions (Module.finrank ℂ V)) •
        (((1 : Polynomials (Module.finrank ℂ V)) ⊗ₜ[ℂ] d₂) ⊗ₜ[ℂ] ω) := by
    rw [smul_backward_tmul, one_mul]
  have hR : (multiplyPolynomial (Module.finrank ℂ V) a * d₁) ⊗ₜ[ℂ]
        (1 : Polynomials (Module.finrank ℂ V)) =
      (a ⊗ₜ[ℂ] (1 : Polynomials (Module.finrank ℂ V)) : Functions (Module.finrank ℂ V)) •
        (d₁ ⊗ₜ[ℂ] (1 : Polynomials (Module.finrank ℂ V))) := by
    rw [smul_forward_tmul, one_mul]
  have hmul : ((1 : Polynomials (Module.finrank ℂ V)) ⊗ₜ[ℂ] b : Functions (Module.finrank ℂ V)) *
      (a ⊗ₜ[ℂ] (1 : Polynomials (Module.finrank ℂ V)) : Functions (Module.finrank ℂ V)) =
      a ⊗ₜ[ℂ] b := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  rw [hL, hR, tmul_smul_left, tmul_smul_right, ← hmul]
  exact (mul_smul ((1 : Polynomials (Module.finrank ℂ V)) ⊗ₜ[ℂ] b : Functions (Module.finrank ℂ V))
    (a ⊗ₜ[ℂ] (1 : Polynomials (Module.finrank ℂ V)) : Functions (Module.finrank ℂ V))
    ((((1 : Polynomials (Module.finrank ℂ V)) ⊗ₜ[ℂ] d₂) ⊗ₜ[ℂ] ω) ⊗ₜ[Functions (Module.finrank ℂ V)]
      (d₁ ⊗ₜ[ℂ] (1 : Polynomials (Module.finrank ℂ V))))).symm

lemma fromTwistedC_smul (r : Functions (Module.finrank ℂ V)) (t : TwistedWeyl V) :
    fromTwistedC V (r • t) = r • fromTwistedC V t := by
  induction r using TensorProduct.induction_on with
  | zero =>
    have h1 : (0 : Functions (Module.finrank ℂ V)) • t = 0 :=
      zero_smul (Functions (Module.finrank ℂ V)) t
    have h2 : (0 : Functions (Module.finrank ℂ V)) • fromTwistedC V t = 0 :=
      zero_smul (Functions (Module.finrank ℂ V)) (fromTwistedC V t)
    rw [h1, h2, LinearMap.map_zero]
  | add r₁ r₂ h₁ h₂ =>
    rw [add_smul, add_smul, LinearMap.map_add, h₁, h₂]
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => rw [smul_zero, LinearMap.map_zero, smul_zero]
    | add t₁ t₂ h₁ h₂ =>
      rw [smul_add, LinearMap.map_add, LinearMap.map_add, smul_add, h₁, h₂]
    | tmul w ω =>
      induction w using TensorProduct.induction_on with
      | zero =>
        rw [TensorProduct.zero_tmul, smul_zero, LinearMap.map_zero, smul_zero]
      | add w₁ w₂ h₁ h₂ =>
        rw [TensorProduct.add_tmul, smul_add, LinearMap.map_add, LinearMap.map_add,
          smul_add, h₁, h₂]
      | tmul d₁ d₂ =>
        exact fromTwistedC_smul_tmul V a b d₁ d₂ ω

noncomputable def fromTwisted :
    TwistedWeyl V →ₗ[Functions (Module.finrank ℂ V)]
      Backward V ⊗[Functions (Module.finrank ℂ V)] Forward (Module.finrank ℂ V) :=
  { toFun := fromTwistedC V
    map_add' := LinearMap.map_add (fromTwistedC V)
    map_smul' := fromTwistedC_smul V }

lemma toTwisted_comp_fromTwisted :
    (toTwisted V).comp (fromTwisted V) = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  change toTwisted V (fromTwistedC V x) = x
  induction x using TensorProduct.induction_on with
  | zero => rw [LinearMap.map_zero, LinearMap.map_zero]
  | add x₁ x₂ h₁ h₂ =>
    rw [LinearMap.map_add, LinearMap.map_add, h₁, h₂]
  | tmul w ω =>
    induction w using TensorProduct.induction_on with
    | zero => rw [TensorProduct.zero_tmul, LinearMap.map_zero, LinearMap.map_zero]
    | add w₁ w₂ h₁ h₂ =>
      rw [TensorProduct.add_tmul, LinearMap.map_add, LinearMap.map_add, h₁, h₂]
    | tmul d₁ d₂ =>
      rw [fromTwistedC_tmul, toTwisted_tmul, coreBilinC_tmul, map_one, map_one,
        one_mul, one_mul]

lemma fromTwisted_comp_toTwisted :
    (fromTwisted V).comp (toTwisted V) = LinearMap.id := by
  refine LinearMap.ext fun z => ?_
  change fromTwistedC V (toTwisted V z) = z
  induction z using TensorProduct.induction_on with
  | zero => rw [LinearMap.map_zero, LinearMap.map_zero]
  | add z₁ z₂ h₁ h₂ =>
    rw [LinearMap.map_add, LinearMap.map_add, h₁, h₂]
  | tmul b y =>
    induction b using TensorProduct.induction_on with
    | zero => rw [TensorProduct.zero_tmul, LinearMap.map_zero, LinearMap.map_zero]
    | add b₁ b₂ h₁ h₂ =>
      rw [TensorProduct.add_tmul, LinearMap.map_add, LinearMap.map_add, h₁, h₂]
    | tmul x ω =>
      induction x using TensorProduct.induction_on with
      | zero =>
        rw [TensorProduct.zero_tmul, TensorProduct.zero_tmul,
          LinearMap.map_zero, LinearMap.map_zero]
      | add x₁ x₂ h₁ h₂ =>
        rw [TensorProduct.add_tmul, TensorProduct.add_tmul,
          LinearMap.map_add, LinearMap.map_add, h₁, h₂]
      | tmul f d₂ =>
        induction y using TensorProduct.induction_on with
        | zero => rw [TensorProduct.tmul_zero, LinearMap.map_zero, LinearMap.map_zero]
        | add y₁ y₂ h₁ h₂ =>
          rw [TensorProduct.tmul_add, LinearMap.map_add, LinearMap.map_add, h₁, h₂]
        | tmul d₁ g =>
          rw [toTwisted_tmul, coreBilinC_tmul, fromTwistedC_tmul]
          have hL : (((1 : Polynomials (Module.finrank ℂ V)) ⊗ₜ[ℂ]
                (multiplyPolynomialOpposite (Module.finrank ℂ V) g * d₂)) ⊗ₜ[ℂ] ω) =
              ((1 : Polynomials (Module.finrank ℂ V)) ⊗ₜ[ℂ] g : Functions (Module.finrank ℂ V)) •
                (((1 : Polynomials (Module.finrank ℂ V)) ⊗ₜ[ℂ] d₂) ⊗ₜ[ℂ] ω) := by
            rw [smul_backward_tmul, one_mul]
          have hR : (multiplyPolynomial (Module.finrank ℂ V) f * d₁) ⊗ₜ[ℂ]
                (1 : Polynomials (Module.finrank ℂ V)) =
              (f ⊗ₜ[ℂ] (1 : Polynomials (Module.finrank ℂ V)) : Functions (Module.finrank ℂ V)) •
                (d₁ ⊗ₜ[ℂ] (1 : Polynomials (Module.finrank ℂ V))) := by
            rw [smul_forward_tmul, one_mul]
          rw [hL, hR, tmul_smul_left, tmul_smul_right,
            smul_comm, ← tmul_smul_right, ← tmul_smul_left]
          rw [smul_backward_tmul, smul_forward_tmul, mul_one, map_one, one_mul,
            map_one, one_mul, mul_one]

noncomputable def twistedEquiv :
    Backward V ⊗[Functions (Module.finrank ℂ V)] Forward (Module.finrank ℂ V) ≃ₗ[Functions (Module.finrank ℂ V)]
      TwistedWeyl V :=
  LinearEquiv.ofLinear (toTwisted V) (fromTwisted V)
    (toTwisted_comp_fromTwisted V) (fromTwisted_comp_toTwisted V)

lemma twistedEquiv_action (q p : Weyl (Module.finrank ℂ V))
    (z : Backward V ⊗[Functions (Module.finrank ℂ V)] Forward (Module.finrank ℂ V)) :
    twistedEquiv V (TensorProduct.map (backwardAction q) (forwardAction _ p) z) =
      productAction q p (twistedEquiv V z) := by
  let f : Backward V ⊗[Functions (Module.finrank ℂ V)] Forward (Module.finrank ℂ V) →ₗ[Functions (Module.finrank ℂ V)]
      TwistedWeyl V :=
    (twistedEquiv V).toLinearMap.comp
      (TensorProduct.map (backwardAction q) (forwardAction (Module.finrank ℂ V) p))
  let g : Backward V ⊗[Functions (Module.finrank ℂ V)] Forward (Module.finrank ℂ V) →ₗ[Functions (Module.finrank ℂ V)]
      TwistedWeyl V :=
    (productAction q p).comp (twistedEquiv V).toLinearMap
  change f z = g z
  induction z using TensorProduct.induction_on with
  | zero =>
    rw [LinearMap.map_zero, LinearMap.map_zero]
  | add z₁ z₂ h₁ h₂ =>
    rw [LinearMap.map_add, LinearMap.map_add, h₁, h₂]
  | tmul b y =>
    induction b using TensorProduct.induction_on with
    | zero =>
      rw [TensorProduct.zero_tmul, LinearMap.map_zero, LinearMap.map_zero]
    | add b₁ b₂ h₁ h₂ =>
      rw [TensorProduct.add_tmul, LinearMap.map_add, LinearMap.map_add, h₁, h₂]
    | tmul x ω =>
      induction x using TensorProduct.induction_on with
      | zero =>
        rw [TensorProduct.zero_tmul, TensorProduct.zero_tmul,
          LinearMap.map_zero, LinearMap.map_zero]
      | add x₁ x₂ h₁ h₂ =>
        rw [TensorProduct.add_tmul, TensorProduct.add_tmul,
          LinearMap.map_add, LinearMap.map_add, h₁, h₂]
      | tmul f₀ d₂ =>
        induction y using TensorProduct.induction_on with
        | zero =>
          rw [TensorProduct.tmul_zero, LinearMap.map_zero, LinearMap.map_zero]
        | add y₁ y₂ h₁ h₂ =>
          rw [TensorProduct.tmul_add, LinearMap.map_add, LinearMap.map_add, h₁, h₂]
        | tmul d₁ g₀ =>
          change toTwisted V
              ((TensorProduct.map (backwardAction q) (forwardAction _ p))
                (((f₀ ⊗ₜ[ℂ] d₂) ⊗ₜ[ℂ] ω) ⊗ₜ[Functions _] (d₁ ⊗ₜ[ℂ] g₀))) =
            productAction q p (toTwisted V (((f₀ ⊗ₜ[ℂ] d₂) ⊗ₜ[ℂ] ω) ⊗ₜ[Functions _] (d₁ ⊗ₜ[ℂ] g₀)))
          rw [TensorProduct.map_tmul, toTwisted_tmul, coreBilinC_tmul]
          have hb : backwardAction q ((f₀ ⊗ₜ[ℂ] d₂) ⊗ₜ[ℂ] ω) =
              ((f₀ * 1) ⊗ₜ[ℂ] (d₂ * MulOpposite.op q)) ⊗ₜ[ℂ] ω := by
            simp only [backwardAction, TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply]
            change ((f₀ ⊗ₜ[ℂ] d₂) * ((1 : Polynomials _) ⊗ₜ[ℂ] MulOpposite.op q)) ⊗ₜ[ℂ] ω = _
            rw [Algebra.TensorProduct.tmul_mul_tmul]
          have hf : forwardAction (Module.finrank ℂ V) p (d₁ ⊗ₜ[ℂ] g₀) =
              (d₁ * p) ⊗ₜ[ℂ] (g₀ * 1) := by
            change (d₁ ⊗ₜ[ℂ] g₀) * (p ⊗ₜ[ℂ] (1 : Polynomials _)) = _
            rw [Algebra.TensorProduct.tmul_mul_tmul]
          have hp : productAction q p
              (((multiplyPolynomial _ f₀ * d₁) ⊗ₜ[ℂ] (multiplyPolynomialOpposite _ g₀ * d₂)) ⊗ₜ[ℂ] ω) =
              (((multiplyPolynomial _ f₀ * d₁) * p) ⊗ₜ[ℂ]
                ((multiplyPolynomialOpposite _ g₀ * d₂) * MulOpposite.op q)) ⊗ₜ[ℂ] ω := by
            simp only [productAction, TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply]
            change (((multiplyPolynomial _ f₀ * d₁) ⊗ₜ[ℂ] (multiplyPolynomialOpposite _ g₀ * d₂)) *
              (p ⊗ₜ[ℂ] MulOpposite.op q)) ⊗ₜ[ℂ] ω = _
            rw [Algebra.TensorProduct.tmul_mul_tmul]
          rw [hb, hf, hp, toTwisted_tmul, coreBilinC_tmul, mul_one, mul_one, mul_assoc, mul_assoc]

end Iso

end OMA.P_mo_295356

theorem OMA.solution : type_of% @OMA.S_mo_295356.main := by
  intro V _ _ _
  exact ⟨OMA.P_mo_295356.prove_positiveTorVanishes V,
    OMA.P_mo_295356.twistedEquiv V,
    OMA.P_mo_295356.twistedEquiv_action V⟩
