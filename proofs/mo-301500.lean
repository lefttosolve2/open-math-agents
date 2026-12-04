import OMAStatements.S_mo_301500
import Mathlib

/-!
# Proof of mo-301500: Restricted extension of prime ideals of `ℚ[x₁, ..., xₙ]`

Source: https://mathoverflow.net/questions/301500
Proof of OMA.S_mo_301500.main as formalized in PR #114057 (by @Trlstanc).
Dario Spirito gave a proof for `n = 2` on MathOverflow (using Hilbert's irreducibility theorem);
this file proves the general statement for all `n : ℕ`.

Proof outline:
1. Pass to the integral domain `A = ℚ[x₁, ..., xₙ] ⧸ p`, and apply Noether normalization
   (`exists_finite_inj_algHom_of_fg`) to obtain `s : ℕ` and a finite injective `ℚ`-algebra
   homomorphism `g : R₀ →ₐ[ℚ] A`, where `R₀ = ℚ[t₁, ..., tₛ]`.
2. Over `F₀ = FractionRing R₀`, `K = FractionRing A` is finite-dimensional of dimension `mdim`.
   Clearing denominators of the multiplication matrices of the images of `x₁, ..., xₙ` on `K`
   gives a nonzero `D : R₀` and matrices `M_tilde i` over `R₀` whose entries have `totalDegree ≤ B_deg`.
3. Choose `B = mdim * B_deg + 2`, `M = B ^ s`, and map `R₀ →ₐ[ℚ] L` onto a field
   (`ℚ` when `s = 0`, or `AdjoinRoot (X ^ M - 2)` when `s ≥ 1`, irreducible by Eisenstein's criterion)
   sending `t_k ↦ α ^ (B ^ k)`. This map is surjective and annihilates no nonzero polynomial in `R₀`
   of `totalDegree ≤ mdim * B_deg`.
4. Lifting its maximal kernel along the integral extension `g : R₀ → A` yields a maximal ideal
   `m_A` of `A`, whose pullback `m` to `ℚ[x₁, ..., xₙ]` contains `p`. Any nonzero linear form
   `v ∈ m ∩ V` maps to `z ≠ 0` in `m_A`, forcing the constant term of `charpoly (∑ cᵢ M_tilde i)`
   to lie in `m_A ∩ R₀ = ker ψ`, contradicting the degree bound and invertibility of `D • z` in `K`.
-/

namespace OMA.P_mo_301500

/-- Base-`B` encoding of exponent tuples `Fin s → ℕ`. -/
def baseEncode (B : ℕ) {s : ℕ} (e : Fin s → ℕ) : ℕ :=
  ∑ k : Fin s, e k * B ^ (k : ℕ)

lemma baseEncode_lt {B : ℕ} (hB : 0 < B) :
    ∀ {s : ℕ} (e : Fin s → ℕ), (∀ k, e k < B) → baseEncode B e < B ^ s
  | 0, _, _ => by simp [baseEncode]
  | s + 1, e, he => by
    unfold baseEncode
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    have hrest : ∑ x : Fin s, e x.succ * B ^ ((x : ℕ) + 1) =
        B * baseEncode B (fun x => e x.succ) := by
      unfold baseEncode
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [pow_succ']
      ring
    rw [hrest]
    have ih := baseEncode_lt hB (fun x => e x.succ) (fun x => he x.succ)
    have h0 : e 0 < B := he 0
    have h1 : B * baseEncode B (fun x => e x.succ) + B ≤ B * B ^ s := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left B ih
    rw [pow_succ']
    omega

lemma baseEncode_inj {B : ℕ} (hB : 0 < B) :
    ∀ {s : ℕ} {e₁ e₂ : Fin s → ℕ},
      (∀ k, e₁ k < B) → (∀ k, e₂ k < B) → baseEncode B e₁ = baseEncode B e₂ → e₁ = e₂
  | 0, e₁, e₂, _, _, _ => funext fun k => Fin.elim0 k
  | s + 1, e₁, e₂, h₁, h₂, heq => by
    unfold baseEncode at heq
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at heq
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ] at heq
    have hmul : ∀ e : Fin (s + 1) → ℕ,
        ∑ x : Fin s, e x.succ * B ^ ((x : ℕ) + 1) = B * baseEncode B (fun x => e x.succ) := by
      intro e
      unfold baseEncode
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [pow_succ']; ring
    rw [hmul e₁, hmul e₂] at heq
    have hmod1 : (e₁ 0 + B * baseEncode B (fun x => e₁ x.succ)) % B = e₁ 0 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h₁ 0)]
    have hmod2 : (e₂ 0 + B * baseEncode B (fun x => e₂ x.succ)) % B = e₂ 0 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h₂ 0)]
    have hhead : e₁ 0 = e₂ 0 := by
      rw [← hmod1, heq, hmod2]
    have htail_mul : B * baseEncode B (fun x => e₁ x.succ) = B * baseEncode B (fun x => e₂ x.succ) := by
      omega
    have htail_eq : baseEncode B (fun x => e₁ x.succ) = baseEncode B (fun x => e₂ x.succ) :=
      Nat.mul_left_cancel hB htail_mul
    have htail := baseEncode_inj hB (fun x => h₁ x.succ) (fun x => h₂ x.succ) htail_eq
    funext k
    refine Fin.cases hhead (fun x => congrFun htail x) k

lemma irreducible_X_pow_sub_two {M : ℕ} (hM : 0 < M) :
    Irreducible ((Polynomial.X : Polynomial ℚ) ^ M - Polynomial.C 2) := by
  let fZ : Polynomial ℤ := Polynomial.X ^ M - Polynomial.C 2
  have hfZ_monic : fZ.Monic := Polynomial.monic_X_pow_sub_C 2 (by omega)
  have hfZ_prim : fZ.IsPrimitive := hfZ_monic.isPrimitive
  have hdegZ : fZ.natDegree = M := Polynomial.natDegree_X_pow_sub_C
  have hfZ_deg : fZ.degree = M := by
    rw [Polynomial.degree_eq_natDegree hfZ_monic.ne_zero, hdegZ]
  have hP_prime : (Ideal.span {(2 : ℤ)}).IsPrime := by
    rw [Ideal.span_singleton_prime (by norm_num)]
    exact Int.prime_two
  have hfZ_irr : Irreducible fZ := by
    refine Polynomial.irreducible_of_eisenstein_criterion hP_prime ?_ ?_ ?_ ?_ hfZ_prim
    · rw [hfZ_monic.leadingCoeff, Ideal.mem_span_singleton]
      norm_num
    · intro k hk
      rw [hfZ_deg] at hk
      have hkM : k < M := WithBot.coe_lt_coe.mp hk
      simp only [fZ, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      split_ifs with h1 h2
      · omega
      · omega
      · simp
      · simp
    · rw [hfZ_deg]
      exact WithBot.coe_pos.mpr hM
    · simp only [fZ, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_zero,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      split_ifs with h0
      · omega
      · norm_num
  have hcast : Polynomial.map (Int.castRingHom ℚ) fZ =
      (Polynomial.X : Polynomial ℚ) ^ M - Polynomial.C 2 := by
    simp [fZ]; rfl
  rw [← hcast]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hfZ_prim).mp hfZ_irr

lemma exists_surjective_hom_avoiding_deg (s N : ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (ψ : MvPolynomial (Fin s) ℚ →ₐ[ℚ] L),
      Function.Surjective ψ ∧
      ∀ f : MvPolynomial (Fin s) ℚ, f.totalDegree ≤ N → ψ f = 0 → f = 0 := by
  cases s with
  | zero =>
    refine ⟨ℚ, inferInstance, inferInstance, MvPolynomial.aeval Fin.elim0, ?_, ?_⟩
    · intro q
      exact ⟨MvPolynomial.C q, by simp⟩
    · intro f _ hf
      rw [MvPolynomial.eq_C_of_isEmpty f] at hf ⊢
      simp only [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at hf
      simp [hf]
  | succ s' =>
    set B := N + 2
    have hB_pos : 0 < B := by omega
    set M := B ^ (s' + 1)
    have hM_pos : 0 < M := pow_pos hB_pos _
    set qPoly : Polynomial ℚ := Polynomial.X ^ M - Polynomial.C 2
    have hq_irr : Irreducible qPoly := irreducible_X_pow_sub_two hM_pos
    have hq_ne : qPoly ≠ 0 := hq_irr.ne_zero
    have hq_deg : qPoly.natDegree = M := Polynomial.natDegree_X_pow_sub_C
    have : Fact (Irreducible qPoly) := ⟨hq_irr⟩
    let L := AdjoinRoot qPoly
    let α : L := AdjoinRoot.root qPoly
    let ψ : MvPolynomial (Fin (s' + 1)) ℚ →ₐ[ℚ] L :=
      MvPolynomial.aeval (fun k : Fin (s' + 1) => α ^ (B ^ (k : ℕ)))
    refine ⟨L, inferInstance, inferInstance, ψ, ?_, ?_⟩
    · intro y
      induction y using AdjoinRoot.induction_on with
      | ih p =>
        refine ⟨Polynomial.aeval (MvPolynomial.X 0) p, ?_⟩
        rw [← Polynomial.aeval_algHom_apply]
        simp only [ψ, MvPolynomial.aeval_X, Fin.val_zero, pow_zero, pow_one]
        exact AdjoinRoot.aeval_eq p
    · intro f hdeg hψ
      rw [MvPolynomial.as_sum f] at hψ ⊢
      simp only [map_sum, ψ, MvPolynomial.aeval_monomial, Finsupp.prod] at hψ
      have hterm : ∀ e ∈ f.support,
          algebraMap ℚ L (f.coeff e) * ∏ k ∈ e.support, (α ^ B ^ (k : ℕ)) ^ e k =
            f.coeff e • α ^ baseEncode B e := by
        intro e _
        rw [Algebra.smul_def]
        congr 1
        have hprod1 : ∏ k ∈ e.support, (α ^ B ^ (k : ℕ)) ^ e k =
            ∏ k : Fin (s' + 1), α ^ (e k * B ^ (k : ℕ)) := by
          rw [← Finset.prod_subset (Finset.subset_univ e.support)]
          · refine Finset.prod_congr rfl fun k _ => ?_
            rw [← pow_mul, mul_comm]
          · intro k _ hk
            rw [Finsupp.notMem_support_iff.mp hk, zero_mul, pow_zero]
        rw [hprod1, Finset.prod_pow_eq_pow_sum]
        rfl
      rw [Finset.sum_congr rfl hterm] at hψ
      let pb := AdjoinRoot.powerBasis hq_ne
      have hli : LinearIndependent ℚ pb.basis := pb.basis.linearIndependent
      have hcoord : ∀ e ∈ f.support, baseEncode B e < M := by
        intro e he
        refine baseEncode_lt hB_pos e fun k => ?_
        have hk : e k ≤ ∑ j : Fin (s' + 1), e j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
        have he_deg : ∑ j : Fin (s' + 1), e j ≤ f.totalDegree := by
          unfold MvPolynomial.totalDegree
          calc ∑ j : Fin (s' + 1), e j
              = e.sum (fun _ m => m) := by
                  rw [Finsupp.sum_fintype]
                  intro; rfl
            _ ≤ f.support.sup (fun m : Fin (s' + 1) →₀ ℕ => m.sum fun _ c => c) :=
                  Finset.le_sup (f := fun m : Fin (s' + 1) →₀ ℕ => m.sum fun _ c => c) he
        omega
      let gcoeff : Fin M → ℚ := fun j =>
        ∑ e ∈ f.support.filter (fun (e : Fin (s' + 1) →₀ ℕ) => baseEncode B ⇑e = j.1), f.coeff e
      have hsum_pb : ∑ j : Fin M, gcoeff j • pb.basis (Fin.cast hq_deg.symm j) = 0 := by
        rw [← hψ]
        have hpb_eq : ∀ j : Fin M, pb.basis (Fin.cast hq_deg.symm j) = α ^ j.1 := by
          intro j
          simp [pb]
          rfl
        simp_rw [hpb_eq, gcoeff, Finset.sum_smul]
        have hre : ∀ j : Fin M,
            (∑ e ∈ f.support.filter (fun (e : Fin (s' + 1) →₀ ℕ) => baseEncode B ⇑e = j.1),
              f.coeff e • α ^ j.1) =
            ∑ e ∈ f.support.filter (fun (e : Fin (s' + 1) →₀ ℕ) => baseEncode B ⇑e = j.1),
              f.coeff e • α ^ baseEncode B ⇑e := by
          intro j
          refine Finset.sum_congr rfl fun e he => ?_
          rw [(Finset.mem_filter.mp he).2]
        simp_rw [hre]
        let enc : (Fin (s' + 1) →₀ ℕ) → Fin M := fun e =>
          ⟨baseEncode B ⇑e % M, Nat.mod_lt _ hM_pos⟩
        have henc_eq : ∀ e ∈ f.support, (enc e).1 = baseEncode B ⇑e := fun e he =>
          Nat.mod_eq_of_lt (hcoord e he)
        have hfib : (∑ j : Fin M, ∑ e ∈ f.support.filter (fun e => enc e = j),
            f.coeff e • α ^ baseEncode B ⇑e) =
            ∑ e ∈ f.support, f.coeff e • α ^ baseEncode B ⇑e :=
          Finset.sum_fiberwise_of_maps_to (fun e _ => Finset.mem_univ (enc e)) _
        rw [← hfib]
        refine Finset.sum_congr rfl fun j _ => ?_
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext e
        simp only [Finset.mem_filter, and_congr_right_iff]
        intro he
        simp [Fin.ext_iff, henc_eq e he]
      have hg_zero : ∀ j : Fin M, gcoeff j = 0 := by
        have hli' : LinearIndependent ℚ (fun j : Fin M => pb.basis (Fin.cast hq_deg.symm j)) :=
          hli.comp (Fin.cast hq_deg.symm) (Fin.cast_injective _)
        exact Fintype.linearIndependent_iff.mp hli' gcoeff hsum_pb
      have hcoeff_zero : ∀ e ∈ f.support, f.coeff e = 0 := by
        intro e he
        let j : Fin M := ⟨baseEncode B (e : Fin (s' + 1) → ℕ), hcoord e he⟩
        have hfj := hg_zero j
        have hfilt : (f.support.filter (fun (e' : Fin (s' + 1) →₀ ℕ) =>
            baseEncode B ⇑e' = j.1)) = {e} := by
          ext e'
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨he', heq⟩
            ext k
            have hinj := baseEncode_inj hB_pos (e₁ := ⇑e') (e₂ := ⇑e) ?_ ?_ heq
            · exact congrFun hinj k
            · intro k'
              have hk' : e' k' ≤ ∑ j' : Fin (s' + 1), e' j' :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k')
              have he_deg : ∑ j' : Fin (s' + 1), e' j' ≤ f.totalDegree := by
                unfold MvPolynomial.totalDegree
                calc ∑ j' : Fin (s' + 1), e' j' = e'.sum (fun _ m => m) := by
                        rw [Finsupp.sum_fintype]; intro; rfl
                  _ ≤ f.support.sup (fun m : Fin (s' + 1) →₀ ℕ => m.sum fun _ c => c) :=
                        Finset.le_sup (f := fun m : Fin (s' + 1) →₀ ℕ => m.sum fun _ c => c) he'
              omega
            · intro k'
              have hk' : e k' ≤ ∑ j' : Fin (s' + 1), e j' :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k')
              have he_deg : ∑ j' : Fin (s' + 1), e j' ≤ f.totalDegree := by
                unfold MvPolynomial.totalDegree
                calc ∑ j' : Fin (s' + 1), e j' = e.sum (fun _ m => m) := by
                        rw [Finsupp.sum_fintype]; intro; rfl
                  _ ≤ f.support.sup (fun m : Fin (s' + 1) →₀ ℕ => m.sum fun _ c => c) :=
                        Finset.le_sup (f := fun m : Fin (s' + 1) →₀ ℕ => m.sum fun _ c => c) he
              omega
          · rintro rfl
            exact ⟨he, rfl⟩
        change ∑ e' ∈ f.support.filter (fun (e' : Fin (s' + 1) →₀ ℕ) =>
            baseEncode B ⇑e' = j.1), f.coeff e' = 0 at hfj
        rw [hfilt, Finset.sum_singleton] at hfj
        exact hfj
      exact Finset.sum_eq_zero fun e he => by simp [hcoeff_zero e he]

lemma charpoly_coeff_zero_totalDegree_le {s n mdim : ℕ}
    (c : Fin n → ℚ)
    (M_tilde : Fin n → Matrix (Fin mdim) (Fin mdim) (MvPolynomial (Fin s) ℚ))
    (B_deg : ℕ) (hB : ∀ i r col, (M_tilde i r col).totalDegree ≤ B_deg) :
    ((∑ i : Fin n, c i • M_tilde i).charpoly.coeff 0).totalDegree ≤ mdim * B_deg := by
  let B_mat := ∑ i : Fin n, c i • M_tilde i
  have hdet := Matrix.det_eq_sign_charpoly_coeff B_mat
  have hP0_eq : B_mat.charpoly.coeff 0 = (-1) ^ mdim * B_mat.det := by
    calc B_mat.charpoly.coeff 0
        = ((-1) ^ mdim * (-1) ^ mdim) * B_mat.charpoly.coeff 0 := by
            rw [← mul_pow]; norm_num
      _ = (-1) ^ mdim * ((-1) ^ Fintype.card (Fin mdim) * B_mat.charpoly.coeff 0) := by
            simp [mul_assoc]
      _ = (-1) ^ mdim * B_mat.det := by rw [← hdet]
  rw [hP0_eq]
  have hneg1_deg : ((-1 : MvPolynomial (Fin s) ℚ) ^ mdim).totalDegree = 0 := by
    have hC : (-1 : MvPolynomial (Fin s) ℚ) ^ mdim = MvPolynomial.C ((-1 : ℚ) ^ mdim) := by simp
    rw [hC, MvPolynomial.totalDegree_C]
  calc ((-1 : MvPolynomial (Fin s) ℚ) ^ mdim * B_mat.det).totalDegree
      ≤ ((-1 : MvPolynomial (Fin s) ℚ) ^ mdim).totalDegree + B_mat.det.totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ = B_mat.det.totalDegree := by rw [hneg1_deg, zero_add]
    _ ≤ mdim * B_deg := by
      rw [Matrix.det_apply]
      refine MvPolynomial.totalDegree_finsetSum_le fun σ _ => ?_
      refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      calc ∑ r : Fin mdim, (B_mat (σ r) r).totalDegree
          ≤ ∑ _ : Fin mdim, B_deg := by
            refine Finset.sum_le_sum fun r _ => ?_
            simp only [B_mat, Matrix.sum_apply, Matrix.smul_apply]
            refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
            refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
            exact hB i (σ r) r
        _ = mdim * B_deg := by simp

lemma main_aux {n s : ℕ} (p : Ideal (MvPolynomial (Fin n) ℚ))
    (hp_inter : (p : Set (MvPolynomial (Fin n) ℚ)) ∩
      (OMA.S_mo_301500.linearSpan n : Set (MvPolynomial (Fin n) ℚ)) = {0})
    (A : Type*) [CommRing A] [IsDomain A] [Algebra ℚ A]
    (q : MvPolynomial (Fin n) ℚ →ₐ[ℚ] A) (hq_surj : Function.Surjective q)
    (hq_ker : RingHom.ker q.toRingHom = p)
    [Algebra (MvPolynomial (Fin s) ℚ) A] [IsScalarTower ℚ (MvPolynomial (Fin s) ℚ) A]
    [Module.Finite (MvPolynomial (Fin s) ℚ) A]
    [FaithfulSMul (MvPolynomial (Fin s) ℚ) A] :
    ∃ m : Ideal (MvPolynomial (Fin n) ℚ),
      m.IsMaximal ∧
      p ≤ m ∧
      (m : Set (MvPolynomial (Fin n) ℚ)) ∩
        (OMA.S_mo_301500.linearSpan n : Set (MvPolynomial (Fin n) ℚ)) = {0} := by
  let R := MvPolynomial (Fin n) ℚ
  let R₀ := MvPolynomial (Fin s) ℚ
  let F₀ := FractionRing R₀
  let K := FractionRing A
  have : Algebra.IsIntegral R₀ A := Algebra.IsIntegral.of_finite R₀ A
  have : Module.IsTorsionFree R₀ A := FaithfulSMul.to_isTorsionFree R₀ A
  let _ : Algebra F₀ K := FractionRing.liftAlgebra R₀ K
  have : IsScalarTower R₀ F₀ K := FractionRing.isScalarTower_liftAlgebra R₀ K
  have : FiniteDimensional F₀ K := inferInstance
  let mdim := Module.finrank F₀ K
  let b : Module.Basis (Fin mdim) F₀ K := Module.finBasis F₀ K
  let M_F : Fin n → Matrix (Fin mdim) (Fin mdim) F₀ := fun i =>
    LinearMap.toMatrix b b (Algebra.lmul F₀ K (algebraMap A K (q (MvPolynomial.X i))))
  have hdenom : ∃ (D : R₀) (M_tilde : Fin n → Matrix (Fin mdim) (Fin mdim) R₀),
      D ≠ 0 ∧ ∀ i r c, algebraMap R₀ F₀ (M_tilde i r c) = algebraMap R₀ F₀ D * M_F i r c := by
    let allEntries : Finset (Fin n × Fin mdim × Fin mdim) := Finset.univ
    let D_sub := IsLocalization.commonDenom (nonZeroDivisors R₀) allEntries
      (fun t => M_F t.1 t.2.1 t.2.2)
    refine ⟨D_sub.1, fun i r c => IsLocalization.integerMultiple (nonZeroDivisors R₀) allEntries
      (fun t => M_F t.1 t.2.1 t.2.2) ⟨(i, r, c), Finset.mem_univ _⟩,
      nonZeroDivisors.ne_zero D_sub.2, fun i r c => ?_⟩
    have h := IsLocalization.map_integerMultiple (nonZeroDivisors R₀) allEntries
      (fun t => M_F t.1 t.2.1 t.2.2) ⟨(i, r, c), Finset.mem_univ _⟩
    rw [Submonoid.smul_def, Algebra.smul_def] at h
    exact h
  obtain ⟨D, M_tilde, hD_ne, hM_tilde_eq⟩ := hdenom
  let B_deg : ℕ := (Finset.univ : Finset (Fin n × Fin mdim × Fin mdim)).sup
    (fun t => (M_tilde t.1 t.2.1 t.2.2).totalDegree)
  let N : ℕ := mdim * B_deg
  obtain ⟨L, _, _, ψ, hψ_surj, hψ_deg⟩ := exists_surjective_hom_avoiding_deg s N
  let m₀ : Ideal R₀ := RingHom.ker ψ.toRingHom
  have hm₀_max : m₀.IsMaximal := RingHom.ker_isMaximal_of_surjective ψ.toRingHom hψ_surj
  obtain ⟨m_A, hm_A_max, hm_A_over⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral m₀
      ((le_of_eq ((RingHom.injective_iff_ker_eq_bot _).mp
        (FaithfulSMul.algebraMap_injective R₀ A))).trans bot_le)
  let m : Ideal R := m_A.comap q.toRingHom
  have hm_max : m.IsMaximal := Ideal.comap_isMaximal_of_surjective q.toRingHom hq_surj
  have hpm : p ≤ m := by
    intro x hx
    change q x ∈ m_A
    have hqx : q x = 0 := by
      rw [← hq_ker, RingHom.mem_ker] at hx
      exact hx
    rw [hqx]
    exact m_A.zero_mem
  refine ⟨m, hm_max, hpm, ?_⟩
  apply Set.eq_singleton_iff_unique_mem.mpr
  refine ⟨⟨m.zero_mem, (OMA.S_mo_301500.linearSpan n).zero_mem⟩, ?_⟩
  rintro v ⟨hv_m, hv_V⟩
  by_contra hv_ne
  have hv_not_p : v ∉ p := by
    intro hv_p
    have hmem : v ∈ (p : Set R) ∩ (OMA.S_mo_301500.linearSpan n : Set R) := ⟨hv_p, hv_V⟩
    rw [hp_inter, Set.mem_singleton_iff] at hmem
    exact hv_ne hmem
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hv_V
  let z : A := q v
  have hz_ne : z ≠ 0 := by
    intro hz0
    apply hv_not_p
    rw [← hq_ker, RingHom.mem_ker]
    exact hz0
  have hz_mA : z ∈ m_A := hv_m
  let B_mat : Matrix (Fin mdim) (Fin mdim) R₀ := ∑ i : Fin n, c i • M_tilde i
  let P : Polynomial R₀ := B_mat.charpoly
  let w : K := algebraMap A K (algebraMap R₀ A D * z)
  have hw_eq : w = algebraMap R₀ F₀ D • algebraMap A K z := by
    simp only [w, map_mul, Algebra.smul_def]
    congr 1
    exact (IsScalarTower.algebraMap_apply R₀ A K D).symm.trans
      (IsScalarTower.algebraMap_apply R₀ F₀ K D)
  have hB_map : B_mat.map (algebraMap R₀ F₀) =
      LinearMap.toMatrix b b (Algebra.lmul F₀ K w) := by
    have hz_sum : z = ∑ i : Fin n, c i • q (MvPolynomial.X i) := by
      dsimp only [z]
      rw [← hc, map_sum]
      simp [map_smul]
    rw [hw_eq, hz_sum]
    have hlhs : ∀ r col, (B_mat.map (algebraMap R₀ F₀)) r col =
        ∑ i : Fin n, (c i : F₀) * (algebraMap R₀ F₀ D * M_F i r col) := by
      intro r col
      simp only [B_mat, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply ℚ R₀ F₀, eq_ratCast,
        hM_tilde_eq i r col]
    have hvec : algebraMap R₀ F₀ D • algebraMap A K (∑ i : Fin n, c i • q (MvPolynomial.X i)) =
        ∑ i : Fin n, (c i : F₀) • (algebraMap R₀ F₀ D • algebraMap A K (q (MvPolynomial.X i))) := by
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def (R := ℚ) (A := A), map_mul, ← IsScalarTower.algebraMap_apply ℚ A K,
        eq_ratCast, Algebra.smul_def (R := F₀) (A := K), Algebra.smul_def (R := F₀) (A := K),
        Algebra.smul_def (R := F₀) (A := K), map_ratCast]
      ring
    have hrhs_lmul : Algebra.lmul F₀ K
        (algebraMap R₀ F₀ D • algebraMap A K (∑ i : Fin n, c i • q (MvPolynomial.X i))) =
        ∑ i : Fin n, (c i : F₀) • (algebraMap R₀ F₀ D •
          Algebra.lmul F₀ K (algebraMap A K (q (MvPolynomial.X i)))) := by
      rw [hvec, map_sum]
      simp_rw [map_smul]
    rw [hrhs_lmul, map_sum]
    ext r col
    rw [hlhs r col]
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_smul, Matrix.smul_apply, smul_eq_mul, M_F]
  have hw_ne : w ≠ 0 := by
    rw [hw_eq]
    refine smul_ne_zero ?_ ?_
    · exact (FaithfulSMul.algebraMap_eq_zero_iff R₀ F₀).not.mpr hD_ne
    · exact (FaithfulSMul.algebraMap_eq_zero_iff A K).not.mpr hz_ne
  have hB_det_ne : B_mat.det ≠ 0 := by
    have hmul_inv : LinearMap.toMatrix b b (Algebra.lmul F₀ K w) *
        LinearMap.toMatrix b b (Algebra.lmul F₀ K w⁻¹) = 1 := by
      rw [← LinearMap.toMatrix_mul, ← map_mul, mul_inv_cancel₀ hw_ne, map_one,
        LinearMap.toMatrix_one]
    have hdet_mul : (LinearMap.toMatrix b b (Algebra.lmul F₀ K w)).det *
        (LinearMap.toMatrix b b (Algebra.lmul F₀ K w⁻¹)).det = 1 := by
      rw [← Matrix.det_mul, hmul_inv, Matrix.det_one]
    have hdetF_ne : (LinearMap.toMatrix b b (Algebra.lmul F₀ K w)).det ≠ 0 :=
      left_ne_zero_of_mul_eq_one hdet_mul
    rw [← hB_map] at hdetF_ne
    simp only [← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdetF_ne
    intro h0
    apply hdetF_ne
    rw [h0, map_zero]
  have hP0_ne : P.coeff 0 ≠ 0 := by
    have hdet := Matrix.det_eq_sign_charpoly_coeff B_mat
    intro h0
    apply hB_det_ne
    rw [hdet, h0, mul_zero]
  have hP0_deg : (P.coeff 0).totalDegree ≤ N :=
    charpoly_coeff_zero_totalDegree_le c M_tilde B_deg fun i r col =>
      Finset.le_sup (f := fun t : Fin n × Fin mdim × Fin mdim =>
        (M_tilde t.1 t.2.1 t.2.2).totalDegree) (Finset.mem_univ (i, r, col))
  have haeval_K : Polynomial.aeval w (P.map (algebraMap R₀ F₀)) = 0 := by
    have hchar : P.map (algebraMap R₀ F₀) = (Algebra.lmul F₀ K w).charpoly := by
      rw [← Matrix.charpoly_map, hB_map, LinearMap.charpoly_toMatrix]
    rw [hchar]
    exact Algebra.aeval_self_charpoly_lmul w
  have haeval_A : Polynomial.aeval (algebraMap R₀ A D * z) P = 0 := by
    apply FaithfulSMul.algebraMap_injective A K
    rw [map_zero, ← haeval_K, Polynomial.aeval_map_algebraMap,
      Polynomial.aeval_algebraMap_apply]
  have hP0_mem : P.coeff 0 ∈ m₀ := by
    rw [← hm_A_over, Ideal.mem_comap]
    have hsum : Polynomial.aeval (algebraMap R₀ A D * z) P =
        algebraMap R₀ A (P.coeff 0) + (algebraMap R₀ A D * z) *
          ∑ k ∈ Finset.range P.natDegree,
            algebraMap R₀ A (P.coeff (k + 1)) * (algebraMap R₀ A D * z) ^ k := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ']
      simp only [pow_zero, mul_one]
      rw [add_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ']
      ring
    rw [hsum] at haeval_A
    have htail : (algebraMap R₀ A D * z) * ∑ k ∈ Finset.range P.natDegree,
        algebraMap R₀ A (P.coeff (k + 1)) * (algebraMap R₀ A D * z) ^ k ∈ m_A :=
      m_A.mul_mem_right _ (m_A.mul_mem_left (algebraMap R₀ A D) hz_mA)
    have hneg := m_A.neg_mem htail
    rwa [← eq_neg_of_add_eq_zero_left haeval_A] at hneg
  exact hP0_ne (hψ_deg (P.coeff 0) hP0_deg (RingHom.mem_ker.mp hP0_mem))

lemma main_from_domain {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℚ))
    (hp_inter : (p : Set (MvPolynomial (Fin n) ℚ)) ∩
      (OMA.S_mo_301500.linearSpan n : Set (MvPolynomial (Fin n) ℚ)) = {0})
    (A : Type*) [CommRing A] [IsDomain A] [Algebra ℚ A] [Algebra.FiniteType ℚ A]
    (q : MvPolynomial (Fin n) ℚ →ₐ[ℚ] A) (hq_surj : Function.Surjective q)
    (hq_ker : RingHom.ker q.toRingHom = p) :
    ∃ m : Ideal (MvPolynomial (Fin n) ℚ),
      m.IsMaximal ∧
      p ≤ m ∧
      (m : Set (MvPolynomial (Fin n) ℚ)) ∩
        (OMA.S_mo_301500.linearSpan n : Set (MvPolynomial (Fin n) ℚ)) = {0} := by
  obtain ⟨s, g, hg_inj, hg_fin⟩ := exists_finite_inj_algHom_of_fg ℚ A
  let _ : Algebra (MvPolynomial (Fin s) ℚ) A := g.toRingHom.toAlgebra
  have : IsScalarTower ℚ (MvPolynomial (Fin s) ℚ) A :=
    IsScalarTower.of_algebraMap_eq fun r => (g.commutes r).symm
  have : Module.Finite (MvPolynomial (Fin s) ℚ) A := hg_fin
  have : FaithfulSMul (MvPolynomial (Fin s) ℚ) A :=
    (faithfulSMul_iff_algebraMap_injective (MvPolynomial (Fin s) ℚ) A).mpr hg_inj
  exact main_aux (s := s) p hp_inter A q hq_surj hq_ker

theorem main_proof :
    ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℚ)),
      p.IsPrime →
      (p : Set (MvPolynomial (Fin n) ℚ)) ∩
        (OMA.S_mo_301500.linearSpan n : Set (MvPolynomial (Fin n) ℚ)) = {0} →
      ∃ m : Ideal (MvPolynomial (Fin n) ℚ),
        m.IsMaximal ∧
        p ≤ m ∧
        (m : Set (MvPolynomial (Fin n) ℚ)) ∩
          (OMA.S_mo_301500.linearSpan n : Set (MvPolynomial (Fin n) ℚ)) = {0} := by
  intro n p hp hp_inter
  let R := MvPolynomial (Fin n) ℚ
  let A := R ⧸ p
  let q : R →ₐ[ℚ] A := Ideal.Quotient.mkₐ ℚ p
  have : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr hp.ne_top
  have : IsDomain A := Ideal.Quotient.isDomain p
  have : Algebra.FiniteType ℚ A :=
    Algebra.FiniteType.of_surjective q (Ideal.Quotient.mkₐ_surjective ℚ p)
  exact main_from_domain p hp_inter A q (Ideal.Quotient.mkₐ_surjective ℚ p) Ideal.mk_ker

end OMA.P_mo_301500

theorem OMA.solution : type_of% @OMA.S_mo_301500.main := by
  intro n p hp htriv
  have hp_inter :
      (p : Set (MvPolynomial (Fin n) ℚ)) ∩
        (OMA.S_mo_301500.linearSpan n : Set (MvPolynomial (Fin n) ℚ)) = {0} := by
    apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨⟨p.zero_mem, (OMA.S_mo_301500.linearSpan n).zero_mem⟩, ?_⟩
    rintro f ⟨hfp, hfl⟩
    exact htriv f hfp hfl
  obtain ⟨m, hm_max, hpm, hm_inter⟩ := OMA.P_mo_301500.main_proof n p hp hp_inter
  refine ⟨m, hm_max, hpm, fun f hfm hfl => ?_⟩
  have hmem : f ∈ (m : Set (MvPolynomial (Fin n) ℚ)) ∩
      (OMA.S_mo_301500.linearSpan n : Set (MvPolynomial (Fin n) ℚ)) := ⟨hfm, hfl⟩
  rw [hm_inter, Set.mem_singleton_iff] at hmem
  exact hmem
