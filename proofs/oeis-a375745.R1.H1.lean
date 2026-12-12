import OMAReductions.R_oeis_a375745_R1
import Mathlib

/-!
Normalize the cyclotomic derivative matrix by the positive factor
n / rad(n). The resulting matrix divides rad(n) times the identity.
Thus each normalized Smith entry is squarefree. The cyclotomic
discriminant determines its prime valuations by counting entries.
The proof constructs a divisibility-ordered diagonal from integral
PID diagonalization using determinant-one Bézout operations.

The support classification and the estimate on the explicit factors
come from the Codex campaign's Apache-2.0 reduction PR #160910,
https://github.com/lefttosolve2/open-math-agents/pull/160910.
The root proof embeds those lemmas and independently supplies
the diagonalization.
-/

open Polynomial Finset UniqueFactorizationMonoid

namespace ScoutA375745

theorem cyclotomic_expand_radical (n : ℕ) (hn : 0 < n) :
    cyclotomic n ℤ = expand ℤ (n / radical n) (cyclotomic (radical n) ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : Squarefree n
    · rw [Nat.radical_eq_prod_primeFactors, Nat.prod_primeFactors_of_squarefree hs]
      rw [Nat.div_self hn, expand_one]
    · have h := Nat.squarefree_iff_prime_squarefree.not.mp hs
      push Not at h
      obtain ⟨r,hr,hr2⟩ := h
      obtain ⟨u,hu⟩ := hr2
      let m := r*u
      have he : n = r*m := by dsimp [m]; rw [hu]; ring
      have hm : 0 < m := by rw [he] at hn; exact Nat.pos_of_mul_pos_left hn
      have hm_lt : m < n := by rw [he]; nlinarith [hr.two_le]
      have hrm : r ∣ m := dvd_mul_right _ _
      have heq : m.primeFactors = n.primeFactors := by
        ext q
        constructor
        · intro H
          obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp H
          exact Nat.mem_primeFactors.mpr ⟨hq, he ▸ dvd_mul_of_dvd_right hd _, hn.ne'⟩
        · intro H
          obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp H
          have hmd : q ∣ r*m := he ▸ hd
          refine Nat.mem_primeFactors.mpr ⟨hq,(hq.dvd_mul.mp hmd).elim ?_ id,hm.ne'⟩
          intro h
          simpa [(Nat.prime_dvd_prime_iff_eq hq hr).mp h] using hrm
      have hrad : radical n = radical m := by
        rw [Nat.radical_eq_prod_primeFactors, Nat.radical_eq_prod_primeFactors, heq]
      have hediv : n / radical n = r * (m / radical m) := by
        rw [hrad, he, Nat.mul_div_assoc r (radical_dvd_self : radical m ∣ m)]
      calc
        cyclotomic n ℤ = expand ℤ r (cyclotomic m ℤ) := by rw [he, cyclotomic_expand_eq_cyclotomic hr hrm]; rw [Nat.mul_comm r m]
        _ = _ := by rw [ih _ hm_lt hm, expand_expand, hediv, hrad]

noncomputable def multMatrix {R : Type*} [CommRing R] (f g : R[X]) :
    Matrix (Fin f.natDegree) (Fin f.natDegree) R :=
  fun i j => ((X ^ j.val * g).modByMonic f).coeff i.val

theorem multMatrix_eq {R : Type*} [CommRing R] (f g : R[X]) (hf : f.Monic) :
    multMatrix f g =
      LinearMap.toMatrix (AdjoinRoot.powerBasis' hf).basis (AdjoinRoot.powerBasis' hf).basis
        (Algebra.lmul R (AdjoinRoot f) (AdjoinRoot.mk f g)) := by
  classical
  ext i j
  change ((X ^ j.val * g) %ₘ f).coeff i.val = _
  rw [Algebra.toMatrix_lmul' (AdjoinRoot.powerBasis' hf).basis (AdjoinRoot.mk f g) i j,
    (AdjoinRoot.powerBasis' hf).basis_eq_pow j]
  change _ =
    (AdjoinRoot.powerBasisAux' hf).repr
      (AdjoinRoot.mk f g * AdjoinRoot.root f ^ (j : ℕ)) i
  rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun, ← AdjoinRoot.mk_X,
    ← map_pow, ← map_mul, AdjoinRoot.modByMonicHom_mk, mul_comm g]

theorem multMatrix_congr {R : Type*} [CommRing R] (f g h : R[X]) (hf : f.Monic)
    (he : AdjoinRoot.mk f g = AdjoinRoot.mk f h) :
    multMatrix f g = multMatrix f h := by
  rw [multMatrix_eq f g hf, multMatrix_eq f h hf, he]

theorem multMatrix_mul {R : Type*} [CommRing R] (f g h : R[X]) (hf : f.Monic) :
    multMatrix f (g*h) = multMatrix f g * multMatrix f h := by
  classical
  rw [multMatrix_eq _ _ hf, multMatrix_eq _ _ hf, multMatrix_eq _ _ hf, map_mul,
    map_mul, LinearMap.toMatrix_mul]
  rfl
  
theorem multMatrix_C {R : Type*} [CommRing R] (f : R[X]) (hf : f.Monic) (a : R) :
    multMatrix f (C a) = a • (1 : Matrix (Fin f.natDegree) (Fin f.natDegree) R) := by
  classical
  rw [multMatrix_eq _ _ hf, AdjoinRoot.mk_C]
  change LinearMap.toMatrix _ _ (Algebra.lmul R _ (algebraMap R _ a)) = _
  have he : Algebra.lmul R (AdjoinRoot f) (algebraMap R _ a) = a • 1 := by
    ext x
    change algebraMap R (AdjoinRoot f) a * x = a • x
    rw [Algebra.smul_def]
  rw [he, map_smul, LinearMap.toMatrix_one]
  rfl

theorem root_pow_eq_one {n : ℕ} (hn : 0 < n) :
    AdjoinRoot.root (cyclotomic n ℤ) ^ n = 1 := by
  have H := (dvd_prod_of_mem (fun i => cyclotomic i ℤ) (Nat.mem_divisors_self n hn.ne'))
  rw [prod_cyclotomic_eq_X_pow_sub_one hn] at H
  rw [← sub_eq_zero, ← AdjoinRoot.mk_X, ← map_pow, ← map_one (AdjoinRoot.mk _), ← map_sub]
  exact AdjoinRoot.mk_eq_zero.mpr H

end ScoutA375745

namespace ScoutA375745

theorem normalized_derivative (n : ℕ) (hn : 0 < n) :
    ∃ D E : Matrix (Fin (cyclotomic n ℤ).natDegree) (Fin (cyclotomic n ℤ).natDegree) ℤ,
      multMatrix (cyclotomic n ℤ) (cyclotomic n ℤ).derivative = (n / radical n : ℕ) • D ∧
      D * E = ((radical n : ℕ) : ℤ) • 1 := by
  let r := radical n
  let k := n / r
  let F := cyclotomic n ℤ
  let P := cyclotomic r ℤ
  have hr : 0 < r := Nat.radical_pos n
  have hkn : k * r = n := Nat.div_mul_cancel (radical_dvd_self : radical n ∣ n)
  have hk : 0 < k := Nat.pos_of_mul_pos_right (hkn ▸ hn)
  have hfr : F = expand ℤ k P := cyclotomic_expand_radical n hn
  obtain ⟨Q,hQ⟩ : P ∣ (X : ℤ[X])^r-1 := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one hr]
    exact dvd_prod_of_mem (fun i => cyclotomic i ℤ) (Nat.mem_divisors_self r hr.ne')
  let g := X^(k-1) * expand ℤ k P.derivative
  let h := X * expand ℤ k Q
  have hmono : F.Monic := cyclotomic.monic n ℤ
  have hder : F.derivative = C (k : ℤ) * g := by
    rw [hfr, derivative_expand]
    simp [g, mul_assoc, mul_comm, mul_left_comm]
  have heD : multMatrix F F.derivative = k • multMatrix F g := by
    rw [hder, multMatrix_mul _ _ _ hmono, multMatrix_C F hmono]
    simp
  refine ⟨multMatrix F g, multMatrix F h, heD, ?_⟩
  have hDiff := congrArg Polynomial.derivative hQ
  simp only [derivative_sub, derivative_pow, derivative_X, mul_one, derivative_one, sub_zero,
    derivative_mul] at hDiff
  have hd0 : AdjoinRoot.mk F (expand ℤ k (P.derivative*Q)) =
      AdjoinRoot.mk F (expand ℤ k (C (r : ℤ) * X^(r-1))) := by
    have hh := congrArg (fun P : ℤ[X] => AdjoinRoot.mk F (expand ℤ k P)) hDiff
    have hm : AdjoinRoot.mk F (expand ℤ k P) = 0 := by
      rw [← hfr, AdjoinRoot.mk_self]
    simpa only [map_add, map_mul, hm, zero_mul, add_zero] using hh.symm
  have hg : AdjoinRoot.mk F (g*h) = AdjoinRoot.mk F (C (r : ℤ)) := by
    have hPoly : g*h = X^k * expand ℤ k (P.derivative * Q) := by
      dsimp [g,h]
      rw [map_mul, show (X : ℤ[X])^k = X^(k-1)*X by rw [← pow_succ, Nat.sub_add_cancel hk]]
      ring
    rw [hPoly, map_mul, hd0]
    have ee : expand ℤ k (C (r : ℤ) * X^(r-1)) =
        C (r : ℤ) * X^(k*(r-1)) := by
      rw [map_mul, expand_C, map_pow, expand_X, ← pow_mul, Nat.mul_comm k]
    rw [ee, ← map_mul]
    have he : k + k*(r-1) = n := by
      calc
        k + k*(r-1) = k*((r-1)+1) := by ring
        _ = n := by rw [Nat.sub_add_cancel hr, hkn]
    have ht : (X : ℤ[X])^k * (C (r : ℤ) * X^(k*(r-1))) = C (r : ℤ) * X^n := by
      rw [mul_left_comm, ← pow_add, he]
    rw [ht, map_mul, map_pow, AdjoinRoot.mk_X, root_pow_eq_one hn, mul_one]

  rw [← multMatrix_mul _ _ _ hmono, multMatrix_congr _ _ _ hmono hg, multMatrix_C _ hmono]

end ScoutA375745

namespace ScoutA375745
open Algebra IsCyclotomicExtension NumberField
open scoped NumberField nonZeroDivisors

theorem cyclotomic_det_natAbs (n : ℕ) (hn : 0 < n) :
    (multMatrix (cyclotomic n ℤ) (cyclotomic n ℤ).derivative).det.natAbs =
      n ^ n.totient / ∏ p ∈ n.primeFactors, p ^ (n.totient / (p - 1)) := by
  classical
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero (n : ℚ) := ⟨by exact_mod_cast hn.ne'⟩
  let K := CyclotomicField n ℚ
  let : IsCyclotomicExtension {n} ℚ K := CyclotomicField.isCyclotomicExtension n ℚ
  let : NumberField K := IsCyclotomicExtension.numberField {n} ℚ K
  let z := zeta n ℚ K
  have hz : IsPrimitiveRoot z n := zeta_spec n ℚ K
  let pB := hz.integralPowerBasis
  let qB := hz.powerBasis ℚ
  let F := cyclotomic n ℤ
  have hpoly : minpoly ℤ pB.gen = F := by
    rw [show pB.gen = hz.toInteger from hz.integralPowerBasis_gen]
    rw [← RingOfIntegers.minpoly_coe]
    exact (cyclotomic_eq_minpoly hz hn).symm
  have hA := minpoly.aeval ℤ pB.gen
  rw [hpoly] at hA
  let e := AdjoinRoot.equiv' F pB (by rw [hpoly, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) hA
  have hdet : (multMatrix F F.derivative).det =
      Algebra.norm ℤ (Polynomial.aeval pB.gen F.derivative) := by
    let b := (AdjoinRoot.powerBasis' (g := F) (cyclotomic.monic n ℤ)).basis
    rw [multMatrix_eq F _ (cyclotomic.monic n ℤ)]
    change (Algebra.leftMulMatrix b (AdjoinRoot.mk F F.derivative)).det = _
    rw [← Algebra.norm_eq_matrix_det]
    rw [← Algebra.norm_eq_of_algEquiv e (AdjoinRoot.mk F F.derivative)]
    congr 1
  have hB : ((NumberField.discr K : ℤ) : ℚ) = Algebra.discr ℚ qB.basis := by
    change (algebraMap ℤ ℚ) (NumberField.discr K) = _
    rw [← NumberField.discr_eq_discr K pB.basis, ← Algebra.discr_localizationLocalization ℤ ℤ⁰ K]
    have heq : pB.dim = qB.dim := by
      rw [← pB.finrank, ← qB.finrank]
      exact RingOfIntegers.rank K
    rw [← Algebra.discr_reindex _ _ (finCongr heq)]
    congr 1
    ext i
    simp only [Function.comp_apply, Module.Basis.localizationLocalization_apply,
      PowerBasis.coe_basis]
    rw [hz.integralPowerBasis_gen]
    rfl
  have hnorm : ((Algebra.norm ℤ (Polynomial.aeval pB.gen F.derivative) : ℤ) : ℚ) =
      Algebra.norm ℚ (Polynomial.aeval qB.gen (minpoly ℚ qB.gen).derivative) := by
    change (algebraMap ℤ ℚ) (Algebra.norm ℤ (Polynomial.aeval pB.gen F.derivative)) = _
    rw [← Algebra.norm_localization (Sₘ := K) ℤ ℤ⁰]
    congr 1
    rw [← Polynomial.aeval_algebraMap_apply (B := K), ← Polynomial.aeval_map_algebraMap ℚ]
    simp only [← Polynomial.derivative_map, F, Polynomial.map_cyclotomic]
    rw [hz.integralPowerBasis_gen, show qB.gen = z from hz.powerBasis_gen ℚ,
      ← cyclotomic_eq_minpoly_rat hz hn]
    rfl
  have hd := Algebra.discr_powerBasis_eq_norm (K := ℚ) (L := K) qB
  rw [← hB, ← hnorm, ← hdet] at hd
  have hdZ : NumberField.discr K =
      (-1 : ℤ) ^ (Module.finrank ℚ K * (Module.finrank ℚ K - 1) / 2) * (multMatrix F F.derivative).det := by
    exact_mod_cast hd
  have ha := congrArg Int.natAbs hdZ
  rw [IsCyclotomicExtension.Rat.discr n K] at ha
  have H : ((n : ℤ) ^ n.totient / ∏ p ∈ n.primeFactors, (p : ℤ) ^ (n.totient / (p-1))) =
      ((n ^ n.totient / ∏ p ∈ n.primeFactors, p ^ (n.totient / (p-1)) : ℕ) : ℤ) := by
    push_cast
    rfl
  push_cast at ha
  rw [H] at ha
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul, Int.natAbs_natCast] at ha
  exact ha.symm

end ScoutA375745

namespace ScoutA375745
open Matrix Module

theorem diagonal_of_det_ne_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0) :
    ∃ (a : Fin d → ℤ) (U V : Matrix (Fin d) (Fin d) ℤ),
      IsUnit U.det ∧ IsUnit V.det ∧ U * A * V = Matrix.diagonal a := by
  let T : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℤ) := Matrix.toLin' A
  have hT : Function.Injective T := A.mulVec_injective_of_det_ne_zero hA
  let b := Pi.basisFun ℤ (Fin d)
  have hr : Module.finrank ℤ (LinearMap.range T) = Module.finrank ℤ (Fin d → ℤ) :=
    LinearMap.finrank_range_of_inj hT
  obtain ⟨c,a,cR,hc⟩ := (LinearMap.range T).exists_smith_normal_form_of_rank_eq b hr
  let b' := cR.map (LinearEquiv.ofInjective T hT).symm
  have hdiag : LinearMap.toMatrix b' c T = Matrix.diagonal a := by
    ext i j
    rw [LinearMap.toMatrix_apply b' c T i j]
    have hmap : T (b' j) = (cR j : Fin d → ℤ) :=
      congrArg Subtype.val ((LinearEquiv.ofInjective T hT).apply_symm_apply (cR j))
    rw [hmap, hc j]
    rw [map_smul, Basis.repr_self]
    by_cases h : i = j
    · subst j; simp
    · simp [h]
  refine ⟨a,c.toMatrix b,b.toMatrix b',?_,?_,?_⟩
  · exact Matrix.isUnit_det_of_right_inverse (c.toMatrix_mul_toMatrix_flip b)
  · exact Matrix.isUnit_det_of_right_inverse (b.toMatrix_mul_toMatrix_flip b')
  · have h := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix
      (b := b') (b' := b) (c := c) (c' := b) T
    rw [hdiag] at h
    simpa [T,b, Matrix.toLin_eq_toLin'] using h

end ScoutA375745

namespace ScoutA375745
open Matrix Finset

/-- The Bézout operation on two positive diagonal entries replaces them by
their gcd and lcm and uses matrices of determinant one. -/
theorem pair_gcd_lcm {x y : ℕ} (hx : 0 < x) (_hy : 0 < y) :
    ∃ U V : Matrix (Fin 2) (Fin 2) ℤ, U.det = 1 ∧ V.det = 1 ∧
      U * diagonal ![(x:ℤ), (y:ℤ)] * V =
        diagonal ![(x.gcd y : ℤ), (x.lcm y : ℤ)] := by
  let g := x.gcd y
  let l := x.lcm y
  let X := x/g
  let Y := y/g
  let a := Nat.gcdA x y
  let b := Nat.gcdB x y
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have hX : X*g = x := Nat.div_mul_cancel (Nat.gcd_dvd_left x y)
  have hY : Y*g = y := Nat.div_mul_cancel (Nat.gcd_dvd_right x y)
  have hXl : X*y = l := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [Nat.gcd_mul_lcm, ← mul_assoc, mul_comm g X, hX]
  have hYl : Y*x = l := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [Nat.gcd_mul_lcm, ← mul_assoc, mul_comm g Y, hY, mul_comm y x]
  have hab : (x:ℤ)*a + (y:ℤ)*b = (g:ℤ) := (Nat.gcd_eq_gcd_ab x y).symm
  have hX' : (X:ℤ)*(g:ℤ) = x := by exact_mod_cast hX
  have hY' : (Y:ℤ)*(g:ℤ) = y := by exact_mod_cast hY
  have hXl' : (X:ℤ)*(y:ℤ) = l := by exact_mod_cast hXl
  have hYl' : (Y:ℤ)*(x:ℤ) = l := by exact_mod_cast hYl
  have hnorm : a*(X:ℤ) + b*(Y:ℤ) = 1 := by
    have hne : (g:ℤ) ≠ 0 := by exact_mod_cast hg.ne'
    apply mul_right_cancel₀ hne
    nlinarith [congrArg (a * ·) hX', congrArg (b * ·) hY']
  let U : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; -(Y:ℤ), (X:ℤ)]
  let V : Matrix (Fin 2) (Fin 2) ℤ := !![1, -b*(Y:ℤ); 1, a*(X:ℤ)]
  refine ⟨U,V, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    dsimp [U]
    nlinarith
  · rw [Matrix.det_fin_two]
    dsimp [V]
    nlinarith
  · ext i j
    fin_cases i <;> fin_cases j <;>
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_diagonal, Matrix.mul_diagonal] <;>
      simp [U,V]
    · nlinarith only [hab]
    · nlinarith only [congrArg (a*b*·) hXl', congrArg (a*b*·) hYl']
    · nlinarith only [hXl',hYl']
    · change (Y:ℤ)*(x:ℤ)*(b*(Y:ℤ))+(X:ℤ)*(y:ℤ)*(a*(X:ℤ)) = (l:ℤ)
      rw [hXl',hYl']
      nlinarith only [congrArg ((l:ℤ)*·) hnorm]

end ScoutA375745

namespace ScoutA375745
open Matrix Finset

def replacePair {ι : Type*} [DecidableEq ι] (a : ι → ℕ) (i j : ι) (x y : ℕ) : ι → ℕ :=
  Function.update (Function.update a i x) j y

theorem diag_repl_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℕ)
    (i j : ι) (hij : i ≠ j) (hx : 0 < a i) (hy : 0 < a j) :
    ∃ U V : Matrix ι ι ℤ, U.det = 1 ∧ V.det = 1 ∧
      U * diagonal (fun k => (a k : ℤ)) * V =
        diagonal (fun k => (replacePair a i j ((a i).gcd (a j)) ((a i).lcm (a j)) k : ℤ)) := by
  classical
  let r : Set ι := {x | x = i ∨ x = j}
  let u : (rᶜ : Set ι) → ℤ := fun k => a k.val
  let f : Fin 2 → r := ![⟨i,Or.inl rfl⟩, ⟨j,Or.inr rfl⟩]
  have hf : Function.Bijective f := by
    constructor
    · intro p q he
      fin_cases p <;> fin_cases q
      · rfl
      · exact (hij (congrArg Subtype.val he)).elim
      · exact (hij (congrArg Subtype.val he).symm).elim
      · rfl
    · rintro ⟨k,hk⟩
      rcases hk with rfl | rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  let e : (Fin 2 ⊕ (rᶜ : Set ι)) ≃ ι :=
    (Equiv.sumCongr (Equiv.ofBijective f hf) (Equiv.refl _)).trans (Equiv.Set.sumCompl r)
  have e₀ : e (.inl 0) = i := rfl
  have e₁ : e (.inl 1) = j := rfl
  have ee (k : (rᶜ : Set ι)) : e (.inr k) = k.val := rfl
  obtain ⟨U,V,hU,hV,hUV⟩ := pair_gcd_lcm hx hy
  let L := fromBlocks U 0 0 (1 : Matrix (rᶜ : Set ι) (rᶜ : Set ι) ℤ)
  let R := fromBlocks V 0 0 (1 : Matrix (rᶜ : Set ι) (rᶜ : Set ι) ℤ)
  let W := reindexRingEquiv ℤ e
  refine ⟨W L,W R,?_,?_,?_⟩
  · change (reindex e e L).det = _
    simp [L,hU]
  · change (reindex e e R).det = _
    simp [R,hV]
  have reindexDiag (v : ι → ℤ) :
      W (diagonal (v ∘ e)) = diagonal v := by
    change reindex e e (diagonal _) = _
    simp [reindex, submatrix_diagonal_equiv, Function.comp_def]
  have splitDiag (v : ι → ℤ) :
      W (fromBlocks (diagonal ![v i,v j]) 0 0 (diagonal (fun k : (rᶜ : Set ι) => v k.val))) =
        diagonal v := by
    rw [fromBlocks_diagonal, ← reindexDiag v]
    congr 2
    funext k
    cases k with
    | inl p =>
      fin_cases p
      · exact (congrArg v e₀).symm
      · exact (congrArg v e₁).symm
    | inr k => exact (congrArg v (ee k)).symm
  let d₀ : Matrix (Fin 2) (Fin 2) ℤ := diagonal ![(a i : ℤ), (a j : ℤ)]
  let d₁ : Matrix (rᶜ : Set ι) (rᶜ : Set ι) ℤ := diagonal u
  let t : ι → ℤ := fun k => (replacePair a i j ((a i).gcd (a j)) ((a i).lcm (a j)) k : ℤ)
  have hi : t i = ((a i).gcd (a j) : ℤ) := by simp [t,replacePair,Function.update_of_ne hij]
  have hj : t j = ((a i).lcm (a j) : ℤ) := by simp [t,replacePair]
  have hk (k : (rᶜ : Set ι)) : t k.val = u k := by
    have hn : ¬ (k.val = i ∨ k.val = j) := k.property
    simp [t,u,replacePair,Function.update_of_ne (fun h => hn (Or.inl h)),
      Function.update_of_ne (fun h => hn (Or.inr h))]
  rw [← splitDiag (fun k => (a k : ℤ)), ← map_mul, ← map_mul]
  change W (L * fromBlocks d₀ 0 0 d₁ * R) = _
  have hblocks : L * fromBlocks d₀ 0 0 d₁ * R =
      fromBlocks (U*d₀*V) 0 0 d₁ := by
    simp [L,R,fromBlocks_multiply]
  rw [hblocks]
  change W (fromBlocks (U * diagonal ![(a i : ℤ),(a j : ℤ)] * V) 0 0 d₁) = _
  rw [hUV, ← hi, ← hj]
  exact (congrArg (fun D => W (fromBlocks (diagonal ![t i,t j]) 0 0 D))
    (congrArg diagonal (funext hk)).symm).trans (splitDiag t)
end ScoutA375745

namespace ScoutA375745
open Matrix Finset

def CanDiag {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (a : Fin d → ℕ) : Prop :=
  (∀ i, 0 < a i) ∧ ∃ U V : Matrix (Fin d) (Fin d) ℤ,
    IsUnit U.det ∧ IsUnit V.det ∧ U*A*V = diagonal (fun i => (a i : ℤ))

theorem canDiag_prod {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ} {a : Fin d → ℕ}
    (h : CanDiag A a) : ∏ i, a i = A.det.natAbs := by
  obtain ⟨_,U,V,hU,hV,h⟩ := h
  have he := congrArg (fun M : Matrix (Fin d) (Fin d) ℤ => M.det.natAbs) h
  simpa [Matrix.det_mul, Matrix.det_diagonal, Int.natAbs_mul, Int.natAbs_of_isUnit hU,
    Int.natAbs_of_isUnit hV, ← Nat.cast_prod] using he.symm

def score {d : ℕ} (a : Fin d → ℕ) : ℕ := ∑ i, i.val * a i

theorem score_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ} {a : Fin d → ℕ}
    (h : CanDiag A a) : score a ≤ d * (d * A.det.natAbs) := by
  have he : d * (d * A.det.natAbs) = ∑ i : Fin d, d * A.det.natAbs := by simp
  rw [score, he]
  apply sum_le_sum
  intro i hi
  have hle : a i ≤ ∏ j, a j := by
    calc
      a i = ∏ j : Fin d, (if j=i then a j else 1) := by simp
      _ ≤ _ := Finset.prod_le_prod' (by
        intro j hj
        split_ifs
        · exact le_rfl
        · exact h.1 j)
  have hb := mul_le_mul' (show i.val ≤ d from i.isLt.le) (hle.trans_eq (canDiag_prod h))
  simpa using hb

theorem pair_score_gt {d : ℕ} (a : Fin d → ℕ) (i j : Fin d) (hij : i < j)
    (hx : 0 < a i) (hy : 0 < a j) (hnd : ¬ a i ∣ a j) :
    score a < score (replacePair a i j ((a i).gcd (a j)) ((a i).lcm (a j))) := by
  let x := a i
  let y := a j
  let g := x.gcd y
  let l := x.lcm y
  have hi : i ≠ j := ne_of_lt hij
  have hji : j ≠ i := Ne.symm hi
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have hgy : g ≤ y := Nat.le_of_dvd hy (Nat.gcd_dvd_right x y)
  have hgx : g < x := by
    refine lt_of_le_of_ne (Nat.le_of_dvd hx (Nat.gcd_dvd_left x y)) ?_
    intro he
    change ¬ x ∣ y at hnd
    exact hnd (he ▸ Nat.gcd_dvd_right x y)
  let k := x/g
  have hk : k*g = x := Nat.div_mul_cancel (Nat.gcd_dvd_left x y)
  have hkl : k*y = l := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [Nat.gcd_mul_lcm, ← mul_assoc, mul_comm g k, hk]
  have hdiff : x+y ≤ g+l := by
    have hk' : 0 < k := Nat.div_pos hgx.le hg
    have h := Nat.mul_le_mul_left (k-1) hgy
    have hk1 : k-1+1=k := Nat.sub_add_cancel hk'
    have h₀ : (k-1)*g+g = x := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, hk1, hk]
    have h₁ : (k-1)*y+y = l := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, hk1, hkl]
    omega
  have hijv : i.val < j.val := hij
  have hh : i.val*x+j.val*y < i.val*g+j.val*l := by
    let q := j.val-i.val
    have hq : 0 < q := by dsimp [q]; omega
    have hqj : i.val+q = j.val := by dsimp [q]; omega
    have h := Nat.mul_le_mul_left i.val hdiff
    have h' := mul_lt_mul_of_pos_left (show y < l by omega) hq
    have hs := Nat.add_lt_add_of_le_of_lt h h'
    rw [Nat.mul_add, Nat.mul_add] at hs
    calc
      _ = (i.val*x + i.val*y) + q*y := by rw [← hqj, Nat.add_mul]; ac_rfl
      _ < (i.val*g + i.val*l) + q*l := hs
      _ = _ := by rw [← hqj, Nat.add_mul]; ac_rfl
  let s : Finset (Fin d) := (univ.erase i).erase j
  have him : i ∈ (univ : Finset (Fin d)) := mem_univ _
  have hjm : j ∈ (univ : Finset (Fin d)).erase i := mem_erase.mpr ⟨hji, mem_univ _⟩
  have hs (f : Fin d → ℕ) : ∑ k, f k = (∑ k ∈ s, f k) + f j + f i := by
    rw [sum_erase_add _ _ hjm, sum_erase_add _ _ him]
  unfold score
  rw [hs, hs]
  have hat (k : Fin d) (hk : k ∈ s) : replacePair a i j g l k = a k := by
    have hn := mem_erase.mp hk
    have hn' := mem_erase.mp hn.2
    simp [replacePair, Function.update_of_ne hn.1, Function.update_of_ne hn'.1]
  rw [sum_congr rfl (fun k hk => congrArg (k.val * ·) (hat k hk))]
  have ha₀ : replacePair a i j g l i = g := by simp [replacePair, Function.update_of_ne hi]
  have ha₁ : replacePair a i j g l j = l := by simp [replacePair]
  change _ + _ + _ < _ + j.val * replacePair a i j g l j + i.val * replacePair a i j g l i
  rw [ha₀,ha₁]
  change _ + j.val * y + i.val * x < _ + j.val * l + i.val * g
  omega

theorem canDiag_ordered {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : ∃ a, CanDiag A a) : ∃ a, CanDiag A a ∧ ∀ i j, i ≤ j → a i ∣ a j := by
  classical
  let B := d * (d * A.det.natAbs)
  let P (k : ℕ) := ∃ a, CanDiag A a ∧ score a + k = B
  have hP : ∃ k, P k := by
    obtain ⟨a,ha⟩ := hA
    have hb : score a ≤ B := score_le ha
    exact ⟨B-score a,a,ha,by omega⟩
  obtain ⟨a,ha,he⟩ := Nat.find_spec hP
  refine ⟨a,ha,?_⟩
  intro i j hij
  by_contra hd
  have hh : i < j := lt_of_le_of_ne hij (fun h => hd (h ▸ dvd_rfl))
  let b := replacePair a i j ((a i).gcd (a j)) ((a i).lcm (a j))
  have hb : CanDiag A b := by
    obtain ⟨U,V,hU,hV,h⟩ := diag_repl_pair a i j hh.ne (ha.1 i) (ha.1 j)
    obtain ⟨L,R,hL,hR,hLR⟩ := ha.2
    refine ⟨?_,U*L,R*V,?_,?_,?_⟩
    · intro k
      by_cases hkj : k = j
      · subst k
        simpa [b,replacePair] using Nat.lcm_pos (ha.1 i) (ha.1 j)
      by_cases hki : k = i
      · subst k
        simpa [b,replacePair,Function.update_of_ne hkj] using Nat.gcd_pos_of_pos_left (a j) (ha.1 i)
      · simpa [b,replacePair,Function.update_of_ne hkj,Function.update_of_ne hki] using ha.1 k
    · simpa [Matrix.det_mul,hU] using hL
    · simpa [Matrix.det_mul,hV] using hR
    · rw [← h, ← hLR]
      simp only [Matrix.mul_assoc]
  have hgt : score a < score b := pair_score_gt a i j hh (ha.1 i) (ha.1 j) hd
  have hle : score b ≤ B := score_le hb
  have he' : P (B-score b) := ⟨b,hb,by omega⟩
  have hm := Nat.find_min' hP he'
  omega

end ScoutA375745

namespace ScoutA375745
open Matrix

theorem canDiag_of_det_ne_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0) :
    ∃ a : Fin d → ℕ, CanDiag A a := by
  obtain ⟨a,U,V,hU,hV,h⟩ := diagonal_of_det_ne_zero A hA
  have hprod : ∏ i, a i ≠ 0 := by
    have hh := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hh
    exact hh ▸ mul_ne_zero (mul_ne_zero hU.ne_zero hA) hV.ne_zero
  have hne (i : Fin d) : a i ≠ 0 := fun h => hprod (Finset.prod_eq_zero (Finset.mem_univ i) h)
  let S := diagonal (fun i => (a i).sign)
  have hs : IsUnit S.det := by
    rw [Matrix.det_diagonal]
    apply IsUnit.prod_univ_iff.mpr
    intro i
    rcases lt_or_gt_of_ne (hne i) with hn | hp
    · rw [Int.sign_eq_neg_one_of_neg hn]
      simp
    · rw [Int.sign_eq_one_of_pos hp]
      exact isUnit_one
  refine ⟨fun i => (a i).natAbs, fun i => Int.natAbs_pos.mpr (hne i), S*U,V,?_,hV,?_⟩
  · rw [Matrix.det_mul]
    exact hs.mul hU
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc U, h]
    simp_rw [S, Matrix.diagonal_mul_diagonal, Int.sign_mul_self_eq_natAbs]

theorem canDiag_dvd_scalar {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℤ} {r : ℕ}
    (he : A*B = (r:ℤ) • 1) {a : Fin d → ℕ} (h : CanDiag A a) (i : Fin d) :
    a i ∣ r := by
  obtain ⟨_,U,V,hU,hV,hUV⟩ := h
  let E := V⁻¹ * B * U⁻¹
  have hE : diagonal (fun i => (a i : ℤ)) * E = (r:ℤ) • 1 := by
    calc
      _ = (U*A*V)*(V⁻¹*B*U⁻¹) := by rw [hUV]
      _ = U*(A*B)*U⁻¹ := by
        simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hV]
      _ = _ := by
        rw [he, Matrix.mul_smul, Matrix.smul_mul, mul_one, Matrix.mul_nonsing_inv _ hU]
  have hh := congrArg (fun M : Matrix (Fin d) (Fin d) ℤ => M i i) hE
  rw [Matrix.diagonal_mul] at hh
  have hd : ((a i : ℕ) : ℤ) ∣ (r : ℤ) :=
    ⟨E i i, by simpa [Matrix.smul_apply, Matrix.one_apply] using hh.symm⟩
  exact_mod_cast hd

theorem det_ne_zero_of_scalar {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℤ} {r : ℕ}
    (hr : 0 < r) (he : A*B = (r:ℤ) • 1) : A.det ≠ 0 := by
  have hh := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hh
  intro hz
  have hne : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  exact (pow_ne_zero _ hne) (by rw [← hh, hz, zero_mul])

end ScoutA375745

namespace ScoutA375745

theorem monotone_zero_one_threshold {d c : ℕ} (f : Fin d → ℕ)
    (hm : Monotone f) (hf : ∀ i, f i ≤ 1) (hc : c ≤ d)
    (hs : ∑ i, f i = d-c) :
    ∀ i, f i = if i.val < c then 0 else 1 := by
  let Z := (univ : Finset (Fin d)).filter fun i => f i = 0
  have hz : Z.card = c := by
    have hcount : #{i : Fin d | f i = 0} + #{i : Fin d | ¬f i = 0} = d := by
      simpa using card_filter_add_card_filter_not (s := (univ : Finset (Fin d))) (fun i => f i = 0)
    have hsum : ∑ i, f i = #{i : Fin d | ¬f i = 0} := by
      have hfi (i : Fin d) : f i = if ¬f i = 0 then 1 else 0 := by
        have := hf i
        split_ifs <;> omega
      calc
        _ = ∑ i : Fin d, (if ¬ f i = 0 then 1 else 0) := sum_congr rfl (fun i _ => hfi i)
        _ = _ := by simp [sum_ite]
    rw [hs] at hsum
    dsimp [Z]
    omega
  intro i
  by_cases h0 : f i = 0
  · have hsub : (univ.filter (fun j : Fin d => j.val < i.val+1)) ⊆ Z := by
      intro j hj
      have hle : j ≤ i := by
        have := (mem_filter.mp hj).2
        omega
      have h := hm hle
      simp [Z, show f j = 0 by omega]
    have hle := card_le_card hsub
    rw [hz, Fin.card_filter_val_lt, min_eq_right (by omega : i.val+1 ≤ d)] at hle
    rw [h0, if_pos (by omega)]
  · have hsub : Z ⊆ univ.filter (fun j : Fin d => j.val < i.val) := by
      intro j hj
      have hzj := (mem_filter.mp hj).2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      by_contra! hn
      have hle : i ≤ j := hn
      have h := hm hle
      omega
    have hle := card_le_card hsub
    rw [hz, Fin.card_filter_val_lt, min_eq_right i.isLt.le] at hle
    rw [if_neg (by omega)]
    have := hf i
    omega

theorem factorization_poly_divisor {n p : ℕ}
    (hp : p ∈ n.primeFactors) :
    (∏ q ∈ n.primeFactors, q ^ (n.totient/(q-1))).factorization p =
      n.totient/(p-1) := by
  rw [Nat.factorization_prod_apply (fun q hq =>
    pow_ne_zero _ (Nat.mem_primeFactors.mp hq).1.ne_zero)]
  rw [sum_eq_single_of_mem p hp]
  · exact Nat.factorization_pow_self (Nat.mem_primeFactors.mp hp).1
  · intro q hq hne
    rw [(Nat.mem_primeFactors.mp hq).1.factorization_pow]
    simp [hne]

theorem radical_factorization_formula {n p : ℕ} (hp : p ∈ n.primeFactors) :
    (radical n).factorization p = 1 := by
  apply Nat.factorization_eq_one_of_squarefree squarefree_radical
    (Nat.mem_primeFactors.mp hp).1
  have hh : p ∈ (radical n).primeFactors := by rwa [Nat.primeFactors_radical]
  exact (Nat.mem_primeFactors.mp hh).2.1

theorem reduced_determinant_factorization (n : ℕ) (hn : 0 < n) {d : ℕ}
    (hd : d = n.totient) (D : Matrix (Fin d) (Fin d) ℤ)
    (hdet : (n / radical n) ^ d * D.det.natAbs =
      n ^ n.totient / ∏ p ∈ n.primeFactors, p ^ (n.totient / (p - 1)))
    (hD : D.det ≠ 0) (p : ℕ) (hp : p ∈ n.primeFactors) :
    D.det.natAbs.factorization p = n.totient - n.totient/(p-1) := by
  have hr := (Nat.mem_primeFactors.mp hp).1
  have hp1 : 0 < p-1 := by have := hr.two_le; omega
  have hk : 0 < n / radical n :=
    Nat.div_pos (Nat.radical_le_self_iff.mpr hn.ne') (Nat.radical_pos _)
  have hfac := congrArg (fun w : ℕ => w.factorization p) hdet
  simp only [Nat.factorization_mul (pow_ne_zero _ hk.ne') (Int.natAbs_ne_zero.mpr hD),
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul,
    Nat.factorization_div (Nat.prod_primeFactors_pow_totient_ediv_dvd hn),
    Finsupp.tsub_apply, factorization_poly_divisor hp,
    Nat.factorization_div (radical_dvd_self : radical n ∣ n), radical_factorization_formula hp] at hfac
  change d * (n.factorization p - 1) + D.det.natAbs.factorization p =
    n.totient * n.factorization p - n.totient / (p-1) at hfac
  have hf := congrArg (fun x : ℕ => x * (n.factorization p - 1)) hd
  rw [hf] at hfac
  have hpp := hr.factorization_pos_of_dvd hn.ne' (Nat.mem_primeFactors.mp hp).2.1
  have hcut : n.totient/(p-1) ≤ n.totient := Nat.div_le_self _ _
  have hh : n.totient * (n.factorization p - 1) + n.totient =
      n.totient * n.factorization p := by
    have ht : n.factorization p - 1 + 1 = n.factorization p := Nat.sub_add_cancel hpp
    conv_rhs => rw [← ht, Nat.mul_add, mul_one]
  omega

end ScoutA375745

namespace ScoutA375745
open Matrix

theorem quotient_radical_prod (n : ℕ) (hn : 0 < n) :
    n / radical n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) := by
  let k := n / radical n
  have hk : 0 < k := Nat.div_pos (Nat.radical_le_self_iff.mpr hn.ne') (Nat.radical_pos _)
  have hkd : k ∣ n := Nat.div_dvd_of_dvd (radical_dvd_self : radical n ∣ n)
  have hsub := Nat.primeFactors_mono hkd hn.ne'
  calc
    k = ∏ p ∈ k.primeFactors, p ^ (k.factorization p) :=
      Nat.prod_primeFactors_pow_factorization hk.ne'
    _ = ∏ p ∈ n.primeFactors, p ^ (k.factorization p) := prod_subset hsub (fun p hp hp' => by
      have H : ¬ p ∣ k := fun h => hp' (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,h,hk.ne'⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd H, pow_zero])
    _ = _ := by
      apply prod_congr rfl
      intro p hp
      change p ^ ((n / radical n).factorization p) = _
      rw [Nat.factorization_div (radical_dvd_self : radical n ∣ n),
        Finsupp.tsub_apply, radical_factorization_formula hp]

theorem proposed_diagonal (n : ℕ) (hn : 0 < n) :
    let f := cyclotomic n ℤ
    ∃ U V : Matrix (Fin f.natDegree) (Fin f.natDegree) ℤ,
      IsUnit U.det ∧ IsUnit V.det ∧
      U * multMatrix f f.derivative * V = diagonal (fun i : Fin f.natDegree =>
        ((∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) *
          (if i.val < n.totient / (p - 1) then 1 else p) : ℕ) : ℤ)) := by
  classical
  let F := cyclotomic n ℤ
  let d := F.natDegree
  have hd : d = n.totient := natDegree_cyclotomic _ _
  let k := n / radical n
  obtain ⟨D,E,hder,hDE⟩ := normalized_derivative n hn
  have hD : D.det ≠ 0 := det_ne_zero_of_scalar (Nat.radical_pos _) hDE
  obtain ⟨a,ha,hao⟩ := canDiag_ordered D (canDiag_of_det_ne_zero D hD)
  have had (i : Fin d) : a i ∣ radical n := canDiag_dvd_scalar hDE ha i
  have hs (i : Fin d) : Squarefree (a i) := Squarefree.squarefree_of_dvd (had i) squarefree_radical
  have hdet := cyclotomic_det_natAbs n hn
  have hdet' : k^d * D.det.natAbs =
      n ^ n.totient / ∏ p ∈ n.primeFactors, p ^ (n.totient / (p-1)) := by
    rw [hder, Matrix.det_smul_of_tower, Fintype.card_fin, nsmul_eq_mul, Int.natAbs_mul,
      Int.natAbs_natCast] at hdet
    exact hdet
  have hval (p : ℕ) (hp : p ∈ n.primeFactors) (i : Fin d) :
      (a i).factorization p = if i.val < n.totient/(p-1) then 0 else 1 := by
    have hm : Monotone (fun i => (a i).factorization p) := by
      intro i j hij
      exact (Nat.factorization_le_iff_dvd (ha.1 i).ne' (ha.1 j).ne').mpr (hao i j hij) p
    have hp' : ∑ i, (a i).factorization p = d - n.totient/(p-1) := by
      have hh := reduced_determinant_factorization n hn hd D hdet' hD p hp
      rw [← canDiag_prod ha, Nat.factorization_prod_apply (fun i _ => (ha.1 i).ne')] at hh
      rw [hd]
      exact hh
    exact monotone_zero_one_threshold _ hm (fun i => (hs i).natFactorization_le_one p)
      (by change _ ≤ d; rw [hd]; exact Nat.div_le_self _ _) hp' i
  have haProd (i : Fin d) :
      a i = ∏ p ∈ n.primeFactors, (if i.val < n.totient/(p-1) then 1 else p) := by
    have sub : (a i).primeFactors ⊆ n.primeFactors := by
      exact Nat.primeFactors_mono ((had i).trans radical_dvd_self) hn.ne'
    calc
      a i = ∏ p ∈ (a i).primeFactors, p ^ (a i).factorization p :=
        Nat.prod_primeFactors_pow_factorization (ha.1 i).ne'
      _ = ∏ p ∈ n.primeFactors, p ^ (a i).factorization p := prod_subset sub (fun p hp hp' => by
        have H : ¬ p ∣ a i := fun h => hp' (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,h,(ha.1 i).ne'⟩)
        rw [Nat.factorization_eq_zero_of_not_dvd H, pow_zero])
      _ = _ := by
        apply prod_congr rfl
        intro p hp
        rw [hval p hp i]
        split <;> simp
  have hentry (i : Fin d) :
      k * a i = ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) *
        (if i.val < n.totient/(p-1) then 1 else p) := by
    rw [show k = _ from quotient_radical_prod n hn, haProd, ← prod_mul_distrib]
  obtain ⟨_,U,V,hU,hV,hA⟩ := ha
  refine ⟨U,V,hU,hV,?_⟩
  rw [hder, Matrix.mul_smul, Matrix.smul_mul, hA]
  ext i j
  by_cases h : i = j
  · subst j
    simpa only [Matrix.smul_apply, Matrix.diagonal_apply_eq, nsmul_eq_mul, Nat.cast_mul, k] using
      congrArg (fun m : ℕ => (m : ℤ)) (hentry i)
  · simp [Matrix.smul_apply, h]

end ScoutA375745
open Polynomial Finset

namespace ScoutA375745

open OMA.S_oeis_a375745

private noncomputable def residueRepresentative {K : Type*} [Field K] (p : ℕ) (b : K) (F : K[X]) : K[X] :=
  ∑ j ∈ F.support, monomial (j % p) (F.coeff j * b ^ (j / p))

private noncomputable def component (n p : ℕ) (i : Fin n.totient) : ℝ :=
  (if i.val < n.totient / (p - 1) then 1 else (p : ℝ)) / (p - 1 : ℕ)

/-- The explicit proposed Smith factors, indexed in increasing order.
For each prime divisor p, the smaller p-power occurs in the first φ(n)/(p-1) entries. -/
private def candidate (n : ℕ) (i : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) *
    (if i < n.totient / (p - 1) then 1 else p)

end ScoutA375745

theorem OMA.solution : OMA.R_oeis_a375745_R1.H1 := by
  intro n hn hsq
  obtain ⟨U, V, hU, hV, hUV⟩ := ScoutA375745.proposed_diagonal n (by omega)
  exact ⟨U, V, hU, hV, hUV⟩
