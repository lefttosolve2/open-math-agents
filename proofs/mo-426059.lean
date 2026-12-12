import OMAStatements.S_mo_426059
import Mathlib

open OMA.S_mo_426059

namespace OMA.P_mo_426059
open Finset
variable {K : IDomain}

instance (K : IDomain) : CommRing K.carrier :=
  letI : Add K.carrier := ⟨K.add⟩
  letI : Mul K.carrier := ⟨K.mul⟩
  letI : Neg K.carrier := ⟨K.neg⟩
  letI : Zero K.carrier := ⟨K.zero⟩
  letI : One K.carrier := ⟨K.one⟩
  CommRing.ofMinimalAxioms K.add_assoc K.zero_add K.add_left_neg K.mul_assoc
    K.mul_comm K.one_mul K.left_distrib

instance (K : IDomain) : Nontrivial K.carrier := ⟨⟨K.one, K.zero, K.one_ne_zero⟩⟩
@[simp] theorem zStd : K.zero = (0 : K.carrier) := rfl
@[simp] theorem oStd : K.one = (1 : K.carrier) := rfl
@[simp] theorem aStd (a b : K.carrier) : K.add a b = a + b := rfl
@[simp] theorem mStd (a b : K.carrier) : K.mul a b = a * b := rfl
@[simp] theorem nStd (a : K.carrier) : K.neg a = -a := rfl

theorem trunc (K : IDomain) (n m : Nat) :
    (∃ φ : TruncAlgHom K n m, Function.Surjective φ.toFun) ↔ m ≤ n := by
  constructor
  · rintro ⟨φ, h⟩
    exact le_of_fin_surjective K.carrier
      { toFun := φ.toFun, map_add' := φ.map_add, map_smul' := φ.map_smul } h
  · intro h
    refine ⟨{ toFun := fun p i => p (Fin.castLE h i)
              map_one := rfl, map_add := fun _ _ => rfl
              map_mul := fun _ _ => rfl, map_smul := fun _ _ => rfl }, ?_⟩
    intro y
    refine ⟨fun i => if hi : i.val < m then y ⟨i.val, hi⟩ else K.zero, ?_⟩
    funext i
    exact dif_pos i.isLt

theorem sum_eq (n : Nat) (f : Fin n → K.carrier) : domSumFin K n f = ∑ i, f i := by
  induction n with
  | zero => simp [domSumFin]
  | succ n ih => rw [Fin.sum_univ_castSucc, domSumFin, aStd, ih]; rfl

theorem contact {n k : Nat} {f g : CurveGermMap K n k}
    (h : ContactEquiv K f g) (d : Nat) : HasCurveOfOrderGe K f d ↔ HasCurveOfOrderGe K g d := by
  obtain ⟨φ, ψ, _, hr, hm⟩ := h
  have H (a : Fin k → PS1 K) (b : Fin k → PS1 K) (w : Fin k → Fin k → PS1 K)
      (he : ∀ j, b j = fun r => domSumFin K k (fun i => psMul K (w j i) (a i) r))
      (ha : ∀ i, HasOrderGe K (a i) d) (j : Fin k) : HasOrderGe K (b j) d := by
    intro r hd
    rw [he]
    change domSumFin K k (fun i => psMul K (w j i) (a i) r) = K.zero
    rw [sum_eq k (fun i => psMul K (w j i) (a i) r), zStd]
    apply Finset.sum_eq_zero
    intro i _
    change domSumFin K (r + 1) (fun l => K.mul (w j i l.val) (a i (r - l.val))) = 0
    rw [sum_eq (r + 1) (fun l => K.mul (w j i l.val) (a i (r - l.val)))]
    apply Finset.sum_eq_zero
    intro l _
    simp [ha i (r - l.val) (lt_of_le_of_lt (Nat.sub_le ..) hd)]
  constructor
  · rintro ⟨γ, hγ⟩
    obtain ⟨⟨A, hA⟩, _⟩ := hm γ
    exact ⟨φ γ, H _ _ A hA hγ⟩
  · rintro ⟨γ, hγ⟩
    obtain ⟨_, ⟨B, hB⟩⟩ := hm (ψ γ)
    have hγ' : GermOrderGeAlong K g (φ (ψ γ)) d := by rwa [hr γ]
    exact ⟨ψ γ, H _ _ B hB hγ'⟩

theorem fOrder (K : IDomain) :
    (∃ γ : RegCurve K 2, γ.val = curveT2T K ∧ GermOrderGeAlong K (exampleF K) γ 3 ∧
      exampleF K γ.val 1 3 = K.one) ∧ ¬ HasCurveOfOrderGe K (exampleF K) 4 := by
  constructor
  · have h0 : curveT2T K (0 : Fin 2) = fun r => if r = 2 then K.one else K.zero := rfl
    have h1 : curveT2T K (1 : Fin 2) = fun r => if r = 1 then K.one else K.zero := rfl
    refine ⟨⟨curveT2T K, ?_, ⟨1, K.one_ne_zero⟩⟩, rfl, ?_, ?_⟩
    · intro i
      fin_cases i <;> rfl
    · intro j r hr
      fin_cases j <;> interval_cases r <;>
        simp [exampleF, h0, h1, psAdd, psNeg, psMul, domSumFin]
    · simp [exampleF, h0, h1, psMul, domSumFin]
  · rintro ⟨⟨γ, hz, j, hj⟩, h⟩
    let x := γ 0
    let y := γ 1
    have hx : x 0 = 0 := hz 0
    have hy : y 0 = 0 := hz 1
    have h1 := h 0 1 (by decide)
    have h2 := h 0 2 (by decide)
    have h3 := h 1 3 (by decide)
    change psAdd K x (psNeg K (psMul K y y)) 1 = K.zero at h1
    change psAdd K x (psNeg K (psMul K y y)) 2 = K.zero at h2
    change psMul K x y 3 = K.zero at h3
    have hx1 : x 1 = 0 := by simpa [psAdd, psNeg, psMul, domSumFin, hy] using h1
    have hx2 : x 2 = y 1 * y 1 := by
      apply sub_eq_zero.mp
      simpa [sub_eq_add_neg, psAdd, psNeg, psMul, domSumFin, hy] using h2
    have hp : (y 1 * y 1) * y 1 = K.zero := by
      simpa [psMul, domSumFin, hx, hy, hx1, hx2] using h3
    have hy1 : y 1 = K.zero := (K.mul_eq_zero _ _ hp).elim
      (fun h => (K.mul_eq_zero _ _ h).elim id id) id
    apply hj
    fin_cases j
    · exact hx1
    · exact hy1

def series (p : PS1 K) : PowerSeries K.carrier := PowerSeries.mk (fun r => p r)

@[simp] theorem seriesCoeff (p : PS1 K) (r : Nat) :
    PowerSeries.coeff r (series p) = p r := PowerSeries.coeff_mk r _

theorem seriesMul (p q : PS1 K) : series (psMul K p q) = series p * series q := by
  ext r
  simp only [PowerSeries.coeff_mul, seriesCoeff, psMul, sum_eq, mStd]
  unfold PS1 at p q
  rw [Fin.sum_univ_eq_sum_range (fun i => p i * q (r - i)),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p i * q j)]

@[simp] theorem seriesAdd (p q : PS1 K) : series (psAdd K p q) = series p + series q := by
  ext r
  rw [map_add, seriesCoeff, seriesCoeff, seriesCoeff]
  rfl

@[simp] theorem seriesNeg (p : PS1 K) : series (psNeg K p) = -series p := by
  ext r
  rw [map_neg, seriesCoeff, seriesCoeff]
  rfl

def shear (b : Bool) (γ : RegCurve K 2) : RegCurve K 2 := by
  let p := psMul K (γ.val 1) (γ.val 1)
  let q := if b then p else psNeg K p
  have h0 : q 0 = K.zero := by cases b <;> simp [q, p, psNeg, psMul, domSumFin, γ.property.1]
  have h1 : q 1 = K.zero := by cases b <;> simp [q, p, psNeg, psMul, domSumFin, γ.property.1]
  refine ⟨fun i => if i = 0 then psAdd K (γ.val i) q else γ.val i, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0 <;> simp [hi, psAdd, h0, γ.property.1]
  · obtain ⟨i, hi⟩ := γ.property.2
    refine ⟨i, ?_⟩
    by_cases he : i = 0 <;> simpa [he, psAdd, h1] using hi

theorem shear_inv (b : Bool) (γ : RegCurve K 2) : shear (!b) (shear b γ) = γ := by
  apply Subtype.ext
  funext i r
  fin_cases i <;> cases b <;> simp [shear, psAdd, psNeg, add_assoc]

theorem matrix_id (p : Fin 2 → PS1 K) (j : Fin 2) :
    p j = fun r => domSumFin K 2 (fun i =>
      psMul K (if j = i then (fun t => if t = 0 then K.one else K.zero) else fun _ => K.zero) (p i) r) := by
  let e : PS1 K := fun t => if t = 0 then K.one else K.zero
  let z : PS1 K := fun _ => K.zero
  have hone (a : PS1 K) (r : Nat) : psMul K e a r = a r := by
    rw [psMul, sum_eq, Finset.sum_eq_single (0 : Fin (r + 1))]
    · simp [e]
    · intro i _ hi
      have hv : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [e, hv]
    · simp
  have hzero (a : PS1 K) (r : Nat) : psMul K z a r = K.zero := by
    simp [psMul, sum_eq, z]
  funext r
  change p j r = domSumFin K 2 (fun i => psMul K (if j = i then e else z) (p i) r)
  rw [sum_eq, Fin.sum_univ_two]
  fin_cases j <;> simp [hone, hzero]

theorem contactFG (K : IDomain) : ContactEquiv K (exampleF K) (whitneyG K) := by
  refine ⟨shear false, shear true, shear_inv false, shear_inv true, fun γ => ?_⟩
  have he (j : Fin 2) : whitneyG K (shear false γ).val j = exampleF K γ.val j := by
    suffices series (whitneyG K (shear false γ).val j) =
        series (exampleF K γ.val j) by
      funext r
      exact (seriesCoeff _ r).symm.trans
        ((congrArg (PowerSeries.coeff r) this).trans (seriesCoeff _ r))
    fin_cases j
    · rfl
    · simp [whitneyG, exampleF, shear, seriesMul]
      ring
  constructor
  · exact ⟨_, fun j => (he j).trans (matrix_id _ j)⟩
  · exact ⟨_, fun j => (he j).symm.trans (matrix_id _ j)⟩

theorem fold (K : IDomain) (h : K.add K.one (K.add K.one K.one) ≠ K.zero) :
    ∃ η : RegCurve K 2, η.val = foldCurveEta K ∧ GermOrderGeAlong K (whitneyG K) η 2 ∧
      ¬ GermOrderGeAlong K (whitneyG K) η 3 := by
  refine ⟨⟨foldCurveEta K, ?_, ⟨1, K.one_ne_zero⟩⟩, rfl, ?_, ?_⟩
  · intro i
    fin_cases i <;> rfl
  · have h0 : foldCurveEta K (0 : Fin 2) =
        fun r => if r = 2 then K.neg (K.add K.one (K.add K.one K.one)) else K.zero := rfl
    have h1 : foldCurveEta K (1 : Fin 2) = fun r => if r = 1 then K.one else K.zero := rfl
    intro j r hr
    fin_cases j <;> interval_cases r <;> simp [whitneyG, h0, h1, psAdd, psMul, domSumFin]
  · intro H
    exact h (neg_eq_zero.mp (H 0 2 (by decide)))

end OMA.P_mo_426059
open OMA.P_mo_426059

theorem OMA.solution : type_of% @OMA.S_mo_426059.main := by
  refine ⟨fun K d m => trunc K (d + 1) m, fun _ _ _ _ _ h d => contact h d,
    fOrder, contactFG, fold, ?_⟩
  have e := contactFG intDomain
  obtain ⟨⟨γ, _, hγ, _⟩, h4⟩ := fOrder intDomain
  exact ⟨(contact e 3).mp ⟨γ, hγ⟩, fun h => h4 ((contact e 4).mpr h),
    fold intDomain (by change (3 : Int) ≠ 0; decide)⟩
