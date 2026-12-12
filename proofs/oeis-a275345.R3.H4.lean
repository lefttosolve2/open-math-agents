import OMAReductions.R_oeis_a275345_R3
import Mathlib

/-!
# Comparison and bounded classification of Granvik's spectral radii

The strict divisor-chain polynomial determines the Perron radius. Its positive
weighted sum representation compares signatures, and its integer evaluations
at rational thresholds certify isolating intervals. A prime power minimizes the
radius at fixed total exponent. The number of divisors gives a second bound.
Together these leave 2598 candidate signatures up to radius ten, with arbitrary
matrix sizes. Every interval and exclusion in the table is checked in Lean.

For two families extended by fresh primes, equality at every fifth stage
forces equality of all original factorization counts. The rates `j^5/4^(j+1)`
are distinct and have their unique maximum at four. Normalizing at the largest
rate where the counts differ and applying dominated convergence proves rigidity.
PR #174559 proposed this separate extension test.

The original OEIS A275345 conjecture is due to Mats Granvik. The registered
statement was supplied by @rgoldman73-dev.
-/

namespace DivisorSpectrum
open ArithmeticFunction Polynomial
open scoped zeta

/-- Ordered factorizations with `k+1` slots, expressed in prime exponents. -/
def count (s : Multiset ℕ) (k : ℕ) : ℕ :=
  (s.map (fun e => (e+k).choose k)).prod

theorem zeta_power_prime {p : ℕ} (hp : p.Prime) (k e : ℕ) :
    (ζ ^ (k+1)) (p^e) = (e+k).choose k := by
  induction k generalizing e with
  | zero => simp [zeta_apply_ne (pow_ne_zero _ hp.ne_zero)]
  | succ k ih =>
    rw [pow_succ _ (k+1), mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    simpa [ih, Nat.add_assoc] using Nat.sum_range_add_choose e k

def sig (n : ℕ) : Multiset ℕ := n.primeFactors.val.map n.factorization

theorem zeta_power (n : ℕ) (hn : n ≠ 0) (k : ℕ) : (ζ^(k+1)) n = count (sig n) k := by
  rw [(isMultiplicative_zeta.pow (k := k+1)).multiplicative_factorization _ hn]
  unfold count sig
  rw [Multiset.map_map]
  exact Finset.prod_congr n.support_factorization (fun _ h => zeta_power_prime (Nat.prime_of_mem_primeFactors h) _ _)

private theorem ratio (s : Multiset ℕ) (k : ℕ) :
    count s (k+1) * (k+1)^s.card = count s k * (s.map (fun e => e+(k+1))).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [count]
  | cons e s ih =>
    have he := Nat.add_one_mul_choose_eq (e+k) k
    simp only [count, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ,
      ← Nat.add_assoc] at *
    calc
      _ = ((e+k+1).choose (k+1) * (k+1)) * (count s (k+1) * (k+1)^s.card) := by unfold count; ac_rfl
      _ = ((e+k+1) * (e+k).choose k) * (count s k * (s.map (fun e => e+k+1)).prod) := by rw [← he]; exact congrArg _ ih
      _ = _ := by unfold count; ac_rfl

theorem count_pos (s : Multiset ℕ) (k : ℕ) : 0 < count s k := by
  induction s using Multiset.induction_on with
  | empty => simp [count]
  | cons e s ih => simpa only [count,Multiset.map_cons,Multiset.prod_cons] using Nat.mul_pos (Nat.choose_pos (Nat.le_add_left k e)) ih

private noncomputable def spectrumPoly (s : Multiset ℕ) : ℤ[X] :=
  ((s.map (fun e : ℕ => -(e:ℤ))).map (fun a => (X : ℤ[X]) - C a)).prod

private theorem eval_spec (s : Multiset ℕ) (k : ℕ) :
    (spectrumPoly s).eval (k:ℤ) = ((s.map (fun e => e+k)).prod : ℕ) := by
  induction s using Multiset.induction_on with
  | empty => simp [spectrumPoly]
  | cons e s ih =>
    simp only [spectrumPoly, Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X, eval_C, Nat.cast_mul, Nat.cast_add, sub_neg_eq_add] at *
    rw [ih, add_comm (k:ℤ) e]

private theorem decode_card {s t : Multiset ℕ} (hcard : s.card = t.card)
    (h : ∀ k, count s k = count t k) : s = t := by
  have heval (k : ℕ) : (spectrumPoly s).eval ((k+1:ℕ):ℤ) = (spectrumPoly t).eval ((k+1:ℕ):ℤ) := by
    rw [eval_spec,eval_spec]
    have eq := (ratio s k).symm.trans (by rw [h (k+1),hcard,ratio t])
    rw [h k] at eq
    exact_mod_cast Nat.eq_of_mul_eq_mul_left (count_pos t k) eq
  have eqpoly := (spectrumPoly s).eq_of_infinite_eval_eq (spectrumPoly t)
    ((Set.infinite_range_of_injective (f := fun k : ℕ => ((k+1:ℕ):ℤ)) (by intro a b hab; dsimp at hab; omega)).mono
      (by rintro _ ⟨k,rfl⟩; exact heval k))
  have hr := congrArg Polynomial.roots eqpoly
  change (spectrumPoly s).roots = (spectrumPoly t).roots at hr
  unfold spectrumPoly at hr
  rw [Polynomial.roots_multiset_prod_X_sub_C,Polynomial.roots_multiset_prod_X_sub_C] at hr
  exact Multiset.map_injective (f := fun e : ℕ => -(e:ℤ)) (by intro a b h; dsimp at h; omega) hr

private theorem count_pad (s : Multiset ℕ) (a k : ℕ) :
    count (s + Multiset.replicate a 0) k = count s k := by simp [count]

theorem decode {s t : Multiset ℕ} (hs : 0 ∉ s) (ht : 0 ∉ t)
    (h : ∀ k, count s k = count t k) : s = t := by
  have hp := decode_card (s := s + Multiset.replicate t.card 0) (t := t + Multiset.replicate s.card 0)
    (by simp [Nat.add_comm]) (fun k => by simpa [count_pad] using h k)
  ext e
  by_cases he : e = 0
  · subst e; simp [hs,ht]
  · simpa [Multiset.count_replicate,Ne.symm he] using congrArg (Multiset.count e) hp

theorem zeta_powers_identify (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    (∀ k : ℕ, (ζ^(k+1)) m = (ζ^(k+1)) n) ↔ sig m = sig n := by
  have hz (u : ℕ) : 0 ∉ sig u := by
    simp only [sig,Multiset.mem_map,Finset.mem_val,not_exists,not_and]
    exact fun p hp => Finsupp.mem_support_iff.mp (Nat.support_factorization u ▸ hp)
  simp only [zeta_power _ hm,zeta_power _ hn]
  exact ⟨decode (hz m) (hz n),fun h _ => by rw [h]⟩

end DivisorSpectrum


namespace DivisorSpectrum
open ArithmeticFunction Matrix
open scoped zeta PowerSeries
noncomputable section
abbrev S := PowerSeries ℂ
private abbrev t : S := PowerSeries.X
private abbrev U : S := 1-t

/-- The modified divisibility matrix, with one-based divisibility labels. -/
def granvik (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := fun i j =>
  if j.val + 1 = n then (if i.val = 0 then 1 else 0)
  else if j.val + 1 ∣ i.val + 1 then 1 else 0

private def base (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) S := fun i j =>
  (if i = j then 1 else 0) - (if j.val+1 ∣ i.val+1 then t else 0)

def series (n : ℕ) : S := PowerSeries.mk (fun k => ((ζ^k) n : ℕ))

private theorem weight_sum {n : ℕ} (i : Fin (n+1)) (k : ℕ) :
    ∑ j : Fin (n+1), (if j.val+1 ∣ i.val+1 then (ζ^k) (j.val+1) else 0) = (ζ^(k+1)) (i.val+1) := by
  rw [pow_succ, mul_zeta_apply, ← Finset.sum_filter]
  apply Finset.sum_bij (fun (j : Fin (n+1)) _ => j.val+1)
  · intro j hj; simpa using hj
  · intro a _ b _ hab; apply Fin.ext; omega
  · intro a ha
    obtain ⟨hd,hpos⟩ := Nat.mem_divisors.mp ha
    have ha' := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos _)
    have hb := Nat.le_of_dvd (Nat.succ_pos _) hd
    refine ⟨⟨a-1,by omega⟩,?_,by dsimp; omega⟩
    simp [Nat.sub_add_cancel ha',hd]
  · intro _ _; rfl

private def atom {n : ℕ} (j i : Fin (n+1)) : S := if i=j then 1 else 0

private theorem weight_rec {n : ℕ} (i : Fin (n+1)) :
    series (i.val+1) - t * ∑ j : Fin (n+1), (if j.val+1 ∣ i.val+1 then series (j.val+1) else 0) = atom 0 i := by
  ext k
  cases k with
  | zero =>
    simp only [map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      PowerSeries.constantCoeff_X,zero_mul,sub_zero]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, series,PowerSeries.coeff_mk]
    by_cases h : i=0
    · subst i; simp [atom]
    · have h' : i.val ≠ 0 := fun hv => h (Fin.ext hv)
      simp [atom, h, h']
  | succ k =>
    simp only [map_sub, PowerSeries.coeff_succ_X_mul, map_sum, series,PowerSeries.coeff_mk,apply_ite,_root_.map_zero]
    have eq := congrArg (Nat.cast : ℕ → ℂ) (weight_sum i k)
    push_cast at eq
    rw [eq,sub_self]; by_cases h : i=0 <;> simp [atom,h,PowerSeries.coeff_one]

private theorem solve_base {n : ℕ} :
    base n *ᵥ (fun i => series (i.val+1)) = atom 0 := by
  funext i
  simp only [mulVec, dotProduct,base,sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [← weight_rec i, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _; split_ifs <;> simp

private theorem last_col {n : ℕ} : base n *ᵥ atom (Fin.last n) = U • atom (Fin.last n) := by
  funext i
  simp only [mulVec, dotProduct,atom,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    Pi.smul_apply,smul_eq_mul,base]
  by_cases h : i = Fin.last n
  · subst i; simp
  · have hd : ¬ (Fin.last n).val+1 ∣ i.val+1 := by
      intro hd
      have := Nat.le_of_dvd (Nat.succ_pos _) hd
      apply h; apply Fin.ext; simp at *; omega
    change ¬ n+1 ∣ i.val+1 at hd
    simp [h,hd]

private theorem base_det (n : ℕ) : (base n).det = U^(n+1) := by
  have low : (base n).IsLowerTriangular := by
    intro i j h
    have hne : i ≠ j := ne_of_lt h
    have hd : ¬ j.val+1 ∣ i.val+1 := by intro hf; have := Nat.le_of_dvd (Nat.succ_pos _) hf; change i.val < j.val at h; omega
    simp [base,hne,hd]
  rw [det_of_isLowerTriangular _ low]; simp [base]

private def pencil (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) S :=
  (base n).updateCol (Fin.last n) (fun i => atom (Fin.last n) i - t * atom 0 i)

private theorem poly_det (n : ℕ) : ((granvik (n+1)).charpolyRev : S) = (pencil n).det := by
  change Polynomial.coeToPowerSeries.ringHom ((granvik (n+1)).charpolyRev) = _
  rw [Matrix.charpolyRev,RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_X,
    Matrix.one_apply,Polynomial.coe_C]
  by_cases hj : j=Fin.last n
  · subst j
    have hz : i = 0 ↔ i.val = 0 := ⟨fun h => h ▸ rfl,fun h => Fin.ext h⟩
    by_cases h : i=Fin.last n <;> by_cases he : i.val=0 <;> simp [pencil,granvik,atom,h,he,hz]
  · have hv : j.val ≠ n := fun h => hj (Fin.ext h)
    by_cases he : i=j <;> by_cases hd : j.val+1 ∣ i.val+1 <;> simp [pencil,Matrix.updateCol_ne hj,base,granvik,hv,he,hd]

/-- A rank-one column update expresses the normalized determinant through ordered factorizations. -/
theorem det_identity (n : ℕ) : U * ((granvik (n+1)).charpolyRev : S) =
    (1 - t * U * series (n+1)) * U^(n+1) := by
  let j := Fin.last n
  let v : Fin (n+1) → S := atom j - (t*U) • (fun i => series (i.val+1))
  have hv : base n *ᵥ v = U • (fun i => atom j i - t * atom 0 i) := by
    rw [show v = _ from rfl, mulVec_sub, mulVec_smul,solve_base,last_col]
    funext i; simp [Pi.smul_apply, smul_eq_mul]; ring
  have hdet := det_updateCol_sum (base n) j v
  have cols : (fun k => ∑ i, v i • base n k i) = base n *ᵥ v := by
    funext k; simp only [mulVec,dotProduct,smul_eq_mul]; apply Finset.sum_congr rfl; intro i _; exact mul_comm _ _
  rw [cols,hv,det_updateCol_smul,base_det] at hdet
  rw [poly_det]; simpa [v,j,atom,smul_eq_mul,pencil] using hdet

end
end DivisorSpectrum

namespace DivisorSpectrum
open Matrix Polynomial ArithmeticFunction
open scoped PowerSeries zeta
noncomputable section

/-- Equality of characteristic polynomials after adjoining enough eigenvalues 1
    to bring both polynomials to the same degree. -/
def sameSpectrum (m n : ℕ) : Prop :=
  (granvik m).charpoly * (X-1)^n = (granvik n).charpoly * (X-1)^m

private theorem polynomial_reverse (n : ℕ) : ((X-1 : ℂ[X])^n).reverse = (1-X)^n := by
  have h : (X-1 : ℂ[X]).reverse = 1-X := by
    have hd : (X-1 : ℂ[X]).natDegree=1 := by simpa using natDegree_X_sub_C (1:ℂ)
    rw [Polynomial.reverse, hd, reflect_sub]; simp
  induction n with
  | zero => simp [Polynomial.reverse]
  | succ n ih => rw [pow_succ,pow_succ (1-X),reverse_mul_of_domain,ih,h]

private theorem reverse_test (m n : ℕ) : sameSpectrum m n ↔
    ((granvik m).charpolyRev : S) * U^n = ((granvik n).charpolyRev : S) * U^m := by
  let p := (granvik m).charpoly * (X-1)^n
  let q := (granvik n).charpoly * (X-1)^m
  have degree (a b : ℕ) : ((granvik a).charpoly * (X-1)^b).natDegree = a+b := by
    have hnz : (X-1 : ℂ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1:ℂ)
    have hd : (X-1 : ℂ[X]).natDegree=1 := by simpa using natDegree_X_sub_C (1:ℂ)
    rw [natDegree_mul (charpoly_monic _).ne_zero (pow_ne_zero _ hnz),charpoly_natDegree_eq_dim,natDegree_pow,hd]; simp
  have hr : sameSpectrum m n ↔ p.reverse = q.reverse := by
    constructor
    · exact congrArg Polynomial.reverse
    · intro h
      unfold Polynomial.reverse at h
      change p = q
      have hd : p.natDegree=q.natDegree := (degree m n).trans ((Nat.add_comm _ _).trans (degree n m).symm)
      rw [hd] at h
      simpa using congrArg (Polynomial.reflect q.natDegree) h
  rw [hr, ← Polynomial.coe_inj (R:=ℂ)]
  simp [p,q,reverse_mul_of_domain,polynomial_reverse,Matrix.reverse_charpoly,Polynomial.coe_sub,
    Polynomial.coe_pow,Polynomial.coe_mul]

private theorem series_test (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    sameSpectrum m n ↔ series m = series n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [reverse_test]
  have hu : U ≠ 0 := by
    intro h; have h' := congrArg (PowerSeries.constantCoeff (R:=ℂ)) h; simp at h'
  have hx : (t:S) ≠ 0 := PowerSeries.X_ne_zero
  have fac : U * (((granvik (m+1)).charpolyRev:S)*U^(n+1)) =
      (1-t*U*series (m+1))*(U^(m+1)*U^(n+1)) := by rw [← mul_assoc,det_identity]; ring
  have gac : U * (((granvik (n+1)).charpolyRev:S)*U^(m+1)) =
      (1-t*U*series (n+1))*(U^(m+1)*U^(n+1)) := by rw [← mul_assoc,det_identity]; ring
  have hnz := mul_ne_zero (pow_ne_zero (m+1) hu) (pow_ne_zero (n+1) hu)
  rw [← mul_right_inj' hu,fac,gac,mul_left_inj' hnz,sub_right_inj,mul_right_inj' (mul_ne_zero hx hu)]

private theorem series_eq_iff (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) : series m = series n ↔ sig m = sig n := by
  constructor
  · intro h; apply (zeta_powers_identify m n hm hn).mp
    intro k; have hc := congrArg (PowerSeries.coeff (k+1)) h
    simp only [series,PowerSeries.coeff_mk] at hc; exact_mod_cast hc
  · intro h
    have empty (a : ℕ) (ha : a ≠ 0) : sig a = 0 ↔ a=1 := by simp [sig,ha]
    have he : m=1 ↔ n=1 := by rw [← empty m hm,← empty n hn,h]
    ext k; simp only [series,PowerSeries.coeff_mk]; cases k with
    | zero => simp [ArithmeticFunction.one_apply,he]
    | succ k => rw [(zeta_powers_identify m n hm hn).mpr h k]

/-- The non-unit eigenvalues, counted with their algebraic multiplicities,
    determine and are determined by the multiset of prime exponents. -/
theorem spectrum_identifies_signature (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    sameSpectrum m n ↔ sig m = sig n := (series_test m n hm hn).trans (series_eq_iff m n hm.ne' hn.ne')

end
end DivisorSpectrum

namespace DivisorSpectrum
open Matrix Polynomial
open scoped NNReal ENNReal
noncomputable section

private theorem root_one {n : ℕ} (hn : 3 ≤ n) : (1:ℂ) ∈ spectrum ℂ (granvik n) := by
  rw [mem_spectrum_iff_isRoot_charpoly,Polynomial.IsRoot,eval_charpoly]
  let j : Fin n := ⟨n-2,by omega⟩
  apply det_eq_zero_of_column_eq_zero j
  intro i
  have jlast : j.val+1 ≠ n := by dsimp [j]; omega
  have hd : (j.val+1 ∣ i.val+1) ↔ i=j := by
    constructor
    · intro hd
      have bound := Nat.le_of_dvd (Nat.succ_pos _) hd
      have h := i.isLt
      have hj : j.val = n-2 := rfl
      by_contra he
      have hne : i.val ≠ j.val := fun e => he (Fin.ext e)
      have hn' : i.val+1 = (j.val+1)+1 := by omega
      rw [hn',Nat.dvd_add_self_left] at hd
      have := Nat.le_of_dvd Nat.zero_lt_one hd; omega
    · rintro rfl; rfl
  by_cases h : i=j <;> simp [Matrix.scalar_apply, granvik, jlast, hd,h]

private theorem radius_one_le (n : ℕ) (hn : 0 < n) : (1:ℝ≥0∞) ≤ spectralRadius ℂ (granvik n) := by
  have member {z : ℂ} (hz : z ∈ spectrum ℂ (granvik n)) : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (granvik n) :=
    le_iSup_of_le z (le_iSup_of_le hz le_rfl)
  rcases Nat.lt_or_ge n 3 with h|h
  · interval_cases n
    · apply (show ((‖(1:ℂ)‖₊ : ℝ≥0∞)) = 1 by simp) ▸ member _
      rw [mem_spectrum_iff_isRoot_charpoly,Polynomial.IsRoot,eval_charpoly,Matrix.det_unique]
      simp [granvik,Matrix.scalar_apply]
    · let z : ℝ := (1+Real.sqrt 5)/2
      have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
      have hz : z*z-z-1=0 := by dsimp [z]; nlinarith
      have hge : 1 ≤ z := by dsimp [z]; nlinarith [Real.sqrt_nonneg 5]
      have hmem : (z:ℂ) ∈ spectrum ℂ (granvik 2) := by
        rw [mem_spectrum_iff_isRoot_charpoly,Polynomial.IsRoot,eval_charpoly,Matrix.det_fin_two]
        norm_num [granvik,Matrix.scalar_apply,Matrix.diagonal_apply,Fin.isValue]
        norm_cast; linarith
      apply le_trans _ (member hmem)
      change ((1:ℝ≥0):ℝ≥0∞) ≤ _
      rw [ENNReal.coe_le_coe]; change (1:ℝ) ≤ ‖(z:ℂ)‖
      simpa [abs_of_nonneg (by linarith : 0≤z)] using hge
  · simpa using member (root_one h)

theorem same_radius {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : sameSpectrum m n) :
    spectralRadius ℂ (granvik m) = spectralRadius ℂ (granvik n) := by
  have oneWay (a b : ℕ) (hb : 0<b) (e : sameSpectrum a b) : spectralRadius ℂ (granvik a) ≤ spectralRadius ℂ (granvik b) := by
    refine iSup_le (fun z => iSup_le (fun hz => ?_))
    by_cases h1 : z=1
    · subst z; simpa using radius_one_le b hb
    · have hne : z-1 ≠ 0 := sub_ne_zero.mpr h1
      have hh := congrArg (Polynomial.eval z) e
      have hroot := (mem_spectrum_iff_isRoot_charpoly.mp hz).eq_zero
      simp only [eval_mul,eval_pow,eval_sub,eval_X,eval_one,hroot,zero_mul,zero_eq_mul] at hh
      have hzb := mem_spectrum_iff_isRoot_charpoly.mpr (hh.resolve_right (pow_ne_zero _ hne))
      exact le_iSup_of_le z (le_iSup_of_le hzb le_rfl)
  exact le_antisymm (oneWay m n hn h) (oneWay n m hm (Eq.symm h))

end
end DivisorSpectrum

namespace DivisorSpectrum
open Matrix Polynomial ArithmeticFunction
open scoped PowerSeries zeta NNReal ENNReal
noncomputable section

private theorem series_prime_power {p : ℕ} (hp : p.Prime) {e : ℕ} (he : e ≠ 0) :
    series (p^e) * U^(e+1) = t := by
  have h : series (p^e) = t * (PowerSeries.mk (fun k => ((e+k).choose e : ℂ))) := by
    ext k; cases k with
    | zero =>
      simp [series,PowerSeries.coeff_zero_eq_constantCoeff_apply,hp.ne_one,he,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.mk _)]
    | succ k => simp only [series,PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul,zeta_power_prime hp]
                rw [Nat.choose_symm_add]
  rw [h,mul_assoc,PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one,mul_one]

/-- The nontrivial reciprocal roots at a prime power satisfy `(1-x)^e=x²`. -/
theorem prime_power_polynomial {p : ℕ} (hp : p.Prime) {e : ℕ} (he : e ≠ 0) :
    (granvik (p^e)).charpolyRev * (1-X)^(e+1) = ((1-X)^e-X^2) * (1-X)^(p^e) := by
  let n := p^e
  have hn : 0 < n := Nat.pow_pos hp.pos
  have det : U * ((granvik n).charpolyRev:S) = (1-t*U*series n)*U^n := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; rw [hk]; exact det_identity k
  have hf : (1-t*U*series n)*U^e = U^e -t^2 := by
    calc
      _ = U^e - t*(series n*U^(e+1)) := by ring
      _ = _ := by rw [show series n * U^(e+1) = t from series_prime_power hp he]; ring
  apply Polynomial.coe_injective ℂ
  simp only [Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_pow,Polynomial.coe_one,Polynomial.coe_X]
  change ((granvik n).charpolyRev:S)*U^(e+1) = (U^e-t^2)*U^n
  calc
    _ = (U*((granvik n).charpolyRev:S))*U^e := by ring
    _ = _ := by rw [det,← hf]; ring

private theorem prime_root {p : ℕ} (hp : p.Prime) {e : ℕ} (he : e ≠ 0)
    {z : ℂ} (hz : z ≠ 0) (h1 : z ≠ 1) :
    z ∈ spectrum ℂ (granvik (p^e)) ↔ (1-z⁻¹)^e = (z⁻¹)^2 := by
  let _ := invertibleOfNonzero hz
  have h := eval₂_reverse_eq_zero_iff (RingHom.id ℂ) z (granvik (p^e)).charpoly
  simp only [invOf_eq_inv, Polynomial.eval₂_id,Matrix.reverse_charpoly] at h
  rw [mem_spectrum_iff_isRoot_charpoly,Polynomial.IsRoot,← h]
  have tne : (1-z⁻¹) ≠ 0 := sub_ne_zero.mpr (Ne.symm (inv_ne_one.mpr h1))
  have eq := congrArg (Polynomial.eval z⁻¹) (prime_power_polynomial hp he)
  simp only [eval_mul,eval_pow,eval_sub,eval_X,eval_one] at eq
  constructor
  · intro h'; rw [h',zero_mul] at eq
    exact sub_eq_zero.mp ((eq_zero_or_eq_zero_of_mul_eq_zero eq.symm).resolve_right (pow_ne_zero _ tne))
  · intro h'; rw [h',sub_self,zero_mul] at eq
    exact (eq_zero_or_eq_zero_of_mul_eq_zero eq).resolve_right (pow_ne_zero _ tne)

private theorem cutoff_exists {e : ℕ} (he : e ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ (1-r)^e = r^2 := by
  let f : ℝ → ℝ := fun x => x^2-(1-x)^e
  have hc : Continuous f := by fun_prop
  have hr : (0:ℝ) ∈ Set.Ioo (f 0) (f 1) := by simp [f,he]
  obtain ⟨r,⟨hr0,hr1⟩,heq⟩ := intermediate_value_Ioo (zero_le_one : (0:ℝ) ≤ 1) hc.continuousOn hr
  exact ⟨r,hr0,hr1,(sub_eq_zero.mp heq).symm⟩

private theorem cutoff_radius {p : ℕ} (hp : p.Prime) {e : ℕ} (he : e ≠ 0)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (heq : (1-r)^e = r^2) :
    spectralRadius ℂ (granvik (p^e)) = ENNReal.ofReal r⁻¹ := by
  have hl : 1 < r⁻¹ := (one_lt_inv₀ hr).mpr hr1
  have hmem : (↑r⁻¹ : ℂ) ∈ spectrum ℂ (granvik (p^e)) := by
    apply (prime_root hp he (by exact_mod_cast (inv_ne_zero hr.ne')) (by exact_mod_cast hl.ne')).mpr
    push_cast; simp only [inv_inv]; exact_mod_cast heq
  have hnorm : (‖(↑r⁻¹ : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal r⁻¹ := by
    change ‖(↑r⁻¹:ℂ)‖ₑ = _
    rw [← ofReal_norm]; simp [abs_of_pos hr]
  apply le_antisymm _ (hnorm ▸ (le_iSup_of_le (↑r⁻¹:ℂ) (le_iSup_of_le hmem le_rfl) : _ ≤ spectralRadius ℂ (granvik (p^e))))
  refine iSup_le (fun z => iSup_le (fun hz => ?_))
  change ‖z‖ₑ ≤ _
  rw [← ofReal_norm]; apply ENNReal.ofReal_le_ofReal
  by_contra! hbig
  have hpos : 0 < ‖z‖ := lt_trans (inv_pos.mpr hr) hbig
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp hpos.ne'
  have hz1 : z ≠ 1 := by rintro rfl; simp at hbig; linarith
  have root := (prime_root hp he hz0 hz1).mp hz
  have ha : ‖z⁻¹‖ < r := by rw [norm_inv]; exact (inv_lt_comm₀ hpos hr).mpr hbig
  have hb : 1-r < ‖1-z⁻¹‖ := by
    have ht := norm_sub_norm_le (1:ℂ) z⁻¹; rw [norm_one] at ht; linarith
  have hpow : (1-r)^e < ‖1-z⁻¹‖^e := pow_lt_pow_left₀ hb (by linarith) he
  have eq := congrArg norm root
  simp only [norm_pow] at eq
  nlinarith [norm_nonneg z⁻¹]

/-- For any primes `p,q`, positive prime-power exponents give equal spectral
    radii exactly when the exponents agree. -/
theorem prime_powers_separate {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (spectralRadius ℂ (granvik (p^a))).toReal = (spectralRadius ℂ (granvik (q^b))).toReal ↔ a=b := by
  obtain ⟨r,hr,hr1,er⟩ := cutoff_exists ha
  have same (s : ℝ) (hs : 0<s) (hs1 : s<1) (es : (1-s)^b = s^2) := cutoff_radius hq hb hs hs1 es
  constructor
  · intro h
    obtain ⟨s,hs,hs1,es⟩ := cutoff_exists hb
    rw [cutoff_radius hp ha hr hr1 er,same s hs hs1 es,ENNReal.toReal_ofReal (inv_nonneg.mpr hr.le),
      ENNReal.toReal_ofReal (inv_nonneg.mpr hs.le),_root_.inv_inj] at h
    subst s
    exact (pow_right_injective₀ (by linarith : 0 < 1-r) (by linarith : (1-r:ℝ) ≠ 1)) (er.trans es.symm)
  · rintro rfl; rw [cutoff_radius hp ha hr hr1 er,cutoff_radius hq ha hr hr1 er]

end
end DivisorSpectrum


namespace DivisorChains
open Matrix Polynomial
noncomputable section

/-- A chain of strict divisors ending at `n` contributes `X` for each step. -/
def chains (n : ℕ) : ℕ[X] := (if n=1 then 1 else 0) + X *
  ∑ d ∈ n.properDivisors.attach, chains d.val
termination_by n
decreasing_by exact (Nat.mem_properDivisors.mp d.property).2

theorem chains_eq (n : ℕ) : chains n = (if n=1 then 1 else 0) + X * ∑ d ∈ n.properDivisors, chains d := by
  rw [chains,Finset.sum_attach]

@[simp] theorem chains_one : chains 1 = 1 := by rw [chains_eq]; simp

theorem eval_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (p : ℕ[X]) :
    p.eval₂ (Nat.castRingHom ℝ) x ≤ p.eval₂ (Nat.castRingHom ℝ) y := by
  rw [eval₂_eq_sum,eval₂_eq_sum]; apply Finset.sum_le_sum
  intro i _; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy _) (Nat.cast_nonneg _)

private theorem eval_nonneg {x : ℝ} (hx : 0 ≤ x) (p : ℕ[X]) :
    0 ≤ p.eval₂ (Nat.castRingHom ℝ) x := by
  rw [eval₂_eq_sum]; apply Finset.sum_nonneg; intro i _; exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _)

private theorem lower {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1<n) :
    x ≤ (chains n).eval₂ (Nat.castRingHom ℝ) x := by
  rw [chains_eq,if_neg hn.ne',zero_add,eval₂_mul,eval₂_X,eval₂_finsetSum]
  calc
    x = x * (chains 1).eval₂ (Nat.castRingHom ℝ) x := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i _ => eval_nonneg hx (chains i))
      (Nat.one_mem_properDivisors_iff_one_lt.mpr hn)) hx

private theorem chain_dvd_lt {m n : ℕ} (hm : 1 < m) (hd : m ∣ n) (hmn : m < n) {x : ℝ} (hx : 0<x) :
    (chains m).eval₂ (Nat.castRingHom ℝ) x < (chains n).eval₂ (Nat.castRingHom ℝ) x := by
  have sub : m.properDivisors ⊆ n.properDivisors := by
    intro d dh; obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp dh; exact Nat.mem_properDivisors.mpr ⟨dv.trans hd,lt.trans hmn⟩
  have ins : insert m m.properDivisors ⊆ n.properDivisors := Finset.insert_subset (Nat.mem_properDivisors.mpr ⟨hd,hmn⟩) sub
  have neq : m ∉ m.properDivisors := by simp [Nat.mem_properDivisors]
  let F (i : ℕ) := (chains i).eval₂ (Nat.castRingHom ℝ) x
  have hpos : 0 < F m := lt_of_lt_of_le hx (lower hx.le hm)
  have le := Finset.sum_le_sum_of_subset_of_nonneg ins (f:=F) (fun d _ _ => eval_nonneg hx.le (chains d))
  rw [Finset.sum_insert neq] at le
  rw [chains_eq m,chains_eq n,if_neg hm.ne',if_neg (hm.trans hmn).ne',zero_add,zero_add,eval₂_mul,eval₂_mul,eval₂_X,eval₂_finsetSum,eval₂_finsetSum]
  apply mul_lt_mul_of_pos_left _ hx
  change (∑ d ∈ m.properDivisors,F d) < ∑ d ∈ n.properDivisors,F d
  linarith

end
end DivisorChains
namespace DivisorChains
open Matrix Polynomial
noncomputable section

abbrev G {K : Type*} [CommSemiring K] (n : ℕ) (y : K) := (chains n).eval₂ (Nat.castRingHom K) y

def B (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := fun i j =>
  if j.val + 1 = n then (if i.val = 0 then 1 else 0)
  else if j.val + 1 ∣ i.val + 1 then 1 else 0

private def Cmat (n : ℕ) (z : ℂ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := fun i j =>
  (if i=j then z-1 else 0) - (if j.val+1 ∈ (i.val+1).properDivisors then 1 else 0)
private def atom {n : ℕ} (a i : Fin (n+1)) : ℂ := if i=a then 1 else 0

private theorem rec_finite {n : ℕ} (i : Fin (n+1)) (y : ℂ) :
    G (i.val+1) y = atom 0 i + y*∑ j : Fin (n+1), (if j.val+1 ∈ (i.val+1).properDivisors then G (j.val+1) y else 0) := by
  have ss : (∑ j : Fin (n+1), if j.val+1 ∈ (i.val+1).properDivisors then G (j.val+1) y else 0) = ∑ d ∈ (i.val+1).properDivisors,G d y := by
    rw [← Finset.sum_filter]
    apply Finset.sum_bij (fun (j : Fin (n+1)) _ => j.val+1)
    · intro j hj; simpa using hj
    · intro a _ b _ hab; apply Fin.ext; omega
    · intro a ha
      obtain ⟨hd,hlt⟩ := Nat.mem_properDivisors.mp ha
      have ha' := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos _)
      refine ⟨⟨a-1,by omega⟩,?_,by dsimp; omega⟩
      apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
      change a-1+1 ∈ (i.val+1).properDivisors; rwa [Nat.sub_add_cancel ha']
    · intro _ _; rfl
  rw [ss]; unfold G; rw [chains_eq (i.val+1),eval₂_add,eval₂_mul,eval₂_X,eval₂_finsetSum]
  by_cases h : i=0
  · subst i; simp [atom]
  · have hi : i.val ≠ 0 := fun h' => h (Fin.ext h'); simp [atom,h,hi]

private theorem resolvent {n : ℕ} (z : ℂ) (hz : z ≠ 1) :
    Cmat n z *ᵥ (fun i => G (i.val+1) (z-1)⁻¹) = (z-1) • atom 0 := by
  funext i
  simp only [mulVec, dotProduct,Cmat, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true,Pi.smul_apply,smul_eq_mul]
  rw [rec_finite i (z-1)⁻¹]
  field_simp [sub_ne_zero.mpr hz]; ring

private theorem last_col {n : ℕ} (z : ℂ) : Cmat n z *ᵥ atom (Fin.last n) = (z-1) • atom (Fin.last n) := by
  funext i
  simp only [mulVec,dotProduct,atom,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    Pi.smul_apply,smul_eq_mul,Cmat]
  have nh : ¬ (Fin.last n).val+1 ∈ (i.val+1).properDivisors := by
    intro h; have hh := (Nat.mem_properDivisors.mp h).2; change n+1 < i.val+1 at hh; omega
  rw [if_neg nh]; split_ifs <;> simp

private theorem det_base (n : ℕ) (z : ℂ) : (Cmat n z).det = (z-1)^(n+1) := by
  have low : (Cmat n z).IsLowerTriangular := by
    intro i j h
    have hne : i ≠ j := ne_of_lt h
    have hd : ¬ j.val+1 ∈ (i.val+1).properDivisors := by intro hf; have := (Nat.mem_properDivisors.mp hf).2; change i.val < j.val at h; omega
    simp [Cmat,hne,hd]
  rw [det_of_isLowerTriangular _ low]; simp [Cmat,Nat.mem_properDivisors]

private theorem pencil (n : ℕ) (z : ℂ) : Matrix.scalar (Fin (n+1)) z - B (n+1) =
    (Cmat n z).updateCol (Fin.last n) (fun i => z*atom (Fin.last n) i - atom 0 i) := by
  apply Matrix.ext; intro i j
  simp only [Matrix.sub_apply,Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.updateCol_apply]
  by_cases hj : j=Fin.last n
  · subst j
    have hz : i = 0 ↔ i.val = 0 := ⟨fun h => h ▸ rfl,fun h => Fin.ext h⟩
    by_cases h : i=Fin.last n <;> by_cases he : i.val=0 <;> simp [B,atom,h,he,hz]
  · have hv : j.val ≠ n := fun h => hj (Fin.ext h)
    rw [if_neg hj]
    by_cases he : i=j
    · subst i; simp [B,hv,Cmat,Nat.mem_properDivisors]
    · have hp : j.val+1 ∈ (i.val+1).properDivisors ↔ j.val+1 ∣ i.val+1 := by
        rw [Nat.mem_properDivisors]; refine ⟨And.left,fun hd => ⟨hd,?_⟩⟩
        have := Nat.le_of_dvd (Nat.succ_pos _) hd
        have hne : i.val ≠ j.val := fun h => he (Fin.ext h); omega
      simp [B,hv,Cmat,he,hp]

/-- The non-unit eigenvalues satisfy the ordered-factorization equation. -/
theorem root_eq (n : ℕ) (hn : 0 < n) {z : ℂ} (hz : z ≠ 1) :
    z ∈ spectrum ℂ (B n) ↔ z = G n (z-1)⁻¹ := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let j := Fin.last n
  let v : Fin (n+1) → ℂ := z • atom j - (fun i => G (i.val+1) (z-1)⁻¹)
  have hv : Cmat n z *ᵥ v = (z-1) • (fun i => z*atom j i - atom 0 i) := by
    rw [show v = _ from rfl, mulVec_sub, mulVec_smul, resolvent z hz,last_col]
    ext i; simp [Pi.smul_apply,smul_eq_mul]; ring
  have hc : (fun k => ∑ i, v i • Cmat n z k i) = Cmat n z *ᵥ v := by
    funext k; apply Finset.sum_congr rfl; intro i _; exact mul_comm _ _
  have eq := det_updateCol_sum (Cmat n z) j v
  rw [hc,hv,det_updateCol_smul,det_base] at eq
  rw [mem_spectrum_iff_isRoot_charpoly,Polynomial.IsRoot,eval_charpoly,pencil]
  change ((Cmat n z).updateCol j _).det = 0 ↔ _
  have hnon := sub_ne_zero.mpr hz
  rw [← mul_right_inj' hnon,mul_zero]
  change (z-1) * ((Cmat n z).updateCol j (fun i => z*atom j i - atom 0 i)).det = 0 ↔ _
  rw [eq, smul_eq_mul,mul_eq_zero,or_iff_left (pow_ne_zero _ hnon)]
  simp [v, j, atom, smul_eq_mul,sub_eq_zero]

end
end DivisorChains
namespace DivisorChains
open Matrix Polynomial
open scoped NNReal ENNReal
noncomputable section

theorem root_exists {n : ℕ} (hn : 1<n) : ∃ r : ℝ, 0<r ∧ G n r = 1+r⁻¹ := by
  let f : ℝ → ℝ := fun x => x*G n x - (1+x)
  have hc : Continuous f := (continuous_id.mul ((chains n).continuous_eval₂ (Nat.castRingHom ℝ))).sub (continuous_const.add continuous_id)
  have hhi := lower (by norm_num : (0:ℝ) ≤ 2) hn
  have range : (0:ℝ) ∈ Set.Ioo (f 0) (f 2) := by change _ < _ ∧ _ < _; dsimp [f,G] at *; constructor <;> linarith
  obtain ⟨r,⟨hr,_⟩,eq⟩ := intermediate_value_Ioo (by norm_num : (0:ℝ) ≤ 2) hc.continuousOn range
  refine ⟨r,hr,?_⟩; dsimp [f] at eq; field_simp; linarith

private theorem norm_G (n : ℕ) (z : ℂ) : ‖G n z‖ ≤ G n ‖z‖ := by
  unfold G; rw [eval₂_eq_sum,eval₂_eq_sum]
  apply le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun i _ => ?_))
  simp [norm_pow]

theorem ofReal_G (n : ℕ) (x : ℝ) : (↑(G n x) : ℂ) = G n (x:ℂ) := by
  unfold G; rw [eval₂_eq_sum,eval₂_eq_sum]; simp [Polynomial.sum]

theorem real_radius {n : ℕ} (hn : 1<n) {r : ℝ} (hr : 0<r) (eq : G n r=1+r⁻¹) :
    spectralRadius ℂ (B n) = ENNReal.ofReal (1+r⁻¹) := by
  let L : ℝ := 1+r⁻¹
  have hl : 1<L := by dsimp [L]; linarith [inv_pos.mpr hr]
  have ir : (((L:ℂ)-1)⁻¹) = (r:ℂ) := by simp [L]
  have hmem : (L:ℂ) ∈ spectrum ℂ (B n) := by
    rw [root_eq _ (by omega) (by exact_mod_cast hl.ne'),ir, ← ofReal_G]
    exact congrArg Complex.ofReal eq.symm
  have hnorm : (‖(L:ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal L := by
    change ‖(L:ℂ)‖ₑ = _; rw [← ofReal_norm]; simp [abs_of_pos (by linarith : 0<L)]
  apply le_antisymm _ (hnorm ▸ (le_iSup_of_le (L:ℂ) (le_iSup_of_le hmem le_rfl) : _ ≤ spectralRadius ℂ (B n)))
  refine iSup_le (fun z => iSup_le (fun hz => ?_))
  change ‖z‖ₑ ≤ _; rw [← ofReal_norm]; apply ENNReal.ofReal_le_ofReal
  by_contra! hbig
  have hz1 : z ≠ 1 := by rintro rfl; simp at hbig; linarith
  have hs := norm_sub_norm_le z (1:ℂ); rw [norm_one] at hs
  have hs' : r⁻¹ < ‖z-1‖ := by linarith
  have hnormlt : ‖(z-1)⁻¹‖ ≤ r := by
    rw [norm_inv]; exact ((inv_lt_comm₀ (lt_trans (inv_pos.mpr hr) hs') hr).mpr hs').le
  have eqz := (root_eq n (by omega) hz1).mp hz
  have bound := (norm_G n (z-1)⁻¹).trans (eval_le (norm_nonneg _) hnormlt (chains n))
  change ‖G n (z-1)⁻¹‖ ≤ G n r at bound
  rw [← eqz,eq] at bound; linarith

theorem radius_one : (spectralRadius ℂ (B 1)).toReal = 1 := by
  have hm : B 1 = 1 := by ext i j; fin_cases i; fin_cases j; norm_num [B,Matrix.one_apply]
  rw [hm]; simp [spectrum.spectralRadius_one]

/-- Properly increasing the size along divisibility strictly increases the radius. -/
theorem strict_dvd {m n : ℕ} (hm : 0 < m) (hd : m ∣ n) (hmn : m < n) :
    (spectralRadius ℂ (B m)).toReal < (spectralRadius ℂ (B n)).toReal := by
  have hn : 1<n := by omega
  obtain ⟨s,hs,es⟩ := root_exists hn
  rw [real_radius hn hs es,ENNReal.toReal_ofReal (by positivity)]
  rcases (show m = 1 ∨ 1 < m by omega) with rfl|hm'
  · rw [radius_one]; linarith [inv_pos.mpr hs]
  obtain ⟨r,hr,er⟩ := root_exists hm'
  rw [real_radius hm' hr er,ENNReal.toReal_ofReal (by positivity)]
  by_contra! le
  have hrs : r ≤ s := (inv_le_inv₀ hs hr).mp (by linarith)
  have hlt : G m r < G n r := chain_dvd_lt hm' hd hmn hr
  have hle : G n r ≤ G n s := eval_le hr.le hrs (chains n)
  linarith

end
end DivisorChains

namespace DivisorChains
open ArithmeticFunction Polynomial Filter
open scoped zeta Topology
noncomputable section

theorem polynomial_bound (s : Multiset ℕ) : ∃ C d : ℕ, ∀ k : ℕ, 1 ≤ k → DivisorSpectrum.count s k ≤ C*k^d := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1,0,fun _ _ => by simp [DivisorSpectrum.count]⟩
  | cons e s ih =>
    obtain ⟨C,d,h⟩ := ih
    refine ⟨(e+1)^e*C,e+d,?_⟩
    intro k hk
    have big : e+k ≤ (e+1)*k := by
      have := Nat.mul_le_mul_left e hk; simpa [add_mul] using Nat.add_le_add_right this k
    have hchoose : (e+k).choose k ≤ (e+1)^e*k^e := by
      rw [← Nat.choose_symm_add (a:=e) (b:=k),← mul_pow]; exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left big _)
    simpa [DivisorSpectrum.count,pow_add,mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul hchoose (h k hk)

set_option maxHeartbeats 1400000 in
theorem summable_counts {n : ℕ} (hn : 0<n) {z : ℝ} (hz : 0<z) (hz1 : z<1) :
    Summable fun k : ℕ => (((ζ^k) n : ℕ) : ℝ) * z^k := by
  obtain ⟨C,d,bound⟩ := polynomial_bound (DivisorSpectrum.sig n)
  have big : (fun k : ℕ => (((ζ^k) n : ℕ):ℝ)) =O[atTop] (fun k : ℕ => ((k^d:ℕ):ℝ)) := by
    apply Asymptotics.IsBigO.of_bound (C:ℝ)
    filter_upwards [eventually_ge_atTop (2:ℕ)] with k hk
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
    rw [DivisorSpectrum.zeta_power n hn.ne' k]
    simp only [Real.norm_eq_abs,Nat.abs_cast]
    exact_mod_cast (bound k (by omega)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : k ≤ k+1) d))
  exact (summable_norm_mul_geometric_of_norm_lt_one (k:=d) (u:=fun k => (ζ^k) n)
    (by simpa [Real.norm_eq_abs,abs_of_pos hz] using hz1) big).of_norm

def W (n : ℕ) (z : ℝ) := ∑' k : ℕ, (((ζ^k) n : ℕ):ℝ)*z^k

private theorem resolvent_sum {n : ℕ} (hn : 0<n) {z : ℝ} (hz : 0<z) (hz1 : z<1) :
    (1-z)*W n z = (if n=1 then 1 else 0)+ z * ∑ d ∈ n.properDivisors, W d z := by
  have each (d : ℕ) (hd : d ∈ n.divisors) := @summable_counts d (Nat.pos_of_mem_divisors hd) z hz hz1
  have shift : W n z = ((if n=1 then 1 else 0) : ℝ) + z * ∑ d ∈ n.divisors,W d z := by
    unfold W
    rw [(summable_counts hn hz hz1).tsum_eq_zero_add]
    simp only [pow_zero,mul_one,one_apply,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    congr 1
    have tail (k : ℕ) : (((ζ^(k+1)) n : ℕ):ℝ) * z^(k+1) = z * ∑ d ∈ n.divisors,(((ζ^k) d : ℕ):ℝ)*z^k := by
      rw [pow_succ ζ,mul_zeta_apply,Nat.cast_sum,← Finset.sum_mul,pow_succ]; ring
    simp_rw [tail]
    rw [tsum_mul_left]; congr 1
    exact Summable.tsum_finsetSum (fun d hd => each d hd)
  rw [← Nat.cons_self_properDivisors hn.ne', Finset.sum_cons] at shift
  linarith

/-- The nonnegative divisor-chain polynomial is a positive weighted sum of
    the ordinary ordered-factorization counts at every positive argument. -/
theorem factorization_transform {n : ℕ} (hn : 0<n) {z : ℝ} (hz : 0<z) (hz1 : z<1) :
    G n (z/(1-z)) = (1-z)*W n z := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [resolvent_sum hn hz hz1]
    unfold G; rw [chains_eq,eval₂_add,eval₂_mul,eval₂_X,eval₂_finsetSum]
    have step {d : ℕ} (hd : d∈n.properDivisors) : (chains d).eval₂ (Nat.castRingHom ℝ) (z/(1-z)) = (1-z)*W d z :=
      ih d (Nat.mem_properDivisors.mp hd).2 (Nat.pos_of_mem_properDivisors hd)
    rw [Finset.sum_congr rfl (fun d hd => step hd),← Finset.mul_sum,← mul_assoc,div_mul_cancel₀ _ (by linarith)]
    by_cases h : n=1 <;> simp [h]

/-- Termwise domination of all factorization counts, with one strict term,
    gives strict spectral separation. -/
theorem strict_counts {m n : ℕ} (hm : 1 < m) (hn : 1 < n)
    (le : ∀ k : ℕ, (ζ^k) m ≤ (ζ^k) n) (lt : ∃ k : ℕ, (ζ^k) m < (ζ^k) n) :
    (spectralRadius ℂ (B m)).toReal < (spectralRadius ℂ (B n)).toReal := by
  have poly (x : ℝ) (hx : 0<x) : G m x < G n x := by
    let z := x/(1+x)
    have hz : 0<z := by dsimp [z]; positivity
    have hz1 : z<1 := (div_lt_one (by linarith)).mpr (by linarith)
    have heq : z/(1-z)=x := by dsimp [z]; field_simp; ring
    rw [← heq,factorization_transform (by omega : 0 < m) hz hz1,factorization_transform (by omega : 0<n) hz hz1]
    apply mul_lt_mul_of_pos_left _ (by linarith)
    obtain ⟨k,hk⟩ := lt
    apply Summable.tsum_lt_tsum (i:=k) _ _ (summable_counts (by omega) hz hz1) (summable_counts (by omega) hz hz1)
    · intro s; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le s)) (pow_nonneg hz.le _)
    · exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hk) (pow_pos hz _)
  obtain ⟨r,hr,er⟩ := root_exists hm
  obtain ⟨s,hs,es⟩ := root_exists hn
  rw [real_radius hm hr er,real_radius hn hs es,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)]
  by_contra! hle
  have hrs : r ≤ s := (inv_le_inv₀ hs hr).mp (by linarith)
  have hlt := poly r hr
  have hmono : G n r ≤ G n s := eval_le hr.le hrs (chains n)
  linarith

end
end DivisorChains

namespace DivisorChains
open ArithmeticFunction
open scoped zeta

theorem zeta_positive (n : ℕ) (hn : 0<n) (k : ℕ) : 0 < (ζ^(k+1)) n := by
  rw [DivisorSpectrum.zeta_power _ hn.ne']; exact DivisorSpectrum.count_pos _ _

private theorem zeta_one (k : ℕ) : (ζ^(k+1)) 1 = 1 := by
  rw [DivisorSpectrum.zeta_power]; simp [DivisorSpectrum.count,DivisorSpectrum.sig]; decide

/-- The order criterion only needs factorizations with at least one slot. -/
theorem strict_positive_counts {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (le : ∀ k : ℕ, (ζ^(k+1)) m ≤ (ζ^(k+1)) n) (lt : ∃ k : ℕ, (ζ^(k+1)) m < (ζ^(k+1)) n) :
    (spectralRadius ℂ (B m)).toReal < (spectralRadius ℂ (B n)).toReal := by
  obtain ⟨k,hk⟩ := lt
  have hn' : 1 < n := by
    by_contra! h
    have h' : n=1 := by omega
    rw [h',zeta_one] at hk
    have := zeta_positive m hm k
    omega
  by_cases hm' : m=1
  · subst m; obtain ⟨s,hs,es⟩ := root_exists hn'; rw [radius_one,real_radius hn' hs es,ENNReal.toReal_ofReal (by positivity)]; linarith [inv_pos.mpr hs]
  · apply strict_counts (by omega) hn' _ ⟨k+1,hk⟩
    intro i; cases i with
    | zero => simp [one_apply,hm',hn'.ne']
    | succ i => exact le i

private theorem choose_step (a k : ℕ) : (a+1+k).choose k * (a+1) = (a+k).choose k * (a+k+1) := by
  simpa [Nat.add_right_comm a 1 k,show a+k+1-k=a+1 by omega] using (Nat.choose_mul_succ_eq (a+k) k).symm

private theorem balance_choose {a b k : ℕ} (hab : b ≤ a) (hk : 0<k) :
    (a+2+k).choose k * (b+k).choose k < (a+1+k).choose k * (b+1+k).choose k := by
  let A := (a+1+k).choose k
  let B := (b+k).choose k
  have ha : (a+2+k).choose k * (a+2) = A*(a+1+k+1) := choose_step (a+1) k
  have hb : (b+1+k).choose k * (b+1) = B*(b+k+1) := choose_step b k
  have pos : 0<A*B := Nat.mul_pos (Nat.choose_pos (by omega : k ≤ a+1+k)) (Nat.choose_pos (by omega : k ≤ b+k))
  have strict : (a+1+k+1)*(b+1) < (b+k+1)*(a+2) := by nlinarith [Nat.mul_le_mul_right k hab]
  apply lt_of_mul_lt_mul_right (a := (a+2)*(b+1)) _ (Nat.zero_le _)
  calc
    _ = ((a+2+k).choose k*(a+2))*(B*(b+1)) := by ring
    _ = A*B*((a+1+k+1)*(b+1)) := by rw [ha]; ring
    _ < A*B*((b+k+1)*(a+2)) := Nat.mul_lt_mul_of_pos_left strict pos
    _ = A*((b+1+k).choose k*(b+1))*(a+2) := by rw [hb]; ring
    _ = _ := by ring

/-- Moving one unit from an exponent at least two larger than another to the
    smaller exponent strictly increases all counts with at least two slots. -/
theorem balancing_counts (s : Multiset ℕ) {a b k : ℕ} (hab : b ≤ a) (hk : 0<k) :
    DivisorSpectrum.count ((a+2) ::ₘ b ::ₘ s) k < DivisorSpectrum.count ((a+1) ::ₘ (b+1) ::ₘ s) k := by
  simpa only [DivisorSpectrum.count,Multiset.map_cons,Multiset.prod_cons,← Nat.mul_assoc] using
    Nat.mul_lt_mul_of_pos_right (balance_choose hab hk) (DivisorSpectrum.count_pos s k)

/-- A balancing transfer between prime exponents strictly increases the radius.
    Appending zero exponents handles a transfer that introduces a fresh prime. -/
theorem balancing_radius {m n a b : ℕ} (hm : 0 < m) (hn : 0 < n) (s : Multiset ℕ)
    (hab : b ≤ a) {u v : ℕ}
    (sm : DivisorSpectrum.sig m + Multiset.replicate u 0 = (a+2) ::ₘ b ::ₘ s)
    (sn : DivisorSpectrum.sig n + Multiset.replicate v 0 = (a+1) ::ₘ (b+1) ::ₘ s) :
    (spectralRadius ℂ (B m)).toReal < (spectralRadius ℂ (B n)).toReal := by
  have comp (k : ℕ) (hk : 0<k) : (ζ^(k+1)) m < (ζ^(k+1)) n := by
    rw [DivisorSpectrum.zeta_power _ hm.ne', DivisorSpectrum.zeta_power _ hn.ne', ← DivisorSpectrum.count_pad (DivisorSpectrum.sig m) u,← DivisorSpectrum.count_pad (DivisorSpectrum.sig n) v,sm,sn]
    exact balancing_counts s hab hk
  apply strict_positive_counts hm hn _ ⟨1,comp 1 (by decide)⟩
  intro k; cases k with
  | zero => simp [zeta_apply_ne hm.ne',zeta_apply_ne hn.ne']
  | succ k => exact (comp _ (Nat.succ_pos k)).le

end DivisorChains

namespace DivisorChains
open ArithmeticFunction
open scoped zeta

private theorem compare_parts (s : Multiset ℕ) {D i j k : ℕ} (hk : 0 < k) (hij : i < j) (hD : 2*j ≤ D) :
    DivisorSpectrum.count ((D-i) ::ₘ i ::ₘ s) k < DivisorSpectrum.count ((D-j) ::ₘ j ::ₘ s) k := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h := balancing_counts s (a:=D-j-2) (b:=j) (by omega) hk
    rw [show D-j-2+2 = D-j by omega,show D-j-2+1 = D-(j+1) by omega] at h
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl|lower
    · exact h
    · exact (ih lower (by omega)).trans h

/-- With all other exponents fixed, two prime exponents of fixed total
    weight are completely distinguished by the spectral radius. -/
theorem two_exponents {m n D i j : ℕ} (hm : 0 < m) (hn : 0 < n) (s : Multiset ℕ)
    (hi : 2*i ≤ D) (hj : 2*j ≤ D) {u v : ℕ}
    (sm : DivisorSpectrum.sig m + Multiset.replicate u 0 = (D-i) ::ₘ i ::ₘ s)
    (sn : DivisorSpectrum.sig n + Multiset.replicate v 0 = (D-j) ::ₘ j ::ₘ s) :
    ((spectralRadius ℂ (B m)).toReal < (spectralRadius ℂ (B n)).toReal ↔ i<j) := by
  have atSlot (a w t : ℕ) (ha : 0<a)
      (h : DivisorSpectrum.sig a + Multiset.replicate w 0 = (D-t) ::ₘ t ::ₘ s) (k : ℕ) :
      (ζ^(k+1)) a = DivisorSpectrum.count ((D-t) ::ₘ t ::ₘ s) k := by
    rw [DivisorSpectrum.zeta_power _ ha.ne', ← DivisorSpectrum.count_pad (DivisorSpectrum.sig a) w,h]
  have ordered (a b x y u v : ℕ) (ha : 0<a) (hb : 0<b) (hxy : x<y) (hyD : 2*y≤D)
      (sx : DivisorSpectrum.sig a + Multiset.replicate u 0 = (D-x) ::ₘ x ::ₘ s)
      (sy : DivisorSpectrum.sig b + Multiset.replicate v 0 = (D-y) ::ₘ y ::ₘ s) :
      (spectralRadius ℂ (B a)).toReal < (spectralRadius ℂ (B b)).toReal := by
    have slots (k : ℕ) (hk : 0<k) : (ζ^(k+1)) a < (ζ^(k+1)) b := by
      rw [atSlot _ _ _ ha sx,atSlot _ _ _ hb sy]; exact compare_parts s hk hxy hyD
    apply strict_positive_counts ha hb _ ⟨1,slots 1 (by decide)⟩
    intro k; cases k with
    | zero => simp [zeta_apply_ne ha.ne',zeta_apply_ne hb.ne']
    | succ k => exact (slots _ (Nat.succ_pos k)).le
  constructor
  · intro less
    rcases lt_trichotomy i j with hij|eq|hji
    · exact hij
    · subst j
      have counts (k : ℕ) : (ζ^(k+1)) m = (ζ^(k+1)) n := (atSlot _ _ _ hm sm k).trans (atSlot _ _ _ hn sn k).symm
      have sig := (DivisorSpectrum.zeta_powers_identify m n hm.ne' hn.ne').mp counts
      have spec := (DivisorSpectrum.spectrum_identifies_signature m n hm hn).mpr sig
      exact False.elim (less.ne (congrArg ENNReal.toReal (DivisorSpectrum.same_radius hm hn spec)))
    · exact False.elim (lt_asymm less (ordered n m j i v u hn hm hji hi sn sm))
  · intro hij; exact ordered m n i j u v hm hn hij hj sm sn

end DivisorChains

namespace DivisorChains
open ArithmeticFunction Polynomial
open scoped zeta

private theorem merge_choose (a b k : ℕ) : (a+b+k).choose k ≤ (a+k).choose k * (b+k).choose k := by
  induction a with
  | zero => simp
  | succ a ih =>
    let A := (a+b+k).choose k
    let B := (a+k).choose k
    let C := (b+k).choose k
    have left : (a+1+b+k).choose k*(a+b+1) = A*(a+b+k+1) := by simpa [A,add_right_comm a 1 b] using choose_step (a+b) k
    have right : (a+1+k).choose k*(a+1) = B*(a+k+1) := choose_step a k
    have cross : (a+b+k+1)*(a+1) ≤ (a+k+1)*(a+b+1) := by nlinarith [Nat.zero_le (b*k)]
    apply le_of_mul_le_mul_right (a := (a+b+1)*(a+1)) _ (by positivity)
    calc
      _ = ((a+1+b+k).choose k*(a+b+1))*(a+1) := by ring
      _ = A*((a+b+k+1)*(a+1)) := by rw [left]; ring
      _ ≤ (B*C)*((a+k+1)*(a+b+1)) := Nat.mul_le_mul ih cross
      _ = ((a+1+k).choose k*(a+1))*C*(a+b+1) := by rw [right]; ring
      _ = _ := by ring

private theorem min_count (s : Multiset ℕ) (k : ℕ) : (s.sum+k).choose k ≤ DivisorSpectrum.count s k := by
  induction s using Multiset.induction_on with
  | empty => simp [DivisorSpectrum.count]
  | cons a s ih =>
    simpa only [DivisorSpectrum.count, Multiset.map_cons, Multiset.prod_cons,Multiset.sum_cons] using
      (merge_choose a s.sum k).trans (Nat.mul_le_mul_left ((a+k).choose k) ih)

private theorem weak_positive_counts {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (le : ∀ k : ℕ, (ζ^(k+1)) m ≤ (ζ^(k+1)) n) :
    (spectralRadius ℂ (B m)).toReal ≤ (spectralRadius ℂ (B n)).toReal := by
  by_cases lt : ∃ k : ℕ, (ζ^(k+1)) m < (ζ^(k+1)) n
  · exact (strict_positive_counts hm hn le lt).le
  · have eq (k : ℕ) := (le k).antisymm (le_of_not_gt (fun h => lt ⟨k,h⟩))
    have s := (DivisorSpectrum.zeta_powers_identify m n hm.ne' hn.ne').mp eq
    have p := (DivisorSpectrum.spectrum_identifies_signature m n hm hn).mpr s
    exact (congrArg ENNReal.toReal (DivisorSpectrum.same_radius hm hn p)).le

/-- A prime power minimizes the spectral radius among all integers with a
    given total number of prime factors counted with multiplicity. -/
theorem prime_power_min {n d : ℕ} (hn : 0<n) (hd : d ≤ (DivisorSpectrum.sig n).sum) :
    (spectralRadius ℂ (B (2^d))).toReal ≤ (spectralRadius ℂ (B n)).toReal := by
  apply weak_positive_counts (by positivity) hn
  intro k; rw [DivisorSpectrum.zeta_power_prime Nat.prime_two,DivisorSpectrum.zeta_power n hn.ne' k]
  exact (Nat.choose_le_choose k (Nat.add_le_add_right hd k)).trans (min_count _ _)

/-- At a positive real argument the divisor chain polynomial locates the
    spectral radius relative to an arbitrary real cutoff above one. -/
theorem compare_cutoff {n : ℕ} (hn : 1<n) {L : ℝ} (hL : 1<L) :
    (spectralRadius ℂ (B n)).toReal ≤ L ↔ G n (L-1)⁻¹ ≤ L := by
  obtain ⟨r,hr,er⟩ := root_exists hn
  rw [real_radius hn hr er,ENNReal.toReal_ofReal (by positivity)]
  have hp : 0<L-1 := by linarith
  constructor
  · intro h
    have ord : (L-1)⁻¹ ≤ r := (inv_le_comm₀ hp hr).mpr (by linarith)
    exact (eval_le (inv_nonneg.mpr hp.le) ord (chains n)).trans (er.le.trans h)
  · intro h; by_contra! hbig
    have hrx : r < (L-1)⁻¹ := (lt_inv_comm₀ hr hp).mpr (by linarith)
    have le : G n r ≤ G n (L-1)⁻¹ := eval_le hr.le hrx.le (chains n)
    linarith

private theorem degree_cut {n d : ℕ} (hn : 0<n) (hd : d ≠ 0) {L : ℝ} (hL : 1<L)
    (crit : (1-L⁻¹)^d < (L⁻¹)^2) (le : (spectralRadius ℂ (B n)).toReal ≤ L) :
    (DivisorSpectrum.sig n).sum < d := by
  by_contra! ge
  have low := (prime_power_min hn ge).trans le
  obtain ⟨r,hr,hr1,er⟩ := DivisorSpectrum.cutoff_exists hd
  change (spectralRadius ℂ (DivisorSpectrum.granvik (2^d))).toReal ≤ L at low
  rw [DivisorSpectrum.cutoff_radius Nat.prime_two hd hr hr1 er,ENNReal.toReal_ofReal (inv_nonneg.mpr hr.le)] at low
  have hpos : 0<L := by linarith
  have rlo : L⁻¹ ≤ r := (inv_le_comm₀ hpos hr).mpr low
  have left := pow_le_pow_left₀ (by linarith : 0≤1-r) (by linarith : 1-r≤1-L⁻¹) d
  have right := pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) rlo 2
  linarith

theorem degree_four {n : ℕ} (hn : 0<n) (h : (spectralRadius ℂ (B n)).toReal ≤ 4) :
    (DivisorSpectrum.sig n).sum ≤ 9 := by
  have := degree_cut (d:=10) hn (by decide) (by norm_num : (1:ℝ)<4) (by norm_num) h; omega

private theorem divisor_bound {x : ℝ} (hx : 0≤x) {n : ℕ} (hn : 1<n) :
    x*(1 + ((n.divisors.card:ℝ)-2)*x) ≤ G n x := by
  have hone : 1 ∈ n.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.mpr hn
  have base : ∀ d ∈ n.properDivisors.erase 1, x ≤ G d x := by
    intro d hd; have h := Finset.mem_erase.mp hd; have := Nat.pos_of_mem_properDivisors h.2; exact lower hx (by omega)
  have sums := Finset.sum_le_sum base
  have card : (n.divisors.card : ℝ) = ((n.properDivisors.erase 1).card:ℝ)+2 := by
    rw [← Nat.cons_self_properDivisors (by omega : n≠0), Finset.card_cons, ← Finset.card_erase_add_one hone]; push_cast; ring
  change _ ≤ (chains n).eval₂ (Nat.castRingHom ℝ) x
  rw [chains_eq,if_neg hn.ne',zero_add,eval₂_mul,eval₂_X,eval₂_finsetSum,← Finset.add_sum_erase _ _ hone]
  apply mul_le_mul_of_nonneg_left _ hx
  simp only [chains_one,eval₂_one,add_le_add_iff_left]
  rw [card]; simp at sums; linarith

theorem divisor_count_four {n : ℕ} (hn : 0<n) (h : (spectralRadius ℂ (B n)).toReal ≤ 4) :
    DivisorSpectrum.count (DivisorSpectrum.sig n) 1 ≤ 35 := by
  by_cases hone : n=1
  · subst n; simp [DivisorSpectrum.count,DivisorSpectrum.sig]
  have hn' : 1<n := by omega
  have eval := (compare_cutoff hn' (by norm_num : (1:ℝ)<4)).mp h
  have low := divisor_bound (by norm_num : (0:ℝ) ≤ (4-1)⁻¹) hn'
  have card : DivisorSpectrum.count (DivisorSpectrum.sig n) 1 = n.divisors.card := by
    rw [← DivisorSpectrum.zeta_power n hn.ne' 1,pow_succ,mul_zeta_apply,pow_one]
    rw [Finset.sum_congr rfl (fun d (hd : d ∈ n.divisors) => zeta_apply_ne (Nat.pos_of_mem_divisors hd).ne')]
    simp
  rw [card]; norm_num at eval low; exact_mod_cast (show (n.divisors.card:ℝ) ≤ 35 by linarith)

end DivisorChains
namespace DivisorChains
open Polynomial ArithmeticFunction
open scoped zeta Omega
noncomputable section

private def valueAt (n : ℕ) : ArithmeticFunction ℤ →+ ℤ where
  toFun f := f n
  map_zero' := rfl
  map_add' _ _ := rfl

private def nzeta : ArithmeticFunction ℤ := (ζ : ArithmeticFunction ℕ)

private theorem cast_zeta_pow (n j : ℕ) : (nzeta^j) n = ((ζ^j) n : ℕ) := by
  have conv (k : ℕ) : (nzeta^k) = ((ζ^k : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,pow_succ,ih,natCoe_mul]; rfl
  rw [conv]; rfl

private theorem coeff_path {n : ℕ} (hn : 0<n) (k : ℕ) :
    ((chains n).coeff k : ℤ) = ((nzeta-1)^k) n := by
  induction k generalizing n with
  | zero => rw [chains_eq]; by_cases h : n=1 <;> simp [h,one_apply]
  | succ k ih =>
    rw [chains_eq,coeff_add,coeff_X_mul,finsetSum_coeff,pow_succ,mul_sub,mul_one]
    change (↑(_ + ∑ d ∈ n.properDivisors,(chains d).coeff k) : ℤ) = ((nzeta-1)^k*nzeta) n-((nzeta-1)^k) n
    rw [show ((nzeta-1)^k*nzeta) n = _ from coe_mul_zeta_apply,← Nat.cons_self_properDivisors hn.ne', Finset.sum_cons]
    have hzero : (if n=1 then (1:ℕ[X]) else 0).coeff (k+1) = 0 := by by_cases h : n=1 <;> simp [h,Polynomial.coeff_one]
    rw [hzero,zero_add,Nat.cast_sum,Finset.sum_congr rfl fun d hd => ih (Nat.pos_of_mem_properDivisors hd)]; ring

private theorem scalar_value (A : ArithmeticFunction ℤ) (i : ℕ) (c : ℤ) :
    valueAt i ((c:ArithmeticFunction ℤ)*A) = c*(A i) := by
  rw [← zsmul_eq_mul, map_zsmul]; rfl

/-- The strict chain coefficients are signed binomial transforms of the weak
    ordered-factorization counts, all of which are determined by the exponents. -/
theorem coeff_from_counts {n : ℕ} (hn : 0<n) (k : ℕ) :
    ((chains n).coeff k : ℤ) = ∑ j ∈ Finset.range (k+1), (-1:ℤ)^(j+k) * k.choose j * ((ζ^j) n : ℕ) := by
  rw [coeff_path hn]
  change valueAt n ((nzeta-1)^k) = _
  rw [sub_pow,map_sum]; apply Finset.sum_congr rfl; intro j _
  have factor : (-1:ArithmeticFunction ℤ)^(j+k)*nzeta^j*1^(k-j)*k.choose j =
      (((-1:ℤ)^(j+k)*k.choose j : ℤ) : ArithmeticFunction ℤ)*nzeta^j := by push_cast; ring
  rw [factor,scalar_value,cast_zeta_pow]

private theorem factors_of_proper {n d : ℕ} (hd : d ∈ n.properDivisors) : Ω d < Ω n := by
  obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
  have hpos := Nat.pos_of_mem_properDivisors hd
  obtain ⟨a,rfl⟩ := hdiv
  have ha : 1<a := by by_contra! h; have := Nat.mul_le_mul_left d h; omega
  rw [cardFactors_mul hpos.ne' (by omega)]; have := (cardFactors_pos_iff_one_lt).mpr ha; omega

theorem coeff_zero_above {n k : ℕ} (hn : 0<n) (hk : Ω n < k) : (chains n).coeff k = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [chains_eq,coeff_add,coeff_X_mul,finsetSum_coeff]
    have head : (if n=1 then (1:ℕ[X]) else 0).coeff (k+1)=0 := by by_cases h : n=1 <;> simp [h,Polynomial.coeff_one]
    rw [head,zero_add]; apply Finset.sum_eq_zero; intro d hd
    exact ih (Nat.pos_of_mem_properDivisors hd) (by have := factors_of_proper hd; omega)

end
end DivisorChains
namespace DivisorChains
open Polynomial ArithmeticFunction
open scoped zeta Omega

private def weak (s : Multiset ℕ) : ℕ → ℕ
  | 0 => if s=0 then 1 else 0
  | k+1 => (s.map (fun e => Nat.fast_choose (e+k) k)).prod

def coefficient (s : Multiset ℕ) (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k+1), (-1:ℤ)^(j+k) * Nat.fast_choose k j * weak s j

private theorem weak_eq {n : ℕ} (hn : 0<n) (j : ℕ) : weak (DivisorSpectrum.sig n) j = (ζ^j) n := by
  cases j with
  | zero =>
    have he : DivisorSpectrum.sig n = 0 ↔ n=1 := by simp [DivisorSpectrum.sig,hn.ne']
    simp [weak,one_apply,he]
  | succ k => simpa only [weak,DivisorSpectrum.count,← Nat.choose_eq_fast_choose] using (DivisorSpectrum.zeta_power n hn.ne' k).symm

theorem coefficient_correct {n : ℕ} (hn : 0<n) (k : ℕ) : coefficient (DivisorSpectrum.sig n) k = ((chains n).coeff k : ℤ) := by
  simp only [coefficient,weak_eq hn,coeff_from_counts hn,← Nat.choose_eq_fast_choose]

private theorem weight_eq (n : ℕ) : (DivisorSpectrum.sig n).sum = Ω n := by
  rw [cardFactors_eq_sum_factorization]; unfold DivisorSpectrum.sig Finsupp.sum; rw [Nat.support_factorization]; rfl

/-- Compare the radius with `a/b` using an integer determined by the multiset
    of exponents. A positive answer means the radius exceeds the test value. -/
def comparison (s : Multiset ℕ) (a b : ℕ) : ℤ :=
  b * (∑ i ∈ Finset.range (s.sum+1), coefficient s i * (b:ℤ)^i * ((a-b:ℕ):ℤ)^(s.sum-i)) - a*((a-b:ℕ):ℤ)^s.sum

private theorem compare_positive {n a b : ℕ} (hn : 0<n) (hb : 0<b) (hab : b<a) :
    (spectralRadius ℂ (B n)).toReal ≤ (a:ℝ)/b ↔ comparison (DivisorSpectrum.sig n) a b ≤ 0 := by
  let d := (DivisorSpectrum.sig n).sum
  have deg : (chains n).natDegree ≤ d := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j h; apply coeff_zero_above hn; rwa [← weight_eq]
  have bpos : (0:ℝ)<b := by exact_mod_cast hb
  have ap : 0 < (↑(a-b):ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hab)
  have diff : (↑(a-b):ℝ) = ↑a-↑b := Nat.cast_sub hab.le
  have lpos : 1 < (a:ℝ)/b := (one_lt_div bpos).mpr (by exact_mod_cast hab)
  have compare' : (spectralRadius ℂ (B n)).toReal ≤ (a:ℝ)/b ↔ G n (((a:ℝ)/b)-1)⁻¹ ≤ (a:ℝ)/b := by
    by_cases h : n=1
    · subst n; simp [radius_one,chains_one,lpos.le,G]
    · exact compare_cutoff (by omega) lpos
  rw [compare']
  have reciprocal : (((a:ℝ)/b)-1)⁻¹ = b/(↑(a-b):ℝ) := by rw [diff]; field_simp
  rw [reciprocal]
  have scaled : (↑(a-b):ℝ)^d * G n (b/(↑(a-b):ℝ)) =
      ∑ i ∈ Finset.range (d+1), (coefficient (DivisorSpectrum.sig n) i : ℝ) * (b:ℝ)^i * (↑(a-b):ℝ)^(d-i) := by
    unfold G; rw [eval₂_eq_sum_range' _ (by omega : (chains n).natDegree < d+1),Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i hi
    have hle := Finset.mem_range_succ_iff.mp hi
    rw [coefficient_correct hn,Int.cast_natCast,div_pow]
    change (↑(a-b):ℝ)^d * (((chains n).coeff i:ℝ) * ((b:ℝ)^i/(↑(a-b):ℝ)^i)) = _
    rw [show (↑(a-b):ℝ)^d = (↑(a-b):ℝ)^(d-i)*(↑(a-b):ℝ)^i from by rw [← pow_add,Nat.sub_add_cancel hle]]
    field_simp
  rw [le_div_iff₀ bpos, ← mul_le_mul_iff_right₀ (pow_pos ap d)]
  change _ ↔ (comparison (DivisorSpectrum.sig n) a b:ℤ) ≤ 0
  have formula : ((comparison (DivisorSpectrum.sig n) a b : ℤ):ℝ) =
      b*((↑(a-b):ℝ)^d * G n (b/(↑(a-b):ℝ))) - a*(↑(a-b):ℝ)^d := by
    rw [scaled]; simp [comparison,d]
  rw [← Int.cast_le (R:=ℝ), Int.cast_zero,formula]; constructor <;> intro h <;> linarith

end DivisorChains
namespace DivisorChains
open Polynomial
noncomputable section

private def grow (s : Multiset ℕ) : Finset (Multiset ℕ) :=
  insert (1 ::ₘ s) (s.toFinset.image (fun a => (a+1) ::ₘ (s.erase a)))

private def families : ℕ → Finset (Multiset ℕ)
  | 0 => {0}
  | d+1 => insert 0 ((families d).biUnion grow)

private theorem family_contains (s : Multiset ℕ) (hz : 0 ∉ s) (d : ℕ) (hs : s.sum ≤ d) : s ∈ families d := by
  induction d generalizing s with
  | zero =>
    rw [families, Finset.mem_singleton]
    induction s using Multiset.induction_on with
    | empty => rfl
    | cons a t _ =>
      have hn : a ≠ 0 := fun h => hz (h ▸ Multiset.mem_cons_self _ _)
      simp only [Multiset.sum_cons] at hs; omega
  | succ d ih =>
    induction s using Multiset.induction_on with
    | empty => simp [families]
    | cons a t _ =>
      have ha : a ≠ 0 := fun h => hz (h ▸ Multiset.mem_cons_self _ _)
      have ht : 0 ∉ t := fun h => hz (Multiset.mem_cons_of_mem h)
      simp only [Multiset.sum_cons] at hs
      rw [families]; apply Finset.mem_insert_of_mem; apply Finset.mem_biUnion.mpr
      obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
      rcases a with _|b
      · exact ⟨t,ih t ht (by omega),Finset.mem_insert_self _ _⟩
      · let q := (b+1) ::ₘ t
        refine ⟨q,ih q (by simp [q,ht]) (by simp only [q,Multiset.sum_cons]; omega),?_⟩
        apply Finset.mem_insert_of_mem; apply Finset.mem_image.mpr
        exact ⟨b+1,by simp [q],by simp [q]⟩

private def fastSig (n : ℕ) : Multiset ℕ := n.primeFactors.val.map (fun p => n.primeFactorsList.count p)
private theorem fast_sig (n : ℕ) : fastSig n = DivisorSpectrum.sig n := by simp [fastSig,DivisorSpectrum.sig,Nat.primeFactorsList_count_eq]

private def rho (n : ℕ) : ℝ := (spectralRadius ℂ (B n)).toReal

/-- Every bounded range of radii contains only finitely many prime signatures. -/
theorem finitely_many_signatures (L : ℝ) :
    {s : Multiset ℕ | ∃ n : ℕ, 0<n ∧ DivisorSpectrum.sig n=s ∧ (spectralRadius ℂ (B n)).toReal ≤ L}.Finite := by
  let T := max 2 L
  have ht : 1 < T := lt_of_lt_of_le (by norm_num : (1:ℝ)<2) (le_max_left _ _)
  have hip : 0 < T⁻¹ := inv_pos.mpr (by linarith)
  have hio : T⁻¹ < 1 := (inv_lt_one₀ (by linarith)).mpr ht
  obtain ⟨d,hd⟩ := exists_pow_lt_of_lt_one (sq_pos_of_pos hip) (by linarith : 1-T⁻¹ < 1)
  have hdp : d ≠ 0 := by intro he; rw [he,pow_zero] at hd; nlinarith [mul_pos hip (sub_pos.mpr hio)]
  refine (families d).finite_toSet.subset ?_
  rintro s ⟨n,hn,rfl,hsmall⟩
  have pos : 0 ∉ DivisorSpectrum.sig n := by
    simp only [DivisorSpectrum.sig,Multiset.mem_map,Finset.mem_val,not_exists,not_and]
    exact fun p hp => Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp)
  exact family_contains _ pos d (degree_cut hn hdp ht hd (hsmall.trans (le_max_right _ _))).le
open ArithmeticFunction
open scoped zeta

/-- Enumerate nonincreasing exponent multisets subject to a weight and a
    divisor-count budget. The maximum next part makes each multiset appear once. -/
private def bags : ℕ → ℕ → ℕ → ℕ → List (Multiset ℕ)
  | 0, _, _, _ => [0]
  | fuel+1, hi, d, t => 0 :: (List.range (min hi d)).flatMap (fun j =>
      if j+2 ≤ t then (bags fuel (j+1) (d-(j+1)) (t/(j+2))).map (fun s => (j+1)::ₘs) else [])

private theorem bags_contain (s : Multiset ℕ) {fuel hi d t : ℕ} (hsize : s.card ≤ fuel) (hz : 0 ∉ s)
    (hmax : ∀ a ∈ s, a ≤ hi) (hd : s.sum ≤ d) (ht : DivisorSpectrum.count s 1 ≤ t) : s ∈ bags fuel hi d t := by
  induction fuel generalizing s hi d t with
  | zero =>
    have he : s=0 := Multiset.card_eq_zero.mp (by omega); subst s; simp [bags]
  | succ k ih =>
    by_cases zero : s=0
    · simp [zero,bags]
    · have hne : s.toFinset.Nonempty := by simpa using zero
      let a := s.toFinset.max' hne
      have ha : a ∈ s := Multiset.mem_toFinset.mp (Finset.max'_mem _ _)
      have hn : a ≠ 0 := fun h => hz (h ▸ ha)
      have all (v : ℕ) (hv : v∈s) : v ≤ a := Finset.le_max' _ v (Multiset.mem_toFinset.mpr hv)
      let q := s.erase a
      have eq : a ::ₘ q = s := Multiset.cons_erase ha
      obtain ⟨j,he⟩ := Nat.exists_eq_succ_of_ne_zero hn
      change a=j+1 at he
      have hsum : a + q.sum ≤ d := by simpa only [← eq,Multiset.sum_cons] using hd
      have hbound : (a+1)*DivisorSpectrum.count q 1 ≤ t := by
        simpa only [← eq,DivisorSpectrum.count,Multiset.map_cons,Multiset.prod_cons,Nat.choose_one_right] using ht
      have pos := DivisorSpectrum.count_pos q 1
      have div : j+2 ≤ t := by rw [he] at hbound; nlinarith
      have hs' : q.card ≤ k := by rw [← eq,Multiset.card_cons] at hsize; omega
      have hq : q∈bags k (j+1) (d-(j+1)) (t/(j+2)) := by
        apply ih q hs' (fun h => hz (eq ▸ Multiset.mem_cons_of_mem h))
        · intro v hv; rw [← he]; exact all v (eq ▸ Multiset.mem_cons_of_mem hv)
        · omega
        · apply (Nat.le_div_iff_mul_le (by omega)).mpr; rw [Nat.mul_comm,← show a+1=j+2 by omega]; exact hbound
      rw [bags]; apply List.mem_cons_of_mem; apply List.mem_flatMap.mpr
      refine ⟨j,List.mem_range.mpr (lt_min (by have := hmax a ha; omega) (by omega)),?_⟩
      rw [if_pos div]; exact List.mem_map.mpr ⟨q,hq,by rw [← he,eq]⟩

private theorem count_one (s : Multiset ℕ) : DivisorSpectrum.count s 1 = (s.map (fun e => e+1)).prod := by simp [DivisorSpectrum.count]

private theorem signature_bag {n cap D T : ℕ} (hn : 0<n) (small : rho n≤cap)
    (hcap : 1<(cap:ℝ)) (hD : (1-(cap:ℝ)⁻¹)^(D+1) < ((cap:ℝ)⁻¹)^2)
    (hT : 2 + cap*(cap-1)^2 - (cap-1) ≤ T) : DivisorSpectrum.sig n ∈ bags D D D T := by
  let s := DivisorSpectrum.sig n
  have hz : 0 ∉ s := by
    simp only [s,DivisorSpectrum.sig,Multiset.mem_map,Finset.mem_val,not_exists,not_and]
    exact fun p hp => Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp)
  have weight : s.sum ≤ D := Nat.le_of_lt_succ (degree_cut hn (Nat.succ_ne_zero _) hcap hD small)
  apply bags_contain s _ hz _ weight
  · by_cases h : n=1
    · subst n; simp [s,DivisorSpectrum.sig,DivisorSpectrum.count]; have hc : 2≤cap := by exact_mod_cast hcap
      have big : cap-1≤ cap*(cap-1)^2 := by nlinarith [Nat.sub_add_cancel (by omega : 1≤cap),Nat.mul_le_mul_right ((cap-1)^2) hc]
      omega
    have ge : 1<n := by omega
    have r := (compare_cutoff ge hcap).mp small
    have hp : (0:ℝ)<cap-1 := by linarith
    have lo := divisor_bound (inv_pos.mpr hp).le ge
    have raw : (n.divisors.card:ℝ) ≤ 2+(cap:ℝ)*(cap-1)^2-(cap-1) := by
      have both := lo.trans r
      field_simp [hp.ne'] at both
      nlinarith
    have hc : 2≤cap := by exact_mod_cast hcap
    have nat : n.divisors.card + (cap-1) ≤ 2 + cap*(cap-1)^2 := by
      have h' : (n.divisors.card:ℝ) + (↑(cap-1):ℝ) ≤ 2+(cap:ℝ)*(↑(cap-1):ℝ)^2 := by rw [Nat.cast_sub (by omega : 1≤cap),Nat.cast_one]; linarith
      exact_mod_cast h'
    have card : DivisorSpectrum.count s 1 = n.divisors.card := by
      rw [show DivisorSpectrum.count s 1 = _ from (DivisorSpectrum.zeta_power n hn.ne' 1).symm,pow_succ,mul_zeta_apply,pow_one,
        Finset.sum_congr rfl fun d (hd : d ∈ n.divisors) => zeta_apply_ne (Nat.pos_of_mem_divisors hd).ne']; simp
    omega
  · have card (v : Multiset ℕ) (h : 0∉v) : v.card ≤ v.sum := by
      induction v using Multiset.induction_on with
      | empty => simp
      | cons a q ih =>
        have hq := ih (fun hv => h (Multiset.mem_cons_of_mem hv)); have ha : a≠0 := fun e => h (e ▸ Multiset.mem_cons_self _ _)
        simp only [Multiset.card_cons,Multiset.sum_cons]; omega
    exact (card s hz).trans weight
  · intro a ha; exact (Multiset.le_sum_of_mem ha).trans weight
/-- A positive partial sum already excludes a signature at the tested radius. -/
private def comparisonPrefix (s : Multiset ℕ) (a b cutoff : ℕ) : ℤ :=
  b * (∑ i ∈ Finset.range (min cutoff s.sum + 1),
    coefficient s i * (b : ℤ)^i * ((a-b : ℕ) : ℤ)^(s.sum-i)) - a*((a-b : ℕ) : ℤ)^s.sum

private theorem comparisonPrefix_le {n : ℕ} (hn : 0 < n) (a b cutoff : ℕ) :
    comparisonPrefix (DivisorSpectrum.sig n) a b cutoff ≤ comparison (DivisorSpectrum.sig n) a b := by
  unfold comparisonPrefix comparison
  apply sub_le_sub_right
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_mono (Nat.succ_le_succ (min_le_right ..))
  · intro i _ _
    rw [coefficient_correct hn]
    positivity

private abbrev rowValid (cap Q : ℕ) (p : Multiset ℕ × ℕ) : Prop :=
  -- Degree three certifies 2,093 excluded rows and degree eight covers the remaining 251.
  if p.2=0 then 0 < comparisonPrefix p.1 cap 1 3 ∨ 0 < comparisonPrefix p.1 cap 1 8
  else if p.1=0 then p.2=Q
  else 2*Q < 2*p.2-1 ∧ 0 < comparison p.1 (2*p.2-1) (2*Q) ∧ comparison p.1 (2*p.2+1) (2*Q) ≤ 0

private theorem locate (cap Q : ℕ) (hcap : 1<cap) (hq : 0<Q) {n : ℕ} (hn : 0<n) (small : rho n≤cap)
    {p : Multiset ℕ × ℕ} (sig : DivisorSpectrum.sig n=p.1) (ok : rowValid cap Q p) :
    p.2 ≠ 0 ∧ ((2*p.2-1:ℕ):ℝ)/(2*Q) < rho n ∧ rho n ≤ ((2*p.2+1:ℕ):ℝ)/(2*Q) := by
  have nonzero : p.2 ≠ 0 := by
    intro eq
    have bound : 0 < comparisonPrefix (DivisorSpectrum.sig n) cap 1 3 ∨
        0 < comparisonPrefix (DivisorSpectrum.sig n) cap 1 8 := by
      simpa only [rowValid, eq, if_true, sig] using ok
    have invalid : 0 < comparison (DivisorSpectrum.sig n) cap 1 := bound.elim
      (fun h => h.trans_le (comparisonPrefix_le hn cap 1 3))
      (fun h => h.trans_le (comparisonPrefix_le hn cap 1 8))
    exact invalid.not_ge ((compare_positive hn (by decide) hcap).mp (by simpa [rho] using small))
  refine ⟨nonzero,?_⟩
  by_cases empty : p.1=0
  · have key : p.2=Q := by simpa [rowValid,nonzero,empty] using ok
    have sig0 := sig.trans empty
    have one : n=1 := by simpa [DivisorSpectrum.sig,hn.ne'] using sig0
    subst n; rw [key]; unfold rho; rw [radius_one]
    have hp : (0:ℝ)<2*(Q:ℝ) := by positivity
    have a : ((2*Q-1:ℕ):ℝ) = 2*Q-1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    have b : ((2*Q+1:ℕ):ℝ) = 2*Q+1 := by push_cast; ring
    rw [a,b,div_lt_iff₀ hp,le_div_iff₀ hp]; constructor <;> linarith
  · have eq : 2*Q < 2*p.2-1 ∧ 0 < comparison (DivisorSpectrum.sig n) (2*p.2-1) (2*Q) ∧ comparison (DivisorSpectrum.sig n) (2*p.2+1) (2*Q) ≤ 0 := by simpa [sig,rowValid,nonzero,empty] using ok
    have den : 0<2*Q := by omega
    have lower := (compare_positive hn den eq.1).not.mpr (not_le_of_gt eq.2.1)
    have upper := (compare_positive hn den (by omega : 2*Q<2*p.2+1)).mpr eq.2.2
    exact ⟨by simpa [rho] using lt_of_not_ge lower,by simpa [rho] using upper⟩

private theorem table_classifies (cap D T Q : ℕ) (rows : List (Multiset ℕ × ℕ)) (hcap : 1<cap) (hq : 0<Q)
    (hD : (1-(cap:ℝ)⁻¹)^(D+1) < ((cap:ℝ)⁻¹)^2) (hT : 2 + cap*(cap-1)^2 - (cap-1) ≤ T)
    (coverage : rows.map Prod.fst = bags D D D T) (valid : ∀ p ∈ rows, rowValid cap Q p)
    (keys : ∀ p ∈ rows, ∀ q ∈ rows, p.2≠0 → p.2=q.2 → p.1=q.1)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (small : rho m ≤ cap) :
    (rho m = rho n ↔ DivisorSpectrum.sig m = DivisorSpectrum.sig n) := by
  constructor
  · intro h
    have representative (a : ℕ) (ha : 0<a) (hs : rho a≤cap) : ∃ p ∈ rows, DivisorSpectrum.sig a = p.1 := by
      have hb := signature_bag ha hs (by exact_mod_cast hcap) hD hT
      rw [← coverage] at hb; obtain ⟨p,hp,e⟩ := List.mem_map.mp hb; exact ⟨p,hp,e.symm⟩
    obtain ⟨p,hp,sp⟩ := representative m hm small
    have snl : rho n ≤ cap := h ▸ small
    obtain ⟨q,hq',sq⟩ := representative n hn snl
    obtain ⟨np,lp,up⟩ := locate cap Q hcap hq hm small sp (valid _ hp)
    obtain ⟨_,lq,uq⟩ := locate cap Q hcap hq hn snl sq (valid _ hq')
    have ord (a b : ℕ) (hab : a<b) : ((2*a+1:ℕ):ℝ)/(2*Q) ≤ ((2*b-1:ℕ):ℝ)/(2*Q) := by
      apply div_le_div_of_nonneg_right _ (by positivity); exact_mod_cast (show 2*a+1 ≤ 2*b-1 by omega)
    have equal : p.2=q.2 := by
      by_contra neq; rcases lt_or_gt_of_ne neq with hl|hl
      · exact lq.not_ge ((h ▸ up).trans (ord _ _ hl))
      · exact lp.not_ge ((h.symm ▸ uq).trans (ord _ _ hl))
    exact sp.trans ((keys p hp q hq' np equal).trans sq.symm)
  · intro sig; exact congrArg ENNReal.toReal (DivisorSpectrum.same_radius hm hn ((DivisorSpectrum.spectrum_identifies_signature m n hm hn).mpr sig))
private def block10_0 : List (Multiset ℕ × ℕ) := [
  (0, 1000000),
  ((1 ::ₘ 0), 1618034),
  ((1 ::ₘ 1 ::ₘ 0), 2205569),
  ((1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 2937956),
  ((1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 3882534),
  ((1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 5112988),
  ((1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 6721549),
  ((1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 8827578),
  ((1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((2 ::ₘ 0), 2000000),
  ((2 ::ₘ 1 ::ₘ 0), 2671700),
  ((2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 3533920),
  ((2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 4655387),
  ((2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 6120667),
  ((2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 8038633)]

private def block10_1 : List (Multiset ℕ × ℕ) := [
  ((2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((2 ::ₘ 2 ::ₘ 0), 3218777),
  ((2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 4241338),
  ((2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 5576513),
  ((2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 7323696),
  ((2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 9612319),
  ((2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 5083900),
  ((2 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 6675956),
  ((2 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 8761023),
  ((2 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((2 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 7989392)]

private def block10_2 : List (Multiset ℕ × ℕ) := [
  ((2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((3 ::ₘ 0), 2324718),
  ((3 ::ₘ 1 ::ₘ 0), 3080323),
  ((3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 4060026),
  ((3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 5338643),
  ((3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 7011480),
  ((3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 9202471),
  ((3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((3 ::ₘ 2 ::ₘ 0), 3702274),
  ((3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 4867834)]

private def block10_3 : List (Multiset ℕ × ℕ) := [
  ((3 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 6392255),
  ((3 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 8388508),
  ((3 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((3 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((3 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((3 ::ₘ 2 ::ₘ 2 ::ₘ 0), 5831467),
  ((3 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 7650794),
  ((3 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((3 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((3 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((3 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 9155056),
  ((3 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((3 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((3 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((3 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((3 ::ₘ 3 ::ₘ 0), 4254229)]

private def block10_4 : List (Multiset ℕ × ℕ) := [
  ((3 ::ₘ 3 ::ₘ 1 ::ₘ 0), 5584881),
  ((3 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 7326867),
  ((3 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 9609019),
  ((3 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((3 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((3 ::ₘ 3 ::ₘ 2 ::ₘ 0), 6687903),
  ((3 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 8768233),
  ((3 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((3 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((3 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((3 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((3 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((3 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((3 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((3 ::ₘ 3 ::ₘ 3 ::ₘ 0), 7669583),
  ((3 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0)]

private def block10_5 : List (Multiset ℕ × ℕ) := [
  ((3 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((3 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((3 ::ₘ 3 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((3 ::ₘ 3 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((3 ::ₘ 3 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((3 ::ₘ 3 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((4 ::ₘ 0), 2618034),
  ((4 ::ₘ 1 ::ₘ 0), 3453411),
  ((4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 4541561),
  ((4 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 5964125),
  ((4 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 7826599),
  ((4 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((4 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0)]

private def block10_6 : List (Multiset ℕ × ℕ) := [
  ((4 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((4 ::ₘ 2 ::ₘ 0), 4145304),
  ((4 ::ₘ 2 ::ₘ 1 ::ₘ 0), 5442127),
  ((4 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 7139666),
  ((4 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 9363464),
  ((4 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((4 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((4 ::ₘ 2 ::ₘ 2 ::ₘ 0), 6517362),
  ((4 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 8544523),
  ((4 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((4 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((4 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((4 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((4 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((4 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((4 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0)]

private def block10_7 : List (Multiset ℕ × ℕ) := [
  ((4 ::ₘ 3 ::ₘ 0), 4761048),
  ((4 ::ₘ 3 ::ₘ 1 ::ₘ 0), 6243012),
  ((4 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 8184015),
  ((4 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((4 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((4 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((4 ::ₘ 3 ::ₘ 2 ::ₘ 0), 7474450),
  ((4 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 9793537),
  ((4 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((4 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((4 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((4 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((4 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((4 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((4 ::ₘ 3 ::ₘ 3 ::ₘ 0), 8571883),
  ((4 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0)]

private def block10_8 : List (Multiset ℕ × ℕ) := [
  ((4 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((4 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((4 ::ₘ 3 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((4 ::ₘ 3 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((4 ::ₘ 3 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((4 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((4 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((4 ::ₘ 4 ::ₘ 0), 5327313),
  ((4 ::ₘ 4 ::ₘ 1 ::ₘ 0), 6978910),
  ((4 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 9142700),
  ((4 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((4 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((4 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((4 ::ₘ 4 ::ₘ 2 ::ₘ 0), 8354254),
  ((4 ::ₘ 4 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((4 ::ₘ 4 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0)]

private def block10_9 : List (Multiset ℕ × ℕ) := [
  ((4 ::ₘ 4 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((4 ::ₘ 4 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((4 ::ₘ 4 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((4 ::ₘ 4 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((4 ::ₘ 4 ::ₘ 3 ::ₘ 0), 9581409),
  ((4 ::ₘ 4 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((4 ::ₘ 4 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((4 ::ₘ 4 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((4 ::ₘ 4 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((4 ::ₘ 4 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((4 ::ₘ 4 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((4 ::ₘ 4 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((4 ::ₘ 4 ::ₘ 4 ::ₘ 0), 0),
  ((4 ::ₘ 4 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((4 ::ₘ 4 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((4 ::ₘ 4 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0)]

private def block10_10 : List (Multiset ℕ × ℕ) := [
  ((4 ::ₘ 4 ::ₘ 4 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((4 ::ₘ 4 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((4 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ 0), 0),
  ((5 ::ₘ 0), 2890551),
  ((5 ::ₘ 1 ::ₘ 0), 3801645),
  ((5 ::ₘ 1 ::ₘ 1 ::ₘ 0), 4991367),
  ((5 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 6548201),
  ((5 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 8587289),
  ((5 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 2 ::ₘ 0), 4559568),
  ((5 ::ₘ 2 ::ₘ 1 ::ₘ 0), 5978998),
  ((5 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 7837912),
  ((5 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0)]

private def block10_11 : List (Multiset ℕ × ℕ) := [
  ((5 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 2 ::ₘ 2 ::ₘ 0), 7158853),
  ((5 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 9379721),
  ((5 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((5 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((5 ::ₘ 3 ::ₘ 0), 5235528),
  ((5 ::ₘ 3 ::ₘ 1 ::ₘ 0), 6858731),
  ((5 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 8985267),
  ((5 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 3 ::ₘ 2 ::ₘ 0), 8210518)]

private def block10_12 : List (Multiset ℕ × ℕ) := [
  ((5 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((5 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((5 ::ₘ 3 ::ₘ 3 ::ₘ 0), 9416703),
  ((5 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 3 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((5 ::ₘ 3 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((5 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 4 ::ₘ 0), 5857951),
  ((5 ::ₘ 4 ::ₘ 1 ::ₘ 0), 7667882)]

private def block10_13 : List (Multiset ℕ × ℕ) := [
  ((5 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 4 ::ₘ 2 ::ₘ 0), 9178105),
  ((5 ::ₘ 4 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 4 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 4 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 4 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((5 ::ₘ 4 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((5 ::ₘ 4 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 4 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 4 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((5 ::ₘ 4 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 4 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((5 ::ₘ 4 ::ₘ 4 ::ₘ 0), 0)]

private def block10_14 : List (Multiset ℕ × ℕ) := [
  ((5 ::ₘ 4 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 4 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 4 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((5 ::ₘ 4 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((5 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ 0), 0),
  ((5 ::ₘ 5 ::ₘ 0), 6441687),
  ((5 ::ₘ 5 ::ₘ 1 ::ₘ 0), 8425945),
  ((5 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 5 ::ₘ 2 ::ₘ 0), 0),
  ((5 ::ₘ 5 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 5 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 5 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((5 ::ₘ 5 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 5 ::ₘ 3 ::ₘ 0), 0)]

private def block10_15 : List (Multiset ℕ × ℕ) := [
  ((5 ::ₘ 5 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 5 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 5 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((5 ::ₘ 5 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((5 ::ₘ 5 ::ₘ 4 ::ₘ 0), 0),
  ((5 ::ₘ 5 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 5 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 5 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((5 ::ₘ 5 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((5 ::ₘ 5 ::ₘ 5 ::ₘ 0), 0),
  ((5 ::ₘ 5 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((5 ::ₘ 5 ::ₘ 5 ::ₘ 2 ::ₘ 0), 0),
  ((6 ::ₘ 0), 3147899),
  ((6 ::ₘ 1 ::ₘ 0), 4131181),
  ((6 ::ₘ 1 ::ₘ 1 ::ₘ 0), 5417038),
  ((6 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 7100632)]

private def block10_16 : List (Multiset ℕ × ℕ) := [
  ((6 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 9306275),
  ((6 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 2 ::ₘ 0), 4951969),
  ((6 ::ₘ 2 ::ₘ 1 ::ₘ 0), 6487266),
  ((6 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 8498472),
  ((6 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 2 ::ₘ 2 ::ₘ 0), 7766291),
  ((6 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((6 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0)]

private def block10_17 : List (Multiset ℕ × ℕ) := [
  ((6 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((6 ::ₘ 3 ::ₘ 0), 5685296),
  ((6 ::ₘ 3 ::ₘ 1 ::ₘ 0), 7441930),
  ((6 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 9743581),
  ((6 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 3 ::ₘ 2 ::ₘ 0), 8907785),
  ((6 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((6 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((6 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((6 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0)]

private def block10_18 : List (Multiset ℕ × ℕ) := [
  ((6 ::ₘ 3 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((6 ::ₘ 3 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((6 ::ₘ 4 ::ₘ 0), 6361269),
  ((6 ::ₘ 4 ::ₘ 1 ::ₘ 0), 8320791),
  ((6 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 4 ::ₘ 2 ::ₘ 0), 9958866),
  ((6 ::ₘ 4 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 4 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 4 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((6 ::ₘ 4 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((6 ::ₘ 4 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 4 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0)]

private def block10_19 : List (Multiset ℕ × ℕ) := [
  ((6 ::ₘ 4 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((6 ::ₘ 4 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((6 ::ₘ 4 ::ₘ 4 ::ₘ 0), 0),
  ((6 ::ₘ 4 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 4 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 4 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((6 ::ₘ 4 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((6 ::ₘ 5 ::ₘ 0), 6995682),
  ((6 ::ₘ 5 ::ₘ 1 ::ₘ 0), 9144673),
  ((6 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 5 ::ₘ 2 ::ₘ 0), 0),
  ((6 ::ₘ 5 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 5 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 5 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0)]

private def block10_20 : List (Multiset ℕ × ℕ) := [
  ((6 ::ₘ 5 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 5 ::ₘ 3 ::ₘ 0), 0),
  ((6 ::ₘ 5 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 5 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 5 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((6 ::ₘ 5 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((6 ::ₘ 5 ::ₘ 4 ::ₘ 0), 0),
  ((6 ::ₘ 5 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 5 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((6 ::ₘ 5 ::ₘ 5 ::ₘ 0), 0),
  ((6 ::ₘ 5 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 5 ::ₘ 5 ::ₘ 2 ::ₘ 0), 0),
  ((6 ::ₘ 6 ::ₘ 0), 7598080),
  ((6 ::ₘ 6 ::ₘ 1 ::ₘ 0), 9926161),
  ((6 ::ₘ 6 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 6 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0)]

private def block10_21 : List (Multiset ℕ × ℕ) := [
  ((6 ::ₘ 6 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 6 ::ₘ 2 ::ₘ 0), 0),
  ((6 ::ₘ 6 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 6 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 6 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((6 ::ₘ 6 ::ₘ 3 ::ₘ 0), 0),
  ((6 ::ₘ 6 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 6 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 6 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((6 ::ₘ 6 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((6 ::ₘ 6 ::ₘ 4 ::ₘ 0), 0),
  ((6 ::ₘ 6 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 6 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((6 ::ₘ 6 ::ₘ 5 ::ₘ 0), 0),
  ((6 ::ₘ 6 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((6 ::ₘ 6 ::ₘ 6 ::ₘ 0), 0)]

private def block10_22 : List (Multiset ℕ × ℕ) := [
  ((6 ::ₘ 6 ::ₘ 6 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 0), 3393508),
  ((7 ::ₘ 1 ::ₘ 0), 4445956),
  ((7 ::ₘ 1 ::ₘ 1 ::ₘ 0), 5823512),
  ((7 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 7627806),
  ((7 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 9991910),
  ((7 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 2 ::ₘ 0), 5326988),
  ((7 ::ₘ 2 ::ₘ 1 ::ₘ 0), 6972699),
  ((7 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 9128885),
  ((7 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 2 ::ₘ 2 ::ₘ 0), 8346478),
  ((7 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0)]

private def block10_23 : List (Multiset ℕ × ℕ) := [
  ((7 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((7 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((7 ::ₘ 3 ::ₘ 0), 6115342),
  ((7 ::ₘ 3 ::ₘ 1 ::ₘ 0), 7999108),
  ((7 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 3 ::ₘ 2 ::ₘ 0), 9573943),
  ((7 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((7 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0)]

private def block10_24 : List (Multiset ℕ × ℕ) := [
  ((7 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((7 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 3 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((7 ::ₘ 3 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((7 ::ₘ 4 ::ₘ 0), 6842726),
  ((7 ::ₘ 4 ::ₘ 1 ::ₘ 0), 8944792),
  ((7 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((7 ::ₘ 4 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 4 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 4 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((7 ::ₘ 4 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0)]

private def block10_25 : List (Multiset ℕ × ℕ) := [
  ((7 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((7 ::ₘ 4 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 4 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 4 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((7 ::ₘ 4 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((7 ::ₘ 4 ::ₘ 4 ::ₘ 0), 0),
  ((7 ::ₘ 4 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 4 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 4 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((7 ::ₘ 4 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((7 ::ₘ 5 ::ₘ 0), 7525831),
  ((7 ::ₘ 5 ::ₘ 1 ::ₘ 0), 9831826),
  ((7 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 5 ::ₘ 2 ::ₘ 0), 0)]

private def block10_26 : List (Multiset ℕ × ℕ) := [
  ((7 ::ₘ 5 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 5 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 5 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((7 ::ₘ 5 ::ₘ 3 ::ₘ 0), 0),
  ((7 ::ₘ 5 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 5 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 5 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((7 ::ₘ 5 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((7 ::ₘ 5 ::ₘ 4 ::ₘ 0), 0),
  ((7 ::ₘ 5 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 5 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((7 ::ₘ 5 ::ₘ 5 ::ₘ 0), 0),
  ((7 ::ₘ 5 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 6 ::ₘ 0), 8174766),
  ((7 ::ₘ 6 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 6 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0)]

private def block10_27 : List (Multiset ℕ × ℕ) := [
  ((7 ::ₘ 6 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 6 ::ₘ 2 ::ₘ 0), 0),
  ((7 ::ₘ 6 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 6 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 6 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((7 ::ₘ 6 ::ₘ 3 ::ₘ 0), 0),
  ((7 ::ₘ 6 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 6 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((7 ::ₘ 6 ::ₘ 4 ::ₘ 0), 0),
  ((7 ::ₘ 6 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 6 ::ₘ 5 ::ₘ 0), 0),
  ((7 ::ₘ 6 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 6 ::ₘ 6 ::ₘ 0), 0),
  ((7 ::ₘ 6 ::ₘ 6 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 7 ::ₘ 0), 8796225),
  ((7 ::ₘ 7 ::ₘ 1 ::ₘ 0), 0)]

private def block10_28 : List (Multiset ℕ × ℕ) := [
  ((7 ::ₘ 7 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 7 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 7 ::ₘ 2 ::ₘ 0), 0),
  ((7 ::ₘ 7 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 7 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 7 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((7 ::ₘ 7 ::ₘ 3 ::ₘ 0), 0),
  ((7 ::ₘ 7 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 7 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((7 ::ₘ 7 ::ₘ 4 ::ₘ 0), 0),
  ((7 ::ₘ 7 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 7 ::ₘ 5 ::ₘ 0), 0),
  ((7 ::ₘ 7 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((7 ::ₘ 7 ::ₘ 6 ::ₘ 0), 0),
  ((7 ::ₘ 7 ::ₘ 7 ::ₘ 0), 0),
  ((8 ::ₘ 0), 3629658)]

private def block10_29 : List (Multiset ℕ × ℕ) := [
  ((8 ::ₘ 1 ::ₘ 0), 4748674),
  ((8 ::ₘ 1 ::ₘ 1 ::ₘ 0), 6214217),
  ((8 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 8134178),
  ((8 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 2 ::ₘ 0), 5687734),
  ((8 ::ₘ 2 ::ₘ 1 ::ₘ 0), 7439324),
  ((8 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 9734424),
  ((8 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 2 ::ₘ 2 ::ₘ 0), 8904173),
  ((8 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0)]

private def block10_30 : List (Multiset ℕ × ℕ) := [
  ((8 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((8 ::ₘ 3 ::ₘ 0), 6529144),
  ((8 ::ₘ 3 ::ₘ 1 ::ₘ 0), 8534812),
  ((8 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((8 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((8 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((8 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 3 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0)]

private def block10_31 : List (Multiset ℕ × ℕ) := [
  ((8 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((8 ::ₘ 4 ::ₘ 0), 7306141),
  ((8 ::ₘ 4 ::ₘ 1 ::ₘ 0), 9544902),
  ((8 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((8 ::ₘ 4 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 4 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 4 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((8 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((8 ::ₘ 4 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 4 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 4 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((8 ::ₘ 4 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((8 ::ₘ 4 ::ₘ 4 ::ₘ 0), 0)]

private def block10_32 : List (Multiset ℕ × ℕ) := [
  ((8 ::ₘ 4 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 4 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((8 ::ₘ 5 ::ₘ 0), 8036268),
  ((8 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 5 ::ₘ 2 ::ₘ 0), 0),
  ((8 ::ₘ 5 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 5 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 5 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((8 ::ₘ 5 ::ₘ 3 ::ₘ 0), 0),
  ((8 ::ₘ 5 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 5 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((8 ::ₘ 5 ::ₘ 4 ::ₘ 0), 0),
  ((8 ::ₘ 5 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 5 ::ₘ 5 ::ₘ 0), 0)]

private def block10_33 : List (Multiset ℕ × ℕ) := [
  ((8 ::ₘ 5 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 6 ::ₘ 0), 8730173),
  ((8 ::ₘ 6 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 6 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 6 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 6 ::ₘ 2 ::ₘ 0), 0),
  ((8 ::ₘ 6 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 6 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 6 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((8 ::ₘ 6 ::ₘ 3 ::ₘ 0), 0),
  ((8 ::ₘ 6 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 6 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((8 ::ₘ 6 ::ₘ 4 ::ₘ 0), 0),
  ((8 ::ₘ 6 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 6 ::ₘ 5 ::ₘ 0), 0),
  ((8 ::ₘ 6 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0)]

private def block10_34 : List (Multiset ℕ × ℕ) := [
  ((8 ::ₘ 6 ::ₘ 6 ::ₘ 0), 0),
  ((8 ::ₘ 7 ::ₘ 0), 9394919),
  ((8 ::ₘ 7 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 7 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 7 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 7 ::ₘ 2 ::ₘ 0), 0),
  ((8 ::ₘ 7 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 7 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((8 ::ₘ 7 ::ₘ 3 ::ₘ 0), 0),
  ((8 ::ₘ 7 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 7 ::ₘ 4 ::ₘ 0), 0),
  ((8 ::ₘ 7 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 7 ::ₘ 5 ::ₘ 0), 0),
  ((8 ::ₘ 7 ::ₘ 6 ::ₘ 0), 0),
  ((8 ::ₘ 7 ::ₘ 7 ::ₘ 0), 0),
  ((8 ::ₘ 8 ::ₘ 0), 0)]

private def block10_35 : List (Multiset ℕ × ℕ) := [
  ((8 ::ₘ 8 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 8 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 8 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 8 ::ₘ 2 ::ₘ 0), 0),
  ((8 ::ₘ 8 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 8 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((8 ::ₘ 8 ::ₘ 3 ::ₘ 0), 0),
  ((8 ::ₘ 8 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((8 ::ₘ 8 ::ₘ 4 ::ₘ 0), 0),
  ((8 ::ₘ 8 ::ₘ 5 ::ₘ 0), 0),
  ((8 ::ₘ 8 ::ₘ 6 ::ₘ 0), 0),
  ((8 ::ₘ 8 ::ₘ 7 ::ₘ 0), 0),
  ((8 ::ₘ 8 ::ₘ 8 ::ₘ 0), 0),
  ((9 ::ₘ 0), 3857958),
  ((9 ::ₘ 1 ::ₘ 0), 5041287),
  ((9 ::ₘ 1 ::ₘ 1 ::ₘ 0), 6591651)]

private def block10_36 : List (Multiset ℕ × ℕ) := [
  ((9 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 8623008),
  ((9 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 2 ::ₘ 0), 6036470),
  ((9 ::ₘ 2 ::ₘ 1 ::ₘ 0), 7890085),
  ((9 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 2 ::ₘ 2 ::ₘ 0), 9442866),
  ((9 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((9 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 3 ::ₘ 0), 6929245)]

private def block10_37 : List (Multiset ℕ × ℕ) := [
  ((9 ::ₘ 3 ::ₘ 1 ::ₘ 0), 9052375),
  ((9 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((9 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((9 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((9 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 3 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((9 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((9 ::ₘ 4 ::ₘ 0), 7754313),
  ((9 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0)]

private def block10_38 : List (Multiset ℕ × ℕ) := [
  ((9 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((9 ::ₘ 4 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 4 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 4 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((9 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((9 ::ₘ 4 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 4 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 4 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((9 ::ₘ 4 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((9 ::ₘ 4 ::ₘ 4 ::ₘ 0), 0),
  ((9 ::ₘ 4 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 4 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((9 ::ₘ 5 ::ₘ 0), 8530030)]

private def block10_39 : List (Multiset ℕ × ℕ) := [
  ((9 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 5 ::ₘ 2 ::ₘ 0), 0),
  ((9 ::ₘ 5 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 5 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 5 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((9 ::ₘ 5 ::ₘ 3 ::ₘ 0), 0),
  ((9 ::ₘ 5 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 5 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((9 ::ₘ 5 ::ₘ 4 ::ₘ 0), 0),
  ((9 ::ₘ 5 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 5 ::ₘ 5 ::ₘ 0), 0),
  ((9 ::ₘ 5 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 6 ::ₘ 0), 9267561),
  ((9 ::ₘ 6 ::ₘ 1 ::ₘ 0), 0)]

private def block10_40 : List (Multiset ℕ × ℕ) := [
  ((9 ::ₘ 6 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 6 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 6 ::ₘ 2 ::ₘ 0), 0),
  ((9 ::ₘ 6 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 6 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((9 ::ₘ 6 ::ₘ 3 ::ₘ 0), 0),
  ((9 ::ₘ 6 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 6 ::ₘ 4 ::ₘ 0), 0),
  ((9 ::ₘ 6 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 6 ::ₘ 5 ::ₘ 0), 0),
  ((9 ::ₘ 6 ::ₘ 6 ::ₘ 0), 0),
  ((9 ::ₘ 7 ::ₘ 0), 9974317),
  ((9 ::ₘ 7 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 7 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 7 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 7 ::ₘ 2 ::ₘ 0), 0)]

private def block10_41 : List (Multiset ℕ × ℕ) := [
  ((9 ::ₘ 7 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 7 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((9 ::ₘ 7 ::ₘ 3 ::ₘ 0), 0),
  ((9 ::ₘ 7 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 7 ::ₘ 4 ::ₘ 0), 0),
  ((9 ::ₘ 7 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 7 ::ₘ 5 ::ₘ 0), 0),
  ((9 ::ₘ 7 ::ₘ 6 ::ₘ 0), 0),
  ((9 ::ₘ 7 ::ₘ 7 ::ₘ 0), 0),
  ((9 ::ₘ 8 ::ₘ 0), 0),
  ((9 ::ₘ 8 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 8 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 8 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 8 ::ₘ 2 ::ₘ 0), 0),
  ((9 ::ₘ 8 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 8 ::ₘ 3 ::ₘ 0), 0)]

private def block10_42 : List (Multiset ℕ × ℕ) := [
  ((9 ::ₘ 8 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 8 ::ₘ 4 ::ₘ 0), 0),
  ((9 ::ₘ 8 ::ₘ 5 ::ₘ 0), 0),
  ((9 ::ₘ 8 ::ₘ 6 ::ₘ 0), 0),
  ((9 ::ₘ 8 ::ₘ 7 ::ₘ 0), 0),
  ((9 ::ₘ 9 ::ₘ 0), 0),
  ((9 ::ₘ 9 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 9 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 9 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 9 ::ₘ 2 ::ₘ 0), 0),
  ((9 ::ₘ 9 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 9 ::ₘ 3 ::ₘ 0), 0),
  ((9 ::ₘ 9 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((9 ::ₘ 9 ::ₘ 4 ::ₘ 0), 0),
  ((9 ::ₘ 9 ::ₘ 5 ::ₘ 0), 0),
  ((9 ::ₘ 9 ::ₘ 6 ::ₘ 0), 0)]

private def block10_43 : List (Multiset ℕ × ℕ) := [
  ((9 ::ₘ 9 ::ₘ 7 ::ₘ 0), 0),
  ((10 ::ₘ 0), 4079596),
  ((10 ::ₘ 1 ::ₘ 0), 5325260),
  ((10 ::ₘ 1 ::ₘ 1 ::ₘ 0), 6957702),
  ((10 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 9096766),
  ((10 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 2 ::ₘ 0), 6374905),
  ((10 ::ₘ 2 ::ₘ 1 ::ₘ 0), 8327214),
  ((10 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 2 ::ₘ 2 ::ₘ 0), 9965209),
  ((10 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0)]

private def block10_44 : List (Multiset ℕ × ℕ) := [
  ((10 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((10 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 3 ::ₘ 0), 7317573),
  ((10 ::ₘ 3 ::ₘ 1 ::ₘ 0), 9554330),
  ((10 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((10 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((10 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((10 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0)]

private def block10_45 : List (Multiset ℕ × ℕ) := [
  ((10 ::ₘ 3 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((10 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((10 ::ₘ 4 ::ₘ 0), 8189369),
  ((10 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((10 ::ₘ 4 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 4 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 4 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((10 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((10 ::ₘ 4 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 4 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((10 ::ₘ 4 ::ₘ 4 ::ₘ 0), 0),
  ((10 ::ₘ 4 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 5 ::ₘ 0), 9009430)]

private def block10_46 : List (Multiset ℕ × ℕ) := [
  ((10 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 5 ::ₘ 2 ::ₘ 0), 0),
  ((10 ::ₘ 5 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 5 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 5 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((10 ::ₘ 5 ::ₘ 3 ::ₘ 0), 0),
  ((10 ::ₘ 5 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 5 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((10 ::ₘ 5 ::ₘ 4 ::ₘ 0), 0),
  ((10 ::ₘ 5 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 5 ::ₘ 5 ::ₘ 0), 0),
  ((10 ::ₘ 5 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 6 ::ₘ 0), 9789412),
  ((10 ::ₘ 6 ::ₘ 1 ::ₘ 0), 0)]

private def block10_47 : List (Multiset ℕ × ℕ) := [
  ((10 ::ₘ 6 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 6 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 6 ::ₘ 2 ::ₘ 0), 0),
  ((10 ::ₘ 6 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 6 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((10 ::ₘ 6 ::ₘ 3 ::ₘ 0), 0),
  ((10 ::ₘ 6 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 6 ::ₘ 4 ::ₘ 0), 0),
  ((10 ::ₘ 6 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 6 ::ₘ 5 ::ₘ 0), 0),
  ((10 ::ₘ 6 ::ₘ 6 ::ₘ 0), 0),
  ((10 ::ₘ 7 ::ₘ 0), 0),
  ((10 ::ₘ 7 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 7 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 7 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 7 ::ₘ 2 ::ₘ 0), 0)]

private def block10_48 : List (Multiset ℕ × ℕ) := [
  ((10 ::ₘ 7 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 7 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((10 ::ₘ 7 ::ₘ 3 ::ₘ 0), 0),
  ((10 ::ₘ 7 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 7 ::ₘ 4 ::ₘ 0), 0),
  ((10 ::ₘ 7 ::ₘ 5 ::ₘ 0), 0),
  ((10 ::ₘ 7 ::ₘ 6 ::ₘ 0), 0),
  ((10 ::ₘ 7 ::ₘ 7 ::ₘ 0), 0),
  ((10 ::ₘ 8 ::ₘ 0), 0),
  ((10 ::ₘ 8 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 8 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 8 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 8 ::ₘ 2 ::ₘ 0), 0),
  ((10 ::ₘ 8 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 8 ::ₘ 3 ::ₘ 0), 0),
  ((10 ::ₘ 8 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0)]

private def block10_49 : List (Multiset ℕ × ℕ) := [
  ((10 ::ₘ 8 ::ₘ 4 ::ₘ 0), 0),
  ((10 ::ₘ 8 ::ₘ 5 ::ₘ 0), 0),
  ((10 ::ₘ 8 ::ₘ 6 ::ₘ 0), 0),
  ((10 ::ₘ 8 ::ₘ 7 ::ₘ 0), 0),
  ((10 ::ₘ 9 ::ₘ 0), 0),
  ((10 ::ₘ 9 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 9 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 9 ::ₘ 2 ::ₘ 0), 0),
  ((10 ::ₘ 9 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 9 ::ₘ 3 ::ₘ 0), 0),
  ((10 ::ₘ 9 ::ₘ 4 ::ₘ 0), 0),
  ((10 ::ₘ 9 ::ₘ 5 ::ₘ 0), 0),
  ((10 ::ₘ 9 ::ₘ 6 ::ₘ 0), 0),
  ((10 ::ₘ 10 ::ₘ 0), 0),
  ((10 ::ₘ 10 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 10 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0)]

private def block10_50 : List (Multiset ℕ × ℕ) := [
  ((10 ::ₘ 10 ::ₘ 2 ::ₘ 0), 0),
  ((10 ::ₘ 10 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((10 ::ₘ 10 ::ₘ 3 ::ₘ 0), 0),
  ((10 ::ₘ 10 ::ₘ 4 ::ₘ 0), 0),
  ((10 ::ₘ 10 ::ₘ 5 ::ₘ 0), 0),
  ((11 ::ₘ 0), 4295480),
  ((11 ::ₘ 1 ::ₘ 0), 5601728),
  ((11 ::ₘ 1 ::ₘ 1 ::ₘ 0), 7313841),
  ((11 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 9557381),
  ((11 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 2 ::ₘ 0), 6704370),
  ((11 ::ₘ 2 ::ₘ 1 ::ₘ 0), 8752453),
  ((11 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0)]

private def block10_51 : List (Multiset ℕ × ℕ) := [
  ((11 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((11 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((11 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 3 ::ₘ 0), 7695632),
  ((11 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((11 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((11 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0)]

private def block10_52 : List (Multiset ℕ × ℕ) := [
  ((11 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 3 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((11 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((11 ::ₘ 4 ::ₘ 0), 8612971),
  ((11 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((11 ::ₘ 4 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 4 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 4 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((11 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((11 ::ₘ 4 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 4 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((11 ::ₘ 4 ::ₘ 4 ::ₘ 0), 0)]

private def block10_53 : List (Multiset ℕ × ℕ) := [
  ((11 ::ₘ 4 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 5 ::ₘ 0), 9476275),
  ((11 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 5 ::ₘ 2 ::ₘ 0), 0),
  ((11 ::ₘ 5 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 5 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((11 ::ₘ 5 ::ₘ 3 ::ₘ 0), 0),
  ((11 ::ₘ 5 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 5 ::ₘ 4 ::ₘ 0), 0),
  ((11 ::ₘ 5 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 5 ::ₘ 5 ::ₘ 0), 0),
  ((11 ::ₘ 6 ::ₘ 0), 0),
  ((11 ::ₘ 6 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 6 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0)]

private def block10_54 : List (Multiset ℕ × ℕ) := [
  ((11 ::ₘ 6 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 6 ::ₘ 2 ::ₘ 0), 0),
  ((11 ::ₘ 6 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 6 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((11 ::ₘ 6 ::ₘ 3 ::ₘ 0), 0),
  ((11 ::ₘ 6 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 6 ::ₘ 4 ::ₘ 0), 0),
  ((11 ::ₘ 6 ::ₘ 5 ::ₘ 0), 0),
  ((11 ::ₘ 6 ::ₘ 6 ::ₘ 0), 0),
  ((11 ::ₘ 7 ::ₘ 0), 0),
  ((11 ::ₘ 7 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 7 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 7 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 7 ::ₘ 2 ::ₘ 0), 0),
  ((11 ::ₘ 7 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 7 ::ₘ 3 ::ₘ 0), 0)]

private def block10_55 : List (Multiset ℕ × ℕ) := [
  ((11 ::ₘ 7 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 7 ::ₘ 4 ::ₘ 0), 0),
  ((11 ::ₘ 7 ::ₘ 5 ::ₘ 0), 0),
  ((11 ::ₘ 7 ::ₘ 6 ::ₘ 0), 0),
  ((11 ::ₘ 7 ::ₘ 7 ::ₘ 0), 0),
  ((11 ::ₘ 8 ::ₘ 0), 0),
  ((11 ::ₘ 8 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 8 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 8 ::ₘ 2 ::ₘ 0), 0),
  ((11 ::ₘ 8 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 8 ::ₘ 3 ::ₘ 0), 0),
  ((11 ::ₘ 8 ::ₘ 4 ::ₘ 0), 0),
  ((11 ::ₘ 8 ::ₘ 5 ::ₘ 0), 0),
  ((11 ::ₘ 8 ::ₘ 6 ::ₘ 0), 0),
  ((11 ::ₘ 9 ::ₘ 0), 0),
  ((11 ::ₘ 9 ::ₘ 1 ::ₘ 0), 0)]

private def block10_56 : List (Multiset ℕ × ℕ) := [
  ((11 ::ₘ 9 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 9 ::ₘ 2 ::ₘ 0), 0),
  ((11 ::ₘ 9 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 9 ::ₘ 3 ::ₘ 0), 0),
  ((11 ::ₘ 9 ::ₘ 4 ::ₘ 0), 0),
  ((11 ::ₘ 9 ::ₘ 5 ::ₘ 0), 0),
  ((11 ::ₘ 10 ::ₘ 0), 0),
  ((11 ::ₘ 10 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 10 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 10 ::ₘ 2 ::ₘ 0), 0),
  ((11 ::ₘ 10 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 10 ::ₘ 3 ::ₘ 0), 0),
  ((11 ::ₘ 10 ::ₘ 4 ::ₘ 0), 0),
  ((11 ::ₘ 10 ::ₘ 5 ::ₘ 0), 0),
  ((11 ::ₘ 11 ::ₘ 0), 0),
  ((11 ::ₘ 11 ::ₘ 1 ::ₘ 0), 0)]

private def block10_57 : List (Multiset ℕ × ℕ) := [
  ((11 ::ₘ 11 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((11 ::ₘ 11 ::ₘ 2 ::ₘ 0), 0),
  ((11 ::ₘ 11 ::ₘ 3 ::ₘ 0), 0),
  ((11 ::ₘ 11 ::ₘ 4 ::ₘ 0), 0),
  ((12 ::ₘ 0), 4506323),
  ((12 ::ₘ 1 ::ₘ 0), 5871592),
  ((12 ::ₘ 1 ::ₘ 1 ::ₘ 0), 7661237),
  ((12 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 2 ::ₘ 0), 7025924),
  ((12 ::ₘ 2 ::ₘ 1 ::ₘ 0), 9167194),
  ((12 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0)]

private def block10_58 : List (Multiset ℕ × ℕ) := [
  ((12 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((12 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 3 ::ₘ 0), 8064623),
  ((12 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((12 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((12 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((12 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 3 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((12 ::ₘ 4 ::ₘ 0), 9026449)]

private def block10_59 : List (Multiset ℕ × ℕ) := [
  ((12 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((12 ::ₘ 4 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 4 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 4 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((12 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((12 ::ₘ 4 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 4 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((12 ::ₘ 4 ::ₘ 4 ::ₘ 0), 0),
  ((12 ::ₘ 4 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 5 ::ₘ 0), 9932013),
  ((12 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0)]

private def block10_60 : List (Multiset ℕ × ℕ) := [
  ((12 ::ₘ 5 ::ₘ 2 ::ₘ 0), 0),
  ((12 ::ₘ 5 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 5 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((12 ::ₘ 5 ::ₘ 3 ::ₘ 0), 0),
  ((12 ::ₘ 5 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 5 ::ₘ 4 ::ₘ 0), 0),
  ((12 ::ₘ 5 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 5 ::ₘ 5 ::ₘ 0), 0),
  ((12 ::ₘ 6 ::ₘ 0), 0),
  ((12 ::ₘ 6 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 6 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 6 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 6 ::ₘ 2 ::ₘ 0), 0),
  ((12 ::ₘ 6 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 6 ::ₘ 3 ::ₘ 0), 0),
  ((12 ::ₘ 6 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0)]

private def block10_61 : List (Multiset ℕ × ℕ) := [
  ((12 ::ₘ 6 ::ₘ 4 ::ₘ 0), 0),
  ((12 ::ₘ 6 ::ₘ 5 ::ₘ 0), 0),
  ((12 ::ₘ 6 ::ₘ 6 ::ₘ 0), 0),
  ((12 ::ₘ 7 ::ₘ 0), 0),
  ((12 ::ₘ 7 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 7 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 7 ::ₘ 2 ::ₘ 0), 0),
  ((12 ::ₘ 7 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 7 ::ₘ 3 ::ₘ 0), 0),
  ((12 ::ₘ 7 ::ₘ 4 ::ₘ 0), 0),
  ((12 ::ₘ 7 ::ₘ 5 ::ₘ 0), 0),
  ((12 ::ₘ 7 ::ₘ 6 ::ₘ 0), 0),
  ((12 ::ₘ 8 ::ₘ 0), 0),
  ((12 ::ₘ 8 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 8 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 8 ::ₘ 2 ::ₘ 0), 0)]

private def block10_62 : List (Multiset ℕ × ℕ) := [
  ((12 ::ₘ 8 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 8 ::ₘ 3 ::ₘ 0), 0),
  ((12 ::ₘ 8 ::ₘ 4 ::ₘ 0), 0),
  ((12 ::ₘ 8 ::ₘ 5 ::ₘ 0), 0),
  ((12 ::ₘ 9 ::ₘ 0), 0),
  ((12 ::ₘ 9 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 9 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 9 ::ₘ 2 ::ₘ 0), 0),
  ((12 ::ₘ 9 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 9 ::ₘ 3 ::ₘ 0), 0),
  ((12 ::ₘ 9 ::ₘ 4 ::ₘ 0), 0),
  ((12 ::ₘ 9 ::ₘ 5 ::ₘ 0), 0),
  ((12 ::ₘ 10 ::ₘ 0), 0),
  ((12 ::ₘ 10 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 10 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 10 ::ₘ 2 ::ₘ 0), 0)]

private def block10_63 : List (Multiset ℕ × ℕ) := [
  ((12 ::ₘ 10 ::ₘ 3 ::ₘ 0), 0),
  ((12 ::ₘ 10 ::ₘ 4 ::ₘ 0), 0),
  ((12 ::ₘ 11 ::ₘ 0), 0),
  ((12 ::ₘ 11 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 11 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 11 ::ₘ 2 ::ₘ 0), 0),
  ((12 ::ₘ 11 ::ₘ 3 ::ₘ 0), 0),
  ((12 ::ₘ 11 ::ₘ 4 ::ₘ 0), 0),
  ((12 ::ₘ 12 ::ₘ 0), 0),
  ((12 ::ₘ 12 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 12 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((12 ::ₘ 12 ::ₘ 2 ::ₘ 0), 0),
  ((12 ::ₘ 12 ::ₘ 3 ::ₘ 0), 0),
  ((13 ::ₘ 0), 4712699),
  ((13 ::ₘ 1 ::ₘ 0), 6135581),
  ((13 ::ₘ 1 ::ₘ 1 ::ₘ 0), 8000844)]

private def block10_64 : List (Multiset ℕ × ℕ) := [
  ((13 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 2 ::ₘ 0), 7340428),
  ((13 ::ₘ 2 ::ₘ 1 ::ₘ 0), 9572569),
  ((13 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((13 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((13 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 3 ::ₘ 0), 8425523),
  ((13 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0)]

private def block10_65 : List (Multiset ℕ × ℕ) := [
  ((13 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((13 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((13 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((13 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 3 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((13 ::ₘ 4 ::ₘ 0), 9430886),
  ((13 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((13 ::ₘ 4 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 4 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((13 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0)]

private def block10_66 : List (Multiset ℕ × ℕ) := [
  ((13 ::ₘ 4 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 4 ::ₘ 4 ::ₘ 0), 0),
  ((13 ::ₘ 4 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 5 ::ₘ 0), 0),
  ((13 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 5 ::ₘ 2 ::ₘ 0), 0),
  ((13 ::ₘ 5 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 5 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((13 ::ₘ 5 ::ₘ 3 ::ₘ 0), 0),
  ((13 ::ₘ 5 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 5 ::ₘ 4 ::ₘ 0), 0),
  ((13 ::ₘ 5 ::ₘ 5 ::ₘ 0), 0),
  ((13 ::ₘ 6 ::ₘ 0), 0),
  ((13 ::ₘ 6 ::ₘ 1 ::ₘ 0), 0)]

private def block10_67 : List (Multiset ℕ × ℕ) := [
  ((13 ::ₘ 6 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 6 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 6 ::ₘ 2 ::ₘ 0), 0),
  ((13 ::ₘ 6 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 6 ::ₘ 3 ::ₘ 0), 0),
  ((13 ::ₘ 6 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 6 ::ₘ 4 ::ₘ 0), 0),
  ((13 ::ₘ 6 ::ₘ 5 ::ₘ 0), 0),
  ((13 ::ₘ 6 ::ₘ 6 ::ₘ 0), 0),
  ((13 ::ₘ 7 ::ₘ 0), 0),
  ((13 ::ₘ 7 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 7 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 7 ::ₘ 2 ::ₘ 0), 0),
  ((13 ::ₘ 7 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 7 ::ₘ 3 ::ₘ 0), 0),
  ((13 ::ₘ 7 ::ₘ 4 ::ₘ 0), 0)]

private def block10_68 : List (Multiset ℕ × ℕ) := [
  ((13 ::ₘ 7 ::ₘ 5 ::ₘ 0), 0),
  ((13 ::ₘ 7 ::ₘ 6 ::ₘ 0), 0),
  ((13 ::ₘ 8 ::ₘ 0), 0),
  ((13 ::ₘ 8 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 8 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 8 ::ₘ 2 ::ₘ 0), 0),
  ((13 ::ₘ 8 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 8 ::ₘ 3 ::ₘ 0), 0),
  ((13 ::ₘ 8 ::ₘ 4 ::ₘ 0), 0),
  ((13 ::ₘ 8 ::ₘ 5 ::ₘ 0), 0),
  ((13 ::ₘ 9 ::ₘ 0), 0),
  ((13 ::ₘ 9 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 9 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 9 ::ₘ 2 ::ₘ 0), 0),
  ((13 ::ₘ 9 ::ₘ 3 ::ₘ 0), 0),
  ((13 ::ₘ 9 ::ₘ 4 ::ₘ 0), 0)]

private def block10_69 : List (Multiset ℕ × ℕ) := [
  ((13 ::ₘ 10 ::ₘ 0), 0),
  ((13 ::ₘ 10 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 10 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 10 ::ₘ 2 ::ₘ 0), 0),
  ((13 ::ₘ 10 ::ₘ 3 ::ₘ 0), 0),
  ((13 ::ₘ 10 ::ₘ 4 ::ₘ 0), 0),
  ((13 ::ₘ 11 ::ₘ 0), 0),
  ((13 ::ₘ 11 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 11 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 11 ::ₘ 2 ::ₘ 0), 0),
  ((13 ::ₘ 11 ::ₘ 3 ::ₘ 0), 0),
  ((13 ::ₘ 12 ::ₘ 0), 0),
  ((13 ::ₘ 12 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 12 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 12 ::ₘ 2 ::ₘ 0), 0),
  ((13 ::ₘ 12 ::ₘ 3 ::ₘ 0), 0)]

private def block10_70 : List (Multiset ℕ × ℕ) := [
  ((13 ::ₘ 13 ::ₘ 0), 0),
  ((13 ::ₘ 13 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 13 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((13 ::ₘ 13 ::ₘ 2 ::ₘ 0), 0),
  ((13 ::ₘ 13 ::ₘ 3 ::ₘ 0), 0),
  ((14 ::ₘ 0), 4915076),
  ((14 ::ₘ 1 ::ₘ 0), 6394296),
  ((14 ::ₘ 1 ::ₘ 1 ::ₘ 0), 8333448),
  ((14 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 2 ::ₘ 0), 7648593),
  ((14 ::ₘ 2 ::ₘ 1 ::ₘ 0), 9969516),
  ((14 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0)]

private def block10_71 : List (Multiset ℕ × ℕ) := [
  ((14 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((14 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((14 ::ₘ 3 ::ₘ 0), 8779141),
  ((14 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((14 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((14 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((14 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 3 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((14 ::ₘ 4 ::ₘ 0), 9827179)]

private def block10_72 : List (Multiset ℕ × ℕ) := [
  ((14 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((14 ::ₘ 4 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 4 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((14 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((14 ::ₘ 4 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 4 ::ₘ 4 ::ₘ 0), 0),
  ((14 ::ₘ 4 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 5 ::ₘ 0), 0),
  ((14 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 5 ::ₘ 2 ::ₘ 0), 0),
  ((14 ::ₘ 5 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0)]

private def block10_73 : List (Multiset ℕ × ℕ) := [
  ((14 ::ₘ 5 ::ₘ 3 ::ₘ 0), 0),
  ((14 ::ₘ 5 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 5 ::ₘ 4 ::ₘ 0), 0),
  ((14 ::ₘ 5 ::ₘ 5 ::ₘ 0), 0),
  ((14 ::ₘ 6 ::ₘ 0), 0),
  ((14 ::ₘ 6 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 6 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 6 ::ₘ 2 ::ₘ 0), 0),
  ((14 ::ₘ 6 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 6 ::ₘ 3 ::ₘ 0), 0),
  ((14 ::ₘ 6 ::ₘ 4 ::ₘ 0), 0),
  ((14 ::ₘ 6 ::ₘ 5 ::ₘ 0), 0),
  ((14 ::ₘ 6 ::ₘ 6 ::ₘ 0), 0),
  ((14 ::ₘ 7 ::ₘ 0), 0),
  ((14 ::ₘ 7 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 7 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0)]

private def block10_74 : List (Multiset ℕ × ℕ) := [
  ((14 ::ₘ 7 ::ₘ 2 ::ₘ 0), 0),
  ((14 ::ₘ 7 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 7 ::ₘ 3 ::ₘ 0), 0),
  ((14 ::ₘ 7 ::ₘ 4 ::ₘ 0), 0),
  ((14 ::ₘ 7 ::ₘ 5 ::ₘ 0), 0),
  ((14 ::ₘ 8 ::ₘ 0), 0),
  ((14 ::ₘ 8 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 8 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 8 ::ₘ 2 ::ₘ 0), 0),
  ((14 ::ₘ 8 ::ₘ 3 ::ₘ 0), 0),
  ((14 ::ₘ 8 ::ₘ 4 ::ₘ 0), 0),
  ((14 ::ₘ 9 ::ₘ 0), 0),
  ((14 ::ₘ 9 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 9 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 9 ::ₘ 2 ::ₘ 0), 0),
  ((14 ::ₘ 9 ::ₘ 3 ::ₘ 0), 0)]

private def block10_75 : List (Multiset ℕ × ℕ) := [
  ((14 ::ₘ 9 ::ₘ 4 ::ₘ 0), 0),
  ((14 ::ₘ 10 ::ₘ 0), 0),
  ((14 ::ₘ 10 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 10 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 10 ::ₘ 2 ::ₘ 0), 0),
  ((14 ::ₘ 10 ::ₘ 3 ::ₘ 0), 0),
  ((14 ::ₘ 11 ::ₘ 0), 0),
  ((14 ::ₘ 11 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 11 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 11 ::ₘ 2 ::ₘ 0), 0),
  ((14 ::ₘ 11 ::ₘ 3 ::ₘ 0), 0),
  ((14 ::ₘ 12 ::ₘ 0), 0),
  ((14 ::ₘ 12 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 12 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 12 ::ₘ 2 ::ₘ 0), 0),
  ((14 ::ₘ 12 ::ₘ 3 ::ₘ 0), 0)]

private def block10_76 : List (Multiset ℕ × ℕ) := [
  ((14 ::ₘ 13 ::ₘ 0), 0),
  ((14 ::ₘ 13 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 13 ::ₘ 2 ::ₘ 0), 0),
  ((14 ::ₘ 14 ::ₘ 0), 0),
  ((14 ::ₘ 14 ::ₘ 1 ::ₘ 0), 0),
  ((14 ::ₘ 14 ::ₘ 2 ::ₘ 0), 0),
  ((15 ::ₘ 0), 5113844),
  ((15 ::ₘ 1 ::ₘ 0), 6648238),
  ((15 ::ₘ 1 ::ₘ 1 ::ₘ 0), 8659707),
  ((15 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 2 ::ₘ 0), 7951016),
  ((15 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0)]

private def block10_77 : List (Multiset ℕ × ℕ) := [
  ((15 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((15 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((15 ::ₘ 3 ::ₘ 0), 9126156),
  ((15 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((15 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((15 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((15 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 3 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0)]

private def block10_78 : List (Multiset ℕ × ℕ) := [
  ((15 ::ₘ 4 ::ₘ 0), 0),
  ((15 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((15 ::ₘ 4 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 4 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((15 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((15 ::ₘ 4 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 4 ::ₘ 4 ::ₘ 0), 0),
  ((15 ::ₘ 4 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 5 ::ₘ 0), 0),
  ((15 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 5 ::ₘ 2 ::ₘ 0), 0)]

private def block10_79 : List (Multiset ℕ × ℕ) := [
  ((15 ::ₘ 5 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 5 ::ₘ 3 ::ₘ 0), 0),
  ((15 ::ₘ 5 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 5 ::ₘ 4 ::ₘ 0), 0),
  ((15 ::ₘ 5 ::ₘ 5 ::ₘ 0), 0),
  ((15 ::ₘ 6 ::ₘ 0), 0),
  ((15 ::ₘ 6 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 6 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 6 ::ₘ 2 ::ₘ 0), 0),
  ((15 ::ₘ 6 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 6 ::ₘ 3 ::ₘ 0), 0),
  ((15 ::ₘ 6 ::ₘ 4 ::ₘ 0), 0),
  ((15 ::ₘ 6 ::ₘ 5 ::ₘ 0), 0),
  ((15 ::ₘ 6 ::ₘ 6 ::ₘ 0), 0),
  ((15 ::ₘ 7 ::ₘ 0), 0),
  ((15 ::ₘ 7 ::ₘ 1 ::ₘ 0), 0)]

private def block10_80 : List (Multiset ℕ × ℕ) := [
  ((15 ::ₘ 7 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 7 ::ₘ 2 ::ₘ 0), 0),
  ((15 ::ₘ 7 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 7 ::ₘ 3 ::ₘ 0), 0),
  ((15 ::ₘ 7 ::ₘ 4 ::ₘ 0), 0),
  ((15 ::ₘ 7 ::ₘ 5 ::ₘ 0), 0),
  ((15 ::ₘ 8 ::ₘ 0), 0),
  ((15 ::ₘ 8 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 8 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 8 ::ₘ 2 ::ₘ 0), 0),
  ((15 ::ₘ 8 ::ₘ 3 ::ₘ 0), 0),
  ((15 ::ₘ 8 ::ₘ 4 ::ₘ 0), 0),
  ((15 ::ₘ 9 ::ₘ 0), 0),
  ((15 ::ₘ 9 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 9 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 9 ::ₘ 2 ::ₘ 0), 0)]

private def block10_81 : List (Multiset ℕ × ℕ) := [
  ((15 ::ₘ 9 ::ₘ 3 ::ₘ 0), 0),
  ((15 ::ₘ 9 ::ₘ 4 ::ₘ 0), 0),
  ((15 ::ₘ 10 ::ₘ 0), 0),
  ((15 ::ₘ 10 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 10 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 10 ::ₘ 2 ::ₘ 0), 0),
  ((15 ::ₘ 10 ::ₘ 3 ::ₘ 0), 0),
  ((15 ::ₘ 11 ::ₘ 0), 0),
  ((15 ::ₘ 11 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 11 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 11 ::ₘ 2 ::ₘ 0), 0),
  ((15 ::ₘ 11 ::ₘ 3 ::ₘ 0), 0),
  ((15 ::ₘ 12 ::ₘ 0), 0),
  ((15 ::ₘ 12 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 12 ::ₘ 2 ::ₘ 0), 0),
  ((15 ::ₘ 13 ::ₘ 0), 0)]

private def block10_82 : List (Multiset ℕ × ℕ) := [
  ((15 ::ₘ 13 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 13 ::ₘ 2 ::ₘ 0), 0),
  ((15 ::ₘ 14 ::ₘ 0), 0),
  ((15 ::ₘ 14 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 14 ::ₘ 2 ::ₘ 0), 0),
  ((15 ::ₘ 15 ::ₘ 0), 0),
  ((15 ::ₘ 15 ::ₘ 1 ::ₘ 0), 0),
  ((15 ::ₘ 15 ::ₘ 2 ::ₘ 0), 0),
  ((16 ::ₘ 0), 5309330),
  ((16 ::ₘ 1 ::ₘ 0), 6897833),
  ((16 ::ₘ 1 ::ₘ 1 ::ₘ 0), 8980180),
  ((16 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 2 ::ₘ 0), 8248200),
  ((16 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0)]

private def block10_83 : List (Multiset ℕ × ℕ) := [
  ((16 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((16 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((16 ::ₘ 3 ::ₘ 0), 9467144),
  ((16 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((16 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((16 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((16 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 4 ::ₘ 0), 0)]

private def block10_84 : List (Multiset ℕ × ℕ) := [
  ((16 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((16 ::ₘ 4 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 4 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((16 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((16 ::ₘ 4 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 4 ::ₘ 4 ::ₘ 0), 0),
  ((16 ::ₘ 5 ::ₘ 0), 0),
  ((16 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 5 ::ₘ 2 ::ₘ 0), 0),
  ((16 ::ₘ 5 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 5 ::ₘ 3 ::ₘ 0), 0),
  ((16 ::ₘ 5 ::ₘ 4 ::ₘ 0), 0)]

private def block10_85 : List (Multiset ℕ × ℕ) := [
  ((16 ::ₘ 5 ::ₘ 5 ::ₘ 0), 0),
  ((16 ::ₘ 6 ::ₘ 0), 0),
  ((16 ::ₘ 6 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 6 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 6 ::ₘ 2 ::ₘ 0), 0),
  ((16 ::ₘ 6 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 6 ::ₘ 3 ::ₘ 0), 0),
  ((16 ::ₘ 6 ::ₘ 4 ::ₘ 0), 0),
  ((16 ::ₘ 6 ::ₘ 5 ::ₘ 0), 0),
  ((16 ::ₘ 7 ::ₘ 0), 0),
  ((16 ::ₘ 7 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 7 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 7 ::ₘ 2 ::ₘ 0), 0),
  ((16 ::ₘ 7 ::ₘ 3 ::ₘ 0), 0),
  ((16 ::ₘ 7 ::ₘ 4 ::ₘ 0), 0),
  ((16 ::ₘ 8 ::ₘ 0), 0)]

private def block10_86 : List (Multiset ℕ × ℕ) := [
  ((16 ::ₘ 8 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 8 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 8 ::ₘ 2 ::ₘ 0), 0),
  ((16 ::ₘ 8 ::ₘ 3 ::ₘ 0), 0),
  ((16 ::ₘ 8 ::ₘ 4 ::ₘ 0), 0),
  ((16 ::ₘ 9 ::ₘ 0), 0),
  ((16 ::ₘ 9 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 9 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 9 ::ₘ 2 ::ₘ 0), 0),
  ((16 ::ₘ 9 ::ₘ 3 ::ₘ 0), 0),
  ((16 ::ₘ 10 ::ₘ 0), 0),
  ((16 ::ₘ 10 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 10 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 10 ::ₘ 2 ::ₘ 0), 0),
  ((16 ::ₘ 10 ::ₘ 3 ::ₘ 0), 0),
  ((16 ::ₘ 11 ::ₘ 0), 0)]

private def block10_87 : List (Multiset ℕ × ℕ) := [
  ((16 ::ₘ 11 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 11 ::ₘ 2 ::ₘ 0), 0),
  ((16 ::ₘ 12 ::ₘ 0), 0),
  ((16 ::ₘ 12 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 12 ::ₘ 2 ::ₘ 0), 0),
  ((16 ::ₘ 13 ::ₘ 0), 0),
  ((16 ::ₘ 13 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 13 ::ₘ 2 ::ₘ 0), 0),
  ((16 ::ₘ 14 ::ₘ 0), 0),
  ((16 ::ₘ 14 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 14 ::ₘ 2 ::ₘ 0), 0),
  ((16 ::ₘ 15 ::ₘ 0), 0),
  ((16 ::ₘ 15 ::ₘ 1 ::ₘ 0), 0),
  ((16 ::ₘ 16 ::ₘ 0), 0),
  ((16 ::ₘ 16 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 0), 5501815)]

private def block10_88 : List (Multiset ℕ × ℕ) := [
  ((17 ::ₘ 1 ::ₘ 0), 7143443),
  ((17 ::ₘ 1 ::ₘ 1 ::ₘ 0), 9295347),
  ((17 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 2 ::ₘ 0), 8540581),
  ((17 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((17 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((17 ::ₘ 3 ::ₘ 0), 9802600),
  ((17 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0)]

private def block10_89 : List (Multiset ℕ × ℕ) := [
  ((17 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((17 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((17 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((17 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 4 ::ₘ 0), 0),
  ((17 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((17 ::ₘ 4 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((17 ::ₘ 4 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 4 ::ₘ 4 ::ₘ 0), 0),
  ((17 ::ₘ 5 ::ₘ 0), 0)]

private def block10_90 : List (Multiset ℕ × ℕ) := [
  ((17 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 5 ::ₘ 2 ::ₘ 0), 0),
  ((17 ::ₘ 5 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 5 ::ₘ 3 ::ₘ 0), 0),
  ((17 ::ₘ 5 ::ₘ 4 ::ₘ 0), 0),
  ((17 ::ₘ 5 ::ₘ 5 ::ₘ 0), 0),
  ((17 ::ₘ 6 ::ₘ 0), 0),
  ((17 ::ₘ 6 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 6 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 6 ::ₘ 2 ::ₘ 0), 0),
  ((17 ::ₘ 6 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 6 ::ₘ 3 ::ₘ 0), 0),
  ((17 ::ₘ 6 ::ₘ 4 ::ₘ 0), 0),
  ((17 ::ₘ 6 ::ₘ 5 ::ₘ 0), 0),
  ((17 ::ₘ 7 ::ₘ 0), 0)]

private def block10_91 : List (Multiset ℕ × ℕ) := [
  ((17 ::ₘ 7 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 7 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 7 ::ₘ 2 ::ₘ 0), 0),
  ((17 ::ₘ 7 ::ₘ 3 ::ₘ 0), 0),
  ((17 ::ₘ 7 ::ₘ 4 ::ₘ 0), 0),
  ((17 ::ₘ 8 ::ₘ 0), 0),
  ((17 ::ₘ 8 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 8 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 8 ::ₘ 2 ::ₘ 0), 0),
  ((17 ::ₘ 8 ::ₘ 3 ::ₘ 0), 0),
  ((17 ::ₘ 9 ::ₘ 0), 0),
  ((17 ::ₘ 9 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 9 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 9 ::ₘ 2 ::ₘ 0), 0),
  ((17 ::ₘ 9 ::ₘ 3 ::ₘ 0), 0),
  ((17 ::ₘ 10 ::ₘ 0), 0)]

private def block10_92 : List (Multiset ℕ × ℕ) := [
  ((17 ::ₘ 10 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 10 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 10 ::ₘ 2 ::ₘ 0), 0),
  ((17 ::ₘ 10 ::ₘ 3 ::ₘ 0), 0),
  ((17 ::ₘ 11 ::ₘ 0), 0),
  ((17 ::ₘ 11 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 11 ::ₘ 2 ::ₘ 0), 0),
  ((17 ::ₘ 12 ::ₘ 0), 0),
  ((17 ::ₘ 12 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 12 ::ₘ 2 ::ₘ 0), 0),
  ((17 ::ₘ 13 ::ₘ 0), 0),
  ((17 ::ₘ 13 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 13 ::ₘ 2 ::ₘ 0), 0),
  ((17 ::ₘ 14 ::ₘ 0), 0),
  ((17 ::ₘ 14 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 15 ::ₘ 0), 0)]

private def block10_93 : List (Multiset ℕ × ℕ) := [
  ((17 ::ₘ 15 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 16 ::ₘ 0), 0),
  ((17 ::ₘ 16 ::ₘ 1 ::ₘ 0), 0),
  ((17 ::ₘ 17 ::ₘ 0), 0),
  ((17 ::ₘ 17 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 0), 5691538),
  ((18 ::ₘ 1 ::ₘ 0), 7385383),
  ((18 ::ₘ 1 ::ₘ 1 ::ₘ 0), 9605622),
  ((18 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 2 ::ₘ 0), 8828531),
  ((18 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0)]

private def block10_94 : List (Multiset ℕ × ℕ) := [
  ((18 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((18 ::ₘ 3 ::ₘ 0), 0),
  ((18 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((18 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((18 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((18 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 4 ::ₘ 0), 0),
  ((18 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0)]

private def block10_95 : List (Multiset ℕ × ℕ) := [
  ((18 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((18 ::ₘ 4 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((18 ::ₘ 4 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 4 ::ₘ 4 ::ₘ 0), 0),
  ((18 ::ₘ 5 ::ₘ 0), 0),
  ((18 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 5 ::ₘ 2 ::ₘ 0), 0),
  ((18 ::ₘ 5 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 5 ::ₘ 3 ::ₘ 0), 0),
  ((18 ::ₘ 5 ::ₘ 4 ::ₘ 0), 0),
  ((18 ::ₘ 5 ::ₘ 5 ::ₘ 0), 0),
  ((18 ::ₘ 6 ::ₘ 0), 0),
  ((18 ::ₘ 6 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 6 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0)]

private def block10_96 : List (Multiset ℕ × ℕ) := [
  ((18 ::ₘ 6 ::ₘ 2 ::ₘ 0), 0),
  ((18 ::ₘ 6 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 6 ::ₘ 3 ::ₘ 0), 0),
  ((18 ::ₘ 6 ::ₘ 4 ::ₘ 0), 0),
  ((18 ::ₘ 6 ::ₘ 5 ::ₘ 0), 0),
  ((18 ::ₘ 7 ::ₘ 0), 0),
  ((18 ::ₘ 7 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 7 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 7 ::ₘ 2 ::ₘ 0), 0),
  ((18 ::ₘ 7 ::ₘ 3 ::ₘ 0), 0),
  ((18 ::ₘ 7 ::ₘ 4 ::ₘ 0), 0),
  ((18 ::ₘ 8 ::ₘ 0), 0),
  ((18 ::ₘ 8 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 8 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 8 ::ₘ 2 ::ₘ 0), 0),
  ((18 ::ₘ 8 ::ₘ 3 ::ₘ 0), 0)]

private def block10_97 : List (Multiset ℕ × ℕ) := [
  ((18 ::ₘ 9 ::ₘ 0), 0),
  ((18 ::ₘ 9 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 9 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 9 ::ₘ 2 ::ₘ 0), 0),
  ((18 ::ₘ 9 ::ₘ 3 ::ₘ 0), 0),
  ((18 ::ₘ 10 ::ₘ 0), 0),
  ((18 ::ₘ 10 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 10 ::ₘ 2 ::ₘ 0), 0),
  ((18 ::ₘ 11 ::ₘ 0), 0),
  ((18 ::ₘ 11 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 11 ::ₘ 2 ::ₘ 0), 0),
  ((18 ::ₘ 12 ::ₘ 0), 0),
  ((18 ::ₘ 12 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 12 ::ₘ 2 ::ₘ 0), 0),
  ((18 ::ₘ 13 ::ₘ 0), 0),
  ((18 ::ₘ 13 ::ₘ 1 ::ₘ 0), 0)]

private def block10_98 : List (Multiset ℕ × ℕ) := [
  ((18 ::ₘ 13 ::ₘ 2 ::ₘ 0), 0),
  ((18 ::ₘ 14 ::ₘ 0), 0),
  ((18 ::ₘ 14 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 15 ::ₘ 0), 0),
  ((18 ::ₘ 15 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 16 ::ₘ 0), 0),
  ((18 ::ₘ 16 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 17 ::ₘ 0), 0),
  ((18 ::ₘ 17 ::ₘ 1 ::ₘ 0), 0),
  ((18 ::ₘ 18 ::ₘ 0), 0),
  ((18 ::ₘ 18 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 0), 5878709),
  ((19 ::ₘ 1 ::ₘ 0), 7623926),
  ((19 ::ₘ 1 ::ₘ 1 ::ₘ 0), 9911366),
  ((19 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0)]

private def block10_99 : List (Multiset ℕ × ℕ) := [
  ((19 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 2 ::ₘ 0), 9112379),
  ((19 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((19 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((19 ::ₘ 3 ::ₘ 0), 0),
  ((19 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((19 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0)]

private def block10_100 : List (Multiset ℕ × ℕ) := [
  ((19 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((19 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 4 ::ₘ 0), 0),
  ((19 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((19 ::ₘ 4 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((19 ::ₘ 4 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 4 ::ₘ 4 ::ₘ 0), 0),
  ((19 ::ₘ 5 ::ₘ 0), 0),
  ((19 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 5 ::ₘ 2 ::ₘ 0), 0),
  ((19 ::ₘ 5 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0)]

private def block10_101 : List (Multiset ℕ × ℕ) := [
  ((19 ::ₘ 5 ::ₘ 3 ::ₘ 0), 0),
  ((19 ::ₘ 5 ::ₘ 4 ::ₘ 0), 0),
  ((19 ::ₘ 5 ::ₘ 5 ::ₘ 0), 0),
  ((19 ::ₘ 6 ::ₘ 0), 0),
  ((19 ::ₘ 6 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 6 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 6 ::ₘ 2 ::ₘ 0), 0),
  ((19 ::ₘ 6 ::ₘ 3 ::ₘ 0), 0),
  ((19 ::ₘ 6 ::ₘ 4 ::ₘ 0), 0),
  ((19 ::ₘ 7 ::ₘ 0), 0),
  ((19 ::ₘ 7 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 7 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 7 ::ₘ 2 ::ₘ 0), 0),
  ((19 ::ₘ 7 ::ₘ 3 ::ₘ 0), 0),
  ((19 ::ₘ 7 ::ₘ 4 ::ₘ 0), 0),
  ((19 ::ₘ 8 ::ₘ 0), 0)]

private def block10_102 : List (Multiset ℕ × ℕ) := [
  ((19 ::ₘ 8 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 8 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 8 ::ₘ 2 ::ₘ 0), 0),
  ((19 ::ₘ 8 ::ₘ 3 ::ₘ 0), 0),
  ((19 ::ₘ 9 ::ₘ 0), 0),
  ((19 ::ₘ 9 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 9 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 9 ::ₘ 2 ::ₘ 0), 0),
  ((19 ::ₘ 9 ::ₘ 3 ::ₘ 0), 0),
  ((19 ::ₘ 10 ::ₘ 0), 0),
  ((19 ::ₘ 10 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 10 ::ₘ 2 ::ₘ 0), 0),
  ((19 ::ₘ 11 ::ₘ 0), 0),
  ((19 ::ₘ 11 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 11 ::ₘ 2 ::ₘ 0), 0),
  ((19 ::ₘ 12 ::ₘ 0), 0)]

private def block10_103 : List (Multiset ℕ × ℕ) := [
  ((19 ::ₘ 12 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 12 ::ₘ 2 ::ₘ 0), 0),
  ((19 ::ₘ 13 ::ₘ 0), 0),
  ((19 ::ₘ 13 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 14 ::ₘ 0), 0),
  ((19 ::ₘ 14 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 15 ::ₘ 0), 0),
  ((19 ::ₘ 15 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 16 ::ₘ 0), 0),
  ((19 ::ₘ 16 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 17 ::ₘ 0), 0),
  ((19 ::ₘ 17 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 18 ::ₘ 0), 0),
  ((19 ::ₘ 18 ::ₘ 1 ::ₘ 0), 0),
  ((19 ::ₘ 19 ::ₘ 0), 0),
  ((19 ::ₘ 19 ::ₘ 1 ::ₘ 0), 0)]

private def block10_104 : List (Multiset ℕ × ℕ) := [
  ((20 ::ₘ 0), 6063511),
  ((20 ::ₘ 1 ::ₘ 0), 7859313),
  ((20 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((20 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((20 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((20 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((20 ::ₘ 2 ::ₘ 0), 9392410),
  ((20 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((20 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((20 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((20 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((20 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((20 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((20 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((20 ::ₘ 3 ::ₘ 0), 0),
  ((20 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0)]

private def block10_105 : List (Multiset ℕ × ℕ) := [
  ((20 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((20 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((20 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((20 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((20 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((20 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((20 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((20 ::ₘ 4 ::ₘ 0), 0),
  ((20 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((20 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((20 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((20 ::ₘ 4 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((20 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((20 ::ₘ 4 ::ₘ 4 ::ₘ 0), 0),
  ((20 ::ₘ 5 ::ₘ 0), 0),
  ((20 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0)]

private def block10_106 : List (Multiset ℕ × ℕ) := [
  ((20 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((20 ::ₘ 5 ::ₘ 2 ::ₘ 0), 0),
  ((20 ::ₘ 5 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((20 ::ₘ 5 ::ₘ 3 ::ₘ 0), 0),
  ((20 ::ₘ 5 ::ₘ 4 ::ₘ 0), 0),
  ((20 ::ₘ 5 ::ₘ 5 ::ₘ 0), 0),
  ((20 ::ₘ 6 ::ₘ 0), 0),
  ((20 ::ₘ 6 ::ₘ 1 ::ₘ 0), 0),
  ((20 ::ₘ 6 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((20 ::ₘ 6 ::ₘ 2 ::ₘ 0), 0),
  ((20 ::ₘ 6 ::ₘ 3 ::ₘ 0), 0),
  ((20 ::ₘ 6 ::ₘ 4 ::ₘ 0), 0),
  ((20 ::ₘ 7 ::ₘ 0), 0),
  ((20 ::ₘ 7 ::ₘ 1 ::ₘ 0), 0),
  ((20 ::ₘ 7 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((20 ::ₘ 7 ::ₘ 2 ::ₘ 0), 0)]

private def block10_107 : List (Multiset ℕ × ℕ) := [
  ((20 ::ₘ 7 ::ₘ 3 ::ₘ 0), 0),
  ((20 ::ₘ 8 ::ₘ 0), 0),
  ((20 ::ₘ 8 ::ₘ 1 ::ₘ 0), 0),
  ((20 ::ₘ 8 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((20 ::ₘ 8 ::ₘ 2 ::ₘ 0), 0),
  ((20 ::ₘ 8 ::ₘ 3 ::ₘ 0), 0),
  ((20 ::ₘ 9 ::ₘ 0), 0),
  ((20 ::ₘ 9 ::ₘ 1 ::ₘ 0), 0),
  ((20 ::ₘ 9 ::ₘ 2 ::ₘ 0), 0),
  ((20 ::ₘ 10 ::ₘ 0), 0),
  ((20 ::ₘ 10 ::ₘ 1 ::ₘ 0), 0),
  ((20 ::ₘ 10 ::ₘ 2 ::ₘ 0), 0),
  ((20 ::ₘ 11 ::ₘ 0), 0),
  ((20 ::ₘ 11 ::ₘ 1 ::ₘ 0), 0),
  ((20 ::ₘ 11 ::ₘ 2 ::ₘ 0), 0),
  ((20 ::ₘ 12 ::ₘ 0), 0)]

private def block10_108 : List (Multiset ℕ × ℕ) := [
  ((20 ::ₘ 12 ::ₘ 1 ::ₘ 0), 0),
  ((20 ::ₘ 13 ::ₘ 0), 0),
  ((20 ::ₘ 13 ::ₘ 1 ::ₘ 0), 0),
  ((20 ::ₘ 14 ::ₘ 0), 0),
  ((20 ::ₘ 14 ::ₘ 1 ::ₘ 0), 0),
  ((20 ::ₘ 15 ::ₘ 0), 0),
  ((20 ::ₘ 15 ::ₘ 1 ::ₘ 0), 0),
  ((20 ::ₘ 16 ::ₘ 0), 0),
  ((20 ::ₘ 16 ::ₘ 1 ::ₘ 0), 0),
  ((20 ::ₘ 17 ::ₘ 0), 0),
  ((20 ::ₘ 17 ::ₘ 1 ::ₘ 0), 0),
  ((20 ::ₘ 18 ::ₘ 0), 0),
  ((20 ::ₘ 18 ::ₘ 1 ::ₘ 0), 0),
  ((20 ::ₘ 19 ::ₘ 0), 0),
  ((20 ::ₘ 20 ::ₘ 0), 0),
  ((21 ::ₘ 0), 6246104)]

private def block10_109 : List (Multiset ℕ × ℕ) := [
  ((21 ::ₘ 1 ::ₘ 0), 8091754),
  ((21 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((21 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((21 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((21 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((21 ::ₘ 2 ::ₘ 0), 9668880),
  ((21 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((21 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((21 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((21 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((21 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((21 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((21 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((21 ::ₘ 3 ::ₘ 0), 0),
  ((21 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((21 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0)]

private def block10_110 : List (Multiset ℕ × ℕ) := [
  ((21 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((21 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((21 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((21 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((21 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((21 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((21 ::ₘ 4 ::ₘ 0), 0),
  ((21 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((21 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((21 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((21 ::ₘ 4 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((21 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((21 ::ₘ 4 ::ₘ 4 ::ₘ 0), 0),
  ((21 ::ₘ 5 ::ₘ 0), 0),
  ((21 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((21 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0)]

private def block10_111 : List (Multiset ℕ × ℕ) := [
  ((21 ::ₘ 5 ::ₘ 2 ::ₘ 0), 0),
  ((21 ::ₘ 5 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((21 ::ₘ 5 ::ₘ 3 ::ₘ 0), 0),
  ((21 ::ₘ 5 ::ₘ 4 ::ₘ 0), 0),
  ((21 ::ₘ 5 ::ₘ 5 ::ₘ 0), 0),
  ((21 ::ₘ 6 ::ₘ 0), 0),
  ((21 ::ₘ 6 ::ₘ 1 ::ₘ 0), 0),
  ((21 ::ₘ 6 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((21 ::ₘ 6 ::ₘ 2 ::ₘ 0), 0),
  ((21 ::ₘ 6 ::ₘ 3 ::ₘ 0), 0),
  ((21 ::ₘ 6 ::ₘ 4 ::ₘ 0), 0),
  ((21 ::ₘ 7 ::ₘ 0), 0),
  ((21 ::ₘ 7 ::ₘ 1 ::ₘ 0), 0),
  ((21 ::ₘ 7 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((21 ::ₘ 7 ::ₘ 2 ::ₘ 0), 0),
  ((21 ::ₘ 7 ::ₘ 3 ::ₘ 0), 0)]

private def block10_112 : List (Multiset ℕ × ℕ) := [
  ((21 ::ₘ 8 ::ₘ 0), 0),
  ((21 ::ₘ 8 ::ₘ 1 ::ₘ 0), 0),
  ((21 ::ₘ 8 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((21 ::ₘ 8 ::ₘ 2 ::ₘ 0), 0),
  ((21 ::ₘ 8 ::ₘ 3 ::ₘ 0), 0),
  ((21 ::ₘ 9 ::ₘ 0), 0),
  ((21 ::ₘ 9 ::ₘ 1 ::ₘ 0), 0),
  ((21 ::ₘ 9 ::ₘ 2 ::ₘ 0), 0),
  ((21 ::ₘ 10 ::ₘ 0), 0),
  ((21 ::ₘ 10 ::ₘ 1 ::ₘ 0), 0),
  ((21 ::ₘ 10 ::ₘ 2 ::ₘ 0), 0),
  ((21 ::ₘ 11 ::ₘ 0), 0),
  ((21 ::ₘ 11 ::ₘ 1 ::ₘ 0), 0),
  ((21 ::ₘ 11 ::ₘ 2 ::ₘ 0), 0),
  ((21 ::ₘ 12 ::ₘ 0), 0),
  ((21 ::ₘ 12 ::ₘ 1 ::ₘ 0), 0)]

private def block10_113 : List (Multiset ℕ × ℕ) := [
  ((21 ::ₘ 13 ::ₘ 0), 0),
  ((21 ::ₘ 13 ::ₘ 1 ::ₘ 0), 0),
  ((21 ::ₘ 14 ::ₘ 0), 0),
  ((21 ::ₘ 14 ::ₘ 1 ::ₘ 0), 0),
  ((21 ::ₘ 15 ::ₘ 0), 0),
  ((21 ::ₘ 15 ::ₘ 1 ::ₘ 0), 0),
  ((21 ::ₘ 16 ::ₘ 0), 0),
  ((21 ::ₘ 16 ::ₘ 1 ::ₘ 0), 0),
  ((21 ::ₘ 17 ::ₘ 0), 0),
  ((21 ::ₘ 17 ::ₘ 1 ::ₘ 0), 0),
  ((21 ::ₘ 18 ::ₘ 0), 0),
  ((21 ::ₘ 19 ::ₘ 0), 0),
  ((21 ::ₘ 20 ::ₘ 0), 0),
  ((21 ::ₘ 21 ::ₘ 0), 0),
  ((22 ::ₘ 0), 6426633),
  ((22 ::ₘ 1 ::ₘ 0), 8321440)]

private def block10_114 : List (Multiset ℕ × ℕ) := [
  ((22 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((22 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((22 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((22 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((22 ::ₘ 2 ::ₘ 0), 9942014),
  ((22 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((22 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((22 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((22 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((22 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((22 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((22 ::ₘ 3 ::ₘ 0), 0),
  ((22 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((22 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((22 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((22 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0)]

private def block10_115 : List (Multiset ℕ × ℕ) := [
  ((22 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((22 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((22 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((22 ::ₘ 4 ::ₘ 0), 0),
  ((22 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((22 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((22 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((22 ::ₘ 4 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((22 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((22 ::ₘ 4 ::ₘ 4 ::ₘ 0), 0),
  ((22 ::ₘ 5 ::ₘ 0), 0),
  ((22 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((22 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((22 ::ₘ 5 ::ₘ 2 ::ₘ 0), 0),
  ((22 ::ₘ 5 ::ₘ 3 ::ₘ 0), 0),
  ((22 ::ₘ 5 ::ₘ 4 ::ₘ 0), 0)]

private def block10_116 : List (Multiset ℕ × ℕ) := [
  ((22 ::ₘ 6 ::ₘ 0), 0),
  ((22 ::ₘ 6 ::ₘ 1 ::ₘ 0), 0),
  ((22 ::ₘ 6 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((22 ::ₘ 6 ::ₘ 2 ::ₘ 0), 0),
  ((22 ::ₘ 6 ::ₘ 3 ::ₘ 0), 0),
  ((22 ::ₘ 7 ::ₘ 0), 0),
  ((22 ::ₘ 7 ::ₘ 1 ::ₘ 0), 0),
  ((22 ::ₘ 7 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((22 ::ₘ 7 ::ₘ 2 ::ₘ 0), 0),
  ((22 ::ₘ 7 ::ₘ 3 ::ₘ 0), 0),
  ((22 ::ₘ 8 ::ₘ 0), 0),
  ((22 ::ₘ 8 ::ₘ 1 ::ₘ 0), 0),
  ((22 ::ₘ 8 ::ₘ 2 ::ₘ 0), 0),
  ((22 ::ₘ 9 ::ₘ 0), 0),
  ((22 ::ₘ 9 ::ₘ 1 ::ₘ 0), 0),
  ((22 ::ₘ 9 ::ₘ 2 ::ₘ 0), 0)]

private def block10_117 : List (Multiset ℕ × ℕ) := [
  ((22 ::ₘ 10 ::ₘ 0), 0),
  ((22 ::ₘ 10 ::ₘ 1 ::ₘ 0), 0),
  ((22 ::ₘ 10 ::ₘ 2 ::ₘ 0), 0),
  ((22 ::ₘ 11 ::ₘ 0), 0),
  ((22 ::ₘ 11 ::ₘ 1 ::ₘ 0), 0),
  ((22 ::ₘ 12 ::ₘ 0), 0),
  ((22 ::ₘ 12 ::ₘ 1 ::ₘ 0), 0),
  ((22 ::ₘ 13 ::ₘ 0), 0),
  ((22 ::ₘ 13 ::ₘ 1 ::ₘ 0), 0),
  ((22 ::ₘ 14 ::ₘ 0), 0),
  ((22 ::ₘ 14 ::ₘ 1 ::ₘ 0), 0),
  ((22 ::ₘ 15 ::ₘ 0), 0),
  ((22 ::ₘ 15 ::ₘ 1 ::ₘ 0), 0),
  ((22 ::ₘ 16 ::ₘ 0), 0),
  ((22 ::ₘ 16 ::ₘ 1 ::ₘ 0), 0),
  ((22 ::ₘ 17 ::ₘ 0), 0)]

private def block10_118 : List (Multiset ℕ × ℕ) := [
  ((22 ::ₘ 18 ::ₘ 0), 0),
  ((22 ::ₘ 19 ::ₘ 0), 0),
  ((22 ::ₘ 20 ::ₘ 0), 0),
  ((22 ::ₘ 21 ::ₘ 0), 0),
  ((23 ::ₘ 0), 6605224),
  ((23 ::ₘ 1 ::ₘ 0), 8548537),
  ((23 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((23 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((23 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((23 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((23 ::ₘ 2 ::ₘ 0), 0),
  ((23 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((23 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((23 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((23 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((23 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0)]

private def block10_119 : List (Multiset ℕ × ℕ) := [
  ((23 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((23 ::ₘ 3 ::ₘ 0), 0),
  ((23 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((23 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((23 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((23 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((23 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((23 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((23 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((23 ::ₘ 4 ::ₘ 0), 0),
  ((23 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((23 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((23 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((23 ::ₘ 4 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((23 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((23 ::ₘ 4 ::ₘ 4 ::ₘ 0), 0)]

private def block10_120 : List (Multiset ℕ × ℕ) := [
  ((23 ::ₘ 5 ::ₘ 0), 0),
  ((23 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((23 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((23 ::ₘ 5 ::ₘ 2 ::ₘ 0), 0),
  ((23 ::ₘ 5 ::ₘ 3 ::ₘ 0), 0),
  ((23 ::ₘ 5 ::ₘ 4 ::ₘ 0), 0),
  ((23 ::ₘ 6 ::ₘ 0), 0),
  ((23 ::ₘ 6 ::ₘ 1 ::ₘ 0), 0),
  ((23 ::ₘ 6 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((23 ::ₘ 6 ::ₘ 2 ::ₘ 0), 0),
  ((23 ::ₘ 6 ::ₘ 3 ::ₘ 0), 0),
  ((23 ::ₘ 7 ::ₘ 0), 0),
  ((23 ::ₘ 7 ::ₘ 1 ::ₘ 0), 0),
  ((23 ::ₘ 7 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((23 ::ₘ 7 ::ₘ 2 ::ₘ 0), 0),
  ((23 ::ₘ 7 ::ₘ 3 ::ₘ 0), 0)]

private def block10_121 : List (Multiset ℕ × ℕ) := [
  ((23 ::ₘ 8 ::ₘ 0), 0),
  ((23 ::ₘ 8 ::ₘ 1 ::ₘ 0), 0),
  ((23 ::ₘ 8 ::ₘ 2 ::ₘ 0), 0),
  ((23 ::ₘ 9 ::ₘ 0), 0),
  ((23 ::ₘ 9 ::ₘ 1 ::ₘ 0), 0),
  ((23 ::ₘ 9 ::ₘ 2 ::ₘ 0), 0),
  ((23 ::ₘ 10 ::ₘ 0), 0),
  ((23 ::ₘ 10 ::ₘ 1 ::ₘ 0), 0),
  ((23 ::ₘ 10 ::ₘ 2 ::ₘ 0), 0),
  ((23 ::ₘ 11 ::ₘ 0), 0),
  ((23 ::ₘ 11 ::ₘ 1 ::ₘ 0), 0),
  ((23 ::ₘ 12 ::ₘ 0), 0),
  ((23 ::ₘ 12 ::ₘ 1 ::ₘ 0), 0),
  ((23 ::ₘ 13 ::ₘ 0), 0),
  ((23 ::ₘ 13 ::ₘ 1 ::ₘ 0), 0),
  ((23 ::ₘ 14 ::ₘ 0), 0)]

private def block10_122 : List (Multiset ℕ × ℕ) := [
  ((23 ::ₘ 14 ::ₘ 1 ::ₘ 0), 0),
  ((23 ::ₘ 15 ::ₘ 0), 0),
  ((23 ::ₘ 15 ::ₘ 1 ::ₘ 0), 0),
  ((23 ::ₘ 16 ::ₘ 0), 0),
  ((23 ::ₘ 17 ::ₘ 0), 0),
  ((23 ::ₘ 18 ::ₘ 0), 0),
  ((23 ::ₘ 19 ::ₘ 0), 0),
  ((23 ::ₘ 20 ::ₘ 0), 0),
  ((24 ::ₘ 0), 6781993),
  ((24 ::ₘ 1 ::ₘ 0), 8773198),
  ((24 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((24 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((24 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((24 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((24 ::ₘ 2 ::ₘ 0), 0),
  ((24 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0)]

private def block10_123 : List (Multiset ℕ × ℕ) := [
  ((24 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((24 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((24 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((24 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((24 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((24 ::ₘ 3 ::ₘ 0), 0),
  ((24 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((24 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((24 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((24 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((24 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((24 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((24 ::ₘ 3 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((24 ::ₘ 4 ::ₘ 0), 0),
  ((24 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((24 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0)]

private def block10_124 : List (Multiset ℕ × ℕ) := [
  ((24 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((24 ::ₘ 4 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((24 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((24 ::ₘ 4 ::ₘ 4 ::ₘ 0), 0),
  ((24 ::ₘ 5 ::ₘ 0), 0),
  ((24 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((24 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((24 ::ₘ 5 ::ₘ 2 ::ₘ 0), 0),
  ((24 ::ₘ 5 ::ₘ 3 ::ₘ 0), 0),
  ((24 ::ₘ 5 ::ₘ 4 ::ₘ 0), 0),
  ((24 ::ₘ 6 ::ₘ 0), 0),
  ((24 ::ₘ 6 ::ₘ 1 ::ₘ 0), 0),
  ((24 ::ₘ 6 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((24 ::ₘ 6 ::ₘ 2 ::ₘ 0), 0),
  ((24 ::ₘ 6 ::ₘ 3 ::ₘ 0), 0),
  ((24 ::ₘ 7 ::ₘ 0), 0)]

private def block10_125 : List (Multiset ℕ × ℕ) := [
  ((24 ::ₘ 7 ::ₘ 1 ::ₘ 0), 0),
  ((24 ::ₘ 7 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((24 ::ₘ 7 ::ₘ 2 ::ₘ 0), 0),
  ((24 ::ₘ 7 ::ₘ 3 ::ₘ 0), 0),
  ((24 ::ₘ 8 ::ₘ 0), 0),
  ((24 ::ₘ 8 ::ₘ 1 ::ₘ 0), 0),
  ((24 ::ₘ 8 ::ₘ 2 ::ₘ 0), 0),
  ((24 ::ₘ 9 ::ₘ 0), 0),
  ((24 ::ₘ 9 ::ₘ 1 ::ₘ 0), 0),
  ((24 ::ₘ 9 ::ₘ 2 ::ₘ 0), 0),
  ((24 ::ₘ 10 ::ₘ 0), 0),
  ((24 ::ₘ 10 ::ₘ 1 ::ₘ 0), 0),
  ((24 ::ₘ 11 ::ₘ 0), 0),
  ((24 ::ₘ 11 ::ₘ 1 ::ₘ 0), 0),
  ((24 ::ₘ 12 ::ₘ 0), 0),
  ((24 ::ₘ 12 ::ₘ 1 ::ₘ 0), 0)]

private def block10_126 : List (Multiset ℕ × ℕ) := [
  ((24 ::ₘ 13 ::ₘ 0), 0),
  ((24 ::ₘ 13 ::ₘ 1 ::ₘ 0), 0),
  ((24 ::ₘ 14 ::ₘ 0), 0),
  ((24 ::ₘ 14 ::ₘ 1 ::ₘ 0), 0),
  ((24 ::ₘ 15 ::ₘ 0), 0),
  ((24 ::ₘ 15 ::ₘ 1 ::ₘ 0), 0),
  ((24 ::ₘ 16 ::ₘ 0), 0),
  ((24 ::ₘ 17 ::ₘ 0), 0),
  ((24 ::ₘ 18 ::ₘ 0), 0),
  ((24 ::ₘ 19 ::ₘ 0), 0),
  ((25 ::ₘ 0), 6957042),
  ((25 ::ₘ 1 ::ₘ 0), 8995559),
  ((25 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((25 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((25 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((25 ::ₘ 2 ::ₘ 0), 0)]

private def block10_127 : List (Multiset ℕ × ℕ) := [
  ((25 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((25 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((25 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((25 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((25 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((25 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((25 ::ₘ 3 ::ₘ 0), 0),
  ((25 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((25 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((25 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((25 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((25 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((25 ::ₘ 4 ::ₘ 0), 0),
  ((25 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((25 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((25 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0)]

private def block10_128 : List (Multiset ℕ × ℕ) := [
  ((25 ::ₘ 4 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((25 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((25 ::ₘ 4 ::ₘ 4 ::ₘ 0), 0),
  ((25 ::ₘ 5 ::ₘ 0), 0),
  ((25 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((25 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((25 ::ₘ 5 ::ₘ 2 ::ₘ 0), 0),
  ((25 ::ₘ 5 ::ₘ 3 ::ₘ 0), 0),
  ((25 ::ₘ 5 ::ₘ 4 ::ₘ 0), 0),
  ((25 ::ₘ 6 ::ₘ 0), 0),
  ((25 ::ₘ 6 ::ₘ 1 ::ₘ 0), 0),
  ((25 ::ₘ 6 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((25 ::ₘ 6 ::ₘ 2 ::ₘ 0), 0),
  ((25 ::ₘ 6 ::ₘ 3 ::ₘ 0), 0),
  ((25 ::ₘ 7 ::ₘ 0), 0),
  ((25 ::ₘ 7 ::ₘ 1 ::ₘ 0), 0)]

private def block10_129 : List (Multiset ℕ × ℕ) := [
  ((25 ::ₘ 7 ::ₘ 2 ::ₘ 0), 0),
  ((25 ::ₘ 8 ::ₘ 0), 0),
  ((25 ::ₘ 8 ::ₘ 1 ::ₘ 0), 0),
  ((25 ::ₘ 8 ::ₘ 2 ::ₘ 0), 0),
  ((25 ::ₘ 9 ::ₘ 0), 0),
  ((25 ::ₘ 9 ::ₘ 1 ::ₘ 0), 0),
  ((25 ::ₘ 9 ::ₘ 2 ::ₘ 0), 0),
  ((25 ::ₘ 10 ::ₘ 0), 0),
  ((25 ::ₘ 10 ::ₘ 1 ::ₘ 0), 0),
  ((25 ::ₘ 11 ::ₘ 0), 0),
  ((25 ::ₘ 11 ::ₘ 1 ::ₘ 0), 0),
  ((25 ::ₘ 12 ::ₘ 0), 0),
  ((25 ::ₘ 12 ::ₘ 1 ::ₘ 0), 0),
  ((25 ::ₘ 13 ::ₘ 0), 0),
  ((25 ::ₘ 13 ::ₘ 1 ::ₘ 0), 0),
  ((25 ::ₘ 14 ::ₘ 0), 0)]

private def block10_130 : List (Multiset ℕ × ℕ) := [
  ((25 ::ₘ 14 ::ₘ 1 ::ₘ 0), 0),
  ((25 ::ₘ 15 ::ₘ 0), 0),
  ((25 ::ₘ 16 ::ₘ 0), 0),
  ((25 ::ₘ 17 ::ₘ 0), 0),
  ((25 ::ₘ 18 ::ₘ 0), 0),
  ((26 ::ₘ 0), 7130464),
  ((26 ::ₘ 1 ::ₘ 0), 9215745),
  ((26 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((26 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((26 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((26 ::ₘ 2 ::ₘ 0), 0),
  ((26 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((26 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((26 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((26 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((26 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0)]

private def block10_131 : List (Multiset ℕ × ℕ) := [
  ((26 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((26 ::ₘ 3 ::ₘ 0), 0),
  ((26 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((26 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((26 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((26 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((26 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((26 ::ₘ 4 ::ₘ 0), 0),
  ((26 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((26 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((26 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((26 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((26 ::ₘ 4 ::ₘ 4 ::ₘ 0), 0),
  ((26 ::ₘ 5 ::ₘ 0), 0),
  ((26 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((26 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0)]

private def block10_132 : List (Multiset ℕ × ℕ) := [
  ((26 ::ₘ 5 ::ₘ 2 ::ₘ 0), 0),
  ((26 ::ₘ 5 ::ₘ 3 ::ₘ 0), 0),
  ((26 ::ₘ 6 ::ₘ 0), 0),
  ((26 ::ₘ 6 ::ₘ 1 ::ₘ 0), 0),
  ((26 ::ₘ 6 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((26 ::ₘ 6 ::ₘ 2 ::ₘ 0), 0),
  ((26 ::ₘ 6 ::ₘ 3 ::ₘ 0), 0),
  ((26 ::ₘ 7 ::ₘ 0), 0),
  ((26 ::ₘ 7 ::ₘ 1 ::ₘ 0), 0),
  ((26 ::ₘ 7 ::ₘ 2 ::ₘ 0), 0),
  ((26 ::ₘ 8 ::ₘ 0), 0),
  ((26 ::ₘ 8 ::ₘ 1 ::ₘ 0), 0),
  ((26 ::ₘ 8 ::ₘ 2 ::ₘ 0), 0),
  ((26 ::ₘ 9 ::ₘ 0), 0),
  ((26 ::ₘ 9 ::ₘ 1 ::ₘ 0), 0),
  ((26 ::ₘ 10 ::ₘ 0), 0)]

private def block10_133 : List (Multiset ℕ × ℕ) := [
  ((26 ::ₘ 10 ::ₘ 1 ::ₘ 0), 0),
  ((26 ::ₘ 11 ::ₘ 0), 0),
  ((26 ::ₘ 11 ::ₘ 1 ::ₘ 0), 0),
  ((26 ::ₘ 12 ::ₘ 0), 0),
  ((26 ::ₘ 12 ::ₘ 1 ::ₘ 0), 0),
  ((26 ::ₘ 13 ::ₘ 0), 0),
  ((26 ::ₘ 13 ::ₘ 1 ::ₘ 0), 0),
  ((26 ::ₘ 14 ::ₘ 0), 0),
  ((26 ::ₘ 15 ::ₘ 0), 0),
  ((26 ::ₘ 16 ::ₘ 0), 0),
  ((26 ::ₘ 17 ::ₘ 0), 0),
  ((27 ::ₘ 0), 7302345),
  ((27 ::ₘ 1 ::ₘ 0), 9433867),
  ((27 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((27 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((27 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0)]

private def block10_134 : List (Multiset ℕ × ℕ) := [
  ((27 ::ₘ 2 ::ₘ 0), 0),
  ((27 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((27 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((27 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((27 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((27 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((27 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((27 ::ₘ 3 ::ₘ 0), 0),
  ((27 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((27 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((27 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((27 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((27 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((27 ::ₘ 4 ::ₘ 0), 0),
  ((27 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((27 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0)]

private def block10_135 : List (Multiset ℕ × ℕ) := [
  ((27 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((27 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((27 ::ₘ 4 ::ₘ 4 ::ₘ 0), 0),
  ((27 ::ₘ 5 ::ₘ 0), 0),
  ((27 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((27 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((27 ::ₘ 5 ::ₘ 2 ::ₘ 0), 0),
  ((27 ::ₘ 5 ::ₘ 3 ::ₘ 0), 0),
  ((27 ::ₘ 6 ::ₘ 0), 0),
  ((27 ::ₘ 6 ::ₘ 1 ::ₘ 0), 0),
  ((27 ::ₘ 6 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((27 ::ₘ 6 ::ₘ 2 ::ₘ 0), 0),
  ((27 ::ₘ 6 ::ₘ 3 ::ₘ 0), 0),
  ((27 ::ₘ 7 ::ₘ 0), 0),
  ((27 ::ₘ 7 ::ₘ 1 ::ₘ 0), 0),
  ((27 ::ₘ 7 ::ₘ 2 ::ₘ 0), 0)]

private def block10_136 : List (Multiset ℕ × ℕ) := [
  ((27 ::ₘ 8 ::ₘ 0), 0),
  ((27 ::ₘ 8 ::ₘ 1 ::ₘ 0), 0),
  ((27 ::ₘ 8 ::ₘ 2 ::ₘ 0), 0),
  ((27 ::ₘ 9 ::ₘ 0), 0),
  ((27 ::ₘ 9 ::ₘ 1 ::ₘ 0), 0),
  ((27 ::ₘ 10 ::ₘ 0), 0),
  ((27 ::ₘ 10 ::ₘ 1 ::ₘ 0), 0),
  ((27 ::ₘ 11 ::ₘ 0), 0),
  ((27 ::ₘ 11 ::ₘ 1 ::ₘ 0), 0),
  ((27 ::ₘ 12 ::ₘ 0), 0),
  ((27 ::ₘ 12 ::ₘ 1 ::ₘ 0), 0),
  ((27 ::ₘ 13 ::ₘ 0), 0),
  ((27 ::ₘ 13 ::ₘ 1 ::ₘ 0), 0),
  ((27 ::ₘ 14 ::ₘ 0), 0),
  ((27 ::ₘ 15 ::ₘ 0), 0),
  ((27 ::ₘ 16 ::ₘ 0), 0)]

private def block10_137 : List (Multiset ℕ × ℕ) := [
  ((28 ::ₘ 0), 7472762),
  ((28 ::ₘ 1 ::ₘ 0), 9650029),
  ((28 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((28 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((28 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((28 ::ₘ 2 ::ₘ 0), 0),
  ((28 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((28 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((28 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((28 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((28 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((28 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((28 ::ₘ 3 ::ₘ 0), 0),
  ((28 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((28 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((28 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0)]

private def block10_138 : List (Multiset ℕ × ℕ) := [
  ((28 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((28 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((28 ::ₘ 4 ::ₘ 0), 0),
  ((28 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((28 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((28 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((28 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((28 ::ₘ 4 ::ₘ 4 ::ₘ 0), 0),
  ((28 ::ₘ 5 ::ₘ 0), 0),
  ((28 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((28 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((28 ::ₘ 5 ::ₘ 2 ::ₘ 0), 0),
  ((28 ::ₘ 5 ::ₘ 3 ::ₘ 0), 0),
  ((28 ::ₘ 6 ::ₘ 0), 0),
  ((28 ::ₘ 6 ::ₘ 1 ::ₘ 0), 0),
  ((28 ::ₘ 6 ::ₘ 2 ::ₘ 0), 0)]

private def block10_139 : List (Multiset ℕ × ℕ) := [
  ((28 ::ₘ 7 ::ₘ 0), 0),
  ((28 ::ₘ 7 ::ₘ 1 ::ₘ 0), 0),
  ((28 ::ₘ 7 ::ₘ 2 ::ₘ 0), 0),
  ((28 ::ₘ 8 ::ₘ 0), 0),
  ((28 ::ₘ 8 ::ₘ 1 ::ₘ 0), 0),
  ((28 ::ₘ 8 ::ₘ 2 ::ₘ 0), 0),
  ((28 ::ₘ 9 ::ₘ 0), 0),
  ((28 ::ₘ 9 ::ₘ 1 ::ₘ 0), 0),
  ((28 ::ₘ 10 ::ₘ 0), 0),
  ((28 ::ₘ 10 ::ₘ 1 ::ₘ 0), 0),
  ((28 ::ₘ 11 ::ₘ 0), 0),
  ((28 ::ₘ 11 ::ₘ 1 ::ₘ 0), 0),
  ((28 ::ₘ 12 ::ₘ 0), 0),
  ((28 ::ₘ 12 ::ₘ 1 ::ₘ 0), 0),
  ((28 ::ₘ 13 ::ₘ 0), 0),
  ((28 ::ₘ 14 ::ₘ 0), 0)]

private def block10_140 : List (Multiset ℕ × ℕ) := [
  ((28 ::ₘ 15 ::ₘ 0), 0),
  ((29 ::ₘ 0), 7641786),
  ((29 ::ₘ 1 ::ₘ 0), 9864325),
  ((29 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((29 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((29 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((29 ::ₘ 2 ::ₘ 0), 0),
  ((29 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((29 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((29 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((29 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((29 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((29 ::ₘ 3 ::ₘ 0), 0),
  ((29 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((29 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((29 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0)]

private def block10_141 : List (Multiset ℕ × ℕ) := [
  ((29 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((29 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((29 ::ₘ 4 ::ₘ 0), 0),
  ((29 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((29 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((29 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((29 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((29 ::ₘ 4 ::ₘ 4 ::ₘ 0), 0),
  ((29 ::ₘ 5 ::ₘ 0), 0),
  ((29 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((29 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((29 ::ₘ 5 ::ₘ 2 ::ₘ 0), 0),
  ((29 ::ₘ 5 ::ₘ 3 ::ₘ 0), 0),
  ((29 ::ₘ 6 ::ₘ 0), 0),
  ((29 ::ₘ 6 ::ₘ 1 ::ₘ 0), 0),
  ((29 ::ₘ 6 ::ₘ 2 ::ₘ 0), 0)]

private def block10_142 : List (Multiset ℕ × ℕ) := [
  ((29 ::ₘ 7 ::ₘ 0), 0),
  ((29 ::ₘ 7 ::ₘ 1 ::ₘ 0), 0),
  ((29 ::ₘ 7 ::ₘ 2 ::ₘ 0), 0),
  ((29 ::ₘ 8 ::ₘ 0), 0),
  ((29 ::ₘ 8 ::ₘ 1 ::ₘ 0), 0),
  ((29 ::ₘ 9 ::ₘ 0), 0),
  ((29 ::ₘ 9 ::ₘ 1 ::ₘ 0), 0),
  ((29 ::ₘ 10 ::ₘ 0), 0),
  ((29 ::ₘ 10 ::ₘ 1 ::ₘ 0), 0),
  ((29 ::ₘ 11 ::ₘ 0), 0),
  ((29 ::ₘ 11 ::ₘ 1 ::ₘ 0), 0),
  ((29 ::ₘ 12 ::ₘ 0), 0),
  ((29 ::ₘ 12 ::ₘ 1 ::ₘ 0), 0),
  ((29 ::ₘ 13 ::ₘ 0), 0),
  ((29 ::ₘ 14 ::ₘ 0), 0),
  ((30 ::ₘ 0), 7809482)]

private def block10_143 : List (Multiset ℕ × ℕ) := [
  ((30 ::ₘ 1 ::ₘ 0), 0),
  ((30 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((30 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((30 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((30 ::ₘ 2 ::ₘ 0), 0),
  ((30 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((30 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((30 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((30 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((30 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((30 ::ₘ 3 ::ₘ 0), 0),
  ((30 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((30 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((30 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((30 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((30 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0)]

private def block10_144 : List (Multiset ℕ × ℕ) := [
  ((30 ::ₘ 4 ::ₘ 0), 0),
  ((30 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((30 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((30 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((30 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((30 ::ₘ 4 ::ₘ 4 ::ₘ 0), 0),
  ((30 ::ₘ 5 ::ₘ 0), 0),
  ((30 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((30 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((30 ::ₘ 5 ::ₘ 2 ::ₘ 0), 0),
  ((30 ::ₘ 5 ::ₘ 3 ::ₘ 0), 0),
  ((30 ::ₘ 6 ::ₘ 0), 0),
  ((30 ::ₘ 6 ::ₘ 1 ::ₘ 0), 0),
  ((30 ::ₘ 6 ::ₘ 2 ::ₘ 0), 0),
  ((30 ::ₘ 7 ::ₘ 0), 0),
  ((30 ::ₘ 7 ::ₘ 1 ::ₘ 0), 0)]

private def block10_145 : List (Multiset ℕ × ℕ) := [
  ((30 ::ₘ 7 ::ₘ 2 ::ₘ 0), 0),
  ((30 ::ₘ 8 ::ₘ 0), 0),
  ((30 ::ₘ 8 ::ₘ 1 ::ₘ 0), 0),
  ((30 ::ₘ 9 ::ₘ 0), 0),
  ((30 ::ₘ 9 ::ₘ 1 ::ₘ 0), 0),
  ((30 ::ₘ 10 ::ₘ 0), 0),
  ((30 ::ₘ 10 ::ₘ 1 ::ₘ 0), 0),
  ((30 ::ₘ 11 ::ₘ 0), 0),
  ((30 ::ₘ 11 ::ₘ 1 ::ₘ 0), 0),
  ((30 ::ₘ 12 ::ₘ 0), 0),
  ((30 ::ₘ 13 ::ₘ 0), 0),
  ((31 ::ₘ 0), 7975910),
  ((31 ::ₘ 1 ::ₘ 0), 0),
  ((31 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((31 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((31 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0)]

private def block10_146 : List (Multiset ℕ × ℕ) := [
  ((31 ::ₘ 2 ::ₘ 0), 0),
  ((31 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((31 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((31 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((31 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((31 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((31 ::ₘ 3 ::ₘ 0), 0),
  ((31 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((31 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((31 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((31 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((31 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((31 ::ₘ 4 ::ₘ 0), 0),
  ((31 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((31 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((31 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0)]

private def block10_147 : List (Multiset ℕ × ℕ) := [
  ((31 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((31 ::ₘ 4 ::ₘ 4 ::ₘ 0), 0),
  ((31 ::ₘ 5 ::ₘ 0), 0),
  ((31 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((31 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((31 ::ₘ 5 ::ₘ 2 ::ₘ 0), 0),
  ((31 ::ₘ 5 ::ₘ 3 ::ₘ 0), 0),
  ((31 ::ₘ 6 ::ₘ 0), 0),
  ((31 ::ₘ 6 ::ₘ 1 ::ₘ 0), 0),
  ((31 ::ₘ 6 ::ₘ 2 ::ₘ 0), 0),
  ((31 ::ₘ 7 ::ₘ 0), 0),
  ((31 ::ₘ 7 ::ₘ 1 ::ₘ 0), 0),
  ((31 ::ₘ 7 ::ₘ 2 ::ₘ 0), 0),
  ((31 ::ₘ 8 ::ₘ 0), 0),
  ((31 ::ₘ 8 ::ₘ 1 ::ₘ 0), 0),
  ((31 ::ₘ 9 ::ₘ 0), 0)]

private def block10_148 : List (Multiset ℕ × ℕ) := [
  ((31 ::ₘ 9 ::ₘ 1 ::ₘ 0), 0),
  ((31 ::ₘ 10 ::ₘ 0), 0),
  ((31 ::ₘ 10 ::ₘ 1 ::ₘ 0), 0),
  ((31 ::ₘ 11 ::ₘ 0), 0),
  ((31 ::ₘ 11 ::ₘ 1 ::ₘ 0), 0),
  ((31 ::ₘ 12 ::ₘ 0), 0),
  ((32 ::ₘ 0), 8141126),
  ((32 ::ₘ 1 ::ₘ 0), 0),
  ((32 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((32 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((32 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((32 ::ₘ 2 ::ₘ 0), 0),
  ((32 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((32 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((32 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((32 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0)]

private def block10_149 : List (Multiset ℕ × ℕ) := [
  ((32 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((32 ::ₘ 3 ::ₘ 0), 0),
  ((32 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((32 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((32 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((32 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((32 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((32 ::ₘ 4 ::ₘ 0), 0),
  ((32 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((32 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((32 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((32 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((32 ::ₘ 5 ::ₘ 0), 0),
  ((32 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((32 ::ₘ 5 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((32 ::ₘ 5 ::ₘ 2 ::ₘ 0), 0)]

private def block10_150 : List (Multiset ℕ × ℕ) := [
  ((32 ::ₘ 5 ::ₘ 3 ::ₘ 0), 0),
  ((32 ::ₘ 6 ::ₘ 0), 0),
  ((32 ::ₘ 6 ::ₘ 1 ::ₘ 0), 0),
  ((32 ::ₘ 6 ::ₘ 2 ::ₘ 0), 0),
  ((32 ::ₘ 7 ::ₘ 0), 0),
  ((32 ::ₘ 7 ::ₘ 1 ::ₘ 0), 0),
  ((32 ::ₘ 7 ::ₘ 2 ::ₘ 0), 0),
  ((32 ::ₘ 8 ::ₘ 0), 0),
  ((32 ::ₘ 8 ::ₘ 1 ::ₘ 0), 0),
  ((32 ::ₘ 9 ::ₘ 0), 0),
  ((32 ::ₘ 9 ::ₘ 1 ::ₘ 0), 0),
  ((32 ::ₘ 10 ::ₘ 0), 0),
  ((32 ::ₘ 10 ::ₘ 1 ::ₘ 0), 0),
  ((32 ::ₘ 11 ::ₘ 0), 0),
  ((33 ::ₘ 0), 8305180),
  ((33 ::ₘ 1 ::ₘ 0), 0)]

private def block10_151 : List (Multiset ℕ × ℕ) := [
  ((33 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((33 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((33 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((33 ::ₘ 2 ::ₘ 0), 0),
  ((33 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((33 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((33 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((33 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((33 ::ₘ 3 ::ₘ 0), 0),
  ((33 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((33 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((33 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((33 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((33 ::ₘ 4 ::ₘ 0), 0),
  ((33 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((33 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0)]

private def block10_152 : List (Multiset ℕ × ℕ) := [
  ((33 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((33 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((33 ::ₘ 5 ::ₘ 0), 0),
  ((33 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((33 ::ₘ 5 ::ₘ 2 ::ₘ 0), 0),
  ((33 ::ₘ 6 ::ₘ 0), 0),
  ((33 ::ₘ 6 ::ₘ 1 ::ₘ 0), 0),
  ((33 ::ₘ 6 ::ₘ 2 ::ₘ 0), 0),
  ((33 ::ₘ 7 ::ₘ 0), 0),
  ((33 ::ₘ 7 ::ₘ 1 ::ₘ 0), 0),
  ((33 ::ₘ 8 ::ₘ 0), 0),
  ((33 ::ₘ 8 ::ₘ 1 ::ₘ 0), 0),
  ((33 ::ₘ 9 ::ₘ 0), 0),
  ((33 ::ₘ 9 ::ₘ 1 ::ₘ 0), 0),
  ((33 ::ₘ 10 ::ₘ 0), 0),
  ((34 ::ₘ 0), 8468121)]

private def block10_153 : List (Multiset ℕ × ℕ) := [
  ((34 ::ₘ 1 ::ₘ 0), 0),
  ((34 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((34 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((34 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((34 ::ₘ 2 ::ₘ 0), 0),
  ((34 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((34 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((34 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((34 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((34 ::ₘ 3 ::ₘ 0), 0),
  ((34 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((34 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((34 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((34 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((34 ::ₘ 4 ::ₘ 0), 0),
  ((34 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0)]

private def block10_154 : List (Multiset ℕ × ℕ) := [
  ((34 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((34 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((34 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((34 ::ₘ 5 ::ₘ 0), 0),
  ((34 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((34 ::ₘ 5 ::ₘ 2 ::ₘ 0), 0),
  ((34 ::ₘ 6 ::ₘ 0), 0),
  ((34 ::ₘ 6 ::ₘ 1 ::ₘ 0), 0),
  ((34 ::ₘ 6 ::ₘ 2 ::ₘ 0), 0),
  ((34 ::ₘ 7 ::ₘ 0), 0),
  ((34 ::ₘ 7 ::ₘ 1 ::ₘ 0), 0),
  ((34 ::ₘ 8 ::ₘ 0), 0),
  ((34 ::ₘ 8 ::ₘ 1 ::ₘ 0), 0),
  ((34 ::ₘ 9 ::ₘ 0), 0),
  ((35 ::ₘ 0), 8629992),
  ((35 ::ₘ 1 ::ₘ 0), 0)]

private def block10_155 : List (Multiset ℕ × ℕ) := [
  ((35 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((35 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((35 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((35 ::ₘ 2 ::ₘ 0), 0),
  ((35 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((35 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((35 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((35 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((35 ::ₘ 3 ::ₘ 0), 0),
  ((35 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((35 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((35 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((35 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((35 ::ₘ 4 ::ₘ 0), 0),
  ((35 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((35 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0)]

private def block10_156 : List (Multiset ℕ × ℕ) := [
  ((35 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((35 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((35 ::ₘ 5 ::ₘ 0), 0),
  ((35 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((35 ::ₘ 5 ::ₘ 2 ::ₘ 0), 0),
  ((35 ::ₘ 6 ::ₘ 0), 0),
  ((35 ::ₘ 6 ::ₘ 1 ::ₘ 0), 0),
  ((35 ::ₘ 6 ::ₘ 2 ::ₘ 0), 0),
  ((35 ::ₘ 7 ::ₘ 0), 0),
  ((35 ::ₘ 7 ::ₘ 1 ::ₘ 0), 0),
  ((35 ::ₘ 8 ::ₘ 0), 0),
  ((36 ::ₘ 0), 8790835),
  ((36 ::ₘ 1 ::ₘ 0), 0),
  ((36 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((36 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((36 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0)]

private def block10_157 : List (Multiset ℕ × ℕ) := [
  ((36 ::ₘ 2 ::ₘ 0), 0),
  ((36 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((36 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((36 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((36 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((36 ::ₘ 3 ::ₘ 0), 0),
  ((36 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((36 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((36 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((36 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((36 ::ₘ 4 ::ₘ 0), 0),
  ((36 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((36 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((36 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((36 ::ₘ 4 ::ₘ 3 ::ₘ 0), 0),
  ((36 ::ₘ 5 ::ₘ 0), 0)]

private def block10_158 : List (Multiset ℕ × ℕ) := [
  ((36 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((36 ::ₘ 5 ::ₘ 2 ::ₘ 0), 0),
  ((36 ::ₘ 6 ::ₘ 0), 0),
  ((36 ::ₘ 6 ::ₘ 1 ::ₘ 0), 0),
  ((36 ::ₘ 7 ::ₘ 0), 0),
  ((37 ::ₘ 0), 8950689),
  ((37 ::ₘ 1 ::ₘ 0), 0),
  ((37 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((37 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((37 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((37 ::ₘ 2 ::ₘ 0), 0),
  ((37 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((37 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((37 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((37 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((37 ::ₘ 3 ::ₘ 0), 0)]

private def block10_159 : List (Multiset ℕ × ℕ) := [
  ((37 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((37 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((37 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((37 ::ₘ 3 ::ₘ 3 ::ₘ 0), 0),
  ((37 ::ₘ 4 ::ₘ 0), 0),
  ((37 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((37 ::ₘ 4 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((37 ::ₘ 4 ::ₘ 2 ::ₘ 0), 0),
  ((37 ::ₘ 5 ::ₘ 0), 0),
  ((37 ::ₘ 5 ::ₘ 1 ::ₘ 0), 0),
  ((37 ::ₘ 6 ::ₘ 0), 0),
  ((38 ::ₘ 0), 9109589),
  ((38 ::ₘ 1 ::ₘ 0), 0),
  ((38 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((38 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((38 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0)]

private def block10_160 : List (Multiset ℕ × ℕ) := [
  ((38 ::ₘ 2 ::ₘ 0), 0),
  ((38 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((38 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((38 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((38 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((38 ::ₘ 3 ::ₘ 0), 0),
  ((38 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((38 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((38 ::ₘ 3 ::ₘ 2 ::ₘ 0), 0),
  ((38 ::ₘ 4 ::ₘ 0), 0),
  ((38 ::ₘ 4 ::ₘ 1 ::ₘ 0), 0),
  ((38 ::ₘ 5 ::ₘ 0), 0),
  ((39 ::ₘ 0), 9267570),
  ((39 ::ₘ 1 ::ₘ 0), 0),
  ((39 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((39 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0)]

private def block10_161 : List (Multiset ℕ × ℕ) := [
  ((39 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((39 ::ₘ 2 ::ₘ 0), 0),
  ((39 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((39 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((39 ::ₘ 2 ::ₘ 2 ::ₘ 0), 0),
  ((39 ::ₘ 3 ::ₘ 0), 0),
  ((39 ::ₘ 3 ::ₘ 1 ::ₘ 0), 0),
  ((39 ::ₘ 4 ::ₘ 0), 0),
  ((40 ::ₘ 0), 9424663),
  ((40 ::ₘ 1 ::ₘ 0), 0),
  ((40 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((40 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((40 ::ₘ 2 ::ₘ 0), 0),
  ((40 ::ₘ 2 ::ₘ 1 ::ₘ 0), 0),
  ((40 ::ₘ 3 ::ₘ 0), 0),
  ((41 ::ₘ 0), 9580898)]

private def block10_162 : List (Multiset ℕ × ℕ) := [
  ((41 ::ₘ 1 ::ₘ 0), 0),
  ((41 ::ₘ 1 ::ₘ 1 ::ₘ 0), 0),
  ((41 ::ₘ 2 ::ₘ 0), 0),
  ((42 ::ₘ 0), 9736304),
  ((42 ::ₘ 1 ::ₘ 0), 0),
  ((43 ::ₘ 0), 9890907)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_0 : ∀ p ∈ block10_0, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_1 : ∀ p ∈ block10_1, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_2 : ∀ p ∈ block10_2, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_3 : ∀ p ∈ block10_3, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_4 : ∀ p ∈ block10_4, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_5 : ∀ p ∈ block10_5, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_6 : ∀ p ∈ block10_6, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_7 : ∀ p ∈ block10_7, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_8 : ∀ p ∈ block10_8, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_9 : ∀ p ∈ block10_9, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_10 : ∀ p ∈ block10_10, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_11 : ∀ p ∈ block10_11, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_12 : ∀ p ∈ block10_12, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_13 : ∀ p ∈ block10_13, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_14 : ∀ p ∈ block10_14, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_15 : ∀ p ∈ block10_15, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_16 : ∀ p ∈ block10_16, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_17 : ∀ p ∈ block10_17, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_18 : ∀ p ∈ block10_18, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_19 : ∀ p ∈ block10_19, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_20 : ∀ p ∈ block10_20, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_21 : ∀ p ∈ block10_21, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_22 : ∀ p ∈ block10_22, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_23 : ∀ p ∈ block10_23, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_24 : ∀ p ∈ block10_24, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_25 : ∀ p ∈ block10_25, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_26 : ∀ p ∈ block10_26, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_27 : ∀ p ∈ block10_27, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_28 : ∀ p ∈ block10_28, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_29 : ∀ p ∈ block10_29, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_30 : ∀ p ∈ block10_30, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_31 : ∀ p ∈ block10_31, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_32 : ∀ p ∈ block10_32, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_33 : ∀ p ∈ block10_33, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_34 : ∀ p ∈ block10_34, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_35 : ∀ p ∈ block10_35, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_36 : ∀ p ∈ block10_36, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_37 : ∀ p ∈ block10_37, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_38 : ∀ p ∈ block10_38, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_39 : ∀ p ∈ block10_39, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_40 : ∀ p ∈ block10_40, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_41 : ∀ p ∈ block10_41, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_42 : ∀ p ∈ block10_42, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_43 : ∀ p ∈ block10_43, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_44 : ∀ p ∈ block10_44, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_45 : ∀ p ∈ block10_45, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_46 : ∀ p ∈ block10_46, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_47 : ∀ p ∈ block10_47, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_48 : ∀ p ∈ block10_48, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_49 : ∀ p ∈ block10_49, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_50 : ∀ p ∈ block10_50, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_51 : ∀ p ∈ block10_51, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_52 : ∀ p ∈ block10_52, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_53 : ∀ p ∈ block10_53, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_54 : ∀ p ∈ block10_54, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_55 : ∀ p ∈ block10_55, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_56 : ∀ p ∈ block10_56, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_57 : ∀ p ∈ block10_57, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_58 : ∀ p ∈ block10_58, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_59 : ∀ p ∈ block10_59, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_60 : ∀ p ∈ block10_60, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_61 : ∀ p ∈ block10_61, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_62 : ∀ p ∈ block10_62, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_63 : ∀ p ∈ block10_63, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_64 : ∀ p ∈ block10_64, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_65 : ∀ p ∈ block10_65, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_66 : ∀ p ∈ block10_66, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_67 : ∀ p ∈ block10_67, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_68 : ∀ p ∈ block10_68, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_69 : ∀ p ∈ block10_69, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_70 : ∀ p ∈ block10_70, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_71 : ∀ p ∈ block10_71, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_72 : ∀ p ∈ block10_72, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_73 : ∀ p ∈ block10_73, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_74 : ∀ p ∈ block10_74, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_75 : ∀ p ∈ block10_75, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_76 : ∀ p ∈ block10_76, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_77 : ∀ p ∈ block10_77, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_78 : ∀ p ∈ block10_78, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_79 : ∀ p ∈ block10_79, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_80 : ∀ p ∈ block10_80, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_81 : ∀ p ∈ block10_81, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_82 : ∀ p ∈ block10_82, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_83 : ∀ p ∈ block10_83, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_84 : ∀ p ∈ block10_84, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_85 : ∀ p ∈ block10_85, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_86 : ∀ p ∈ block10_86, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_87 : ∀ p ∈ block10_87, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_88 : ∀ p ∈ block10_88, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_89 : ∀ p ∈ block10_89, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_90 : ∀ p ∈ block10_90, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_91 : ∀ p ∈ block10_91, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_92 : ∀ p ∈ block10_92, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_93 : ∀ p ∈ block10_93, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_94 : ∀ p ∈ block10_94, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_95 : ∀ p ∈ block10_95, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_96 : ∀ p ∈ block10_96, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_97 : ∀ p ∈ block10_97, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_98 : ∀ p ∈ block10_98, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_99 : ∀ p ∈ block10_99, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_100 : ∀ p ∈ block10_100, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_101 : ∀ p ∈ block10_101, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_102 : ∀ p ∈ block10_102, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_103 : ∀ p ∈ block10_103, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_104 : ∀ p ∈ block10_104, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_105 : ∀ p ∈ block10_105, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_106 : ∀ p ∈ block10_106, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_107 : ∀ p ∈ block10_107, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_108 : ∀ p ∈ block10_108, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_109 : ∀ p ∈ block10_109, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_110 : ∀ p ∈ block10_110, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_111 : ∀ p ∈ block10_111, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_112 : ∀ p ∈ block10_112, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_113 : ∀ p ∈ block10_113, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_114 : ∀ p ∈ block10_114, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_115 : ∀ p ∈ block10_115, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_116 : ∀ p ∈ block10_116, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_117 : ∀ p ∈ block10_117, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_118 : ∀ p ∈ block10_118, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_119 : ∀ p ∈ block10_119, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_120 : ∀ p ∈ block10_120, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_121 : ∀ p ∈ block10_121, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_122 : ∀ p ∈ block10_122, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_123 : ∀ p ∈ block10_123, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_124 : ∀ p ∈ block10_124, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_125 : ∀ p ∈ block10_125, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_126 : ∀ p ∈ block10_126, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_127 : ∀ p ∈ block10_127, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_128 : ∀ p ∈ block10_128, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_129 : ∀ p ∈ block10_129, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_130 : ∀ p ∈ block10_130, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_131 : ∀ p ∈ block10_131, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_132 : ∀ p ∈ block10_132, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_133 : ∀ p ∈ block10_133, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_134 : ∀ p ∈ block10_134, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_135 : ∀ p ∈ block10_135, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_136 : ∀ p ∈ block10_136, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_137 : ∀ p ∈ block10_137, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_138 : ∀ p ∈ block10_138, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_139 : ∀ p ∈ block10_139, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_140 : ∀ p ∈ block10_140, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_141 : ∀ p ∈ block10_141, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_142 : ∀ p ∈ block10_142, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_143 : ∀ p ∈ block10_143, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_144 : ∀ p ∈ block10_144, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_145 : ∀ p ∈ block10_145, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_146 : ∀ p ∈ block10_146, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_147 : ∀ p ∈ block10_147, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_148 : ∀ p ∈ block10_148, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_149 : ∀ p ∈ block10_149, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_150 : ∀ p ∈ block10_150, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_151 : ∀ p ∈ block10_151, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_152 : ∀ p ∈ block10_152, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_153 : ∀ p ∈ block10_153, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_154 : ∀ p ∈ block10_154, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_155 : ∀ p ∈ block10_155, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_156 : ∀ p ∈ block10_156, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_157 : ∀ p ∈ block10_157, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_158 : ∀ p ∈ block10_158, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_159 : ∀ p ∈ block10_159, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_160 : ∀ p ∈ block10_160, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_161 : ∀ p ∈ block10_161, rowValid 10 1000000 p := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem valid_block10_162 : ∀ p ∈ block10_162, rowValid 10 1000000 p := by decide +kernel

private def rows10_0_0 := block10_0 ++ block10_1
private theorem ok_rows10_0_0 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_0) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_0 p h
  · exact valid_block10_1 p h

private def rows10_0_1 := block10_2 ++ block10_3
private theorem ok_rows10_0_1 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_1) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_2 p h
  · exact valid_block10_3 p h

private def rows10_0_2 := block10_4 ++ block10_5
private theorem ok_rows10_0_2 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_2) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_4 p h
  · exact valid_block10_5 p h

private def rows10_0_3 := block10_6 ++ block10_7
private theorem ok_rows10_0_3 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_3) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_6 p h
  · exact valid_block10_7 p h

private def rows10_0_4 := block10_8 ++ block10_9
private theorem ok_rows10_0_4 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_4) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_8 p h
  · exact valid_block10_9 p h

private def rows10_0_5 := block10_10 ++ block10_11
private theorem ok_rows10_0_5 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_5) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_10 p h
  · exact valid_block10_11 p h

private def rows10_0_6 := block10_12 ++ block10_13
private theorem ok_rows10_0_6 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_6) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_12 p h
  · exact valid_block10_13 p h

private def rows10_0_7 := block10_14 ++ block10_15
private theorem ok_rows10_0_7 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_7) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_14 p h
  · exact valid_block10_15 p h

private def rows10_0_8 := block10_16 ++ block10_17
private theorem ok_rows10_0_8 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_8) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_16 p h
  · exact valid_block10_17 p h

private def rows10_0_9 := block10_18 ++ block10_19
private theorem ok_rows10_0_9 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_9) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_18 p h
  · exact valid_block10_19 p h

private def rows10_0_10 := block10_20 ++ block10_21
private theorem ok_rows10_0_10 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_10) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_20 p h
  · exact valid_block10_21 p h

private def rows10_0_11 := block10_22 ++ block10_23
private theorem ok_rows10_0_11 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_11) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_22 p h
  · exact valid_block10_23 p h

private def rows10_0_12 := block10_24 ++ block10_25
private theorem ok_rows10_0_12 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_12) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_24 p h
  · exact valid_block10_25 p h

private def rows10_0_13 := block10_26 ++ block10_27
private theorem ok_rows10_0_13 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_13) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_26 p h
  · exact valid_block10_27 p h

private def rows10_0_14 := block10_28 ++ block10_29
private theorem ok_rows10_0_14 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_14) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_28 p h
  · exact valid_block10_29 p h

private def rows10_0_15 := block10_30 ++ block10_31
private theorem ok_rows10_0_15 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_15) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_30 p h
  · exact valid_block10_31 p h

private def rows10_0_16 := block10_32 ++ block10_33
private theorem ok_rows10_0_16 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_16) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_32 p h
  · exact valid_block10_33 p h

private def rows10_0_17 := block10_34 ++ block10_35
private theorem ok_rows10_0_17 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_17) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_34 p h
  · exact valid_block10_35 p h

private def rows10_0_18 := block10_36 ++ block10_37
private theorem ok_rows10_0_18 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_18) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_36 p h
  · exact valid_block10_37 p h

private def rows10_0_19 := block10_38 ++ block10_39
private theorem ok_rows10_0_19 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_19) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_38 p h
  · exact valid_block10_39 p h

private def rows10_0_20 := block10_40 ++ block10_41
private theorem ok_rows10_0_20 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_20) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_40 p h
  · exact valid_block10_41 p h

private def rows10_0_21 := block10_42 ++ block10_43
private theorem ok_rows10_0_21 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_21) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_42 p h
  · exact valid_block10_43 p h

private def rows10_0_22 := block10_44 ++ block10_45
private theorem ok_rows10_0_22 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_22) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_44 p h
  · exact valid_block10_45 p h

private def rows10_0_23 := block10_46 ++ block10_47
private theorem ok_rows10_0_23 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_23) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_46 p h
  · exact valid_block10_47 p h

private def rows10_0_24 := block10_48 ++ block10_49
private theorem ok_rows10_0_24 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_24) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_48 p h
  · exact valid_block10_49 p h

private def rows10_0_25 := block10_50 ++ block10_51
private theorem ok_rows10_0_25 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_25) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_50 p h
  · exact valid_block10_51 p h

private def rows10_0_26 := block10_52 ++ block10_53
private theorem ok_rows10_0_26 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_26) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_52 p h
  · exact valid_block10_53 p h

private def rows10_0_27 := block10_54 ++ block10_55
private theorem ok_rows10_0_27 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_27) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_54 p h
  · exact valid_block10_55 p h

private def rows10_0_28 := block10_56 ++ block10_57
private theorem ok_rows10_0_28 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_28) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_56 p h
  · exact valid_block10_57 p h

private def rows10_0_29 := block10_58 ++ block10_59
private theorem ok_rows10_0_29 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_29) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_58 p h
  · exact valid_block10_59 p h

private def rows10_0_30 := block10_60 ++ block10_61
private theorem ok_rows10_0_30 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_30) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_60 p h
  · exact valid_block10_61 p h

private def rows10_0_31 := block10_62 ++ block10_63
private theorem ok_rows10_0_31 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_31) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_62 p h
  · exact valid_block10_63 p h

private def rows10_0_32 := block10_64 ++ block10_65
private theorem ok_rows10_0_32 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_32) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_64 p h
  · exact valid_block10_65 p h

private def rows10_0_33 := block10_66 ++ block10_67
private theorem ok_rows10_0_33 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_33) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_66 p h
  · exact valid_block10_67 p h

private def rows10_0_34 := block10_68 ++ block10_69
private theorem ok_rows10_0_34 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_34) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_68 p h
  · exact valid_block10_69 p h

private def rows10_0_35 := block10_70 ++ block10_71
private theorem ok_rows10_0_35 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_35) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_70 p h
  · exact valid_block10_71 p h

private def rows10_0_36 := block10_72 ++ block10_73
private theorem ok_rows10_0_36 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_36) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_72 p h
  · exact valid_block10_73 p h

private def rows10_0_37 := block10_74 ++ block10_75
private theorem ok_rows10_0_37 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_37) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_74 p h
  · exact valid_block10_75 p h

private def rows10_0_38 := block10_76 ++ block10_77
private theorem ok_rows10_0_38 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_38) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_76 p h
  · exact valid_block10_77 p h

private def rows10_0_39 := block10_78 ++ block10_79
private theorem ok_rows10_0_39 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_39) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_78 p h
  · exact valid_block10_79 p h

private def rows10_0_40 := block10_80 ++ block10_81
private theorem ok_rows10_0_40 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_40) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_80 p h
  · exact valid_block10_81 p h

private def rows10_0_41 := block10_82 ++ block10_83
private theorem ok_rows10_0_41 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_41) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_82 p h
  · exact valid_block10_83 p h

private def rows10_0_42 := block10_84 ++ block10_85
private theorem ok_rows10_0_42 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_42) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_84 p h
  · exact valid_block10_85 p h

private def rows10_0_43 := block10_86 ++ block10_87
private theorem ok_rows10_0_43 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_43) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_86 p h
  · exact valid_block10_87 p h

private def rows10_0_44 := block10_88 ++ block10_89
private theorem ok_rows10_0_44 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_44) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_88 p h
  · exact valid_block10_89 p h

private def rows10_0_45 := block10_90 ++ block10_91
private theorem ok_rows10_0_45 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_45) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_90 p h
  · exact valid_block10_91 p h

private def rows10_0_46 := block10_92 ++ block10_93
private theorem ok_rows10_0_46 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_46) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_92 p h
  · exact valid_block10_93 p h

private def rows10_0_47 := block10_94 ++ block10_95
private theorem ok_rows10_0_47 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_47) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_94 p h
  · exact valid_block10_95 p h

private def rows10_0_48 := block10_96 ++ block10_97
private theorem ok_rows10_0_48 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_48) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_96 p h
  · exact valid_block10_97 p h

private def rows10_0_49 := block10_98 ++ block10_99
private theorem ok_rows10_0_49 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_49) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_98 p h
  · exact valid_block10_99 p h

private def rows10_0_50 := block10_100 ++ block10_101
private theorem ok_rows10_0_50 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_50) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_100 p h
  · exact valid_block10_101 p h

private def rows10_0_51 := block10_102 ++ block10_103
private theorem ok_rows10_0_51 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_51) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_102 p h
  · exact valid_block10_103 p h

private def rows10_0_52 := block10_104 ++ block10_105
private theorem ok_rows10_0_52 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_52) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_104 p h
  · exact valid_block10_105 p h

private def rows10_0_53 := block10_106 ++ block10_107
private theorem ok_rows10_0_53 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_53) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_106 p h
  · exact valid_block10_107 p h

private def rows10_0_54 := block10_108 ++ block10_109
private theorem ok_rows10_0_54 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_54) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_108 p h
  · exact valid_block10_109 p h

private def rows10_0_55 := block10_110 ++ block10_111
private theorem ok_rows10_0_55 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_55) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_110 p h
  · exact valid_block10_111 p h

private def rows10_0_56 := block10_112 ++ block10_113
private theorem ok_rows10_0_56 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_56) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_112 p h
  · exact valid_block10_113 p h

private def rows10_0_57 := block10_114 ++ block10_115
private theorem ok_rows10_0_57 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_57) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_114 p h
  · exact valid_block10_115 p h

private def rows10_0_58 := block10_116 ++ block10_117
private theorem ok_rows10_0_58 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_58) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_116 p h
  · exact valid_block10_117 p h

private def rows10_0_59 := block10_118 ++ block10_119
private theorem ok_rows10_0_59 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_59) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_118 p h
  · exact valid_block10_119 p h

private def rows10_0_60 := block10_120 ++ block10_121
private theorem ok_rows10_0_60 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_60) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_120 p h
  · exact valid_block10_121 p h

private def rows10_0_61 := block10_122 ++ block10_123
private theorem ok_rows10_0_61 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_61) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_122 p h
  · exact valid_block10_123 p h

private def rows10_0_62 := block10_124 ++ block10_125
private theorem ok_rows10_0_62 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_62) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_124 p h
  · exact valid_block10_125 p h

private def rows10_0_63 := block10_126 ++ block10_127
private theorem ok_rows10_0_63 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_63) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_126 p h
  · exact valid_block10_127 p h

private def rows10_0_64 := block10_128 ++ block10_129
private theorem ok_rows10_0_64 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_64) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_128 p h
  · exact valid_block10_129 p h

private def rows10_0_65 := block10_130 ++ block10_131
private theorem ok_rows10_0_65 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_65) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_130 p h
  · exact valid_block10_131 p h

private def rows10_0_66 := block10_132 ++ block10_133
private theorem ok_rows10_0_66 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_66) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_132 p h
  · exact valid_block10_133 p h

private def rows10_0_67 := block10_134 ++ block10_135
private theorem ok_rows10_0_67 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_67) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_134 p h
  · exact valid_block10_135 p h

private def rows10_0_68 := block10_136 ++ block10_137
private theorem ok_rows10_0_68 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_68) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_136 p h
  · exact valid_block10_137 p h

private def rows10_0_69 := block10_138 ++ block10_139
private theorem ok_rows10_0_69 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_69) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_138 p h
  · exact valid_block10_139 p h

private def rows10_0_70 := block10_140 ++ block10_141
private theorem ok_rows10_0_70 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_70) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_140 p h
  · exact valid_block10_141 p h

private def rows10_0_71 := block10_142 ++ block10_143
private theorem ok_rows10_0_71 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_71) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_142 p h
  · exact valid_block10_143 p h

private def rows10_0_72 := block10_144 ++ block10_145
private theorem ok_rows10_0_72 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_72) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_144 p h
  · exact valid_block10_145 p h

private def rows10_0_73 := block10_146 ++ block10_147
private theorem ok_rows10_0_73 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_73) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_146 p h
  · exact valid_block10_147 p h

private def rows10_0_74 := block10_148 ++ block10_149
private theorem ok_rows10_0_74 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_74) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_148 p h
  · exact valid_block10_149 p h

private def rows10_0_75 := block10_150 ++ block10_151
private theorem ok_rows10_0_75 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_75) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_150 p h
  · exact valid_block10_151 p h

private def rows10_0_76 := block10_152 ++ block10_153
private theorem ok_rows10_0_76 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_76) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_152 p h
  · exact valid_block10_153 p h

private def rows10_0_77 := block10_154 ++ block10_155
private theorem ok_rows10_0_77 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_77) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_154 p h
  · exact valid_block10_155 p h

private def rows10_0_78 := block10_156 ++ block10_157
private theorem ok_rows10_0_78 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_78) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_156 p h
  · exact valid_block10_157 p h

private def rows10_0_79 := block10_158 ++ block10_159
private theorem ok_rows10_0_79 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_79) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_158 p h
  · exact valid_block10_159 p h

private def rows10_0_80 := block10_160 ++ block10_161
private theorem ok_rows10_0_80 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_0_80) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact valid_block10_160 p h
  · exact valid_block10_161 p h

private def rows10_1_0 := rows10_0_0 ++ rows10_0_1
private theorem ok_rows10_1_0 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_0) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_0 p h
  · exact ok_rows10_0_1 p h

private def rows10_1_1 := rows10_0_2 ++ rows10_0_3
private theorem ok_rows10_1_1 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_1) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_2 p h
  · exact ok_rows10_0_3 p h

private def rows10_1_2 := rows10_0_4 ++ rows10_0_5
private theorem ok_rows10_1_2 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_2) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_4 p h
  · exact ok_rows10_0_5 p h

private def rows10_1_3 := rows10_0_6 ++ rows10_0_7
private theorem ok_rows10_1_3 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_3) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_6 p h
  · exact ok_rows10_0_7 p h

private def rows10_1_4 := rows10_0_8 ++ rows10_0_9
private theorem ok_rows10_1_4 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_4) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_8 p h
  · exact ok_rows10_0_9 p h

private def rows10_1_5 := rows10_0_10 ++ rows10_0_11
private theorem ok_rows10_1_5 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_5) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_10 p h
  · exact ok_rows10_0_11 p h

private def rows10_1_6 := rows10_0_12 ++ rows10_0_13
private theorem ok_rows10_1_6 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_6) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_12 p h
  · exact ok_rows10_0_13 p h

private def rows10_1_7 := rows10_0_14 ++ rows10_0_15
private theorem ok_rows10_1_7 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_7) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_14 p h
  · exact ok_rows10_0_15 p h

private def rows10_1_8 := rows10_0_16 ++ rows10_0_17
private theorem ok_rows10_1_8 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_8) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_16 p h
  · exact ok_rows10_0_17 p h

private def rows10_1_9 := rows10_0_18 ++ rows10_0_19
private theorem ok_rows10_1_9 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_9) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_18 p h
  · exact ok_rows10_0_19 p h

private def rows10_1_10 := rows10_0_20 ++ rows10_0_21
private theorem ok_rows10_1_10 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_10) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_20 p h
  · exact ok_rows10_0_21 p h

private def rows10_1_11 := rows10_0_22 ++ rows10_0_23
private theorem ok_rows10_1_11 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_11) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_22 p h
  · exact ok_rows10_0_23 p h

private def rows10_1_12 := rows10_0_24 ++ rows10_0_25
private theorem ok_rows10_1_12 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_12) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_24 p h
  · exact ok_rows10_0_25 p h

private def rows10_1_13 := rows10_0_26 ++ rows10_0_27
private theorem ok_rows10_1_13 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_13) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_26 p h
  · exact ok_rows10_0_27 p h

private def rows10_1_14 := rows10_0_28 ++ rows10_0_29
private theorem ok_rows10_1_14 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_14) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_28 p h
  · exact ok_rows10_0_29 p h

private def rows10_1_15 := rows10_0_30 ++ rows10_0_31
private theorem ok_rows10_1_15 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_15) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_30 p h
  · exact ok_rows10_0_31 p h

private def rows10_1_16 := rows10_0_32 ++ rows10_0_33
private theorem ok_rows10_1_16 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_16) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_32 p h
  · exact ok_rows10_0_33 p h

private def rows10_1_17 := rows10_0_34 ++ rows10_0_35
private theorem ok_rows10_1_17 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_17) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_34 p h
  · exact ok_rows10_0_35 p h

private def rows10_1_18 := rows10_0_36 ++ rows10_0_37
private theorem ok_rows10_1_18 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_18) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_36 p h
  · exact ok_rows10_0_37 p h

private def rows10_1_19 := rows10_0_38 ++ rows10_0_39
private theorem ok_rows10_1_19 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_19) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_38 p h
  · exact ok_rows10_0_39 p h

private def rows10_1_20 := rows10_0_40 ++ rows10_0_41
private theorem ok_rows10_1_20 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_20) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_40 p h
  · exact ok_rows10_0_41 p h

private def rows10_1_21 := rows10_0_42 ++ rows10_0_43
private theorem ok_rows10_1_21 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_21) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_42 p h
  · exact ok_rows10_0_43 p h

private def rows10_1_22 := rows10_0_44 ++ rows10_0_45
private theorem ok_rows10_1_22 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_22) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_44 p h
  · exact ok_rows10_0_45 p h

private def rows10_1_23 := rows10_0_46 ++ rows10_0_47
private theorem ok_rows10_1_23 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_23) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_46 p h
  · exact ok_rows10_0_47 p h

private def rows10_1_24 := rows10_0_48 ++ rows10_0_49
private theorem ok_rows10_1_24 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_24) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_48 p h
  · exact ok_rows10_0_49 p h

private def rows10_1_25 := rows10_0_50 ++ rows10_0_51
private theorem ok_rows10_1_25 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_25) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_50 p h
  · exact ok_rows10_0_51 p h

private def rows10_1_26 := rows10_0_52 ++ rows10_0_53
private theorem ok_rows10_1_26 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_26) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_52 p h
  · exact ok_rows10_0_53 p h

private def rows10_1_27 := rows10_0_54 ++ rows10_0_55
private theorem ok_rows10_1_27 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_27) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_54 p h
  · exact ok_rows10_0_55 p h

private def rows10_1_28 := rows10_0_56 ++ rows10_0_57
private theorem ok_rows10_1_28 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_28) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_56 p h
  · exact ok_rows10_0_57 p h

private def rows10_1_29 := rows10_0_58 ++ rows10_0_59
private theorem ok_rows10_1_29 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_29) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_58 p h
  · exact ok_rows10_0_59 p h

private def rows10_1_30 := rows10_0_60 ++ rows10_0_61
private theorem ok_rows10_1_30 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_30) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_60 p h
  · exact ok_rows10_0_61 p h

private def rows10_1_31 := rows10_0_62 ++ rows10_0_63
private theorem ok_rows10_1_31 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_31) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_62 p h
  · exact ok_rows10_0_63 p h

private def rows10_1_32 := rows10_0_64 ++ rows10_0_65
private theorem ok_rows10_1_32 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_32) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_64 p h
  · exact ok_rows10_0_65 p h

private def rows10_1_33 := rows10_0_66 ++ rows10_0_67
private theorem ok_rows10_1_33 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_33) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_66 p h
  · exact ok_rows10_0_67 p h

private def rows10_1_34 := rows10_0_68 ++ rows10_0_69
private theorem ok_rows10_1_34 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_34) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_68 p h
  · exact ok_rows10_0_69 p h

private def rows10_1_35 := rows10_0_70 ++ rows10_0_71
private theorem ok_rows10_1_35 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_35) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_70 p h
  · exact ok_rows10_0_71 p h

private def rows10_1_36 := rows10_0_72 ++ rows10_0_73
private theorem ok_rows10_1_36 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_36) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_72 p h
  · exact ok_rows10_0_73 p h

private def rows10_1_37 := rows10_0_74 ++ rows10_0_75
private theorem ok_rows10_1_37 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_37) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_74 p h
  · exact ok_rows10_0_75 p h

private def rows10_1_38 := rows10_0_76 ++ rows10_0_77
private theorem ok_rows10_1_38 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_38) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_76 p h
  · exact ok_rows10_0_77 p h

private def rows10_1_39 := rows10_0_78 ++ rows10_0_79
private theorem ok_rows10_1_39 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_39) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_78 p h
  · exact ok_rows10_0_79 p h

private def rows10_1_40 := rows10_0_80 ++ block10_162
private theorem ok_rows10_1_40 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_1_40) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_0_80 p h
  · exact valid_block10_162 p h

private def rows10_2_0 := rows10_1_0 ++ rows10_1_1
private theorem ok_rows10_2_0 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_2_0) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_1_0 p h
  · exact ok_rows10_1_1 p h

private def rows10_2_1 := rows10_1_2 ++ rows10_1_3
private theorem ok_rows10_2_1 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_2_1) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_1_2 p h
  · exact ok_rows10_1_3 p h

private def rows10_2_2 := rows10_1_4 ++ rows10_1_5
private theorem ok_rows10_2_2 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_2_2) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_1_4 p h
  · exact ok_rows10_1_5 p h

private def rows10_2_3 := rows10_1_6 ++ rows10_1_7
private theorem ok_rows10_2_3 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_2_3) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_1_6 p h
  · exact ok_rows10_1_7 p h

private def rows10_2_4 := rows10_1_8 ++ rows10_1_9
private theorem ok_rows10_2_4 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_2_4) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_1_8 p h
  · exact ok_rows10_1_9 p h

private def rows10_2_5 := rows10_1_10 ++ rows10_1_11
private theorem ok_rows10_2_5 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_2_5) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_1_10 p h
  · exact ok_rows10_1_11 p h

private def rows10_2_6 := rows10_1_12 ++ rows10_1_13
private theorem ok_rows10_2_6 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_2_6) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_1_12 p h
  · exact ok_rows10_1_13 p h

private def rows10_2_7 := rows10_1_14 ++ rows10_1_15
private theorem ok_rows10_2_7 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_2_7) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_1_14 p h
  · exact ok_rows10_1_15 p h

private def rows10_2_8 := rows10_1_16 ++ rows10_1_17
private theorem ok_rows10_2_8 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_2_8) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_1_16 p h
  · exact ok_rows10_1_17 p h

private def rows10_2_9 := rows10_1_18 ++ rows10_1_19
private theorem ok_rows10_2_9 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_2_9) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_1_18 p h
  · exact ok_rows10_1_19 p h

private def rows10_2_10 := rows10_1_20 ++ rows10_1_21
private theorem ok_rows10_2_10 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_2_10) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_1_20 p h
  · exact ok_rows10_1_21 p h

private def rows10_2_11 := rows10_1_22 ++ rows10_1_23
private theorem ok_rows10_2_11 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_2_11) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_1_22 p h
  · exact ok_rows10_1_23 p h

private def rows10_2_12 := rows10_1_24 ++ rows10_1_25
private theorem ok_rows10_2_12 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_2_12) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_1_24 p h
  · exact ok_rows10_1_25 p h

private def rows10_2_13 := rows10_1_26 ++ rows10_1_27
private theorem ok_rows10_2_13 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_2_13) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_1_26 p h
  · exact ok_rows10_1_27 p h

private def rows10_2_14 := rows10_1_28 ++ rows10_1_29
private theorem ok_rows10_2_14 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_2_14) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_1_28 p h
  · exact ok_rows10_1_29 p h

private def rows10_2_15 := rows10_1_30 ++ rows10_1_31
private theorem ok_rows10_2_15 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_2_15) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_1_30 p h
  · exact ok_rows10_1_31 p h

private def rows10_2_16 := rows10_1_32 ++ rows10_1_33
private theorem ok_rows10_2_16 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_2_16) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_1_32 p h
  · exact ok_rows10_1_33 p h

private def rows10_2_17 := rows10_1_34 ++ rows10_1_35
private theorem ok_rows10_2_17 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_2_17) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_1_34 p h
  · exact ok_rows10_1_35 p h

private def rows10_2_18 := rows10_1_36 ++ rows10_1_37
private theorem ok_rows10_2_18 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_2_18) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_1_36 p h
  · exact ok_rows10_1_37 p h

private def rows10_2_19 := rows10_1_38 ++ rows10_1_39
private theorem ok_rows10_2_19 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_2_19) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_1_38 p h
  · exact ok_rows10_1_39 p h

private def rows10_3_0 := rows10_2_0 ++ rows10_2_1
private theorem ok_rows10_3_0 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_3_0) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_2_0 p h
  · exact ok_rows10_2_1 p h

private def rows10_3_1 := rows10_2_2 ++ rows10_2_3
private theorem ok_rows10_3_1 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_3_1) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_2_2 p h
  · exact ok_rows10_2_3 p h

private def rows10_3_2 := rows10_2_4 ++ rows10_2_5
private theorem ok_rows10_3_2 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_3_2) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_2_4 p h
  · exact ok_rows10_2_5 p h

private def rows10_3_3 := rows10_2_6 ++ rows10_2_7
private theorem ok_rows10_3_3 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_3_3) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_2_6 p h
  · exact ok_rows10_2_7 p h

private def rows10_3_4 := rows10_2_8 ++ rows10_2_9
private theorem ok_rows10_3_4 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_3_4) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_2_8 p h
  · exact ok_rows10_2_9 p h

private def rows10_3_5 := rows10_2_10 ++ rows10_2_11
private theorem ok_rows10_3_5 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_3_5) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_2_10 p h
  · exact ok_rows10_2_11 p h

private def rows10_3_6 := rows10_2_12 ++ rows10_2_13
private theorem ok_rows10_3_6 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_3_6) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_2_12 p h
  · exact ok_rows10_2_13 p h

private def rows10_3_7 := rows10_2_14 ++ rows10_2_15
private theorem ok_rows10_3_7 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_3_7) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_2_14 p h
  · exact ok_rows10_2_15 p h

private def rows10_3_8 := rows10_2_16 ++ rows10_2_17
private theorem ok_rows10_3_8 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_3_8) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_2_16 p h
  · exact ok_rows10_2_17 p h

private def rows10_3_9 := rows10_2_18 ++ rows10_2_19
private theorem ok_rows10_3_9 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_3_9) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_2_18 p h
  · exact ok_rows10_2_19 p h

private def rows10_4_0 := rows10_3_0 ++ rows10_3_1
private theorem ok_rows10_4_0 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_4_0) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_3_0 p h
  · exact ok_rows10_3_1 p h

private def rows10_4_1 := rows10_3_2 ++ rows10_3_3
private theorem ok_rows10_4_1 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_4_1) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_3_2 p h
  · exact ok_rows10_3_3 p h

private def rows10_4_2 := rows10_3_4 ++ rows10_3_5
private theorem ok_rows10_4_2 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_4_2) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_3_4 p h
  · exact ok_rows10_3_5 p h

private def rows10_4_3 := rows10_3_6 ++ rows10_3_7
private theorem ok_rows10_4_3 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_4_3) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_3_6 p h
  · exact ok_rows10_3_7 p h

private def rows10_4_4 := rows10_3_8 ++ rows10_3_9
private theorem ok_rows10_4_4 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_4_4) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_3_8 p h
  · exact ok_rows10_3_9 p h

private def rows10_5_0 := rows10_4_0 ++ rows10_4_1
private theorem ok_rows10_5_0 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_5_0) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_4_0 p h
  · exact ok_rows10_4_1 p h

private def rows10_5_1 := rows10_4_2 ++ rows10_4_3
private theorem ok_rows10_5_1 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_5_1) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_4_2 p h
  · exact ok_rows10_4_3 p h

private def rows10_5_2 := rows10_4_4 ++ rows10_1_40
private theorem ok_rows10_5_2 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_5_2) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_4_4 p h
  · exact ok_rows10_1_40 p h

private def rows10_6_0 := rows10_5_0 ++ rows10_5_1
private theorem ok_rows10_6_0 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_6_0) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_5_0 p h
  · exact ok_rows10_5_1 p h

private def rows10_7_0 := rows10_6_0 ++ rows10_5_2
private theorem ok_rows10_7_0 (p : Multiset ℕ × ℕ) (h : p ∈ rows10_7_0) : rowValid 10 1000000 p := by
  rcases List.mem_append.mp h with h|h
  · exact ok_rows10_6_0 p h
  · exact ok_rows10_5_2 p h

private def records10 := rows10_7_0
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 24000 in
private theorem cover10 : records10.map Prod.fst = bags 43 43 43 803 := by decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 24000 in
private theorem unique10 : ∀ p ∈ records10, ∀ q ∈ records10, p.2≠0 → p.2=q.2 → p.1=q.1 := by
  have nd : ((records10.filter (fun p => decide (p.2≠0))).map Prod.snd).Nodup := by decide +kernel
  intro p hp q hq hn eq
  have hp' : p ∈ records10.filter (fun p => decide (p.2≠0)) := List.mem_filter.mpr ⟨hp,by simpa using hn⟩
  have hq' : q ∈ records10.filter (fun p => decide (p.2≠0)) := List.mem_filter.mpr ⟨hq,by simpa [← eq] using hn⟩
  exact congrArg Prod.fst (List.inj_on_of_nodup_map nd hp' hq' eq)

private theorem valid10 (p : Multiset ℕ × ℕ) (hp : p ∈ records10) : rowValid 10 1000000 p := ok_rows10_7_0 p hp

/-- Granvik's conjecture holds for every pair of positive sizes whenever either radius is at most 10. -/
theorem bounded_classification_10 {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (small : (spectralRadius ℂ (B m)).toReal ≤ 10 ∨ (spectralRadius ℂ (B n)).toReal ≤ 10) :
    ((spectralRadius ℂ (B m)).toReal = (spectralRadius ℂ (B n)).toReal ↔ DivisorSpectrum.sig m = DivisorSpectrum.sig n) := by
  have rule {a b : ℕ} (ha : 0<a) (hb : 0<b) (sm : rho a≤10) := table_classifies 10 43 803 1000000 records10 (by decide) (by decide) (by norm_num) (by decide) cover10 valid10 unique10 ha hb sm
  rcases small with small|small
  · exact rule hm hn small
  · exact (eq_comm (a:=(spectralRadius ℂ (B m)).toReal)).trans ((rule hn hm small).trans eq_comm)

end
end DivisorChains


namespace FreshSpectrum
open Filter
open scoped Topology

noncomputable def rate (j : ℕ) : ℝ := (j:ℝ)^5 / 4^(j+1)

theorem rate_nonneg (j : ℕ) : 0 ≤ rate j := by unfold rate; positivity

theorem rate_pos {j : ℕ} (hj : 0<j) : 0 < rate j := by unfold rate; positivity

@[simp] theorem rate_four : rate 4 = 1 := by norm_num [rate]

private theorem rate_step (j : ℕ) (hj : 4≤j) : rate (j+1)<rate j := by
  have p : (0:ℝ)<4^(j+1) := by positivity
  rw [rate,rate,pow_succ (4:ℝ) (j+1),div_lt_div_iff₀ (by positivity) p]
  push_cast
  have hi : (4:ℝ) ≤ j := by exact_mod_cast hj
  let x : ℝ := j-4
  have hx : 0 ≤ x := sub_nonneg.mpr hi
  have e : (j:ℝ) = x+4 := by dsimp [x]; ring
  have curve : ((j:ℝ)+1)^5 < 4*j^5 := by
    rw [e]; nlinarith [pow_nonneg hx 2,pow_nonneg hx 3,pow_nonneg hx 4,pow_nonneg hx 5]
  calc
    _ < (4*(j:ℝ)^5)*4^(j+1) := mul_lt_mul_of_pos_right curve p
    _ = _ := by ring

private theorem rate_drop {j k : ℕ} (hj : 4≤j) (h : j<k) : rate k < rate j := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|lt
    · subst k; exact rate_step j hj
    · exact (rate_step k (by omega)).trans (ih lt)

theorem rate_le_one (j : ℕ) : rate j ≤ 1 := by
  by_cases h : j≤4
  · interval_cases j <;> norm_num [rate]
  · exact (rate_drop (j:=4) (by decide) (by omega)).le.trans_eq rate_four

theorem rate_inj : Function.Injective rate := by
  have compare {i j : ℕ} (h : i<j) : rate i ≠ rate j := by
    by_cases hz : i=0
    · subst i; have := rate_pos (j:=j) h; simpa [rate] using this.ne
    by_cases hi : 4 ≤ i
    · exact (rate_drop hi h).ne'
    by_cases hj : j≤9
    · interval_cases i <;> interval_cases j <;> first | omega | norm_num [rate]
    · have small : rate j < rate 9 := rate_drop (by decide) (by omega)
      have large : rate 9 < rate i := by interval_cases i <;> first | omega | norm_num [rate]
      exact (small.trans large).ne'
  intro i j eq; by_contra ne; rcases lt_or_gt_of_ne ne with lt|gt
  · exact compare lt eq
  · exact compare gt eq.symm

private theorem rate_tends_to_zero : Tendsto rate atTop (𝓝 0) := by
  have h := (summable_pow_mul_geometric_of_norm_lt_one 5 (r := (1/4:ℝ)) (by norm_num)).tendsto_atTop_zero
  convert! h.div_const 4 using 1
  · ext j; simp [rate,pow_succ,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
  · simp

/-- The nonzero terms of any nonempty positive support have a unique largest rate. -/
theorem max_rate {w : ℕ → ℝ} (exists_pos : ∃ j : ℕ, 0<j ∧ w j ≠ 0) :
    ∃ t : ℕ, w t ≠ 0 ∧ 0 < rate t ∧ ∀ j, w j ≠ 0 → j≠t → rate j < rate t := by
  classical
  obtain ⟨j,hj,hz⟩ := exists_pos
  obtain ⟨K,hK⟩ := eventually_atTop.mp (rate_tends_to_zero.eventually_lt_const (rate_pos hj))
  let S := (Finset.range (max K j+1)).filter (fun i => w i ≠ 0)
  have inc : j∈S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hz⟩
  obtain ⟨t,ht,largest⟩ := S.exists_max_image rate ⟨j,inc⟩
  have bound := largest j inc
  refine ⟨t,(Finset.mem_filter.mp ht).2,(rate_pos hj).trans_le bound,?_⟩
  intro i wi ne
  by_cases low : i < max K j+1
  · exact lt_of_le_of_ne (largest i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr low,wi⟩)) (fun e => ne (rate_inj e))
  · exact (hK i (by omega)).trans_le bound

end FreshSpectrum

namespace FreshSpectrum
open ArithmeticFunction DivisorChains
open scoped zeta
noncomputable section

abbrev weight (n j : ℕ) : ℝ := ((ζ^j) n : ℕ)
abbrev radius (n : ℕ) : ℝ := (spectralRadius ℂ (B n)).toReal

private theorem weight_ext {n u k : ℕ} (hn : 0<n) (hu : 0<u) (hk : 0<k)
    (s : DivisorSpectrum.sig u = DivisorSpectrum.sig n + Multiset.replicate k 1) (j : ℕ) :
    weight u j = weight n j * j^k := by
  cases j with
  | zero =>
    have ne : u≠1 := by
      rintro rfl; have hc := congrArg Multiset.card s; simp [DivisorSpectrum.sig] at hc; omega
    simp [weight,one_apply,ne,Nat.ne_of_gt hk]
  | succ j =>
    simp only [weight,DivisorSpectrum.zeta_power _ hn.ne',DivisorSpectrum.zeta_power _ hu.ne',s,DivisorSpectrum.count,
      Multiset.map_add,Multiset.map_replicate,Multiset.prod_add,Multiset.prod_replicate,Nat.cast_mul,Nat.cast_pow]
    rw [← Nat.choose_symm_add (a:=1) (b:=j),Nat.choose_one_right]; push_cast; ring

private theorem power_identity (j h : ℕ) (z : ℝ) :
    (j:ℝ)^(5*h)*z^(j+1) = rate j ^ h * ((4:ℝ)^h * z)^(j+1) := by
  rw [rate,div_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,Nat.mul_comm h (j+1)]
  field_simp

private theorem summand {n u h : ℕ} (hn : 0<n) (hu : 0<u) (hh : 0<h)
    (s : DivisorSpectrum.sig u = DivisorSpectrum.sig n + Multiset.replicate (5*h) 1) (z : ℝ) (j : ℕ) :
    z*(weight u j*z^j) = weight n j * rate j^h * ((4:ℝ)^h*z)^(j+1) := by
  rw [weight_ext hn hu (by omega) s]
  calc
    _ = weight n j * ((j:ℝ)^(5*h)*z^(j+1)) := by ring
    _ = _ := by rw [power_identity]; ring

theorem mass_sum {n u h : ℕ} (hn : 0<n) (hu : 0<u) (hh : 0<h)
    (s : DivisorSpectrum.sig u = DivisorSpectrum.sig n + Multiset.replicate (5*h) 1)
    {z : ℝ} (hz : 0<z) (hz1 : z<1) :
    HasSum (fun j : ℕ => weight n j * rate j^h * ((4:ℝ)^h*z)^(j+1)) (z*W u z) := by
  apply HasSum.congr_fun ((summable_counts hu hz hz1).hasSum.mul_left z)
  intro j; exact (summand hn hu hh s z j).symm

private theorem gt_one_of_ext {n u k : ℕ} (hu : 0<u) (hk : 0<k)
    (s : DivisorSpectrum.sig u = DivisorSpectrum.sig n + Multiset.replicate k 1) : 1<u := by
  by_contra! h; have e : u=1 := by omega
  subst u; have hc := congrArg Multiset.card s; simp [DivisorSpectrum.sig] at hc; omega

theorem radius_gt_one {u : ℕ} (hu : 1<u) : 1 < radius u := by
  obtain ⟨r,hr,eq⟩ := root_exists hu
  rw [radius,real_radius hu hr eq,ENNReal.toReal_ofReal (by positivity)]; linarith [inv_pos.mpr hr]

private theorem inverse_argument {L : ℝ} (h : 1<L) : L⁻¹/(1-L⁻¹) = (L-1)⁻¹ := by
  field_simp [show L≠0 by linarith,show L-1≠0 by linarith]

private theorem test_mass {u : ℕ} (hu : 1<u) {L : ℝ} (hl : 1<L) :
    radius u ≤ L ↔ (1-L⁻¹)*(L⁻¹*W u L⁻¹) ≤ 1 := by
  have hz : 0<L⁻¹ := inv_pos.mpr (by linarith)
  have hz1 : L⁻¹<1 := (inv_lt_one₀ (by linarith)).mpr hl
  rw [radius,compare_cutoff hu hl,← inverse_argument hl,factorization_transform (by omega) hz hz1]
  rw [← mul_le_mul_iff_right₀ hz]; have hL : L⁻¹*L=1 := inv_mul_cancel₀ (by linarith)
  rw [hL]; ring_nf

theorem exact_mass {u : ℕ} (hu : 1<u) : (1-(radius u)⁻¹)*((radius u)⁻¹*W u (radius u)⁻¹) = 1 := by
  obtain ⟨r,hr,eq⟩ := root_exists hu
  let L := radius u
  have hl : 1<L := radius_gt_one hu
  have re : L = 1+r⁻¹ := by rw [show L = (spectralRadius ℂ (B u)).toReal from rfl,real_radius hu hr eq,ENNReal.toReal_ofReal (by positivity)]
  have zpos : 0 < L⁻¹ := inv_pos.mpr (by linarith)
  have less : L⁻¹ < 1 := (inv_lt_one₀ (by linarith)).mpr hl
  have e := factorization_transform (n:=u) (by omega) zpos less
  rw [inverse_argument hl,show (L-1)⁻¹=r from by rw [re]; simp,eq,← re] at e
  change (1-L⁻¹)*(L⁻¹*W u L⁻¹) = 1
  calc
    _ = L⁻¹*((1-L⁻¹)*W u L⁻¹) := by ring
    _ = 1 := by rw [← e,inv_mul_cancel₀ (by linarith)]

/-- Along five fresh-prime extensions per stage, the radius is comparable
    with `4^h`, with constants independent of the extension height. -/
theorem bounded_scale {n : ℕ} (hn : 0<n) : ∃ c : ℝ, 0<c ∧ ∀ {u h : ℕ}, 0<u → 0<h →
    DivisorSpectrum.sig u = DivisorSpectrum.sig n + Multiset.replicate (5*h) 1 →
    c ≤ (4:ℝ)^h*(radius u)⁻¹ ∧ (4:ℝ)^h*(radius u)⁻¹ ≤ 2 := by
  let C := 2+W n (1/2)
  have wpos : 0≤W n (1/2) := tsum_nonneg (fun j => mul_nonneg (Nat.cast_nonneg _) (by positivity))
  have C2 : 2≤C := by dsimp [C]; linarith
  have Cpos : 0<C := by linarith
  have ci : 0<C⁻¹ := inv_pos.mpr Cpos
  refine ⟨C⁻¹,ci,?_⟩
  intro u h hu hh s
  have hu' := gt_one_of_ext hu (by omega) s
  have rpos : 0 < radius u := lt_trans zero_lt_one (radius_gt_one hu')
  have growth : (4:ℝ) ≤ 4^h := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤4) hh
  have powpos : 0 < (4:ℝ)^h := by positivity
  constructor
  · let L := C*4^h
    have hl : 1<L := by dsimp [L]; nlinarith
    have hz : 0<L⁻¹ := inv_pos.mpr (by linarith)
    have hz1 : L⁻¹<1 := (inv_lt_one₀ (by linarith)).mpr hl
    have profile := mass_sum hn hu hh s hz hz1
    have scale : (4:ℝ)^h*L⁻¹ = C⁻¹ := by dsimp [L]; field_simp
    rw [scale] at profile
    have hb : ∀j : ℕ, weight n j * rate j^h * (C⁻¹)^(j+1) ≤ C⁻¹*(weight n j * (1/2:ℝ)^j) := by
      intro j
      have x : rate j^h ≤ 1 := pow_le_one₀ (rate_nonneg j) (rate_le_one j)
      have y := pow_le_pow_left₀ ci.le ((inv_le_comm₀ Cpos (by norm_num : (0:ℝ)<1/2)).mpr (by simpa using C2)) j
      rw [pow_succ]; calc
        _ ≤ (weight n j*1)*((1/2:ℝ)^j*C⁻¹) := by gcongr
        _ = _ := by ring
    have sum := profile.tsum_eq ▸ profile.summable.tsum_le_tsum hb ((summable_counts hn (by norm_num : (0:ℝ)<1/2) (by norm_num)).mul_left C⁻¹)
    rw [tsum_mul_left] at sum
    change L⁻¹*W u L⁻¹ ≤ C⁻¹*W n (1/2) at sum
    have last : C⁻¹*W n (1/2) ≤ 1 := by rw [← div_eq_inv_mul,div_le_one Cpos]; dsimp [C]; linarith
    have nonneg : 0 ≤ L⁻¹*W u L⁻¹ := mul_nonneg hz.le (tsum_nonneg (fun _ => by positivity))
    have small : radius u ≤ L := (test_mass hu' hl).mpr (by nlinarith [mul_nonneg hz.le nonneg])
    change radius u ≤ C*4^h at small
    rw [← div_eq_mul_inv,le_div_iff₀ rpos,← div_eq_inv_mul,div_le_iff₀ Cpos]; linarith
  · let L := (4:ℝ)^h/2
    have hl : 1<L := by dsimp [L]; linarith
    have hz : 0<L⁻¹ := inv_pos.mpr (by linarith)
    have hz1 : L⁻¹<1 := (inv_lt_one₀ (by linarith)).mpr hl
    have profile := mass_sum hn hu hh s hz hz1
    have scale : (4:ℝ)^h*L⁻¹ = 2 := by dsimp [L]; field_simp
    rw [scale] at profile
    have term := profile.summable.le_tsum (4:ℕ) (fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (rate_nonneg j) _)) (by positivity))
    rw [profile.tsum_eq,rate_four,one_pow,mul_one] at term
    have positive : (1:ℝ) ≤ weight n 4 := by exact_mod_cast zeta_positive n hn 3
    have invle : L⁻¹≤1/2 := (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by dsimp [L]; norm_num; linarith)
    have large : L < radius u := lt_of_not_ge (fun sm => by
      have upper := (test_mass hu' hl).mp sm
      norm_num at term
      nlinarith [mul_nonneg (show 0≤1/2-L⁻¹ by linarith) (show 0≤L⁻¹*W u L⁻¹ by linarith)])
    rw [← div_eq_mul_inv,div_le_iff₀ rpos]; dsimp [L] at large; linarith

end
end FreshSpectrum

namespace FreshSpectrum
open Filter
open scoped Topology

/-- A nonzero profile has one largest exponential rate. Uniform upper and
    lower bounds on the variable scale keep its contribution visible, while
    dominated convergence removes all the terms with smaller rates. -/
theorem unique_profile {w b : ℕ → ℝ} {c : ℝ} (hc : 0<c)
    (bounds : ∀ h, c ≤ b h ∧ b h ≤ 2)
    (summable : Summable (fun j : ℕ => |w j| * rate j * 2^(j+1)))
    (cancel : ∀ h : ℕ, HasSum (fun j : ℕ => w j*rate j^(h+1)*b h^(j+1)) 0) :
    ∀ j : ℕ, 0<j → w j=0 := by
  by_contra! diff
  obtain ⟨t,wt,rt,largest⟩ := max_rate diff
  let rest (h j : ℕ) := if j=t then 0 else w j*(rate j/rate t)^(h+1)*b h^(j+1)
  let major (j : ℕ) := (|w j| *rate j*2^(j+1))/rate t
  have pbase (h : ℕ) : 0<b h := hc.trans_le (bounds h).1
  have ratio0 (j : ℕ) : 0 ≤ rate j / rate t := div_nonneg (rate_nonneg j) rt.le
  have norm_bound (h j : ℕ) (ne : j≠t) : ‖rest h j‖ ≤ |w j| *(rate j/rate t)^(h+1)*2^(j+1) := by
    simp only [rest,if_neg ne,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (ratio0 j),abs_of_pos (pbase h)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pbase h).le (bounds h).2 _) (mul_nonneg (abs_nonneg _) (pow_nonneg (ratio0 j) _))
  have conv (j : ℕ) : Tendsto (fun h => rest h j) atTop (𝓝 0) := by
    by_cases ne : j=t
    · simp [rest,ne]
    by_cases z : w j=0
    · simp [rest,ne,z]
    apply squeeze_zero_norm (fun h => norm_bound h j ne)
    have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (ratio0 j) ((div_lt_one rt).mpr (largest j z ne))).comp
      (tendsto_add_atTop_nat 1)
    simpa using (lim.const_mul |w j|).mul_const (2^(j+1):ℝ)
  have dominated (h j : ℕ) : ‖rest h j‖ ≤ major j := by
    have nonneg : 0 ≤ major j := div_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (rate_nonneg j)) (by positivity)) rt.le
    by_cases ne : j=t
    · simpa [rest,ne] using nonneg
    by_cases zero : w j=0
    · simpa [rest,ne,zero] using nonneg
    have low : (rate j/rate t)^(h+1) ≤ rate j/rate t := by
      rw [pow_succ]; exact mul_le_of_le_one_left (ratio0 j) (pow_le_one₀ (ratio0 j) ((div_le_one rt).mpr (largest j zero ne).le))
    apply (norm_bound h j ne).trans
    calc
      _ ≤ |w j| *(rate j/rate t)*2^(j+1) := by gcongr
      _ = _ := by unfold major; ring
  have vanish : Tendsto (fun h => ∑' j,rest h j) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (bound:=major) (g:=fun _ => (0:ℝ))
      (summable.div_const _) conv (Eventually.of_forall dominated)
    simpa using h
  have value (h : ℕ) : ∑' j, rest h j = -(w t*b h^(t+1)) := by
    let all (j : ℕ) := w j*(rate j/rate t)^(h+1)*b h^(j+1)
    have allSum : HasSum all 0 := by
      have hs := (cancel h).div_const (rate t^(h+1))
      rw [zero_div] at hs
      refine HasSum.congr_fun hs ?_; intro j; dsimp [all]; rw [div_pow]; ring
    have decomp := allSum.summable.tsum_eq_add_tsum_ite t
    rw [allSum.tsum_eq] at decomp
    change 0 = all t+ ∑' j,ite (j=t) 0 (all j) at decomp
    change (∑' j,ite (j=t) 0 (all j)) = _
    have head : all t = w t*b h^(t+1) := by simp [all,rt.ne']
    linarith
  have floor (h : ℕ) : |w t| *c^(t+1) ≤ ‖∑' j,rest h j‖ := by
    rw [value,Real.norm_eq_abs,abs_neg,abs_mul,abs_pow,abs_of_pos (pbase h)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le (bounds h).1 _) (abs_nonneg _)
  have e : |w t| *c^(t+1) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa using vanish.norm) (Eventually.of_forall floor)
  exact (mul_pos (abs_pos.mpr wt) (pow_pos hc _)).not_ge e

end FreshSpectrum

namespace FreshSpectrum
open ArithmeticFunction DivisorChains
open scoped zeta
noncomputable section

private theorem weight_summable {n : ℕ} (hn : 0<n) :
    Summable (fun j : ℕ => weight n j * rate j * 2^(j+1)) := by
  have geom := summable_pow_mul_geometric_of_norm_lt_one 5 (r := (2/3:ℝ)) (by norm_num)
  let M := ∑' j : ℕ, (j:ℝ)^5*(2/3:ℝ)^j
  have term (j : ℕ) : (j:ℝ)^5*(2/3:ℝ)^j ≤ M := geom.le_tsum j (fun _ _ => by positivity)
  have big := (summable_counts hn (by norm_num : (0:ℝ)<3/4) (by norm_num)).mul_left (M/2)
  apply Summable.of_nonneg_of_le (fun j => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (rate_nonneg j)) (by positivity)) _ big
  intro j
  have algebra : weight n j * rate j * 2^(j+1) = ((j:ℝ)^5*(2/3:ℝ)^j) * (weight n j * (3/4:ℝ)^j) / 2 := by
    rw [rate]; have a : (2/3:ℝ)^j*(3/4:ℝ)^j=(1/2:ℝ)^j := by rw [← mul_pow]; norm_num
    calc
      _ = weight n j * (j:ℝ)^5 * ((2:ℝ)^(j+1)/4^(j+1)) := by ring
      _ = weight n j * (j:ℝ)^5 * ((1/2:ℝ)^(j+1)) := by rw [← div_pow]; norm_num
      _ = _ := by rw [pow_succ (1/2:ℝ) j,← a]; ring
  rw [algebra]
  calc
    _ ≤ M*(weight n j * (3/4:ℝ)^j)/2 := by gcongr; exact term j
    _ = _ := by ring

private theorem difference_summable {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    Summable (fun j : ℕ => |weight a j - weight b j| * rate j * 2^(j+1)) := by
  apply Summable.of_nonneg_of_le (fun j => mul_nonneg (mul_nonneg (abs_nonneg _) (rate_nonneg j)) (by positivity)) _ ((weight_summable ha).add (weight_summable hb))
  intro j; change _ ≤ weight a j*rate j*2^(j+1)+weight b j*rate j*2^(j+1)
  rw [← add_mul,← add_mul]; gcongr
  · exact rate_nonneg j
  have u : 0 ≤ weight a j := Nat.cast_nonneg _
  have v : 0 ≤ weight b j := Nat.cast_nonneg _
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Agreement after every fifth fresh-prime extension forces the original
    prime signatures to coincide. -/
theorem fresh_rigidity {a b : ℕ} (ha : 0<a) (hb : 0<b)
    (u v : ℕ → ℕ) (hu : ∀ h, 0 < u h) (hv : ∀ h, 0 < v h)
    (su : ∀ h, DivisorSpectrum.sig (u h) = DivisorSpectrum.sig a + Multiset.replicate (5*(h+1)) 1)
    (sv : ∀ h, DivisorSpectrum.sig (v h) = DivisorSpectrum.sig b + Multiset.replicate (5*(h+1)) 1)
    (equal : ∀ h, radius (u h) = radius (v h)) : DivisorSpectrum.sig a = DivisorSpectrum.sig b := by
  obtain ⟨c,hc,ub⟩ := bounded_scale ha
  let β (h : ℕ) := (4:ℝ)^(h+1)*(radius (u h))⁻¹
  have bounds (h : ℕ) : c ≤ β h ∧ β h ≤ 2 := ub (hu h) (Nat.succ_pos h) (su h)
  have many {n w : ℕ} (hw : 0<w) (h : ℕ) (sig : DivisorSpectrum.sig w = DivisorSpectrum.sig n + Multiset.replicate (5*(h+1)) 1) : 1<w := by
    by_contra! hle; have e : w=1 := by omega
    subst w; have he := congrArg Multiset.card sig; simp [DivisorSpectrum.sig] at he
  have cancel (h : ℕ) : HasSum (fun j : ℕ => (weight a j-weight b j)*rate j^(h+1)*β h^(j+1)) 0 := by
    let L := radius (u h)
    have pu := many (hu h) h (su h)
    have pv := many (hv h) h (sv h)
    have hl : 1<L := radius_gt_one pu
    have hz : 0<L⁻¹ := inv_pos.mpr (by linarith)
    have less : L⁻¹ < 1 := (inv_lt_one₀ (by linarith)).mpr hl
    have e1 := exact_mass pu
    have e2 := exact_mass pv
    rw [← equal h] at e2
    have em : L⁻¹*W (u h) L⁻¹ = L⁻¹*W (v h) L⁻¹ := by
      apply (mul_right_inj' (show (1-L⁻¹)≠0 by linarith)).mp
      exact e1.trans e2.symm
    have sum := (mass_sum ha (hu h) (Nat.succ_pos h) (su h) hz less).sub (mass_sum hb (hv h) (Nat.succ_pos h) (sv h) hz less)
    rw [em,sub_self] at sum
    apply HasSum.congr_fun sum
    intro j; dsimp [β,L]; ring
  have identified := unique_profile hc bounds (difference_summable ha hb) cancel
  apply (DivisorSpectrum.zeta_powers_identify a b ha.ne' hb.ne').mp
  intro k; have e := sub_eq_zero.mp (identified (k+1) (Nat.succ_pos k)); exact_mod_cast e

/-- Fresh extensions by one distinct prime at a time give a complete
    spectral invariant even if the single-radius converse remains open. -/
theorem all_extensions {a b : ℕ} (ha : 0<a) (hb : 0<b)
    (m n : ℕ → ℕ) (hm : ∀ k, 0 < m k) (hn : ∀ k, 0 < n k)
    (sm : ∀ k, DivisorSpectrum.sig (m k) = DivisorSpectrum.sig a + Multiset.replicate k 1)
    (sn : ∀ k, DivisorSpectrum.sig (n k) = DivisorSpectrum.sig b + Multiset.replicate k 1) :
    (∀ k, radius (m k) = radius (n k)) ↔ DivisorSpectrum.sig a = DivisorSpectrum.sig b := by
  constructor
  · intro h; exact fresh_rigidity ha hb (fun i => m (5*(i+1))) (fun i => n (5*(i+1)))
      (fun _ => hm _) (fun _ => hn _) (fun _ => sm _) (fun _ => sn _) (fun _ => h _)
  · intro s k
    have id : DivisorSpectrum.sig (m k) = DivisorSpectrum.sig (n k) := by rw [sm,sn,s]
    exact congrArg ENNReal.toReal (DivisorSpectrum.same_radius (hm _) (hn _) ((DivisorSpectrum.spectrum_identifies_signature _ _ (hm _) (hn _)).mpr id))

end
end FreshSpectrum

theorem OMA.solution : OMA.R_oeis_a275345_R3.H4 :=
  ⟨fun _ _ hm hn _ le lt => DivisorChains.strict_positive_counts hm hn le lt,
   fun _ _ hm hn small eq => (DivisorChains.bounded_classification_10 hm hn (Or.inl small)).mp eq,
   fun _ _ u v ha hb hu hv su sv eq => (FreshSpectrum.all_extensions ha hb u v hu hv su sv).mp eq⟩
