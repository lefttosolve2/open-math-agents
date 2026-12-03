import OMAStatements.S_oeis_a212435
import Mathlib

namespace OMA.S_oeis_a212435

open PowerSeries
open Finset hiding ext mk


/-- Formal power series `sinh(X)=∑_{m ≥ 0} X^(2m+1) / (2m+1)!`. -/
noncomputable def sP : PowerSeries ℚ :=
  mk fun n => if n % 2=1 then (1 : ℚ) / ((Nat.factorial n : ℕ) : ℚ) else 0

lemma c0c : coeff 0 coshPS=1 := by simp [coshPS]
lemma s0c : coeff 0 sP=0 := by simp [sP]

lemma dcP : derivative ℚ coshPS=sP := by
  apply ext; intro n
  rw [coeff_derivative,coshPS,sP,coeff_mk,coeff_mk]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have h1 : (n+1) % 2=1 := by omega
    simp [h,h1]
  · have h1 : (n+1) % 2=0 := by omega
    simp only [h,h1,↓reduceIte]
    rw [Nat.factorial_succ]; push_cast
    have hn1 : (n : ℚ)+1 ≠ 0 := by positivity
    have hfn : ((Nat.factorial n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hn1,hfn]

lemma dsP : derivative ℚ sP=coshPS := by
  apply ext; intro n
  rw [coeff_derivative,coshPS,sP,coeff_mk,coeff_mk]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have h1 : (n+1) % 2=1 := by omega
    simp only [h,h1,↓reduceIte]
    rw [Nat.factorial_succ]; push_cast
    have hn1 : (n : ℚ)+1 ≠ 0 := by positivity
    have hfn : ((Nat.factorial n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hn1,hfn]
  · have h1 : (n+1) % 2=0 := by omega
    simp [h,h1]

lemma cs2 : coshPS ^ 2 - sP ^ 2=1 := by
  have hderiv : derivative ℚ (coshPS ^ 2 - sP ^ 2)=0 := by
    rw [map_sub,Derivation.leibniz_pow,Derivation.leibniz_pow,dcP,dsP]
    simp only [Nat.cast_ofNat,smul_eq_mul,nsmul_eq_mul]; ring
  apply ext; intro n
  cases n with
  | zero =>
      rw [coeff_zero_eq_constantCoeff,map_sub,map_pow,map_pow,
          ← coeff_zero_eq_constantCoeff,
          c0c,s0c]
      simp
  | succ n =>
      have hc := congrArg (coeff n) hderiv
      rw [coeff_derivative,map_zero] at hc
      have hn1 : (n : ℚ)+1 ≠ 0 := by positivity
      have h0 : coeff (n+1) (coshPS ^ 2 - sP ^ 2)=0 :=
        (mul_eq_zero.mp hc).resolve_right hn1
      rw [h0,coeff_one,if_neg (Nat.succ_ne_zero n)]

lemma cIu : IsUnit coshPS := by
  rw [isUnit_iff_constantCoeff,← coeff_zero_eq_constantCoeff,c0c]
  exact isUnit_one

noncomputable def hP : PowerSeries ℚ :=
  ((cIu.unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)

lemma cmS : coshPS*hP=1 := by
  change (cIu.unit : PowerSeries ℚ)*((cIu.unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)=1
  exact Units.mul_inv cIu.unit

noncomputable def tP : PowerSeries ℚ := sP*hP

lemma h0c : coeff 0 hP=1 := by
  have h0 := congrArg (coeff 0) cmS
  rw [coeff_mul,Nat.antidiagonal_zero,sum_singleton,
      c0c,one_mul,coeff_one,if_pos rfl] at h0
  exact h0

lemma t0c : coeff 0 tP=0 := by
  rw [tP,coeff_zero_eq_constantCoeff,map_mul,
      ← coeff_zero_eq_constantCoeff,s0c,zero_mul]

lemma dhP : derivative ℚ hP=-(hP*tP) := by
  have h0 : derivative ℚ (coshPS*hP)=0 := by
    rw [cmS]; exact Derivation.map_one_eq_zero _
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,dcP] at h0
  have h1 := congrArg (·*hP) h0
  rw [zero_mul] at h1
  calc derivative ℚ hP
    _=(coshPS*hP)*derivative ℚ hP := by rw [cmS,one_mul]
    _=-(hP*tP) := by rw [tP]; linear_combination h1

lemma dtP : derivative ℚ tP=1 - tP ^ 2 := by
  rw [tP,Derivation.leibniz,smul_eq_mul,smul_eq_mul,dsP,dhP]
  calc sP*-(hP*(sP*hP))+hP*coshPS
    _=coshPS*hP - (sP*hP) ^ 2 := by ring
    _=1 - (sP*hP) ^ 2 := by rw [cmS]

/-- `f k=sech(X)*tanh(X)^k`,satisfying the exact ODE `f_k'=k*f_{k-1} - (k+1)*f_{k+1}`. -/
noncomputable def fE (k : ℕ) : PowerSeries ℚ := hP*tP ^ k

lemma df0 : derivative ℚ (fE 0)=-(fE 1) := by
  simp only [fE,pow_zero,mul_one,pow_one,dhP]

lemma dfS (k : ℕ) :
    derivative ℚ (fE (k+1)) =
      C ((k+1 : ℕ) : ℚ)*fE k - C ((k+2 : ℕ) : ℚ)*fE (k+2) := by
  rw [fE,Derivation.leibniz,smul_eq_mul,smul_eq_mul,dhP,Derivation.leibniz_pow,
      nsmul_eq_mul,smul_eq_mul,dtP]
  simp only [Nat.add_sub_cancel,fE]
  have hC1 : ((k+1 : ℕ) : PowerSeries ℚ)=C ((k+1 : ℕ) : ℚ) := by rw [map_natCast]
  have hC2 : C ((k+2 : ℕ) : ℚ)=C ((k+1 : ℕ) : ℚ)+1 := by
    rw [← map_one C,← map_add]; congr 1; push_cast; ring
  rw [hC1,hC2,pow_succ tP (k+1),pow_succ tP k]
  ring

/-- Borel / Laplace transform: `F k=∑_{n ≥ 0} n!*[X^n] (fE k)*X^n`. -/
noncomputable def fO (k : ℕ) : PowerSeries ℚ :=
  mk fun n => ((Nat.factorial n : ℕ) : ℚ)*coeff n (fE k)

lemma f0r : fO 0=1 - X*fO 1 := by
  apply ext; intro n
  cases n with
  | zero =>
      simp [fO,fE,h0c]
  | succ n =>
      rw [map_sub,coeff_one,if_neg (Nat.succ_ne_zero n),zero_sub,
          coeff_succ_X_mul,fO,fO,coeff_mk,coeff_mk]
      have hd := congrArg (coeff n) df0
      rw [coeff_derivative,map_neg] at hd
      rw [Nat.factorial_succ]; push_cast
      linear_combination ((Nat.factorial n : ℕ) : ℚ)*hd

lemma fSr (k : ℕ) :
    fO (k+1) =
      C ((k+1 : ℕ) : ℚ)*X*fO k -
      C ((k+2 : ℕ) : ℚ)*X*fO (k+2) := by
  apply ext; intro n
  cases n with
  | zero =>
      rw [map_sub,mul_assoc,mul_assoc,coeff_C_mul,coeff_C_mul,
          coeff_zero_X_mul,coeff_zero_X_mul,mul_zero,mul_zero,sub_self]
      rw [fO,coeff_mk,Nat.factorial_zero,Nat.cast_one,one_mul,
          fE,coeff_zero_eq_constantCoeff,map_mul,map_pow,
          ← coeff_zero_eq_constantCoeff,t0c,zero_pow (Nat.succ_ne_zero k),mul_zero]
  | succ n =>
      rw [map_sub,mul_assoc,mul_assoc,coeff_C_mul,coeff_C_mul,
          coeff_succ_X_mul,coeff_succ_X_mul,
          fO,fO,fO,coeff_mk,coeff_mk,coeff_mk]
      have hd := congrArg (coeff n) (dfS k)
      rw [coeff_derivative,map_sub,coeff_C_mul,coeff_C_mul] at hd
      rw [Nat.factorial_succ]; push_cast at hd ⊢
      linear_combination ((Nat.factorial n : ℕ) : ℚ)*hd

/-- `fO k` is divisible by `X^k` and its `X^k` coefficient is `k!`.
More cleanly: define `gO k` with `fO k=k!*X^k*gO k` and `coeff 0 (gO k)=1`! -/
lemma cfl (k n : ℕ) (hn : n < k) : coeff n (fE k)=0 := by
  -- Since `tP` has constant term `0`,`tP=X*h` for some `h`,so `tP^k=X^k*h^k`.
  let h : PowerSeries ℚ := mk fun m => coeff (m+1) tP
  have htanh : tP=X*h := by
    apply ext; intro m
    cases m with
    | zero => simp [t0c]
    | succ m => simp [h,coeff_succ_X_mul]
  rw [fE,htanh,mul_pow,mul_comm hP,mul_assoc,coeff_X_pow_mul',if_neg (by omega)]

lemma cfs (k : ℕ) : coeff k (fE k)=1 := by
  have htanh1 : coeff 1 tP=1 := by
    have hd := congrArg (coeff 0) dtP
    rw [coeff_derivative,map_sub,coeff_one,if_pos rfl,
        coeff_zero_eq_constantCoeff,map_pow,← coeff_zero_eq_constantCoeff,
        t0c] at hd
    norm_num at hd; exact hd
  let h : PowerSeries ℚ := mk fun m => coeff (m+1) tP
  have htanh : tP=X*h := by
    apply ext; intro m
    cases m with
    | zero => simp [t0c]
    | succ m => simp [h,coeff_succ_X_mul]
  have hh0 : coeff 0 h=1 := by simp [h,htanh1]
  rw [fE,htanh,mul_pow,mul_comm hP,mul_assoc,coeff_X_pow_mul',
      if_pos (le_refl k),Nat.sub_self,coeff_zero_eq_constantCoeff,map_mul,map_pow,
      ← coeff_zero_eq_constantCoeff,hh0,h0c,one_pow,mul_one]

/-- Normalized series `gO k`: `fO k=C(k!)*X^k*gO k`,with `coeff 0 (gO k)=1`,
and `gO 0=fO 0`,satisfying `gO k=gO (k - 1) - ...` ->
`gO k=gO (k - 1) - (k+1)^2*X^2*gO (k+1)`?
Wait: check! `k!*X^k*gO k=k*X*(k-1)!*X^(k-1)*gO (k-1) - (k+1)*X*(k+1)!*X^(k+1)*gO (k+1)`
Divide by `k!*X^k`: **`gO k=gO (k - 1) - (k+1)^2*X^2*gO (k+1)`**!! -/
noncomputable def gO (k : ℕ) : PowerSeries ℚ :=
  mk fun m => coeff (m+k) (fO k) / ((Nat.factorial k : ℕ) : ℚ)

lemma feG (k : ℕ) :
    fO k=C ((Nat.factorial k : ℕ) : ℚ)*X ^ k*gO k := by
  apply ext; intro n
  rw [mul_assoc,coeff_C_mul,coeff_X_pow_mul']
  split_ifs with hkn
  · rw [gO,coeff_mk,show n - k+k=n by omega]
    have hfk : ((Nat.factorial k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hfk]
  · rw [fO,coeff_mk,cfl k n (by omega),mul_zero,mul_zero]

lemma g0c (k : ℕ) : coeff 0 (gO k)=1 := by
  rw [gO,coeff_mk,zero_add,fO,coeff_mk,cfs,mul_one]
  have hfk : ((Nat.factorial k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  exact div_self hfk

lemma g0r : gO 0=1 - X ^ 2*gO 1 := by
  have h0 := f0r
  rw [feG 0,feG 1] at h0
  simp only [Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,map_one,pow_zero,pow_one,one_mul] at h0
  rw [h0]; ring

lemma gSr (k : ℕ) :
    gO (k+1)=gO k - C (((k+2 : ℕ) : ℚ) ^ 2)*X ^ 2*gO (k+2) := by
  have h := fSr k
  rw [feG (k+1),feG k,feG (k+2)] at h
  apply ext; intro m
  have hc := congrArg (coeff (m+(k+1))) h
  have hfk1 : ((Nat.factorial (k+1) : ℕ) : ℚ)=((k+1 : ℕ) : ℚ)*((Nat.factorial k : ℕ) : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfk2 : ((Nat.factorial (k+2) : ℕ) : ℚ)=((k+2 : ℕ) : ℚ)*((Nat.factorial (k+1) : ℕ) : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h1 : C ((k+1 : ℕ) : ℚ)*X *
        (C ((Nat.factorial k : ℕ) : ℚ)*X ^ k*gO k) =
      C ((Nat.factorial (k+1) : ℕ) : ℚ)*(X ^ (k+1)*gO k) := by
    rw [hfk1,map_mul,pow_succ]; ring
  have h2 : C ((k+2 : ℕ) : ℚ)*X *
        (C ((Nat.factorial (k+2) : ℕ) : ℚ)*X ^ (k+2)*gO (k+2)) =
      C ((Nat.factorial (k+1) : ℕ) : ℚ) *
        (X ^ (k+1)*(C (((k+2 : ℕ) : ℚ) ^ 2)*X ^ 2*gO (k+2))) := by
    rw [hfk2,map_mul,sq,map_mul,pow_succ X (k+1),pow_succ X k]; ring
  rw [h1,h2,mul_assoc (C ((Nat.factorial (k+1) : ℕ) : ℚ)),
      map_sub,coeff_C_mul,coeff_C_mul,coeff_C_mul,
      coeff_X_pow_mul',coeff_X_pow_mul',coeff_X_pow_mul',
      if_pos (by omega),if_pos (by omega),if_pos (by omega),Nat.add_sub_cancel] at hc
  have hfk0 : ((Nat.factorial (k+1) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [map_sub]
  exact mul_left_cancel₀ hfk0 (by linear_combination hc)

/-- General theorem for `s ∈ {1,-1}` (`s^2=1`):
If `T : ℕ → ℚ⟦X⟧` satisfies `T(k)(0)=1` and
`(4*X^2*(k+1)^2*T(k+1)+(1 - s*X)^2)*(T(k) - 1)=-4*X^2*(k+1)^2*T(k+1)`,
then `T(0)=(1 - s*X)*∑_{n ≥ 0} (n!*[X^n] (exp(s*X)*sech(2*X)))*X^n`! -/
theorem mGn (s : ℚ) (_hs : s ^ 2=1) :
    ∀ T : ℕ → PowerSeries ℚ,
      (∀ k,coeff 0 (T k)=1) →
      (∀ k,
        (C (4*((k+1 : ℕ) : ℚ) ^ 2)*X ^ 2*T (k+1) +
          (1 - C s*X) ^ 2)*(T k - 1) =
        -(C (4*((k+1 : ℕ) : ℚ) ^ 2)*X ^ 2*T (k+1))) →
      T 0=(1 - C s*X) *
        mk (fun n => ((Nat.factorial n : ℕ) : ℚ) *
          coeff n (rescale s (exp ℚ)*rescale (2 : ℚ) hP)) := by
  intro T hT0 hTrec
  -- Step 1: Uniqueness of `T`.
  have hT_unique : ∀ (T₁ T₂ : ℕ → PowerSeries ℚ),
      (∀ k,coeff 0 (T₁ k)=1) →
      (∀ k,coeff 0 (T₂ k)=1) →
      (∀ k,
        (C (4*((k+1 : ℕ) : ℚ) ^ 2)*X ^ 2*T₁ (k+1) +
          (1 - C s*X) ^ 2)*(T₁ k - 1) =
        -(C (4*((k+1 : ℕ) : ℚ) ^ 2)*X ^ 2*T₁ (k+1))) →
      (∀ k,
        (C (4*((k+1 : ℕ) : ℚ) ^ 2)*X ^ 2*T₂ (k+1) +
          (1 - C s*X) ^ 2)*(T₂ k - 1) =
        -(C (4*((k+1 : ℕ) : ℚ) ^ 2)*X ^ 2*T₂ (k+1))) →
      ∀ n k,coeff n (T₁ k)=coeff n (T₂ k) := by
    intro T₁ T₂ h0₁ h0₂ hr₁ hr₂ n
    induction n using Nat.strong_induction_on with
    | h N ih =>
      intro k
      by_cases hN0 : N=0
      · subst hN0; rw [h0₁ k,h0₂ k]
      have h1 := congrArg (coeff N) (hr₁ k)
      have h2 := congrArg (coeff N) (hr₂ k)
      set c : PowerSeries ℚ := C (4*((k+1 : ℕ) : ℚ) ^ 2)
      set P : PowerSeries ℚ := (1 - C s*X) ^ 2
      have hP0 : coeff 0 P=1 := by
        rw [coeff_zero_eq_constantCoeff]; simp [P]
      have hX2_eq : ∀ j ≤ N,coeff j (c*X ^ 2*T₁ (k+1)) =
          coeff j (c*X ^ 2*T₂ (k+1)) := by
        intro j hj
        simp only [c,mul_assoc,coeff_C_mul,coeff_X_pow_mul']
        split_ifs with h2j
        · rw [ih (j - 2) (by omega) (k+1)]
        · rfl
      have hD_eq : ∀ j ≤ N,coeff j (c*X ^ 2*T₁ (k+1)+P) =
          coeff j (c*X ^ 2*T₂ (k+1)+P) := by
        intro j hj; rw [map_add,map_add,hX2_eq j hj]
      have hD0 : coeff 0 (c*X ^ 2*T₁ (k+1)+P)=1 := by
        rw [map_add,mul_assoc,coeff_C_mul,coeff_X_pow_mul',if_neg (by omega),
            mul_zero,zero_add,hP0]
      have hRHS : coeff N (-(c*X ^ 2*T₁ (k+1))) =
          coeff N (-(c*X ^ 2*T₂ (k+1))) := by
        rw [map_neg,map_neg,hX2_eq N (le_refl N)]
      rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => coeff a (c*X ^ 2*T₁ (k+1)+P)*coeff b (T₁ k - 1)),
          sum_range_succ'] at h1
      rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => coeff a (c*X ^ 2*T₂ (k+1)+P)*coeff b (T₂ k - 1)),
          sum_range_succ'] at h2
      have hsum : ∑ j ∈ range N,
            coeff (j+1) (c*X ^ 2*T₁ (k+1)+P)*coeff (N - (j+1)) (T₁ k - 1) =
          ∑ j ∈ range N,
            coeff (j+1) (c*X ^ 2*T₂ (k+1)+P)*coeff (N - (j+1)) (T₂ k - 1) := by
        refine sum_congr rfl fun j hj => ?_
        have hjN : j < N := mem_range.mp hj
        rw [hD_eq (j+1) (by omega)]; congr 1
        rw [map_sub,map_sub,ih (N - (j+1)) (by omega) k]
      rw [hsum,Nat.sub_zero,hD0,one_mul,map_sub,coeff_one,if_neg hN0,sub_zero] at h1
      rw [Nat.sub_zero,← hD_eq 0 (Nat.zero_le N),hD0,one_mul,map_sub,coeff_one,if_neg hN0,sub_zero] at h2
      linarith
  -- Step 2: Construct `Tstar k` by substituting `y=2*X / (1 - s*X)` into `gO k / gO (k - 1)`!
  let invS : PowerSeries ℚ := mk fun n => s ^ n
  have hSinv : (1 - C s*X)*invS=1 := by
    apply ext; intro n
    rw [sub_mul,one_mul,map_sub,coeff_one]
    cases n with
    | zero => simp [invS]
    | succ n =>
        rw [if_neg (Nat.succ_ne_zero n),mul_assoc,coeff_C_mul,coeff_succ_X_mul]
        simp only [invS,coeff_mk,pow_succ]; ring
  let yS : PowerSeries ℚ := C (2 : ℚ)*X*invS
  have hyS0 : constantCoeff yS=0 := by simp [yS]
  have hyS_sub : HasSubst yS := HasSubst.of_constantCoeff_zero hyS0
  let φ : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ := substAlgHom hyS_sub
  have hφX : φ X=yS := by
    rw [coe_substAlgHom,subst_X hyS_sub]
  have hφC : ∀ r : ℚ,φ (C r)=C r := fun r => φ.commutes r
  -- Let `H k := φ (gO k)`. Then `coeff 0 (H k)=1`,so `H k` is a unit!
  let H : ℕ → PowerSeries ℚ := fun k => φ (gO k)
  have hH0 : ∀ k,coeff 0 (H k)=1 := fun k => by
    have hsplit : gO k=1+X*mk (fun m => coeff (m+1) (gO k)) := by
      apply ext; intro m
      cases m with
      | zero => simp [g0c]
      | succ m => simp [coeff_succ_X_mul]
    rw [coeff_zero_eq_constantCoeff]
    change constantCoeff (φ (gO k))=1
    rw [hsplit,map_add,map_one,map_mul,hφX,map_add,map_one,map_mul,hyS0,zero_mul,add_zero]
  have hHunit : ∀ k,IsUnit (H k) := fun k => by
    rw [isUnit_iff_constantCoeff,← coeff_zero_eq_constantCoeff,hH0]
    exact isUnit_one
  choose uH huH using hHunit
  let invH : ℕ → PowerSeries ℚ := fun k => ((uH k)⁻¹ : (PowerSeries ℚ)ˣ)
  have hHHinv : ∀ k,H k*invH k=1 := fun k => by
    change H k*((uH k)⁻¹ : (PowerSeries ℚ)ˣ)=1
    rw [← huH k]; exact Units.mul_inv (uH k)
  -- Define `Tstar 0=H 0`,`Tstar (k+1)=H (k+1)*invH k`!
  let Tstar : ℕ → PowerSeries ℚ := fun k => match k with
    | 0 => H 0
    | k+1 => H (k+1)*invH k
  have hTstar0 : ∀ k,coeff 0 (Tstar k)=1 := fun k => by
    cases k with
    | zero => exact hH0 0
    | succ k =>
        have hinv0 : coeff 0 (invH k)=1 := by
          have h0 := congrArg (coeff 0) (hHHinv k)
          rw [coeff_mul,Nat.antidiagonal_zero,sum_singleton,
              hH0,one_mul,coeff_one,if_pos rfl] at h0
          exact h0
        rw [coeff_zero_eq_constantCoeff]
        change constantCoeff (H (k+1)*invH k)=1
        rw [map_mul,← coeff_zero_eq_constantCoeff,hH0,hinv0,mul_one]
  -- Check `H` satisfies `H 0=1 - yS^2*H 1` and `H (k+1)=H k - (k+2)^2*yS^2*H (k+2)`!
  have hH_zero : H 0=1 - yS ^ 2*H 1 := by
    have h := congrArg φ g0r
    simp only [map_sub,map_one,map_mul,map_pow,hφX] at h
    exact h
  have hH_succ : ∀ k,H (k+1)=H k - C (((k+2 : ℕ) : ℚ) ^ 2)*yS ^ 2*H (k+2) := fun k => by
    have h := congrArg φ (gSr k)
    simp only [map_sub,map_mul,map_pow,hφX,hφC] at h
    rw [← map_pow] at h
    exact h
  have hyS_sq : (1 - C s*X) ^ 2*yS ^ 2=C (4 : ℚ)*X ^ 2 := by
    have h4 : C (2 : ℚ) ^ 2=C (4 : ℚ) := by
      rw [sq,← map_mul]; norm_num
    calc (1 - C s*X) ^ 2*(C (2 : ℚ)*X*invS) ^ 2
      _=C (2 : ℚ) ^ 2*X ^ 2*((1 - C s*X)*invS) ^ 2 := by ring
      _=C (4 : ℚ)*X ^ 2 := by rw [hSinv,one_pow,mul_one,h4]
  have hTstar_rec : ∀ k,
      (C (4*((k+1 : ℕ) : ℚ) ^ 2)*X ^ 2*Tstar (k+1) +
        (1 - C s*X) ^ 2)*(Tstar k - 1) =
      -(C (4*((k+1 : ℕ) : ℚ) ^ 2)*X ^ 2*Tstar (k+1)) := by
    intro k
    -- Note `Tstar k*(1+(k+1)^2*yS^2*Tstar (k+1))=1`!
    have hcore : Tstar k*(1+C (((k+1 : ℕ) : ℚ) ^ 2)*yS ^ 2*Tstar (k+1))=1 := by
      cases k with
      | zero =>
          change H 0*(1+C (((0+1 : ℕ) : ℚ) ^ 2)*yS ^ 2*(H 1*invH 0))=1
          simp only [zero_add,Nat.cast_one,one_pow,map_one,one_mul]
          calc H 0*(1+yS ^ 2*(H 1*invH 0))
            _=H 0+yS ^ 2*H 1*(H 0*invH 0) := by ring
            _=H 0+yS ^ 2*H 1 := by rw [hHHinv 0,mul_one]
            _=1 := by linear_combination hH_zero
      | succ k =>
          change (H (k+1)*invH k) *
              (1+C (((k+2 : ℕ) : ℚ) ^ 2)*yS ^ 2*(H (k+2)*invH (k+1)))=1
          calc (H (k+1)*invH k) *
                (1+C (((k+2 : ℕ) : ℚ) ^ 2)*yS ^ 2*(H (k+2)*invH (k+1)))
            _=(H (k+1)+C (((k+2 : ℕ) : ℚ) ^ 2)*yS ^ 2*H (k+2)*(H (k+1)*invH (k+1)))*invH k := by ring
            _=(H (k+1)+C (((k+2 : ℕ) : ℚ) ^ 2)*yS ^ 2*H (k+2))*invH k := by
                rw [hHHinv (k+1),mul_one]
            _=H k*invH k := by congr 1; linear_combination hH_succ k
            _=1 := hHHinv k
    -- Multiply `hcore` by `(1 - s*X)^2` and use `hyS_sq`!
    have hmul := congrArg ((1 - C s*X) ^ 2*·) hcore
    have hC4 : C (4*((k+1 : ℕ) : ℚ) ^ 2) =
        C (4 : ℚ)*C (((k+1 : ℕ) : ℚ) ^ 2) := by rw [map_mul]
    rw [hC4]
    have hrew : (1 - C s*X) ^ 2 *
        (Tstar k*(1+C (((k+1 : ℕ) : ℚ) ^ 2)*yS ^ 2*Tstar (k+1))) =
        Tstar k*((1 - C s*X) ^ 2 +
          C (4 : ℚ)*C (((k+1 : ℕ) : ℚ) ^ 2)*X ^ 2*Tstar (k+1)) := by
      calc (1 - C s*X) ^ 2 *
            (Tstar k*(1+C (((k+1 : ℕ) : ℚ) ^ 2)*yS ^ 2*Tstar (k+1)))
        _=Tstar k*((1 - C s*X) ^ 2 +
              C (((k+1 : ℕ) : ℚ) ^ 2)*((1 - C s*X) ^ 2*yS ^ 2)*Tstar (k+1)) := by ring
        _=Tstar k*((1 - C s*X) ^ 2 +
              C (4 : ℚ)*C (((k+1 : ℕ) : ℚ) ^ 2)*X ^ 2*Tstar (k+1)) := by
            rw [hyS_sq]; ring
    rw [hrew,mul_one] at hmul
    linear_combination hmul
  -- By uniqueness,`T 0=Tstar 0=H 0`!
  have hTeq : T 0=H 0 := ext fun n => hT_unique T Tstar hT0 hTstar0 hTrec hTstar_rec n 0
  rw [hTeq]
  -- Step 3: Show `invS*H 0=mk (fun n => n!*coeff n (exp(s*X)*sech(2*X)))`!
  have hinvS_pow : ∀ r m,coeff m (invS ^ (r+1))=s ^ m*((Nat.choose (m+r) r : ℕ) : ℚ) := by
    intro r
    induction r with
    | zero => intro m; simp [invS]
    | succ r ihr =>
        intro m
        induction m with
        | zero =>
            rw [coeff_zero_eq_constantCoeff,map_pow]
            have h0 : constantCoeff invS=1 := by
              rw [← coeff_zero_eq_constantCoeff]; simp [invS]
            rw [h0,one_pow]; simp
        | succ m ihm =>
            have hrel : (1 - C s*X)*invS ^ (r+2)=invS ^ (r+1) := by
              calc (1 - C s*X)*invS ^ (r+2)
                _=((1 - C s*X)*invS)*invS ^ (r+1) := by rw [pow_succ]; ring
                _=invS ^ (r+1) := by rw [hSinv,one_mul]
            have hc := congrArg (coeff (m+1)) hrel
            rw [sub_mul,one_mul,map_sub,mul_assoc,coeff_C_mul,coeff_succ_X_mul,
                ihr (m+1),ihm] at hc
            have hch : Nat.choose (m+1+(r+1)) (r+1) =
                Nat.choose (m+1+r) r+Nat.choose (m+(r+1)) (r+1) := by
              rw [show m+1+(r+1)=(m+1+r)+1 by omega,
                  show m+(r+1)=m+1+r by omega,Nat.choose_succ_succ]
            have hchq : ((Nat.choose (m+1+(r+1)) (r+1) : ℕ) : ℚ) =
                ((Nat.choose (m+1+r) r : ℕ) : ℚ)+((Nat.choose (m+(r+1)) (r+1) : ℕ) : ℚ) := by
              exact_mod_cast hch
            rw [hchq]
            rw [pow_succ s m] at hc ⊢
            linear_combination hc
  have hprod_eq : invS*H 0 =
      mk (fun n => ((Nat.factorial n : ℕ) : ℚ) *
        coeff n (rescale s (exp ℚ)*rescale (2 : ℚ) hP)) := by
    apply ext; intro n
    -- Split `gO 0=fO 0=(∑_{j=0}^n j!*coeff j hP*X^j)+X^(n+1)*R`!
    have hG0_eq : gO 0=fO 0 := by
      have h := feG 0
      simp only [Nat.factorial_zero,Nat.cast_one,map_one,pow_zero,one_mul] at h
      exact h.symm
    let R : PowerSeries ℚ := mk fun m => coeff (m+n+1) (fO 0)
    have hF0_split : fO 0 =
        (∑ j ∈ range (n+1),C (((Nat.factorial j : ℕ) : ℚ)*coeff j hP)*X ^ j) +
        X ^ (n+1)*R := by
      apply ext; intro m
      rw [map_add,map_sum,coeff_X_pow_mul']
      simp only [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
      by_cases hm : m ≤ n
      · rw [if_neg (by omega),add_zero,sum_ite_eq,if_pos (mem_range.mpr (by omega))]
        simp [fO,fE]
      · rw [if_pos (by omega),sum_ite_eq,if_neg (by simp; omega),zero_add]
        simp only [R,coeff_mk,show m - (n+1)+n+1=m by omega]
    have hH0_split : H 0 =
        (∑ j ∈ range (n+1),C (((Nat.factorial j : ℕ) : ℚ)*coeff j hP)*yS ^ j) +
        yS ^ (n+1)*φ R := by
      change φ (gO 0)=_
      rw [hG0_eq,hF0_split,map_add,map_sum,map_mul,map_pow,hφX]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [map_mul,hφC,map_pow,hφX]
    rw [hH0_split,mul_add,map_add]
    have htail : coeff n (invS*(yS ^ (n+1)*φ R))=0 := by
      have hrew : invS*(yS ^ (n+1)*φ R) =
          X ^ (n+1)*(C ((2 : ℚ) ^ (n+1))*invS ^ (n+2)*φ R) := by
        dsimp only [yS]
        rw [mul_pow,mul_pow,map_pow,pow_succ invS (n+1)]; ring
      rw [hrew,coeff_X_pow_mul',if_neg (by omega)]
    rw [htail,add_zero,mul_sum,map_sum,coeff_mk,
        coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => coeff a (rescale s (exp ℚ)) *
            coeff b (rescale (2 : ℚ) hP)),
        mul_sum]
    -- Flip index `j ↔ n - j` on RHS!
    have hflip : ∑ a ∈ range (n+1),
          ((Nat.factorial n : ℕ) : ℚ) *
            (coeff a (rescale s (exp ℚ)) *
              coeff (n - a) (rescale (2 : ℚ) hP)) =
        ∑ j ∈ range (n+1),
          ((Nat.factorial n : ℕ) : ℚ) *
            (coeff (n - j) (rescale s (exp ℚ)) *
              coeff j (rescale (2 : ℚ) hP)) := by
      refine sum_nbij (fun a => n - a) ?_ ?_ ?_ ?_
      · intro a ha; simp only [mem_range] at ha ⊢; omega
      · intro a ha b hb hab; simp only [mem_coe,mem_range] at ha hb; dsimp only at hab; omega
      · intro j hj; simp only [mem_coe,mem_range] at hj
        exact ⟨n - j,mem_coe.mpr (mem_range.mpr (by omega)),by dsimp only; omega⟩
      · intro a ha; simp only [mem_range] at ha; rw [show n - (n - a)=a by omega]
    rw [hflip]
    refine sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hrew : invS*(C (((Nat.factorial j : ℕ) : ℚ)*coeff j hP)*yS ^ j) =
        C (((Nat.factorial j : ℕ) : ℚ)*coeff j hP*(2 : ℚ) ^ j) *
          (X ^ j*invS ^ (j+1)) := by
      dsimp only [yS]
      simp only [mul_pow,map_mul,map_pow,pow_succ invS j]; ring
    rw [hrew,coeff_C_mul,coeff_X_pow_mul',if_pos hjn,
        hinvS_pow j (n - j),show n - j+j=n by omega,
        coeff_rescale,coeff_exp,coeff_rescale]
    have halg : ∀ x : ℚ,algebraMap ℚ ℚ x=x := fun _ => rfl
    rw [halg]
    have hch := Nat.choose_mul_factorial_mul_factorial hjn
    have hchq : ((Nat.choose n j : ℕ) : ℚ)*((Nat.factorial j : ℕ) : ℚ) *
        ((Nat.factorial (n - j) : ℕ) : ℚ)=((Nat.factorial n : ℕ) : ℚ) := by
      exact_mod_cast hch
    have hfnj : ((Nat.factorial (n - j) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hfnj]
    rw [← hchq]; ring
  calc H 0
    _=((1 - C s*X)*invS)*H 0 := by rw [hSinv,one_mul]
    _=(1 - C s*X)*(invS*H 0) := by ring
    _=_ := by rw [hprod_eq]

theorem mPf :
    ∀ (T : ℕ → PowerSeries ℚ) (A_egf : PowerSeries ℚ),
      A_egf*rescale (2 : ℚ) coshPS=rescale (-1 : ℚ) (exp ℚ) →
      (∀ k,coeff 0 (T k)=1) →
      (∀ k,
        (C (4*((k+1 : ℕ) : ℚ) ^ 2)*X ^ 2*T (k+1) +
          (1+X) ^ 2)*(T k - 1) =
        -(C (4*((k+1 : ℕ) : ℚ) ^ 2)*X ^ 2*T (k+1))) →
      T 0=(1+X) *
        mk (fun n => ((Nat.factorial n : ℕ) : ℚ)*coeff n A_egf) := by
  intro T A_egf hA hT0 hTrec
  have hA_eq : A_egf=rescale (-1 : ℚ) (exp ℚ)*rescale (2 : ℚ) hP := by
    have hcs : rescale (2 : ℚ) coshPS*rescale (2 : ℚ) hP=1 := by
      rw [← map_mul,cmS,map_one]
    calc A_egf=A_egf*(rescale (2 : ℚ) coshPS*rescale (2 : ℚ) hP) := by rw [hcs,mul_one]
      _=(A_egf*rescale (2 : ℚ) coshPS)*rescale (2 : ℚ) hP := by ring
      _=rescale (-1 : ℚ) (exp ℚ)*rescale (2 : ℚ) hP := by rw [hA]
  rw [hA_eq]
  have hfac : (1 - C (-1 : ℚ)*X)=1+X := by simp only [map_neg,map_one,neg_mul,one_mul,sub_neg_eq_add]
  rw [← hfac]
  exact mGn (-1 : ℚ) (by norm_num) T hT0 (fun k => by rw [hfac]; exact hTrec k)

end OMA.S_oeis_a212435

theorem OMA.solution : type_of% @OMA.S_oeis_a212435.main :=
  OMA.S_oeis_a212435.mPf
