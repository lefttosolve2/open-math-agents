import OMAStatements.S_oeis_a317800

/-!
# The odd coefficients of A317800

For the rational series A let B be its second iterate. We obtain B=X+2H
with H=(X+H)²(1+2H) integral. Comparing coefficients in the square root
and in its divided commutator shows that both 2aₙ and (n−2)aₙ are integral
at odd n. The original even-part equation handles even n.

Modulo two, H(A)=A′H and A=S+S² with S odd. Hence XS=H, and H+H²=X²
forces exactly the two conjectured families of exponents.

Source: https://oeis.org/A317800 (Paul D. Hanna).
Proof: https://github.com/diptobiswas/open-math-agents/blob/5809146514834b940134dd9e77b83fd53c323bac/research/A317800.md
Credit: @diptobiswas.
-/

namespace A317800
open PowerSeries OMA.S_oeis_a317800

theorem second_iterate {R : Type*} [CommRing R] {A S C : PowerSeries R}
    (a₀ : A.constantCoeff = 0) (a₁ : coeff 1 A = 1)
    (s₀ : S.constantCoeff = 0) (c₀ : C.constantCoeff = 0)
    (splitA : A = S + C) (evenEq : C = S^2 * (1+2*C))
    (invEq : subst (S-C) A = X) :
    let H := subst A C
    H.constantCoeff = 0 ∧ subst A A = X+2*H ∧ H = (X+H)^2*(1+2*H) := by
  let I := S-C
  have ai := HasSubst.of_constantCoeff_zero' a₀
  have ii : HasSubst I := HasSubst.of_constantCoeff_zero' (by simp [I,s₀,c₀])
  have au : IsUnit (coeff 1 A) := a₁ ▸ isUnit_one
  let D := A.substInvOfIsUnit au
  have leftInv : subst A D = X := A.subst_substInvOfIsUnit_left a₀ au
  have di : I = D := calc
    I = subst I (subst A D) := by rw [leftInv, subst_X ii]
    _ = subst (subst I A) D := subst_comp_subst_apply ai ii _
    _ = D := by change subst (subst (S-C) A) D = D; rw [invEq,X_subst]
  have inv' : subst A (S-C) = X := by change subst A I = X; rw [di,leftInv]
  rw [subst_sub ai] at inv'
  have su : subst A S = X + subst A C := by linear_combination inv'
  refine ⟨constantCoeff_subst_eq_zero a₀ C c₀,?_,?_⟩
  · calc
      subst A A = subst A (S+C) := congrArg (subst A) splitA
      _ = _ := by rw [subst_add ai,su]; ring
  · calc
      subst A C = subst A (S^2*(1+2*C)) := congrArg (subst A) evenEq
      _ = _ := by
        rw [← coe_substAlgHom ai]
        simp only [map_mul,map_add,map_one,map_ofNat,map_pow,coe_substAlgHom,su]


theorem taylor_poly (H : PowerSeries ℤ) (hB : HasSubst (X+2*H)) (p : Polynomial ℤ) :
    ∃ E : PowerSeries ℤ, subst (X+2*H) (p : PowerSeries ℤ) =
      (p : PowerSeries ℤ) + 2*(derivative ℤ (p : PowerSeries ℤ))*H + 4*E := by
  induction p using Polynomial.induction_on with
  | C a =>
    refine ⟨0,?_⟩
    rw [Polynomial.coe_C, subst_C, derivative_C]
    simp only [mul_zero,zero_mul,add_zero]
    rfl
  | add p q ih1 ih2 =>
    obtain ⟨E,hE⟩ := ih1
    obtain ⟨G,hG⟩ := ih2
    refine ⟨E+G,?_⟩
    rw [Polynomial.coe_add, subst_add hB, hE, hG, map_add]
    ring
  | monomial n a ih =>
    obtain ⟨E,hE⟩ := ih
    let P : PowerSeries ℤ := ((Polynomial.C a * Polynomial.X^n : Polynomial ℤ) : PowerSeries ℤ)
    refine ⟨E*(X+2*H) + derivative ℤ P * H^2,?_⟩
    rw [pow_succ,← mul_assoc,Polynomial.coe_mul,Polynomial.coe_X,subst_mul hB,subst_X hB,hE]
    change _ = P*X + 2*(derivative ℤ (P*X))*H + _
    rw [Derivation.leibniz,derivative_X]
    simp only [smul_eq_mul,mul_one]
    change (P + 2*(derivative ℤ P)*H + 4*E)*(X+2*H) = _
    ring

theorem taylor_coeff (H F : PowerSeries ℤ) (hB : HasSubst (X+2*H)) (n : ℕ) :
    ∃ z : ℤ, coeff n (subst (X+2*H) F) =
      coeff n F + 2*coeff n (derivative ℤ F*H) + 4*z := by
  obtain ⟨m,hm⟩ := (hB.eventually_coeff_pow_eq_zero n).exists_forall_of_atTop
  let P := trunc (m+n+2) F
  have replaceSub : coeff n (subst (X+2*H) F) = coeff n (subst (X+2*H) (P : PowerSeries ℤ)) := by
    rw [coeff_subst' hB, coeff_subst' hB]
    refine finsum_congr fun d => ?_
    by_cases hd : d < m
    · rw [show coeff d (P : PowerSeries ℤ) = coeff d F from coeff_coe_trunc_of_lt (by omega)]
    · simp [hm d (by omega)]
  have replaceD : coeff n (derivative ℤ (P : PowerSeries ℤ)*H) = coeff n (derivative ℤ F*H) := by
    rw [coeff_mul,coeff_mul]
    refine Finset.sum_congr rfl fun ⟨i,j⟩ hij => ?_
    have e : i+j = n := by simpa using hij
    simp only [coeff_derivative]
    rw [show coeff (i+1) (P : PowerSeries ℤ) = coeff (i+1) F from coeff_coe_trunc_of_lt (by omega)]
  obtain ⟨E,hE⟩ := taylor_poly H hB P
  refine ⟨coeff n E,?_⟩
  rw [replaceSub,hE]
  have two : (2 : PowerSeries ℤ) = C (2 : ℤ) := by simp
  have four : (4 : PowerSeries ℤ) = C (4 : ℤ) := by simp
  simp only [map_add,mul_assoc,two,four,coeff_C_mul,replaceD]
  rw [show coeff n (P : PowerSeries ℤ) = coeff n F from coeff_coe_trunc_of_lt (by omega)]

theorem commute_mod_two (L : PowerSeries ℤ) (a : IsSol (map (Int.castRingHom ℚ) L)) :
    let F := map (Int.castRingHom (ZMod 2)) L
    ∃ H : PowerSeries (ZMod 2), H.constantCoeff = 0 ∧ H+H^2=X^2 ∧ subst F H = derivative (ZMod 2) F*H := by
  let U : PowerSeries ℤ := mk fun k => if Even k then 0 else coeff k L
  let V : PowerSeries ℤ := L-U
  let q := Int.castRingHom ℚ
  let m := Int.castRingHom (ZMod 2)
  let _ : CharP (MvPowerSeries Unit (ZMod 2)) 2 := charP_of_injective_ringHom MvPowerSeries.C_injective 2
  have hu : map q U = oddPart (map q L) := by
    ext k
    by_cases hk : Even k <;> simp [U,oddPart,hk]
  have hv : map q V = evenPart (map q L) := by
    ext k
    by_cases hk : Even k <;> simp [V,U,evenPart,hk]
  obtain ⟨a₀,a₁,ae,ai⟩ := a
  have z₀ : coeff 0 L = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_map] at a₀
    change ((coeff 0 L : ℤ) : ℚ) = 0 at a₀
    exact_mod_cast a₀
  have z₁ : coeff 1 L = 1 := by
    rw [coeff_map] at a₁
    change ((coeff 1 L : ℤ) : ℚ) = 1 at a₁
    exact_mod_cast a₁
  have l₀ : L.constantCoeff = 0 := by simpa [coeff_zero_eq_constantCoeff] using z₀
  have u₀ : U.constantCoeff = 0 := by rw [← coeff_zero_eq_constantCoeff_apply]; simp [U]
  have v₀ : V.constantCoeff = 0 := by simp [V,l₀,u₀]
  have e : V = U^2*(1+2*V) := by
    apply map_injective q Int.cast_injective
    simpa only [map_mul,map_pow,map_add,map_one,map_ofNat,hu,hv] using ae
  have i : subst (U-V) L = X := by
    apply map_injective q Int.cast_injective
    have s : HasSubst (U-V) := HasSubst.of_constantCoeff_zero' (by simp [u₀,v₀])
    change MvPowerSeries.map q (subst (U-V) L) = map q X
    rw [PowerSeries.map_subst s,map_X]
    change subst (map q (U-V)) (map q L) = X
    rwa [map_sub,hu,hv]
  have splitL : L = U+V := by dsimp [V]; ring
  obtain ⟨b₀,iterate,implicitH⟩ := second_iterate l₀ z₁ u₀ v₀ splitL e i
  let G : PowerSeries ℤ := subst L V
  change G.constantCoeff = 0 at b₀
  change subst L L = X+2*G at iterate
  change G = (X+G)^2*(1+2*G) at implicitH
  have hs := HasSubst.of_constantCoeff_zero' l₀
  have bsub : HasSubst (X+2*G) := HasSubst.of_constantCoeff_zero' (by simp [b₀])
  have intCom : subst (X+2*G) L = L+2*subst L G := by
    calc
      _ = subst (subst L L) L := by rw [iterate]
      _ = subst L (subst L L) := (subst_comp_subst_apply hs hs L).symm
      _ = _ := by
        rw [iterate,← coe_substAlgHom hs]
        simp only [map_add,map_mul,map_ofNat,coe_substAlgHom,subst_X hs]
  refine ⟨map m G,?_,?_,?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,b₀,map_zero]
  · have h := congrArg (map m) implicitH
    have two : (2 : PowerSeries (ZMod 2)) = 0 := CharTwo.two_eq_zero
    simp only [map_mul,map_add,map_pow,map_X,map_one,map_ofNat,two,zero_mul,
      add_zero,mul_one,CharTwo.add_sq] at h
    calc
      _ = (X^2 + (map m G)^2) + (map m G)^2 := congrArg (· + (map m G)^2) h
      _ = _ := by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  · have mapped : map m (subst L G) = subst (map m L) (map m G) := PowerSeries.map_subst hs G
    have deriv : map m (derivative ℤ L) = derivative (ZMod 2) (map m L) := by
      ext k
      simp [coeff_derivative,m]
    rw [← mapped,← deriv,← map_mul]
    ext n
    obtain ⟨z,hz⟩ := taylor_coeff G L bsub n
    rw [intCom] at hz
    have two : (2 : PowerSeries ℤ) = C (2 : ℤ) := by simp
    rw [map_add,two,coeff_C_mul] at hz
    have hi : coeff n (subst L G) = coeff n (derivative ℤ L*G) + 2*z := by linarith only [hz]
    simp only [coeff_map,hi,map_add,map_mul,map_ofNat]
    change _ + (2 : ZMod 2)*_ = _
    rw [(show (2 : ZMod 2)=0 by decide),zero_mul,add_zero]
    rw [← map_mul,coeff_map]



theorem coeff_mem_product (K : Subring ℚ) (f g : PowerSeries ℚ) (n : ℕ)
    (hf : ∀ i ≤ n, coeff i f ∈ K) (hg : ∀ i ≤ n, coeff i g ∈ K) : coeff n (f*g) ∈ K := by
  rw [coeff_mul]
  apply K.sum_mem
  intro ⟨i,j⟩ h
  have e : i+j=n := by simpa using h
  exact K.mul_mem (hf i (by omega)) (hg j (by omega))

theorem delayed_product (K : Subring ℚ) {f g : PowerSeries ℚ} (n : ℕ)
    (h₀ : f.constantCoeff = 0) (hf : ∀ i < n, coeff i f ∈ K)
    (hg : ∀ i < n, coeff i g ∈ K) : coeff n (f^2*(1+2*g)) ∈ K := by
  obtain ⟨v,hv⟩ := X_dvd_iff.mpr h₀
  rw [hv,mul_pow,mul_assoc,coeff_X_pow_mul']
  split_ifs with h
  · apply coeff_mem_product K
    · intro d hd
      rw [sq]
      apply coeff_mem_product K <;> intro j hj <;>
        specialize hf (j+1) (by omega) <;> simpa [hv,coeff_succ_X_mul] using hf
    · intro d hd
      have two : (2 : PowerSeries ℚ) = C (2 : ℚ) := (map_ofNat C 2).symm
      rw [map_add,two,coeff_C_mul]
      apply K.add_mem
      · rw [coeff_one]; split <;> simp
      · exact K.mul_mem (by norm_num) (hg d (by omega))
  · exact K.zero_mem

theorem integral_implicit {H : PowerSeries ℚ} (h₀ : H.constantCoeff = 0)
    (he : H = (X+H)^2*(1+2*H)) : ∃ L : PowerSeries ℤ, map (Int.castRingHom ℚ) L = H := by
  let K := (Int.castRingHom ℚ).range
  have all (n : ℕ) : coeff n H ∈ K := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rw [show coeff n H = coeff n ((X+H)^2*(1+2*H)) from congrArg (coeff n) he]
      apply delayed_product K n (by simp [h₀]) _ ih
      intro i hi
      rw [map_add]
      apply K.add_mem _ (ih i hi)
      rw [coeff_X]; split <;> simp
  choose c hc using all
  refine ⟨mk c,?_⟩
  ext n
  simpa using hc n

theorem approximate {A : PowerSeries ℚ} {n : ℕ}
    (h : ∀ j < n, coeff j A ∈ (Int.castRingHom ℚ).range) :
    ∃ L : PowerSeries ℤ, ∃ W : PowerSeries ℚ,
      A - map (Int.castRingHom ℚ) L = X^n*W ∧ W.constantCoeff = coeff n A ∧
      (∀ j < n, coeff j (map (Int.castRingHom ℚ) L) = coeff j A) := by
  classical
  let L : PowerSeries ℤ := mk fun j => if hj : j < n then (h j hj).choose else 0
  have matchL (j : ℕ) (hj : j < n) : coeff j (map (Int.castRingHom ℚ) L) = coeff j A := by
    simpa [L,hj] using (h j hj).choose_spec
  have dvd : (X : PowerSeries ℚ)^n ∣ A-map (Int.castRingHom ℚ) L := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    simp [matchL j hj]
  obtain ⟨W,hW⟩ := dvd
  refine ⟨L,W,hW,?_,matchL⟩
  have e := congrArg (coeff (R := ℚ) n) hW
  simpa [L,coeff_X_pow_mul',coeff_zero_eq_constantCoeff] using e.symm

theorem subst_congr_inner {R : Type*} [CommRing R] (u v : PowerSeries R)
    (hu : HasSubst u) (hv : HasSubst v) (n : ℕ) (hn : X^n ∣ u-v) (T : PowerSeries R) :
    X^n ∣ subst u T - subst v T := by
  apply X_pow_dvd_iff.mpr
  intro k hk
  rw [map_sub,sub_eq_zero,coeff_subst' hu,coeff_subst' hv]
  refine finsum_congr fun d => ?_
  have hh := X_pow_dvd_iff.mp (hn.trans (sub_dvd_pow_sub_pow u v d)) k hk
  rw [map_sub,sub_eq_zero] at hh
  rw [hh]

theorem subst_constant {R : Type*} [CommRing R] (T u : PowerSeries R) (hu : u.constantCoeff=0) :
    constantCoeff (subst u T) = constantCoeff T := by
  have h := constantCoeff_subst_eq_zero hu (T - C (constantCoeff T)) (by simp)
  rw [subst_sub (HasSubst.of_constantCoeff_zero' hu),subst_C] at h
  change constantCoeff (subst u T - C (constantCoeff T)) = 0 at h
  simpa [sub_eq_zero] using h

/-- Substituting nearby tangent arguments into a series starting with a quadratic term. -/
theorem quadratic_difference {u v U V W T : PowerSeries ℚ} {n : ℕ}
    (fu : u=X*U) (fv : v=X*V) (u₀ : U.constantCoeff=1) (v₀ : V.constantCoeff=1)
    (huv : u-v=X^n*W) :
    ∃ J : PowerSeries ℚ, subst u (X^2*T)-subst v (X^2*T) = X^(n+1)*J ∧
      J.constantCoeff = 2*W.constantCoeff*T.constantCoeff := by
  have uz : u.constantCoeff=0 := by simp [fu]
  have vz : v.constantCoeff=0 := by simp [fv]
  have hu := HasSubst.of_constantCoeff_zero' uz
  have hv := HasSubst.of_constantCoeff_zero' vz
  obtain ⟨D,hD⟩ := subst_congr_inner u v hu hv n ⟨W,huv⟩ T
  refine ⟨W*(U+V)*subst u T + X*V^2*D,?_,?_⟩
  · rw [subst_mul hu,subst_mul hv,subst_pow hu,subst_pow hv,subst_X hu,subst_X hv]
    calc
      _ = (u-v)*(u+v)*subst u T + v^2*(subst u T-subst v T) := by ring
      _ = _ := by rw [huv,hD,fu,fv,pow_succ]; ring
  · rw [map_add,map_mul,map_mul,map_add,u₀,v₀,subst_constant T u uz]
    simp only [map_mul,map_pow,constantCoeff_X,zero_mul,add_zero]
    ring

theorem tangent_factors {A : PowerSeries ℚ} (z : A.constantCoeff=0) (o : coeff 1 A=1) :
    (∃ U, A=X*U ∧ U.constantCoeff=1) ∧ ∃ V, A=X+X^2*V := by
  obtain ⟨U,u⟩ := X_dvd_iff.mpr z
  have uo : U.constantCoeff=1 := by
    rw [u] at o
    change coeff (0+1) (X*U) = 1 at o
    simpa only [coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply] using o
  refine ⟨⟨U,u,uo⟩,?_⟩
  obtain ⟨V,h⟩ := X_dvd_iff.mpr (show (U-1).constantCoeff=0 by simp [uo])
  refine ⟨V,?_⟩
  rw [u]
  linear_combination X*h

theorem outer_leading {u U W : PowerSeries ℚ} (n : ℕ) (fu : u = X*U)
    (uo : U.constantCoeff=1) : coeff n (subst u (X^n*W)) = W.constantCoeff := by
  have uz : u.constantCoeff=0 := by simp [fu]
  have hu := HasSubst.of_constantCoeff_zero' uz
  rw [subst_mul hu,subst_pow hu,subst_X hu]
  rw [show u^n = X^n*U^n by rw [fu,mul_pow],mul_assoc,coeff_X_pow_mul']
  simp [coeff_zero_eq_constantCoeff,uo,subst_constant W u uz]

theorem outer_transport {B T W : PowerSeries ℚ} (n : ℕ)
    (b : B=X+2*(X^2*T)) (to₀ : T.constantCoeff=1) :
    coeff (n+1) (subst B (X^n*W) - X^n*W) = 2*n*W.constantCoeff := by
  let V : PowerSeries ℚ := 1+X*(2*T)
  have bv : B=X*V := by rw [b]; dsimp [V]; ring
  have vz : V.constantCoeff=1 := by simp [V]
  have bz : B.constantCoeff=0 := by simp [bv]
  have bo : HasSubst B := HasSubst.of_constantCoeff_zero' bz
  have near : X^2 ∣ B-X := ⟨2*T,by rw [b]; ring⟩
  have w1 := X_pow_dvd_iff.mp (subst_congr_inner B X bo HasSubst.X' 2 near W) 1 (by decide)
  rw [map_sub,X_subst,sub_eq_zero] at w1
  have v1 : coeff 1 V=2 := by
    change coeff (0+1) (1+X*(2*T))=2
    simp only [map_add,coeff_one,if_neg (by decide : 0+1 ≠ 0),zero_add,coeff_succ_X_mul,
      coeff_zero_eq_constantCoeff_apply,map_mul,map_ofNat,to₀,mul_one]
  rw [map_sub,subst_mul bo,subst_pow bo,subst_X bo,
    show B^n=X^n*V^n by rw [bv,mul_pow],mul_assoc,show n+1=1+n by omega,
    coeff_X_pow_mul,coeff_X_pow_mul,coeff_one_mul,coeff_one_pow,w1,v1,vz,
    subst_constant W B bz,map_pow,vz]
  ring

theorem implicit_lead {H : PowerSeries ℚ} (h₀ : H.constantCoeff=0)
    (he : H=(X+H)^2*(1+2*H)) : ∃ T, H=X^2*T ∧ T.constantCoeff=1 := by
  obtain ⟨G,hG⟩ := X_dvd_iff.mpr h₀
  let T : PowerSeries ℚ := (1+G)^2*(1+2*H)
  have factor : H=X^2*T := by
    calc
      H = _ := he
      _ = _ := by dsimp [T]; rw [hG]; ring
  have h1 := congrArg (coeff (R := ℚ) 1) (hG.symm.trans factor)
  change coeff (0+1) (X*G) = coeff 1 (X^2*T) at h1
  simp only [coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply,coeff_X_pow_mul',
    if_neg (by decide : ¬ 2 ≤ 1)] at h1
  exact ⟨T,factor,by simp [T,h1,h₀]⟩

theorem odd_integrality {A H : PowerSeries ℚ} {n : ℕ} (hn : 2 ≤ n) (odd : Odd n)
    (a₀ : A.constantCoeff=0) (a₁ : coeff 1 A=1)
    (B : subst A A = X+2*H) (h₀ : H.constantCoeff=0)
    (integralH : ∃ G : PowerSeries ℤ, map (Int.castRingHom ℚ) G = H)
    (leadH : ∃ T, H=X^2*T ∧ T.constantCoeff=1)
    (prior : ∀ j < n, coeff j A ∈ (Int.castRingHom ℚ).range) :
    coeff n A ∈ (Int.castRingHom ℚ).range := by
  let q := Int.castRingHom ℚ
  obtain ⟨L,W,diff,lead,matchL⟩ := approximate prior
  let P := map q L
  change A-P = X^n*W at diff
  obtain ⟨G,hG⟩ := integralH
  change map q G = H at hG
  obtain ⟨T,hT,t₀⟩ := leadH
  have p₀ : P.constantCoeff=0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,matchL 0 (by omega),coeff_zero_eq_constantCoeff_apply,a₀]
  have p₁ : coeff 1 P=1 := (matchL 1 (by omega)).trans a₁
  have l₀ : L.constantCoeff=0 := by
    have h := p₀
    rw [← coeff_zero_eq_constantCoeff_apply] at h ⊢
    change ((coeff 0 L : ℤ) : ℚ) = 0 at h
    exact_mod_cast h
  have g₀ : G.constantCoeff=0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    have z := congrArg (coeff (R := ℚ) 0) hG
    rw [coeff_map,coeff_zero_eq_constantCoeff_apply H,h₀] at z
    change ((coeff 0 G : ℤ) : ℚ) = 0 at z
    exact_mod_cast z
  obtain ⟨⟨U,fu,u₀⟩,_⟩ := tangent_factors a₀ a₁
  obtain ⟨⟨V,fv,v₀⟩,Z,pquad⟩ := tangent_factors p₀ p₁
  obtain ⟨E,he,_⟩ := quadratic_difference (T := Z) fu fv u₀ v₀ diff
  have as := HasSubst.of_constantCoeff_zero' a₀
  have ps := HasSubst.of_constantCoeff_zero' p₀
  have ls := HasSubst.of_constantCoeff_zero' l₀
  have bs : HasSubst (X+2*H) := HasSubst.of_constantCoeff_zero' (by simp [h₀])
  have intBs : HasSubst (X+2*G) := HasSubst.of_constantCoeff_zero' (by simp [g₀])
  have inner : subst A P - subst P P = X^n*W + X^(n+1)*E := by
    calc
      _ = subst A (X+X^2*Z) - subst P (X+X^2*Z) :=
        congrArg₂ (·-·) (congrArg (subst A) pquad) (congrArg (subst P) pquad)
      _ = _ := by rw [subst_add as,subst_add ps,subst_X as,subst_X ps,← diff,← he]; ring
  have outer : subst A A - subst A P = subst A (X^n*W) := by rw [← subst_sub as,diff]
  have jet0 := congrArg (coeff (R := ℚ) n) inner
  simp only [map_sub,map_add,coeff_X_pow_mul',if_pos (le_refl n),if_neg (by omega : ¬n+1≤n),
    Nat.sub_self,coeff_zero_eq_constantCoeff_apply,lead,add_zero] at jet0
  have je := congrArg (coeff (R := ℚ) n) outer
  rw [map_sub,outer_leading n fu u₀,lead,B] at je
  have mp : map q (subst L L) = subst P P := PowerSeries.map_subst ls L
  have mb : map q (X+2*G) = X+2*H := by simp only [map_add,map_X,map_mul,map_ofNat,hG]
  have twice : (2:ℚ)*coeff n A ∈ q.range := by
    refine ⟨coeff n (X+2*G) - coeff n (subst L L),?_⟩
    rw [map_sub,← coeff_map,← coeff_map,mb,mp]
    linarith only [jet0,je]
  obtain ⟨D,hD,d₀⟩ := quadratic_difference (T := T) fu fv u₀ v₀ diff
  have jh := congrArg (coeff (R := ℚ) (n+1)) hD
  rw [← hT,map_sub,coeff_X_pow_mul',if_pos (le_refl _),Nat.sub_self,
    coeff_zero_eq_constantCoeff_apply,d₀,t₀,mul_one,lead] at jh
  have cb : subst (X+2*H) A = A+2*subst A H := by
    calc
      _ = subst (subst A A) A := by rw [B]
      _ = subst A (subst A A) := (subst_comp_subst_apply as as A).symm
      _ = _ := by rw [B,← coe_substAlgHom as]; simp only [map_add,map_mul,map_ofNat,coe_substAlgHom,subst_X as]
  have shift := outer_transport (B := X+2*H) (W := W) n (by rw [hT]) t₀
  rw [←diff,subst_sub bs,cb] at shift
  have two : (2 : PowerSeries ℚ) = C (2 : ℚ) := (map_ofNat C 2).symm
  simp only [map_sub,map_add,two,coeff_C_mul,lead] at shift
  rw [← two] at shift
  obtain ⟨z,hz⟩ := taylor_coeff G L intBs (n+1)
  have zm : map q (subst (X+2*G) L) = subst (X+2*H) P := by
    have e : map q (subst (X+2*G) L) = subst (map q (X+2*G)) P := PowerSeries.map_subst intBs L
    rwa [mb] at e
  have jp : coeff (n+1) (subst (X+2*H) P) = coeff (n+1) P +
      2*(q (coeff (n+1) (derivative ℤ L*G)+2*z)) := by
    rw [← zm,coeff_map,hz]
    change q (_ + _ + _) = q (coeff (n+1) L) + _
    simp only [map_add,map_mul,map_ofNat]
    ring
  have mg : map q (subst L G) = subst P H := by
    have e : map q (subst L G) = subst P (map q G) := PowerSeries.map_subst ls G
    rwa [hG] at e
  have oddMul : ((n:ℚ)-2)*coeff n A ∈ q.range := by
    refine ⟨coeff (n+1) (subst L G) - (coeff (n+1) (derivative ℤ L*G)+2*z),?_⟩
    rw [map_sub,← coeff_map,mg]
    linarith only [shift,jh,jp]
  obtain ⟨k,hk⟩ := odd
  have hkq : (n:ℚ)=2*k+1 := by exact_mod_cast hk
  have m : q ((k:ℤ)-1) = (k:ℚ)-1 := by simp [q]
  have combination := q.range.sub_mem oddMul
    (q.range.mul_mem (show (k:ℚ)-1 ∈ q.range from ⟨(k:ℤ)-1,m⟩) twice)
  convert combination using 1
  rw [hkq]
  ring

theorem integral_solution (A : PowerSeries ℚ) (hA : IsSol A) :
    ∃ L : PowerSeries ℤ, map (Int.castRingHom ℚ) L = A := by
  let K := (Int.castRingHom ℚ).range
  obtain ⟨a₀,a₁,evenEq,invEq⟩ := hA
  have s₀ : (oddPart A).constantCoeff=0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; simp [oddPart]
  have c₀ : (evenPart A).constantCoeff=0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; simp [evenPart,coeff_zero_eq_constantCoeff,a₀]
  have splitA : A=oddPart A+evenPart A := by
    ext k
    by_cases h : Even k <;> simp [oddPart,evenPart,h]
  obtain ⟨h₀,B,eqH⟩ := second_iterate a₀ a₁ s₀ c₀ splitA evenEq invEq
  have inte := integral_implicit h₀ eqH
  have lead := implicit_lead h₀ eqH
  have all (n : ℕ) : coeff n A ∈ K := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases even : Even n
      · have e : coeff n A = coeff n ((oddPart A)^2*(1+2*evenPart A)) := by
          have ee := congrArg (coeff n) evenEq
          simpa [evenPart,even] using ee
        rw [e]
        apply delayed_product K n s₀
        · intro j hj
          by_cases b : Even j <;> simp [oddPart,b,ih j hj]
        · intro j hj
          by_cases b : Even j <;> simp [evenPart,b,ih j hj]
      · by_cases one : n=1
        · subst n; simp [a₁]
        · have nz : n≠0 := fun eq => even (eq ▸ (⟨0,rfl⟩ : Even (0:ℕ)))
          have pos : 2 ≤ n := by omega
          exact odd_integrality pos (Nat.not_even_iff_odd.mp even) a₀ a₁ B h₀ inte lead ih
  choose z hz using all
  refine ⟨mk z,?_⟩
  ext n
  simpa using hz n



private theorem square_coeff (f : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (f^2) = if 2 ∣ n then coeff (n/2) f else 0 := by
  have h : (frobenius (ZMod 2) 2) = RingHom.id _ := by
    ext a
    exact ZMod.pow_card a
  have hsq := MvPowerSeries.map_frobenius_expand (f := f) 2 (by decide)
  rw [h, MvPowerSeries.map_id, RingHom.id_apply] at hsq
  change (PowerSeries.expand 2 (by decide) f) = f^2 at hsq
  rw [← hsq, coeff_expand]

private theorem power_even {n : ℕ} (h : ∃ j : ℕ, n = 2^(j+1)) : 2 ∣ n := by
  obtain ⟨j,rfl⟩ := h
  simp [pow_succ]

open Classical in
private theorem support (H : PowerSeries (ZMod 2)) (h₀ : H.constantCoeff = 0)
    (h : H + H^2 = X^2) (n : ℕ) :
    coeff n H = if ∃ j : ℕ, n = 2^(j+1) then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hc := congrArg (coeff (R := ZMod 2) n) h
    simp only [map_add, square_coeff, coeff_X_pow] at hc
    by_cases hn : n = 0
    · subst n
      have no : ¬∃ j : ℕ, 0=2^(j+1) := by rintro ⟨j,hj⟩; exact (Nat.ne_of_gt (by positivity : 0<2^(j+1))) hj.symm
      simpa [coeff_zero_eq_constantCoeff,no] using h₀
    by_cases hn₂ : n = 2
    · subst n
      have hone := ih 1 (by decide)
      have no : ¬∃ j : ℕ, 1 = 2^(j+1) := by
        intro hex
        have := power_even hex
        omega
      have yes : ∃ j : ℕ, 2 = 2^(j+1) := ⟨0,rfl⟩
      simpa [no,yes] using (show coeff 2 H = 1 by simpa [hone,no] using hc)
    by_cases hd : 2 ∣ n
    · obtain ⟨m, hm⟩ := ‹2 ∣ n›
      have hlt : m < n := by omega
      have div : n/2=m := by omega
      have iff : (∃ j : ℕ, n = 2^(j+1)) ↔ ∃ j : ℕ, m = 2^(j+1) := by
        constructor
        · rintro ⟨j,hj⟩
          cases j with
          | zero => simp at hj; omega
          | succ j => exact ⟨j, by rw [pow_succ] at hj; omega⟩
        · rintro ⟨j,hj⟩
          exact ⟨j+1,by rw [pow_succ]; omega⟩
      simp only [if_pos hd, div, if_neg hn₂] at hc
      rw [iff, ← ih m hlt]
      exact CharTwo.add_eq_zero.mp hc
    · have no : ¬∃ j : ℕ, n=2^(j+1) := fun e => hd (power_even e)
      simpa [no,hd,hn₂,Ne.symm hn₂] using hc



private theorem dyadic_odd_part {F S H : PowerSeries (ZMod 2)}
    (f₀ : F.constantCoeff = 0) (s₀ : S.constantCoeff = 0) (sn : S ≠ 0)
    (hs : F = S + S^2) (hd : X * derivative (ZMod 2) F = S)
    (h₀ : H.constantCoeff = 0) (he : H + H^2 = X^2)
    (hc : subst F H = derivative (ZMod 2) F * H) : X*S = H := by
  let _ : CharP (MvPowerSeries Unit (ZMod 2)) 2 := charP_of_injective_ringHom MvPowerSeries.C_injective 2
  have hf : HasSubst F := HasSubst.of_constantCoeff_zero' f₀
  have hsub := congrArg (subst F) he
  simp only [subst_add hf, subst_pow hf, subst_X hf] at hsub
  let D : PowerSeries (ZMod 2) := subst F H + S^2
  have hid : D + D^2 = 0 := by
    have e := hsub.trans (congrArg (fun z => z^2) hs)
    rw [CharTwo.add_sq] at e
    dsimp [D]
    rw [CharTwo.add_sq]
    calc
      _ = (subst F H + (subst F H)^2) + (S^2 + (S^2)^2) := by ring
      _ = 0 := by rw [e, CharTwo.add_self_eq_zero]
  have hz : D * (D+1) = 0 := by linear_combination hid
  have d₀ : D.constantCoeff = 0 := by
    have hsub₀ : constantCoeff (subst F H) = 0 :=
      constantCoeff_subst_eq_zero f₀ H h₀
    simp [D,hsub₀,s₀]
  have dz : D = 0 := by
    rcases mul_eq_zero.mp hz with h|h
    · exact h
    · have e := congrArg (constantCoeff (R := ZMod 2)) h
      simp [d₀] at e
  have e : subst F H = S^2 := CharTwo.add_eq_zero.mp dz
  rw [hc] at e
  apply mul_left_cancel₀ sn
  calc
    S*(X*S) = X*S^2 := by ring
    _ = X*(derivative (ZMod 2) F * H) := by rw [e]
    _ = S*H := by rw [← mul_assoc,hd]

private theorem adjacent_support (n : ℕ) (hn : 1 ≤ n) :
    OddPos n ↔ (∃ j : ℕ, n+1 = 2^(j+1)) ∨ ∃ j : ℕ, n+2 = 2^(j+1) := by
  constructor
  · rintro (rfl|⟨k,hk,h|h⟩)
    · exact Or.inl ⟨0,rfl⟩
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      left
      exact ⟨j,by change n = 2^(j+1) - _ at h; omega⟩
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      right
      exact ⟨j,by change n = 2^(j+1) - _ at h; omega⟩
  · rintro (⟨j,h⟩|⟨j,h⟩)
    · cases j with
      | zero => left; simp at h; omega
      | succ j => change n+_ = 2^(j+2) at h; exact Or.inr ⟨j+2,by omega,Or.inl (by omega)⟩
    · cases j with
      | zero => simp at h; omega
      | succ j => change n+_ = 2^(j+2) at h; exact Or.inr ⟨j+2,by omega,Or.inr (by omega)⟩

open Classical in
private theorem parity_from_series {F S H : PowerSeries (ZMod 2)}
    (hF : F = S + S^2) (hS : X*S = H)
    (h₀ : H.constantCoeff = 0) (he : H + H^2 = X^2) (n : ℕ) (hn : 1 ≤ n) :
    coeff n F = if OddPos n then 1 else 0 := by
  let _ : CharP (MvPowerSeries Unit (ZMod 2)) 2 := charP_of_injective_ringHom MvPowerSeries.C_injective 2
  have hseries : X*(X*F) = X*H + H + X^2 := by
    have hh : H + X^2 = H^2 := by rw [← he, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    rw [add_assoc,hh,← hS,hF]
    ring
  have heq := congrArg (coeff (R := ZMod 2) (n+2)) hseries
  simp only [map_add,coeff_succ_X_mul, coeff_X_pow, if_neg (show n+2≠2 by omega),
    add_zero] at heq
  rw [heq,support H h₀ he,support H h₀ he,adjacent_support n hn]
  by_cases h : ∃ j : ℕ, n+1=2^(j+1)
  · have k : ¬ ∃ j : ℕ, n+2=2^(j+1) := by
      intro k
      have := power_even h
      have := power_even k
      omega
    simp [h,k]
  · simp [h]


end A317800

open PowerSeries OMA.S_oeis_a317800 A317800

open Classical in
theorem OMA.solution : type_of% @OMA.S_oeis_a317800.main := by
  intro A ha n hn
  obtain ⟨L,rfl⟩ := integral_solution A ha
  let F := map (Int.castRingHom (ZMod 2)) L
  obtain ⟨H,h₀,he,hc⟩ := commute_mod_two L ha
  obtain ⟨a₀,a₁,evenEq,_⟩ := ha
  let U : PowerSeries ℤ := mk fun k => if Even k then 0 else coeff k L
  let V : PowerSeries ℤ := L-U
  let S := map (Int.castRingHom (ZMod 2)) U
  have hu : map (Int.castRingHom ℚ) U = oddPart (map (Int.castRingHom ℚ) L) := by
    ext k
    by_cases hk : Even k <;> simp [U,oddPart,hk]
  have hv : map (Int.castRingHom ℚ) V = evenPart (map (Int.castRingHom ℚ) L) := by
    ext k
    by_cases hk : Even k <;> simp [V,U,evenPart,hk]
  have ez : V = U^2*(1+2*V) := by
    apply map_injective (Int.castRingHom ℚ) (Int.cast_injective)
    simpa only [map_mul,map_pow,map_add,map_one,map_ofNat,hu,hv] using evenEq
  have e2 := congrArg (map (Int.castRingHom (ZMod 2))) ez
  let _ : CharP (MvPowerSeries Unit (ZMod 2)) 2 := charP_of_injective_ringHom MvPowerSeries.C_injective 2
  have hs : F = S + S^2 := by
    simp only [V,map_sub,map_mul,map_pow,map_add,map_one,map_ofNat] at e2
    change F-S = S^2*(1+2*(F-S)) at e2
    have zero2 : (2 : PowerSeries (ZMod 2)) = 0 := CharTwo.two_eq_zero
    rw [zero2,zero_mul,add_zero,mul_one] at e2
    linear_combination e2
  have iz₀ : coeff 0 L = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_map] at a₀
    change ((coeff 0 L : ℤ) : ℚ) = 0 at a₀
    exact_mod_cast a₀
  have iz₁ : coeff 1 L = 1 := by
    rw [coeff_map] at a₁
    change ((coeff 1 L : ℤ) : ℚ) = 1 at a₁
    exact_mod_cast a₁
  have f₀ : F.constantCoeff = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [F,iz₀]
  have s₀ : S.constantCoeff = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [S,U]
  have sn : S ≠ 0 := by
    intro h
    have e := congrArg (coeff (R := ZMod 2) 1) h
    simp [S,U,iz₁] at e
  have hd : X * derivative (ZMod 2) F = S := by
    ext k
    cases k with
    | zero => simpa [coeff_zero_eq_constantCoeff] using s₀.symm
    | succ k =>
      rw [coeff_succ_X_mul,coeff_derivative]
      by_cases hk : Even (k+1)
      · obtain ⟨j,hj⟩ := ‹Even (k+1)›
        have hz : (k : ZMod 2)+1=0 := by
          rw [← Nat.cast_one (R := ZMod 2),← Nat.cast_add,hj,Nat.cast_add,CharTwo.add_self_eq_zero]
        simp [S,U,hk,hz]
      · obtain ⟨j,hj⟩ := (Nat.not_even_iff_odd.mp hk)
        have ho : (k : ZMod 2)+1=1 := by
          rw [← Nat.cast_one (R := ZMod 2),← Nat.cast_add,hj]
          simp [Nat.cast_add,Nat.cast_mul,CharTwo.two_eq_zero]
        simp [S,U,F,hk,ho]
  have hS := dyadic_odd_part f₀ s₀ sn hs hd h₀ he hc
  have parity := parity_from_series hs hS h₀ he n hn
  let b : ℤ := if OddPos n then 1 else 0
  have cast : ((coeff n L : ℤ) : ZMod 2) = (b : ZMod 2) := by
    simpa [F,b,apply_ite] using parity
  obtain ⟨z,hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).mp cast.symm
  refine ⟨z,?_⟩
  rw [coeff_map]
  change ((coeff n L : ℤ) : ℚ) = _
  change coeff n L - b = 2*z at hz
  have hh : coeff n L = 2*z+b := by linarith only [hz]
  by_cases h : OddPos n
  · simp [b,h] at hh ⊢
    exact_mod_cast hh
  · simp [b,h] at hh ⊢
    exact_mod_cast hh

