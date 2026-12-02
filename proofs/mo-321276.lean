import OMAStatements.S_mo_321276

/-!
# mo-321276: the quotient presheaf `𝔾_m / μ_p` is not an étale sheaf

For every field `k` of characteristic `p > 0`, the presheaf `X ↦ 𝒪(X)ˣ / μ_p(𝒪(X))` on
`k`-schemes is not a sheaf for the étale topology (`not_sheaf`); in particular `main` fails
(`OMA.disproof`, with `k = 𝔽₂`).

The counterexample. Let `A = k[ε]/(ε²)`, `R = A[t, s, s⁻¹]` and let `σ` be the automorphism of
`R[1/t]` with `t ↦ t`, `s ↦ (1 + ε/t) s`. Let `X` be two copies of `Spec R` glued along `D(t)`
by `σ` (a non-separated `k`-scheme). On both charts take the class of the unit `s`. These
classes agree on the overlap, because `(1 + ε/t)^p = 1`; the family is compatible for any test
scheme, since both charts give the same function `s^p` on `X`. A global unit `u` restricting to
them would satisfy `u|ᵢ^p = s^p`, hence `u|ᵢ = s + ε bᵢ` with `bᵢ ∈ k[t, s^±]` (Frobenius is
injective there), and the gluing gives `t (b₁ - b₂) = s` in `k[t, s^±]`; setting `t = 0` gives
`0 = s`, a contradiction. The two charts form a Zariski, hence étale, covering of `X`.

An answer posted on the MathOverflow thread in 2019 already gives a counterexample of this kind;
this file is a formalization.

Provenance: written by an AI system (Claude, developed by Anthropic) through Claude Code, at the
prompt of the owner of the GitHub account that submits it. No mathematician has read it; the
Lean kernel has checked it.
-/

noncomputable section

namespace OMA.mo321276

open OMA.S_mo_321276 (GmModMu)



open TrivSqZeroExt

/-! ### Generic facts on dual numbers -/

section Dual

variable {A S : Type} [CommRing A] [CommRing S]

/-- The first component `DualNumber A → A`, as a ring map. -/
def fstRH (A : Type) [CommRing A] : DualNumber A →+* A where
  toFun := TrivSqZeroExt.fst
  map_one' := fst_one
  map_mul' := fst_mul
  map_zero' := fst_zero
  map_add' := fst_add

/-- A ring map out of `DualNumber A`, from a ring map `f` on `A` and an element `e` with
`e * e = 0`. -/
def liftDual (f : A →+* S) (e : S) (he : e * e = 0) : DualNumber A →+* S where
  toFun x := f x.fst + f x.snd * e
  map_one' := by simp
  map_mul' x y := by
    simp only [fst_mul, snd_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      map_add, map_mul]
    linear_combination (-(f x.snd * f y.snd)) * he
  map_zero' := by simp
  map_add' x y := by simp only [fst_add, snd_add, map_add]; ring

lemma dual_snd_mul (x y : DualNumber A) : (x * y).snd = x.fst * y.snd + x.snd * y.fst := by
  rw [snd_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]

lemma dual_decomp (x : DualNumber A) : x = inl x.fst + inl x.snd * DualNumber.eps := by
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [fst_add, fst_inl, fst_mul, fst_inl, DualNumber.fst_eps, mul_zero, add_zero]
  · rw [snd_add, snd_inl, dual_snd_mul, fst_inl, snd_inl, DualNumber.snd_eps,
      DualNumber.fst_eps, mul_one, mul_zero, add_zero, zero_add]

lemma ringHom_ext_dual {g h : DualNumber A →+* S} (h1 : ∀ a, g (inl a) = h (inl a))
    (h2 : g DualNumber.eps = h DualNumber.eps) : g = h := by
  refine RingHom.ext fun x => ?_
  have hx := dual_decomp x
  calc g x = g (inl x.fst + inl x.snd * DualNumber.eps) := congrArg g hx
    _ = h (inl x.fst + inl x.snd * DualNumber.eps) := by
      rw [map_add, map_add, map_mul, map_mul, h1, h1, h2]
    _ = h x := (congrArg h hx).symm

end Dual

/-! ### Ring maps out of Laurent polynomials -/

lemma laurent_ringHom_ext {K S : Type} [CommRing K] [CommRing S]
    {g h : LaurentPolynomial K →+* S}
    (hC : ∀ c, g (LaurentPolynomial.C c) = h (LaurentPolynomial.C c))
    (hT : g (LaurentPolynomial.T 1) = h (LaurentPolynomial.T 1)) : g = h := by
  have e1 : (LaurentPolynomial.T 1 : LaurentPolynomial K) * LaurentPolynomial.T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add]; simp
  have hTm : g (LaurentPolynomial.T (-1)) = h (LaurentPolynomial.T (-1)) := by
    have hg := congrArg g e1
    have hh := congrArg h e1
    rw [map_mul, map_one] at hg hh
    calc g (LaurentPolynomial.T (-1))
        = g (LaurentPolynomial.T (-1)) *
            (h (LaurentPolynomial.T 1) * h (LaurentPolynomial.T (-1))) := by rw [hh, mul_one]
      _ = (g (LaurentPolynomial.T 1) * g (LaurentPolynomial.T (-1))) *
            h (LaurentPolynomial.T (-1)) := by rw [hT]; ring
      _ = h (LaurentPolynomial.T (-1)) := by rw [hg, one_mul]
  refine RingHom.ext fun f => ?_
  induction f using LaurentPolynomial.induction_on with
  | h_C a => exact hC a
  | h_add hp hq => rw [map_add, map_add, hp, hq]
  | h_C_mul_T n a ih =>
    have : (LaurentPolynomial.C a * LaurentPolynomial.T ((n : ℤ) + 1) : LaurentPolynomial K)
        = LaurentPolynomial.C a * LaurentPolynomial.T n * LaurentPolynomial.T 1 := by
      rw [LaurentPolynomial.T_add, mul_assoc]
    rw [this, map_mul g, map_mul h, ih, hT]
  | h_C_mul_T_Z n a ih =>
    have : (LaurentPolynomial.C a * LaurentPolynomial.T (-(n : ℤ) - 1) : LaurentPolynomial K)
        = LaurentPolynomial.C a * LaurentPolynomial.T (-(n : ℤ)) * LaurentPolynomial.T (-1) := by
      rw [sub_eq_add_neg, LaurentPolynomial.T_add, mul_assoc]
    rw [this, map_mul g, map_mul h, ih, hTm]

/-! ### The rings of the counterexample

`B = k[s, s⁻¹][t]`, `R = B[ε]/(ε²) = k[ε]/(ε²)[t, s, s⁻¹]`, `Rt = R[1/t]`.
`B` and `R` are wrapped in definitions that carry only their ring structure, so that the
instances on them and on their localizations come by a single path. -/

variable (k : Type) [Field k]

abbrev L := LaurentPolynomial k

/-- `B = k[s, s⁻¹][t]`. -/
def B : Type := Polynomial (L k)

instance : CommRing (B k) := inferInstanceAs (CommRing (Polynomial (L k)))
instance : IsDomain (B k) := inferInstanceAs (IsDomain (Polynomial (L k)))

/-- `k → B`. -/
def kB : k →+* B k := (Polynomial.C : L k →+* Polynomial (L k)).comp LaurentPolynomial.C

/-- `k[s, s⁻¹] → B`. -/
def CB : L k →+* B k := (Polynomial.C : L k →+* Polynomial (L k))

/-- Setting `t = 0`: `B → k[s, s⁻¹]`. -/
def ev0 : B k →+* L k := (Polynomial.constantCoeff : Polynomial (L k) →+* L k)

/-- The coordinate `t` of `B`. -/
def tB : B k := (Polynomial.X : Polynomial (L k))
/-- The unit `s` of `B`. -/
def sB : B k := CB k (LaurentPolynomial.T 1)

lemma ev0_tB : ev0 k (tB k) = 0 := Polynomial.coeff_X_zero
lemma ev0_sB : ev0 k (sB k) = LaurentPolynomial.T 1 := Polynomial.coeff_C_zero
lemma tB_ne_zero : tB k ≠ 0 := Polynomial.X_ne_zero

/-- Ring maps out of `B` agree when they agree on `k[s, s⁻¹]` and on `t`. -/
lemma B_ringHom_ext {S : Type} [CommRing S] {g h : B k →+* S}
    (hC : ∀ l, g (CB k l) = h (CB k l)) (hX : g (tB k) = h (tB k)) : g = h :=
  Polynomial.ringHom_ext (f := (g : Polynomial (L k) →+* S)) (g := (h : Polynomial (L k) →+* S))
    hC hX

/-- `R = B[ε]/(ε²)`. -/
def R : Type := DualNumber (B k)

instance : CommRing (R k) := inferInstanceAs (CommRing (DualNumber (B k)))

def inlR : B k →+* R k := TrivSqZeroExt.inlHom (B k) (B k)
def epsR : R k := (DualNumber.eps : DualNumber (B k))
def fstR : R k →+* B k := fstRH (B k)
def sndR (x : R k) : B k := TrivSqZeroExt.snd (x : DualNumber (B k))

lemma epsR_mul_epsR : epsR k * epsR k = 0 := DualNumber.eps_mul_eps
lemma fstR_inlR (b : B k) : fstR k (inlR k b) = b := rfl
lemma R_decomp (x : R k) : x = inlR k (fstR k x) + inlR k (sndR k x) * epsR k :=
  dual_decomp (A := B k) x

lemma R_ringHom_ext {S : Type} [CommRing S] {g h : R k →+* S}
    (h1 : ∀ b, g (inlR k b) = h (inlR k b)) (h2 : g (epsR k) = h (epsR k)) : g = h :=
  ringHom_ext_dual (A := B k) (g := g) (h := h) h1 h2

/-- Ring maps out of `R`. -/
def liftR {S : Type} [CommRing S] (f : B k →+* S) (e : S) (he : e * e = 0) : R k →+* S :=
  liftDual f e he

lemma liftR_inlR {S : Type} [CommRing S] (f : B k →+* S) (e : S) (he : e * e = 0) (b : B k) :
    liftR k f e he (inlR k b) = f b := by
  show f b + f 0 * e = f b
  rw [map_zero, zero_mul, add_zero]

lemma liftR_epsR {S : Type} [CommRing S] (f : B k →+* S) (e : S) (he : e * e = 0) :
    liftR k f e he (epsR k) = e := by
  show f 0 + f 1 * e = e
  rw [map_zero, map_one, zero_add, one_mul]

def tR : R k := inlR k (tB k)
def sR : R k := inlR k (sB k)
def sRi : R k := inlR k (CB k (LaurentPolynomial.T (-1)))

lemma sR_mul_sRi : sR k * sRi k = 1 := by
  rw [sR, sRi, sB, ← map_mul, ← map_mul, ← LaurentPolynomial.T_add]
  simp

/-- The structure map `k → R`. -/
def kR : k →+* R k := (inlR k).comp (kB k)

abbrev Rt := Localization.Away (tR k)

/-- `R → R[1/t]`. -/
abbrev jR : R k →+* Rt k := algebraMap (R k) (Rt k)

/-- `ε` in `R[1/t]`. -/
def eps' : Rt k := jR k (epsR k)

lemma eps'_mul_eps' : eps' k * eps' k = 0 := by
  rw [eps', ← map_mul, epsR_mul_epsR, map_zero]

/-- `1/t` in `R[1/t]`. -/
def it : Rt k := IsLocalization.Away.invSelf (tR k)

lemma t_mul_it : jR k (tR k) * it k = 1 := IsLocalization.Away.mul_invSelf (tR k)

/-- The structure map `k → R[1/t]`. -/
def kRt : k →+* Rt k := (jR k).comp (kR k)

/-- The twisted coordinate `(1 + c ε / t) s`. -/
def S' (c : k) : Rt k := (1 + kRt k c * eps' k * it k) * jR k (sR k)

/-- Its inverse `(1 - c ε / t) s⁻¹`. -/
def S'inv (c : k) : Rt k := (1 - kRt k c * eps' k * it k) * jR k (sRi k)

lemma S'_mul_S'inv (c : k) : S' k c * S'inv k c = 1 := by
  have h1 : jR k (sR k) * jR k (sRi k) = 1 := by rw [← map_mul, sR_mul_sRi, map_one]
  have h2 := eps'_mul_eps' k
  rw [S', S'inv]
  linear_combination (1 - kRt k c ^ 2 * (eps' k * eps' k) * it k ^ 2) * h1
    - (kRt k c ^ 2 * it k ^ 2) * h2

/-- The twisted coordinate as a unit. -/
def S'u (c : k) : (Rt k)ˣ :=
  ⟨S' k c, S'inv k c, S'_mul_S'inv k c, by rw [mul_comm]; exact S'_mul_S'inv k c⟩

/-- `k[s, s⁻¹] → R[1/t]`, `s ↦ (1 + c ε / t) s`. -/
def fL (c : k) : L k →+* Rt k := LaurentPolynomial.eval₂ (kRt k) (S'u k c)

/-- `B → R[1/t]`, `t ↦ t`, `s ↦ (1 + c ε / t) s`. -/
def fB (c : k) : B k →+* Rt k :=
  (Polynomial.eval₂RingHom (fL k c) (jR k (tR k)) : Polynomial (L k) →+* Rt k)

/-- `R → R[1/t]`, `t ↦ t`, `s ↦ (1 + c ε / t) s`, `ε ↦ ε`. -/
def σ0 (c : k) : R k →+* Rt k := liftR k (fB k c) (eps' k) (eps'_mul_eps' k)

lemma fL_C (c : k) (a : k) : fL k c (LaurentPolynomial.C a) = kRt k a :=
  LaurentPolynomial.eval₂_C _ _ a

lemma fL_T (c : k) : fL k c (LaurentPolynomial.T 1) = S' k c := by
  rw [fL, LaurentPolynomial.eval₂_T, zpow_one]; rfl

lemma fB_C (c : k) (l : L k) : fB k c (CB k l) = fL k c l := Polynomial.eval₂_C _ _

lemma fB_X (c : k) : fB k c (tB k) = jR k (tR k) := Polynomial.eval₂_X _ _

lemma σ0_inl (c : k) (b : B k) : σ0 k c (inlR k b) = fB k c b := liftR_inlR k _ _ _ b

lemma fB_sB (c : k) : fB k c (sB k) = S' k c := by rw [sB, fB_C, fL_T]

lemma σ0_eps (c : k) : σ0 k c (epsR k) = eps' k := liftR_epsR k _ _ _

lemma σ0_tR (c : k) : σ0 k c (tR k) = jR k (tR k) := (σ0_inl k c (tB k)).trans (fB_X k c)

lemma isUnit_jR_tR : IsUnit (jR k (tR k)) :=
  ⟨⟨_, _, t_mul_it k, (mul_comm _ _).trans (t_mul_it k)⟩, rfl⟩

/-- The automorphism `σ_c` of `R[1/t]`: `t ↦ t`, `s ↦ (1 + c ε / t) s`, `ε ↦ ε`. -/
def σ (c : k) : Rt k →+* Rt k :=
  IsLocalization.Away.lift (tR k) (g := σ0 k c) (by rw [σ0_tR]; exact isUnit_jR_tR k)

lemma σ_jR (c : k) (r : R k) : σ k c (jR k r) = σ0 k c r :=
  IsLocalization.Away.lift_eq (tR k) _ r

lemma σ_kRt (c a : k) : σ k c (kRt k a) = kRt k a := by
  show σ k c (jR k (inlR k (kB k a))) = kRt k a
  rw [σ_jR, σ0_inl]
  exact (fB_C k c _).trans (fL_C k c a)

lemma σ_eps' (c : k) : σ k c (eps' k) = eps' k := by rw [eps', σ_jR, σ0_eps]; rfl

lemma σ_t (c : k) : σ k c (jR k (tR k)) = jR k (tR k) := by rw [σ_jR, σ0_tR]

lemma σ_it (c : k) : σ k c (it k) = it k := by
  have h := congrArg (σ k c) (t_mul_it k)
  rw [map_mul, map_one, σ_t] at h
  calc σ k c (it k) = σ k c (it k) * (jR k (tR k) * it k) := by rw [t_mul_it, mul_one]
    _ = (jR k (tR k) * σ k c (it k)) * it k := by ring
    _ = it k := by rw [h, one_mul]

lemma σ_sR (c : k) : σ k c (jR k (sR k)) = S' k c := by
  rw [σ_jR, sR, σ0_inl, sB, fB_C, fL_T]

lemma σ_S' (c d : k) : σ k c (S' k d) = S' k (c + d) := by
  have h2 := eps'_mul_eps' k
  rw [S', map_mul, map_add, map_one, map_mul, map_mul, σ_kRt, σ_eps', σ_it, σ_sR, S', S',
    map_add]
  linear_combination (kRt k d * kRt k c * it k * it k * jR k (sR k)) * h2

/-- The automorphisms compose: `σ_c ∘ σ_d = σ_{c + d}`. -/
lemma σ_comp (c d : k) : (σ k c).comp (σ k d) = σ k (c + d) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (tR k))
  apply R_ringHom_ext
  · intro b
    simp only [RingHom.comp_apply, σ_jR, σ0_inl]
    have : (σ k c).comp (fB k d) = fB k (c + d) := by
      apply B_ringHom_ext
      · intro l
        simp only [RingHom.comp_apply, fB_C]
        have : (σ k c).comp (fL k d) = fL k (c + d) := by
          apply laurent_ringHom_ext
          · intro a; simp only [RingHom.comp_apply, fL_C, σ_kRt]
          · simp only [RingHom.comp_apply, fL_T, σ_S']
        exact congrArg (· l) this
      · simp only [RingHom.comp_apply, fB_X, σ_t]
    exact congrArg (· b) this
  · simp only [RingHom.comp_apply, σ_jR, σ0_eps, σ_eps']

lemma σ_zero : σ k 0 = RingHom.id (Rt k) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (tR k))
  apply R_ringHom_ext
  · intro b
    simp only [RingHom.comp_apply, σ_jR, σ0_inl, RingHom.id_apply]
    have : fB k 0 = (jR k).comp (inlR k) := by
      apply B_ringHom_ext
      · intro l
        rw [fB_C, RingHom.comp_apply]
        have : fL k 0 = (jR k).comp ((inlR k).comp (CB k)) := by
          apply laurent_ringHom_ext
          · intro a; rw [fL_C]; rfl
          · rw [fL_T, S', map_zero, zero_mul, zero_mul, add_zero, one_mul]; rfl
        exact congrArg (· l) this
      · rw [fB_X, RingHom.comp_apply]; rfl
    exact congrArg (· b) this
  · simp only [RingHom.comp_apply, σ_jR, σ0_eps, RingHom.id_apply]; rfl

/-- The gluing automorphism `σ_1` of `R[1/t]`, with inverse `σ_{-1}`. -/
def σe : Rt k ≃+* Rt k :=
  RingEquiv.ofRingHom (σ k 1) (σ k (-1)) (by rw [σ_comp, add_neg_cancel, σ_zero])
    (by rw [σ_comp, neg_add_cancel, σ_zero])

/-! ### The algebraic core of the counterexample -/

/-- `B[1/t]`. -/
abbrev Bt := Localization.Away (tB k)

/-- `B[1/t][ε]/(ε²)`, wrapped like `R`. -/
def Ct : Type := DualNumber (Bt k)

instance : CommRing (Ct k) := inferInstanceAs (CommRing (DualNumber (Bt k)))

def inlC : Bt k →+* Ct k := TrivSqZeroExt.inlHom (Bt k) (Bt k)
def epsC : Ct k := (DualNumber.eps : DualNumber (Bt k))
def fstC : Ct k →+* Bt k := fstRH (Bt k)
def sndC (x : Ct k) : Bt k := TrivSqZeroExt.snd (x : DualNumber (Bt k))

lemma epsC_mul_epsC : epsC k * epsC k = 0 := DualNumber.eps_mul_eps
lemma fstC_inlC (b : Bt k) : fstC k (inlC k b) = b := rfl
lemma sndC_inlC (b : Bt k) : sndC k (inlC k b) = 0 := rfl
lemma fstC_epsC : fstC k (epsC k) = 0 := rfl
lemma sndC_epsC : sndC k (epsC k) = 1 := rfl
lemma sndC_one : sndC k 1 = 0 := rfl
lemma sndC_add (x y : Ct k) : sndC k (x + y) = sndC k x + sndC k y := rfl
lemma sndC_mul (x y : Ct k) : sndC k (x * y) = fstC k x * sndC k y + sndC k x * fstC k y :=
  dual_snd_mul (A := Bt k) x y

/-- `R → B[1/t][ε]/(ε²)`. -/
def ψ0 : R k →+* Ct k := liftR k ((inlC k).comp (algebraMap (B k) (Bt k))) (epsC k) (epsC_mul_epsC k)

/-- `1/t` in `B[1/t]`. -/
def itB : Bt k := IsLocalization.Away.invSelf (tB k)

lemma tB_mul_itB : algebraMap (B k) (Bt k) (tB k) * itB k = 1 :=
  IsLocalization.Away.mul_invSelf (tB k)

lemma ψ0_inlR (b : B k) : ψ0 k (inlR k b) = inlC k (algebraMap (B k) (Bt k) b) :=
  liftR_inlR k _ _ _ b

lemma ψ0_epsR : ψ0 k (epsR k) = epsC k := liftR_epsR k _ _ _

lemma ψ0_tR : ψ0 k (tR k) = inlC k (algebraMap (B k) (Bt k) (tB k)) := ψ0_inlR k (tB k)

lemma inlC_t_mul_itB : inlC k (algebraMap (B k) (Bt k) (tB k)) * inlC k (itB k) = 1 := by
  rw [← map_mul, tB_mul_itB, map_one]

lemma isUnit_ψ0_tR : IsUnit (ψ0 k (tR k)) := by
  rw [ψ0_tR]
  exact ⟨⟨_, _, inlC_t_mul_itB k, (mul_comm _ _).trans (inlC_t_mul_itB k)⟩, rfl⟩

/-- `R[1/t] → B[1/t][ε]/(ε²)`. -/
def ψ : Rt k →+* Ct k := IsLocalization.Away.lift (tR k) (isUnit_ψ0_tR k)

lemma ψ_jR (r : R k) : ψ k (jR k r) = ψ0 k r := IsLocalization.Away.lift_eq (tR k) _ r

lemma ψ_it : ψ k (it k) = inlC k (itB k) := by
  have h := congrArg (ψ k) (t_mul_it k)
  rw [map_mul, map_one, ψ_jR, ψ0_tR] at h
  have h' := inlC_t_mul_itB k
  calc ψ k (it k)
      = ψ k (it k) * (inlC k (algebraMap (B k) (Bt k) (tB k)) * inlC k (itB k)) := by
        rw [h', mul_one]
    _ = (inlC k (algebraMap (B k) (Bt k) (tB k)) * ψ k (it k)) * inlC k (itB k) := by ring
    _ = inlC k (itB k) := by rw [h, one_mul]

lemma ψ_eps' : ψ k (eps' k) = epsC k := by rw [eps', ψ_jR, ψ0_epsR]

lemma ψ_kRt (a : k) : ψ k (kRt k a) = inlC k (algebraMap (B k) (Bt k) (kB k a)) := by
  show ψ k (jR k (inlR k (kB k a))) = _
  rw [ψ_jR, ψ0_inlR]

lemma ψ_S'1 : ψ k (S' k 1) =
    (1 + epsC k * inlC k (itB k)) * inlC k (algebraMap (B k) (Bt k) (sB k)) := by
  rw [S', map_one (kRt k), one_mul, map_mul, map_add, map_one, map_mul, ψ_eps', ψ_it, ψ_jR,
    sR, ψ0_inlR]

/-- The first component of `ψ ∘ fB 1` is the localization map. -/
lemma fst_ψ_fB (b : B k) : fstC k (ψ k (fB k 1 b)) = algebraMap (B k) (Bt k) b := by
  have : (fstC k).comp ((ψ k).comp (fB k 1)) = algebraMap (B k) (Bt k) := by
    apply B_ringHom_ext
    · intro l
      simp only [RingHom.comp_apply, fB_C]
      have : (fstC k).comp ((ψ k).comp (fL k 1)) = (algebraMap (B k) (Bt k)).comp (CB k) := by
        apply laurent_ringHom_ext
        · intro a
          rw [RingHom.comp_apply, RingHom.comp_apply, fL_C, ψ_kRt, fstC_inlC]; rfl
        · rw [RingHom.comp_apply, RingHom.comp_apply, fL_T, ψ_S'1, map_mul, map_add, map_one,
            map_mul, fstC_epsC, zero_mul, add_zero, one_mul, fstC_inlC]; rfl
      exact congrArg (· l) this
    · rw [RingHom.comp_apply, RingHom.comp_apply, fB_X, ψ_jR, ψ0_tR, fstC_inlC]
  exact congrArg (· b) this

variable (p : ℕ) [Fact p.Prime] [CharP k p]

omit [Fact p.Prime] in
lemma charP_B : CharP (B k) p :=
  charP_of_injective_ringHom (kB k).injective p

/-- A `p`-th root of `s ^ p` in `R` has first component `s`. -/
lemma fst_of_pow_eq (u : R k) (hu : u ^ p = sR k ^ p) : fstR k u = sB k := by
  have := charP_B k p
  have h := congrArg (fstR k) hu
  rw [map_pow, map_pow, sR, fstR_inlR] at h
  exact frobenius_inj (B k) p h

/-- The core: two local `p`-th roots of `s ^ p` never match across the twisted gluing. -/
theorem core (u₁ u₂ : R k) (h₁ : u₁ ^ p = sR k ^ p) (h₂ : u₂ ^ p = sR k ^ p)
    (h : jR k u₁ = σ k 1 (jR k u₂)) : False := by
  have e₁ := R_decomp k u₁
  have e₂ := R_decomp k u₂
  rw [fst_of_pow_eq k p u₁ h₁] at e₁
  rw [fst_of_pow_eq k p u₂ h₂] at e₂
  set b₁ := sndR k u₁
  set b₂ := sndR k u₂
  -- Apply `ψ` and compare second components.
  have hψ : sndC k (ψ k (jR k u₁)) = sndC k (ψ k (σ k 1 (jR k u₂))) := by rw [h]
  rw [ψ_jR, σ_jR, e₂, e₁] at hψ
  rw [map_add (σ0 k 1), map_mul (σ0 k 1), σ0_inl, σ0_inl, σ0_eps, fB_sB] at hψ
  rw [map_add (ψ0 k), map_mul (ψ0 k), ψ0_inlR, ψ0_inlR, ψ0_epsR] at hψ
  rw [map_add (ψ k), map_mul (ψ k), ψ_S'1, ψ_eps'] at hψ
  simp only [sndC_add, sndC_mul, sndC_one, sndC_inlC, sndC_epsC, fstC_inlC, fstC_epsC, map_add,
    map_mul, map_one, fst_ψ_fB, mul_zero, mul_one, zero_mul, zero_add, add_zero, one_mul] at hψ
  -- Now `hψ` is an identity in `B[1/t]`; clear the denominator `t`.
  have key : algebraMap (B k) (Bt k) (tB k * b₁) =
      algebraMap (B k) (Bt k) (sB k + tB k * b₂) := by
    have ht := tB_mul_itB k
    rw [map_mul, map_add, map_mul]
    linear_combination (algebraMap (B k) (Bt k) (tB k)) * hψ
      + (algebraMap (B k) (Bt k) (sB k)) * ht
  have hinj : Function.Injective (algebraMap (B k) (Bt k)) :=
    IsLocalization.injective (Bt k) (powers_le_nonZeroDivisors_of_noZeroDivisors (tB_ne_zero k))
  have key' := congrArg (ev0 k) (hinj key)
  rw [map_mul, map_add, map_mul, ev0_tB, ev0_sB, zero_mul, zero_mul, add_zero] at key'
  exact (LaurentPolynomial.isUnit_T 1).ne_zero key'.symm


/-! ### The scheme: two copies of `Spec R` glued along `Spec R[1/t]` by `σ_1` -/

section Scheme

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

variable (k : Type) [Field k]

/-- `Spec R[1/t] → Spec R`, the inclusion of `D(t)`. -/
def fSp : Spec (CommRingCat.of (Rt k)) ⟶ Spec (CommRingCat.of (R k)) :=
  Spec.map (CommRingCat.ofHom (jR k))

instance : IsOpenImmersion (fSp k) := IsOpenImmersion.of_isLocalization (tR k)

/-- `Spec σ_1`, an automorphism of `Spec R[1/t]`. -/
def σSp : Spec (CommRingCat.of (Rt k)) ⟶ Spec (CommRingCat.of (Rt k)) :=
  Spec.map (CommRingCat.ofHom (σe k).toRingHom)

instance : IsIso (σSp k) := by
  have : IsIso (CommRingCat.ofHom (σe k).toRingHom) :=
    ⟨⟨CommRingCat.ofHom (σe k).symm.toRingHom, by ext x; simp, by ext x; simp⟩⟩
  unfold σSp
  infer_instance

/-- The second gluing map `Spec R[1/t] → Spec R`, twisted by `σ_1`. -/
def gSp : Spec (CommRingCat.of (Rt k)) ⟶ Spec (CommRingCat.of (R k)) := σSp k ≫ fSp k

instance : IsOpenImmersion (gSp k) := by unfold gSp; infer_instance

instance spanOpenImm : ∀ {i j : WalkingSpan} (u : i ⟶ j),
    IsOpenImmersion ((span (fSp k) (gSp k)).map u) := by
  intro i j u
  cases u using WidePushoutShape.Hom.casesOn with
  | id =>
    rw [show ∀ x, (span (fSp k) (gSp k)).map (WidePushoutShape.Hom.id x) = 𝟙 _ from
      fun x => (span (fSp k) (gSp k)).map_id x]
    infer_instance
  | init j =>
    cases j
    · exact (inferInstance : IsOpenImmersion (fSp k))
    · exact (inferInstance : IsOpenImmersion (gSp k))

instance : HasPushout (fSp k) (gSp k) :=
  HasColimit.mk ⟨_, Scheme.IsLocallyDirected.isColimit (span (fSp k) (gSp k))⟩

/-- The glued scheme `X`. -/
abbrev X : Scheme := pushout (fSp k) (gSp k)

instance : IsOpenImmersion (pushout.inl (fSp k) (gSp k)) :=
  (inferInstance : IsOpenImmersion (colimit.ι (span (fSp k) (gSp k)) WalkingSpan.left))

instance : IsOpenImmersion (pushout.inr (fSp k) (gSp k)) :=
  (inferInstance : IsOpenImmersion (colimit.ι (span (fSp k) (gSp k)) WalkingSpan.right))

lemma jointly (x : X k) :
    (∃ y, pushout.inl (fSp k) (gSp k) y = x) ∨ (∃ y, pushout.inr (fSp k) (gSp k) y = x) := by
  obtain ⟨i, y, hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span (fSp k) (gSp k)) x
  rcases i with _ | ⟨_ | _⟩
  · left
    refine ⟨fSp k y, ?_⟩
    rw [← hy, ← colimit.w (span (fSp k) (gSp k)) (WidePushoutShape.Hom.init WalkingPair.left)]
    rfl
  · left; exact ⟨y, hy⟩
  · right; exact ⟨y, hy⟩

/-- The structure map `Spec R → Spec k`. -/
def skR : Spec (CommRingCat.of (R k)) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (kR k))

lemma w_k : fSp k ≫ skR k = gSp k ≫ skR k := by
  simp only [fSp, gSp, σSp, skR, ← Spec.map_comp]
  congr 1
  ext a
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  exact (σ_kRt k 1 a).symm

/-- `X` as a `k`-scheme. -/
def Xo : Over (Spec (CommRingCat.of k)) := Over.mk (pushout.desc (skR k) (skR k) (w_k k))

/-- `Spec R` as a `k`-scheme. -/
def Uo : Over (Spec (CommRingCat.of k)) := Over.mk (skR k)

def ι1 : Uo k ⟶ Xo k := Over.homMk (pushout.inl (fSp k) (gSp k))
  (pushout.inl_desc (f := fSp k) (g := gSp k) (skR k) (skR k) (w_k k))
def ι2 : Uo k ⟶ Xo k := Over.homMk (pushout.inr (fSp k) (gSp k))
  (pushout.inr_desc (f := fSp k) (g := gSp k) (skR k) (skR k) (w_k k))

/-- The two charts. -/
def π (i : Fin 2) : Uo k ⟶ Xo k := Fin.cases (ι1 k) (fun _ => ι2 k) i

lemma π_zero : π k 0 = ι1 k := rfl
lemma π_one : π k 1 = ι2 k := rfl

lemma cover : Sieve.ofArrows (fun _ : Fin 2 => Uo k) (π k) ∈
    (Scheme.etaleTopology.{0}.over (Spec (CommRingCat.of k))) (Xo k) := by
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  apply Precoverage.generate_mem_toGrothendieck
  refine (Scheme.ofArrows_mem_precoverage_iff @Etale).mpr ⟨fun x => ?_, fun i => ?_⟩
  · rcases jointly k x with ⟨y, hy⟩ | ⟨y, hy⟩
    · exact ⟨0, y, hy⟩
    · exact ⟨1, y, hy⟩
  · fin_cases i
    · exact (inferInstance : Etale (pushout.inl (fSp k) (gSp k)))
    · exact (inferInstance : Etale (pushout.inr (fSp k) (gSp k)))

/-! ### Global sections -/

lemma spec_appTop_inv {A B : CommRingCat.{0}} (f : A ⟶ B) (a : A) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso A).inv a) = (Scheme.ΓSpecIso B).inv (f a) :=
  (congrArg (fun m => m.hom a) (Scheme.ΓSpecIso_inv_naturality f)).symm

lemma spec_appTop_hom {A B : CommRingCat.{0}} (f : A ⟶ B) (y : Γ(Spec A, ⊤)) :
    (Scheme.ΓSpecIso B).hom ((Spec.map f).appTop y) = f ((Scheme.ΓSpecIso A).hom y) :=
  congrArg (fun m => m.hom y) (Scheme.ΓSpecIso_naturality f)

lemma one_add_pow_of_mul_self {A : Type} [CommRing A] (x : A) (hx : x * x = 0) (n : ℕ) :
    (1 + x) ^ n = 1 + n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination (n : A) * hx

variable (p : ℕ) [Fact p.Prime] [CharP k p]

omit [Fact p.Prime] in
lemma S'_pow : S' k 1 ^ p = jR k (sR k) ^ p := by
  have hx : (kRt k 1 * eps' k * it k) * (kRt k 1 * eps' k * it k) = 0 := by
    linear_combination (kRt k 1 ^ 2 * it k ^ 2) * eps'_mul_eps' k
  have hp : (p : Rt k) = 0 := by rw [← map_natCast (kRt k) p, CharP.cast_eq_zero, map_zero]
  rw [S', mul_pow, one_add_pow_of_mul_self _ hx, hp, zero_mul, add_zero, one_mul]

/-- `ℤ[T] → R`, `T ↦ s ^ p`. -/
def ψp : Polynomial ℤ →+* R k := Polynomial.eval₂RingHom (Int.castRingHom (R k)) (sR k ^ p)

def specψ : Spec (CommRingCat.of (R k)) ⟶ Spec (CommRingCat.of (Polynomial ℤ)) :=
  Spec.map (CommRingCat.ofHom (ψp k p))

omit [Fact p.Prime] in
lemma wφ : fSp k ≫ specψ k p = gSp k ≫ specψ k p := by
  simp only [fSp, gSp, σSp, specψ, ← Spec.map_comp]
  congr 1
  ext1
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
  apply Polynomial.ringHom_ext
  · intro n
    simp [ψp]
  · simp only [RingHom.comp_apply, ψp, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, map_pow]
    change jR k (sR k) ^ p = σ k 1 (jR k (sR k)) ^ p
    rw [σ_sR, S'_pow]

/-- The function `s ^ p` on `X`, as a map to the affine line over `ℤ`. -/
def φ : (Xo k).left ⟶ Spec (CommRingCat.of (Polynomial ℤ)) := pushout.desc _ _ (wφ k p)

omit [Fact p.Prime] in
lemma π_left_φ (i : Fin 2) : (π k i).left ≫ φ k p = specψ k p := by
  fin_cases i
  · exact pushout.inl_desc (f := fSp k) (g := gSp k) _ _ (wφ k p)
  · exact pushout.inr_desc (f := fSp k) (g := gSp k) _ _ (wφ k p)

/-- The unit `s` of `R`. -/
def sRu : (R k)ˣ := ⟨sR k, sRi k, sR_mul_sRi k, by rw [mul_comm]; exact sR_mul_sRi k⟩

/-- The unit `s` as a global section of `Spec R`. -/
def sΓ : (Γ(Spec (CommRingCat.of (R k)), ⊤))ˣ :=
  Units.map (Scheme.ΓSpecIso (CommRingCat.of (R k))).inv.hom.toMonoidHom (sRu k)

lemma sΓ_val : ((sΓ k : Γ(Spec (CommRingCat.of (R k)), ⊤)ˣ) : Γ(Spec (CommRingCat.of (R k)), ⊤)) =
    (Scheme.ΓSpecIso (CommRingCat.of (R k))).inv (sR k) := rfl

omit [Fact p.Prime] [CharP k p] in
lemma mk_eq_mk_iff {M : Type} [CommRing M] (a b : Mˣ) :
    (QuotientGroup.mk a : Mˣ ⧸ rootsOfUnity p M) = QuotientGroup.mk b ↔
      (a : M) ^ p = (b : M) ^ p := by
  rw [QuotientGroup.eq, mem_rootsOfUnity, mul_pow, inv_pow, inv_mul_eq_one, Units.ext_iff,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]

/-- The presheaf `𝔾_m / μ_p` is not a sheaf for the étale topology on `k`-schemes. -/
theorem not_sheaf :
    ¬ Presieve.IsSheaf (Scheme.etaleTopology.{0}.over (Spec (CommRingCat.of k))) (GmModMu k p) := by
  intro hsh
  have hfor := (Presieve.isSheafFor_iff_generate _).mpr (hsh _ (cover k))
  rw [Presieve.isSheafFor_arrows_iff] at hfor
  let xs : (GmModMu k p).obj (op (Uo k)) :=
    (QuotientGroup.mk (sΓ k) : Γ(Spec (CommRingCat.of (R k)), ⊤)ˣ ⧸ rootsOfUnity p _)
  let isoR := Scheme.ΓSpecIso (CommRingCat.of (R k))
  -- pulling `s ^ p` back along any map to a chart only depends on the composite to `X`
  have h3 : ∀ {W : Scheme} (g : W ⟶ Spec (CommRingCat.of (R k))),
      (g ≫ specψ k p).appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℤ))).inv.hom Polynomial.X)
        = (g.appTop.hom (isoR.inv.hom (sR k))) ^ p := by
    intro W g
    have e := congrArg (fun m => m.hom Polynomial.X)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (ψp k p)))
    have hX : ψp k p Polynomial.X = sR k ^ p := Polynomial.eval₂_X _ _
    rw [← map_pow, ← map_pow, ← hX]
    exact congrArg g.appTop.hom e.symm
  have hcompat : Presieve.Arrows.Compatible (GmModMu k p) (π k) (fun _ => xs) := by
    intro i j Z gi gj hij
    change (QuotientGroup.mk (Units.map gi.left.appTop.hom.toMonoidHom (sΓ k)) :
        Γ(Z.left, ⊤)ˣ ⧸ rootsOfUnity p _) =
      QuotientGroup.mk (Units.map gj.left.appTop.hom.toMonoidHom (sΓ k))
    rw [mk_eq_mk_iff]
    change gi.left.appTop.hom (isoR.inv.hom (sR k)) ^ p = gj.left.appTop.hom (isoR.inv.hom (sR k)) ^ p
    have h2 : gi.left ≫ specψ k p = gj.left ≫ specψ k p :=
      calc gi.left ≫ specψ k p = gi.left ≫ ((π k i).left ≫ φ k p) := by rw [π_left_φ]
        _ = (gi ≫ π k i).left ≫ φ k p := by rw [Over.comp_left, Category.assoc]
        _ = (gj ≫ π k j).left ≫ φ k p := by rw [hij]
        _ = gj.left ≫ ((π k j).left ≫ φ k p) := by rw [Over.comp_left, Category.assoc]
        _ = gj.left ≫ specψ k p := by rw [π_left_φ]
    exact (h3 gi.left).symm.trans
      ((congrArg (fun m => m.appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℤ))).inv.hom Polynomial.X)) h2).trans
        (h3 gj.left))
  obtain ⟨t, ht, -⟩ := hfor (fun _ => xs) hcompat
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective t
  -- the restrictions of `u` to the charts are `p`-th roots of `s ^ p`
  have hroot : ∀ i : Fin 2,
      (isoR.hom.hom ((π k i).left.appTop.hom u.val)) ^ p = sR k ^ p := by
    intro i
    have h' : ((π k i).left.appTop.hom u.val) ^ p = (isoR.inv.hom (sR k)) ^ p :=
      (mk_eq_mk_iff p (M := Γ(Spec (CommRingCat.of (R k)), ⊤))
        (Units.map (π k i).left.appTop.hom.toMonoidHom u) (sΓ k)).mp (ht i)
    have e2 : isoR.hom.hom (isoR.inv.hom (sR k)) = sR k :=
      congrArg (fun m => m.hom (sR k)) isoR.inv_hom_id
    calc (isoR.hom.hom ((π k i).left.appTop.hom u.val)) ^ p
        = isoR.hom.hom (((π k i).left.appTop.hom u.val) ^ p) := (map_pow isoR.hom.hom _ p).symm
      _ = isoR.hom.hom ((isoR.inv.hom (sR k)) ^ p) := congrArg isoR.hom.hom h'
      _ = (isoR.hom.hom (isoR.inv.hom (sR k))) ^ p := map_pow isoR.hom.hom _ p
      _ = sR k ^ p := by rw [e2]
  let u₁ : R k := isoR.hom.hom ((pushout.inl (fSp k) (gSp k)).appTop.hom u.val)
  let u₂ : R k := isoR.hom.hom ((pushout.inr (fSp k) (gSp k)).appTop.hom u.val)
  -- the gluing square relates them through `σ_1`
  have hsq : jR k u₁ = σ k 1 (jR k u₂) := by
    let isoRt := Scheme.ΓSpecIso (CommRingCat.of (Rt k))
    have hc := congrArg (fun m => isoRt.hom.hom (m.appTop.hom u.val))
      (pushout.condition (f := fSp k) (g := gSp k))
    have e1 : ∀ y, isoRt.hom.hom ((fSp k).appTop.hom y) = jR k (isoR.hom.hom y) := fun y =>
      congrArg (fun m => m.hom y) (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (jR k)))
    have e2 : ∀ y, isoRt.hom.hom ((σSp k).appTop.hom y) = σ k 1 (isoRt.hom.hom y) := fun y =>
      congrArg (fun m => m.hom y) (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (σe k).toRingHom))
    change isoRt.hom.hom ((fSp k).appTop.hom ((pushout.inl (fSp k) (gSp k)).appTop.hom u.val)) =
      isoRt.hom.hom ((σSp k).appTop.hom ((fSp k).appTop.hom
        ((pushout.inr (fSp k) (gSp k)).appTop.hom u.val))) at hc
    rw [e1, e2, e1] at hc
    exact hc
  exact core k p u₁ u₂ (hroot 0) (hroot 1) hsq

end Scheme

end OMA.mo321276

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321276.main) := by
  intro h
  exact OMA.mo321276.not_sheaf (ZMod 2) 2 (h (ZMod 2) 2)
