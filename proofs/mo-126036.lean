import OMAStatements.S_mo_126036
import Mathlib

namespace OMA.S_mo_126036

open Polynomial

section galois
variable {Γ : Type} [DecidableEq Γ] (gΓ : FiniteGroup Γ)

theorem listSum_eq {β : Type} [AddCommMonoid β] (f : Γ → β) :
    listSum (gΓ.elems.map f) = ∑ x ∈ gΓ.elems.toFinset, f x := by
  rw [List.sum_toFinset f gΓ.nodup_elems]
  generalize gΓ.elems = l
  induction l with
  | nil => rfl
  | cons a l ih => simp [listSum, ih]

theorem reindex {β : Type} [AddCommMonoid β] (f : Γ → β) (σ : Γ) :
    ∑ x ∈ gΓ.elems.toFinset, f (gΓ.mul σ x) = ∑ x ∈ gΓ.elems.toFinset, f x := by
  refine Finset.sum_nbij' (gΓ.mul σ) (gΓ.mul (gΓ.inv σ)) ?_ ?_ ?_ ?_ ?_
  · intro a _; exact List.mem_toFinset.2 (gΓ.mem_elems _)
  · intro a _; exact List.mem_toFinset.2 (gΓ.mem_elems _)
  · intro a _; rw [← gΓ.mul_assoc, gΓ.inv_mul_cancel, gΓ.one_mul]
  · intro a _; rw [← gΓ.mul_assoc, gΓ.mul_inv_cancel, gΓ.one_mul]
  · intro a _; rfl

variable {L : Type} [Field L]

def actHom {gΓ : FiniteGroup Γ} (F : GaloisFieldAction Γ L gΓ) (σ : Γ) : L →+ L :=
  ⟨⟨F.act σ, F.act_zero σ⟩, F.act_add σ⟩

theorem act_sum {gΓ : FiniteGroup Γ} (F : GaloisFieldAction Γ L gΓ) (σ : Γ) (s : Finset Γ)
    (f : Γ → L) : F.act σ (∑ x ∈ s, f x) = ∑ x ∈ s, F.act σ (f x) :=
  map_sum (actHom F σ) f s

theorem addH90 {gΓ : FiniteGroup Γ} (F : GaloisFieldAction Γ L gΓ)
    (hθ : ∃ θ : L, listSum (gΓ.elems.map (fun τ => F.act τ θ)) = 1) :
    TrivialH1 (addGalAction F) := by
  obtain ⟨θ, hθ⟩ := hθ
  rw [listSum_eq] at hθ
  intro c hc
  have hc' : ∀ σ τ, c (gΓ.mul σ τ) = c σ + F.act σ (c τ) := hc
  set T := gΓ.elems.toFinset
  set b := ∑ τ ∈ T, c τ * F.act τ θ with hb
  have key : ∀ σ, F.act σ b + c σ = b := by
    intro σ
    have h1 : F.act σ b = ∑ τ ∈ T, F.act σ (c τ) * F.act (gΓ.mul σ τ) θ := by
      rw [hb, act_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [F.act_mul, F.act_mul_group]
    have h2 : c σ = ∑ τ ∈ T, c σ * F.act (gΓ.mul σ τ) θ := by
      rw [← Finset.mul_sum]
      have := reindex gΓ (fun x => F.act x θ) σ
      rw [this, hθ, mul_one]
    have h3 := reindex gΓ (fun τ => c τ * F.act τ θ) σ
    rw [h1, h2, ← Finset.sum_add_distrib, hb, ← h3]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hc' σ τ]; ring
  refine ⟨-b, fun σ => ?_⟩
  show c σ = -(-b) + F.act σ (-b)
  have hneg : F.act σ (-b) = -F.act σ b := map_neg (actHom F σ) b
  rw [hneg]
  linear_combination key σ

theorem mulH90 {gΓ : FiniteGroup Γ} (F : GaloisFieldAction Γ L gΓ)
    (c : Γ → { x : L // x ≠ 0 }) (hc : IsOneCocycle (unitGalAction F) c)
    (hθ : ∃ θ : L, listSum (gΓ.elems.map (fun τ => (c τ).1 * F.act τ θ)) ≠ 0) :
    IsOneCoboundary (unitGalAction F) c := by
  obtain ⟨θ, hθ⟩ := hθ
  rw [listSum_eq] at hθ
  have hc' : ∀ σ τ, (c (gΓ.mul σ τ)).1 = (c σ).1 * F.act σ (c τ).1 := fun σ τ =>
    congrArg Subtype.val (hc σ τ)
  set T := gΓ.elems.toFinset
  set b := ∑ τ ∈ T, (c τ).1 * F.act τ θ with hb
  have key : ∀ σ, (c σ).1 * F.act σ b = b := by
    intro σ
    have h3 := reindex gΓ (fun τ => (c τ).1 * F.act τ θ) σ
    rw [hb, act_sum, Finset.mul_sum, ← h3]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [F.act_mul, F.act_mul_group, hc' σ τ]; ring
  refine ⟨⟨b⁻¹, inv_ne_zero hθ⟩, fun σ => ?_⟩
  apply Subtype.ext
  show (c σ).1 = b⁻¹⁻¹ * F.act σ b⁻¹
  have hne : F.act σ b ≠ 0 := by
    intro h0; have := key σ; rw [h0, mul_zero] at this; exact hθ this.symm
  have hinv : F.act σ b⁻¹ = (F.act σ b)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← F.act_mul, mul_inv_cancel₀ hθ, F.act_one_elem]
  rw [inv_inv, hinv, eq_mul_inv_iff_mul_eq₀ hne]
  exact key σ

end galois

theorem devissage {Γ N E Q : Type} {gΓ : FiniteGroup Γ} (AN : GalAction Γ N gΓ)
    (AE : GalAction Γ E gΓ) (AQ : GalAction Γ Q gΓ) (ses : GalSES AN AE AQ)
    (hN : TrivialH1 AN) (hQ : TrivialH1 AQ) : TrivialH1 AE := by
  intro c hc
  let _ : Mul E := ⟨AE.mul⟩
  let _ : One E := ⟨AE.one⟩
  let _ : Inv E := ⟨AE.inv⟩
  let _ : Group E := Group.ofLeftAxioms AE.mul_assoc AE.one_mul AE.inv_mul_cancel
  let _ : Mul N := ⟨AN.mul⟩
  let _ : One N := ⟨AN.one⟩
  let _ : Inv N := ⟨AN.inv⟩
  let _ : Group N := Group.ofLeftAxioms AN.mul_assoc AN.one_mul AN.inv_mul_cancel
  let _ : Mul Q := ⟨AQ.mul⟩
  let _ : One Q := ⟨AQ.one⟩
  let _ : Inv Q := ⟨AQ.inv⟩
  let _ : Group Q := Group.ofLeftAxioms AQ.mul_assoc AQ.one_mul AQ.inv_mul_cancel
  let inc : N →* E := MonoidHom.mk' ses.incl ses.incl_mul
  let pr : E →* Q := MonoidHom.mk' ses.proj ses.proj_mul
  let aE : Γ → E →* E := fun σ => MonoidHom.mk' (AE.act σ) (AE.act_mul_elem σ)
  let aQ : Γ → Q →* Q := fun σ => MonoidHom.mk' (AQ.act σ) (AQ.act_mul_elem σ)
  have inc_mul : ∀ x y, ses.incl (x * y) = ses.incl x * ses.incl y := ses.incl_mul
  have inc_inv : ∀ x, ses.incl x⁻¹ = (ses.incl x)⁻¹ := fun x => map_inv inc x
  have pr_mul : ∀ x y, ses.proj (x * y) = ses.proj x * ses.proj y := ses.proj_mul
  have pr_inv : ∀ x, ses.proj x⁻¹ = (ses.proj x)⁻¹ := fun x => map_inv pr x
  have aE_mul : ∀ σ (x y : E), AE.act σ (x * y) = AE.act σ x * AE.act σ y := AE.act_mul_elem
  have aE_inv : ∀ σ (x : E), AE.act σ x⁻¹ = (AE.act σ x)⁻¹ := fun σ x => map_inv (aE σ) x
  have aQ_inv : ∀ σ (x : Q), AQ.act σ x⁻¹ = (AQ.act σ x)⁻¹ := fun σ x => map_inv (aQ σ) x
  have hc' : ∀ σ τ, c (gΓ.mul σ τ) = c σ * AE.act σ (c τ) := hc
  -- project to Q
  have hd : IsOneCocycle AQ (fun σ => ses.proj (c σ)) := by
    intro σ τ
    show ses.proj (c (gΓ.mul σ τ)) = ses.proj (c σ) * AQ.act σ (ses.proj (c τ))
    rw [hc', pr_mul, ses.proj_act]
  obtain ⟨q, hq⟩ := hQ _ hd
  have hq' : ∀ σ, ses.proj (c σ) = q⁻¹ * AQ.act σ q := hq
  obtain ⟨e, he⟩ := ses.proj_surj q
  let c' : Γ → E := fun σ => e * c σ * (AE.act σ e)⁻¹
  have hc'1 : ∀ σ, ses.proj (c' σ) = AQ.one := by
    intro σ
    show ses.proj (e * c σ * (AE.act σ e)⁻¹) = 1
    rw [pr_mul, pr_mul, pr_inv, ses.proj_act, he, hq']
    group
  choose n hn using fun σ => (ses.exact (c' σ)).1 (hc'1 σ)
  have hc'coc : ∀ σ τ, c' (gΓ.mul σ τ) = c' σ * AE.act σ (c' τ) := by
    intro σ τ
    show e * c (gΓ.mul σ τ) * (AE.act (gΓ.mul σ τ) e)⁻¹ =
      e * c σ * (AE.act σ e)⁻¹ * AE.act σ (e * c τ * (AE.act τ e)⁻¹)
    rw [hc', AE.act_mul_group, aE_mul, aE_mul, aE_inv]
    group
  have hncoc : IsOneCocycle AN n := by
    intro σ τ
    apply ses.incl_inj
    show ses.incl (n (gΓ.mul σ τ)) = ses.incl (n σ * AN.act σ (n τ))
    rw [inc_mul, ses.incl_act, hn, hn, hn, hc'coc]
  obtain ⟨mN, hm⟩ := hN n hncoc
  have hm' : ∀ σ, n σ = mN⁻¹ * AN.act σ mN := hm
  refine ⟨ses.incl mN * e, fun σ => ?_⟩
  show c σ = (ses.incl mN * e)⁻¹ * AE.act σ (ses.incl mN * e)
  have h1 : c σ = e⁻¹ * c' σ * AE.act σ e := by
    show c σ = e⁻¹ * (e * c σ * (AE.act σ e)⁻¹) * AE.act σ e
    group
  rw [h1, ← hn σ, hm' σ, inc_mul, inc_inv, ses.incl_act, aE_mul]
  group

theorem unip {Γ L : Type} [Field L] {gΓ : FiniteGroup Γ} (F : GaloisFieldAction Γ L gΓ)
    (hadd : TrivialH1 (addGalAction F)) {U : Type} (AU : GalAction Γ U gΓ)
    (h : UnipotentFiltered L F AU) : TrivialH1 AU := by
  induction h with
  | base AU htriv => intro c _; exact ⟨AU.one, fun σ => (htriv _).trans (htriv _).symm⟩
  | step ses _ ih => exact devissage _ _ _ ses ih hadd

-- root data
theorem vecDot_eq : ∀ {r : Nat} (u v : Fin r → Int), vecDot u v = ∑ i, u i * v i
  | 0, _, _ => by simp [vecDot]
  | r + 1, u, v => by rw [vecDot, Fin.sum_univ_succ, vecDot_eq]

theorem linComb_eq : ∀ {m : Nat} (c a : Fin m → Int), linComb c a = ∑ i, c i * a i
  | 0, _, _ => by simp [linComb]
  | m + 1, c, a => by rw [linComb, Fin.sum_univ_succ, linComb_eq]

theorem part3 (r m : Nat) (Ψ : RootDatum r m) :
      ∃ (Ψ' : RootDatum (r + m) m)
        (π : (Fin (r + m) → Int) → (Fin r → Int))
        (ι : (Fin m → Int) → (Fin (r + m) → Int)),
        (∀ v : Fin r → Int, ∃ w : Fin (r + m) → Int, π w = v) ∧
        (∀ t1 t2 : Fin m → Int, ι t1 = ι t2 → t1 = t2) ∧
        (∀ w : Fin (r + m) → Int, (∀ j : Fin r, π w j = 0) ↔ ∃ t : Fin m → Int, ι t = w) ∧
        (∀ i : Fin m, π (Ψ'.coroots i) = Ψ.coroots i) ∧
        (∀ (i : Fin m) (t : Fin m → Int), vecDot (Ψ'.roots i) (ι t) = 0) ∧
        (∀ i j : Fin m, vecDot (Ψ'.roots i) (Ψ'.coroots j) = vecDot (Ψ.roots i) (Ψ.coroots j)) ∧
        IsSimplyConnectedCoroots Ψ'.coroots := by
  let cor : Fin m → Fin (r + m) → Int := fun i => Fin.append (Ψ.coroots i) (Pi.single i 1)
  let rts : Fin m → Fin (r + m) → Int := fun i => Fin.append (Ψ.roots i) 0
  have hpair : ∀ i j, vecDot (rts i) (cor j) = vecDot (Ψ.roots i) (Ψ.coroots j) := by
    intro i j
    rw [vecDot_eq, vecDot_eq, Fin.sum_univ_add]
    simp [rts, cor]
  let Ψ' : RootDatum (r + m) m := ⟨rts, cor, fun i => by rw [hpair]; exact Ψ.cartan_two i⟩
  refine ⟨Ψ', fun w j => w (Fin.castAdd m j), fun t => Fin.append 0 t, ?_, ?_, ?_, ?_, ?_, hpair, ?_⟩
  · intro v
    exact ⟨Fin.append v 0, funext fun j => by simp⟩
  · intro t1 t2 h
    funext i
    have := congrFun h (Fin.natAdd r i)
    simpa using this
  · intro w
    constructor
    · intro h
      refine ⟨fun i => w (Fin.natAdd r i), funext fun j => ?_⟩
      induction j using Fin.addCases with
      | left j => simp [h j]
      | right i => simp
    · rintro ⟨t, rfl⟩ j
      simp
  · intro i
    funext j
    simp [Ψ', cor]
  · intro i t
    rw [vecDot_eq, Fin.sum_univ_add]
    simp [Ψ', rts]
  · intro v k hk ⟨c, hc⟩
    have hci : ∀ i, k * v (Fin.natAdd r i) = c i := by
      intro i
      have := hc (Fin.natAdd r i)
      rw [linComb_eq] at this
      simpa [Ψ', cor, Pi.single_apply] using this
    refine ⟨fun i => v (Fin.natAdd r i), fun j => ?_⟩
    apply mul_left_cancel₀ hk
    rw [show k * v j = linComb c (fun i => Ψ'.coroots i j) from hc j, linComb_eq, linComb_eq,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hci i]; ring

-- polynomials
section poly
variable {F : Type} [Field F]

noncomputable def toP : Poly F → F[X]
  | [] => 0
  | a :: p => C a + X * toP p

theorem coeff_toP : ∀ (p : Poly F) (i : ℕ), (toP p).coeff i = polyCoeff p i
  | [], i => by simp [toP, polyCoeff]
  | a :: p, 0 => by simp [toP, polyCoeff]
  | a :: p, i + 1 => by simp [toP, polyCoeff, coeff_toP p i, coeff_C]

theorem equiv_iff (p q : Poly F) : polyEquiv p q ↔ toP p = toP q := by
  rw [Polynomial.ext_iff]; simp [polyEquiv, coeff_toP]

theorem toP_add : ∀ p q : Poly F, toP (polyAdd p q) = toP p + toP q
  | [], q => by simp [polyAdd, toP]
  | a :: p, [] => by simp [polyAdd, toP]
  | a :: p, b :: q => by simp [polyAdd, toP, toP_add p q]; ring

theorem toP_smul (c : F) : ∀ p : Poly F, toP (polySmul c p) = C c * toP p
  | [] => by simp [polySmul, toP]
  | a :: p => by simp [polySmul, toP, toP_smul c p]; ring

theorem toP_mul : ∀ p q : Poly F, toP (polyMul p q) = toP p * toP q
  | [], q => by simp [polyMul, toP]
  | a :: p, q => by simp [polyMul, toP, toP_add, toP_smul, toP_mul p q]; ring

def invHom (I : FieldInvolution F) : F →+* F where
  toFun := I.σ
  map_one' := I.map_one
  map_mul' := I.map_mul
  map_zero' := I.map_zero
  map_add' := I.map_add

theorem toP_map (I : FieldInvolution F) : ∀ p : Poly F,
    toP (polyMap I.σ p) = (toP p).map (invHom I)
  | [] => by simp [polyMap, toP]
  | a :: p => by
    simp only [polyMap, toP, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, toP_map I p]
    rfl

theorem invHom_inj (I : FieldInvolution F) : Function.Injective (invHom I) := by
  intro a b h
  have : I.σ (I.σ a) = I.σ (I.σ b) := congrArg I.σ h
  rwa [I.invol, I.invol] at this

theorem part4 (I : FieldInvolution F) :
    IsRatInvariant I ([0, 1], [1]) ∧ ¬ IsRatNorm I ([0, 1], [1]) := by
  constructor
  · intro i
    simp [polyMap, I.map_zero, I.map_one]
  · rintro ⟨p, q, hp, hq, h⟩
    simp only [ratEquiv] at h
    rw [equiv_iff] at h
    simp only [toP_mul, toP_map] at h
    rw [equiv_iff] at hp hq
    have hP : toP p ≠ 0 := by simpa [toP] using hp
    have hQ : toP q ≠ 0 := by simpa [toP] using hq
    have hinj := invHom_inj I
    have hPm : (toP p).map (invHom I) ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hP
    have hQm : (toP q).map (invHom I) ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hQ
    have e1 : toP ([0, 1] : Poly F) = X := by simp [toP]
    have e2 : toP ([1] : Poly F) = 1 := by simp [toP]
    rw [e1, e2, mul_one] at h
    have := congrArg Polynomial.natDegree h
    rw [Polynomial.natDegree_mul X_ne_zero (mul_ne_zero hQ hQm), Polynomial.natDegree_mul hQ hQm,
      Polynomial.natDegree_mul hP hPm, Polynomial.natDegree_map_eq_of_injective hinj,
      Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.natDegree_X] at this
    omega

end poly

end OMA.S_mo_126036

open OMA.S_mo_126036 in
/-- Additive and multiplicative Hilbert 90 via Poincare-series coboundaries, nonabelian devissage by twisting, saturation of the coroot lattice extended by unit vectors, and a degree-parity argument for the norm-1 torus. -/
theorem OMA.solution : type_of% @OMA.S_mo_126036.main := by
  refine ⟨?_, ⟨?_, ?_⟩, fun r m Ψ => part3 r m Ψ, fun F _ _ I => part4 I⟩
  · intro Γ L _ _ gΓ F hθ
    have hadd := addH90 F hθ
    exact ⟨hadd, fun N E Q AN AE AQ ses hN hQ => devissage AN AE AQ ses hN hQ,
      fun U AU h => unip F hadd AU h⟩
  · intro Γ L _ _ gΓ F c hc hθ
    exact mulH90 F c hc hθ
  · intro D hT hK
    refine ⟨fun x => D.exactX x (hT _), fun x => ?_⟩
    obtain ⟨y, rfl⟩ := D.exactX x (hT _)
    rw [D.comm, hK (D.restG y), D.piK_base]
