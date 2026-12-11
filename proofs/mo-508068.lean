import OMAStatements.S_mo_508068
import Mathlib

open OMA.S_mo_508068 Polynomial Matrix Finset

namespace Mo508068Aux

lemma prod_ite_one_zero {K : Type*} [CommRing K] {ι : Type*} [Fintype ι]
    (p : ι → Prop) [DecidablePred p] :
    (∏ t, if p t then (1 : K) else 0) = if ∀ t, p t then 1 else 0 := by
  by_cases h : ∀ t, p t
  · simp [h]
  · rw [not_forall] at h
    obtain ⟨t, ht⟩ := h
    have hnot : ¬ ∀ t, p t := fun hall => ht (hall t)
    rw [if_neg hnot]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)

/-- The polynomial matrix for the line `1 + X • A`. -/
noncomputable def linePoly {K : Type*} [CommRing K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) (Polynomial K) :=
  fun i j => Polynomial.C ((1 : Matrix (Fin n) (Fin n) K) i j) + Polynomial.X * Polynomial.C (A i j)

lemma eval_linePoly {K : Type*} [CommRing K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (s : K) (i j : Fin n) :
    Polynomial.eval s (linePoly A i j) = (1 + s • A) i j := by
  simp only [linePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

lemma eval_tensorPow_linePoly {K : Type*} [CommRing K] {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (s : K) (I J : Fin r → Fin n) :
    Polynomial.eval s (tensorPow r (linePoly A) I J) = tensorPow r (1 + s • A) I J := by
  simp [tensorPow, Polynomial.eval_prod, eval_linePoly]

lemma eval_det_linePoly {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (s : K) :
    Polynomial.eval s (linePoly A).det = (1 + s • A).det := by
  have h := (Polynomial.evalRingHom s).map_det (linePoly A)
  rw [show Polynomial.eval s (linePoly A).det =
      ((Polynomial.evalRingHom s).mapMatrix (linePoly A)).det from h]
  congr 1
  ext i j
  simp [eval_linePoly]

lemma comm_of_comm_units {K : Type*} [Field K] [Infinite K] {n r : ℕ}
    {φ : Matrix (Fin r → Fin n) (Fin r → Fin n) K}
    (hφ : ∀ g : (Matrix (Fin n) (Fin n) K)ˣ,
      tensorPow r (g : Matrix (Fin n) (Fin n) K) * φ =
        φ * tensorPow r (g : Matrix (Fin n) (Fin n) K))
    (B : Matrix (Fin n) (Fin n) K) :
    tensorPow r B * φ = φ * tensorPow r B := by
  have hline : ∀ (A : Matrix (Fin n) (Fin n) K) (t : K),
      tensorPow r (1 + t • A) * φ = φ * tensorPow r (1 + t • A) := by
    intro A t
    ext I J
    have hP : ∀ s : K,
        Polynomial.eval s ((tensorPow r (linePoly A) * φ.map Polynomial.C) I J) =
          ((tensorPow r (1 + s • A) * φ : Matrix (Fin r → Fin n) (Fin r → Fin n) K)) I J := by
      intro s
      simp [Matrix.mul_apply, Polynomial.eval_finsetSum, eval_tensorPow_linePoly]
    have hQ : ∀ s : K,
        Polynomial.eval s ((φ.map Polynomial.C * tensorPow r (linePoly A)) I J) =
          ((φ * tensorPow r (1 + s • A) : Matrix (Fin r → Fin n) (Fin r → Fin n) K)) I J := by
      intro s
      simp [Matrix.mul_apply, Polynomial.eval_finsetSum, eval_tensorPow_linePoly]
    have hDne : (linePoly A).det ≠ 0 := by
      intro h0
      have hzero := eval_det_linePoly A (0 : K)
      rw [h0] at hzero
      simp at hzero
    have hinf : Set.Infinite {s : K |
        Polynomial.eval s ((tensorPow r (linePoly A) * φ.map Polynomial.C) I J) =
          Polynomial.eval s ((φ.map Polynomial.C * tensorPow r (linePoly A)) I J)} := by
      apply Set.Infinite.mono _ (Polynomial.finite_setOfPred_isRoot hDne).infinite_compl
      intro s hs
      have hdet : (1 + s • A).det ≠ 0 := by
        rw [← eval_det_linePoly A s]
        exact hs
      have hunit : IsUnit (1 + s • A) :=
        (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
      obtain ⟨g, hg⟩ := hunit
      have hcomm := hφ g
      rw [hg] at hcomm
      simp only [Set.mem_ofPred_eq, hP s, hQ s]
      exact congr_arg (fun M => M I J) hcomm
    have hpq := Polynomial.eq_of_infinite_eval_eq _ _ hinf
    have heval := congr_arg (Polynomial.eval t) hpq
    rwa [hP t, hQ t] at heval
  simpa using hline (B - 1) 1

/-- The matrix of a function on the standard basis. -/
def funMat (K : Type*) [CommRing K] {n : ℕ} (f : Fin n → Fin n) :
    Matrix (Fin n) (Fin n) K :=
  fun a b => if a = f b then 1 else 0

/-- A diagonal idempotent cut out by a predicate. -/
def diagMat (K : Type*) [CommRing K] {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    Matrix (Fin n) (Fin n) K :=
  fun a b => if a = b ∧ p a then 1 else 0

lemma tensorPow_funMat {K : Type*} [CommRing K] {n r : ℕ} (f : Fin n → Fin n)
    (I J : Fin r → Fin n) :
    tensorPow r (funMat K f) I J = if I = f ∘ J then 1 else 0 := by
  show (∏ t, if I t = f (J t) then (1 : K) else 0) = _
  rw [prod_ite_one_zero]
  by_cases h : I = f ∘ J
  · rw [h]
    simp
  · rw [if_neg h, if_neg]
    intro hall
    apply h
    funext t
    exact hall t

lemma tensorPow_diagMat {K : Type*} [CommRing K] {n r : ℕ} (p : Fin n → Prop)
    [DecidablePred p] (I J : Fin r → Fin n) :
    tensorPow r (diagMat K p) I J = if I = J ∧ ∀ t, p (I t) then 1 else 0 := by
  show (∏ t, if I t = J t ∧ p (I t) then (1 : K) else 0) = _
  rw [prod_ite_one_zero]
  by_cases h : I = J ∧ ∀ t, p (I t)
  · rw [if_pos h, if_pos]
    intro t
    exact ⟨by rw [h.1], h.2 t⟩
  · rw [if_neg h, if_neg]
    intro hall
    apply h
    refine ⟨funext fun t => (hall t).1, fun t => (hall t).2⟩

lemma diag_entry {K : Type*} [CommRing K] {n r : ℕ}
    {φ : Matrix (Fin r → Fin n) (Fin r → Fin n) K} (p : Fin n → Prop) [DecidablePred p]
    (h : tensorPow r (diagMat K p) * φ = φ * tensorPow r (diagMat K p))
    (I J : Fin r → Fin n) :
    (if ∀ t, p (I t) then φ I J else 0) = if ∀ t, p (J t) then φ I J else 0 := by
  have hentry := congr_arg (fun M : Matrix (Fin r → Fin n) (Fin r → Fin n) K => M I J) h
  simpa [Matrix.mul_apply, tensorPow_diagMat, ite_and] using hentry

lemma fun_entry {K : Type*} [CommRing K] {n r : ℕ}
    {φ : Matrix (Fin r → Fin n) (Fin r → Fin n) K} (f : Fin n → Fin n)
    (h : tensorPow r (funMat K f) * φ = φ * tensorPow r (funMat K f))
    (I J : Fin r → Fin n) :
    φ I (f ∘ J) = ∑ L, if I = f ∘ L then φ L J else 0 := by
  have hentry := congr_arg (fun M : Matrix (Fin r → Fin n) (Fin r → Fin n) K => M I J) h
  simpa [Matrix.mul_apply, tensorPow_funMat] using hentry.symm

lemma support_of_comm {K : Type*} [CommRing K] {n r : ℕ}
    {φ : Matrix (Fin r → Fin n) (Fin r → Fin n) K}
    (hcomm : ∀ B : Matrix (Fin n) (Fin n) K, tensorPow r B * φ = φ * tensorPow r B)
    {E : Fin r → Fin n} (hE : Function.Injective E) {L : Fin r → Fin n}
    (hne : φ L E ≠ 0) :
    ∃ σ : Equiv.Perm (Fin r), L = E ∘ ⇑σ⁻¹ := by
  classical
  have hdiag : ∀ (p : Fin n → Prop) [DecidablePred p],
      (∀ t, p (L t)) ↔ ∀ t, p (E t) := by
    intro p _
    have h := diag_entry p (hcomm (diagMat K p)) L E
    constructor
    · intro hh
      by_contra hc
      simp [hh, hc] at h
      exact hne h
    · intro hh
      by_contra hc
      simp [hh, hc] at h
      exact hne h.symm
  have hsub1 : ∀ t, ∃ s, E s = L t :=
    (hdiag (fun a => ∃ s, E s = a)).mpr (fun t => ⟨t, rfl⟩)
  have hsub2 : ∀ t, ∃ s, L s = E t :=
    (hdiag (fun a => ∃ s, L s = a)).mp (fun t => ⟨t, rfl⟩)
  choose τ0 hτ using hsub1
  have hsurj : Function.Surjective τ0 := by
    intro s
    obtain ⟨t, ht⟩ := hsub2 s
    exact ⟨t, hE (by rw [hτ t, ht])⟩
  refine ⟨(Equiv.ofBijective τ0 hsurj.bijective_of_finite)⁻¹, ?_⟩
  funext t
  simp [← hτ t]

lemma injective_perm_index {n r : ℕ} {E : Fin r → Fin n} (hE : Function.Injective E) :
    Function.Injective (fun σ : Equiv.Perm (Fin r) => E ∘ ⇑σ⁻¹) := by
  intro σ τ h
  have h' : σ⁻¹ = τ⁻¹ := Equiv.ext (fun t => hE (congr_fun h t))
  exact inv_injective h'

lemma eq_sum_perm_of_comm {K : Type*} [CommRing K] {n r : ℕ}
    {φ : Matrix (Fin r → Fin n) (Fin r → Fin n) K}
    (hcomm : ∀ B : Matrix (Fin n) (Fin n) K, tensorPow r B * φ = φ * tensorPow r B)
    {E : Fin r → Fin n} (hE : Function.Injective E) :
    φ = ∑ σ : Equiv.Perm (Fin r), φ (E ∘ ⇑σ⁻¹) E • permOp K n r σ := by
  ext I J
  obtain ⟨f, hf⟩ : ∃ f : Fin n → Fin n, f ∘ E = J :=
    ⟨Function.extend E J id, Function.extend_comp hE J id⟩
  have hfun := fun_entry f (hcomm (funMat K f)) I E
  rw [hf] at hfun
  have hsum : (∑ L, if I = f ∘ L then φ L E else 0) =
      ∑ σ : Equiv.Perm (Fin r), if I = J ∘ ⇑σ⁻¹ then φ (E ∘ ⇑σ⁻¹) E else 0 := by
    calc (∑ L, if I = f ∘ L then φ L E else 0)
        = ∑ L ∈ Finset.univ.image (fun σ : Equiv.Perm (Fin r) => E ∘ ⇑σ⁻¹),
            if I = f ∘ L then φ L E else 0 := by
          refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
          intro L _ hL
          by_cases hc : I = f ∘ L
          · rw [if_pos hc]
            by_contra hne
            apply hL
            obtain ⟨σ, hσ⟩ := support_of_comm hcomm hE hne
            rw [hσ]
            simp
          · rw [if_neg hc]
      _ = ∑ σ : Equiv.Perm (Fin r),
            if I = f ∘ (E ∘ ⇑σ⁻¹) then φ (E ∘ ⇑σ⁻¹) E else 0 :=
          Finset.sum_image (fun σ _ τ _ h => injective_perm_index hE h)
      _ = ∑ σ : Equiv.Perm (Fin r), if I = J ∘ ⇑σ⁻¹ then φ (E ∘ ⇑σ⁻¹) E else 0 := by
          apply Finset.sum_congr rfl
          intro σ _
          have hcomp : f ∘ (E ∘ ⇑σ⁻¹) = J ∘ ⇑σ⁻¹ := by
            rw [← Function.comp_assoc, hf]
          rw [hcomp]
  rw [hfun, hsum]
  simp [Matrix.sum_apply, permOp]

lemma permOp_apply {K : Type*} [CommRing K] {n r : ℕ} (σ : Equiv.Perm (Fin r))
    (I J : Fin r → Fin n) :
    permOp K n r σ I J = if I = J ∘ ⇑σ⁻¹ then 1 else 0 := rfl

lemma permOp_comm {K : Type*} [CommRing K] {n r : ℕ} (g : Matrix (Fin n) (Fin n) K)
    (σ : Equiv.Perm (Fin r)) :
    tensorPow r g * permOp K n r σ = permOp K n r σ * tensorPow r g := by
  ext I J
  have hL : ((tensorPow r g * permOp K n r σ :
        Matrix (Fin r → Fin n) (Fin r → Fin n) K)) I J =
      ∏ t, g (I t) (J (σ⁻¹ t)) := by
    simp [Matrix.mul_apply, permOp, tensorPow]
  have hR : ((permOp K n r σ * tensorPow r g :
        Matrix (Fin r → Fin n) (Fin r → Fin n) K)) I J =
      ∏ t, g (I (σ t)) (J t) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (I ∘ ⇑σ)]
    · have hcomp : (I ∘ ⇑σ) ∘ ⇑σ⁻¹ = I := by
        funext t
        simp
      rw [permOp_apply, if_pos hcomp.symm]
      simp [tensorPow]
    · intro L _ hLne
      by_cases hc : I = L ∘ ⇑σ⁻¹
      · exfalso
        apply hLne
        funext t
        have ht := congr_fun hc (σ t)
        simpa using ht.symm
      · rw [permOp_apply, if_neg hc, zero_mul]
    · simp
  rw [hL, hR]
  have hreindex := Equiv.prod_comp σ (fun t => g (I t) (J (σ⁻¹ t)))
  simpa using hreindex.symm

lemma sum_perm_comm {K : Type*} [CommRing K] {n r : ℕ} (g : Matrix (Fin n) (Fin n) K)
    (c : Equiv.Perm (Fin r) → K) :
    tensorPow r g * (∑ σ, c σ • permOp K n r σ) =
      (∑ σ, c σ • permOp K n r σ) * tensorPow r g := by
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Matrix.mul_smul, Matrix.smul_mul, permOp_comm]

lemma coeff_eq_zero {K : Type*} [CommRing K] {n r : ℕ} {E : Fin r → Fin n}
    (hE : Function.Injective E) {c : Equiv.Perm (Fin r) → K}
    (h : ∑ σ, c σ • permOp K n r σ = 0) (σ0 : Equiv.Perm (Fin r)) :
    c σ0 = 0 := by
  have hentry := congr_arg
    (fun M : Matrix (Fin r → Fin n) (Fin r → Fin n) K => M (E ∘ ⇑σ0⁻¹) E) h
  have hsum : (∑ σ : Equiv.Perm (Fin r), if E ∘ ⇑σ0⁻¹ = E ∘ ⇑σ⁻¹ then c σ else 0) = 0 := by
    simpa [Matrix.sum_apply, permOp_apply] using hentry
  have hsingle : (∑ σ : Equiv.Perm (Fin r), if E ∘ ⇑σ0⁻¹ = E ∘ ⇑σ⁻¹ then c σ else 0) = c σ0 := by
    rw [Finset.sum_eq_single σ0]
    · simp
    · intro σ _ hne
      rw [if_neg]
      intro hc
      exact hne (injective_perm_index hE hc).symm
    · simp
  rw [hsingle] at hsum
  exact hsum

end Mo508068Aux

open Mo508068Aux

theorem OMA.solution : type_of% @OMA.S_mo_508068.main := by
  intro K _ _ n r hr
  have hE : Function.Injective (Fin.castLE hr) := Fin.castLE_injective hr
  constructor
  · intro φ
    constructor
    · intro hφ
      exact ⟨fun σ => φ (Fin.castLE hr ∘ ⇑σ⁻¹) (Fin.castLE hr),
        eq_sum_perm_of_comm (fun B => comm_of_comm_units hφ B) hE⟩
    · rintro ⟨c, rfl⟩
      intro g
      exact sum_perm_comm (g : Matrix (Fin n) (Fin n) K) c
  · intro c hc σ
    exact coeff_eq_zero hE hc σ
