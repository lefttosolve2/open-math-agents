import OMAStatements.S_mo_160470
import Mathlib

namespace OMA.Mo160470Proof

open OMA.S_mo_160470 MvPolynomial Matrix

universe u

section SL2ProdScheme

/-- Determinant-minus-one relation for the `s`-th `SL₂` factor inside the 8-variable polynomial
ring `k[a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂]`. -/
noncomputable def sl2Rel (k : Type u) [CommRing k] (s : Bool) : MvPolynomial (Bool × Fin 4) k :=
  X (s, 0) * X (s, 3) - X (s, 1) * X (s, 2) - 1

/-- Defining ideal `(a₁ d₁ - b₁ c₁ - 1, a₂ d₂ - b₂ c₂ - 1)` of `SL₂ × SL₂`. -/
noncomputable def sl2Ideal (k : Type u) [CommRing k] : Ideal (MvPolynomial (Bool × Fin 4) k) :=
  Ideal.span {sl2Rel k false, sl2Rel k true}

lemma sl2Rel_mem (k : Type u) [CommRing k] (s : Bool) : sl2Rel k s ∈ sl2Ideal k := by
  cases s
  · exact Ideal.subset_span (Or.inl rfl)
  · exact Ideal.subset_span (Or.inr rfl)

/-- Coordinate `k`-algebra `k[SL₂ × SL₂]`. -/
abbrev SL2ProdCoord (k : Type u) [CommRing k] : Type u :=
  MvPolynomial (Bool × Fin 4) k ⧸ sl2Ideal k

/-- Canonical quotient map `k[X] →ₐ[k] k[SL₂ × SL₂]`. -/
noncomputable def sl2Mk (k : Type u) [CommRing k] :
    MvPolynomial (Bool × Fin 4) k →ₐ[k] SL2ProdCoord k :=
  Ideal.Quotient.mkₐ k (sl2Ideal k)

lemma sl2Mk_rel (k : Type u) [CommRing k] (s : Bool) : sl2Mk k (sl2Rel k s) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (sl2Rel_mem k s)

/-- Extract the `s`-th `2 × 2` matrix from a point `k[SL₂ × SL₂] →ₐ[k] R`. -/
noncomputable def homToMat {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    (x : SL2ProdCoord k →ₐ[k] R) (s : Bool) : Matrix (Fin 2) (Fin 2) R :=
  !![x (sl2Mk k (X (s, 0))), x (sl2Mk k (X (s, 1)));
     x (sl2Mk k (X (s, 2))), x (sl2Mk k (X (s, 3)))]

lemma homToMat_det {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    (x : SL2ProdCoord k →ₐ[k] R) (s : Bool) : (homToMat x s).det = 1 := by
  have hzero : x (sl2Mk k (sl2Rel k s)) = 0 := by rw [sl2Mk_rel, map_zero]
  simp only [sl2Rel, map_sub, map_mul, map_one] at hzero
  rw [homToMat, det_fin_two_of]
  exact sub_eq_zero.mp hzero

/-- Extract the `s`-th `SL₂(R)` factor from a point `k[SL₂ × SL₂] →ₐ[k] R`. -/
noncomputable def homToSL {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    (x : SL2ProdCoord k →ₐ[k] R) (s : Bool) : SpecialLinearGroup (Fin 2) R :=
  ⟨homToMat x s, homToMat_det x s⟩

/-- Variable assignment for a pair `(M₁, M₂) ∈ SL₂(R) × SL₂(R)`. -/
def pairVar {R : Type u} [CommRing R]
    (p : SpecialLinearGroup (Fin 2) R × SpecialLinearGroup (Fin 2) R) (v : Bool × Fin 4) : R :=
  let m : Matrix (Fin 2) (Fin 2) R := cond v.1 p.2.1 p.1.1
  if v.2 = 0 then m 0 0
  else if v.2 = 1 then m 0 1
  else if v.2 = 2 then m 1 0
  else m 1 1

/-- Construct a `k`-algebra hom `k[SL₂ × SL₂] →ₐ[k] R` from `(M₁, M₂) ∈ SL₂(R) × SL₂(R)`. -/
noncomputable def pairToHom {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    (p : SpecialLinearGroup (Fin 2) R × SpecialLinearGroup (Fin 2) R) :
    SL2ProdCoord k →ₐ[k] R :=
  Ideal.Quotient.liftₐ (sl2Ideal k) (aeval (pairVar p)) (by
    intro a ha
    have hle : sl2Ideal k ≤ RingHom.ker (aeval (pairVar p)).toRingHom := by
      refine Ideal.span_le.mpr ?_
      rintro _ (rfl | rfl)
      · have hd := p.1.2
        rw [det_fin_two] at hd
        change aeval (pairVar p) (sl2Rel k false) = 0
        simp [sl2Rel, pairVar, hd]
      · have hd := p.2.2
        rw [det_fin_two] at hd
        change aeval (pairVar p) (sl2Rel k true) = 0
        simp [sl2Rel, pairVar, hd]
    exact hle ha)

lemma pairToHom_mk_X {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    (p : SpecialLinearGroup (Fin 2) R × SpecialLinearGroup (Fin 2) R) (v : Bool × Fin 4) :
    pairToHom (k := k) p (sl2Mk k (X v)) = pairVar p v := by
  change aeval (pairVar p) (X v) = pairVar p v
  exact aeval_X (pairVar p) v

/-- Functorial equivalence `(k[SL₂ × SL₂] →ₐ[k] R) ≃ SL₂(R) × SL₂(R)`. -/
noncomputable def sl2ProdPtsEquiv (k R : Type u) [CommRing k] [CommRing R] [Algebra k R] :
    (SL2ProdCoord k →ₐ[k] R) ≃
      (SpecialLinearGroup (Fin 2) R × SpecialLinearGroup (Fin 2) R) where
  toFun x := (homToSL x false, homToSL x true)
  invFun p := pairToHom p
  left_inv x := by
    apply AlgHom.ext
    intro q
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    change (pairToHom (homToSL x false, homToSL x true)).comp (sl2Mk k) f = x.comp (sl2Mk k) f
    refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun v => ?_) f
    change pairToHom (homToSL x false, homToSL x true) (sl2Mk k (X v)) = x (sl2Mk k (X v))
    rw [pairToHom_mk_X]
    rcases v with ⟨_ | _, i⟩ <;> fin_cases i <;> simp [pairVar, homToSL, homToMat]
  right_inv p := by
    rcases p with ⟨m₁, m₂⟩
    apply Prod.ext <;> apply Subtype.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [homToSL, homToMat, pairToHom_mk_X, pairVar]

lemma map_sl2_pair {k R S : Type u} [CommRing k] [CommRing R] [Algebra k R]
    [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (x : SL2ProdCoord k →ₐ[k] R) :
    sl2ProdPtsEquiv k S (f.comp x) =
      (SpecialLinearGroup.map f.toRingHom (sl2ProdPtsEquiv k R x).1,
       SpecialLinearGroup.map f.toRingHom (sl2ProdPtsEquiv k R x).2) := by
  apply Prod.ext <;> apply Subtype.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl

/-- The affine algebraic group scheme `G = SL₂ × SL₂` over a field `k`. -/
noncomputable def sl2Prod (k : Type u) [Field k] : AffineGroupScheme.{u} k where
  Coord := SL2ProdCoord k
  commRing := inferInstance
  algebra := inferInstance
  ptsGroup := fun R _ _ => (sl2ProdPtsEquiv k R).group
  map_mul' := fun {R S} _ _ _ _ f x y => by
    apply (sl2ProdPtsEquiv k S).injective
    have hmulR : sl2ProdPtsEquiv k R ((sl2ProdPtsEquiv k R).symm
        (sl2ProdPtsEquiv k R x * sl2ProdPtsEquiv k R y)) =
        sl2ProdPtsEquiv k R x * sl2ProdPtsEquiv k R y :=
      (sl2ProdPtsEquiv k R).apply_symm_apply _
    change sl2ProdPtsEquiv k S (f.comp ((sl2ProdPtsEquiv k R).symm
        (sl2ProdPtsEquiv k R x * sl2ProdPtsEquiv k R y))) =
      sl2ProdPtsEquiv k S ((sl2ProdPtsEquiv k S).symm
        (sl2ProdPtsEquiv k S (f.comp x) * sl2ProdPtsEquiv k S (f.comp y)))
    rw [map_sl2_pair, hmulR, (sl2ProdPtsEquiv k S).apply_symm_apply, map_sl2_pair, map_sl2_pair]
    simp [Prod.mul_def, map_mul]

/-- Group isomorphism `Points (sl2Prod k) R ≃* SL₂(R) × SL₂(R)`. -/
noncomputable def ptsToPair {k R : Type u} [Field k] [CommRing R] [Algebra k R] :
    Points (sl2Prod k) R ≃*
      (SpecialLinearGroup (Fin 2) R × SpecialLinearGroup (Fin 2) R) where
  toFun x := sl2ProdPtsEquiv k R x.hom
  invFun p := ⟨(sl2ProdPtsEquiv k R).symm p⟩
  left_inv x := congrArg Points.mk ((sl2ProdPtsEquiv k R).symm_apply_apply x.hom)
  right_inv p := (sl2ProdPtsEquiv k R).apply_symm_apply p
  map_mul' _ _ := (sl2ProdPtsEquiv k R).apply_symm_apply _

lemma ptsToPair_map {k R S : Type u} [Field k] [CommRing R] [Algebra k R]
    [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (x : Points (sl2Prod k) R) :
    ptsToPair (Points.map f x) =
      (SpecialLinearGroup.map f.toRingHom (ptsToPair x).1,
       SpecialLinearGroup.map f.toRingHom (ptsToPair x).2) :=
  map_sl2_pair f x.hom

/-- Diagonal `2 × 2` matrix `diag(u, u⁻¹)` in `SL₂(R)`. -/
def diagSL {R : Type u} [CommRing R] (u : Rˣ) : SpecialLinearGroup (Fin 2) R :=
  ⟨!![(u : R), 0; 0, ((u⁻¹ : Rˣ) : R)], by simp [det_fin_two_of]⟩

lemma diagSL_one {R : Type u} [CommRing R] : diagSL (1 : Rˣ) = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [diagSL]

lemma diagSL_mul {R : Type u} [CommRing R] (u v : Rˣ) :
    diagSL (u * v) = diagSL u * diagSL v := by
  have h : (diagSL (u * v)).1 = (diagSL u * diagSL v).1 := by
    change (diagSL (u * v)).1 = (diagSL u).1 * (diagSL v).1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [diagSL, Matrix.mul_apply, Fin.sum_univ_two, _root_.mul_inv_rev, mul_comm]
  exact Subtype.ext h

lemma isDiag_iff {R : Type u} [CommRing R] (m : SpecialLinearGroup (Fin 2) R) :
    (m.1 0 1 = 0 ∧ m.1 1 0 = 0) ↔ ∃ u : Rˣ, m = diagSL u := by
  constructor
  · rintro ⟨h01, h10⟩
    have hd := m.2
    rw [det_fin_two, h01, h10, mul_zero, sub_zero] at hd
    refine ⟨⟨m.1 0 0, m.1 1 1, hd, mul_comm (m.1 0 0) (m.1 1 1) ▸ hd⟩, ?_⟩
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [diagSL, h01, h10]
  · rintro ⟨u, rfl⟩; simp [diagSL]

/-- Generators of the ideal cutting out the diagonal torus `T ⊆ SL₂ × SL₂`. -/
noncomputable def torusGens (k : Type u) [Field k] : Set (sl2Prod k).Coord :=
  {sl2Mk k (X (false, 1)), sl2Mk k (X (false, 2)), sl2Mk k (X (true, 1)), sl2Mk k (X (true, 2))}

lemma mem_torus_iff {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    (x : Points (sl2Prod k) R) :
    Ideal.span (torusGens k) ≤ RingHom.ker x.hom.toRingHom ↔
      (ptsToPair x).1.1 0 1 = 0 ∧ (ptsToPair x).1.1 1 0 = 0 ∧
      (ptsToPair x).2.1 0 1 = 0 ∧ (ptsToPair x).2.1 1 0 = 0 := by
  rw [Ideal.span_le]
  constructor
  · intro h
    exact ⟨h (Or.inl rfl), h (Or.inr (Or.inl rfl)),
      h (Or.inr (Or.inr (Or.inl rfl))), h (Or.inr (Or.inr (Or.inr rfl)))⟩
  · rintro ⟨h1, h2, h3, h4⟩ a (rfl | rfl | rfl | rfl)
    · exact h1
    · exact h2
    · exact h3
    · exact h4

/-- The diagonal split torus `T = T₀ × T₀ ≅ 𝔾_m²` inside `G = SL₂ × SL₂`. -/
noncomputable def diagTorus (k : Type u) [Field k] : ClosedSubgroup (sl2Prod k) where
  ideal := Ideal.span (torusGens k)
  one_mem' := fun R _ _ => by
    rw [mem_torus_iff, map_one]; simp
  mul_mem' := fun R _ _ {x y} hx hy => by
    rw [mem_torus_iff] at hx hy ⊢
    rw [map_mul]
    rcases hx with ⟨a1, a2, a3, a4⟩
    rcases hy with ⟨b1, b2, b3, b4⟩
    simp [Prod.mul_def, Matrix.mul_apply, Fin.sum_univ_two, a1, a2, a3, a4, b1, b2, b3, b4]
  inv_mem' := fun R _ _ {x} hx => by
    rw [mem_torus_iff] at hx ⊢
    rcases (isDiag_iff (ptsToPair x).1).mp ⟨hx.1, hx.2.1⟩ with ⟨u₁, hu₁⟩
    rcases (isDiag_iff (ptsToPair x).2).mp ⟨hx.2.2.1, hx.2.2.2⟩ with ⟨u₂, hu₂⟩
    have hinv : ptsToPair x⁻¹ = (diagSL u₁⁻¹, diagSL u₂⁻¹) := by
      rw [map_inv]
      apply Prod.ext
      · change ((ptsToPair x).1)⁻¹ = diagSL u₁⁻¹
        rw [hu₁]
        exact mul_left_cancel (by rw [mul_inv_cancel, ← diagSL_mul, mul_inv_cancel, diagSL_one])
      · change ((ptsToPair x).2)⁻¹ = diagSL u₂⁻¹
        rw [hu₂]
        exact mul_left_cancel (by rw [mul_inv_cancel, ← diagSL_mul, mul_inv_cancel, diagSL_one])
    rw [hinv]; simp [diagSL]

/-- Diagonal unit coordinate of a point of `diagTorus k`. -/
noncomputable def diagTorusCoord {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    (t : (diagTorus k).subgroup R) (i : Fin 2) : Rˣ :=
  if i = 0 then
    ⟨(ptsToPair t.1).1.1 0 0, (ptsToPair t.1).1.1 1 1, by
      have ht := (mem_torus_iff t.1).mp t.2
      have hd := (ptsToPair t.1).1.2
      rwa [det_fin_two, ht.1, ht.2.1, mul_zero, sub_zero] at hd, by
      have ht := (mem_torus_iff t.1).mp t.2
      have hd := (ptsToPair t.1).1.2
      rw [det_fin_two, ht.1, ht.2.1, mul_zero, sub_zero] at hd
      rwa [mul_comm]⟩
  else
    ⟨(ptsToPair t.1).2.1 0 0, (ptsToPair t.1).2.1 1 1, by
      have ht := (mem_torus_iff t.1).mp t.2
      have hd := (ptsToPair t.1).2.2
      rwa [det_fin_two, ht.2.2.1, ht.2.2.2, mul_zero, sub_zero] at hd, by
      have ht := (mem_torus_iff t.1).mp t.2
      have hd := (ptsToPair t.1).2.2
      rw [det_fin_two, ht.2.2.1, ht.2.2.2, mul_zero, sub_zero] at hd
      rwa [mul_comm]⟩

lemma diagTorusCoord_zero {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    (t : (diagTorus k).subgroup R) :
    (diagTorusCoord t 0 : R) = (ptsToPair t.1).1.1 0 0 := rfl

lemma diagTorusCoord_one {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    (t : (diagTorus k).subgroup R) :
    (diagTorusCoord t 1 : R) = (ptsToPair t.1).2.1 0 0 := rfl

lemma diagTorus_isSplitTorus (k : Type u) [Field k] : (diagTorus k).IsSplitTorus := by
  refine ⟨2, fun R _ _ =>
    { toFun := diagTorusCoord
      invFun := fun u => ⟨ptsToPair.symm (diagSL (u 0), diagSL (u 1)), by
        change Ideal.span (torusGens k) ≤ _
        rw [mem_torus_iff, MulEquiv.apply_symm_apply]; simp [diagSL]⟩
      left_inv := fun t => by
        have ht := (mem_torus_iff t.1).mp t.2
        apply Subtype.ext; apply ptsToPair.injective
        rw [MulEquiv.apply_symm_apply]
        apply Prod.ext <;> apply Subtype.ext <;> ext i j <;>
          fin_cases i <;> fin_cases j <;>
          simp [diagSL, diagTorusCoord, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2]
      right_inv := fun u => by
        funext i; apply Units.ext
        fin_cases i
        · simp [diagTorusCoord_zero, diagSL]
        · simp [diagTorusCoord_one, diagSL]
      map_mul' := fun s t => by
        have hs := (mem_torus_iff s.1).mp s.2
        have ht := (mem_torus_iff t.1).mp t.2
        funext i; apply Units.ext
        fin_cases i
        · change (ptsToPair (s.1 * t.1)).1.1 0 0 =
            (ptsToPair s.1).1.1 0 0 * (ptsToPair t.1).1.1 0 0
          rw [map_mul]; simp [Prod.mul_def, Matrix.mul_apply, Fin.sum_univ_two, hs.1, ht.2.1]
        · change (ptsToPair (s.1 * t.1)).2.1 0 0 =
            (ptsToPair s.1).2.1 0 0 * (ptsToPair t.1).2.1 0 0
          rw [map_mul]
          simp [Prod.mul_def, Matrix.mul_apply, Fin.sum_univ_two, hs.2.2.1, ht.2.2.2] }, ?_⟩
  intro R S _ _ _ _ f t i
  fin_cases i
  · change (ptsToPair (Points.map f t.1)).1.1 0 0 = f ((ptsToPair t.1).1.1 0 0)
    rw [ptsToPair_map]; rfl
  · change (ptsToPair (Points.map f t.1)).2.1 0 0 = f ((ptsToPair t.1).2.1 0 0)
    rw [ptsToPair_map]; rfl

end SL2ProdScheme

section SmoothAndIntegral

/-- `k[SL₂ × SL₂]` is smooth (formally smooth of finite presentation) over `k`. -/
lemma sl2Prod_smooth (k : Type u) [Field k] : Algebra.Smooth k (SL2ProdCoord k) := by
  have hfp : Algebra.FinitePresentation k (SL2ProdCoord k) := by
    classical
    refine Algebra.FinitePresentation.quotient ⟨{sl2Rel k false, sl2Rel k true}, ?_⟩
    simp [sl2Ideal]
  have hfs : Algebra.FormallySmooth k (SL2ProdCoord k) := by
    let P := MvPolynomial (Bool × Fin 4) k
    let f : P →ₐ[k] SL2ProdCoord k := sl2Mk k
    have hker : RingHom.ker f.toRingHom = sl2Ideal k := Ideal.mk_ker
    let Q := P ⧸ RingHom.ker f.toRingHom ^ 2
    let qmk : P →ₐ[k] Q := Ideal.Quotient.mkₐ k (RingHom.ker f.toRingHom ^ 2)
    let liftRaw : Bool × Fin 4 → P := fun v =>
      if v.2 = 0 ∨ v.2 = 1 then X v * (1 - sl2Rel k v.1) else X v
    let liftVar : Bool × Fin 4 → Q := fun v => qmk (liftRaw v)
    have hrel : ∀ s : Bool, aeval liftVar (sl2Rel k s) = 0 := fun s => by
      have hrmem : sl2Rel k s ∈ RingHom.ker f.toRingHom := hker.symm ▸ sl2Rel_mem k s
      have hsq : sl2Rel k s ^ 2 ∈ RingHom.ker f.toRingHom ^ 2 := Ideal.pow_mem_pow hrmem 2
      have hq0 : qmk (sl2Rel k s ^ 2) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hsq
      have hfact : aeval liftVar (sl2Rel k s) = qmk (aeval liftRaw (sl2Rel k s)) :=
        AlgHom.congr_fun (MvPolynomial.algHom_ext (g := qmk.comp (aeval liftRaw))
          fun v => by simp [liftVar]) (sl2Rel k s)
      have hid : aeval liftRaw (sl2Rel k s) = -(sl2Rel k s ^ 2) := by
        have h0 : liftRaw (s, 0) = X (s, 0) * (1 - sl2Rel k s) := by simp [liftRaw]
        have h1 : liftRaw (s, 1) = X (s, 1) * (1 - sl2Rel k s) := by simp [liftRaw]
        have h2 : liftRaw (s, 2) = X (s, 2) := by simp [liftRaw]
        have h3 : liftRaw (s, 3) = X (s, 3) := by simp [liftRaw]
        calc
          aeval liftRaw (sl2Rel k s)
              = liftRaw (s, 0) * liftRaw (s, 3) - liftRaw (s, 1) * liftRaw (s, 2) - 1 := by
                simp [sl2Rel]
          _ = -(sl2Rel k s ^ 2) := by rw [h0, h1, h2, h3]; simp only [sl2Rel]; ring
      rw [hfact, hid, map_neg, hq0, neg_zero]
    let g : SL2ProdCoord k →ₐ[k] Q := Ideal.Quotient.liftₐ (sl2Ideal k) (aeval liftVar) (by
      intro p hp
      have hle : sl2Ideal k ≤ RingHom.ker (aeval liftVar).toRingHom := by
        refine Ideal.span_le.mpr ?_
        rintro _ (rfl | rfl)
        · exact hrel false
        · exact hrel true
      exact hle hp)
    refine Algebra.FormallySmooth.of_split f g ?_
    apply AlgHom.ext
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change (f.kerSquareLift.comp (g.comp f)) p = f p
    refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun v => ?_) p
    change f.kerSquareLift (g (f (X v))) = f (X v)
    have hg : g (f (X v)) = qmk (liftRaw v) := aeval_X liftVar v
    have hk : f.kerSquareLift (qmk (liftRaw v)) = f (liftRaw v) :=
      AlgHom.kerSquareLift_mk f (liftRaw v)
    rw [hg, hk]
    have hfr : f (sl2Rel k v.1) = 0 := sl2Mk_rel k v.1
    by_cases hv : v.2 = 0 ∨ v.2 = 1
    · simp [liftRaw, hv, hfr]
    · simp [liftRaw, hv]
  exact { formallySmooth := hfs, finitePresentation := hfp }

/-- Auxiliary cancellation in `D[b, c, d][X]`: `d X - (b c + 1)` is coprime to `d`. -/
lemma sl2Single_cancel (D : Type u) [CommRing D] [IsDomain D]
    (q : Polynomial (MvPolynomial (Fin 3) D))
    (h : (Polynomial.C (X (2 : Fin 3)) * Polynomial.X -
        Polynomial.C (X 0 * X 1 + 1)) ∣ Polynomial.C (X 2) * q) :
    (Polynomial.C (X (2 : Fin 3)) * Polynomial.X - Polynomial.C (X 0 * X 1 + 1)) ∣ q := by
  rcases h with ⟨s, hs⟩
  have hbc1_ne : MvPolynomial.X (R := D) (0 : Fin 2) * MvPolynomial.X 1 + 1 ≠ 0 := fun h0 => by
    simpa using congrArg (MvPolynomial.eval (0 : Fin 2 → D)) h0
  let evVar : Fin 3 → MvPolynomial (Fin 2) D := fun i =>
    if i = 0 then X 1 else if i = 1 then X 0 else 0
  let ev0 : MvPolynomial (Fin 3) D →+* MvPolynomial (Fin 2) D := (aeval evVar).toRingHom
  have hev0 : ev0 (X 0) = X 1 := by change aeval evVar (X 0) = X 1; simp [evVar]
  have hev1 : ev0 (X 1) = X 0 := by change aeval evVar (X 1) = X 0; simp [evVar]
  have hev2 : ev0 (X 2) = 0 := by change aeval evVar (X 2) = 0; simp [evVar]
  have hev_bc : ev0 (X 0 * X 1 + 1) = X 0 * X 1 + 1 := by
    rw [map_add, map_mul, map_one, hev0, hev1, mul_comm]
  have hmap := congrArg (Polynomial.map ev0) hs
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X,
    hev2, hev_bc, map_zero, zero_mul, zero_sub] at hmap
  have hs0 : Polynomial.map ev0 s = 0 :=
    (mul_eq_zero.mp hmap.symm).resolve_left
      (fun hc0 => hbc1_ne (Polynomial.C_eq_zero.mp (neg_eq_zero.mp hc0)))
  let fe2 : MvPolynomial (Fin 3) D ≃ₐ[D] Polynomial (MvPolynomial (Fin 2) D) :=
    (MvPolynomial.renameEquiv D (Equiv.swap (0 : Fin 3) 2)).trans (MvPolynomial.finSuccEquiv D 2)
  have hfe_d : fe2 (X 2) = Polynomial.X := by
    change finSuccEquiv D 2 (rename (Equiv.swap (0 : Fin 3) 2) (X 2)) = Polynomial.X
    rw [rename_X, Equiv.swap_apply_right, finSuccEquiv_X_zero]
  have hfe_ev : ∀ u : MvPolynomial (Fin 3) D, (fe2 u).eval 0 = ev0 u := fun u => by
    induction u using MvPolynomial.induction_on with
    | C a =>
      have h1 : fe2 (C a) = Polynomial.C (C a) := by
        change finSuccEquiv D 2 (rename (Equiv.swap (0 : Fin 3) 2) (C a)) = Polynomial.C (C a)
        rw [rename_C]; exact (finSuccEquiv D 2).commutes a
      have h2 : ev0 (C a) = C a := aeval_C evVar a
      rw [h1, Polynomial.eval_C, h2]
    | add u₁ u₂ h₁ h₂ => rw [map_add, Polynomial.eval_add, map_add, h₁, h₂]
    | mul_X u₁ i ih =>
      rw [map_mul, Polynomial.eval_mul, map_mul, ih]
      congr 1
      fin_cases i
      · change (finSuccEquiv D 2 (rename (Equiv.swap (0 : Fin 3) 2) (X 0))).eval 0 = ev0 (X 0)
        rw [rename_X, Equiv.swap_apply_left, hev0]
        have hs2 : (2 : Fin 3) = Fin.succ 1 := rfl
        rw [hs2, finSuccEquiv_X_succ, Polynomial.eval_C]
      · change (finSuccEquiv D 2 (rename (Equiv.swap (0 : Fin 3) 2) (X 1))).eval 0 = ev0 (X 1)
        have h10 : (1 : Fin 3) ≠ 0 := fun h => by have := congrArg Fin.val h; norm_num at this
        have h12 : (1 : Fin 3) ≠ 2 := fun h => by have := congrArg Fin.val h; norm_num at this
        have hsw : Equiv.swap (0 : Fin 3) 2 1 = Fin.succ 0 :=
          Equiv.swap_apply_of_ne_of_ne h10 h12
        rw [rename_X, hsw, finSuccEquiv_X_succ, Polynomial.eval_C, hev1]
      · change (fe2 (X 2)).eval 0 = ev0 (X 2)
        rw [hfe_d, Polynomial.eval_X, hev2]
  have hdvd_coeff : ∀ m : ℕ, (X 2 : MvPolynomial (Fin 3) D) ∣ s.coeff m := fun m => by
    have hm : ev0 (s.coeff m) = 0 := by
      have hcm := congrArg (fun p => Polynomial.coeff p m) hs0
      rwa [Polynomial.coeff_map, Polynomial.coeff_zero] at hcm
    have hroot : Polynomial.IsRoot (fe2 (s.coeff m)) 0 := by
      rw [Polynomial.IsRoot, hfe_ev, hm]
    obtain ⟨w, hw⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    rw [Polynomial.C_0, sub_zero] at hw
    refine ⟨fe2.symm w, fe2.injective ?_⟩
    rw [map_mul, hfe_d, AlgEquiv.apply_symm_apply, hw]
  choose t ht using hdvd_coeff
  let s' : Polynomial (MvPolynomial (Fin 3) D) :=
    ∑ m ∈ s.support, Polynomial.monomial m (t m)
  have hs_eq : s = Polynomial.C (X 2) * s' :=
    Polynomial.ext fun m => by
      rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq']
      split_ifs with hne
      · exact ht m
      · have h0 : s.coeff m = 0 := Polynomial.notMem_support_iff.mp hne
        rw [h0, mul_zero]
  have hd_ne : (X 2 : MvPolynomial (Fin 3) D) ≠ 0 := MvPolynomial.X_ne_zero 2
  refine ⟨s', mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hd_ne) ?_⟩
  rw [hs, hs_eq]; ring

/-- Single-factor coordinate ring `D[a, b, c, d] / (a d - b c - 1)`. -/
abbrev SL2SingleCoord (D : Type u) [CommRing D] : Type u :=
  MvPolynomial (Fin 4) D ⧸
    Ideal.span ({X 0 * X 3 - X 1 * X 2 - 1} : Set (MvPolynomial (Fin 4) D))

/-- For any integral domain `D`, `D[a, b, c, d] / (a d - b c - 1)` is an integral domain. -/
lemma sl2Single_isDomain (D : Type u) [CommRing D] [IsDomain D] :
    IsDomain (SL2SingleCoord D) := by
  let d : MvPolynomial (Fin 3) D := X 2
  have hd_ne : d ≠ 0 := MvPolynomial.X_ne_zero 2
  let rP : Polynomial (MvPolynomial (Fin 3) D) :=
    Polynomial.C d * Polynomial.X - Polynomial.C (X 0 * X 1 + 1)
  let rel : MvPolynomial (Fin 4) D := X 0 * X 3 - X 1 * X 2 - 1
  have he_rel : finSuccEquiv D 3 rel = rP := by
    simp only [rel, rP, d, map_sub, map_mul, map_one, finSuccEquiv_X_zero]
    have h1 : finSuccEquiv D 3 (X (Fin.succ 0)) = Polynomial.C (X 0) := finSuccEquiv_X_succ
    have h2 : finSuccEquiv D 3 (X (Fin.succ 1)) = Polynomial.C (X 1) := finSuccEquiv_X_succ
    have h3 : finSuccEquiv D 3 (X (Fin.succ 2)) = Polynomial.C (X 2) := finSuccEquiv_X_succ
    change Polynomial.X * finSuccEquiv D 3 (X (Fin.succ 2)) -
      finSuccEquiv D 3 (X (Fin.succ 0)) * finSuccEquiv D 3 (X (Fin.succ 1)) - 1 = rP
    rw [h1, h2, h3]; simp only [rP, d, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_1]; ring
  let toLoc : MvPolynomial (Fin 3) D →+* Localization.Away d :=
    algebraMap (MvPolynomial (Fin 3) D) (Localization.Away d)
  have hd_unit : IsUnit (toLoc d) := IsLocalization.Away.algebraMap_isUnit d
  let xVal : Localization.Away d := toLoc (X 0 * X 1 + 1) * ↑hd_unit.unit⁻¹
  let ψ : Polynomial (MvPolynomial (Fin 3) D) →+* Localization.Away d :=
    Polynomial.eval₂RingHom toLoc xVal
  have hψ_rP : ψ rP = 0 := by
    simp only [ψ, rP, map_sub, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.eval₂_X, xVal]
    rw [mul_comm (toLoc d), mul_assoc]
    have hmul : ↑hd_unit.unit⁻¹ * toLoc d = 1 := hd_unit.val_inv_mul
    rw [hmul, mul_one, sub_self]
  have hdiv : ∀ n : ℕ, ∀ q : Polynomial (MvPolynomial (Fin 3) D), q.natDegree ≤ n →
      ∃ a : MvPolynomial (Fin 3) D, rP ∣ Polynomial.C d ^ n * q - Polynomial.C a := by
    intro n
    induction n with
    | zero =>
      intro q hq
      have hq0 : q = Polynomial.C (q.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hq)
      exact ⟨q.coeff 0, by rw [pow_zero, one_mul, ← hq0, sub_self]; exact dvd_zero rP⟩
    | succ n ih =>
      intro q hq
      have hstep : ∃ q₁ : Polynomial (MvPolynomial (Fin 3) D), q₁.natDegree ≤ n ∧
          rP ∣ Polynomial.C d * q - q₁ := by
        by_cases hle : q.natDegree ≤ n
        · exact ⟨Polynomial.C d * q, (Polynomial.natDegree_C_mul_le d q).trans hle,
            by rw [sub_self]; exact dvd_zero _⟩
        · let q₁ : Polynomial (MvPolynomial (Fin 3) D) :=
            Polynomial.C d * q - rP * Polynomial.monomial n (q.coeff (n + 1))
          refine ⟨q₁, Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_,
            ⟨Polynomial.monomial n (q.coeff (n + 1)), by simp [q₁]⟩⟩
          have hrP_coeff : ∀ k : ℕ,
              (rP * Polynomial.monomial n (q.coeff (n + 1))).coeff (k + 1) =
                d * (if n = k then q.coeff (n + 1) else 0) -
                  (X 0 * X 1 + 1) * (if n = k + 1 then q.coeff (n + 1) else 0) := fun k => by
            simp only [rP, sub_mul, mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
              Polynomial.X_mul_monomial, Polynomial.coeff_monomial, Nat.add_right_cancel_iff]
          rcases m with _ | k
          · omega
          · simp only [q₁, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hrP_coeff k]
            by_cases hk : k = n
            · subst hk; simp
            · have hq0 : q.coeff (k + 1) = 0 :=
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              have hn1 : n ≠ k := by omega
              have hn2 : n ≠ k + 1 := by omega
              simp [hq0, hn1, hn2]
      rcases hstep with ⟨q₁, hq₁, hd₁⟩
      rcases ih q₁ hq₁ with ⟨a, ha⟩
      refine ⟨a, ?_⟩
      have hsplit : Polynomial.C d ^ (n + 1) * q - Polynomial.C a =
          Polynomial.C d ^ n * (Polynomial.C d * q - q₁) +
            (Polynomial.C d ^ n * q₁ - Polynomial.C a) := by ring
      rw [hsplit]
      exact dvd_add (dvd_mul_of_dvd_right hd₁ _) ha
  have hker_ψ : ∀ p : Polynomial (MvPolynomial (Fin 3) D), ψ p = 0 → rP ∣ p := fun p hp => by
    rcases hdiv p.natDegree p le_rfl with ⟨a, w, hw⟩
    have hψa : toLoc a = 0 := by
      have h1 := congrArg ψ hw
      simp only [map_sub, map_mul, map_pow, hp, mul_zero, zero_sub, hψ_rP, zero_mul,
        neg_eq_zero] at h1
      simpa [ψ] using h1
    rcases (IsLocalization.map_eq_zero_iff (Submonoid.powers d)
      (Localization.Away d) a).mp hψa with ⟨⟨_, m, rfl⟩, hma⟩
    have ha0 : a = 0 := (mul_eq_zero.mp hma).resolve_left (pow_ne_zero m hd_ne)
    rw [ha0, map_zero, sub_zero] at hw
    have hdvd_pow : ∀ j : ℕ, rP ∣ Polynomial.C d ^ j * p → rP ∣ p := fun j => by
      induction j with
      | zero => simp
      | succ j ihj =>
        intro hj
        rw [pow_succ', mul_assoc] at hj
        exact ihj (sl2Single_cancel D _ hj)
    exact hdvd_pow p.natDegree ⟨w, hw⟩
  have hdomLoc : IsDomain (Localization.Away d) :=
    IsLocalization.isDomain_localization (M := Submonoid.powers d) (by
      rintro _ ⟨m, rfl⟩
      exact Submonoid.pow_mem _ (mem_nonZeroDivisors_of_ne_zero hd_ne) m)
  let φ : MvPolynomial (Fin 4) D →+* Localization.Away d :=
    ψ.comp (finSuccEquiv D 3).toAlgHom.toRingHom
  have hker_φ : ∀ f : MvPolynomial (Fin 4) D, φ f = 0 ↔ f ∈ Ideal.span ({rel} : Set _) :=
    fun f => by
      rw [Ideal.mem_span_singleton]
      constructor
      · intro hf
        rcases hker_ψ (finSuccEquiv D 3 f) hf with ⟨w, hw⟩
        exact ⟨(finSuccEquiv D 3).symm w, (finSuccEquiv D 3).injective
          (by rw [map_mul, he_rel, AlgEquiv.apply_symm_apply, hw])⟩
      · rintro ⟨w, rfl⟩
        change ψ (finSuccEquiv D 3 (rel * w)) = 0
        rw [map_mul, map_mul, he_rel, hψ_rP, zero_mul]
  let emb : SL2SingleCoord D →+* Localization.Away d :=
    Ideal.Quotient.lift (Ideal.span {rel}) φ (fun f hf => (hker_φ f).mpr hf)
  have hemb_inj : Function.Injective emb := by
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hker_φ f).mp hq)
  have : Nontrivial (SL2SingleCoord D) :=
    ⟨⟨0, 1, fun h01 => zero_ne_one (α := Localization.Away d)
      (by simpa using congrArg emb h01)⟩⟩
  exact Function.Injective.isDomain emb hemb_inj

/-- For any field `K`, `SL2ProdCoord K = K[SL₂ × SL₂]` is an integral domain. -/
lemma sl2ProdCoord_isDomain (K : Type u) [Field K] : IsDomain (SL2ProdCoord K) := by
  have hD1 : IsDomain (SL2SingleCoord K) := sl2Single_isDomain K
  have hD2 : IsDomain (SL2SingleCoord (SL2SingleCoord K)) := sl2Single_isDomain (SL2SingleCoord K)
  let r1 : MvPolynomial (Fin 4) K := X 0 * X 3 - X 1 * X 2 - 1
  let r2 : MvPolynomial (Fin 4) (SL2SingleCoord K) := X 0 * X 3 - X 1 * X 2 - 1
  let mk1 : MvPolynomial (Fin 4) K →+* SL2SingleCoord K := Ideal.Quotient.mk _
  let mk2 : MvPolynomial (Fin 4) (SL2SingleCoord K) →+* SL2SingleCoord (SL2SingleCoord K) :=
    Ideal.Quotient.mk _
  let c12 : K →+* SL2SingleCoord (SL2SingleCoord K) :=
    (mk2.comp MvPolynomial.C).comp (mk1.comp MvPolynomial.C)
  let toVar : Bool × Fin 4 → SL2SingleCoord (SL2SingleCoord K)
    | (false, i) => mk2 (MvPolynomial.C (mk1 (X i)))
    | (true, i) => mk2 (X i)
  let toHom : MvPolynomial (Bool × Fin 4) K →+* SL2SingleCoord (SL2SingleCoord K) :=
    MvPolynomial.eval₂Hom c12 toVar
  have hto_rel : ∀ s : Bool, toHom (sl2Rel K s) = 0 := fun s => by
    cases s
    · have h0 : mk1 r1 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      let j1 : MvPolynomial (Fin 4) K →+* SL2SingleCoord (SL2SingleCoord K) :=
        (mk2.comp MvPolynomial.C).comp mk1
      calc
        toHom (sl2Rel K false)
            = j1 (X 0) * j1 (X 3) - j1 (X 1) * j1 (X 2) - 1 := by
              simp [sl2Rel, toHom, toVar, j1]
        _ = j1 r1 := by simp [r1]
        _ = 0 := by simp [j1, h0]
    · have h0 : mk2 r2 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      calc
        toHom (sl2Rel K true)
            = mk2 (X 0) * mk2 (X 3) - mk2 (X 1) * mk2 (X 2) - 1 := by
              simp [sl2Rel, toHom, toVar]
        _ = mk2 r2 := by simp [r2]
        _ = 0 := h0
  let fwd : SL2ProdCoord K →+* SL2SingleCoord (SL2SingleCoord K) :=
    Ideal.Quotient.lift (sl2Ideal K) toHom (fun p hp => by
      have hle : sl2Ideal K ≤ RingHom.ker toHom := by
        refine Ideal.span_le.mpr ?_
        rintro _ (rfl | rfl)
        · exact hto_rel false
        · exact hto_rel true
      exact hle hp)
  let bwd1Raw : MvPolynomial (Fin 4) K →+* SL2ProdCoord K :=
    eval₂Hom ((sl2Mk K).toRingHom.comp MvPolynomial.C) (fun i => sl2Mk K (X (false, i)))
  let bwd1 : SL2SingleCoord K →+* SL2ProdCoord K :=
    Ideal.Quotient.lift (Ideal.span {r1}) bwd1Raw (fun p hp => by
      have hle : Ideal.span ({r1} : Set _) ≤ RingHom.ker bwd1Raw := by
        refine Ideal.span_le.mpr ?_
        rintro _ rfl
        change bwd1Raw r1 = 0
        simpa [bwd1Raw, r1, sl2Rel] using sl2Mk_rel K false
      exact hle hp)
  let bwdRaw : MvPolynomial (Fin 4) (SL2SingleCoord K) →+* SL2ProdCoord K :=
    eval₂Hom bwd1 (fun i => sl2Mk K (X (true, i)))
  let bwd : SL2SingleCoord (SL2SingleCoord K) →+* SL2ProdCoord K :=
    Ideal.Quotient.lift (Ideal.span {r2}) bwdRaw (fun p hp => by
      have hle : Ideal.span ({r2} : Set _) ≤ RingHom.ker bwdRaw := by
        refine Ideal.span_le.mpr ?_
        rintro _ rfl
        change bwdRaw r2 = 0
        simpa [bwdRaw, r2, sl2Rel] using sl2Mk_rel K true
      exact hle hp)
  have hcomp : bwd.comp fwd = RingHom.id (SL2ProdCoord K) := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      change bwd (toHom (MvPolynomial.C a)) = sl2Mk K (MvPolynomial.C a)
      have h1 : toHom (MvPolynomial.C a) = mk2 (MvPolynomial.C (mk1 (MvPolynomial.C a))) := by
        simp [toHom, c12]
      rw [h1]
      change bwdRaw (MvPolynomial.C (mk1 (MvPolynomial.C a))) = sl2Mk K (MvPolynomial.C a)
      rw [eval₂Hom_C]
      change bwd1Raw (MvPolynomial.C a) = sl2Mk K (MvPolynomial.C a)
      simp [bwd1Raw]
    · rintro ⟨_ | _, i⟩
      · change bwd (toHom (X (false, i))) = sl2Mk K (X (false, i))
        have h1 : toHom (X (false, i)) = mk2 (MvPolynomial.C (mk1 (X i))) := by
          simp [toHom, toVar]
        rw [h1]
        change bwdRaw (MvPolynomial.C (mk1 (X i))) = sl2Mk K (X (false, i))
        rw [eval₂Hom_C]
        change bwd1Raw (X i) = sl2Mk K (X (false, i))
        simp [bwd1Raw]
      · change bwd (toHom (X (true, i))) = sl2Mk K (X (true, i))
        have h1 : toHom (X (true, i)) = mk2 (X i) := by simp [toHom, toVar]
        rw [h1]
        change bwdRaw (X i) = sl2Mk K (X (true, i))
        simp [bwdRaw]
  have hfwd_inj : Function.Injective fwd :=
    Function.LeftInverse.injective (fun x => RingHom.congr_fun hcomp x)
  have : Nontrivial (SL2ProdCoord K) :=
    ⟨⟨0, 1, fun h => zero_ne_one (α := SL2SingleCoord (SL2SingleCoord K))
      (by simpa using congrArg fwd h)⟩⟩
  exact Function.Injective.isDomain fwd hfwd_inj

/-- Canonical `K`-algebra equivalence `K ⊗[k] k[SL₂ × SL₂] ≃ₐ[K] K[SL₂ × SL₂]`. -/
noncomputable def coordBaseChangeEquiv (k K : Type u) [Field k] [Field K] [Algebra k K] :
    TensorProduct k K (SL2ProdCoord k) ≃ₐ[K] SL2ProdCoord K := by
  let mapK : MvPolynomial (Bool × Fin 4) k →ₐ[k] SL2ProdCoord K :=
    { toRingHom := (sl2Mk K).toRingHom.comp (MvPolynomial.map (algebraMap k K))
      commutes' := fun c => by
        change sl2Mk K (MvPolynomial.map (algebraMap k K) (MvPolynomial.C c)) =
          algebraMap k (SL2ProdCoord K) c
        rw [map_C, IsScalarTower.algebraMap_apply k K (SL2ProdCoord K)]
        rfl }
  let rHom : SL2ProdCoord k →ₐ[k] SL2ProdCoord K :=
    Ideal.Quotient.liftₐ (sl2Ideal k) mapK (fun p hp => by
      have hle : sl2Ideal k ≤ RingHom.ker mapK.toRingHom := by
        refine Ideal.span_le.mpr ?_
        rintro _ (rfl | rfl)
        · change sl2Mk K (MvPolynomial.map (algebraMap k K) (sl2Rel k false)) = 0
          have hm : MvPolynomial.map (algebraMap k K) (sl2Rel k false) = sl2Rel K false := by
            simp [sl2Rel]
          rw [hm]; exact sl2Mk_rel K false
        · change sl2Mk K (MvPolynomial.map (algebraMap k K) (sl2Rel k true)) = 0
          have hm : MvPolynomial.map (algebraMap k K) (sl2Rel k true) = sl2Rel K true := by
            simp [sl2Rel]
          rw [hm]; exact sl2Mk_rel K true
      exact hle hp)
  let fwd : TensorProduct k K (SL2ProdCoord k) →ₐ[K] SL2ProdCoord K :=
    Algebra.TensorProduct.lift (Algebra.ofId K (SL2ProdCoord K)) rHom
      (fun _ _ => Commute.all _ _)
  let bwdP : MvPolynomial (Bool × Fin 4) K →ₐ[K] TensorProduct k K (SL2ProdCoord k) :=
    MvPolynomial.aeval (fun v => (1 : K) ⊗ₜ[k] sl2Mk k (X v))
  let bwd : SL2ProdCoord K →ₐ[K] TensorProduct k K (SL2ProdCoord k) :=
    Ideal.Quotient.liftₐ (sl2Ideal K) bwdP (fun p hp => by
      have hle : sl2Ideal K ≤ RingHom.ker bwdP.toRingHom := by
        refine Ideal.span_le.mpr ?_
        rintro _ (rfl | rfl)
        · change bwdP (sl2Rel K false) = 0
          have hb : bwdP (sl2Rel K false) = (1 : K) ⊗ₜ[k] sl2Mk k (sl2Rel k false) := by
            change bwdP (X (false, 0) * X (false, 3) - X (false, 1) * X (false, 2) - 1) =
              (1 : K) ⊗ₜ[k] (sl2Mk k (X (false, 0)) * sl2Mk k (X (false, 3)) -
                sl2Mk k (X (false, 1)) * sl2Mk k (X (false, 2)) - 1)
            rw [map_sub, map_sub, map_mul, map_mul, show bwdP 1 = 1 from bwdP.toRingHom.map_one]
            simp only [bwdP, aeval_X, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
            rw [Algebra.TensorProduct.one_def, ← TensorProduct.tmul_sub, ← TensorProduct.tmul_sub]
          rw [hb, sl2Mk_rel, TensorProduct.tmul_zero]
        · change bwdP (sl2Rel K true) = 0
          have hb : bwdP (sl2Rel K true) = (1 : K) ⊗ₜ[k] sl2Mk k (sl2Rel k true) := by
            change bwdP (X (true, 0) * X (true, 3) - X (true, 1) * X (true, 2) - 1) =
              (1 : K) ⊗ₜ[k] (sl2Mk k (X (true, 0)) * sl2Mk k (X (true, 3)) -
                sl2Mk k (X (true, 1)) * sl2Mk k (X (true, 2)) - 1)
            rw [map_sub, map_sub, map_mul, map_mul, show bwdP 1 = 1 from bwdP.toRingHom.map_one]
            simp only [bwdP, aeval_X, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
            rw [Algebra.TensorProduct.one_def, ← TensorProduct.tmul_sub, ← TensorProduct.tmul_sub]
          rw [hb, sl2Mk_rel, TensorProduct.tmul_zero]
      exact hle hp)
  exact AlgEquiv.ofAlgHom fwd bwd
    (by
      apply AlgHom.ext; intro q; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      change (fwd.comp (bwd.comp (sl2Mk K))) p = sl2Mk K p
      refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun v => ?_) p
      change fwd (bwd (sl2Mk K (X v))) = sl2Mk K (X v)
      have h1 : bwd (sl2Mk K (X v)) = (1 : K) ⊗ₜ[k] sl2Mk k (X v) := aeval_X _ v
      rw [h1]
      simp [fwd, rHom, mapK, sl2Mk])
    (by
      apply Algebra.TensorProduct.ext
      · apply AlgHom.ext; intro c
        change bwd (fwd (c ⊗ₜ[k] 1)) = c ⊗ₜ[k] 1
        simp [fwd, bwd, Algebra.TensorProduct.algebraMap_apply]
      · apply AlgHom.ext; intro q; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
        change (((bwd.comp fwd).restrictScalars k).comp
            (Algebra.TensorProduct.includeRight.comp (sl2Mk k))) p =
          (Algebra.TensorProduct.includeRight.comp (sl2Mk k)) p
        refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun v => ?_) p
        change bwd (fwd ((1 : K) ⊗ₜ[k] sl2Mk k (X v))) = (1 : K) ⊗ₜ[k] sl2Mk k (X v)
        have h1 : fwd ((1 : K) ⊗ₜ[k] sl2Mk k (X v)) = sl2Mk K (X v) := by
          simp [fwd, rHom, mapK, sl2Mk]
        rw [h1]
        exact aeval_X _ v)

lemma sl2Prod_geomIntegral (k : Type u) [Field k] (K : Type u) [Field K] [Algebra k K] :
    IsDomain (TensorProduct k K (sl2Prod k).Coord) := by
  have : IsDomain (SL2ProdCoord K) := sl2ProdCoord_isDomain K
  let f : TensorProduct k K (sl2Prod k).Coord →+* SL2ProdCoord K :=
    (coordBaseChangeEquiv k K).toAlgHom.toRingHom
  have hnt : Nontrivial (TensorProduct k K (sl2Prod k).Coord) :=
    ⟨⟨0, 1, fun h => zero_ne_one (α := SL2ProdCoord K) (by simpa using congrArg f h)⟩⟩
  exact Function.Injective.isDomain f (coordBaseChangeEquiv k K).injective

end SmoothAndIntegral

section UnipotentRadical

/-- Upper-triangular elementary matrix `E₁₂(a)` in `SL₂(K)`. -/
def transvU {K : Type u} [CommRing K] (a : K) : SpecialLinearGroup (Fin 2) K :=
  ⟨!![1, a; 0, 1], by simp [det_fin_two_of]⟩

/-- Lower-triangular elementary matrix `E₂₁(a)` in `SL₂(K)`. -/
def transvL {K : Type u} [CommRing K] (a : K) : SpecialLinearGroup (Fin 2) K :=
  ⟨!![1, 0; a, 1], by simp [det_fin_two_of]⟩

/-- Weyl element `[[0, 1], [-1, 0]]` in `SL₂(K)`. -/
def weylS {K : Type u} [CommRing K] : SpecialLinearGroup (Fin 2) K :=
  ⟨!![0, 1; -1, 0], by simp [det_fin_two_of]⟩

lemma sl2_val_mul {K : Type u} [CommRing K] (a b : SpecialLinearGroup (Fin 2) K) :
    (a * b).1 = a.1 * b.1 := rfl

lemma sl2_val_one {K : Type u} [CommRing K] :
    (1 : SpecialLinearGroup (Fin 2) K).1 = !![1, 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma sl2_val_neg {K : Type u} [CommRing K] (a : SpecialLinearGroup (Fin 2) K) :
    (-a).1 = -a.1 := rfl

lemma mat2_ext {K : Type u} [CommRing K] {A B : Matrix (Fin 2) (Fin 2) K}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

lemma mat2_mul {K : Type u} [CommRing K] (a b c d e f g h : K) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) K) * !![e, f; g, h] =
      !![a * e + b * g, a * f + b * h; c * e + d * g, c * f + d * h] :=
  mat2_ext (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two])

lemma mat2_eta {K : Type u} [CommRing K] (A : Matrix (Fin 2) (Fin 2) K) :
    A = !![A 0 0, A 0 1; A 1 0, A 1 1] :=
  mat2_ext rfl rfl rfl rfl

lemma sl2_val_inv {K : Type u} [CommRing K] (m : SpecialLinearGroup (Fin 2) K) :
    (m⁻¹).1 = !![m.1 1 1, -m.1 0 1; -m.1 1 0, m.1 0 0] := by
  have hd := m.2; rw [det_fin_two] at hd
  let q : SpecialLinearGroup (Fin 2) K :=
    ⟨!![m.1 1 1, -m.1 0 1; -m.1 1 0, m.1 0 0], by rw [det_fin_two_of]; linear_combination hd⟩
  suffices h : m⁻¹ = q from congrArg Subtype.val h
  apply mul_left_cancel (a := m)
  rw [mul_inv_cancel]
  refine (Subtype.ext ?_).symm
  change (m * q).1 = (1 : SpecialLinearGroup (Fin 2) K).1
  rw [sl2_val_one, sl2_val_mul]
  change m.1 * !![m.1 1 1, -m.1 0 1; -m.1 1 0, m.1 0 0] = !![1, 0; 0, 1]
  conv_lhs => arg 1; rw [mat2_eta m.1]
  rw [mat2_mul]
  exact mat2_ext (by dsimp; linear_combination hd) (by dsimp; ring)
    (by dsimp; ring) (by dsimp; linear_combination hd)

lemma transvU_val {K : Type u} [CommRing K] (a : K) : (transvU a).1 = !![1, a; 0, 1] := rfl
lemma transvL_val {K : Type u} [CommRing K] (a : K) : (transvL a).1 = !![1, 0; a, 1] := rfl
lemma diagSL_val {K : Type u} [CommRing K] (u : Kˣ) :
    (diagSL u).1 = !![(u : K), 0; 0, ((u⁻¹ : Kˣ) : K)] := rfl
lemma weylS_val {K : Type u} [CommRing K] : (weylS (K := K)).1 = !![0, 1; -1, 0] := rfl

lemma transvU_inv {K : Type u} [CommRing K] (a : K) : (transvU a)⁻¹ = transvU (-a) :=
  Subtype.ext (by
    rw [sl2_val_inv, transvU_val, transvU_val]; exact mat2_ext rfl rfl (by dsimp; ring) rfl)

lemma transvL_inv {K : Type u} [CommRing K] (a : K) : (transvL a)⁻¹ = transvL (-a) :=
  Subtype.ext (by
    rw [sl2_val_inv, transvL_val, transvL_val]; exact mat2_ext rfl (by dsimp; ring) rfl rfl)

lemma diagSL_inv {K : Type u} [CommRing K] (u : Kˣ) : (diagSL u)⁻¹ = diagSL u⁻¹ :=
  mul_left_cancel (by rw [mul_inv_cancel, ← diagSL_mul, mul_inv_cancel, diagSL_one])

lemma weylS_val_inv {K : Type u} [CommRing K] : ((weylS (K := K))⁻¹).1 = !![0, -1; 1, 0] := by
  rw [sl2_val_inv, weylS_val]; exact mat2_ext rfl rfl (by dsimp; ring) rfl

lemma sl2_mem_of_transv {K : Type u} [Field K] (N : Subgroup (SpecialLinearGroup (Fin 2) K))
    (hU : ∀ a : K, transvU a ∈ N) (hL : ∀ a : K, transvL a ∈ N) : N = ⊤ := by
  rw [eq_top_iff]
  intro m _
  have hdiag : ∀ u : Kˣ, diagSL u ∈ N := fun u => by
    have hu : (u : K) * (u⁻¹ : Kˣ) = 1 := u.mul_inv
    have hu' : ((u⁻¹ : Kˣ) : K) * (u : K) = 1 := u.inv_mul
    have h1 : diagSL u = transvU (u : K) * transvL (-(u⁻¹ : Kˣ) : K) * transvU (u : K) *
        (transvU (-1) * transvL 1 * transvU (-1)) := Subtype.ext (by
      simp only [sl2_val_mul, diagSL_val, transvU_val, transvL_val, mat2_mul]
      exact mat2_ext (by dsimp; linear_combination (u : K) * hu)
        (by dsimp; linear_combination -hu)
        (by dsimp; linear_combination hu') (by dsimp; ring))
    rw [h1]
    exact N.mul_mem (N.mul_mem (N.mul_mem (hU _) (hL _)) (hU _))
      (N.mul_mem (N.mul_mem (hU _) (hL _)) (hU _))
  by_cases hc : m.1 1 0 ≠ 0
  · have hd := m.2; rw [det_fin_two] at hd
    have hfac : m = transvU ((m.1 0 0 - 1) * (m.1 1 0)⁻¹) * transvL (m.1 1 0) *
        transvU ((m.1 1 1 - 1) * (m.1 1 0)⁻¹) := Subtype.ext (by
      rw [sl2_val_mul, sl2_val_mul, transvU_val, transvL_val, transvU_val, mat2_mul, mat2_mul]
      refine mat2_ext (by dsimp; field_simp [hc]; ring) ?_
        (by dsimp; ring) (by dsimp; field_simp [hc]; ring)
      dsimp; field_simp [hc]; linear_combination -hd)
    rw [hfac]; exact N.mul_mem (N.mul_mem (hU _) (hL _)) (hU _)
  · push Not at hc
    have hd := m.2; rw [det_fin_two, hc, mul_zero, sub_zero] at hd
    let u : Kˣ := ⟨m.1 0 0, m.1 1 1, hd, mul_comm (m.1 0 0) (m.1 1 1) ▸ hd⟩
    have hfac : m = diagSL u * transvU (m.1 1 1 * m.1 0 1) := Subtype.ext (by
      rw [sl2_val_mul, diagSL_val, transvU_val, mat2_mul]
      exact mat2_ext (by dsimp [u]; ring) (by dsimp [u]; linear_combination -(m.1 0 1 * hd))
        (by dsimp [u]; rw [hc]; ring) (by dsimp [u]; ring))
    rw [hfac]; exact N.mul_mem (hdiag u) (hU _)

/-- Over an algebraically closed field of characteristic `0`, every normal subgroup of `SL₂(K)` is
either contained in `{±I}` or equal to `SL₂(K)`. -/
lemma sl2_normal_dichotomy {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    (N : Subgroup (SpecialLinearGroup (Fin 2) K)) [hN : N.Normal] :
    (∀ m ∈ N, m = 1 ∨ m = -1) ∨ N = ⊤ := by
  by_cases hsub : ∀ m ∈ N, m = 1 ∨ m = -1
  · exact Or.inl hsub
  · right
    push Not at hsub
    rcases hsub with ⟨m₀, hm₀, hne1, hnem1⟩
    have hex_c : ∃ m ∈ N, m.1 1 0 ≠ 0 := by
      by_cases hc : m₀.1 1 0 ≠ 0
      · exact ⟨m₀, hm₀, hc⟩
      · push Not at hc
        by_cases hb : m₀.1 0 1 ≠ 0
        · refine ⟨weylS * m₀ * weylS⁻¹, hN.conj_mem m₀ hm₀ weylS, ?_⟩
          have heq : (weylS * m₀ * weylS⁻¹).1 = !![m₀.1 1 1, -m₀.1 1 0; -m₀.1 0 1, m₀.1 0 0] := by
            rw [sl2_val_mul, sl2_val_mul, weylS_val, weylS_val_inv]
            conv_lhs => arg 1; arg 2; rw [mat2_eta m₀.1]
            rw [mat2_mul, mat2_mul]
            exact mat2_ext (by dsimp; ring) (by dsimp; ring) (by dsimp; ring) (by dsimp; ring)
          rw [heq]; exact neg_ne_zero.mpr hb
        · push Not at hb
          have hd := m₀.2; rw [det_fin_two, hb, hc, mul_zero, sub_zero] at hd
          have ha2 : m₀.1 0 0 ^ 2 ≠ 1 := fun h1 => by
            rcases sq_eq_one_iff.mp h1 with h | h
            · apply hne1; refine Subtype.ext ?_
              have hd1 : m₀.1 1 1 = 1 := by rw [h, one_mul] at hd; exact hd
              exact mat2_ext h hb hc hd1
            · apply hnem1; refine Subtype.ext ?_
              have hd1 : m₀.1 1 1 = -1 := by linear_combination -hd + m₀.1 1 1 * h
              rw [sl2_val_neg, sl2_val_one]
              exact mat2_ext (by dsimp; exact h) (by dsimp; simp [hb])
                (by dsimp; simp [hc]) (by dsimp; exact hd1)
          let z := m₀ * (transvL 1 * m₀⁻¹ * (transvL 1)⁻¹)
          refine ⟨z, N.mul_mem hm₀ (hN.conj_mem _ (N.inv_mem hm₀) (transvL 1)), ?_⟩
          have hz : z.1 = m₀.1 * (!![1, 0; 1, 1] *
              !![m₀.1 1 1, -m₀.1 0 1; -m₀.1 1 0, m₀.1 0 0] * !![1, 0; -1, 1]) := by
            change (m₀ * (transvL 1 * m₀⁻¹ * (transvL 1)⁻¹)).1 = _
            rw [sl2_val_mul, sl2_val_mul, sl2_val_mul, transvL_inv, transvL_val, transvL_val,
              sl2_val_inv]
          have hz10 : z.1 1 0 = m₀.1 1 1 * (m₀.1 1 1 - m₀.1 0 0) := by
            rw [hz]; conv_lhs => arg 1; rw [mat2_eta m₀.1]
            simp only [mat2_mul, hb, hc]; dsimp; ring
          rw [hz10]
          refine mul_ne_zero (right_ne_zero_of_mul_eq_one hd) (fun h0 => ha2 ?_)
          have h1 : m₀.1 1 1 = m₀.1 0 0 := sub_eq_zero.mp h0
          linear_combination hd - m₀.1 0 0 * h1
    rcases hex_c with ⟨m, hm, hc⟩
    let p := transvU (-m.1 0 0 * (m.1 1 0)⁻¹)
    let m₁ := p * m * p⁻¹
    have hm₁ : m₁ ∈ N := hN.conj_mem m hm p
    have hm₁_00 : m₁.1 0 0 = 0 := by
      have hm₁_v : m₁.1 = !![1, -m.1 0 0 * (m.1 1 0)⁻¹; 0, 1] *
          !![m.1 0 0, m.1 0 1; m.1 1 0, m.1 1 1] * !![1, -(-m.1 0 0 * (m.1 1 0)⁻¹); 0, 1] := by
        change (p * m * p⁻¹).1 = _
        rw [sl2_val_mul, sl2_val_mul, transvU_inv, transvU_val, transvU_val, ← mat2_eta m.1]
      rw [hm₁_v, mat2_mul, mat2_mul]; dsimp; field_simp [hc]; ring
    have hm₁_rel : m₁.1 0 1 * m₁.1 1 0 = -1 := by
      have hd := m₁.2; rw [det_fin_two, hm₁_00] at hd; linear_combination -hd
    let u2 : Kˣ := Units.mk0 (2 : K) (by norm_num)
    let m₂ := (diagSL u2 * m₁ * (diagSL u2)⁻¹) * m₁⁻¹
    have hm₂ : m₂ ∈ N := N.mul_mem (hN.conj_mem m₁ hm₁ (diagSL u2)) (N.inv_mem hm₁)
    have hu2_val : ((u2 : Kˣ) : K) = 2 := rfl
    have hu2_inv : ((u2⁻¹ : Kˣ) : K) = (2 : K)⁻¹ := Units.val_inv_eq_inv_val u2
    have hm₂_eq : m₂.1 =
        !![4, 0; (4 : K)⁻¹ * m₁.1 1 0 * m₁.1 1 1 - m₁.1 1 1 * m₁.1 1 0, (4 : K)⁻¹] := by
      change ((diagSL u2 * m₁ * (diagSL u2)⁻¹) * m₁⁻¹).1 = _
      simp only [diagSL_inv, sl2_val_mul, diagSL_val, sl2_val_inv, hu2_val, hu2_inv, inv_inv]
      conv_lhs => arg 1; arg 1; arg 2; rw [mat2_eta m₁.1]
      simp only [hm₁_00, mat2_mul]
      exact mat2_ext (by dsimp; linear_combination -4 * hm₁_rel) (by dsimp; ring)
        (by dsimp; ring) (by dsimp; linear_combination -((4 : K)⁻¹ * hm₁_rel))
    have hm₂_00 : m₂.1 0 0 = 4 := by rw [hm₂_eq]; rfl
    have hm₂_01 : m₂.1 0 1 = 0 := by rw [hm₂_eq]; rfl
    have hm₂_11 : m₂.1 1 1 = (4 : K)⁻¹ := by rw [hm₂_eq]; rfl
    let m₃ := m₂ * (transvL 1 * m₂⁻¹ * (transvL 1)⁻¹)
    have hm₃ : m₃ ∈ N := N.mul_mem hm₂ (hN.conj_mem _ (N.inv_mem hm₂) (transvL 1))
    have hm₃_eq : m₃ = transvL (-(15 : K) / 16) := Subtype.ext (by
      change (m₂ * (transvL 1 * m₂⁻¹ * (transvL 1)⁻¹)).1 = (transvL (-(15 : K) / 16)).1
      simp only [sl2_val_mul, transvL_inv, transvL_val, sl2_val_inv]
      conv_lhs => arg 1; rw [mat2_eta m₂.1]
      simp only [hm₂_00, hm₂_01, hm₂_11, mat2_mul]
      exact mat2_ext (by dsimp; norm_num) (by dsimp; ring) (by dsimp; ring) (by dsimp; norm_num))
    rw [hm₃_eq] at hm₃
    let v : K := (15 : K) / 16
    have hv : v ≠ 0 := by norm_num [v]
    have htv : transvU v ∈ N := by
      have hconj : weylS * transvL (-v) * weylS⁻¹ = transvU v := Subtype.ext (by
        rw [sl2_val_mul, sl2_val_mul, weylS_val, transvL_val, weylS_val_inv, transvU_val,
          mat2_mul, mat2_mul]
        exact mat2_ext (by dsimp; ring) (by dsimp; ring) (by dsimp; ring) (by dsimp; ring))
      have hnv : -v = -(15 : K) / 16 := by simp [v]; ring
      rw [← hconj, hnv]; exact hN.conj_mem _ hm₃ weylS
    have hU : ∀ a : K, transvU a ∈ N := fun a => by
      by_cases ha : a = 0
      · subst ha
        have h1 : transvU (0 : K) = 1 := Subtype.ext (by rw [transvU_val, sl2_val_one])
        rw [h1]; exact N.one_mem
      · obtain ⟨r, hr⟩ : ∃ r : K, r ^ 2 = a * v⁻¹ := by
          obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C (a * v⁻¹))
            (by rw [Polynomial.degree_X_pow_sub_C (by norm_num)]; norm_num)
          exact ⟨r, sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hr)⟩
        have hr0 : r ≠ 0 := fun h0 => by
          rw [h0, zero_pow (by norm_num)] at hr
          exact mul_ne_zero ha (inv_ne_zero hv) hr.symm
        let ur : Kˣ := Units.mk0 r hr0
        have hur : ((ur : Kˣ) : K) = r := rfl
        have huri : ((ur⁻¹ : Kˣ) : K) = r⁻¹ := Units.val_inv_eq_inv_val ur
        have hconj : diagSL ur * transvU v * (diagSL ur)⁻¹ = transvU a := Subtype.ext (by
          simp only [diagSL_inv, sl2_val_mul, diagSL_val, transvU_val, hur, huri, inv_inv, mat2_mul]
          refine mat2_ext (by dsimp; simp [mul_inv_cancel₀ hr0]) ?_
            (by dsimp; ring) (by dsimp; simp [inv_mul_cancel₀ hr0])
          dsimp
          have hrv : r ^ 2 * v = a := by rw [hr, inv_mul_cancel_right₀ hv]
          linear_combination hrv)
        rw [← hconj]; exact hN.conj_mem _ htv (diagSL ur)
    have hL : ∀ a : K, transvL a ∈ N := fun a => by
      have hconj : weylS * transvU (-a) * weylS⁻¹ = transvL a := Subtype.ext (by
        rw [sl2_val_mul, sl2_val_mul, weylS_val, transvU_val, weylS_val_inv, transvL_val,
          mat2_mul, mat2_mul]
        exact mat2_ext (by dsimp; ring) (by dsimp; ring) (by dsimp; ring) (by dsimp; ring))
      rw [← hconj]; exact hN.conj_mem _ (hU (-a)) weylS
    exact sl2_mem_of_transv N hU hL

/-- Iterated commutator condition showing every subgroup of the unitriangular matrix group `U_n(K)`
is solvable, whereas `SL₂(K)` is perfect in characteristic `0`. -/
def iterDerived (G : Type*) [Group G] : ℕ → Subgroup G
  | 0 => ⊤
  | m + 1 => ⁅iterDerived G m, iterDerived G m⁆

lemma unitri_level_comm {n : ℕ} {K : Type u} [CommRing K] (m : ℕ) (hm : 1 ≤ m)
    {g h : GeneralLinearGroup (Fin n) K}
    (hg : ∀ i j : Fin n, (j : ℕ) < (i : ℕ) + m → g.1 i j = if i = j then 1 else 0)
    (hh : ∀ i j : Fin n, (j : ℕ) < (i : ℕ) + m → h.1 i j = if i = j then 1 else 0) :
    ∀ i j : Fin n, (j : ℕ) < (i : ℕ) + (m + 1) →
      (g * h * g⁻¹ * h⁻¹).1 i j = if i = j then 1 else 0 := by
  have hmul : ∀ {a b : GeneralLinearGroup (Fin n) K},
      (∀ i j : Fin n, (j : ℕ) < (i : ℕ) + m → a.1 i j = if i = j then 1 else 0) →
      (∀ i j : Fin n, (j : ℕ) < (i : ℕ) + m → b.1 i j = if i = j then 1 else 0) →
      (∀ i j : Fin n, (j : ℕ) < (i : ℕ) + m → (a * b).1 i j = if i = j then 1 else 0) ∧
      (∀ i j : Fin n, (j : ℕ) = (i : ℕ) + m → (a * b).1 i j = a.1 i j + b.1 i j) := by
    intro a b ha hb
    constructor
    · intro i j hij
      change ∑ r : Fin n, a.1 i r * b.1 r j = _
      rw [Finset.sum_eq_single i]
      · rw [ha i i (by omega), if_pos rfl, one_mul, hb i j hij]
      · intro r _ hri
        by_cases h1 : (r : ℕ) < (i : ℕ) + m
        · rw [ha i r h1, if_neg (Ne.symm hri), zero_mul]
        · rw [hb r j (by omega), if_neg (fun hrj => by subst hrj; omega), mul_zero]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · intro i j hij
      change ∑ r : Fin n, a.1 i r * b.1 r j = _
      have hij_ne : i ≠ j := fun h => by subst h; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j⟩)]
      have hrest : ∑ r ∈ (Finset.univ.erase i).erase j, a.1 i r * b.1 r j = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hne_j : r ≠ j := (Finset.mem_erase.mp hr).1
        have hne_i : r ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr)).1
        by_cases h1 : (r : ℕ) < (i : ℕ) + m
        · rw [ha i r h1, if_neg hne_i.symm, zero_mul]
        · have h2 : (j : ℕ) < (r : ℕ) + m := by
            have : (r : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hne_j
            omega
          rw [hb r j h2, if_neg hne_j, mul_zero]
      rw [hrest, add_zero, ha i i (by omega), if_pos rfl, one_mul,
        hb j j (by omega), if_pos rfl, mul_one, add_comm]
  have hgh_eq : ∀ i j : Fin n, (j : ℕ) < (i : ℕ) + (m + 1) → (g * h).1 i j = (h * g).1 i j := by
    intro i j hij
    by_cases hlt : (j : ℕ) < (i : ℕ) + m
    · rw [(hmul hg hh).1 i j hlt, (hmul hh hg).1 i j hlt]
    · have heq : (j : ℕ) = (i : ℕ) + m := by omega
      rw [(hmul hg hh).2 i j heq, (hmul hh hg).2 i j heq, add_comm]
  have hinv_ut : ∀ {a : GeneralLinearGroup (Fin n) K},
      (∀ i j : Fin n, (j : ℕ) ≤ (i : ℕ) → a.1 i j = if i = j then 1 else 0) →
      ∀ i j : Fin n, (j : ℕ) ≤ (i : ℕ) → (a⁻¹).1 i j = if i = j then 1 else 0 := by
    intro a ha i j hij
    obtain ⟨d, hd⟩ : ∃ d, (i : ℕ) = (j : ℕ) + d := ⟨(i : ℕ) - (j : ℕ), by omega⟩
    induction d generalizing i with
    | zero =>
      have hij_eq : i = j := Fin.ext (by omega)
      subst hij_eq
      have h1 : (a * a⁻¹).1 i i = 1 := by rw [mul_inv_cancel]; exact Matrix.one_apply_eq i
      change ∑ r : Fin n, a.1 i r * (a⁻¹).1 r i = 1 at h1
      -- Prove strictly lower entries first by reverse induction
      have hlow : ∀ s : ℕ, ∀ p : Fin n, (i : ℕ) < (p : ℕ) → n - (p : ℕ) ≤ s → (a⁻¹).1 p i = 0 := by
        intro s
        induction s with
        | zero => intro p _ hs; have := p.2; omega
        | succ s ihs =>
          intro p hip hs
          have h0 : (a * a⁻¹).1 p i = 0 := by
            rw [mul_inv_cancel]; exact Matrix.one_apply_ne (Fin.ne_of_gt hip)
          change ∑ r : Fin n, a.1 p r * (a⁻¹).1 r i = 0 at h0
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)] at h0
          have hr0 : ∑ r ∈ Finset.univ.erase p, a.1 p r * (a⁻¹).1 r i = 0 := by
            refine Finset.sum_eq_zero fun r hr => ?_
            have hrp : r ≠ p := (Finset.mem_erase.mp hr).1
            by_cases hle : (r : ℕ) ≤ (p : ℕ)
            · rw [ha p r hle, if_neg hrp.symm, zero_mul]
            · rw [ihs r (by omega) (by have := p.2; have := r.2; omega), mul_zero]
          rw [hr0, add_zero, ha p p le_rfl, if_pos rfl, one_mul] at h0
          exact h0
      rw [Finset.sum_eq_single i] at h1
      · rw [ha i i le_rfl, if_pos rfl, one_mul] at h1; simp [h1]
      · intro r _ hri
        by_cases hle : (r : ℕ) ≤ (i : ℕ)
        · rw [ha i r hle, if_neg hri.symm, zero_mul]
        · rw [hlow n r (lt_of_not_ge hle) (by omega), mul_zero]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    | succ d _ =>
      have hlow : ∀ s : ℕ, ∀ p : Fin n, (j : ℕ) < (p : ℕ) → n - (p : ℕ) ≤ s → (a⁻¹).1 p j = 0 := by
        intro s
        induction s with
        | zero => intro p _ hs; have := p.2; omega
        | succ s ihs =>
          intro p hjp hs
          have h0 : (a * a⁻¹).1 p j = 0 := by
            rw [mul_inv_cancel]; exact Matrix.one_apply_ne (Fin.ne_of_gt hjp)
          change ∑ r : Fin n, a.1 p r * (a⁻¹).1 r j = 0 at h0
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)] at h0
          have hr0 : ∑ r ∈ Finset.univ.erase p, a.1 p r * (a⁻¹).1 r j = 0 := by
            refine Finset.sum_eq_zero fun r hr => ?_
            have hrp : r ≠ p := (Finset.mem_erase.mp hr).1
            by_cases hle : (r : ℕ) ≤ (p : ℕ)
            · rw [ha p r hle, if_neg hrp.symm, zero_mul]
            · rw [ihs r (by omega) (by omega), mul_zero]
          rw [hr0, add_zero, ha p p le_rfl, if_pos rfl, one_mul] at h0
          exact h0
      rw [if_neg (fun h => by subst h; omega)]
      exact hlow n i (by omega) (by omega)
  have hinv_prod : ∀ i j : Fin n, (j : ℕ) ≤ (i : ℕ) →
      (g⁻¹ * h⁻¹).1 i j = if i = j then 1 else 0 := by
    intro i j hij
    have hg' := hinv_ut (fun p q hpq => hg p q (by omega))
    have hh' := hinv_ut (fun p q hpq => hh p q (by omega))
    change ∑ r : Fin n, (g⁻¹).1 i r * (h⁻¹).1 r j = _
    rw [Finset.sum_eq_single i]
    · rw [hg' i i le_rfl, if_pos rfl, one_mul, hh' i j hij]
    · intro r _ hri
      by_cases hle : (r : ℕ) ≤ (i : ℕ)
      · rw [hg' i r hle, if_neg hri.symm, zero_mul]
      · rw [hh' r j (by omega), if_neg (fun h => by subst h; omega), mul_zero]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  intro i j hij
  have hsub : (((g * h).1 - (h * g).1) * (g⁻¹ * h⁻¹).1) i j = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [Matrix.sub_apply]
    by_cases h1 : (r : ℕ) < (i : ℕ) + (m + 1)
    · rw [hgh_eq i r h1, sub_self, zero_mul]
    · rw [hinv_prod r j (by omega), if_neg (fun h => by subst h; omega), mul_zero]
  have hiden : (g * h * g⁻¹ * h⁻¹).1 - (1 : Matrix (Fin n) (Fin n) K) =
      ((g * h).1 - (h * g).1) * (g⁻¹ * h⁻¹).1 := by
    have h1 : (h * g).1 * (g⁻¹ * h⁻¹).1 = 1 :=
      congrArg Units.val (show h * g * (g⁻¹ * h⁻¹) = 1 by group)
    have h2 : (g * h * g⁻¹ * h⁻¹).1 = (g * h).1 * (g⁻¹ * h⁻¹).1 :=
      congrArg Units.val (mul_assoc (g * h) g⁻¹ h⁻¹)
    rw [sub_mul, h1, h2]
  have hentry : (g * h * g⁻¹ * h⁻¹).1 i j - (1 : Matrix (Fin n) (Fin n) K) i j =
      (((g * h).1 - (h * g).1) * (g⁻¹ * h⁻¹).1) i j := congrFun (congrFun hiden i) j
  rw [hsub, sub_eq_zero] at hentry
  rw [hentry, Matrix.one_apply]

lemma unitri_level_sub {n : ℕ} {K : Type u} [CommRing K] (m : ℕ) (hm : 1 ≤ m) :
    ∃ L : Subgroup (GeneralLinearGroup (Fin n) K),
      L.carrier =
        { g | ∀ i j : Fin n, (j : ℕ) < (i : ℕ) + m → g.1 i j = if i = j then 1 else 0 } := by
  refine ⟨{
    carrier := { g | ∀ i j : Fin n, (j : ℕ) < (i : ℕ) + m → g.1 i j = if i = j then 1 else 0 }
    one_mem' := fun _ _ _ => Matrix.one_apply
    mul_mem' := fun {a b} ha hb i j hij => by
      change ∑ r : Fin n, a.1 i r * b.1 r j = _
      rw [Finset.sum_eq_single i]
      · rw [ha i i (by omega), if_pos rfl, one_mul, hb i j hij]
      · intro r _ hri
        by_cases h1 : (r : ℕ) < (i : ℕ) + m
        · rw [ha i r h1, if_neg hri.symm, zero_mul]
        · rw [hb r j (by omega), if_neg (fun h => by subst h; omega), mul_zero]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    inv_mem' := fun {a} ha => by
      have hstep : ∀ s : ℕ, ∀ i j : Fin n, (j : ℕ) < (i : ℕ) + m →
          (j : ℕ) + s ≤ (i : ℕ) + m → (a⁻¹).1 i j = if i = j then 1 else 0 := by
        -- Prove by induction on `(j : ℕ) + n - (i : ℕ)`
        intro _ i j hij _
        have hind : ∀ t : ℕ, ∀ p q : Fin n, (q : ℕ) < (p : ℕ) + m →
            (q : ℕ) + n - (p : ℕ) ≤ t → (a⁻¹).1 p q = if p = q then 1 else 0 := by
          intro t
          induction t with
          | zero =>
            intro p q _ ht; have := p.2; omega
          | succ t iht =>
            intro p q hpq ht
            have h1 : (a * a⁻¹).1 p q = if p = q then 1 else 0 := by
              rw [mul_inv_cancel]; exact Matrix.one_apply
            change ∑ r : Fin n, a.1 p r * (a⁻¹).1 r q = _ at h1
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)] at h1
            have hr0 : ∑ r ∈ Finset.univ.erase p, a.1 p r * (a⁻¹).1 r q = 0 := by
              refine Finset.sum_eq_zero fun r hr => ?_
              have hrp : r ≠ p := (Finset.mem_erase.mp hr).1
              by_cases hle : (r : ℕ) < (p : ℕ) + m
              · rw [ha p r hle, if_neg hrp.symm, zero_mul]
              · have hp_lt_r : (p : ℕ) < (r : ℕ) := by omega
                have hqr : (q : ℕ) < (r : ℕ) + m := by omega
                have hne : r ≠ q := fun h => by subst h; omega
                rw [iht r q hqr (by have := p.2; have := r.2; omega), if_neg hne, mul_zero]
            rw [hr0, add_zero, ha p p (by omega), if_pos rfl, one_mul] at h1
            exact h1
        exact hind (2 * n) i j hij (by have := i.2; have := j.2; omega)
      intro i j hij
      exact hstep 0 i j hij (by omega) }, rfl⟩

lemma unitri_iterDerived_trivial {n : ℕ} {K : Type u} [CommRing K] {H : Type*} [Group H]
    (ρ : H →* GeneralLinearGroup (Fin n) K) (hρ : Function.Injective ρ)
    (hut : ∀ x : H, ∀ i j : Fin n, j ≤ i → (ρ x).1 i j = if i = j then 1 else 0) :
    iterDerived H n = ⊥ := by
  have hlvl : ∀ d : ℕ, ∀ x ∈ iterDerived H d, ∀ i j : Fin n,
      (j : ℕ) < (i : ℕ) + (d + 1) → (ρ x).1 i j = if i = j then 1 else 0 := by
    intro d
    induction d with
    | zero =>
      intro x _ i j hij
      exact hut x i j (Fin.le_def.mpr (by omega))
    | succ d ihd =>
      rcases unitri_level_sub (n := n) (K := K) (d + 2) (by omega) with ⟨L, hL⟩
      have hcomm : ⁅iterDerived H d, iterDerived H d⁆ ≤ L.comap ρ := by
        rw [Subgroup.commutator_le]
        intro a ha b hb
        change ρ (a * b * a⁻¹ * b⁻¹) ∈ L.carrier
        rw [hL, map_mul, map_mul, map_mul, map_inv, map_inv]
        exact unitri_level_comm (d + 1) (by omega) (ihd a ha) (ihd b hb)
      intro x hx
      have hxL : ρ x ∈ L.carrier := hcomm (show x ∈ ⁅iterDerived H d, iterDerived H d⁆ from hx)
      rwa [hL] at hxL
  rw [eq_bot_iff]
  intro x hx
  apply hρ
  rw [map_one]
  apply Units.ext; ext i j
  exact (hlvl n x hx i j (by have := j.2; omega)).trans Matrix.one_apply.symm

lemma sl2_commutator_eq_top {K : Type u} [Field K] [CharZero K] :
    ⁅(⊤ : Subgroup (SpecialLinearGroup (Fin 2) K)),
      (⊤ : Subgroup (SpecialLinearGroup (Fin 2) K))⁆ = ⊤ := by
  apply sl2_mem_of_transv
  · intro a
    let u2 : Kˣ := Units.mk0 (2 : K) (by norm_num)
    have hu2 : ((u2 : Kˣ) : K) = 2 := rfl
    have hu2i : ((u2⁻¹ : Kˣ) : K) = (2 : K)⁻¹ := Units.val_inv_eq_inv_val u2
    have heq : diagSL u2 * transvU (a / 3) * (diagSL u2)⁻¹ * (transvU (a / 3))⁻¹ = transvU a :=
      Subtype.ext (by
        simp only [diagSL_inv, transvU_inv, sl2_val_mul, diagSL_val, transvU_val,
          hu2, hu2i, inv_inv, mat2_mul]
        exact mat2_ext (by dsimp; norm_num) (by dsimp; ring)
          (by dsimp; ring) (by dsimp; norm_num))
    rw [← heq]
    exact Subgroup.commutator_mem_commutator
      (show diagSL u2 ∈ (⊤ : Subgroup (SpecialLinearGroup (Fin 2) K)) from trivial)
      (show transvU (a / 3) ∈ (⊤ : Subgroup (SpecialLinearGroup (Fin 2) K)) from trivial)
  · intro a
    let u2 : Kˣ := Units.mk0 ((2 : K)⁻¹) (by norm_num)
    have hu2 : ((u2 : Kˣ) : K) = (2 : K)⁻¹ := rfl
    have hu2i : ((u2⁻¹ : Kˣ) : K) = ((2 : K)⁻¹)⁻¹ := Units.val_inv_eq_inv_val u2
    have heq : diagSL u2 * transvL (a / 3) * (diagSL u2)⁻¹ * (transvL (a / 3))⁻¹ = transvL a :=
      Subtype.ext (by
        simp only [diagSL_inv, transvL_inv, sl2_val_mul, diagSL_val, transvL_val,
          hu2, hu2i, inv_inv, mat2_mul]
        exact mat2_ext (by dsimp; norm_num) (by dsimp; ring)
          (by dsimp; ring) (by dsimp; norm_num))
    rw [← heq]
    exact Subgroup.commutator_mem_commutator
      (show diagSL u2 ∈ (⊤ : Subgroup (SpecialLinearGroup (Fin 2) K)) from trivial)
      (show transvL (a / 3) ∈ (⊤ : Subgroup (SpecialLinearGroup (Fin 2) K)) from trivial)

lemma sl2_central_of_comm_pm1 {K : Type u} [Field K] [CharZero K]
    (x : SpecialLinearGroup (Fin 2) K)
    (hpm : ∀ q : SpecialLinearGroup (Fin 2) K,
      x * q * x⁻¹ * q⁻¹ = 1 ∨ x * q * x⁻¹ * q⁻¹ = -1) :
    x = 1 ∨ x = -1 := by
  have hcomm_tr : ∀ q : SpecialLinearGroup (Fin 2) K, q.1.trace ≠ 0 → x * q = q * x := by
    intro q hq
    rcases hpm q with h1 | hm1
    · exact eq_of_mul_inv_eq_one (by simpa [mul_assoc] using h1)
    · exfalso; apply hq
      have hv : x.1 * q.1 * (x⁻¹).1 * (q⁻¹).1 = -1 := congrArg Subtype.val hm1
      have hqi : (q⁻¹).1 * q.1 = 1 := congrArg Subtype.val (inv_mul_cancel q)
      have heq : x.1 * q.1 * (x⁻¹).1 = -q.1 := calc
        x.1 * q.1 * (x⁻¹).1 = x.1 * q.1 * (x⁻¹).1 * 1 := (mul_one _).symm
        _ = x.1 * q.1 * (x⁻¹).1 * ((q⁻¹).1 * q.1) := by rw [hqi]
        _ = x.1 * q.1 * (x⁻¹).1 * (q⁻¹).1 * q.1 := (Matrix.mul_assoc _ _ _).symm
        _ = -q.1 := by rw [hv, Matrix.neg_mul, one_mul]
      have ht1 : (x.1 * q.1 * (x⁻¹).1).trace = q.1.trace := by
        rw [Matrix.trace_mul_cycle,
          show (x⁻¹).1 * x.1 = 1 from congrArg Subtype.val (inv_mul_cancel x), one_mul]
      have ht2 : q.1.trace = -q.1.trace := ht1.symm.trans (by rw [heq, Matrix.trace_neg])
      have h2 : (2 : K) * q.1.trace = 0 := by linear_combination ht2
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hu : x.1 * !![1, 1; 0, 1] = !![1, 1; 0, 1] * x.1 := congrArg Subtype.val
    (hcomm_tr (transvU 1) (by
      rw [Matrix.trace, Fin.sum_univ_two, transvU_val]; norm_num))
  have hl : x.1 * !![1, 0; 1, 1] = !![1, 0; 1, 1] * x.1 := congrArg Subtype.val
    (hcomm_tr (transvL 1) (by
      rw [Matrix.trace, Fin.sum_univ_two, transvL_val]; norm_num))
  conv_lhs at hu => arg 1; rw [mat2_eta x.1]
  conv_rhs at hu => arg 2; rw [mat2_eta x.1]
  rw [mat2_mul, mat2_mul] at hu
  conv_lhs at hl => arg 1; rw [mat2_eta x.1]
  conv_rhs at hl => arg 2; rw [mat2_eta x.1]
  rw [mat2_mul, mat2_mul] at hl
  have hc : x.1 1 0 = 0 := by
    have h := congrFun (congrFun hu 1) 1; dsimp at h; linear_combination h
  have hb : x.1 0 1 = 0 := by
    have h := congrFun (congrFun hl 0) 0; dsimp at h; linear_combination h
  have ha : x.1 0 0 = x.1 1 1 := by
    have h := congrFun (congrFun hu 0) 1; dsimp at h; linear_combination h
  have hd := x.2; rw [det_fin_two, hb, hc, ← ha, mul_zero, sub_zero, ← sq] at hd
  rcases sq_eq_one_iff.mp hd with h | h
  · left; exact Subtype.ext (mat2_ext h hb hc (ha.symm.trans h))
  · right; refine Subtype.ext ?_; rw [sl2_val_neg, sl2_val_one]
    exact mat2_ext (by dsimp; exact h) (by dsimp; simp [hb])
      (by dsimp; simp [hc]) (by dsimp; exact ha.symm.trans h)

lemma sl2Prod_normal_solvable_central {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    (N : Subgroup (SpecialLinearGroup (Fin 2) K × SpecialLinearGroup (Fin 2) K))
    [hN : N.Normal] (n : ℕ) (hsolv : iterDerived N n = ⊥) :
    ∀ p ∈ N, (p.1 = 1 ∨ p.1 = -1) ∧ (p.2 = 1 ∨ p.2 = -1) := by
  have hinj_not : ∀ (ι : SpecialLinearGroup (Fin 2) K →*
      SpecialLinearGroup (Fin 2) K × SpecialLinearGroup (Fin 2) K),
      Function.Injective ι → (∀ x, ι x ∈ N) → False := by
    intro ι hι hmem
    let lift : SpecialLinearGroup (Fin 2) K →* N :=
      { toFun := fun x => ⟨ι x, hmem x⟩
        map_one' := Subtype.ext (map_one ι)
        map_mul' := fun x y => Subtype.ext (map_mul ι x y) }
    have hmap : ∀ d : ℕ, (⊤ : Subgroup (SpecialLinearGroup (Fin 2) K)).map lift ≤
        iterDerived N d := fun d => by
      induction d with
      | zero => exact le_top
      | succ d ihd =>
        change (⊤ : Subgroup (SpecialLinearGroup (Fin 2) K)).map lift ≤
          ⁅iterDerived N d, iterDerived N d⁆
        rw [← sl2_commutator_eq_top, Subgroup.map_commutator]
        exact Subgroup.commutator_mono ihd ihd
    have hmem_bot : lift (transvU 1) ∈ (⊥ : Subgroup N) :=
      hsolv ▸ hmap n ⟨transvU 1, trivial, rfl⟩
    have h1 : lift (transvU 1) = 1 := Subgroup.mem_bot.mp hmem_bot
    have h2 : transvU (1 : K) = 1 := hι (by simpa [lift] using congrArg Subtype.val h1)
    have h3 : (1 : K) = 0 := congrFun (congrFun (congrArg Subtype.val h2) 0) 1
    exact one_ne_zero h3
  intro p hp
  constructor
  · let N₁ : Subgroup (SpecialLinearGroup (Fin 2) K) :=
      { carrier := { x | (x, (1 : SpecialLinearGroup (Fin 2) K)) ∈ N }
        one_mem' := N.one_mem
        mul_mem' := fun ha hb => by simpa [Prod.mul_def] using N.mul_mem ha hb
        inv_mem' := fun ha => by simpa using N.inv_mem ha }
    have : N₁.Normal := ⟨fun x hx g => by
      simpa [N₁, Prod.mul_def] using hN.conj_mem (x, 1) hx (g, 1)⟩
    rcases sl2_normal_dichotomy N₁ with hsub | htop
    · refine sl2_central_of_comm_pm1 p.1 fun q => hsub _ ?_
      change (p.1 * q * p.1⁻¹ * q⁻¹, (1 : SpecialLinearGroup (Fin 2) K)) ∈ N
      have h1 : p * ((q, 1) * p⁻¹ * (q, 1)⁻¹) = (p.1 * q * p.1⁻¹ * q⁻¹, 1) :=
        Prod.ext (by simp [mul_assoc]) (by simp)
      rw [← h1]; exact N.mul_mem hp (hN.conj_mem _ (N.inv_mem hp) (q, 1))
    · exact False.elim (hinj_not (MonoidHom.inl _ _) (fun _ _ h => (Prod.mk.inj h).1)
        (fun x => show x ∈ N₁ from htop.symm ▸ trivial))
  · let N₂ : Subgroup (SpecialLinearGroup (Fin 2) K) :=
      { carrier := { y | ((1 : SpecialLinearGroup (Fin 2) K), y) ∈ N }
        one_mem' := N.one_mem
        mul_mem' := fun ha hb => by simpa [Prod.mul_def] using N.mul_mem ha hb
        inv_mem' := fun ha => by simpa using N.inv_mem ha }
    have : N₂.Normal := ⟨fun y hy g => by
      simpa [N₂, Prod.mul_def] using hN.conj_mem (1, y) hy (1, g)⟩
    rcases sl2_normal_dichotomy N₂ with hsub | htop
    · refine sl2_central_of_comm_pm1 p.2 fun q => hsub _ ?_
      change ((1 : SpecialLinearGroup (Fin 2) K), p.2 * q * p.2⁻¹ * q⁻¹) ∈ N
      have h1 : p * ((1, q) * p⁻¹ * (1, q)⁻¹) = (1, p.2 * q * p.2⁻¹ * q⁻¹) :=
        Prod.ext (by simp) (by simp [mul_assoc])
      rw [← h1]; exact N.mul_mem hp (hN.conj_mem _ (N.inv_mem hp) (1, q))
    · exact False.elim (hinj_not (MonoidHom.inr _ _) (fun _ _ h => (Prod.mk.inj h).2)
        (fun y => show y ∈ N₂ from htop.symm ▸ trivial))

/-- Truncated polynomial algebra `K[T] / (T ^ n)`. -/
abbrev TruncPoly (K : Type u) [Field K] (n : ℕ) : Type u :=
  Polynomial K ⧸ Ideal.span ({(Polynomial.X : Polynomial K) ^ n} : Set (Polynomial K))

/-- If `B` is formally smooth over a field `K` and the kernel `m₀ = ker ε` of a `K`-point
`ε : B →ₐ[K] K` is nilpotent (`m₀ ^ N = ⊥`), then `m₀ = ⊥`. -/
lemma formallySmooth_ker_eq_bot_of_pow_eq_bot {K B : Type u} [Field K]
    [CommRing B] [Algebra K B] [Algebra.FormallySmooth K B]
    (ε : B →ₐ[K] K) (N : ℕ) (hN : RingHom.ker ε.toRingHom ^ N = ⊥) :
    RingHom.ker ε.toRingHom = ⊥ := by
  let m₀ : Ideal B := RingHom.ker ε.toRingHom
  change m₀ = ⊥
  have hm₀_ne_top : m₀ ≠ ⊤ := fun htop =>
    one_ne_zero (α := K) (by
      have h1 : (1 : B) ∈ m₀ := htop ▸ Submodule.mem_top
      exact (map_one ε).symm.trans h1)
  by_contra hm₀_ne
  have hm₀_sq : ¬ (m₀ ≤ m₀ ^ 2) := fun hle => by
    have hpow : ∀ t : ℕ, 1 ≤ t → m₀ ≤ m₀ ^ t := fun t => by
      induction t with
      | zero => intro h; omega
      | succ t iht =>
        intro _
        rcases t with _ | t'
        · simp
        · calc m₀ ≤ m₀ ^ 2 := hle
            _ = m₀ * m₀ := sq m₀
            _ ≤ m₀ * m₀ ^ (t' + 1) := Ideal.mul_mono_right (iht (by omega))
            _ = m₀ ^ (t' + 2) := (pow_succ' m₀ (t' + 1)).symm
    rcases N with _ | N'
    · change m₀ ^ 0 = ⊥ at hN
      rw [pow_zero, Ideal.one_eq_top] at hN
      exact hm₀_ne_top (eq_top_iff.mpr (by rw [hN]; exact bot_le))
    · exact hm₀_ne (eq_bot_iff.mpr ((hpow (N' + 1) (by omega)).trans hN.le))
  obtain ⟨y, hy, hy2⟩ : ∃ y ∈ m₀, y ∉ m₀ ^ 2 := Set.not_subset.mp hm₀_sq
  let W : Submodule K B := (m₀ ^ 2).restrictScalars K ⊔ Submodule.span K {(1 : B)}
  have hyW : y ∉ W := fun hmem => by
    rcases Submodule.mem_sup.mp hmem with ⟨z, hz, w, hw, hzw⟩
    rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
    have hc0 : c = 0 := by
      have h1 := congrArg ε hzw
      have hz0 : ε z = 0 := Ideal.pow_le_self (by norm_num) hz
      have hy0 : ε y = 0 := hy
      simp [Algebra.smul_def, hz0, hy0] at h1
      exact h1
    rw [hc0, zero_smul, add_zero] at hzw
    exact hy2 (hzw ▸ hz)
  let yBar : B ⧸ W := Submodule.Quotient.mk y
  have hyBar_ne : yBar ≠ 0 := fun h => hyW ((Submodule.Quotient.mk_eq_zero W).mp h)
  obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀ : (B ⧸ W) →ₗ[K] K, μ₀ yBar = 1 := by
    let bV := Module.Basis.ofVectorSpace K (B ⧸ W)
    have hrepr : bV.repr yBar ≠ 0 := fun h =>
      hyBar_ne (bV.repr.injective (h.trans (map_zero _).symm))
    obtain ⟨idx, hidx⟩ := Finsupp.support_nonempty_iff.mpr hrepr
    have hc_ne : bV.repr yBar idx ≠ 0 := Finsupp.mem_support_iff.mp hidx
    refine ⟨(bV.repr yBar idx)⁻¹ • bV.coord idx, ?_⟩
    change (bV.repr yBar idx)⁻¹ * bV.repr yBar idx = 1
    exact inv_mul_cancel₀ hc_ne
  let μ : B →ₗ[K] K := μ₀.comp (Submodule.mkQ W)
  have hμ_y : μ y = 1 := hμ₀
  have hμ_one : μ 1 = 0 := by
    change μ₀ (Submodule.Quotient.mk 1) = 0
    rw [(Submodule.Quotient.mk_eq_zero W).mpr
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (1 : B))), map_zero]
  have hμ_sq : ∀ z ∈ m₀ ^ 2, μ z = 0 := fun z hz => by
    change μ₀ (Submodule.Quotient.mk z) = 0
    rw [(Submodule.Quotient.mk_eq_zero W).mpr (Submodule.mem_sup_left hz), map_zero]
  have hμ_alg : ∀ c : K, μ (algebraMap K B c) = 0 := fun c => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hμ_one, smul_zero]
  let M : ℕ := max N 2
  let smk : Polynomial K →ₐ[K] TruncPoly K (M + 1) := Ideal.Quotient.mkₐ K _
  let J : Ideal (TruncPoly K (M + 1)) := Ideal.span ({smk (Polynomial.X ^ 2)} : Set _)
  have hJ_nil : IsNilpotent J := ⟨M, by
    change J ^ M = ⊥
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot, ← map_pow, ← pow_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr (pow_dvd_pow Polynomial.X (by omega)))⟩
  let qmk : TruncPoly K (M + 1) →ₐ[K] TruncPoly K (M + 1) ⧸ J := Ideal.Quotient.mkₐ K J
  let tBar : TruncPoly K (M + 1) ⧸ J := qmk (smk Polynomial.X)
  have hsq0 : tBar * tBar = 0 := by
    change qmk (smk (Polynomial.X * Polynomial.X)) = 0
    rw [← sq]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  let aQ : K →+* TruncPoly K (M + 1) ⧸ J := algebraMap K (TruncPoly K (M + 1) ⧸ J)
  let g : B →ₐ[K] TruncPoly K (M + 1) ⧸ J :=
    { toFun := fun b => aQ (ε b) + aQ (μ b) * tBar
      map_one' := by rw [map_one ε, hμ_one, map_one aQ, map_zero aQ, zero_mul, add_zero]
      map_mul' := fun b₁ b₂ => by
        have hd1 : b₁ - algebraMap K B (ε b₁) ∈ m₀ := by
          change ε (b₁ - algebraMap K B (ε b₁)) = 0; simp
        have hd2 : b₂ - algebraMap K B (ε b₂) ∈ m₀ := by
          change ε (b₂ - algebraMap K B (ε b₂)) = 0; simp
        have hprod : (b₁ - algebraMap K B (ε b₁)) * (b₂ - algebraMap K B (ε b₂)) ∈ m₀ ^ 2 := by
          rw [sq]; exact Ideal.mul_mem_mul hd1 hd2
        have hlin : (b₁ - algebraMap K B (ε b₁)) * (b₂ - algebraMap K B (ε b₂)) =
            b₁ * b₂ - ε b₁ • b₂ - ε b₂ • b₁ + algebraMap K B (ε b₁ * ε b₂) := by
          simp only [Algebra.smul_def, map_mul]; ring
        have hμ_mul : μ (b₁ * b₂) = ε b₁ * μ b₂ + ε b₂ * μ b₁ := by
          have h0 := hμ_sq _ (hlin ▸ hprod)
          rw [map_add, map_sub, map_sub, hμ_alg, add_zero, map_smul, map_smul,
            smul_eq_mul, smul_eq_mul] at h0
          linear_combination h0
        rw [map_mul ε, hμ_mul, map_mul aQ, map_add aQ, map_mul aQ, map_mul aQ]
        linear_combination -(aQ (μ b₁) * aQ (μ b₂) * hsq0)
      map_zero' := by rw [map_zero ε, map_zero μ, map_zero aQ, zero_mul, add_zero]
      map_add' := fun b₁ b₂ => by rw [map_add ε, map_add μ, map_add aQ, map_add aQ]; ring
      commutes' := fun c => by
        change aQ (ε (algebraMap K B c)) + aQ (μ (algebraMap K B c)) * tBar = aQ c
        rw [ε.commutes c, hμ_alg c, map_zero aQ, zero_mul, add_zero]; rfl }
  let gLift : B →ₐ[K] TruncPoly K (M + 1) := Algebra.FormallySmooth.lift J hJ_nil g
  have hcomp : qmk (gLift y) = g y :=
    AlgHom.congr_fun (Algebra.FormallySmooth.comp_lift J hJ_nil g) y
  have hgy : g y = tBar := by
    have hy0 : ε y = 0 := hy
    change aQ (ε y) + aQ (μ y) * tBar = tBar
    rw [hy0, hμ_y, map_zero aQ, map_one aQ, zero_add, one_mul]
  have hdiff : gLift y - smk Polynomial.X ∈ J :=
    Ideal.Quotient.eq_zero_iff_mem.mp
      (show qmk (gLift y - smk Polynomial.X) = 0 by rw [map_sub, hcomp, hgy, sub_self])
  rcases Ideal.mem_span_singleton.mp hdiff with ⟨rS, hrS⟩
  obtain ⟨rP, rfl⟩ := Ideal.Quotient.mk_surjective rS
  have hlift_eq : gLift y = smk (Polynomial.X * (1 + Polynomial.X * rP)) := by
    have h1 : gLift y = smk Polynomial.X + smk (Polynomial.X ^ 2) * smk rP :=
      eq_add_of_sub_eq' hrS
    rw [h1, ← map_mul, ← map_add]; congr 1; ring
  have hyM : y ^ M = 0 := by
    have hmem : y ^ M ∈ m₀ ^ N :=
      (Ideal.pow_le_pow_right (le_max_left N 2)) (Ideal.pow_mem_pow hy M)
    rwa [hN, Ideal.mem_bot] at hmem
  have h0S : smk ((Polynomial.X * (1 + Polynomial.X * rP)) ^ M) = 0 := by
    rw [map_pow, ← hlift_eq, ← map_pow, hyM, map_zero]
  have hdvd : (Polynomial.X : Polynomial K) ^ (M + 1) ∣
      Polynomial.X ^ M * (1 + Polynomial.X * rP) ^ M := by
    rw [← mul_pow]
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0S)
  rw [pow_succ] at hdvd
  rcases (mul_dvd_mul_iff_left (pow_ne_zero M Polynomial.X_ne_zero)).mp hdvd with ⟨w, hw⟩
  have hev := congrArg (Polynomial.eval 0) hw
  simp at hev

lemma ideal_sup_pow_le {B : Type u} [CommRing B] (I J : Ideal B) :
    ∀ (d p q : ℕ), p + q = d → (I ⊔ J) ^ (d + 1) ≤ I ^ p ⊔ J ^ (q + 1)
  | 0, p, _, hpq => by
    have hp0 : p = 0 := by omega
    subst hp0; rw [pow_zero, Ideal.one_eq_top, top_sup_eq]; exact le_top
  | d + 1, p, q, hpq => by
    rw [pow_succ, Ideal.mul_sup]
    refine sup_le ?_ ?_
    · rcases p with _ | p'
      · rw [pow_zero, Ideal.one_eq_top, top_sup_eq]; exact le_top
      · calc (I ⊔ J) ^ (d + 1) * I ≤ (I ^ p' ⊔ J ^ (q + 1)) * I :=
              Ideal.mul_mono_left (ideal_sup_pow_le I J d p' q (by omega))
          _ = I ^ (p' + 1) ⊔ J ^ (q + 1) * I := by rw [Ideal.sup_mul, ← pow_succ]
          _ ≤ I ^ (p' + 1) ⊔ J ^ (q + 1) := sup_le_sup_left Ideal.mul_le_left _
    · rcases q with _ | q'
      · rw [zero_add, pow_one]; exact Ideal.mul_le_right.trans le_sup_right
      · calc (I ⊔ J) ^ (d + 1) * J ≤ (I ^ p ⊔ J ^ (q' + 1)) * J :=
              Ideal.mul_mono_left (ideal_sup_pow_le I J d p q' (by omega))
          _ = I ^ p * J ⊔ J ^ (q' + 1 + 1) := by rw [Ideal.sup_mul, ← pow_succ]
          _ ≤ I ^ p ⊔ J ^ (q' + 1 + 1) := sup_le_sup_right Ideal.mul_le_left _

lemma fg_nilradical_pow_eq_bot {B : Type u} [CommRing B] [IsNoetherianRing B]
    (I : Ideal B) (hI : I = nilradical B) : ∃ N : ℕ, I ^ N = ⊥ := by
  classical
  rcases IsNoetherian.noetherian I with ⟨gs, hgs⟩
  have hex : ∀ g : B, ∃ k : ℕ, g ∈ gs → g ^ k = 0 := fun g => by
    by_cases hg : g ∈ gs
    · have hgI : g ∈ I := hgs ▸ Ideal.subset_span hg
      rw [hI] at hgI
      rcases hgI with ⟨k, hk⟩
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => False.elim (hg h)⟩
  choose kf hkf using hex
  have hind : ∀ T : Finset B, (∀ g ∈ T, g ^ kf g = 0) →
      Ideal.span (T : Set B) ^ ((∑ g ∈ T, kf g) + 1) ≤ ⊥ := fun T => by
    refine Finset.induction_on T (by simp) fun a T ha ih hT => ?_
    have hspan : Ideal.span (↑(insert a T) : Set B) =
        Ideal.span ({a} : Set B) ⊔ Ideal.span (T : Set B) := by
      rw [Finset.coe_insert, Set.insert_eq, Ideal.span_union]
    rw [hspan, Finset.sum_insert ha]
    have ha_bot : Ideal.span ({a} : Set B) ^ kf a ≤ ⊥ := by
      rw [Ideal.span_singleton_pow, hT a (Finset.mem_insert_self a T),
        Ideal.span_singleton_eq_bot.mpr rfl]
    have hT_bot : Ideal.span (T : Set B) ^ ((∑ g ∈ T, kf g) + 1) ≤ ⊥ :=
      ih fun g hg => hT g (Finset.mem_insert_of_mem hg)
    exact (ideal_sup_pow_le _ _ _ (kf a) (∑ g ∈ T, kf g) rfl).trans (sup_le ha_bot hT_bot)
  refine ⟨(∑ g ∈ gs, kf g) + 1, eq_bot_iff.mpr ?_⟩
  rw [← hgs]
  exact hind gs fun g hg => hkf g hg

/-- Any smooth connected commutative `K`-algebra over an algebraically closed field `K` that has
finitely many `K`-points `B →ₐ[K] K` and admits a `K`-point `ε : B →ₐ[K] K` has `ker ε = ⊥`. -/
lemma smooth_connected_finite_pts_trivial {K B : Type u} [Field K] [IsAlgClosed K]
    [CommRing B] [Algebra K B] [hsm : Algebra.Smooth K B]
    [hconn : ConnectedSpace (PrimeSpectrum B)]
    (hfin : Set.Finite (Set.univ : Set (B →ₐ[K] K))) (ε : B →ₐ[K] K) :
    RingHom.ker ε.toRingHom = ⊥ := by
  have : Algebra.FinitePresentation K B := hsm.finitePresentation
  have : Algebra.FormallySmooth K B := hsm.formallySmooth
  have : Algebra.FiniteType K B := inferInstance
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := K) (B := B)
  -- Every maximal ideal of `B` is `ker φ` for some `K`-algebra hom `φ : B →ₐ[K] K`
  have hmax_ker : ∀ m : Ideal B, m.IsMaximal → ∃ φ : B →ₐ[K] K, RingHom.ker φ.toRingHom = m := by
    intro m hm
    let _ : Field (B ⧸ m) := Ideal.Quotient.field m
    have : Algebra.FiniteType K (B ⧸ m) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K m) Ideal.Quotient.mk_surjective
    have : Module.Finite K (B ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (B ⧸ m)
    have : Algebra.IsIntegral K (B ⧸ m) := inferInstance
    have hbij : Function.Bijective (algebraMap K (B ⧸ m)) :=
      IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := B ⧸ m)
    let eK : K ≃ₐ[K] (B ⧸ m) := AlgEquiv.ofBijective (Algebra.ofId K (B ⧸ m)) hbij
    let φ : B →ₐ[K] K := eK.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K m)
    refine ⟨φ, ?_⟩
    ext b
    change eK.symm (Ideal.Quotient.mk m b) = 0 ↔ b ∈ m
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨fun h => eK.symm.injective (h.trans (map_zero eK.symm).symm),
      fun h => by rw [h, map_zero]⟩
  -- Every maximal ideal equals `m₀ := ker ε` by connectedness + Chinese Remainder Theorem
  let m₀ : Ideal B := RingHom.ker ε.toRingHom
  have hm₀_max : m₀.IsMaximal := by
    refine Ideal.Quotient.maximal_of_isField m₀ ?_
    have hsurj : Function.Surjective ε := fun c => ⟨algebraMap K B c, ε.commutes c⟩
    exact (RingHom.quotientKerEquivOfSurjective (f := ε.toRingHom) hsurj).toMulEquiv.isField
      (Field.toIsField K)
  have hmax_fin : Set.Finite { m : Ideal B | m.IsMaximal } := by
    refine (hfin.image (fun φ : B →ₐ[K] K => RingHom.ker φ.toRingHom)).subset ?_
    intro m hm
    rcases hmax_ker m hm with ⟨φ, rfl⟩
    exact ⟨φ, Set.mem_univ φ, rfl⟩
  have huniq_max : ∀ m : Ideal B, m.IsMaximal → m = m₀ := by
    intro m hm
    by_contra hne
    classical
    let S : Finset (Ideal B) := hmax_fin.toFinset
    let S' : Finset (Ideal B) := S.erase m
    have hm₀S' : m₀ ∈ S' :=
      Finset.mem_erase.mpr ⟨Ne.symm hne, hmax_fin.mem_toFinset.mpr hm₀_max⟩
    have hcop : ∀ q ∈ S', IsCoprime m q := fun q hq => by
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hnt
      have hqm : q ≤ m := le_sup_right.trans (hm.eq_of_le hnt le_sup_left).symm.le
      have hqmax : q.IsMaximal := hmax_fin.mem_toFinset.mp (Finset.mem_of_mem_erase hq)
      exact Finset.ne_of_mem_erase hq (hqmax.eq_of_le hm.ne_top hqm)
    have hcop_prod : IsCoprime m (∏ q ∈ S', q) := IsCoprime.prod_right hcop
    have hfin_le : ∀ (A : Finset (Ideal B)) (q : Ideal B), q ∈ A → (∏ r ∈ A, r) ≤ q := fun A =>
      Finset.induction_on A (fun _ h => False.elim (Finset.notMem_empty _ h))
        fun a A ha ihA q hq => by
          rw [Finset.prod_insert ha]
          rcases Finset.mem_insert.mp hq with rfl | hqA
          · exact show q * (∏ r ∈ A, r) ≤ q from Ideal.mul_le_left
          · exact (@Ideal.mul_le_right B _ a (∏ r ∈ A, r)).trans (ihA q hqA)
    have hprod_le : (∏ q ∈ S', q) ≤ ⨅ q ∈ S', q :=
      le_iInf fun q => le_iInf fun hq => hfin_le S' q hq
    have hcop_inf : m ⊔ (⨅ q ∈ S', q) = ⊤ :=
      eq_top_iff.mpr ((Ideal.isCoprime_iff_sup_eq.mp hcop_prod).symm.le.trans
        (sup_le_sup_left hprod_le m))
    let Z₁ : Set (PrimeSpectrum B) := PrimeSpectrum.zeroLocus (m : Set B)
    let Z₂ : Set (PrimeSpectrum B) := PrimeSpectrum.zeroLocus ((⨅ q ∈ S', q : Ideal B) : Set B)
    have huniv : Z₁ ∪ Z₂ = Set.univ := by
      ext p
      simp only [Set.mem_univ, iff_true, Z₁, Z₂, ← PrimeSpectrum.zeroLocus_inf,
        PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
      have hrad : m ⊓ (⨅ q ∈ S', q) ≤ nilradical B := by
        have hjac : (nilradical B).jacobson = nilradical B :=
          ‹IsJacobsonRing B›.out (Ideal.radical_isRadical (⊥ : Ideal B))
        rw [← hjac, Ideal.jacobson]
        refine le_sInf ?_
        rintro q ⟨_, hqmax⟩
        by_cases hqm' : q = m
        · subst hqm'; exact inf_le_left
        · exact inf_le_right.trans
            (biInf_le _ (Finset.mem_erase.mpr ⟨hqm', hmax_fin.mem_toFinset.mpr hqmax⟩))
      exact hrad.trans fun x ⟨t, ht⟩ => p.isPrime.mem_of_pow_mem t (ht.symm ▸ p.asIdeal.zero_mem)
    have hdisj : Disjoint Z₁ Z₂ := by
      rw [Set.disjoint_iff]
      rintro p ⟨hp1, hp2⟩
      apply p.isPrime.ne_top
      rw [eq_top_iff, ← hcop_inf]
      exact sup_le hp1 hp2
    have hne1 : Z₁.Nonempty := ⟨⟨m, hm.isPrime⟩, fun _ hx => hx⟩
    have hne2 : Z₂.Nonempty :=
      ⟨⟨m₀, hm₀_max.isPrime⟩, fun _ hx => (biInf_le (fun q : Ideal B => q) hm₀S') hx⟩
    have hcompl : Z₁ᶜ = Z₂ := by
      ext p; constructor
      · intro hp1
        exact (Set.mem_union p Z₁ Z₂ |>.mp (huniv.symm ▸ Set.mem_univ p)).resolve_left hp1
      · intro hp2 hp1; exact Set.disjoint_left.mp hdisj hp1 hp2
    have hclop : IsClopen Z₁ :=
      ⟨PrimeSpectrum.isClosed_zeroLocus _,
        isClosed_compl_iff.mp (hcompl.symm ▸ PrimeSpectrum.isClosed_zeroLocus _)⟩
    rcases isClopen_iff.mp hclop with h0 | h1
    · rcases hne1 with ⟨p, hp⟩; rw [h0] at hp; exact hp
    · rcases hne2 with ⟨p, hp⟩; exact Set.disjoint_left.mp hdisj (h1.symm ▸ Set.mem_univ p) hp
  -- Hence `m₀ = nilradical B`, so `m₀` is nilpotent
  have hm₀_nil_eq : m₀ = nilradical B := by
    have hjac : (nilradical B).jacobson = nilradical B :=
      ‹IsJacobsonRing B›.out (Ideal.radical_isRadical (⊥ : Ideal B))
    rw [← hjac, Ideal.jacobson]
    apply le_antisymm
    · refine le_sInf ?_; rintro q ⟨_, hq⟩; rw [huniq_max q hq]
    · refine sInf_le ⟨?_, hm₀_max⟩
      intro x ⟨t, ht⟩; exact hm₀_max.isPrime.mem_of_pow_mem t (ht.symm ▸ m₀.zero_mem)
  obtain ⟨N, hN⟩ := fg_nilradical_pow_eq_bot m₀ hm₀_nil_eq
  exact formallySmooth_ker_eq_bot_of_pow_eq_bot ε N hN

/-- Geometric unipotent radical of `SL₂ × SL₂` is trivial over any algebraically closed extension
`K` of a characteristic-zero field `k`. -/
lemma sl2Prod_trivial_unipotent_radical (k : Type u) [Field k] [CharZero k]
    (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
    (U : ClosedSubgroup ((sl2Prod k).baseChange K))
    (hsm : Algebra.Smooth K (((sl2Prod k).baseChange K).Coord ⧸ U.ideal))
    (hconn : ConnectedSpace (PrimeSpectrum (((sl2Prod k).baseChange K).Coord ⧸ U.ideal)))
    (hnorm : U.IsNormal) (hunip : U.IsUnipotent) :
    U.IsTrivial := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let GK := (sl2Prod k).baseChange K
  -- Group isomorphism `Points GK K ≃* SL₂(K) × SL₂(K)`
  let bcToPair : Points GK K ≃*
      (SpecialLinearGroup (Fin 2) K × SpecialLinearGroup (Fin 2) K) :=
    { toFun := fun x => ptsToPair (k := k) (R := K) ⟨restrictBaseChange (k := k) (K := K) x.hom⟩
      invFun := fun p =>
        ⟨liftBaseChange (k := k) (K := K) ((ptsToPair (k := k) (R := K)).symm p).hom⟩
      left_inv := fun x => by
        dsimp only; rw [MulEquiv.symm_apply_apply]
        exact congrArg Points.mk
          ((baseChangeEquiv (k := k) (K := K) (sl2Prod k) K).symm_apply_apply x.hom)
      right_inv := fun p => by
        have h1 : (⟨restrictBaseChange (k := k) (K := K)
            (liftBaseChange (k := k) (K := K)
              ((ptsToPair (k := k) (R := K)).symm p).hom)⟩ : Points (sl2Prod k) K) =
            (ptsToPair (k := k) (R := K)).symm p :=
          (baseChangeEquiv (k := k) (K := K) (sl2Prod k) K).right_inv
            ((ptsToPair (k := k) (R := K)).symm p)
        exact (congrArg (ptsToPair (k := k) (R := K)) h1).trans (MulEquiv.apply_symm_apply _ p)
      map_mul' := fun x y => by
        let rx : Points (sl2Prod k) K := ⟨restrictBaseChange (k := k) (K := K) x.hom⟩
        let ry : Points (sl2Prod k) K := ⟨restrictBaseChange (k := k) (K := K) y.hom⟩
        have hxy : (⟨restrictBaseChange (k := k) (K := K) (x * y).hom⟩ : Points (sl2Prod k) K) =
            rx * ry :=
          (baseChangeEquiv (k := k) (K := K) (sl2Prod k) K).apply_symm_apply (rx * ry)
        exact (congrArg (ptsToPair (k := k) (R := K)) hxy).trans (map_mul _ rx ry) }
  let N : Subgroup (SpecialLinearGroup (Fin 2) K × SpecialLinearGroup (Fin 2) K) :=
    (U.subgroup K).map bcToPair.toMonoidHom
  have : N.Normal := ⟨fun y hy g => by
    rcases hy with ⟨u, hu, rfl⟩
    exact ⟨bcToPair.symm g * u * (bcToPair.symm g)⁻¹,
      (hnorm K).conj_mem u hu (bcToPair.symm g), by simp⟩⟩
  rcases hunip with ⟨n, ρ, _, hρ_inj, hρ_ut⟩
  have hsolvU : iterDerived ( U.subgroup K) n = ⊥ :=
    unitri_iterDerived_trivial (ρ K) (hρ_inj K) (hρ_ut K)
  let eUN : U.subgroup K ≃* N := bcToPair.subgroupMap (U.subgroup K)
  have hsolvN : iterDerived N n = ⊥ := by
    have htr : ∀ d : ℕ,
        (iterDerived N d).map eUN.symm.toMonoidHom ≤ iterDerived (U.subgroup K) d := fun d => by
      induction d with
      | zero => exact le_top
      | succ d ihd =>
        change ⁅iterDerived N d, iterDerived N d⁆.map eUN.symm.toMonoidHom ≤
          ⁅iterDerived (U.subgroup K) d, iterDerived (U.subgroup K) d⁆
        rw [Subgroup.map_commutator]
        exact Subgroup.commutator_mono ihd ihd
    rw [eq_bot_iff]
    intro y hy
    have hmem : eUN.symm y ∈ (⊥ : Subgroup (U.subgroup K)) := hsolvU ▸ htr n ⟨y, hy, rfl⟩
    have h0 : eUN.symm y = 1 := Subgroup.mem_bot.mp hmem
    exact eUN.symm.injective (h0.trans (map_one eUN.symm).symm)
  have hcent := sl2Prod_normal_solvable_central N n hsolvN
  have hN_fin : Set.Finite N.carrier := by
    let S0 : Set (SpecialLinearGroup (Fin 2) K) := {1, -1}
    refine (Set.Finite.prod (Set.toFinite S0) (Set.toFinite S0)).subset ?_
    intro p hp; exact hcent p hp
  have hU_fin : Set.Finite (Set.univ : Set (GK.Coord ⧸ U.ideal →ₐ[K] K)) := by
    let toN : (GK.Coord ⧸ U.ideal →ₐ[K] K) →
        SpecialLinearGroup (Fin 2) K × SpecialLinearGroup (Fin 2) K :=
      fun φ => bcToPair ⟨φ.comp (Ideal.Quotient.mkₐ K U.ideal)⟩
    have htoN_inj : Function.Injective toN := fun φ₁ φ₂ h => by
      have h1 := congrArg Points.hom (bcToPair.injective h)
      apply AlgHom.ext; intro q; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact AlgHom.congr_fun h1 a
    have htoN_mem : ∀ φ, toN φ ∈ N.carrier := fun φ =>
      ⟨⟨φ.comp (Ideal.Quotient.mkₐ K U.ideal)⟩,
        fun a ha => by
          change φ (Ideal.Quotient.mk U.ideal a) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero],
        rfl⟩
    exact Set.Finite.of_finite_image (hN_fin.subset (by rintro _ ⟨φ, _, rfl⟩; exact htoN_mem φ))
      htoN_inj.injOn
  let ε : (GK.Coord ⧸ U.ideal) →ₐ[K] K :=
    Ideal.Quotient.liftₐ U.ideal (1 : Points GK K).hom (fun a ha => U.one_mem' K ha)
  have hker := @smooth_connected_finite_pts_trivial K (GK.Coord ⧸ U.ideal) _ _ _ _ hsm hconn
    hU_fin ε
  change U.ideal = RingHom.ker (1 : Points GK K).hom.toRingHom
  apply le_antisymm (U.one_mem' K)
  intro a ha
  have h0 : Ideal.Quotient.mk U.ideal a ∈ RingHom.ker ε.toRingHom := ha
  rw [hker, Ideal.mem_bot] at h0
  exact Ideal.Quotient.eq_zero_iff_mem.mp h0

end UnipotentRadical

section MaximalTorus

/-- Over an infinite field `K`, any element of the Laurent algebra `AddMonoidAlgebra K (Fin r → ℤ)`
that vanishes under every evaluation `(Fin r → Kˣ) → K` is zero. -/
lemma laurent_eq_zero_of_eval_zero {K : Type u} [Field K] [Infinite K] {r : ℕ}
    (p : (Fin r → ℤ) →₀ K)
    (heval : ∀ u : Fin r → Kˣ,
      p.sum (fun v c => c * ∏ i : Fin r, (u i : K) ^ (v i)) = 0) :
    p = 0 := by
  by_contra hp
  -- Shift all exponents in `p.support` to be non-negative by adding a large `M : ℕ`
  let M : ℕ := p.support.sup (fun v => Finset.univ.sup (fun i : Fin r => (v i).natAbs))
  have hnonneg : ∀ v ∈ p.support, ∀ i : Fin r, 0 ≤ v i + (M : ℤ) := by
    intro v hv i
    have h1 : (v i).natAbs ≤ Finset.univ.sup (fun j : Fin r => (v j).natAbs) :=
      Finset.le_sup (f := fun j : Fin r => (v j).natAbs) (Finset.mem_univ i)
    have h2 : (v i).natAbs ≤ M := h1.trans (Finset.le_sup (f := fun w =>
      Finset.univ.sup (fun j : Fin r => (w j).natAbs)) hv)
    omega
  let sh : (Fin r → ℤ) → (Fin r →₀ ℕ) := fun v =>
    Finsupp.equivFunOnFinite.symm (fun i => (v i + (M : ℤ)).toNat)
  let Q : MvPolynomial (Fin r) K :=
    ∑ v ∈ p.support, MvPolynomial.monomial (sh v) (p v)
  have hsh_inj : Set.InjOn sh (p.support : Set (Fin r → ℤ)) := by
    intro v₁ hv₁ v₂ hv₂ h
    ext i
    have hi : (v₁ i + (M : ℤ)).toNat = (v₂ i + (M : ℤ)).toNat :=
      congrFun (congrArg Finsupp.equivFunOnFinite h) i
    have h1 := Int.toNat_of_nonneg (hnonneg v₁ hv₁ i)
    have h2 := Int.toNat_of_nonneg (hnonneg v₂ hv₂ i)
    omega
  -- Multiply by `∏ i, X i` so `Q'` also vanishes whenever any coordinate is `0`
  let Q' : MvPolynomial (Fin r) K := (∏ i : Fin r, MvPolynomial.X i) * Q
  have hQ'_eval : ∀ x : Fin r → K, MvPolynomial.eval x Q' = 0 := by
    intro x
    simp only [Q', map_mul, map_prod, MvPolynomial.eval_X]
    by_cases hzero : ∃ i : Fin r, x i = 0
    · rcases hzero with ⟨i, hi⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, zero_mul]
    · push Not at hzero
      let u : Fin r → Kˣ := fun i => Units.mk0 (x i) (hzero i)
      have hQ_eq : MvPolynomial.eval x Q =
          (∏ i : Fin r, x i ^ M) * p.sum (fun v c => c * ∏ i : Fin r, (u i : K) ^ (v i)) := by
        have hps : p.sum (fun v c => c * ∏ i : Fin r, (u i : K) ^ (v i)) =
            ∑ v ∈ p.support, p v * ∏ i : Fin r, (u i : K) ^ (v i) := rfl
        rw [hps]
        simp only [Q, map_sum, MvPolynomial.eval_monomial, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
        have hpow : ∏ i : Fin r, x i ^ (sh v i) =
            (∏ i : Fin r, x i ^ M) * (∏ i : Fin r, (u i : K) ^ (v i)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hnn := hnonneg v hv i
          have hcast : ((sh v i : ℕ) : ℤ) = v i + (M : ℤ) := by
            have hsi : sh v i = (v i + (M : ℤ)).toNat := rfl
            rw [hsi]; exact Int.toNat_of_nonneg hnn
          rw [← zpow_natCast (x i) (sh v i), hcast, add_comm, zpow_add₀ (hzero i), zpow_natCast]
          rfl
        rw [hpow]; ring
      rw [hQ_eq, heval u, mul_zero, mul_zero]
  have hQ'0 : Q' = 0 := MvPolynomial.funext hQ'_eval
  have hprod_ne : (∏ i : Fin r, (MvPolynomial.X i : MvPolynomial (Fin r) K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => MvPolynomial.X_ne_zero i
  have hQ0 : Q = 0 := (mul_eq_zero.mp hQ'0).resolve_left hprod_ne
  obtain ⟨v₀, hv₀⟩ : p.support.Nonempty := Finsupp.support_nonempty_iff.mpr hp
  have hc0 : MvPolynomial.coeff (sh v₀) Q = 0 := by rw [hQ0]; simp
  simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hc0
  rw [Finset.sum_eq_single v₀
    (fun v hv hne => if_neg (fun he => hne (hsh_inj hv hv₀ he)))
    (fun h => False.elim (h hv₀)), if_pos rfl] at hc0
  exact (Finsupp.mem_support_iff.mp hv₀) hc0

/-- The diagonal torus `diagTorus k` is a split maximal torus of `sl2Prod k` over any
characteristic-zero field `k`. -/
lemma diagTorus_isSplitMaximalTorus (k : Type u) [Field k] [CharZero k] :
    (diagTorus k).IsSplitMaximalTorus := by
  refine ⟨diagTorus_isSplitTorus k, ?_⟩
  intro K _ _ _ T' hT' hle
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  apply le_antisymm hle
  rcases hT' with ⟨r, e, hnat⟩
  let GK := (sl2Prod k).baseChange K
  let TK := (diagTorus k).baseChange K
  -- Step 1: Every `K`-point of `T'` lies in `TK(K)` since `T'(K) ≃* (Fin r → Kˣ)` is commutative
  have hpts : ∀ t : T'.subgroup K, t.1 ∈ TK.subgroup K := by
    intro t
    have hcomm : ∀ s : TK.subgroup K, s.1 * t.1 = t.1 * s.1 := fun s => by
      let s' : T'.subgroup K := ⟨s.1, hle.trans s.2⟩
      have : s' * t = t * s' := (e K).injective (by rw [map_mul, map_mul, mul_comm])
      exact congrArg Subtype.val this
    let mkPt : SpecialLinearGroup (Fin 2) K × SpecialLinearGroup (Fin 2) K → Points GK K :=
      fun p => ⟨liftBaseChange (k := k) (K := K) ((ptsToPair (k := k) (R := K)).symm p).hom⟩
    let toPt : Points GK K → SpecialLinearGroup (Fin 2) K × SpecialLinearGroup (Fin 2) K :=
      fun x => ptsToPair (k := k) (R := K) ⟨restrictBaseChange (k := k) (K := K) x.hom⟩
    have hto_mul : ∀ x y : Points GK K, toPt (x * y) = toPt x * toPt y := fun x y => by
      let rx : Points (sl2Prod k) K := ⟨restrictBaseChange (k := k) (K := K) x.hom⟩
      let ry : Points (sl2Prod k) K := ⟨restrictBaseChange (k := k) (K := K) y.hom⟩
      have hxy : (⟨restrictBaseChange (k := k) (K := K) (x * y).hom⟩ : Points (sl2Prod k) K) =
          rx * ry := (baseChangeEquiv (sl2Prod k) K).apply_symm_apply (rx * ry)
      change ptsToPair ⟨restrictBaseChange (x * y).hom⟩ = _
      rw [hxy, map_mul]
    have hto_mk : ∀ p, toPt (mkPt p) = p := fun p => by
      have h1 : (⟨restrictBaseChange (k := k) (K := K)
          (liftBaseChange (k := k) (K := K) ((ptsToPair (k := k) (R := K)).symm p).hom)⟩ :
          Points (sl2Prod k) K) = ptsToPair.symm p :=
        (baseChangeEquiv (sl2Prod k) K).right_inv (ptsToPair.symm p)
      change ptsToPair _ = p
      rw [h1, MulEquiv.apply_symm_apply]
    let u2 : Kˣ := Units.mk0 (2 : K) (by norm_num)
    have hs_mem : ∀ v₁ v₂ : Kˣ, mkPt (diagSL v₁, diagSL v₂) ∈ TK.subgroup K := by
      intro v₁ v₂
      change Ideal.map (baseChangeInclude (sl2Prod k) K) (diagTorus k).ideal ≤ _
      rw [Ideal.map_le_iff_le_comap]
      have h1 : Ideal.span (torusGens k) ≤
          RingHom.ker
            ((ptsToPair (k := k) (R := K)).symm (diagSL v₁, diagSL v₂)).hom.toRingHom := by
        rw [mem_torus_iff, MulEquiv.apply_symm_apply]; simp [diagSL]
      intro a ha
      change liftBaseChange (k := k) (K := K) _ ((1 : K) ⊗ₜ[k] a) = 0
      exact ((Algebra.TensorProduct.lift_tmul (Algebra.ofId K K) _
        (fun _ _ => Commute.all _ _) (1 : K) a).trans
        ((congrArg (· * _) (map_one (Algebra.ofId K K))).trans (one_mul _))).trans (h1 ha)
    have hc1 := congrArg toPt (hcomm ⟨mkPt (diagSL u2, diagSL 1), hs_mem u2 1⟩)
    have hc2 := congrArg toPt (hcomm ⟨mkPt (diagSL 1, diagSL u2), hs_mem 1 u2⟩)
    rw [hto_mul, hto_mul, hto_mk] at hc1 hc2
    have hdiag_comm : ∀ m : SpecialLinearGroup (Fin 2) K,
        diagSL u2 * m = m * diagSL u2 → m.1 0 1 = 0 ∧ m.1 1 0 = 0 := by
      intro m hm
      have hm' : (diagSL u2).1 * m.1 = m.1 * (diagSL u2).1 := congrArg Subtype.val hm
      have hu2 : ((u2 : Kˣ) : K) = 2 := rfl
      have hu2i : ((u2⁻¹ : Kˣ) : K) = (2 : K)⁻¹ := Units.val_inv_eq_inv_val u2
      rw [diagSL_val, hu2, hu2i] at hm'
      conv_lhs at hm' => arg 2; rw [mat2_eta m.1]
      conv_rhs at hm' => arg 1; rw [mat2_eta m.1]
      rw [mat2_mul, mat2_mul] at hm'
      have h01 := congrFun (congrFun hm' 0) 1; dsimp at h01
      have h10 := congrFun (congrFun hm' 1) 0; dsimp at h10
      have h301 : ((3 : K) / 2) * m.1 0 1 = 0 := by linear_combination h01
      have h310 : ((3 : K) / 2) * m.1 1 0 = 0 := by linear_combination -h10
      exact ⟨(mul_eq_zero.mp h301).resolve_left (by norm_num),
        (mul_eq_zero.mp h310).resolve_left (by norm_num)⟩
    have hd1 := hdiag_comm (toPt t.1).1 (congrArg Prod.fst hc1)
    have hd2 := hdiag_comm (toPt t.1).2 (congrArg Prod.snd hc2)
    change Ideal.map (baseChangeInclude (sl2Prod k) K) (diagTorus k).ideal ≤ _
    rw [Ideal.map_le_iff_le_comap]
    have hmem : Ideal.span (torusGens k) ≤
        RingHom.ker (restrictBaseChange (k := k) (K := K) t.1.hom).toRingHom :=
      (mem_torus_iff (k := k) (R := K) ⟨restrictBaseChange t.1.hom⟩).mpr
        ⟨hd1.1, hd1.2, hd2.1, hd2.2⟩
    intro a ha
    exact hmem ha
  -- Step 2: Yoneda injection `GK.Coord ⧸ T'.ideal →ₐ[K] AddMonoidAlgebra K (Fin r → ℤ)`
  let B' := GK.Coord ⧸ T'.ideal
  let L : Type u := AddMonoidAlgebra K (Fin r → ℤ)
  let w : Fin r → Lˣ := fun i =>
    { val := AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : K)
      inv := AddMonoidAlgebra.single (Pi.single i (-1 : ℤ)) (1 : K)
      val_inv := by
        rw [AddMonoidAlgebra.single_mul_single, one_mul, ← Pi.single_add, add_neg_cancel,
          Pi.single_zero]; rfl
      inv_val := by
        rw [AddMonoidAlgebra.single_mul_single, one_mul, ← Pi.single_add, neg_add_cancel,
          Pi.single_zero]; rfl }
  let univL : T'.subgroup L := (e L).symm w
  let Ψ : B' →ₐ[K] L := Ideal.Quotient.liftₐ T'.ideal univL.1.hom (fun a ha => univL.2 ha)
  let idB : T'.subgroup B' := ⟨⟨Ideal.Quotient.mkₐ K T'.ideal⟩, fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.mpr ha⟩
  let uB : Fin r → B'ˣ := e B' idB
  let monB : Multiplicative (Fin r → ℤ) →* B' :=
    { toFun := fun v => ((∏ i : Fin r, (uB i) ^ (Multiplicative.toAdd v i) : B'ˣ) : B')
      map_one' := by
        have h0 : ∀ i : Fin r, Multiplicative.toAdd (1 : Multiplicative (Fin r → ℤ)) i = 0 :=
          fun _ => rfl
        simp [h0]
      map_mul' := fun v₁ v₂ => by
        have ha : ∀ i : Fin r, Multiplicative.toAdd (v₁ * v₂) i =
            Multiplicative.toAdd v₁ i + Multiplicative.toAdd v₂ i := fun _ => rfl
        have hp : (∏ i : Fin r, (uB i) ^ (Multiplicative.toAdd v₁ i + Multiplicative.toAdd v₂ i)) =
            (∏ i : Fin r, (uB i) ^ (Multiplicative.toAdd v₁ i)) *
              (∏ i : Fin r, (uB i) ^ (Multiplicative.toAdd v₂ i)) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ => _root_.zpow_add (uB i) _ _
        simp only [ha, hp, Units.val_mul] }
  let Φ' : L →ₐ[K] B' :=
    { toRingHom :=
        AddMonoidAlgebra.liftNCRingHom (algebraMap K B') monB (fun _ _ => Commute.all _ _)
      commutes' := fun c => by
        change AddMonoidAlgebra.liftNC (algebraMap K B') monB (AddMonoidAlgebra.single 0 c) =
          algebraMap K B' c
        rw [AddMonoidAlgebra.liftNC_single]
        change algebraMap K B' c * monB 1 = algebraMap K B' c
        rw [map_one, mul_one] }
  have hΦ'_w : ∀ i : Fin r, Φ' (w i : L) = (uB i : B') := fun i => by
    change AddMonoidAlgebra.liftNC (algebraMap K B') monB
      (AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : K)) = _
    rw [AddMonoidAlgebra.liftNC_single]
    have h1 : ((algebraMap K B' : K →+ B') 1) = 1 := map_one (algebraMap K B')
    rw [h1, one_mul]
    change ((∏ j : Fin r, (uB j) ^ ((Pi.single i (1 : ℤ) : Fin r → ℤ) j) : B'ˣ) : B') =
      (uB i : B')
    congr 1
    rw [Finset.prod_eq_single i
      (fun j _ hji => by rw [Pi.single_eq_of_ne hji, zpow_zero])
      (fun hi => False.elim (hi (Finset.mem_univ i))), Pi.single_eq_same, zpow_one]
  have hmap_eq : T'.map Φ' univL = idB := by
    apply (e B').injective
    funext i; apply Units.ext
    rw [hnat L B' Φ' univL i]
    change Φ' ((e L ((e L).symm w) i : L)) = (uB i : B')
    rw [MulEquiv.apply_symm_apply, hΦ'_w]
  have hΦΨ : Φ'.comp Ψ = AlgHom.id K B' := by
    apply AlgHom.ext; intro q; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact AlgHom.congr_fun (congrArg (fun t : T'.subgroup B' => t.1.hom) hmap_eq) a
  -- Evaluate `Ψ (mk a)` for any `a ∈ TK.ideal` at every `u : Fin r → Kˣ`
  intro a ha
  have hΨ0 : Ψ (Ideal.Quotient.mk T'.ideal a) = 0 := by
    have hex_fs : ∀ q : L, ∃ f : (Fin r → ℤ) →₀ K,
        q = f.sum AddMonoidAlgebra.single := fun q => by
      induction q using AddMonoidAlgebra.induction_on with
      | of v =>
        exact ⟨Finsupp.single v 1,
          (Finsupp.sum_single_index (AddMonoidAlgebra.single_zero _)).symm⟩
      | add q₁ q₂ h₁ h₂ =>
        rcases h₁ with ⟨f₁, rfl⟩; rcases h₂ with ⟨f₂, rfl⟩
        exact ⟨f₁ + f₂, (Finsupp.sum_add_index' (fun _ => AddMonoidAlgebra.single_zero _)
          (fun _ _ _ => AddMonoidAlgebra.single_add _ _ _)).symm⟩
      | smul c q hq =>
        rcases hq with ⟨f, rfl⟩
        refine ⟨c • f, ?_⟩
        rw [Finsupp.smul_sum, Finsupp.sum_smul_index' (fun _ => AddMonoidAlgebra.single_zero _)]
        refine Finset.sum_congr rfl fun v _ => ?_
        exact AddMonoidAlgebra.smul_single' c v (f v)
    rcases hex_fs (Ψ (Ideal.Quotient.mk T'.ideal a)) with ⟨pf, hpf⟩
    suffices hpf0 : pf = 0 by rw [hpf, hpf0]; simp
    apply laurent_eq_zero_of_eval_zero pf
    intro u
    let monK : Multiplicative (Fin r → ℤ) →* K :=
      { toFun := fun v => ((∏ i : Fin r, (u i) ^ (Multiplicative.toAdd v i) : Kˣ) : K)
        map_one' := by
          have h0 : ∀ i : Fin r, Multiplicative.toAdd (1 : Multiplicative (Fin r → ℤ)) i = 0 :=
            fun _ => rfl
          simp [h0]
        map_mul' := fun v₁ v₂ => by
          have ha : ∀ i : Fin r, Multiplicative.toAdd (v₁ * v₂) i =
              Multiplicative.toAdd v₁ i + Multiplicative.toAdd v₂ i := fun _ => rfl
          have hp : (∏ i : Fin r, (u i) ^ (Multiplicative.toAdd v₁ i + Multiplicative.toAdd v₂ i)) =
              (∏ i : Fin r, (u i) ^ (Multiplicative.toAdd v₁ i)) *
                (∏ i : Fin r, (u i) ^ (Multiplicative.toAdd v₂ i)) := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun i _ => _root_.zpow_add (u i) _ _
          simp only [ha, hp, Units.val_mul] }
    let evU : L →ₐ[K] K :=
      { toRingHom :=
        AddMonoidAlgebra.liftNCRingHom (RingHom.id K) monK (fun _ _ => Commute.all _ _)
        commutes' := fun c => by
          change AddMonoidAlgebra.liftNC (RingHom.id K) monK (AddMonoidAlgebra.single 0 c) = c
          rw [AddMonoidAlgebra.liftNC_single]
          change c * monK 1 = c
          rw [map_one, mul_one] }
    have hev_eq : pf.sum (fun v c => c * ∏ i : Fin r, (u i : K) ^ (v i)) =
        evU (pf.sum AddMonoidAlgebra.single) := by
      change (∑ v ∈ pf.support, pf v * ∏ i : Fin r, (u i : K) ^ (v i)) =
        evU (∑ v ∈ pf.support, AddMonoidAlgebra.single v (pf v))
      rw [map_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hrhs : evU (AddMonoidAlgebra.single v (pf v)) =
          pf v * ((∏ i : Fin r, (u i) ^ (v i) : Kˣ) : K) := by
        change AddMonoidAlgebra.liftNC (RingHom.id K) monK (AddMonoidAlgebra.single v (pf v)) = _
        rw [AddMonoidAlgebra.liftNC_single]; rfl
      rw [hrhs]; congr 1; push_cast; rfl
    rw [hev_eq, ← hpf]
    change (T'.map evU univL).1.hom a = 0
    exact hpts (T'.map evU univL) ha
  have hmk0 : Ideal.Quotient.mk T'.ideal a = 0 := by
    have := AlgHom.congr_fun hΦΨ (Ideal.Quotient.mk T'.ideal a)
    simp only [AlgHom.comp_apply, AlgHom.id_apply, hΨ0, map_zero] at this
    exact this.symm
  exact Ideal.Quotient.eq_zero_iff_mem.mp hmk0

end MaximalTorus

section Counterexample

/-- Build a group-scheme automorphism of `sl2Prod k` from a functorial group automorphism of
`SL₂(R) × SL₂(R)`. -/
noncomputable def mkSl2ProdAutInvHom {k : Type u} [Field k]
    (F : ∀ (R : Type u) [CommRing R] [Algebra k R],
      SpecialLinearGroup (Fin 2) R × SpecialLinearGroup (Fin 2) R →*
        SpecialLinearGroup (Fin 2) R × SpecialLinearGroup (Fin 2) R) :
    SL2ProdCoord k →ₐ[k] SL2ProdCoord k :=
  (sl2ProdPtsEquiv k (SL2ProdCoord k)).symm
    (F (SL2ProdCoord k) (sl2ProdPtsEquiv k (SL2ProdCoord k) (AlgHom.id k (SL2ProdCoord k))))

lemma mkSl2ProdAutInvHom_comp {k : Type u} [Field k]
    (F : ∀ (R : Type u) [CommRing R] [Algebra k R],
      SpecialLinearGroup (Fin 2) R × SpecialLinearGroup (Fin 2) R →*
        SpecialLinearGroup (Fin 2) R × SpecialLinearGroup (Fin 2) R)
    (hnat : ∀ (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
      (f : R →ₐ[k] S) p,
      F S (SpecialLinearGroup.map f.toRingHom p.1, SpecialLinearGroup.map f.toRingHom p.2) =
        (SpecialLinearGroup.map f.toRingHom (F R p).1,
         SpecialLinearGroup.map f.toRingHom (F R p).2))
    (R : Type u) [CommRing R] [Algebra k R] (x : SL2ProdCoord k →ₐ[k] R) :
    sl2ProdPtsEquiv k R (x.comp (mkSl2ProdAutInvHom F)) = F R (sl2ProdPtsEquiv k R x) := by
  let A := SL2ProdCoord k
  let idPair := sl2ProdPtsEquiv k A (AlgHom.id k A)
  rw [mkSl2ProdAutInvHom, map_sl2_pair, (sl2ProdPtsEquiv k A).apply_symm_apply,
    ← hnat A R x idPair, ← map_sl2_pair, AlgHom.comp_id]

noncomputable def mkSl2ProdAut {k : Type u} [Field k]
    (F F_inv : ∀ (R : Type u) [CommRing R] [Algebra k R],
      SpecialLinearGroup (Fin 2) R × SpecialLinearGroup (Fin 2) R →*
        SpecialLinearGroup (Fin 2) R × SpecialLinearGroup (Fin 2) R)
    (hleft : ∀ (R : Type u) [CommRing R] [Algebra k R] p, F_inv R (F R p) = p)
    (hright : ∀ (R : Type u) [CommRing R] [Algebra k R] p, F R (F_inv R p) = p)
    (hnat : ∀ (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
      (f : R →ₐ[k] S) p,
      F S (SpecialLinearGroup.map f.toRingHom p.1, SpecialLinearGroup.map f.toRingHom p.2) =
        (SpecialLinearGroup.map f.toRingHom (F R p).1,
         SpecialLinearGroup.map f.toRingHom (F R p).2)) :
    GroupAut (sl2Prod k) where
  algEquiv := AlgEquiv.ofAlgHom (mkSl2ProdAutInvHom F_inv) (mkSl2ProdAutInvHom F)
    (by
      have hnat_inv : ∀ (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
          (f : R →ₐ[k] S) p,
          F_inv S (SpecialLinearGroup.map f.toRingHom p.1,
            SpecialLinearGroup.map f.toRingHom p.2) =
            (SpecialLinearGroup.map f.toRingHom (F_inv R p).1,
             SpecialLinearGroup.map f.toRingHom (F_inv R p).2) := fun R S _ _ _ _ f p =>
        Function.LeftInverse.injective (hleft S) (by
          have h1 := hnat R S f (F_inv R p); rw [hright R] at h1; rw [h1, hright S])
      apply (sl2ProdPtsEquiv k (SL2ProdCoord k)).injective
      change sl2ProdPtsEquiv k _ ((mkSl2ProdAutInvHom F_inv).comp (mkSl2ProdAutInvHom F)) = _
      rw [mkSl2ProdAutInvHom_comp F hnat, mkSl2ProdAutInvHom,
        (sl2ProdPtsEquiv k _).apply_symm_apply, hright _]; rfl)
    (by
      have hnat_inv : ∀ (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
          (f : R →ₐ[k] S) p,
          F_inv S (SpecialLinearGroup.map f.toRingHom p.1,
            SpecialLinearGroup.map f.toRingHom p.2) =
            (SpecialLinearGroup.map f.toRingHom (F_inv R p).1,
             SpecialLinearGroup.map f.toRingHom (F_inv R p).2) := fun R S _ _ _ _ f p =>
        Function.LeftInverse.injective (hleft S) (by
          have h1 := hnat R S f (F_inv R p); rw [hright R] at h1; rw [h1, hright S])
      apply (sl2ProdPtsEquiv k (SL2ProdCoord k)).injective
      change sl2ProdPtsEquiv k _ ((mkSl2ProdAutInvHom F).comp (mkSl2ProdAutInvHom F_inv)) = _
      rw [mkSl2ProdAutInvHom_comp F_inv hnat_inv, mkSl2ProdAutInvHom,
        (sl2ProdPtsEquiv k _).apply_symm_apply, hleft _]; rfl)
  act_mul' := fun R _ _ x y => by
    apply (ptsToPair (k := k) (R := R)).injective
    have hx : ptsToPair (k := k) (R := R) ⟨x.hom.comp (mkSl2ProdAutInvHom F)⟩ =
        F R (ptsToPair x) := mkSl2ProdAutInvHom_comp F hnat R x.hom
    have hy : ptsToPair (k := k) (R := R) ⟨y.hom.comp (mkSl2ProdAutInvHom F)⟩ =
        F R (ptsToPair y) := mkSl2ProdAutInvHom_comp F hnat R y.hom
    have hxy : ptsToPair (k := k) (R := R) ⟨(x * y).hom.comp (mkSl2ProdAutInvHom F)⟩ =
        F R (ptsToPair (x * y)) := mkSl2ProdAutInvHom_comp F hnat R (x * y).hom
    change ptsToPair (k := k) (R := R) ⟨(x * y).hom.comp (mkSl2ProdAutInvHom F)⟩ =
      ptsToPair (k := k) (R := R)
        ((⟨x.hom.comp (mkSl2ProdAutInvHom F)⟩ : Points (sl2Prod k) R) *
          ⟨y.hom.comp (mkSl2ProdAutInvHom F)⟩)
    rw [hxy, map_mul, map_mul, map_mul, hx, hy]

lemma mkSl2ProdAut_act {k : Type u} [Field k]
    (F F_inv : ∀ (R : Type u) [CommRing R] [Algebra k R],
      SpecialLinearGroup (Fin 2) R × SpecialLinearGroup (Fin 2) R →*
        SpecialLinearGroup (Fin 2) R × SpecialLinearGroup (Fin 2) R)
    (hleft : ∀ (R : Type u) [CommRing R] [Algebra k R] p, F_inv R (F R p) = p)
    (hright : ∀ (R : Type u) [CommRing R] [Algebra k R] p, F R (F_inv R p) = p)
    (hnat : ∀ (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
      (f : R →ₐ[k] S) p,
      F S (SpecialLinearGroup.map f.toRingHom p.1, SpecialLinearGroup.map f.toRingHom p.2) =
        (SpecialLinearGroup.map f.toRingHom (F R p).1,
         SpecialLinearGroup.map f.toRingHom (F R p).2))
    (R : Type u) [CommRing R] [Algebra k R] (x : Points (sl2Prod k) R) :
    ptsToPair ((mkSl2ProdAut F F_inv hleft hright hnat).act R x) = F R (ptsToPair x) :=
  mkSl2ProdAutInvHom_comp F hnat R x.hom

lemma groupAut_eq_of_act {k : Type u} [Field k] {φ ψ : GroupAut (sl2Prod k)}
    (h : ∀ (R : Type u) [CommRing R] [Algebra k R] (x : Points (sl2Prod k) R),
      φ.act R x = ψ.act R x) : φ = ψ := by
  rcases φ with ⟨eφ, hφ⟩
  rcases ψ with ⟨eψ, hψ⟩
  have hsymm : eφ.symm = eψ.symm := by
    apply AlgEquiv.ext
    intro a
    have h1 := congrArg Points.hom (h (sl2Prod k).Coord ⟨AlgHom.id k (sl2Prod k).Coord⟩)
    exact AlgHom.congr_fun h1 a
  have heq : eφ = eψ := AlgEquiv.symm_bijective.injective hsymm
  subst heq; rfl

/-- Conjugation as a group endomorphism of `SL₂(R)`. -/
def conjSL {R : Type u} [CommRing R] (g : SpecialLinearGroup (Fin 2) R) :
    SpecialLinearGroup (Fin 2) R →* SpecialLinearGroup (Fin 2) R where
  toFun x := g * x * g⁻¹
  map_one' := by simp
  map_mul' x y := by simp [mul_assoc]

/-- Universe-polymorphic disproof of MathOverflow 160470: over `k = AlgebraicClosure (ULift ℚ)`,
`G = SL₂ × SL₂` with diagonal split maximal torus `T ≅ 𝔾_m²` and `T`-preserving involution
`θ = (Ad(diag(i, -i)), Ad([[0, i], [i, 0]]))` admits no splitting `s : Out(G, θ) →* Aut(G, θ)`
whose image preserves `T`. -/
lemma sl2_map_mat2 {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (a b c d : R) (h : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) R).det = 1) :
    (SpecialLinearGroup.map f ⟨!![a, b; c, d], h⟩).1 = !![f a, f b; f c, f d] :=
  mat2_ext rfl rfl rfl rfl

lemma sl2_map_neg_mat2 {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (a b c d : R) (h : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) R).det = 1) :
    (SpecialLinearGroup.map f (-⟨!![a, b; c, d], h⟩)).1 = !![-f a, -f b; -f c, -f d] :=
  mat2_ext (map_neg f a) (map_neg f b) (map_neg f c) (map_neg f d)

lemma mo160470_false_of_field (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (hmain : type_of% @OMA.S_mo_160470.main.{u}) : False := by
  let G : AffineGroupScheme.{u} k := sl2Prod k
  let T : ClosedSubgroup G := diagTorus k
  have hRed : IsSplitReductive G T :=
    ⟨sl2Prod_smooth k, sl2Prod_geomIntegral k, sl2Prod_trivial_unipotent_radical k,
      diagTorus_isSplitMaximalTorus k⟩
  -- Choose `im ∈ k` with `im ^ 2 = -1` and `sv ∈ k` with `sv ^ 2 = -(2⁻¹)`
  obtain ⟨im, him⟩ : ∃ im : k, im ^ 2 = -1 := by
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C (-1 : k))
      (by rw [Polynomial.degree_X_pow_sub_C (by norm_num)]; norm_num)
    exact ⟨r, sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hr)⟩
  obtain ⟨sv, hsv⟩ : ∃ sv : k, sv ^ 2 = -(2 : k)⁻¹ := by
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C (-(2 : k)⁻¹))
      (by rw [Polynomial.degree_X_pow_sub_C (by norm_num)]; norm_num)
    exact ⟨r, sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hr)⟩
  let dM : SpecialLinearGroup (Fin 2) k :=
    ⟨!![im, 0; 0, -im], by simp [det_fin_two_of]; linear_combination -him⟩
  let wM : SpecialLinearGroup (Fin 2) k :=
    ⟨!![0, im; im, 0], by simp [det_fin_two_of]; linear_combination -him⟩
  let hM : SpecialLinearGroup (Fin 2) k :=
    ⟨!![sv, sv; sv, -sv], by
      simp only [det_fin_two_of]
      have : sv * -sv - sv * sv = -2 * sv ^ 2 := by ring
      rw [this, hsv]; norm_num⟩
  have hd_sq : dM * dM = -1 := Subtype.ext (by
    rw [sl2_val_mul, sl2_val_neg, sl2_val_one]; dsimp only [dM]; rw [mat2_mul]
    exact mat2_ext (by dsimp; linear_combination him) (by dsimp; ring)
      (by dsimp; ring) (by dsimp; linear_combination him))
  have hw_sq : wM * wM = -1 := Subtype.ext (by
    rw [sl2_val_mul, sl2_val_neg, sl2_val_one]; dsimp only [wM]; rw [mat2_mul]
    exact mat2_ext (by dsimp; linear_combination him) (by dsimp; ring)
      (by dsimp; ring) (by dsimp; linear_combination him))
  have hh_sq : hM * hM = -1 := Subtype.ext (by
    rw [sl2_val_mul, sl2_val_neg, sl2_val_one]; dsimp only [hM]; rw [mat2_mul]
    exact mat2_ext (by dsimp; linear_combination (2 : k) * hsv) (by dsimp; ring)
      (by dsimp; ring) (by dsimp; linear_combination (2 : k) * hsv))
  have hinv_of_sq : ∀ m : SpecialLinearGroup (Fin 2) k, m * m = -1 → m⁻¹ = -m := fun m hm => by
    apply mul_left_cancel (a := m); rw [mul_inv_cancel]; refine Subtype.ext ?_
    have hv : m.1 * m.1 = -1 := congrArg Subtype.val hm
    change (1 : Matrix (Fin 2) (Fin 2) k) = m.1 * (-m.1)
    rw [mul_neg, hv, neg_neg]
  have hd_inv : dM⁻¹ = -dM := hinv_of_sq dM hd_sq
  have hw_inv : wM⁻¹ = -wM := hinv_of_sq wM hw_sq
  have hh_inv : hM⁻¹ = -hM := hinv_of_sq hM hh_sq
  have hh_neg : (-hM).1 = !![-sv, -sv; -sv, sv] :=
    mat2_ext rfl rfl rfl (by change -(-sv) = sv; ring)
  have hconj_dw : hM * dM * hM⁻¹ = wM := Subtype.ext (by
    rw [hh_inv, sl2_val_mul, sl2_val_mul, hh_neg]; dsimp only [hM, dM, wM]
    rw [mat2_mul, mat2_mul]
    exact mat2_ext (by dsimp; ring) (by dsimp; linear_combination -(2 : k) * im * hsv)
      (by dsimp; linear_combination -(2 : k) * im * hsv) (by dsimp; ring))
  have hconj_wd : hM * wM * hM⁻¹ = dM := Subtype.ext (by
    rw [hh_inv, sl2_val_mul, sl2_val_mul, hh_neg]; dsimp only [hM, dM, wM]
    rw [mat2_mul, mat2_mul]
    exact mat2_ext (by dsimp; linear_combination -(2 : k) * im * hsv) (by dsimp; ring)
      (by dsimp; ring) (by dsimp; linear_combination (2 : k) * im * hsv))
  have hconj_neg1 : ∀ {R : Type u} [CommRing R] (g x : SpecialLinearGroup (Fin 2) R),
      g * g = -1 → g * (g * x * g⁻¹) * g⁻¹ = x := by
    intro R _ g x hgg
    have h1 : g * g * x * (g * g)⁻¹ = x := by
      have hg2 : g.1 * g.1 = -1 := congrArg Subtype.val hgg
      have hgi2 : ((g * g)⁻¹).1 = -1 := by
        have hmul : (g * g).1 * ((g * g)⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel (g * g))
        change (g.1 * g.1) * ((g * g)⁻¹).1 = 1 at hmul
        rw [hg2, neg_one_mul, neg_eq_iff_eq_neg] at hmul; exact hmul
      apply Subtype.ext
      change (g.1 * g.1) * x.1 * ((g * g)⁻¹).1 = x.1
      rw [hg2, hgi2]; simp
    simpa [mul_assoc, _root_.mul_inv_rev] using h1
  -- Build `θ = (Ad(dM), Ad(wM)) ∈ Aut(G)` (involution stabilizing `T`)
  let Fθ : ∀ (R : Type u) [CommRing R] [Algebra k R],
      SpecialLinearGroup (Fin 2) R × SpecialLinearGroup (Fin 2) R →*
        SpecialLinearGroup (Fin 2) R × SpecialLinearGroup (Fin 2) R :=
    fun R _ _ => (conjSL (SpecialLinearGroup.map (algebraMap k R) dM)).prodMap
      (conjSL (SpecialLinearGroup.map (algebraMap k R) wM))
  have hFθ_inv : ∀ (R : Type u) [CommRing R] [Algebra k R] p, Fθ R (Fθ R p) = p := by
    intro R _ _ ⟨x, y⟩
    have hdR : SpecialLinearGroup.map (algebraMap k R) dM *
        SpecialLinearGroup.map (algebraMap k R) dM = -1 := by
      rw [← map_mul, hd_sq]; apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;> simp
    have hwR : SpecialLinearGroup.map (algebraMap k R) wM *
        SpecialLinearGroup.map (algebraMap k R) wM = -1 := by
      rw [← map_mul, hw_sq]; apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;> simp
    exact Prod.ext (hconj_neg1 _ x hdR) (hconj_neg1 _ y hwR)
  have hFθ_nat : ∀ (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
      (f : R →ₐ[k] S) p,
      Fθ S (SpecialLinearGroup.map f.toRingHom p.1, SpecialLinearGroup.map f.toRingHom p.2) =
        (SpecialLinearGroup.map f.toRingHom (Fθ R p).1,
         SpecialLinearGroup.map f.toRingHom (Fθ R p).2) := by
    intro R S _ _ _ _ f ⟨x, y⟩
    have hcomp : ∀ m : SpecialLinearGroup (Fin 2) k,
        SpecialLinearGroup.map f.toRingHom (SpecialLinearGroup.map (algebraMap k R) m) =
          SpecialLinearGroup.map (algebraMap k S) m := fun m => by
      apply Subtype.ext; ext a b; simp [f.commutes]
    apply Prod.ext
    · change conjSL _ (SpecialLinearGroup.map f.toRingHom x) =
        SpecialLinearGroup.map f.toRingHom (conjSL _ x)
      simp only [conjSL, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, map_inv, hcomp]
    · change conjSL _ (SpecialLinearGroup.map f.toRingHom y) =
        SpecialLinearGroup.map f.toRingHom (conjSL _ y)
      simp only [conjSL, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, map_inv, hcomp]
  obtain ⟨θ, hθ_act⟩ : ∃ θ : GroupAut G,
      ∀ (R : Type u) [CommRing R] [Algebra k R] (x : Points G R),
        ptsToPair (θ.act R x) = Fθ R (ptsToPair x) :=
    ⟨mkSl2ProdAut Fθ Fθ hFθ_inv hFθ_inv hFθ_nat,
      mkSl2ProdAut_act Fθ Fθ hFθ_inv hFθ_inv hFθ_nat⟩
  -- Verify `T.IsInvariant θ`
  have hθT : T.IsInvariant θ := by
    intro R _ _ x
    have hdir : ∀ y : Points G R, y ∈ T.subgroup R → θ.act R y ∈ T.subgroup R := by
      intro y hy
      change Ideal.span (torusGens k) ≤ _ at hy ⊢
      rw [mem_torus_iff] at hy ⊢
      rw [hθ_act]
      let iR : R := algebraMap k R im
      have hdR_v : (SpecialLinearGroup.map (algebraMap k R) dM).1 = !![iR, 0; 0, -iR] := by
        rw [sl2_map_mat2]
        exact mat2_ext rfl (by dsimp; exact map_zero _) (by dsimp; exact map_zero _)
          (by dsimp; exact map_neg _ im)
      have hdiR_v : ((SpecialLinearGroup.map (algebraMap k R) dM)⁻¹).1 = !![-iR, 0; 0, iR] := by
        rw [← map_inv, hd_inv, sl2_map_neg_mat2]
        exact mat2_ext rfl (by dsimp; simp) (by dsimp; simp)
          (by dsimp; rw [map_neg, neg_neg])
      have hwR_v : (SpecialLinearGroup.map (algebraMap k R) wM).1 = !![0, iR; iR, 0] := by
        rw [sl2_map_mat2]
        exact mat2_ext (by dsimp; exact map_zero _) rfl rfl (by dsimp; exact map_zero _)
      have hwiR_v : ((SpecialLinearGroup.map (algebraMap k R) wM)⁻¹).1 = !![0, -iR; -iR, 0] := by
        rw [← map_inv, hw_inv, sl2_map_neg_mat2]
        exact mat2_ext (by dsimp; simp) rfl rfl (by dsimp; simp)
      rcases hy with ⟨h1, h2, h3, h4⟩
      have hy1 : (ptsToPair y).1.1 = !![(ptsToPair y).1.1 0 0, 0; 0, (ptsToPair y).1.1 1 1] :=
        mat2_ext rfl h1 h2 rfl
      have hy2 : (ptsToPair y).2.1 = !![(ptsToPair y).2.1 0 0, 0; 0, (ptsToPair y).2.1 1 1] :=
        mat2_ext rfl h3 h4 rfl
      have hm1 : ((Fθ R (ptsToPair y)).1).1 =
          !![iR, 0; 0, -iR] * !![(ptsToPair y).1.1 0 0, 0; 0, (ptsToPair y).1.1 1 1] *
            !![-iR, 0; 0, iR] := by
        change ((SpecialLinearGroup.map (algebraMap k R) dM) * (ptsToPair y).1 *
          (SpecialLinearGroup.map (algebraMap k R) dM)⁻¹).1 = _
        rw [sl2_val_mul, sl2_val_mul, hdR_v, hdiR_v, ← hy1]
      have hm2 : ((Fθ R (ptsToPair y)).2).1 =
          !![0, iR; iR, 0] * !![(ptsToPair y).2.1 0 0, 0; 0, (ptsToPair y).2.1 1 1] *
            !![0, -iR; -iR, 0] := by
        change ((SpecialLinearGroup.map (algebraMap k R) wM) * (ptsToPair y).2 *
          (SpecialLinearGroup.map (algebraMap k R) wM)⁻¹).1 = _
        rw [sl2_val_mul, sl2_val_mul, hwR_v, hwiR_v, ← hy2]
      rw [hm1, hm2, mat2_mul, mat2_mul, mat2_mul, mat2_mul]
      exact ⟨by dsimp; ring, by dsimp; ring, by dsimp; ring, by dsimp; ring⟩
    refine ⟨hdir x, fun hx => ?_⟩
    have hinv : θ.act R (θ.act R x) = x :=
      ptsToPair.injective (by rw [hθ_act, hθ_act, hFθ_inv])
    exact hinv ▸ hdir (θ.act R x) hx
  -- Build outer automorphism `φ₀(X, Y) = (Ad(hM) Y, Ad(hM) X)` commuting with `θ`
  let Fφ : ∀ (R : Type u) [CommRing R] [Algebra k R],
      SpecialLinearGroup (Fin 2) R × SpecialLinearGroup (Fin 2) R →*
        SpecialLinearGroup (Fin 2) R × SpecialLinearGroup (Fin 2) R :=
    fun R _ _ =>
      { toFun := fun p =>
          (conjSL (SpecialLinearGroup.map (algebraMap k R) hM) p.2,
           conjSL (SpecialLinearGroup.map (algebraMap k R) hM) p.1)
        map_one' := by simp
        map_mul' := fun p q => by simp [Prod.mul_def, map_mul] }
  have hFφ_inv : ∀ (R : Type u) [CommRing R] [Algebra k R] p, Fφ R (Fφ R p) = p := by
    intro R _ _ ⟨x, y⟩
    have hhR : SpecialLinearGroup.map (algebraMap k R) hM *
        SpecialLinearGroup.map (algebraMap k R) hM = -1 := by
      rw [← map_mul, hh_sq]; apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;> simp
    exact Prod.ext (hconj_neg1 _ x hhR) (hconj_neg1 _ y hhR)
  have hFφ_nat : ∀ (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
      (f : R →ₐ[k] S) p,
      Fφ S (SpecialLinearGroup.map f.toRingHom p.1, SpecialLinearGroup.map f.toRingHom p.2) =
        (SpecialLinearGroup.map f.toRingHom (Fφ R p).1,
         SpecialLinearGroup.map f.toRingHom (Fφ R p).2) := by
    intro R S _ _ _ _ f ⟨x, y⟩
    have hcomp : SpecialLinearGroup.map f.toRingHom (SpecialLinearGroup.map (algebraMap k R) hM) =
        SpecialLinearGroup.map (algebraMap k S) hM := by
      apply Subtype.ext; ext a b; simp [f.commutes]
    apply Prod.ext <;>
      simp only [Fφ, conjSL, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, map_inv, hcomp]
  obtain ⟨φ₀, hφ_act⟩ : ∃ φ₀ : GroupAut G,
      ∀ (R : Type u) [CommRing R] [Algebra k R] (x : Points G R),
        ptsToPair (φ₀.act R x) = Fφ R (ptsToPair x) :=
    ⟨mkSl2ProdAut Fφ Fφ hFφ_inv hFφ_inv hFφ_nat,
      mkSl2ProdAut_act Fφ Fφ hFφ_inv hFφ_inv hFφ_nat⟩
  have hφθ : φ₀ * θ = θ * φ₀ := by
    apply groupAut_eq_of_act
    intro R _ _ x
    apply ptsToPair.injective
    change ptsToPair (φ₀.act R (θ.act R x)) = ptsToPair (θ.act R (φ₀.act R x))
    rw [hφ_act, hθ_act, hθ_act, hφ_act]
    rcases ptsToPair x with ⟨m₁, m₂⟩
    let dR := SpecialLinearGroup.map (algebraMap k R) dM
    let wR := SpecialLinearGroup.map (algebraMap k R) wM
    let hR := SpecialLinearGroup.map (algebraMap k R) hM
    have hhd : hR * dR = wR * hR := by
      have := congrArg (SpecialLinearGroup.map (algebraMap k R)) (eq_mul_of_mul_inv_eq hconj_dw)
      simpa [map_mul, hR, dR, wR] using this
    have hhw : hR * wR = dR * hR := by
      have := congrArg (SpecialLinearGroup.map (algebraMap k R)) (eq_mul_of_mul_inv_eq hconj_wd)
      simpa [map_mul, hR, dR, wR] using this
    have hhdi : dR⁻¹ * hR⁻¹ = hR⁻¹ * wR⁻¹ := by
      rw [← _root_.mul_inv_rev, ← _root_.mul_inv_rev, hhd]
    have hhwi : wR⁻¹ * hR⁻¹ = hR⁻¹ * dR⁻¹ := by
      rw [← _root_.mul_inv_rev, ← _root_.mul_inv_rev, hhw]
    apply Prod.ext
    · change hR * (wR * m₂ * wR⁻¹) * hR⁻¹ = dR * (hR * m₂ * hR⁻¹) * dR⁻¹
      calc hR * (wR * m₂ * wR⁻¹) * hR⁻¹
          = (hR * wR) * m₂ * (wR⁻¹ * hR⁻¹) := by simp [mul_assoc]
        _ = (dR * hR) * m₂ * (hR⁻¹ * dR⁻¹) := by rw [hhw, hhwi]
        _ = dR * (hR * m₂ * hR⁻¹) * dR⁻¹ := by simp [mul_assoc]
    · change hR * (dR * m₁ * dR⁻¹) * hR⁻¹ = wR * (hR * m₁ * hR⁻¹) * wR⁻¹
      calc hR * (dR * m₁ * dR⁻¹) * hR⁻¹
          = (hR * dR) * m₁ * (dR⁻¹ * hR⁻¹) := by simp [mul_assoc]
        _ = (wR * hR) * m₁ * (hR⁻¹ * wR⁻¹) := by rw [hhd, hhdi]
        _ = wR * (hR * m₁ * hR⁻¹) * wR⁻¹ := by simp [mul_assoc]
  -- Apply the purported `T`-preserving splitting `s : Out(G, θ) →* Aut(G, θ)` to `[φ₀]`
  obtain ⟨s, hs_sec, hs_inv⟩ := hmain k G T hRed θ hθT
  let φ₀T : AutTheta G θ := ⟨φ₀, hφθ⟩
  let c₀ : OutTheta G θ := outThetaProj G θ φ₀T
  let φ : AutTheta G θ := s c₀
  have hquot : outThetaProj G θ φ = outThetaProj G θ φ₀T := hs_sec c₀
  have hinn : φ₀⁻¹ * φ.1 ∈ innSubgroup G := by
    have hmem : φ₀T⁻¹ * φ ∈ InnTheta G θ :=
      QuotientGroup.eq.mp hquot.symm
    exact hmem
  rcases hinn with ⟨g, hg⟩
  have hcontra : ∀ (K : Type u) [Field K] [CharZero K] [Algebra k K] (gK : Points G K),
      (∀ x : Points G K, φ.1.act K x = φ₀.act K (gK * x * gK⁻¹)) → False := by
    intro K _ _ _ g hactK
    let u2 : Kˣ := Units.mk0 (2 : K) (by norm_num)
    let tMat : SpecialLinearGroup (Fin 2) K := diagSL u2
    let x₀ : Points G K := ptsToPair.symm (tMat, 1)
    have hx₀T : x₀ ∈ T.subgroup K := by
      change Ideal.span (torusGens k) ≤ _
      rw [mem_torus_iff, MulEquiv.apply_symm_apply]; simp [tMat, diagSL]
    have hθ_x₀ : θ.act K x₀ = x₀ := by
      apply ptsToPair.injective
      rw [hθ_act, MulEquiv.apply_symm_apply]
      apply Prod.ext
      · change SpecialLinearGroup.map (algebraMap k K) dM * tMat *
          (SpecialLinearGroup.map (algebraMap k K) dM)⁻¹ = tMat
        let iK : K := algebraMap k K im
        have himK : iK ^ 2 = -1 := by
          change (algebraMap k K im) ^ 2 = -1; rw [← map_pow, him, map_neg, map_one]
        have hdK : (SpecialLinearGroup.map (algebraMap k K) dM).1 = !![iK, 0; 0, -iK] := by
          rw [sl2_map_mat2]
          exact mat2_ext rfl (by dsimp; exact map_zero _) (by dsimp; exact map_zero _)
            (by dsimp; exact map_neg _ im)
        have hdiK : ((SpecialLinearGroup.map (algebraMap k K) dM)⁻¹).1 = !![-iK, 0; 0, iK] := by
          rw [← map_inv, hd_inv, sl2_map_neg_mat2]
          exact mat2_ext rfl (by dsimp; simp) (by dsimp; simp)
            (by dsimp; rw [map_neg, neg_neg])
        refine Subtype.ext ?_
        rw [sl2_val_mul, sl2_val_mul, hdK, hdiK]; dsimp only [tMat]
        rw [diagSL_val, mat2_mul, mat2_mul]
        exact mat2_ext (by dsimp; linear_combination -((u2 : K) * himK)) (by dsimp; ring)
          (by dsimp; ring) (by dsimp; linear_combination -(((u2⁻¹ : Kˣ) : K) * himK))
      · change conjSL _ 1 = 1; exact map_one _
    let q := SpecialLinearGroup.map (algebraMap k K) hM * (ptsToPair g).1
    let t' : SpecialLinearGroup (Fin 2) K := q * tMat * q⁻¹
    have hφ_x₀ : ptsToPair (φ.1.act K x₀) = (1, t') := by
      have hx0p : ptsToPair x₀ = (tMat, 1) := MulEquiv.apply_symm_apply _ _
      rw [hactK, hφ_act, map_mul, map_mul, map_mul, map_inv, hx0p]
      apply Prod.ext
      · simp [Fφ, conjSL]
      · simp [Fφ, conjSL, t', q, _root_.mul_inv_rev, mul_assoc]
    have hφT : φ.1.act K x₀ ∈ T.subgroup K := (hs_inv c₀ K x₀).mp hx₀T
    have ht'_diag : t'.1 0 1 = 0 ∧ t'.1 1 0 = 0 := by
      have hm := (mem_torus_iff (φ.1.act K x₀)).mp hφT
      rw [hφ_x₀] at hm
      exact ⟨hm.2.2.1, hm.2.2.2⟩
    rcases (isDiag_iff t').mp ht'_diag with ⟨b, hb⟩
    -- Commutation `φ * θ = θ * φ` gives `θ(φ(x₀)) = φ(θ(x₀)) = φ(x₀)`, forcing `b = b⁻¹`
    have hθ_fix : θ.act K (φ.1.act K x₀) = φ.1.act K x₀ := by
      have hcomm : (φ.1 * θ).act K x₀ = (θ * φ.1).act K x₀ := congrArg (fun ψ => ψ.act K x₀) φ.2
      change φ.1.act K (θ.act K x₀) = θ.act K (φ.1.act K x₀) at hcomm
      rw [hθ_x₀] at hcomm; exact hcomm.symm
    have hwt' : SpecialLinearGroup.map (algebraMap k K) wM * t' *
        (SpecialLinearGroup.map (algebraMap k K) wM)⁻¹ = t' := by
      have := congrArg (fun z => (ptsToPair z).2) hθ_fix
      rw [hθ_act, hφ_x₀] at this
      exact this
    have hbeq : ((b⁻¹ : Kˣ) : K) = (b : K) := by
      let iK : K := algebraMap k K im
      have himK : iK ^ 2 = -1 := by
        change (algebraMap k K im) ^ 2 = -1; rw [← map_pow, him, map_neg, map_one]
      have hwK : (SpecialLinearGroup.map (algebraMap k K) wM).1 = !![0, iK; iK, 0] := by
        rw [sl2_map_mat2]
        exact mat2_ext (by dsimp; exact map_zero _) rfl rfl (by dsimp; exact map_zero _)
      have hwiK : ((SpecialLinearGroup.map (algebraMap k K) wM)⁻¹).1 = !![0, -iK; -iK, 0] := by
        rw [← map_inv, hw_inv, sl2_map_neg_mat2]
        exact mat2_ext (by dsimp; simp) rfl rfl (by dsimp; simp)
      have hv : (SpecialLinearGroup.map (algebraMap k K) wM).1 * t'.1 *
          ((SpecialLinearGroup.map (algebraMap k K) wM)⁻¹).1 = t'.1 := congrArg Subtype.val hwt'
      rw [hwK, hwiK, hb, diagSL_val, mat2_mul, mat2_mul] at hv
      have h00 := congrFun (congrFun hv 0) 0; dsimp at h00
      linear_combination h00 + ((b⁻¹ : Kˣ) : K) * himK
    have hb_sq : (b : K) ^ 2 = 1 := by
      calc (b : K) ^ 2 = (b : K) * (b : K) := sq _
        _ = (b : K) * ((b⁻¹ : Kˣ) : K) := by rw [hbeq]
        _ = 1 := b.mul_inv
    rcases sq_eq_one_iff.mp hb_sq with hb1 | hbm1
    · have ht'1 : t' = 1 := Subtype.ext (by
        rw [hb, diagSL_val, sl2_val_one, hbeq, hb1])
      have ht1 : tMat = 1 := by
        have : q⁻¹ * t' * q = tMat := by simp [t', mul_assoc]
        rw [ht'1] at this; simpa using this.symm
      have h21 : (2 : K) = 1 := by
        simpa [tMat, diagSL, u2] using congrFun (congrFun (congrArg Subtype.val ht1) 0) 0
      norm_num at h21
    · have ht'1 : t' = -1 := Subtype.ext (by
        rw [hb, diagSL_val, sl2_val_neg, sl2_val_one, hbeq, hbm1]
        exact mat2_ext rfl (by simp) (by simp) rfl)
      have ht1 : tMat = -1 := by
        have h1 : q.1 * tMat.1 * (q⁻¹).1 = -1 := congrArg Subtype.val ht'1
        have hqi : (q⁻¹).1 * q.1 = 1 := congrArg Subtype.val (inv_mul_cancel q)
        refine Subtype.ext ?_
        calc tMat.1 = 1 * tMat.1 * 1 := by rw [one_mul, mul_one]
          _ = ((q⁻¹).1 * q.1) * tMat.1 * ((q⁻¹).1 * q.1) := by rw [hqi]
          _ = (q⁻¹).1 * (q.1 * tMat.1 * (q⁻¹).1) * q.1 := by simp only [Matrix.mul_assoc]
          _ = (q⁻¹).1 * (-1) * q.1 := by rw [h1]
          _ = -((q⁻¹).1 * q.1) := by rw [Matrix.mul_neg, mul_one, Matrix.neg_mul]
          _ = -1 := by rw [hqi]
      have h21 : (2 : K) = -1 := by
        simpa [tMat, diagSL, u2] using congrFun (congrFun (congrArg Subtype.val ht1) 0) 0
      norm_num at h21
  have hczK : CharZero (AlgebraicClosure k) :=
    charZero_of_injective_algebraMap (algebraMap k (AlgebraicClosure k)).injective
  exact hcontra (AlgebraicClosure k) g fun x => by
    have h1 := hg (AlgebraicClosure k) (AlgHom.id k (AlgebraicClosure k)) x
    have hid : Points.map (AlgHom.id k (AlgebraicClosure k)) g = g := rfl
    rw [hid] at h1
    have h2 := congrArg (φ₀.act (AlgebraicClosure k)) h1
    have hcancel : φ₀.act (AlgebraicClosure k)
        (φ₀⁻¹.act (AlgebraicClosure k) (φ.1.act (AlgebraicClosure k) x)) =
        φ.1.act (AlgebraicClosure k) x :=
      congrArg Points.mk (AlgHom.ext fun a =>
        congrArg (φ.1.act (AlgebraicClosure k) x).hom (φ₀.algEquiv.apply_symm_apply a))
    exact hcancel ▸ h2

lemma mo160470_false : ¬ (type_of% @OMA.S_mo_160470.main.{u}) := fun hmain => by
  have hcz : CharZero (AlgebraicClosure (ULift.{u} ℚ)) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (AlgebraicClosure (ULift.{u} ℚ))).injective
  exact mo160470_false_of_field (AlgebraicClosure (ULift.{u} ℚ)) hmain

end Counterexample

end OMA.Mo160470Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_160470.main) :=
  OMA.Mo160470Proof.mo160470_false
