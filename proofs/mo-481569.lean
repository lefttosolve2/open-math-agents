import OMAStatements.S_mo_481569
import Mathlib

-- Problem: mo-481569
-- Upstream: https://mathoverflow.net/questions/481569
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_481569
open OMA.S_mo_481569
open scoped Matrix

lemma halfScale (p a b c : ℤ) (hp : 0 < p)
    (h : IsHalfIntSym2 (p*a, p*b, p*c)) : IsHalfIntSym2 (a,b,c) := by
  rcases h with ⟨ha,hc,hd⟩
  change 0 ≤ p*a at ha
  change 0 ≤ p*c at hc
  change (p*b)*(p*b) ≤ 4*(p*a)*(p*c) at hd
  refine ⟨nonneg_of_mul_nonneg_right ha hp, nonneg_of_mul_nonneg_right hc hp, ?_⟩
  change b*b ≤ 4*a*c
  apply (mul_le_mul_iff_right₀ (mul_pos hp hp)).mp
  calc
    (p*p)*(b*b) = (p*b)*(p*b) := by ring
    _ ≤ 4*(p*a)*(p*c) := hd
    _ = (p*p)*(4*a*c) := by ring

lemma halfInf (p a b c : ℤ) (hp : 0 < p) (hcdiv : p ∣ c)
    (h : IsHalfIntSym2 (p*a,b,c/p)) : IsHalfIntSym2 (a,b,c) := by
  rcases h with ⟨ha,hc,hd⟩
  change 0 ≤ p*a at ha
  change 0 ≤ c/p at hc
  change b*b ≤ 4*(p*a)*(c/p) at hd
  have he := Int.mul_ediv_cancel' hcdiv
  refine ⟨nonneg_of_mul_nonneg_right ha hp, ?_, ?_⟩
  · change 0 ≤ c
    rw [← he]
    exact mul_nonneg hp.le hc
  · change b*b ≤ 4*a*c
    rw [← he]
    convert hd using 1
    ring

lemma halfJ (p a b c j : ℤ) (hp : 0 < p) (hdiv : p ∣ a+b*j+c*j*j)
    (h : IsHalfIntSym2 ((a+b*j+c*j*j)/p,b+2*c*j,p*c)) :
    IsHalfIntSym2 (a,b,c) := by
  rcases h with ⟨ha,hc,hd⟩
  change 0 ≤ (a+b*j+c*j*j)/p at ha
  change 0 ≤ p*c at hc
  change (b+2*c*j)*(b+2*c*j) ≤ 4*((a+b*j+c*j*j)/p)*(p*c) at hd
  have hc' := nonneg_of_mul_nonneg_right hc hp
  have he := Int.mul_ediv_cancel' hdiv
  have hd' : b*b ≤ 4*a*c := by
    have heq : 4*((a+b*j+c*j*j)/p)*(p*c) = 4*(a+b*j+c*j*j)*c := by
      calc
        _ = 4*(p*((a+b*j+c*j*j)/p))*c := by ring
        _ = _ := by rw [he]
    rw [heq] at hd
    nlinarith only [hd]
  refine ⟨?_, hc', hd'⟩
  change 0 ≤ a
  by_cases hz : c = 0
  · have hb : b = 0 := by
      rw [hz, mul_zero] at hd'
      exact mul_self_eq_zero.mp (le_antisymm hd' (mul_self_nonneg b))
    have hn : 0 ≤ p*((a+b*j+c*j*j)/p) := mul_nonneg hp.le ha
    rw [he,hz,hb] at hn
    simpa using hn
  · have hpos : 0 < c := lt_of_le_of_ne hc' (Ne.symm hz)
    have hprod : 0 ≤ a*c := by nlinarith [sq_nonneg b]
    exact nonneg_of_mul_nonneg_left hprod hpos

lemma heckeSupport (k p : ℕ) (hp : 2 ≤ p) (R : Type) [CommRing R]
    (f : SiegelQExp R) (hf : SupportedOnHalfInt f) :
    SupportedOnHalfInt (siegelHeckeP k p f) := by
  rintro ⟨a,b,c⟩ ht
  have hpos : (0 : ℤ) < p := by omega
  have hscale : f ((p:ℤ)*a,(p:ℤ)*b,(p:ℤ)*c) = 0 :=
    hf _ (fun h => ht (halfScale _ _ _ _ hpos h))
  have hinf : (if (p:ℤ) ∣ c then f ((p:ℤ)*a,b,c/(p:ℤ)) else 0) = 0 := by
    split_ifs with h
    · exact hf _ (fun hh => ht (halfInf _ _ _ _ hpos h hh))
    · rfl
  have hj (j : Fin p) :
      (if (p:ℤ) ∣ a+b*(j.val:ℤ)+c*(j.val:ℤ)*(j.val:ℤ) then
        f ((a+b*(j.val:ℤ)+c*(j.val:ℤ)*(j.val:ℤ))/(p:ℤ),b+2*c*(j.val:ℤ),(p:ℤ)*c)
      else 0) = 0 := by
    split_ifs with h
    · exact hf _ (fun hh => ht (halfJ _ _ _ _ _ hpos h hh))
    · rfl
  have hdiv : (if (p:ℤ) ∣ a ∧ (p:ℤ) ∣ b ∧ (p:ℤ) ∣ c then
      f (a/(p:ℤ),b/(p:ℤ),c/(p:ℤ)) else 0) = 0 := by
    split_ifs with hh
    · obtain ⟨ha,hb,hc⟩ := hh
      apply hf _
      intro h
      apply ht
      rcases h with ⟨ha',hb',hc'⟩
      change 0 ≤ a/(p:ℤ) at ha'
      change 0 ≤ c/(p:ℤ) at hb'
      change (b/(p:ℤ))*(b/(p:ℤ)) ≤ 4*(a/(p:ℤ))*(c/(p:ℤ)) at hc'
      have ea := Int.mul_ediv_cancel' ha
      have eb := Int.mul_ediv_cancel' hb
      have ec := Int.mul_ediv_cancel' hc
      refine ⟨?_, ?_, ?_⟩
      · change 0 ≤ a
        rw [← ea]
        exact mul_nonneg hpos.le ha'
      · change 0 ≤ c
        rw [← ec]
        exact mul_nonneg hpos.le hb'
      · change b*b ≤ 4*a*c
        calc
          _ = ((p:ℤ)*(p:ℤ))*((b/(p:ℤ))*(b/(p:ℤ))) := by
            calc
              b*b = ((p:ℤ)*(b/(p:ℤ)))*((p:ℤ)*(b/(p:ℤ))) := by rw [eb]
              _ = _ := by ring
          _ ≤ ((p:ℤ)*(p:ℤ))*(4*(a/(p:ℤ))*(c/(p:ℤ))) :=
            mul_le_mul_of_nonneg_left hc' (mul_nonneg hpos.le hpos.le)
          _ = _ := by
            calc
              _ = 4*((p:ℤ)*(a/(p:ℤ)))*((p:ℤ)*(c/(p:ℤ))) := by ring
              _ = _ := by rw [ea, ec]
    · rfl
  simp [siegelHeckeP, hscale, hinf, hj, hdiv]

lemma heckeMap (k p : ℕ) (R S : Type) [CommRing R] [CommRing S]
    (φ : R →+* S) (f : SiegelQExp R) :
    siegelHeckeP k p (mapQExp φ f) = mapQExp φ (siegelHeckeP k p f) := by
  funext T
  simp only [siegelHeckeP, mapQExp, map_add, map_mul, map_pow, map_natCast, map_sum]
  have hi (P : Prop) [Decidable P] (v : R) :
      φ (if P then v else 0) = if P then φ v else 0 := by
    split_ifs <;> simp
  simp only [hi]

lemma heckeLinear (k p : ℕ) : IsCLinearOp (siegelHeckeP (R := ℂ) k p) := by
  constructor
  · intro f g
    funext T
    simp only [siegelHeckeP, Pi.add_apply]
    have hi (x : ℤ × ℤ × ℤ) (P : Prop) [Decidable P] :
        (if P then f x + g x else 0) = (if P then f x else 0) + (if P then g x else 0) := by
      split_ifs <;> simp
    simp only [hi, Finset.sum_add_distrib]
    ring
  · intro α f
    funext T
    simp only [siegelHeckeP, Pi.smul_apply, smul_eq_mul]
    have hi (x : ℤ × ℤ × ℤ) (P : Prop) [Decidable P] :
        (if P then α * f x else 0) = α * (if P then f x else 0) := by
      split_ifs <;> simp
    simp only [hi, ← Finset.mul_sum]
    ring

lemma mixing (k : ℕ) (f : SiegelQExp ℂ) :
    siegelHeckeP k 2 f (1,0,1) = f (2,0,2) + (2:ℂ)^(k-2)*f (1,2,2) := by
  simp [siegelHeckeP, Fin.sum_univ_two]

lemma ratCoordinates {d : ℕ} (basis : Fin d → SiegelQExp ℚ)
    (hInd : ∀ c : Fin d → ℂ, linCombC (fun i => mapQExp (Rat.castHom ℂ) (basis i)) c = 0 →
      ∀ i, c i = 0)
    (c : Fin d → ℂ)
    (hRat : HasRatCoeffs (linCombC (fun i => mapQExp (Rat.castHom ℂ) (basis i)) c)) :
    ∀ i, ∃ q : ℚ, c i = (q : ℂ) := by
  classical
  have hLI : LinearIndependent ℚ basis := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    apply Rat.cast_injective (α := ℂ)
    rw [Rat.cast_zero]
    apply hInd (fun j => (g j : ℂ)) _ i
    funext T
    have h := congrFun hg T
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    change (∑ j : Fin d, (g j : ℂ) * (basis j T : ℂ)) = 0
    exact_mod_cast h
  have hspan := span_flip_eq_top_iff_linearIndependent.mpr hLI
  obtain ⟨g,hg⟩ := hRat
  have hr (w : Fin d → ℚ) (hw : w ∈ Submodule.span ℚ (Set.range (flip basis))) :
      ∃ q : ℚ, ∑ j : Fin d, c j * (w j : ℂ) = (q : ℂ) := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨T,rfl⟩ := hw
      exact ⟨g T, congrFun hg T⟩
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy hx' hy' =>
      obtain ⟨u,hu⟩ := hx'
      obtain ⟨v,hv⟩ := hy'
      refine ⟨u+v, ?_⟩
      simp only [Pi.add_apply, Rat.cast_add, mul_add, Finset.sum_add_distrib, hu, hv]
    | smul a x hx hx' =>
      obtain ⟨u,hu⟩ := hx'
      refine ⟨a*u, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul]
      rw [← hu, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
  intro i
  obtain ⟨q,hq⟩ := hr (Pi.single i (1 : ℚ)) (by rw [hspan]; trivial)
  refine ⟨q, ?_⟩
  simpa [Pi.single_apply, apply_ite, mul_ite] using hq

def asLinear (T : SiegelQExp ℂ → SiegelQExp ℂ) (hT : IsCLinearOp T) :
    SiegelQExp ℂ →ₗ[ℂ] SiegelQExp ℂ where
  toFun := T
  map_add' := hT.1
  map_smul' := hT.2

lemma eigenCharpoly {R : Type} [CommRing R] [Nontrivial R] {d : ℕ}
    (φ : R →+* ℂ) (basis : Fin d → SiegelQExp ℂ)
    (hInd : ∀ c : Fin d → ℂ, linCombC basis c = 0 → ∀ i, c i = 0)
    (A : Matrix (Fin d) (Fin d) R) (T : SiegelQExp ℂ → SiegelQExp ℂ)
    (hT : IsCLinearOp T)
    (hA : ∀ i, T (basis i) = linCombC basis (fun j => φ (A j i)))
    (F : SiegelQExp ℂ) (lam : ℂ) (hF : ∃ c, F = linCombC basis c)
    (hnz : F ≠ 0) (heig : T F = lam • F) :
    A.charpoly.Monic ∧ A.charpoly.natDegree = d ∧ Polynomial.eval₂ φ lam A.charpoly = 0 := by
  classical
  obtain ⟨c,rfl⟩ := hF
  let B : Matrix (Fin d) (Fin d) ℂ := A.map φ
  have hc : c ≠ 0 := by
    intro h
    apply hnz
    rw [h]
    funext x
    simp [linCombC]
  have hlin (v : Fin d → ℂ) :
      linCombC basis v = ∑ i : Fin d, v i • basis i := by
    funext x
    simp [linCombC, Finset.sum_apply]
  have hcomb : T (linCombC basis c) = linCombC basis (B.mulVec c) := by
    rw [hlin]
    change asLinear T hT (∑ i : Fin d, c i • basis i) = _
    rw [map_sum]
    simp only [map_smul, asLinear, LinearMap.coe_mk, AddHom.coe_mk, hA]
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, linCombC, Matrix.mulVec, dotProduct,
      Matrix.map_apply, B]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hcomb] at heig
  have hdiff : linCombC basis (B.mulVec c - lam • c) = 0 := by
    funext x
    have hx := congrFun heig x
    simp only [linCombC, Pi.smul_apply, smul_eq_mul] at hx
    simp only [linCombC, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hx, sub_self]
  have hvec : B.mulVec c = lam • c := by
    funext i
    exact sub_eq_zero.mp (hInd _ hdiff i)
  refine ⟨A.charpoly_monic, by simp [Matrix.charpoly_natDegree_eq_dim], ?_⟩
  rw [← Polynomial.eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly]
  change (Matrix.scalar (Fin d) lam - B).det = 0
  by_contra hd
  apply hc
  apply Matrix.mulVec_injective_of_det_ne_zero hd
  rw [Matrix.mulVec_zero, Matrix.sub_mulVec, hvec]
  simp

lemma rationalMatrix {d : ℕ} (basis : Fin d → SiegelQExp ℚ)
    (V : SiegelQExp ℂ → Prop) (hB : HasRatBasis d basis V)
    (T : SiegelQExp ℂ → SiegelQExp ℂ) (hT : IsCLinearOp T)
    (hV : ∀ f, V f → V (T f)) (hR : ∀ f, V f → HasRatCoeffs f → HasRatCoeffs (T f)) :
    ∃ A : Matrix (Fin d) (Fin d) ℚ,
      (∀ i, T (mapQExp (Rat.castHom ℂ) (basis i)) =
        linCombC (fun j => mapQExp (Rat.castHom ℂ) (basis j)) (fun j => (A j i : ℂ))) ∧
      (∀ (F : SiegelQExp ℂ) (lam : ℂ), V F → F ≠ 0 → T F = lam • F →
        A.charpoly.Monic ∧ A.charpoly.natDegree = d ∧
        Polynomial.eval₂ (Rat.castHom ℂ) lam A.charpoly = 0) := by
  classical
  have hbV (i : Fin d) : V (mapQExp (Rat.castHom ℂ) (basis i)) := by
    apply (hB.1 _).mpr
    refine ⟨Pi.single i 1, ?_⟩
    funext x
    simp [linCombC, Pi.single_apply]
  have hc (i : Fin d) := (hB.1 _).mp (hV _ (hbV i))
  choose c hC using hc
  have hRat i := hR _ (hbV i) (show HasRatCoeffs _ from ⟨basis i, rfl⟩)
  have hCoords i := ratCoordinates basis hB.2 (c i) (hC i ▸ hRat i)
  choose q hq using hCoords
  let A : Matrix (Fin d) (Fin d) ℚ := fun j i => q i j
  have hA (i : Fin d) : T (mapQExp (Rat.castHom ℂ) (basis i)) =
      linCombC (fun j => mapQExp (Rat.castHom ℂ) (basis j)) (fun j => (A j i : ℂ)) := by
    rw [hC i]
    congr 1
    funext j
    exact hq i j
  exact ⟨A,hA,fun F lam hF hn he => eigenCharpoly (Rat.castHom ℂ) _ hB.2 A T hT
    hA F lam ((hB.1 F).mp hF) hn he⟩

end OMA.Aux_mo_481569

open OMA.S_mo_481569 OMA.Aux_mo_481569 in
theorem OMA.solution : type_of% @OMA.S_mo_481569.main := by
  refine ⟨?_, mixing, ?_, ?_, ?_⟩
  · intro k p hp
    exact ⟨heckeSupport k p hp, heckeMap k p, heckeLinear k p⟩
  · intro d basis V hB
    refine ⟨rationalMatrix basis V hB, ?_⟩
    intro k p hp hV F lam hF hn he
    have hR : ∀ f, V f → HasRatCoeffs f → HasRatCoeffs (siegelHeckeP k p f) := by
      rintro f hf ⟨g,rfl⟩
      exact ⟨siegelHeckeP k p g, heckeMap k p ℚ ℂ (Rat.castHom ℂ) g⟩
    obtain ⟨A,hA,hEig⟩ := rationalMatrix basis V hB _ (heckeLinear k p) hV hR
    exact ⟨A.charpoly, hEig F lam hF hn he⟩
  · intro d basis V hB T hT hZ F lam hF hn he
    classical
    choose c hc using hZ
    let A : Matrix (Fin d) (Fin d) ℤ := fun j i => c i j
    exact ⟨A.charpoly, eigenCharpoly (Int.castRingHom ℂ) _ hB.2 A T hT hc F lam
      ((hB.1 F).mp hF) hn he⟩
  · intro d basis V H Ts F lams hB hF hn hLin hV hRat hSelf he n
    obtain ⟨A,hA,hEig⟩ := rationalMatrix basis V hB _ (hLin n) (hV n) (hRat n)
    refine ⟨?_, A.charpoly, hEig F (lams n) hF hn (he n)⟩
    have hVF : V (lams n • F) := he n ▸ hV n F hF
    have h1 := H.map_smul_left (lams n) F F hF hF
    have h2 := H.conj_symm (lams n • F) F hVF hF
    have h3 := H.conj_symm F F hF hF
    have hs := hSelf n F F hF hF
    rw [he n, h1, h2, h1, map_mul, ← h3] at hs
    exact Complex.conj_eq_iff_im.mp ((mul_right_cancel₀ (H.pos_def F hF hn) hs).symm)
