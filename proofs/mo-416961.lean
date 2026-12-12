import OMAStatements.S_mo_416961

/-!
Lozio. Source https://mathoverflow.net/questions/416961 by user178246,
Question 3. Z. M.'s tangent bundle observation motivates starting with
a first-order tangent. Insert X^m/t into that tangent, where t is the
uniformizer of ℂ[[t]]. If this jet extended, reducing its degree-zero
minors and its cleared degree-m minors modulo t would make both the
point and the tangent proportional to the same nonzero vector.
-/

open AlgebraicGeometry CategoryTheory Polynomial OMA.S_mo_416961
namespace Jet416961
noncomputable section

abbrev t : R := PowerSeries.X
abbrev j := algebraMap R K
abbrev a := algebraMap ℂ K
abbrev b := algebraMap ℂ R

lemma jt : j t ≠ 0 :=
  (map_ne_zero_iff j (IsFractionRing.injective R K)).mpr PowerSeries.X_ne_zero

lemma tower (x : ℂ) : j (b x) = a x := by
  exact (IsScalarTower.algebraMap_apply ℂ R K x).symm

lemma residue (x : ℂ) : PowerSeries.constantCoeff (b x) = x := by
  exact PowerSeries.constantCoeff_C x

variable {n : ℕ}

def arc (m : ℕ) (p v : Fin n → ℂ) (i : Fin n) : K[X] :=
  C (a (p i)) + C (a (v i) / j t) * X^m

lemma expand (m : ℕ) (p v : Fin n → ℂ) :
    evaluate (arc m p v) =
      (eval₂RingHom (C.comp a) (C (j t)⁻¹ * X^m)).comp
        (evaluate (fun i => C (p i) + C (v i) * X)) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [evaluate]
  · intro i
    simp [evaluate, arc, div_eq_mul_inv, mul_assoc]

lemma admissible {E : Equations n} {m : ℕ} (hm : 0 < m) (p v : Fin n → ℂ)
    (h : ∀ F ∈ E, X^2 ∣ evaluate (fun i => C (p i) + C (v i) * X) F) :
    ∀ F ∈ E, X^(m+1) ∣ evaluate (arc m p v) F := by
  intro F hF
  rw [expand, RingHom.comp_apply]
  obtain ⟨q,hq⟩ := h F hF
  rw [hq, map_mul, map_pow]
  apply dvd_mul_of_dvd_left
  simp only [coe_eval₂RingHom, eval₂_X, mul_pow]
  apply dvd_mul_of_dvd_right
  rw [← pow_mul]
  exact pow_dvd_pow _ (by omega)

lemma primitive {m : ℕ} (hm : 0 < m) (p v : Fin n → ℂ)
    (hv : ∃ i k, p i * v k ≠ p k * v i) :
    ∃ i, IsUnit (((arc m p v) i).coeff 0) := by
  obtain ⟨i,k,h⟩ := hv
  have he : ∃ s, p s ≠ 0 := by
    by_contra! h0
    simp [h0] at h
  obtain ⟨s,hs⟩ := he
  refine ⟨s, ?_⟩
  simpa [arc, hm.ne] using (isUnit_iff_ne_zero.mpr hs).map a

lemma coeffArc {m : ℕ} (hm : 0 < m) (p v : Fin n → ℂ) (i : Fin n) (q : R[X]) :
    ((arc m p v i) * q.map j).coeff 0 = a (p i) * j (q.coeff 0) ∧
    ((arc m p v i) * q.map j).coeff m =
      a (p i) * j (q.coeff m) + (a (v i) / j t) * j (q.coeff 0) := by
  unfold arc
  rw [add_mul, mul_assoc]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow_mul', coeff_map]
  simp [hm.not_ge]

def reduce (q : R[X]) : ℂ := PowerSeries.constantCoeff (q.coeff 0)

lemma minor {m : ℕ} (hm : 0 < m) (p v : Fin n → ℂ)
    (u : Fin n → R[X]) (h : sameAfter j m u (arc m p v)) (i k : Fin n) :
    p i * reduce (u k) = p k * reduce (u i) ∧
    v i * reduce (u k) = v k * reduce (u i) := by
  have he := X_pow_dvd_iff.mp (h i k)
  have h0 := he 0 (Nat.zero_lt_succ _)
  have h1 := he m (Nat.lt_succ_self _)
  rw [coeff_sub, sub_eq_zero, (coeffArc hm p v i _).1, (coeffArc hm p v k _).1] at h0
  rw [coeff_sub, sub_eq_zero, (coeffArc hm p v i _).2, (coeffArc hm p v k _).2] at h1
  have e0 : b (p i) * (u k).coeff 0 = b (p k) * (u i).coeff 0 := by
    apply IsFractionRing.injective R K
    change j _ = j _
    rw [map_mul, map_mul, tower, tower]
    exact h0
  have e1 : t * (b (p i) * (u k).coeff m) + b (v i) * (u k).coeff 0 =
            t * (b (p k) * (u i).coeff m) + b (v k) * (u i).coeff 0 := by
    apply IsFractionRing.injective R K
    change j _ = j _
    simp only [map_add, map_mul, tower]
    have hn := jt
    field_simp at h1
    linear_combination h1
  constructor
  · simpa only [map_mul, residue, reduce] using congrArg PowerSeries.constantCoeff e0
  · simpa only [map_add, map_mul, residue, PowerSeries.constantCoeff_X, zero_mul,
      zero_add, reduce, t] using congrArg PowerSeries.constantCoeff e1

lemma no_extension {E : Equations n} {m : ℕ} (hm : 0 < m) (h : tangent E) :
    obstruction E m := by
  obtain ⟨p,v,hv,h⟩ := h
  refine ⟨⟨arc m p v, primitive hm p v hv, admissible hm p v h⟩, ?_⟩
  rintro ⟨u, ⟨s,hs⟩, _⟩ hmap
  obtain ⟨i,k,hik⟩ := hv
  obtain ⟨pi,vi⟩ := minor hm p v u hmap i s
  obtain ⟨pk,vk⟩ := minor hm p v u hmap k s
  have hne : reduce (u s) ≠ 0 := (hs.map PowerSeries.constantCoeff).ne_zero
  apply hik
  apply mul_right_cancel₀ (pow_ne_zero 2 hne)
  calc
    _ = (p i * reduce (u s)) * (v k * reduce (u s)) := by ring
    _ = (p k * reduce (u s)) * (v i * reduce (u s)) := by rw [pi,vi,pk,vk]; ring
    _ = _ := by ring

lemma nonproper {E : Equations n} {m : ℕ} (h : obstruction E m)
    (S : Scheme.{0}) (π : S ⟶ Base) (hr : represents π E m) : ¬ IsProper π := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨e, onto, compat⟩ := hr
  intro hp
  have hc : UniversallyClosed π := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at hc
  let baseR := Spec.map (CommRingCat.ofHom b)
  let inc := Spec.map (CommRingCat.ofHom j)
  have he : CommSq (e K w).val inc π baseR := by
    constructor
    rw [(e K w).property]
    unfold inc baseR
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let sq : ValuativeCommSq π := {R := R, K := K, i₁ := (e K w).val, i₂ := baseR, commSq := he}
  have : he.HasLift := hc.1 sq
  obtain ⟨z,hz⟩ := onto R ⟨he.lift, he.fac_right⟩
  let φ : R →ₐ[ℂ] K := IsScalarTower.toAlgHom ℂ R K
  apply hw z
  apply (compat R K φ z w).mp
  rw [hz]
  exact he.fac_left

lemma line_tangent : tangent (∅ : Equations 2) := by
  refine ⟨![1,0], ![0,1], ⟨0,1,by simp⟩, ?_⟩
  simp

end
end Jet416961

open Jet416961

theorem OMA.solution : type_of% @OMA.S_mo_416961.main := by
  intro m hm
  refine ⟨no_extension hm line_tangent, ?_⟩
  intro d E _ ht
  have h := no_extension hm ht
  exact ⟨h, nonproper h⟩

