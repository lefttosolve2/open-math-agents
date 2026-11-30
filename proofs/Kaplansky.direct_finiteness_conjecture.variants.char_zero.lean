import FormalConjectures.Wikipedia.Kaplansky

/-!
# Direct finiteness of group algebras in characteristic zero

Over `ℂ`, the orthogonal projection onto the range of `1 - b * a` in `ℓ²(G)` has
the same identity coefficient as `1 - b * a` itself, forcing `b * a = 1`.
For a general characteristic-zero field, adjoining the inverse of a nonzero
coefficient lets us specialize to `ℂ`.
-/

section
noncomputable section
open MonoidAlgebra
open scoped ENNReal

private abbrev Hil (G : Type*) := lp (fun _ : G => ℂ) 2

private def permute {G : Type*} (e : G ≃ G) : Hil G ≃ₗᵢ[ℂ] Hil G :=
  let pull (e : G ≃ G) (f : Hil G) : Hil G :=
    ⟨fun x => f (e x), memℓp_gen <| e.summable_iff.2 <| f.prop.summable (by norm_num)⟩
  have hle (e : G ≃ G) (f : Hil G) : ‖pull e f‖ ≤ ‖f‖ :=
    lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg f) fun s => by
      simpa [pull] using lp.sum_rpow_le_norm_rpow (by norm_num) f (s.map e.toEmbedding)
  { toFun := pull e, invFun := pull e.symm
    left_inv f := lp.ext (funext fun x => by simp [pull])
    right_inv f := lp.ext (funext fun x => by simp [pull])
    map_add' _ _ := rfl, map_smul' _ _ := rfl
    norm_map' f := le_antisymm (hle e f) <| by
      have h := hle e.symm (pull e f)
      rwa [show pull e.symm (pull e f) = f from lp.ext (funext fun x => by simp [pull])] at h }

private def delta {G : Type*} (g : G) : Hil G := by classical exact lp.single 2 g 1

private theorem complex_direct {G : Type*} [Group G] (a b : MonoidAlgebra ℂ G) (hab : a * b = 1) :
    b * a = 1 := by
  classical
  let right (g : G) : Hil G ≃ₗᵢ[ℂ] Hil G := permute (Equiv.mulRight g)
  let leftAction : G →* (Hil G →L[ℂ] Hil G) :=
    { toFun g := (permute (Equiv.mulLeft g⁻¹)).toContinuousLinearEquiv.toContinuousLinearMap
      map_one' := by ext f x; change f (1⁻¹ * x) = f x; simp
      map_mul' g h := by ext f x; change f ((g * h)⁻¹ * x) = f (h⁻¹ * (g⁻¹ * x)); simp [mul_assoc] }
  let reg : MonoidAlgebra ℂ G →ₐ[ℂ] (Hil G →L[ℂ] Hil G) := MonoidAlgebra.lift ℂ _ G leftAction
  have reg_apply (c : MonoidAlgebra ℂ G) (f : Hil G) (x : G) :
      reg c f x = ∑ s ∈ c.coeff.support, c.coeff s * f (s⁻¹ * x) := by
    simp only [reg, MonoidAlgebra.lift_apply, Finsupp.sum, sum_apply, _root_.smul_apply,
      lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply]; rfl
  have r_delta (g : G) : right g⁻¹ (delta 1) = delta g :=
    lp.ext <| funext fun x => by simp [right, permute, delta, Pi.single_apply, mul_inv_eq_one]
  have reg_delta (c : MonoidAlgebra ℂ G) : reg c (delta 1) = ∑ s ∈ c.coeff.support, c.coeff s • delta s :=
    lp.ext <| funext fun x => by
      rw [lp.coeFn_sum, Finset.sum_apply]
      simp [reg_apply, delta, Pi.single_apply, lp.coeFn_smul, inv_mul_eq_one, eq_comm]
  have reg_delta_apply (c : MonoidAlgebra ℂ G) (x : G) : reg c (delta 1) x = c.coeff x := by
    simp [reg_apply, delta, Pi.single_apply, inv_mul_eq_one, mul_ite, Finsupp.mem_support_iff, eq_comm]
  let p := 1 - b * a
  have hpp : p * p = p := IsIdempotentElem.one_sub <| show (b * a) * (b * a) = b * a by rw [mul_assoc, ← mul_assoc a, hab, one_mul]
  have hp₁ : p.coeff 1 = 0 := by
    have hcm : (b * a).coeff 1 = (a * b).coeff 1 := by
      simp [MonoidAlgebra.coeff_mul_apply_left b a, MonoidAlgebra.coeff_mul_apply_right a b, mul_comm]
    simp [p, hcm, hab]
  let P := reg p
  have hPid : IsIdempotentElem P := by change P * P = P; rw [← map_mul, hpp]
  let M := P.range
  let : M.HasOrthogonalProjection := ContinuousLinearMap.IsIdempotentElem.hasOrthogonalProjection_range hPid
  let E := M.starProjection
  have hEP (f) : E (P f) = P f := Submodule.starProjection_eq_self_iff.mpr ⟨f, rfl⟩
  have hPE (f) : P (E f) = E f :=
    (LinearMap.IsIdempotentElem.mem_range_iff (ContinuousLinearMap.IsIdempotentElem.toLinearMap hPid)).mp
      (M.starProjection_apply_mem f)
  have hR (g : G) (f : Hil G) : E (right g f) = right g (E f) := by
    have hU (v : Hil G) : P (right g v) = right g (P v) :=
      lp.ext <| funext fun x => by simp [P, reg_apply, right, permute, mul_assoc]
    have hm : M.map ((right g).toLinearEquiv : Hil G →ₗ[ℂ] Hil G) = M := by
      ext y; constructor
      · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨right g v, hU v⟩
      · rintro ⟨v, rfl⟩; refine ⟨P ((right g).symm v), ⟨_, rfl⟩, ?_⟩
        change right g (P ((right g).symm v)) = P v; rw [← hU, (right g).apply_symm_apply]
    simpa only [E, hm, (right g).symm_apply_apply] using M.starProjection_map_apply (right g) (right g f)
  have htr : P (E (delta 1)) 1 = E (P (delta 1)) 1 := by
    have h (s : G) : E (delta s) 1 = E (delta 1) s⁻¹ := by rw [← r_delta s, hR]; exact congrArg (E (delta 1)) (one_mul _)
    rw [reg_apply, reg_delta, map_sum]
    simp only [map_smul, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, h, mul_one]
  have ind (f : Hil G) : inner ℂ (delta (1 : G)) f = f 1 := by simp [delta, lp.inner_single_left, RCLike.inner_apply]
  have he : E (delta (1 : G)) = 0 := (inner_self_eq_zero (𝕜 := ℂ)).mp <| by
    rw [M.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr (M.starProjection_apply_mem _),
      ind, ← hPE (delta 1), htr, hEP, reg_delta_apply, hp₁]
  have hd (g : G) : E (delta g) = 0 := by rw [← r_delta g, hR, he, map_zero]
  have hz : P (delta 1) = 0 := by rw [← hEP, reg_delta, map_sum]; simp [hd]
  suffices p = 0 from (sub_eq_zero.mp this).symm
  ext x; change p.coeff x = 0; rw [← reg_delta_apply, hz]; rfl

private theorem existsComplexPoint (R : Type*) [CommRing R] [Nontrivial R]
    [Algebra ℚ R] [Algebra.FiniteType ℚ R] : Nonempty (R →+* ℂ) := by
  obtain ⟨m, _⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing ℚ (R ⧸ m)
  exact ⟨(IsAlgClosed.lift : (R ⧸ m) →ₐ[ℚ] ℂ).toRingHom.comp (Ideal.Quotient.mk m)⟩

theorem OMA.solution : type_of% @Kaplansky.direct_finiteness_conjecture.variants.char_zero := by
  classical
  intro K _ _ G _
  refine ⟨fun {a b} hab => ?_⟩
  ext g
  by_contra hn
  let c := (1 - b * a).coeff g
  have hne : c ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
  let R := Algebra.adjoin ℚ (Set.range a.coeff ∪ Set.range b.coeff ∪ {c⁻¹})
  have : Algebra.FiniteType ℚ R :=
    Algebra.FiniteType.adjoin_of_finite ((a.coeff.finite_range.union b.coeff.finite_range).union (Set.finite_singleton _))
  have lift (d : MonoidAlgebra K G) (hd : Set.range d.coeff ⊆ R) : ∃ x, mapRingHom G R.val.toRingHom x = d := by
    change d ∈ Set.range (MonoidAlgebra.map (M := G) R.val.toRingHom.toAddMonoidHom)
    rw [range_map]; exact fun i => ⟨⟨d.coeff i, hd ⟨i, rfl⟩⟩, rfl⟩
  obtain ⟨x, hx⟩ := lift a fun _ hi => Algebra.subset_adjoin (.inl (.inl hi))
  obtain ⟨y, hy⟩ := lift b fun _ hi => Algebra.subset_adjoin (.inl (.inr hi))
  let I := mapRingHom G R.val.toRingHom
  have hxy : x * y = 1 := MonoidAlgebra.map_injective (M := G) R.val.toRingHom.toAddMonoidHom Subtype.val_injective <| by
    change I (x * y) = I 1; simpa only [map_mul, map_one, I, hx, hy] using hab
  let r := (1 - y * x).coeff g
  have hr : (r : K) = c := calc
    _ = (I (1 - y * x)).coeff g := (coeff_mapRingHom R.val.toRingHom _ _).symm
    _ = c := by simp only [map_sub, map_one, map_mul, I, hx, hy, c]
  have hrt : r * (⟨c⁻¹, Algebra.subset_adjoin (.inr rfl)⟩ : R) = 1 :=
    Subtype.ext (by change (r : K) * c⁻¹ = 1; rw [hr, mul_inv_cancel₀ hne])
  obtain ⟨φ⟩ := existsComplexPoint R
  let J := mapRingHom G φ
  have hJ : J (1 - y * x) = 0 := by
    rw [map_sub, map_one, map_mul, complex_direct (J x) (J y) (by rw [← map_mul, hxy, map_one]), sub_self]
  have hz : φ r = 0 := by
    simpa only [J, coeff_mapRingHom, coeff_zero, Finsupp.zero_apply, r] using
      congrArg (fun z : MonoidAlgebra ℂ G => z.coeff g) hJ
  have := congrArg φ hrt; simp [hz] at this

end
end
