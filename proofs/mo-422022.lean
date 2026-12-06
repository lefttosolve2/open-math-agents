import OMAStatements.S_mo_422022

namespace OMA.CliffordProof

open S_mo_422022

theorem result : type_of% @S_mo_422022.main := by
  constructor
  · intro A _ a a' b hb
    funext x y
    unfold Pairing
    rw [hb x y, hb y x, mul_comm y x, mul_comm (b y) (b x)]
    simp [div_eq_mul_inv, mul_assoc]
  · intro G A V _ _ _ _ _ _ _ π _ ι hi _ hc ρ hSchur T a ha hT hm g h R hR hr
    let u : π.ker := ⟨h * g * h⁻¹ * g⁻¹, by
      change π (h * g * h⁻¹ * g⁻¹) = 1
      simp [map_mul, map_inv, mul_assoc, mul_comm]⟩
    have hgu : (u : G) * g = h * g * h⁻¹ := by dsimp [u]; group
    have hg : π g ∈ Subgroup.zpowers (π g) := Subgroup.mem_zpowers _
    have ker_mul_T (v : π.ker) (w : G) : T ((v : G) * w) = ρ v * T w := by
      have hv : π (v : G) = 1 := v.property
      simpa [hv, (ha.1 _).1, hT v] using (hm (v : G) w).symm
    have ker_mul_R (v : π.ker) (w : G) (hw : π w ∈ Subgroup.zpowers (π g)) :
        R ((v : G) * w) = ρ v * R w := by
      have hv : π (v : G) = 1 := v.property
      rw [hr _ _ (by rw [hv]; exact Subgroup.one_mem _) hw, hR v]
    have hcomm : ∀ v : π.ker, Commute ((T g)⁻¹ * R g) (ρ v) := by
      intro v
      let w : π.ker := ⟨g * v * g⁻¹, by
        change π (g * (v : G) * g⁻¹) = 1
        simp [show π (v : G) = 1 from v.property]⟩
      have hgw : g * (v : G) = (w : G) * g := by dsimp [w]; group
      have hv : π (v : G) = 1 := v.property
      have rt : R g * ρ v = ρ w * R g := by
        rw [← ker_mul_R w g hg, ← hgw, hr _ _ hg (by rw [hv]; exact Subgroup.one_mem _), hR v]
      have tt : T g * ρ v = ρ w * T g := by
        rw [← ker_mul_T w g, ← hgw]
        simpa [hv, (ha.1 _).2, hT v] using hm g (v : G)
      show (T g)⁻¹ * R g * ρ v = ρ v * ((T g)⁻¹ * R g)
      calc
        _ = (T g)⁻¹ * (ρ w * R g) := by rw [mul_assoc, rt]
        _ = ((T g)⁻¹ * ρ w * T g) * ((T g)⁻¹ * R g) := by group
        _ = _ := by
          have ht' : (T g)⁻¹ * ρ w * T g = ρ v := by
            rw [mul_assoc, ← tt]
            group
          rw [ht']
    obtain ⟨c, hscale⟩ := hSchur _ hcomm
    have hRg : R g = ι c * T g := by
      calc
        R g = T g * ((T g)⁻¹ * R g) := by group
        _ = ι c * T g := by rw [hscale, (hc c (T g)).eq]
    have hconj : R (h * g * h⁻¹) = ι c * T (h * g * h⁻¹) := by
      rw [← hgu, ker_mul_R u g hg, ker_mul_T u g, hRg, ← mul_assoc,
        ← (hc c (ρ u)).eq, mul_assoc]
    have hπ : π (h * g * h⁻¹) = π g := by
      simp [map_mul, map_inv, mul_assoc, mul_left_comm, mul_comm]
    have he : h * g * h⁻¹ * h = h * g := by group
    have hp : T (h * g * h⁻¹) * T h =
        ι (Pairing a (π g) (π h)) * (T h * T g) := by
      rw [hm, hm h g, hπ, he, ← mul_assoc, ← map_mul]
      congr 2
      unfold Pairing
      simp [div_eq_mul_inv, mul_assoc]
    have twist : (T h)⁻¹ * R (h * g * h⁻¹) * T h =
        ι (Pairing a (π g) (π h)) * R g := by
      calc
        (T h)⁻¹ * R (h * g * h⁻¹) * T h =
            (T h)⁻¹ * (ι c * (T (h * g * h⁻¹) * T h)) := by
          rw [hconj]
          simp only [mul_assoc]
        _ = (T h)⁻¹ * (ι c * ι (Pairing a (π g) (π h))) * (T h * T g) := by
          rw [hp]
          simp only [mul_assoc]
        _ = ι (Pairing a (π g) (π h)) * R g := by
          have hcentral : Commute (ι c * ι (Pairing a (π g) (π h))) (T h)⁻¹ :=
            (hc c _).mul_left (hc (Pairing a (π g) (π h)) _)
          rw [hcentral.symm.eq, hRg, (hc c (ι (Pairing a (π g) (π h)))).eq]
          group
    intro z
    rw [twist]
    constructor
    · intro hz
      exact hi (mul_right_cancel hz.symm)
    · rintro rfl
      rfl

end OMA.CliffordProof

theorem OMA.solution : type_of% @OMA.S_mo_422022.main :=
  OMA.CliffordProof.result
