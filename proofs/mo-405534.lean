import OMAStatements.S_mo_405534

namespace OMA.X_mo_405534
open OMA.S_mo_405534

universe u v

theorem part1 {G : Type u} {H : Type v} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [ConnectedSpace G] (q : G →* H) [DiscreteTopology (MonoidHom.ker q)]
    (hs : Function.Surjective q) :
    ∃ e : (G ⧸ Subgroup.center G) ≃* (H ⧸ Subgroup.center H),
      ∀ g, e (QuotientGroup.mk g) = QuotientGroup.mk (q g) := by
  let φ : G →* H ⧸ Subgroup.center H := (QuotientGroup.mk' (Subgroup.center H)).comp q
  have hφ : Function.Surjective φ := (QuotientGroup.mk'_surjective _).comp hs
  have hker : φ.ker = Subgroup.center G := by
    ext g
    rw [MonoidHom.mem_ker]
    simp only [φ, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    constructor
    · intro hg
      rw [Subgroup.mem_center_iff] at hg ⊢
      intro h
      let c : G → MonoidHom.ker q := fun h => ⟨g * h * g⁻¹ * h⁻¹, by
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, ← hg (q h)]
        group⟩
      have hcc : Continuous c := Continuous.subtype_mk (by fun_prop) _
      have e1 := congrArg Subtype.val (PreconnectedSpace.constant inferInstance hcc (x := h) (y := 1))
      have e2 : g * h * g⁻¹ * h⁻¹ = 1 := by simpa [c] using e1
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at e2
      exact e2.symm
    · intro hg
      rw [Subgroup.mem_center_iff] at hg ⊢
      intro k
      obtain ⟨g', rfl⟩ := hs k
      rw [← map_mul, hg g', map_mul]
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hφ), fun g => rfl⟩

theorem circ_aut_sq (φ : AddCircle (1 : ℝ) ≃ₜ+ AddCircle (1 : ℝ)) :
    φ.trans φ = ContinuousAddEquiv.refl _ := by
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let f : C(ℝ, AddCircle (1 : ℝ)) :=
    ⟨fun x => φ (x : AddCircle (1 : ℝ)), (map_continuous φ).comp (AddCircle.continuous_mk' 1)⟩
  obtain ⟨L, ⟨hL0, hLl⟩, -⟩ := cov.existsUnique_continuousMap_lifts f 0 0
    (by simp [f])
  have hLx : ∀ x : ℝ, ((L x : ℝ) : AddCircle (1 : ℝ)) = φ (x : AddCircle (1 : ℝ)) :=
    fun x => congr_fun hLl x
  -- additivity
  let D : ℝ × ℝ → AddSubgroup.zmultiples (1 : ℝ) := fun p =>
    ⟨L (p.1 + p.2) - L p.1 - L p.2, by
      have : ((L (p.1 + p.2) - L p.1 - L p.2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        rw [AddCircle.coe_sub, AddCircle.coe_sub, hLx, hLx, hLx, AddCircle.coe_add, map_add]
        abel
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 this
      exact ⟨n, hn⟩⟩
  have hD : Continuous D := Continuous.subtype_mk (by fun_prop) _
  have hadd : ∀ x y, L (x + y) = L x + L y := by
    intro x y
    have := congrArg Subtype.val (PreconnectedSpace.constant inferInstance hD (x := (x, y)) (y := (0, 0)))
    simp only [D, add_zero, hL0, sub_zero, sub_self] at this
    linarith
  let Lh : ℝ →+ ℝ := ⟨⟨L, by simpa using hL0⟩, hadd⟩
  have hlin : ∀ x, L x = x * L 1 := by
    intro x
    have := map_real_smul Lh L.continuous x 1
    simpa [Lh] using this
  obtain ⟨n, hn⟩ : ∃ n : ℤ, L 1 = n := by
    have : ((L 1 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [hLx, AddCircle.coe_period, map_zero]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 this
    exact ⟨n, by rw [← hn]; simp⟩
  have hφx : ∀ x : ℝ, φ (x : AddCircle (1 : ℝ)) = ((n * x : ℝ) : AddCircle (1 : ℝ)) := by
    intro x; rw [← hLx, hlin, hn, mul_comm]
  have hn2 : (n : ℝ) * n = 1 := by
    by_cases h0 : n = 0
    · exfalso
      have h1 := hφx (1 / 2)
      rw [h0] at h1
      simp only [Int.cast_zero, zero_mul, AddCircle.coe_zero] at h1
      have h2 : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := φ.injective (by rw [h1, map_zero])
      obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h2
      have : (m : ℝ) * 2 = 1 := by rw [zsmul_eq_mul, mul_one] at hm; rw [hm]; norm_num
      have : m * 2 = 1 := by exact_mod_cast this
      omega
    · have h1 := hφx (1 / n)
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast h0
      rw [mul_one_div_cancel hn0, AddCircle.coe_period] at h1
      have h2 : ((1 / n : ℝ) : AddCircle (1 : ℝ)) = 0 := φ.injective (by rw [h1, map_zero])
      obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h2
      rw [zsmul_eq_mul, mul_one] at hm
      have : (n : ℝ) * m = 1 := by rw [hm]; field_simp
      have : n * m = 1 := by exact_mod_cast this
      rcases Int.eq_one_or_neg_one_of_mul_eq_one this with h | h <;> rw [h] <;> norm_num
  apply ContinuousAddEquiv.ext
  intro z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  show φ (φ (x : AddCircle (1 : ℝ))) = (x : AddCircle (1 : ℝ))
  rw [hφx, hφx, ← mul_assoc, hn2, one_mul]

theorem X_main : type_of% @OMA.S_mo_405534.main.{u, v} := by
  refine ⟨fun q _ hs _ => part1 q hs, AddCircle.isCoveringMap_coe 1, ?_⟩
  rintro ⟨e, he⟩
  let d : ℝ ≃ₜ+ ℝ :=
    { toFun := fun x => 2 * x
      invFun := fun x => x / 2
      left_inv := fun x => by simp
      right_inv := fun x => by simp only; ring
      map_add' := fun x y => by ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hr : e (ContinuousAddEquiv.refl ℝ) = ContinuousAddEquiv.refl _ := by
    have h := he (ContinuousAddEquiv.refl ℝ) (ContinuousAddEquiv.refl ℝ)
    have e0 : (ContinuousAddEquiv.refl ℝ).trans (ContinuousAddEquiv.refl ℝ) = ContinuousAddEquiv.refl ℝ :=
      ContinuousAddEquiv.ext fun _ => rfl
    rw [e0] at h
    apply ContinuousAddEquiv.ext
    intro z
    have := congrArg (fun ψ : AddCircle (1 : ℝ) ≃ₜ+ AddCircle (1 : ℝ) => ψ z) h
    simp only [ContinuousAddEquiv.trans_apply] at this
    exact (e (ContinuousAddEquiv.refl ℝ)).injective this.symm
  have h1 : e (d.trans d) = e (ContinuousAddEquiv.refl ℝ) := by
    rw [he, circ_aut_sq, hr]
  have h2 := congrArg (fun ψ : ℝ ≃ₜ+ ℝ => ψ 1) (e.injective h1)
  simp [d] at h2
  norm_num at h2

end OMA.X_mo_405534

theorem OMA.solution : type_of% @OMA.S_mo_405534.main := OMA.X_mo_405534.X_main
