import OMAStatements.S_mo_405534

private theorem circle_involutive
    (a : AddCircle (1 : ℝ) ≃ₜ+ AddCircle (1 : ℝ)) : ∀ y, a (a y) = y := by
  let C := AddCircle (1 : ℝ)
  let q : ℝ → C := (↑)
  have hc : Continuous q := AddCircle.continuous_mk' _
  let f : C(ℝ, C) := ⟨fun x => a (q x), a.continuous.comp hc⟩
  obtain ⟨F, ⟨hF0, hF⟩, _⟩ := IsCoveringMap.existsUnique_continuousMap_lifts
    (AddCircle.isCoveringMap_coe (1 : ℝ)) f 0 0 (by simp [f, q])
  have H (x : ℝ) : q (F x) = a (q x) := congrFun hF x
  have hAdd (x y : ℝ) : F (x + y) = F x + F y := by
    let d (z : ℝ) := F (z + y) - (F z + F y)
    have hd (z : ℝ) : d z ∈ AddSubgroup.zmultiples (1 : ℝ) := by
      apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp
      change q (d z) = 0
      change q (F (z + y)) - (q (F z) + q (F y)) = 0
      rw [H, H, H, show q (z + y) = q z + q y from rfl, map_add, sub_self]
    let g (z : ℝ) : AddSubgroup.zmultiples (1 : ℝ) := ⟨d z, hd z⟩
    have hg : Continuous g := Continuous.subtype_mk (by dsimp [d]; fun_prop) _
    have hg' := congrArg Subtype.val (TotallyDisconnectedSpace.eq_of_continuous g hg x 0)
    change d x = d 0 at hg'
    simp [d, hF0] at hg'
    exact sub_eq_zero.mp hg'
  let Fadd : ℝ →+ ℝ := { toFun := F, map_zero' := hF0, map_add' := hAdd }
  let Flinear := Fadd.toRealLinearMap (show Continuous Fadd from F.continuous)
  have hlinear (x : ℝ) : F x = x * F 1 := by
    have h := Flinear.map_smul x (1 : ℝ)
    simpa [smul_eq_mul, Flinear, Fadd] using h
  have hperiod : q (F 1) = 0 := by
    rw [H]
    simpa [q, AddCircle.coe_period]
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hperiod
  have Hm (x : ℝ) : a (q x) = q (x * m) := by
    rw [← H, hlinear, ← hm]
    simp [zsmul_eq_mul]
  have hroot {x : ℝ} (hx : |x| < 1) (hz : q x = 0) : x = 0 := by
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
    rw [zsmul_eq_mul, mul_one] at hk
    rw [← hk] at hx ⊢
    have h' : |k| < 1 := by exact_mod_cast hx
    obtain ⟨hlo, hhi⟩ := abs_lt.mp h'
    have : k = 0 := by omega
    simp [this]
  have hm0 : m ≠ 0 := by
    intro he
    have hh : q (1 / 2) = 0 := a.injective (by rw [Hm, he]; simp [q])
    exact (by norm_num : (1 / 2 : ℝ) ≠ 0) (hroot (by norm_num) hh)
  have habs : |m| ≤ 1 := by
    by_contra! hh
    have hreal : 1 < |(m : ℝ)| := by exact_mod_cast hh
    have hsmall : |(m : ℝ)⁻¹| < 1 := by
      rw [abs_inv, inv_lt_one_iff₀]
      exact Or.inr hreal
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
    have hzero : q ((m : ℝ)⁻¹) = 0 := a.injective (by
      rw [Hm, inv_mul_cancel₀ hmR]
      simpa [q, AddCircle.coe_period])
    exact (inv_ne_zero hmR) (hroot hsmall hzero)
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  have hcases : m = 1 ∨ m = -1 := by omega
  have hsurj : Function.Surjective q := QuotientAddGroup.mk_surjective
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  rw [Hm, Hm]
  rcases hcases with rfl | rfl <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_405534.main := by
  constructor
  · intro G H _ _ _ _ _ _ q _ hsurj hq
    let p := (QuotientGroup.mk' (Subgroup.center H)).comp q
    have hker : p.ker = Subgroup.center G := by
      ext g
      have heq : g ∈ p.ker ↔ q g ∈ Subgroup.center H := by
        simp [p, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
      rw [heq, Subgroup.mem_center_iff, Subgroup.mem_center_iff]
      constructor
      · intro hz x
        let c (y : G) := y * g * y⁻¹ * g⁻¹
        have hmem (y : G) : c y ∈ q.ker := by
          simp only [c, MonoidHom.mem_ker, map_mul, map_inv]
          rw [hz (q y)]
          simp
        let d (y : G) : q.ker := ⟨c y, hmem y⟩
        have hd : Continuous d := Continuous.subtype_mk (by dsimp [c]; fun_prop) _
        have he := congrArg Subtype.val (TotallyDisconnectedSpace.eq_of_continuous d hd x 1)
        change c x = c 1 at he
        have he' : c x = 1 := by simpa [c] using he
        have h₁ : x * g * x⁻¹ = g := by simpa [c, mul_assoc] using congrArg (· * g) he'
        simpa [mul_assoc] using congrArg (· * x) h₁
      · intro hz y
        obtain ⟨x, rfl⟩ := hsurj y
        simpa [map_mul] using congrArg q (hz x)
    have hp : Function.Surjective p := QuotientGroup.mk_surjective.comp hsurj
    refine ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective p hp), ?_⟩
    intro g
    change QuotientGroup.quotientKerEquivOfSurjective p hp
      (QuotientGroup.quotientMulEquivOfEq hker.symm (QuotientGroup.mk g)) = _
    rw [QuotientGroup.quotientMulEquivOfEq_mk]
    rfl
  · refine ⟨AddCircle.isCoveringMap_coe _, ?_⟩
    rintro ⟨e, he⟩
    let l : ℝ ≃ₗ[ℝ] ℝ := LinearEquiv.smulOfNeZero ℝ ℝ 2 (by norm_num)
    let a : ℝ ≃ₜ+ ℝ := l.toContinuousLinearEquiv.toContinuousAddEquiv
    let b : ℝ ≃ₜ+ ℝ := ContinuousAddEquiv.refl ℝ
    have hs : e (a.trans a) = e (b.trans b) := by
      rw [he, he]
      ext y
      exact (circle_involutive (e a) y).trans (circle_involutive (e b) y).symm
    have hf := congrArg (fun u : ℝ ≃ₜ+ ℝ => u 1) (e.injective hs)
    change (2 : ℝ) * (2 * 1) = 1 at hf
    norm_num at hf
