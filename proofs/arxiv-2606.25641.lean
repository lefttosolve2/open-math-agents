import OMAStatements.S_arxiv_2606_25641

open OMA.S_arxiv_2606_25641

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_25641.main := by
  intro R _ _ n
  refine ⟨?_, ?_, ?_⟩
  · intro v ⟨i, hi⟩
    let u : Rˣ := hi.unit
    have hvi : v i = (u : R) := (IsUnit.unit_spec hi).symm
    let π : (Fin n → R) →ₗ[R] R :=
      { toFun := fun x => (↑u⁻¹ : R) * x i
        map_add' := fun x y => by simp [mul_add]
        map_smul' := fun r x => by simp [mul_left_comm] }
    have hπv : π v = 1 := by
      simp [π, hvi]
    let f : R →ₗ[R] Submodule.span R ({v} : Set (Fin n → R)) :=
      { toFun := fun r => ⟨r • v, Submodule.smul_mem _ r (Submodule.subset_span rfl)⟩
        map_add' := fun r s => Subtype.ext (add_smul r s v)
        map_smul' := fun r s => Subtype.ext (mul_smul r s v) }
    let g : Submodule.span R ({v} : Set (Fin n → R)) →ₗ[R] R :=
      π.comp (Submodule.span R ({v} : Set (Fin n → R))).subtype
    have hgf : ∀ r : R, g (f r) = r := fun r => by
      change π (r • v) = r
      rw [map_smul, hπv, smul_eq_mul, mul_one]
    have hfg : ∀ x : Submodule.span R ({v} : Set (Fin n → R)), f (g x) = x := by
      intro x
      rcases Submodule.mem_span_singleton.1 x.2 with ⟨r, hr⟩
      apply Subtype.ext
      change (π x.1) • v = x.1
      rw [← hr, map_smul, hπv, smul_eq_mul, mul_one]
    refine ⟨⟨LinearEquiv.ofLinear f g (LinearMap.ext hfg) (LinearMap.ext hgf)⟩, LinearMap.ker π, ?_⟩
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      intro x ⟨hx1, hx2⟩
      rcases Submodule.mem_span_singleton.1 hx1 with ⟨r, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_smul, hπv, smul_eq_mul, mul_one] at hx2
      rw [hx2, zero_smul]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hdecomp : x = (π x) • v + (x - (π x) • v) := by abel
      rw [hdecomp]
      refine Submodule.add_mem_sup (Submodule.smul_mem _ (π x) (Submodule.subset_span rfl)) ?_
      rw [LinearMap.mem_ker, map_sub, map_smul, hπv, smul_eq_mul, mul_one, sub_self]
  · intro P ⟨⟨e⟩, Q, hPQ⟩
    let v : Fin n → R := (e 1).1
    have hspan : Submodule.span R ({v} : Set (Fin n → R)) = P := by
      apply le_antisymm
      · rw [Submodule.span_singleton_le_iff_mem]; exact (e 1).2
      · intro x hx
        rw [Submodule.mem_span_singleton]
        refine ⟨e.symm ⟨x, hx⟩, ?_⟩
        have h1 : e (e.symm ⟨x, hx⟩) = ⟨x, hx⟩ := e.apply_symm_apply ⟨x, hx⟩
        have h2 : e (e.symm ⟨x, hx⟩) = (e.symm ⟨x, hx⟩) • e 1 := by
          simpa using map_smul e (e.symm ⟨x, hx⟩) (1 : R)
        exact congrArg Subtype.val (h2.symm.trans h1)
    let pP : (Fin n → R) →ₗ[R] P := Submodule.linearProjOfIsCompl P Q hPQ
    let φ : (Fin n → R) →ₗ[R] R := e.symm.toLinearMap.comp pP
    have hφv : φ v = 1 := by
      have hpv : pP v = e 1 := Submodule.linearProjOfIsCompl_apply_left hPQ (e 1)
      change e.symm (pP v) = 1
      rw [hpv, e.symm_apply_apply]
    have hv_sum : v = ∑ i : Fin n, v i • Pi.single i (1 : R) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hsum1 : ∑ i : Fin n, v i * φ (Pi.single i (1 : R)) = 1 := by
      calc
        ∑ i : Fin n, v i * φ (Pi.single i (1 : R))
            = φ (∑ i : Fin n, v i • Pi.single i (1 : R)) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_smul, smul_eq_mul]
        _ = φ v := by rw [← hv_sum]
        _ = 1 := hφv
    have hex_unit : ∃ i : Fin n, IsUnit (v i) := by
      by_contra hall
      push_neg at hall
      have hmem : ∀ i : Fin n, v i * φ (Pi.single i (1 : R)) ∈ IsLocalRing.maximalIdeal R := by
        intro i
        have hvi : v i ∈ IsLocalRing.maximalIdeal R :=
          (IsLocalRing.mem_maximalIdeal (v i)).2 (hall i)
        exact Ideal.mul_mem_right _ _ hvi
      have h1mem : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
        rw [← hsum1]
        exact Submodule.sum_mem _ fun i _ => hmem i
      exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h1mem isUnit_one)
    exact ⟨v, hex_unit, hspan⟩
  · intro v w ⟨iv, hiv⟩ ⟨iw, hiw⟩
    constructor
    · intro hEq
      have hw_mem : w ∈ Submodule.span R ({v} : Set (Fin n → R)) := by
        rw [hEq]; exact Submodule.subset_span rfl
      have hv_mem : v ∈ Submodule.span R ({w} : Set (Fin n → R)) := by
        rw [← hEq]; exact Submodule.subset_span rfl
      rcases Submodule.mem_span_singleton.1 hw_mem with ⟨a, ha⟩
      rcases Submodule.mem_span_singleton.1 hv_mem with ⟨b, hb⟩
      have hba : (b * a) * v iv = v iv := by
        have h1 : (b * a) • v = v := by rw [mul_smul, ha, hb]
        simpa using congrFun h1 iv
      have hba1 : b * a = 1 := by
        rcases hiv with ⟨u, hu⟩
        have hmul := congrArg (· * (↑u⁻¹ : R)) hba
        simp only [← hu, mul_assoc, Units.mul_inv, mul_one] at hmul
        exact hmul
      let ua : Rˣ := Units.mkOfMulEqOne a b (by rw [mul_comm]; exact hba1)
      refine ⟨ua, ha, fun u' hu' => ?_⟩
      ext
      have h1 : (u' : R) * v iv = (ua : R) * v iv := by
        have := congrFun (hu'.trans ha.symm) iv
        simpa [ua] using this
      rcases hiv with ⟨uv, huv⟩
      have hmul := congrArg (· * (↑uv⁻¹ : R)) h1
      simp only [← huv, mul_assoc, Units.mul_inv, mul_one] at hmul
      exact hmul
    · rintro ⟨u, hu, -⟩
      apply le_antisymm
      · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
        refine ⟨(↑u⁻¹ : R), ?_⟩
        rw [← hu, smul_smul, Units.inv_mul, one_smul]
      · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
        exact ⟨(u : R), hu⟩
