import OMAStatements.S_mo_219890

open OMA.S_mo_219890 Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_219890.main := by
  intro n G _ _ _ _ _ _ _ H _ Y _ _ _ b hb
  have coset_mul (h : H) (g : G) : coset H (h.val * g) = coset H g := by
    symm
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    simpa [mul_assoc] using h.property
  have memH (g : G) : g * (b (coset H g))⁻¹ ∈ H :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact (hb (coset H g)))
  let c (g : G) : H := ⟨_, memH g⟩
  have decomp (g : G) : (c g).val * b (coset H g) = g := by simp [c]
  have recovering (q : Cosets H) (h : H) : coset H (h.val * b q) = q :=
    (coset_mul h _).trans (hb q)
  constructor
  · intro y
    let v (g : G) : Y := c g • y (coset H g)
    have coord (q : Cosets H) (h : H) : v (h.val * b q) = h • y q := by
      have hc : c (h.val * b q) = h := by
        apply Subtype.ext
        change (h.val * b q) * (b (coset H (h.val * b q)))⁻¹ = _
        simp [recovering]
      simp [v, hc, recovering]
    have pre (U : Set Y) : {g : G | ∃ (q : Cosets H) (h : H),
        g = h.val * b q ∧ h • y q ∈ U} = v ⁻¹' U := by
      ext g
      constructor
      · rintro ⟨q, h, rfl, hh⟩
        simpa [coord] using hh
      · intro hg
        exact ⟨coset H g, c g, (decomp g).symm, hg⟩
    have determined (f : EquivariantMaps H Y) (hf : ∀ q, f.val (b q) = y q) (g : G) :
        f.val g = v g := by
      calc
        f.val g = f.val ((c g).val * b (coset H g)) := congrArg f.val (decomp g).symm
        _ = _ := by rw [f.property, hf] <;> rfl
    constructor
    · rintro ⟨f, hf, _⟩ U hU
      rw [pre, ← funext (determined f hf)]
      exact hU.preimage f.val.continuous
    · intro ho
      have hv : Continuous v := continuous_def.mpr (fun U hU => (pre U) ▸ ho U hU)
      have act (h : H) (g : G) : v (h.val * g) = h • v g := by
        calc
          v (h.val * g) = v (((h * c g : H) : G) * b (coset H g)) := by
            simp only [Subgroup.coe_mul, mul_assoc, decomp]
          _ = _ := by rw [coord, mul_smul] <;> rfl
      let f : EquivariantMaps H Y := ⟨⟨v, hv⟩, act⟩
      refine ⟨f, fun q => ?_, fun f' hf' => Subtype.ext (ContinuousMap.ext (determined f' hf'))⟩
      simpa [f] using coord q (1 : H)
  · intro T l F f
    have test (p : EquivariantMaps H Y) (K : Set G) (U : Set Y) :
        MapsTo p.val K U ↔ ∀ q (h : H), h.val * b q ∈ K → h • p.val (b q) ∈ U := by
      constructor
      · intro hp q h hk
        rw [← p.property]
        exact hp hk
      · intro hp g hg
        have hw := hp (coset H g) (c g) (by simpa [decomp] using hg)
        rwa [← p.property, decomp] at hw
    rw [tendsto_subtype_rng, ContinuousMap.tendsto_nhds_compactOpen]
    simp only [test]
