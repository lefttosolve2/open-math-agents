import OMAStatements.S_mo_435681
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_435681.main := by
  intro G _ H r hr hr1 c f
  have hfac : ∀ g x, ((OMA.S_mo_435681.factor r hr g x : H) : G) = (r (g • x))⁻¹ * (g * r x) :=
    fun g x => rfl
  have hmul : ∀ g h x, OMA.S_mo_435681.factor r hr (g * h) x =
      OMA.S_mo_435681.factor r hr g (h • x) * OMA.S_mo_435681.factor r hr h x := by
    intro g h x
    apply Subtype.ext
    rw [Subgroup.coe_mul, hfac, hfac, hfac, mul_smul]
    group
  have hsmul1 : ∀ k : H, (k : G) • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
    intro k
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    exact QuotientGroup.eq.mpr (by simpa using H.inv_mem k.2)
  have hrx : ∀ x : G ⧸ H, r x • ((1 : G) : G ⧸ H) = x := by
    intro x; rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, hr]
  refine ⟨fun g h x => ?_, fun h => ?_, fun F hF hFc => ⟨fun x => F (r x) ((1 : G) : G ⧸ H),
    fun g x => ?_⟩⟩
  · simp only [f, hmul, map_mul, toAdd_mul]
  · simp only [f]
    congr 2
    apply Subtype.ext
    rw [hfac, hsmul1, hr1]
    group
  · have e1 : g * r x = r (g • x) * (OMA.S_mo_435681.factor r hr g x : G) := by
      rw [hfac]; group
    have c1 := hF g (r x) ((1 : G) : G ⧸ H)
    rw [hrx] at c1
    have c2 := hF (r (g • x)) (OMA.S_mo_435681.factor r hr g x) ((1 : G) : G ⧸ H)
    rw [hsmul1, hFc, ← e1] at c2
    simp only [f]
    linarith
