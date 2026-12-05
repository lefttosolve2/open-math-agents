import OMAStatements.S_mo_430232
import Mathlib

open OMA.S_mo_430232 in
theorem OMA.solution : type_of% @OMA.S_mo_430232.main := by
  intro α G _ _ letter hsurj
  -- word evaluation is multiplicative
  have hmul : ∀ u v : List α, evalWord letter (u ++ v) =
      evalWord letter u * evalWord letter v := by
    intro u v
    simp [evalWord]
  -- the candidate left quotients, indexed by group elements
  let Q : G → Language α := fun g => {v | evalWord letter v = g⁻¹}
  have hQ : ∀ u : List α,
      Language.leftQuotient ({w | evalWord letter w = 1} : Language α) u =
        Q (evalWord letter u) := by
    intro u
    ext v
    show evalWord letter (u ++ v) = 1 ↔ evalWord letter v = (evalWord letter u)⁻¹
    rw [hmul]
    constructor
    · intro h
      exact eq_inv_of_mul_eq_one_right h
    · intro h
      rw [h, mul_inv_cancel]
  have hrange :
      Set.range (Language.leftQuotient ({w | evalWord letter w = 1} : Language α)) =
        Set.range Q := by
    ext L
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨_, (hQ u).symm⟩
    · rintro ⟨g, rfl⟩
      obtain ⟨u, rfl⟩ := hsurj g
      exact ⟨u, hQ u⟩
  have hinj : Function.Injective Q := by
    intro g h hgh
    obtain ⟨v, hv⟩ := hsurj g⁻¹
    have hmem : v ∈ Q h := by
      rw [← hgh]
      exact hv
    have h2 : evalWord letter v = h⁻¹ := hmem
    rw [hv] at h2
    exact inv_injective h2
  have hreg : Language.IsRegular ({w | evalWord letter w = 1} : Language α) ↔
      (Set.range Q).Finite := by
    have h0 := Language.isRegular_iff_finite_range_leftQuotient
      (L := ({w | evalWord letter w = 1} : Language α))
    rw [hrange] at h0
    exact h0
  refine Iff.trans hreg ?_
  constructor
  · intro hfin
    have hfin' : Finite (Set.range Q) := hfin.to_subtype
    exact Finite.of_injective (fun g => (⟨Q g, g, rfl⟩ : Set.range Q))
      (fun g h hgh => hinj (Subtype.ext_iff.mp hgh))
  · intro hfin
    exact Set.finite_range Q
