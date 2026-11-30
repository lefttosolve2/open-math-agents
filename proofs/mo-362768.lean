import OMAStatements.S_mo_362768
import Mathlib

namespace OMA.P362768

theorem perm3_order3 : ∀ σ : Equiv.Perm (Fin 3), σ ^ 3 = 1 → σ ≠ 1 →
    σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ σ = (Equiv.swap 0 1 * Equiv.swap 1 2) ^ 2 := by
  decide

theorem perm3_c3 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ^ 3 = 1 := by decide

theorem perm3_ne : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ≠ 1 := by decide

theorem perm3_noncomm : Equiv.swap (0 : Fin 3) 1 * (Equiv.swap 0 1 * Equiv.swap 1 2) ≠
    (Equiv.swap 0 1 * Equiv.swap 1 2) * Equiv.swap 0 1 := by decide

theorem aut_comm {H : Type} [Group H] (a : H) (σ ρ : MulAut H)
    (hs : σ a = a ∨ σ a = a⁻¹) (hr : ρ a = a ∨ ρ a = a⁻¹) :
    (σ * ρ * σ⁻¹ * ρ⁻¹) a = a := by
  have inv_of : ∀ τ : MulAut H, (τ a = a → τ⁻¹ a = a) ∧ (τ a = a⁻¹ → τ⁻¹ a = a⁻¹) := by
    intro τ
    constructor
    · intro h
      calc τ⁻¹ a = τ⁻¹ (τ a) := by rw [h]
        _ = a := by simp
    · intro h
      have h' : τ a⁻¹ = a := by rw [map_inv, h, inv_inv]
      calc τ⁻¹ a = τ⁻¹ (τ a⁻¹) := by rw [h']
        _ = a⁻¹ := by simp
  simp only [MulAut.mul_apply]
  rcases hs with hs | hs <;> rcases hr with hr | hr
  · rw [(inv_of ρ).1 hr, (inv_of σ).1 hs, hr, hs]
  · rw [(inv_of ρ).2 hr, map_inv, (inv_of σ).1 hs, map_inv, hr, inv_inv, hs]
  · rw [(inv_of ρ).1 hr, (inv_of σ).2 hs, map_inv, hr, map_inv, hs, inv_inv]
  · rw [(inv_of ρ).2 hr, map_inv, (inv_of σ).2 hs, inv_inv, hr, map_inv, hs, inv_inv]

end OMA.P362768

theorem OMA.solution : type_of% @OMA.S_mo_362768.main := by
  intro H _
  refine ⟨fun φ => ?_⟩
  set c0 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2 with hc0
  set c : commutator H := φ.symm c0 with hc
  set a : H := (c : H) with ha
  have hc3 : c ^ 3 = 1 := by
    apply φ.injective
    rw [map_pow, hc, MulEquiv.apply_symm_apply, map_one]
    exact OMA.P362768.perm3_c3
  have hc1 : c ≠ 1 := by
    intro h
    apply OMA.P362768.perm3_ne
    have := congrArg φ h
    rwa [hc, MulEquiv.apply_symm_apply, map_one] at this
  have key : ∀ x : H, MulAut.conj x a = a ∨ MulAut.conj x a = a⁻¹ := by
    intro x
    have hmem : x * a * x⁻¹ ∈ commutator H :=
      (inferInstance : (commutator H).Normal).conj_mem a c.2 x
    set b : commutator H := ⟨x * a * x⁻¹, hmem⟩ with hb
    have hb3 : φ b ^ 3 = 1 := by
      rw [← map_pow]
      have : b ^ 3 = 1 := by
        apply Subtype.ext
        simp only [hb, Subgroup.coe_pow, Subgroup.coe_one]
        rw [conj_pow, ha, ← Subgroup.coe_pow, hc3]
        simp
      rw [this, map_one]
    have hb1 : φ b ≠ 1 := by
      intro h
      have hb' : b = 1 := φ.injective (by rw [h, map_one])
      have e : x * a * x⁻¹ = 1 := congrArg Subtype.val hb'
      have e2 : a = 1 := by
        calc a = x⁻¹ * (x * a * x⁻¹) * x := by group
          _ = 1 := by rw [e]; group
      exact hc1 (Subtype.ext e2)
    rcases OMA.P362768.perm3_order3 (φ b) hb3 hb1 with h | h
    · left
      have : b = c := by
        apply φ.injective
        rw [h, hc, MulEquiv.apply_symm_apply]
      have := congrArg Subtype.val this
      simpa [MulAut.conj_apply, hb, ha] using this
    · right
      have : b = c⁻¹ := by
        apply φ.injective
        rw [h, map_inv, hc, MulEquiv.apply_symm_apply]
        rw [← hc0]
        have : c0 ^ 3 = 1 := OMA.P362768.perm3_c3
        rw [eq_inv_iff_mul_eq_one, ← pow_succ]
        exact this
      have := congrArg Subtype.val this
      simpa [MulAut.conj_apply, hb, ha] using this
  have hle : commutator H ≤ Subgroup.centralizer {a} := by
    rw [commutator_def, Subgroup.commutator_le]
    intro g _ h _
    rw [Subgroup.mem_centralizer_iff, commutatorElement_def]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    have e := OMA.P362768.aut_comm a (MulAut.conj g) (MulAut.conj h) (key g) (key h)
    rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, MulAut.conj_apply] at e
    calc a * (g * h * g⁻¹ * h⁻¹)
        = (g * h * g⁻¹ * h⁻¹ * a * (g * h * g⁻¹ * h⁻¹)⁻¹) * (g * h * g⁻¹ * h⁻¹) := by rw [e]
      _ = g * h * g⁻¹ * h⁻¹ * a := by group
  set t : commutator H := φ.symm (Equiv.swap 0 1) with ht
  have htc := hle t.2
  rw [Subgroup.mem_centralizer_iff] at htc
  have e := htc a (Set.mem_singleton a)
  apply OMA.P362768.perm3_noncomm
  have : t * c = c * t := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    exact e.symm
  have := congrArg φ this
  rwa [map_mul, map_mul, ht, hc, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at this
