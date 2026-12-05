import OMAStatements.S_mo_190770

/-!
# Proof for MO 190770

Every commutator `g * h * g⁻¹ * h⁻¹` in `Equiv.Perm (Fin 3)` lies in the kernel of
`Equiv.Perm.sign`, hence has sign `1`. By explicit enumeration of the six permutations of
`Fin 3`:
- The three odd permutations are transpositions `swap 0 1`, `swap 0 2`, `swap 1 2`
  (sign `-1 ≠ 1`), so none is a commutator.
- The three even permutations are `1`, `c = swap 0 1 * swap 1 2`, and `c⁻¹`.
  They satisfy `[1, 1] = 1`, `[swap 0 1, c] = c`, and `[c, swap 0 1] = c⁻¹`,
  and satisfy `orderOf 1 = 1 ≠ 2`, `orderOf c ≠ 2` (`c ^ 2 ≠ 1`), and
  `orderOf c⁻¹ ≠ 2` (`(c⁻¹) ^ 2 ≠ 1`).
-/

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr rfl)

private lemma sign_comm_eq_one (g h : Equiv.Perm (Fin 3)) :
    Equiv.Perm.sign (g * h * g⁻¹ * h⁻¹) = 1 := by
  simp only [map_mul, map_inv]
  have h1 : Equiv.Perm.sign g * Equiv.Perm.sign h *
      (Equiv.Perm.sign g)⁻¹ * (Equiv.Perm.sign h)⁻¹ =
      (Equiv.Perm.sign g * (Equiv.Perm.sign g)⁻¹) *
      (Equiv.Perm.sign h * (Equiv.Perm.sign h)⁻¹) := by
    rw [mul_assoc (Equiv.Perm.sign g), mul_comm (Equiv.Perm.sign h) (Equiv.Perm.sign g)⁻¹,
      ← mul_assoc (Equiv.Perm.sign g)]
    simp only [mul_assoc]
  rw [h1, mul_inv_cancel, mul_inv_cancel, mul_one]

private lemma perm_ext3 {σ τ : Equiv.Perm (Fin 3)}
    (h0 : σ 0 = τ 0) (h1 : σ 1 = τ 1) (h2 : σ 2 = τ 2) : σ = τ := by
  apply Equiv.Perm.ext
  intro x
  rcases fin3_cases x with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2

private lemma perm_fin3_cases (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
    σ = (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ ∨
    σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 := by
  have hne01 : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
  have hne02 : σ 0 ≠ σ 2 := fun h => absurd (σ.injective h) (by decide)
  have hne12 : σ 1 ≠ σ 2 := fun h => absurd (σ.injective h) (by decide)
  rcases fin3_cases (σ 0) with h0 | h0 | h0 <;>
    rcases fin3_cases (σ 1) with h1 | h1 | h1 <;>
    rcases fin3_cases (σ 2) with h2 | h2 | h2
  all_goals
    try
      (exfalso
       simp only [h0, h1, h2] at hne01 hne02 hne12
       first | exact hne01 rfl | exact hne02 rfl | exact hne12 rfl)
  · left
    exact perm_ext3 h0 h1 h2
  · right; right; right; right; right
    exact perm_ext3 h0 h1 h2
  · right; right; right; left
    exact perm_ext3 h0 h1 h2
  · right; left
    exact perm_ext3 h0 h1 h2
  · right; right; left
    exact perm_ext3 h0 h1 h2
  · right; right; right; right; left
    exact perm_ext3 h0 h1 h2

theorem OMA.solution : type_of% @OMA.S_mo_190770.main := by
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hswap_inv : ∀ a b : Fin 3, (Equiv.swap a b)⁻¹ = Equiv.swap a b := fun a b => by
    rfl
  have hc_inv : c⁻¹ = Equiv.swap 1 2 * Equiv.swap 0 1 := by
    simp [c, mul_inv_rev, hswap_inv]
  have hsc : s * c * s⁻¹ * c⁻¹ = c := by
    apply Equiv.Perm.ext
    intro x
    rcases fin3_cases x with rfl | rfl | rfl <;>
      simp [s, c, hc_inv, hswap_inv, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff]
  have hcs : c * s * c⁻¹ * s⁻¹ = c⁻¹ := by
    apply Equiv.Perm.ext
    intro x
    rcases fin3_cases x with rfl | rfl | rfl <;>
      simp [s, c, hc_inv, hswap_inv, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff]
  have hc2 : c ^ 2 ≠ 1 := by
    intro h
    have h0 := congrArg (fun τ : Equiv.Perm (Fin 3) => τ 0) h
    simp [c, sq, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff] at h0
  have hcinv2 : (c⁻¹) ^ 2 ≠ 1 := by
    intro h
    have h0 := congrArg (fun τ : Equiv.Perm (Fin 3) => τ 0) h
    simp [hc_inv, sq, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff] at h0
  constructor
  · intro g h hord
    have hsign : Equiv.Perm.sign (g * h * g⁻¹ * h⁻¹) = 1 := sign_comm_eq_one g h
    have hpow : (g * h * g⁻¹ * h⁻¹) ^ 2 = 1 := by
      rw [← hord, pow_orderOf_eq_one]
    rcases perm_fin3_cases (g * h * g⁻¹ * h⁻¹) with h1 | hc | hci | hs1 | hs2 | hs3
    · rw [h1, orderOf_one] at hord
      exact absurd hord (by decide)
    · rw [hc] at hpow
      exact hc2 hpow
    · rw [hci] at hpow
      exact hcinv2 hpow
    · rw [hs1, Equiv.Perm.sign_swap (by decide)] at hsign
      exact absurd hsign (by decide)
    · rw [hs2, Equiv.Perm.sign_swap (by decide)] at hsign
      exact absurd hsign (by decide)
    · rw [hs3, Equiv.Perm.sign_swap (by decide)] at hsign
      exact absurd hsign (by decide)
  · intro σ
    constructor
    · rintro ⟨g, h, rfl⟩
      exact sign_comm_eq_one g h
    · intro hsign
      rcases perm_fin3_cases σ with rfl | rfl | rfl | hs1 | hs2 | hs3
      · exact ⟨1, 1, by simp⟩
      · exact ⟨s, c, hsc.symm⟩
      · exact ⟨c, s, hcs.symm⟩
      · rw [hs1, Equiv.Perm.sign_swap (by decide)] at hsign
        exact absurd hsign (by decide)
      · rw [hs2, Equiv.Perm.sign_swap (by decide)] at hsign
        exact absurd hsign (by decide)
      · rw [hs3, Equiv.Perm.sign_swap (by decide)] at hsign
        exact absurd hsign (by decide)
