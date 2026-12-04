import OMAStatements.S_mo_231449
import Mathlib

theorem OMA.mo231449_inv {G : Type} [Group G] [Fintype G] [DecidableEq G] (τ : G)
    (hτ : τ * τ = 1) (hne : τ ≠ 1) :
    Equiv.Perm.sign (Equiv.mulLeft τ) = (-1 : ℤˣ) ^ (Fintype.card G / 2) := by
  have hσ2 : (Equiv.mulLeft τ) ^ 2 = 1 := by
    ext g
    simp [sq, ← mul_assoc, hτ]
  have hct := Equiv.Perm.cycleType_of_pow_prime_eq_one (p := 2) hσ2
  have hsupp : (Equiv.mulLeft τ).support = Finset.univ := by
    ext g
    simp only [Equiv.Perm.mem_support, Equiv.coe_mulLeft, Finset.mem_univ, iff_true]
    intro h
    exact hne (by simpa using h)
  have hsum := Equiv.Perm.sum_cycleType (Equiv.mulLeft τ)
  rw [hsupp, Finset.card_univ] at hsum
  set c := Multiset.card (Equiv.mulLeft τ).cycleType with hc
  have h2 : Fintype.card G = c * 2 := by
    rw [← hsum, hct, Multiset.sum_replicate, smul_eq_mul]
  rw [Equiv.Perm.sign_of_cycleType, hct, Multiset.sum_replicate, Multiset.card_replicate,
    smul_eq_mul, h2, Nat.mul_div_cancel _ (by norm_num), pow_add, pow_mul', neg_one_sq,
    one_pow, one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_231449.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn g
    have hswap : ∀ σ ∈ {σ : Equiv.Perm (Fin n) | σ.IsSwap},
        (Equiv.Perm.sign.comp (MulAction.toPermHom (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)))) σ
          = (1 : Equiv.Perm (Fin n) →* ℤˣ) σ := by
      rintro σ ⟨x, y, hxy, rfl⟩
      rw [MonoidHom.one_apply, MonoidHom.comp_apply]
      have hne : Equiv.swap x y ≠ 1 := by
        intro h
        have := congrArg (fun f => f x) h
        simp [Equiv.swap_apply_left] at this
        exact hxy this.symm
      have := OMA.mo231449_inv (Equiv.swap x y) (Equiv.swap_mul_self x y) hne
      have e : MulAction.toPermHom (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) (Equiv.swap x y)
          = Equiv.mulLeft (Equiv.swap x y) := by ext; rfl
      rw [e, this, Fintype.card_perm, Fintype.card_fin]
      obtain ⟨m, hm⟩ := Nat.dvd_factorial (show 0 < 4 by norm_num) hn
      rw [hm, show 4 * m / 2 = 2 * m by omega, pow_mul, neg_one_sq, one_pow]
    have hext := MonoidHom.eq_of_eqOn_dense Equiv.Perm.closure_isSwap hswap
    have := congrArg (fun f => f g) hext
    simp only [MonoidHom.comp_apply, MonoidHom.one_apply] at this
    have e : MulAction.toPermHom (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) g
        = Equiv.mulLeft g := by ext; rfl
    rw [e] at this
    exact this
  · rw [OMA.mo231449_inv _ (Equiv.swap_mul_self _ _) (by decide)]
    decide
  · rw [OMA.mo231449_inv _ (Equiv.swap_mul_self _ _) (by decide)]
    decide
