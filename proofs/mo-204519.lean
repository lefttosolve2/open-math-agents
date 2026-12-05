import OMAStatements.S_mo_204519
open scoped BigOperators
open OMA.S_mo_204519
namespace OMAAux_S_mo_204519

theorem main_aux :
    ∀ (n : ℕ) (f : (Fin n → ZMod 2) → Bool),
      let s := (Finset.univ.filter fun x => f x = true).card
      walsh f 0 = (2 : ℤ)^n - 2 * s ∧
      (∀ γ ≠ 0, |walsh f γ| ≤ 2 * (s : ℤ)) ∧
      (0 < n → s ≤ n → ∃ γ ≠ 0, |walsh f γ| = 2 * (s : ℤ))  := by
  intro n f s
  have sg : ∀ a : ZMod 2, sign (a + 1) = -sign a := by decide
  have ab : ∀ a : ZMod 2, |sign a| = 1 := by decide
  have z2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have vanish : ∀ γ : Fin n → ZMod 2, γ ≠ 0 → ∑ x, sign (dot x γ) = 0 := by
    intro γ hγ
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hγ
    have j1 : γ j = 1 := (z2 (γ j)).resolve_left hj
    let e : Fin n → ZMod 2 := Pi.single j 1
    have h1 : ∑ x : Fin n → ZMod 2, sign (dot (x + e) γ) = ∑ x : Fin n → ZMod 2, sign (dot x γ) :=
      Fintype.sum_equiv (Equiv.addRight e) (fun x => sign (dot (x + e) γ)) (fun x => sign (dot x γ)) (fun _ => rfl)
    have h2 : ∀ x : Fin n → ZMod 2, sign (dot (x + e) γ) = -sign (dot x γ) := by
      intro x
      have : dot (x + e) γ = dot x γ + 1 := by
        simp only [dot, e, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single j]
        · rw [Pi.single_eq_same, one_mul, j1]
        · intro b _ hb
          rw [Pi.single_eq_of_ne hb, zero_mul]
        · intro h
          exact absurd (Finset.mem_univ j) h
      rw [this, sg]
    rw [Finset.sum_congr rfl (fun x _ => h2 x), Finset.sum_neg_distrib] at h1
    omega
  set S := Finset.univ.filter (fun x => f x = true) with hS
  have split : ∀ γ : Fin n → ZMod 2, walsh f γ = ∑ x, sign (dot x γ) - 2 * ∑ x ∈ S, sign (dot x γ) := by
    intro γ
    rw [hS, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    unfold walsh
    refine Finset.sum_congr rfl fun x _ => ?_
    cases f x
    · simp
    · simp
      ring
  have at0 : walsh f 0 = (2 : ℤ) ^ n - 2 * s := by
    rw [split]
    have : ∀ x : Fin n → ZMod 2, sign (dot x 0) = 1 := by
      intro x
      simp [dot, sign]
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
    push_cast
    rfl
  have nz : ∀ γ : Fin n → ZMod 2, γ ≠ 0 → |walsh f γ| = 2 * |∑ x ∈ S, sign (dot x γ)| := by
    intro γ hγ
    rw [split, vanish γ hγ, zero_sub, abs_neg, abs_mul, abs_two]
  refine ⟨at0, fun γ hγ => ?_, fun hn hsn => ?_⟩
  · rw [nz γ hγ]
    have : |∑ x ∈ S, sign (dot x γ)| ≤ (S.card : ℤ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simp [ab]
    have e : (s : ℤ) = S.card := rfl
    omega
  · have : ∃ γ : Fin n → ZMod 2, γ ≠ 0 ∧ ∃ c : ZMod 2, ∀ x ∈ S, dot x γ = c := by
      rcases Finset.eq_empty_or_nonempty S with h | ⟨x0, hx0⟩
      · refine ⟨Pi.single ⟨0, hn⟩ 1, ?_, 0, fun x hx => ?_⟩
        · intro e
          have := congrFun e ⟨0, hn⟩
          rw [Pi.single_eq_same] at this
          exact one_ne_zero this
        · rw [h] at hx
          exact absurd hx (Finset.notMem_empty x)
      let L : ((Fin n → ZMod 2) × ZMod 2) →ₗ[ZMod 2] (S → ZMod 2) :=
        { toFun := fun p x => dot x.1 p.1 - p.2
          map_add' := fun p q => by
            funext x
            simp only [dot, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
            ring
          map_smul' := fun c p => by
            funext x
            simp only [dot, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            rw [mul_sub, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun i _ => by ring }
      have ker : LinearMap.ker L ≠ ⊥ := by
        refine LinearMap.ker_ne_bot_of_finrank_lt ?_
        rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self, Module.finrank_pi,
          Fintype.card_coe]
        have : S.card ≤ n := hsn
        omega
      obtain ⟨p, hp, p0⟩ := (Submodule.ne_bot_iff _).mp ker
      have all : ∀ x ∈ S, dot x p.1 = p.2 := by
        intro x hx
        have := congrFun (LinearMap.mem_ker.mp hp) ⟨x, hx⟩
        exact sub_eq_zero.mp this
      refine ⟨p.1, fun h => p0 ?_, p.2, all⟩
      refine Prod.ext h ?_
      have := all x0 hx0
      rw [h] at this
      simp [dot] at this
      exact this.symm
    obtain ⟨γ, hγ, c, hc⟩ := this
    refine ⟨γ, hγ, ?_⟩
    rw [nz γ hγ, Finset.sum_congr rfl (fun x hx => by rw [hc x hx]), Finset.sum_const, nsmul_eq_mul, abs_mul, ab,
      mul_one, Nat.abs_cast]
end OMAAux_S_mo_204519

theorem OMA.solution : type_of% @OMA.S_mo_204519.main := by exact @OMAAux_S_mo_204519.main_aux
