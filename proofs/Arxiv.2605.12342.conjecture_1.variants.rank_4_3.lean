import FormalConjectures.Arxiv.«2605.12342».Conjecture1

namespace Arxiv.«2605.12342»

open Equiv.Perm

/-- The four linear forms on `𝔽₃²` (up to scaling). -/
private def frm (d : Fin 4) (p : Fin 3 × Fin 3) : Fin 3 :=
  match d with
  | 0 => p.1
  | 1 => p.2
  | 2 => p.1 + p.2
  | 3 => p.1 + 2 * p.2

/-- The pair `(a, b)` preserves the affine line `frm d = c` of the `3 × 3` grid. -/
private def Pres (d : Fin 4) (c : Fin 3) (a b : Equiv.Perm (Fin 3)) : Prop :=
  ∀ p : Fin 3 × Fin 3, frm d (a p.1, b p.2) = c ↔ frm d p = c

private instance (d : Fin 4) (c : Fin 3) (a b : Equiv.Perm (Fin 3)) : Decidable (Pres d c a b) := by
  unfold Pres; infer_instance

/-- Parity of a permutation of `Fin 3`, as a Boolean (`true` for the rotations). -/
private def ev (a : Equiv.Perm (Fin 3)) : Bool := decide (a 1 = a 0 + 1)

private lemma sign_eq (a : Equiv.Perm (Fin 3)) : sign a = if ev a then 1 else -1 := by
  have h : ∀ a : Equiv.Perm (Fin 3), a = 1 ∨ a = finRotate 3 ∨ a = finRotate 3 * finRotate 3 ∨
      a = Equiv.swap 0 1 ∨ a = Equiv.swap 0 2 ∨ a = Equiv.swap 1 2 := by decide
  have hr : sign (finRotate 3) = 1 := by rw [sign_finRotate]; norm_num
  rcases h a with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Equiv.Perm.sign_one, if_pos (by decide)]
  · rw [hr, if_pos (by decide)]
  · rw [Equiv.Perm.sign_mul, hr, if_pos (by decide)]; rfl
  · rw [sign_swap (by decide), if_neg (by decide)]
  · rw [sign_swap (by decide), if_neg (by decide)]
  · rw [sign_swap (by decide), if_neg (by decide)]

private lemma key : ∀ a b a' b' : Equiv.Perm (Fin 3), ev a = ev b → ev a' = ev b' →
    (ev a = true ∧ ev a' = true) ∨ ∃ d c, Pres d c a b ∧ Pres d c a' b' := by
  decide

private lemma app_inv (a : Equiv.Perm (Fin 3)) (q : Fin 3) : a (a⁻¹ q) = q := by
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

private lemma final : ∀ d c, ¬ (Pres d c (finRotate 3) 1 ∧ Pres d c 1 (finRotate 3)) := by
  decide

private lemma ev_eq_of_sign_eq {a b : Equiv.Perm (Fin 3)} (h : sign a = sign b) : ev a = ev b := by
  rw [sign_eq, sign_eq] at h
  by_cases h1 : ev a <;> by_cases h2 : ev b <;> simp_all

/-- Abstract form of the argument: a group mapping to `S₃ × S₃` with image the equal-parity
subgroup `Γ_{3 ⊕ 3}` is not `2`-generated. -/
private lemma no_two_gen {Γ : Type*} [Group Γ] (π₁ π₂ : Γ →* Equiv.Perm (Fin 3))
    (hev : ∀ g, ev (π₁ g) = ev (π₂ g))
    (hs1 : ∃ g, π₁ g = finRotate 3 ∧ π₂ g = 1) (hs2 : ∃ g, π₁ g = 1 ∧ π₂ g = finRotate 3)
    (hodd : ∃ g, ev (π₁ g) = false) :
    ∀ h₁ h₂ : Γ, Subgroup.closure {h₁, h₂} ≠ ⊤ := by
  intro h₁ h₂ htop
  rcases key (π₁ h₁) (π₂ h₁) (π₁ h₂) (π₂ h₂) (hev h₁) (hev h₂) with ⟨e1, e2⟩ | ⟨d, c, P1, P2⟩
  · have hle : Subgroup.closure {h₁, h₂} ≤ (sign.comp π₁).ker := by
      rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · show sign (π₁ x) = 1
        rw [sign_eq, if_pos e1]
      · show sign (π₁ x) = 1
        rw [sign_eq, if_pos e2]
    rw [htop] at hle
    obtain ⟨g, hg⟩ := hodd
    have h1 : sign (π₁ g) = 1 := hle (Subgroup.mem_top g)
    rw [sign_eq, hg] at h1
    exact absurd h1 (by decide)
  · let K : Subgroup Γ :=
      { carrier := {g | Pres d c (π₁ g) (π₂ g)}
        mul_mem' := by
          intro x y hx hy p
          show frm d ((π₁ (x * y)) p.1, (π₂ (x * y)) p.2) = c ↔ frm d p = c
          rw [map_mul, map_mul]
          exact (hx (π₁ y p.1, π₂ y p.2)).trans (hy p)
        one_mem' := by
          intro p
          show frm d ((π₁ 1) p.1, (π₂ 1) p.2) = c ↔ frm d p = c
          rw [map_one, map_one]
          exact Iff.rfl
        inv_mem' := by
          intro x hx p
          show frm d ((π₁ x⁻¹) p.1, (π₂ x⁻¹) p.2) = c ↔ frm d p = c
          rw [map_inv, map_inv]
          have := hx ((π₁ x)⁻¹ p.1, (π₂ x)⁻¹ p.2)
          rw [app_inv, app_inv] at this
          exact this.symm }
    have hle : Subgroup.closure {h₁, h₂} ≤ K := by
      rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact P1
      · exact P2
    rw [htop] at hle
    have hall : ∀ g : Γ, Pres d c (π₁ g) (π₂ g) := fun g => hle (Subgroup.mem_top g)
    obtain ⟨g1, a1, b1⟩ := hs1
    obtain ⟨g2, a2, b2⟩ := hs2
    have q1 := hall g1
    have q2 := hall g2
    rw [a1, b1] at q1
    rw [a2, b2] at q2
    exact final d c ⟨q1, q2⟩

/-- Index of the perfect matching of `Fin 4` containing the pair `{x, y}`
(the matching `k` pairs `3` with `k`). -/
private def mtN (x y : ℕ) : ℕ := if x = 3 then y else if y = 3 then x else 3 - x - y

/-- The action of `S₄` on the three perfect matchings of `Fin 4`. -/
private def act (σ : Equiv.Perm (Fin 4)) (k : Fin 3) : Fin 3 :=
  ⟨mtN (σ 3).val (σ k.castSucc).val % 3, Nat.mod_lt _ (by norm_num)⟩

set_option maxRecDepth 100000 in
private lemma act_mul : ∀ σ τ : Equiv.Perm (Fin 4), ∀ k : Fin 3,
    act (σ * τ) k = act σ (act τ k) := by
  decide

private lemma act_one (k : Fin 3) : act 1 k = k := by
  revert k; decide

/-- The classical surjection `S₄ → S₃`. -/
private def actHom : Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 3) where
  toFun σ :=
    { toFun := act σ
      invFun := act σ⁻¹
      left_inv := fun k => by rw [← act_mul, inv_mul_cancel, act_one]
      right_inv := fun k => by rw [← act_mul, mul_inv_cancel, act_one] }
  map_one' := by ext k; simp [act_one]
  map_mul' σ τ := by ext k; simp [act_mul]

private lemma ev_actHom_swap : ∀ x y : Fin 4, x ≠ y → ev (actHom (Equiv.swap x y)) = false := by
  decide

private lemma sign_actHom (σ : Equiv.Perm (Fin 4)) : sign (actHom σ) = sign σ := by
  have h : (sign.comp actHom : Equiv.Perm (Fin 4) →* ℤˣ) = sign := by
    apply MonoidHom.eq_of_eqOn_dense Equiv.Perm.closure_isSwap
    rintro σ ⟨x, y, hxy, rfl⟩
    show sign (actHom (Equiv.swap x y)) = sign (Equiv.swap x y)
    rw [sign_swap hxy, sign_eq, ev_actHom_swap x y hxy]
    rfl
  exact DFunLike.congr_fun h σ

private lemma exists_actHom_rot : ∃ σ : Equiv.Perm (Fin 4), actHom σ = finRotate 3 := by
  decide

theorem solution :
    ∀ h₁ h₂ : gammaSubgroup 4 3, Subgroup.closure {h₁, h₂} ≠ ⊤ := by
  have hmem : ∀ g : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 3),
      g ∈ gammaSubgroup 4 3 ↔ sign g.1 = sign g.2 := by
    intro g
    rw [← mul_inv_eq_one]
    simp [gammaSubgroup, signDiffHom, MonoidHom.mem_ker]
  refine no_two_gen (actHom.comp ((MonoidHom.fst _ _).comp (gammaSubgroup 4 3).subtype))
    ((MonoidHom.snd _ _).comp (gammaSubgroup 4 3).subtype) ?_ ?_ ?_ ?_
  · intro g
    apply ev_eq_of_sign_eq
    show sign (actHom g.1.1) = sign g.1.2
    rw [sign_actHom]
    exact (hmem g.1).mp g.2
  · obtain ⟨σ, hσ⟩ := exists_actHom_rot
    have hs : sign σ = 1 := by rw [← sign_actHom, hσ, sign_finRotate]; norm_num
    exact ⟨⟨(σ, 1), (hmem _).mpr (by rw [hs]; simp)⟩, hσ, rfl⟩
  · have hr : sign (finRotate 3) = 1 := by rw [sign_finRotate]; norm_num
    exact ⟨⟨(1, finRotate 3), (hmem _).mpr (by rw [hr]; simp)⟩, show actHom 1 = 1 from map_one actHom, rfl⟩
  · refine ⟨⟨(Equiv.swap 0 1, Equiv.swap 0 1), (hmem _).mpr ?_⟩, ev_actHom_swap 0 1 (by decide)⟩
    rw [sign_swap (by decide), sign_swap (by decide)]

end Arxiv.«2605.12342»

theorem OMA.solution : type_of% @Arxiv.«2605.12342».conjecture_1.variants.rank_4_3 := @Arxiv.«2605.12342».solution
