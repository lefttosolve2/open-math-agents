import OMAStatements.S_mo_365086
import Mathlib

namespace OMA.W195

open OMA.S_mo_365086

noncomputable def fn (N : ℕ) : (Fin N → ℂˣ) →* Aut (Fin N) where
  toFun z := LinearEquiv.piCongrRight (fun i => LinearEquiv.smulOfUnit (z i))
  map_one' := by ext v i; simp [LinearEquiv.smulOfUnit]
  map_mul' a b := by ext v i; simp [LinearEquiv.smulOfUnit, mul_smul]

noncomputable def fg (N : ℕ) : Equiv.Perm (Fin N) →* Aut (Fin N) where
  toFun σ := LinearEquiv.funCongrLeft ℂ ℂ σ⁻¹
  map_one' := by ext v i; simp
  map_mul' a b := by ext v i; simp

abbrev Gp (N : ℕ) := (Fin N → ℂˣ) ⋊[mulAutArrow] Equiv.Perm (Fin N)

lemma compat (N : ℕ) (g : Equiv.Perm (Fin N)) :
    (fn N).comp (mulAutArrow g).toMonoidHom = (MulAut.conj (fg N g)).toMonoidHom.comp (fn N) := by
  ext z v i
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  simp [fn, fg, LinearEquiv.smulOfUnit, Equiv.Perm.inv_def]
  rfl

noncomputable def rr (N : ℕ) : Gp N →* Aut (Fin N) :=
  SemidirectProduct.lift (fn N) (fg N) (compat N)

lemma rr_apply (N : ℕ) (x : Gp N) (v : Fin N → ℂ) (i : Fin N) :
    rr N x v i = (x.left i : ℂ) * v (x.right⁻¹ i) := by
  change (fn N x.left * fg N x.right) v i = _
  change (fn N x.left) (fg N x.right v) i = _
  simp [fn, fg, LinearEquiv.smulOfUnit, Equiv.Perm.inv_def]
  rfl

lemma rr_inj (N : ℕ) : Function.Injective (rr N) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have key : ∀ (v : Fin N → ℂ) (i : Fin N), (x.left i : ℂ) * v (x.right⁻¹ i) = v i := by
    intro v i
    rw [← rr_apply, hx]
    rfl
  have hinv : ∀ i, x.right⁻¹ i = i := by
    intro i
    by_contra hne
    have hne2 : x.right.symm i ≠ i := hne
    have := key (Pi.single i 1) i
    simp [Pi.single_apply, hne2] at this
  have hr : x.right = 1 := by
    have : x.right⁻¹ = 1 := Equiv.ext hinv
    exact inv_eq_one.mp this
  have hl : x.left = 1 := by
    funext i
    have := key (fun _ => 1) i
    apply Units.ext
    simpa using this
  ext
  · simp [hl]
  · simp [hr]

lemma diag_comm {I : Type} (u1 u2 : Aut I) (h1 : actsDiagonally u1) (h2 : actsDiagonally u2) :
    u1 * u2 = u2 * u1 := by
  obtain ⟨d1, hd1⟩ := h1
  obtain ⟨d2, hd2⟩ := h2
  ext v i
  change u1 (u2 v) i = u2 (u1 v) i
  rw [hd1, hd2, hd2, hd1]
  ring

end OMA.W195

open OMA.W195 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365086.main) := by
  intro h
  obtain ⟨c, hc⟩ := h 0
  obtain ⟨A, -, -, hAi, P, hP⟩ := hc (Fin (c + 2)) (Fin (c + 2)) (by simp) (Gp (c + 2))
    (Equiv.Perm (Fin (c + 2))) (rr (c + 2)) SemidirectProduct.inl SemidirectProduct.rightHom
    (rr_inj (c + 2)) SemidirectProduct.inl_injective SemidirectProduct.rightHom_surjective
    SemidirectProduct.range_inl_eq_ker_rightHom
    ⟨fun i j => if i = j then 1 else 0, by
      intro z v i
      rw [rr_apply]
      simp only [SemidirectProduct.left_inl, SemidirectProduct.right_inl, inv_one,
        Equiv.Perm.coe_one, id_eq]
      congr 1
      rw [Finset.prod_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
      simp⟩
  have hcomm : ∀ g h : Gp (c + 2), SemidirectProduct.rightHom g ∈ A →
      SemidirectProduct.rightHom h ∈ A → g * h = h * g := by
    intro g h hg hh
    apply rr_inj
    have e := diag_comm _ _ (hP g hg) (hP h hh)
    have e2 := congrArg (fun x => P⁻¹ * x * P) e
    simpa [mul_assoc, map_mul] using e2
  have hA : A = ⊥ := by
    rw [eq_bot_iff]
    intro a ha
    rw [Subgroup.mem_bot]
    have hk : ∀ k, a⁻¹ k = k := by
      intro k
      let z : Fin (c + 2) → ℂˣ := fun i => if i = k then Units.mk0 2 two_ne_zero else 1
      have e := hcomm (SemidirectProduct.inr a) (SemidirectProduct.inl z) (by simpa using ha)
        (by simp)
      have e2 : (SemidirectProduct.inl (mulAutArrow a z) : Gp (c + 2)) =
          SemidirectProduct.inl z := by
        rw [SemidirectProduct.inl_aut, e]
        simp [mul_assoc]
      have e3 := congrFun (SemidirectProduct.inl_injective e2) k
      change z (a⁻¹ k) = z k at e3
      by_contra hne
      have hne2 : a.symm k ≠ k := hne
      have h1 : z (a⁻¹ k) = 1 := by simp [z, hne2]
      have h2 : z k = Units.mk0 2 two_ne_zero := by simp [z]
      rw [h1, h2] at e3
      have := congrArg Units.val e3
      norm_num at this
    have : a⁻¹ = 1 := Equiv.ext hk
    exact inv_eq_one.mp this
  rw [hA, Subgroup.index_bot, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at hAi
  have := Nat.self_le_factorial (c + 2)
  omega

