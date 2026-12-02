import OMAStatements.S_mo_405534
import Mathlib

namespace Mo405534

theorem partA {G : Type*} {H : Type*} [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] [IsTopologicalGroup G] [ConnectedSpace G] (q : G →* H)
    [DiscreteTopology (MonoidHom.ker q)] (hq : Function.Surjective q) :
    ∃ e : (G ⧸ Subgroup.center G) ≃* (H ⧸ Subgroup.center H),
      ∀ g, e (QuotientGroup.mk g) = QuotientGroup.mk (q g) := by
  have key : ∀ g : G, q g ∈ Subgroup.center H → g ∈ Subgroup.center G := by
    intro g hg
    rw [Subgroup.mem_center_iff] at hg ⊢
    have hmem : ∀ x : G, g * x * g⁻¹ * x⁻¹ ∈ MonoidHom.ker q := by
      intro x
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, ← hg (q x)]
      group
    have hc : Continuous (fun x : G => (⟨g * x * g⁻¹ * x⁻¹, hmem x⟩ : MonoidHom.ker q)) := by
      apply Continuous.subtype_mk
      fun_prop
    intro x
    have h1 : (⟨g * x * g⁻¹ * x⁻¹, hmem x⟩ : MonoidHom.ker q)
        = ⟨g * 1 * g⁻¹ * 1⁻¹, hmem 1⟩ :=
      PreconnectedSpace.constant inferInstance hc
    have h2 : g * x * g⁻¹ * x⁻¹ = g * 1 * g⁻¹ * 1⁻¹ := congrArg Subtype.val h1
    have h3 : g * x * g⁻¹ * x⁻¹ = 1 := by
      rw [h2]
      group
    calc x * g = (g * x * g⁻¹ * x⁻¹)⁻¹ * (g * x) := by group
      _ = g * x := by rw [h3, inv_one, one_mul]
  have hφ : Function.Surjective ((QuotientGroup.mk' (Subgroup.center H)).comp q) :=
    (QuotientGroup.mk'_surjective _).comp hq
  have hker : Subgroup.center G = ((QuotientGroup.mk' (Subgroup.center H)).comp q).ker := by
    ext g
    rw [MonoidHom.mem_ker]
    show g ∈ Subgroup.center G ↔ (QuotientGroup.mk (q g) : H ⧸ Subgroup.center H) = 1
    rw [QuotientGroup.eq_one_iff]
    constructor
    · intro hg
      rw [Subgroup.mem_center_iff] at hg ⊢
      intro h
      obtain ⟨x, rfl⟩ := hq h
      rw [← map_mul, ← map_mul, hg x]
    · exact key g
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ hφ), fun g => rfl⟩

noncomputable def mulE (c : ℝ) (hc : c ≠ 0) : ℝ ≃ₜ+ ℝ where
  toFun x := c * x
  invFun x := c⁻¹ * x
  left_inv x := inv_mul_cancel_left₀ hc x
  right_inv x := mul_inv_cancel_left₀ hc x
  map_add' x y := mul_add c x y
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

def pw {M : Type} [TopologicalSpace M] [Add M] (f : M ≃ₜ+ M) : ℕ → (M ≃ₜ+ M)
  | 0 => ContinuousAddEquiv.refl M
  | n + 1 => (pw f n).trans f

theorem pw_apply {M : Type} [TopologicalSpace M] [Add M] (f : M ≃ₜ+ M) (n : ℕ) (x : M) :
    pw f n x = f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show f (pw f n x) = f^[n + 1] x
    rw [ih, Function.iterate_succ_apply']

theorem mulE_iter (c : ℝ) (hc : c ≠ 0) (n : ℕ) (x : ℝ) :
    (mulE c hc)^[n] x = c ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    show c * (c ^ n * x) = c ^ (n + 1) * x
    ring

theorem ord_eq (ψ : AddCircle (1 : ℝ) ≃ₜ+ AddCircle (1 : ℝ)) (u : AddCircle (1 : ℝ)) :
    addOrderOf (ψ u) = addOrderOf u :=
  addOrderOf_injective ψ.toAddEquiv.toAddMonoidHom ψ.toAddEquiv.injective u

def permS (ψ : AddCircle (1 : ℝ) ≃ₜ+ AddCircle (1 : ℝ)) (k : ℕ) :
    Equiv.Perm {u : AddCircle (1 : ℝ) // addOrderOf u = k} where
  toFun u := ⟨ψ u.1, (ord_eq ψ u.1).trans u.2⟩
  invFun u := ⟨ψ.symm u.1, (ord_eq ψ.symm u.1).trans u.2⟩
  left_inv u := Subtype.ext (ψ.symm_apply_apply u.1)
  right_inv u := Subtype.ext (ψ.apply_symm_apply u.1)

theorem permS_pow (ψ : AddCircle (1 : ℝ) ≃ₜ+ AddCircle (1 : ℝ)) (k : ℕ) (n : ℕ)
    (u : {u : AddCircle (1 : ℝ) // addOrderOf u = k}) :
    ((permS ψ k ^ n) u).1 = ψ^[n] u.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ← ih]
    rfl

theorem iter_fix (ψ : AddCircle (1 : ℝ) ≃ₜ+ AddCircle (1 : ℝ)) (x : AddCircle (1 : ℝ)) :
    ψ^[Nat.card (Equiv.Perm {u : AddCircle (1 : ℝ) // addOrderOf u = addOrderOf x})] x = x := by
  have h := permS_pow ψ (addOrderOf x)
    (Nat.card (Equiv.Perm {u : AddCircle (1 : ℝ) // addOrderOf u = addOrderOf x})) ⟨x, rfl⟩
  rw [pow_card_eq_one'] at h
  exact h.symm

theorem partC : ¬ ∃ e : (ℝ ≃ₜ+ ℝ) ≃ (AddCircle (1 : ℝ) ≃ₜ+ AddCircle (1 : ℝ)),
    ∀ a b, e (a.trans b) = (e a).trans (e b) := by
  rintro ⟨e, he⟩
  have hrefl : e (ContinuousAddEquiv.refl ℝ) = ContinuousAddEquiv.refl (AddCircle (1 : ℝ)) := by
    have h1 := he (ContinuousAddEquiv.refl ℝ) (ContinuousAddEquiv.refl ℝ)
    have h2 : (ContinuousAddEquiv.refl ℝ).trans (ContinuousAddEquiv.refl ℝ)
        = ContinuousAddEquiv.refl ℝ := ContinuousAddEquiv.ext (fun x => rfl)
    rw [h2] at h1
    apply ContinuousAddEquiv.ext
    intro x
    have h4 : (e (ContinuousAddEquiv.refl ℝ)) x
        = (e (ContinuousAddEquiv.refl ℝ)) ((e (ContinuousAddEquiv.refl ℝ)) x) :=
      congrArg (fun r : AddCircle (1 : ℝ) ≃ₜ+ AddCircle (1 : ℝ) => r x) h1
    exact ((e (ContinuousAddEquiv.refl ℝ)).injective h4).symm
  have hpw : ∀ (b : ℝ ≃ₜ+ ℝ) (n : ℕ), e (pw b n) = pw (e b) n := by
    intro b n
    induction n with
    | zero => exact hrefl
    | succ n ih =>
      show e ((pw b n).trans b) = (pw (e b) n).trans (e b)
      rw [he, ih]
  have h2ne : (2 : ℝ) ≠ 0 := two_ne_zero
  have hfix : ∀ x : AddCircle (1 : ℝ), IsOfFinAddOrder x → e (mulE 2 h2ne) x = x := by
    intro x hx
    have hk : 0 < addOrderOf x := hx.addOrderOf_pos
    have : Finite {u : AddCircle (1 : ℝ) // addOrderOf u = addOrderOf x} :=
      Nat.finite_of_card_ne_zero (by
        rw [AddCircle.card_addOrderOf_eq_totient]
        exact (Nat.totient_pos.mpr hk).ne')
    have hN : 0 < Nat.card (Equiv.Perm {u : AddCircle (1 : ℝ) // addOrderOf u = addOrderOf x}) :=
      Nat.card_pos
    have hcpos : (0 : ℝ) < (2 : ℝ) ^ ((Nat.card
        (Equiv.Perm {u : AddCircle (1 : ℝ) // addOrderOf u = addOrderOf x}) : ℝ)⁻¹) :=
      Real.rpow_pos_of_pos two_pos _
    have hcN : ((2 : ℝ) ^ ((Nat.card
        (Equiv.Perm {u : AddCircle (1 : ℝ) // addOrderOf u = addOrderOf x}) : ℝ)⁻¹)) ^
        (Nat.card (Equiv.Perm {u : AddCircle (1 : ℝ) // addOrderOf u = addOrderOf x})) = 2 :=
      Real.rpow_inv_natCast_pow (by norm_num) hN.ne'
    have hroot : pw (mulE _ hcpos.ne')
        (Nat.card (Equiv.Perm {u : AddCircle (1 : ℝ) // addOrderOf u = addOrderOf x}))
        = mulE 2 h2ne := by
      apply ContinuousAddEquiv.ext
      intro t
      rw [pw_apply, mulE_iter, hcN]
      rfl
    rw [← hroot, hpw, pw_apply]
    exact iter_fix _ x
  have hdense : DenseRange (fun r : ℚ => ((r : ℝ) : AddCircle (1 : ℝ))) :=
    (QuotientAddGroup.mk_surjective.denseRange).comp Rat.denseRange_cast continuous_quotient_mk'
  have hEq : (fun x => e (mulE 2 h2ne) x) = fun x => x := by
    refine Continuous.ext_on hdense (e (mulE 2 h2ne)).continuous_toFun continuous_id ?_
    rintro _ ⟨r, rfl⟩
    apply hfix
    rw [AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div]
    exact ⟨r, by simp⟩
  have h5 : e (mulE 2 h2ne) = e (ContinuousAddEquiv.refl ℝ) := by
    rw [hrefl]
    exact ContinuousAddEquiv.ext (fun x => congrFun hEq x)
  have h6 := e.injective h5
  have h8 : (2 : ℝ) * 1 = 1 := congrArg (fun r : ℝ ≃ₜ+ ℝ => r 1) h6
  norm_num at h8

end Mo405534

theorem OMA.solution : type_of% @OMA.S_mo_405534.main := ⟨fun q _ hq _ => Mo405534.partA q hq, AddCircle.isCoveringMap_coe (1 : ℝ), Mo405534.partC⟩
