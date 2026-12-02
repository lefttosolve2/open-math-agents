import OMAStatements.S_mo_206946
import Mathlib

open OMA.S_mo_206946

abbrev W160GL := Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)

abbrev W160N := W160GL × W160GL

def w160swap : MulAut W160N := MulEquiv.prodComm

def w160phi : Multiplicative ℤ →* MulAut W160N := zpowersHom (MulAut W160N) w160swap

abbrev W160G := W160N ⋊[w160phi] Multiplicative ℤ

def w160z : W160GL := ⟨!![0, 1; 1, 1], !![1, 1; 1, 0], by decide, by decide⟩

def w160T : F →* W160G := FreeGroup.lift (fun i => if i = 0 then
  SemidirectProduct.inr (Multiplicative.ofAdd 1) else if i = 1 then
  SemidirectProduct.inl (w160z, 1) else 1)

def w160par : F →* Multiplicative (ZMod 2) :=
  ((Int.castAddHom (ZMod 2)).toMultiplicative).comp (SemidirectProduct.rightHom.comp w160T)

def w160L : Subgroup F := w160par.ker

lemma w160_phi_one (x : F) (hx : x ∈ w160L) : w160phi (w160T x).right = 1 := by
  have h : ((Multiplicative.toAdd (w160T x).right : ℤ) : ZMod 2) = 0 := hx
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  obtain ⟨k, hk⟩ := h
  have hs : w160swap * w160swap = 1 := by
    ext x <;> rfl
  simp only [w160phi, zpowersHom_apply, hk, zpow_mul]
  rw [zpow_natCast, pow_two, hs, one_zpow]

def w160σ : w160L →* W160GL where
  toFun x := (w160T x.1).left.1
  map_one' := by simp
  map_mul' x y := by
    simp only [Subgroup.coe_mul, map_mul, SemidirectProduct.mul_left]
    rw [w160_phi_one x.1 x.2]
    rfl

lemma w160_irred : IsIrred w160σ := by
  refine ⟨by norm_num, fun W hW => ?_⟩
  have hL : FreeGroup.of 1 ∈ w160L := by
    show w160par _ = 1
    simp [w160par, w160T]
  have hact : ∀ v ∈ W, w160z.val.mulVec v ∈ W := by
    intro v hv
    have e : act w160σ ⟨_, hL⟩ v = w160z.val.mulVec v := by
      simp [act, w160σ, w160T]
    rw [← e]
    exact hW ⟨_, hL⟩ v hv
  have span : ∀ v u : Fin 2 → ZMod 2, v ≠ 0 → ∃ c1 c2 : ZMod 2,
      u = c1 • v + c2 • w160z.val.mulVec v := by decide
  by_cases h : ∃ v ∈ W, v ≠ 0
  · right
    obtain ⟨v, hv, hv0⟩ := h
    rw [eq_top_iff]
    intro u _
    obtain ⟨c1, c2, rfl⟩ := span v u hv0
    exact W.add_mem (W.smul_mem _ hv) (W.smul_mem _ (hact v hv))
  · left
    rw [Submodule.eq_bot_iff]
    intro v hv
    by_contra h0
    exact h ⟨v, hv, h0⟩

lemma w160_cube (v : Fin 2 → ZMod 2) :
    v + w160z.val.mulVec v + (w160z.val * w160z.val).mulVec v = 0 := by
  revert v; decide

lemma w160_two (v : Fin 2 → ZMod 2) : v + v = 0 := by
  revert v; decide

lemma w160_phi1 : w160phi (Multiplicative.ofAdd 1) = w160swap := by
  simp [w160phi]

lemma w160_key (g : F) (hg : g ∈ w160L) (hσ : w160σ ⟨g, hg⟩ = w160z)
    (hw : (FreeGroup.of 0)⁻¹ * g * FreeGroup.of 0 ∈ w160L)
    (hσw : w160σ ⟨_, hw⟩ = 1) :
    g ∈ Subgroup.closure (M w160σ ∪ {FreeGroup.of 0}) := by
  set H := Subgroup.closure (M w160σ ∪ {FreeGroup.of 0})
  have ha : FreeGroup.of 0 ∈ H := Subgroup.subset_closure (Or.inr rfl)
  have h3 : g * g * g ∈ H := by
    apply Subgroup.subset_closure
    left
    refine ⟨w160L.mul_mem (w160L.mul_mem hg hg) hg, fun f hf => ?_⟩
    show f (⟨g, hg⟩ * ⟨g, hg⟩ * ⟨g, hg⟩) = 0
    rw [hf, hf]
    simp only [act, map_mul, hσ, Units.val_mul]
    rw [← w160_cube (f ⟨g, hg⟩)]
  have h2 : g * g ∈ H := by
    set w := (FreeGroup.of 0)⁻¹ * g * FreeGroup.of 0
    have hσw' : w160σ ⟨w, hw⟩ = 1 := hσw
    have hww : w * w ∈ H := by
      apply Subgroup.subset_closure
      left
      refine ⟨w160L.mul_mem hw hw, fun f hf => ?_⟩
      show f (⟨w, hw⟩ * ⟨w, hw⟩) = 0
      rw [hf]
      simp only [act, hσw', Units.val_one, Matrix.one_mulVec]
      exact w160_two _
    have := H.mul_mem (H.mul_mem ha hww) (H.inv_mem ha)
    convert this using 1
    simp only [w]
    group
  have := H.mul_mem h3 (H.inv_mem h2)
  convert this using 1
  group

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_206946.main) := by
  intro h
  apply h 2 2 w160L w160σ Nat.prime_two (Subgroup.finiteIndex_ker _) w160_irred
  refine ⟨FreeGroup.of 0, ?_⟩
  rw [eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
  have hL1 : FreeGroup.of 1 ∈ w160L := by
    show w160par _ = 1
    simp [w160par, w160T]
  have hw1 : (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 ∈ w160L := by
    show w160par _ = 1
    simp [w160par, w160T]
  have k1 := w160_key (FreeGroup.of 1) hL1 (by simp [w160σ, w160T]) hw1
    (by simp [w160σ, w160T]; rw [w160_phi1]; rfl)
  rintro _ ⟨i, rfl⟩
  rcases i with _ | _ | i
  · exact Subgroup.subset_closure (Or.inr rfl)
  · exact k1
  · have hLi : FreeGroup.of 1 * FreeGroup.of (i + 2) ∈ w160L := by
      show w160par _ = 1
      simp [w160par, w160T]
    have hwi : (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1 * FreeGroup.of (i + 2)) * FreeGroup.of 0
        ∈ w160L := by
      show w160par _ = 1
      simp [w160par, w160T]
    have ki := w160_key _ hLi (by simp [w160σ, w160T]) hwi
      (by simp [w160σ, w160T]; rw [w160_phi1]; rfl)
    have := Subgroup.mul_mem _ (Subgroup.inv_mem _ k1) ki
    simpa using this
