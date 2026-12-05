import OMAStatements.S_mo_242374
import Mathlib
private theorem planes {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B] (d : A →ₗ[ℝ] B) (hd : Function.Surjective d) (P : Submodule ℝ A) : IsCompl d.ker P ↔ ∃! s : B →ₗ[ℝ] A, d.comp s = LinearMap.id ∧ s.range = P := by
  constructor
  · intro hc
    let f := d.comp P.subtype
    have hinj : Function.Injective f := by
      apply LinearMap.ker_eq_bot.mp
      apply le_antisymm _ bot_le
      intro x hx
      have hx' : (x : A) ∈ d.ker := hx
      exact Subtype.ext ((Submodule.disjoint_def.mp hc.disjoint) _ hx' x.property)
    have hsur : Function.Surjective f := by
      intro y
      obtain ⟨x, rfl⟩ := hd y
      have hx : x ∈ d.ker ⊔ P := by rw [hc.sup_eq_top]; trivial
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
      exact ⟨⟨b,hb⟩, by simp [map_add, LinearMap.mem_ker.mp ha, f]⟩
    let e := LinearEquiv.ofBijective f ⟨hinj,hsur⟩
    let s := P.subtype.comp e.symm.toLinearMap
    have hid : d.comp s = LinearMap.id := by ext y; exact e.apply_symm_apply y
    have hr : s.range = P := by dsimp only [s]; rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
    refine ⟨s, ⟨hid,hr⟩, ?_⟩
    rintro t ⟨ht,htr⟩
    ext y
    have hm : t y ∈ P := htr ▸ LinearMap.mem_range_self t y
    have hz : (⟨t y,hm⟩ : P) = e.symm y := hinj (by change d (t y) = e (e.symm y); rw [e.apply_symm_apply]; exact DFunLike.congr_fun ht y)
    exact congrArg Subtype.val hz
  · rintro ⟨s, ⟨hs, rfl⟩, _⟩
    have h (y) : d (s y) = y := DFunLike.congr_fun hs y
    constructor
    · apply Submodule.disjoint_def.mpr
      rintro x hx ⟨y,rfl⟩
      have hy := LinearMap.mem_ker.mp hx
      rw [h] at hy
      simp [hy]
    · apply codisjoint_iff.mpr
      apply top_unique
      intro x _
      exact Submodule.mem_sup.mpr ⟨x - s (d x), by simp [LinearMap.mem_ker, h], s (d x), ⟨_,rfl⟩, sub_add_cancel _ _⟩

theorem OMA.solution : type_of% @OMA.S_mo_242374.main := by
  intros
  apply planes
  assumption
