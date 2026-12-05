import OMAStatements.S_mo_177489
import Mathlib
open CategoryTheory
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_177489.main := by
  let H := lp (fun _ : ℕ => ℂ) 2
  have single_ne (n : ℕ) : (lp.single 2 n 1 : H) ≠ 0 := by
    intro h
    have he := congrArg (fun v : H => v n) h
    simp [lp.single_apply] at he
  refine ⟨H, inferInstance, inferInstance, inferInstance,
    fun x y => (innerSL ℂ y).smulRight x, ?_, ?_, ?_, ?_⟩
  · intros; rfl
  · intro T h
    apply ContinuousLinearMap.ext
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · have he := congrArg (fun f : H →L[ℂ] H => f x) (h x x)
      change T (⟪x, x⟫_ℂ • x) = 0 at he
      rw [map_smul] at he
      exact (smul_eq_zero.mp he).resolve_left (inner_self_ne_zero.mpr hx)
  · intro c h
    exact (mul_eq_zero.mp (h (lp.single 2 0 1) (lp.single 2 0 1))).resolve_right
      (inner_self_ne_zero.mpr (single_ne 0))
  · intro ⟨e⟩
    let R := H →L[ℂ] H
    let I : Submodule R R := {
      carrier := {T | ∃ n : ℕ, ∀ m ≥ n, T (lp.single 2 m 1) = 0}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro T S ⟨n, hn⟩ ⟨m, hm⟩
        exact ⟨max n m, fun k hk => by simp [hn k (le_trans (le_max_left ..) hk), hm k (le_trans (le_max_right ..) hk)]⟩
      smul_mem' := by
        rintro S T ⟨n, hn⟩
        exact ⟨n, fun k hk => by change S (T _) = 0; rw [hn k hk, map_zero]⟩ }
    let f : ModuleCat.of R I ⟶ ModuleCat.of R R := ModuleCat.ofHom I.subtype
    have hf : Mono f := (ModuleCat.mono_iff_injective f).2 Subtype.val_injective
    have hsplit : IsSplitMono f := by
      let g := e.inverse.map f
      have hg : Function.Injective g := (ModuleCat.mono_iff_injective g).1 inferInstance
      obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective g.hom (LinearMap.ker_eq_bot.mpr hg)
      refine IsSplitMono.mk' ⟨e.inverse.preimage (ModuleCat.ofHom r), ?_⟩
      apply e.inverse.map_injective
      rw [Functor.map_comp, Functor.map_preimage, e.inverse.map_id]
      apply ModuleCat.Hom.ext
      exact hr
    let r := retraction f
    let P : R := (r.hom 1).val
    obtain ⟨n, hn⟩ := (r.hom 1).property
    let x : H := lp.single 2 n 1
    let T : R := (innerSL ℂ x).smulRight x
    have hT : T ∈ I := by
      refine ⟨n + 1, fun m hm => ?_⟩
      change ⟪(lp.single 2 n (1:ℂ) : lp (fun _ : ℕ => ℂ) 2), lp.single 2 m 1⟫_ℂ • x = 0
      rw [lp.inner_single_right, lp.single_apply, Pi.single_eq_of_ne (show m ≠ n by omega), inner_zero_left, zero_smul]
    have hTP : T * P = T := by
      have h := congrArg (fun k : ModuleCat.of R I ⟶ ModuleCat.of R I =>
        (k.hom ⟨T, hT⟩).val) (IsSplitMono.id f)
      change (r.hom T).val = T at h
      have hh := r.hom.map_smul T (1 : R)
      have hh' := congrArg Subtype.val hh
      change (r.hom (T * 1)).val = T * P at hh'
      simpa using hh'.symm.trans (by simpa using h)
    have h0 := congrArg (fun S : R => S x) hTP
    change T (P x) = T x at h0
    rw [hn n le_rfl, map_zero] at h0
    have hx : x ≠ 0 := single_ne n
    exact (smul_ne_zero (inner_self_ne_zero.mpr hx) hx) (show ⟪x, x⟫_ℂ • x = 0 from h0.symm)
