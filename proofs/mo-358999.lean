import OMAStatements.S_mo_358999
import Mathlib

open scoped Matrix.Norms.L2Operator

private lemma encodeSet (s : Finset ℂ) (h0 : 0 ∈ s) : ∃ f g : ℂ → ℂ, f 0 = 0 ∧ g 0 = 0 ∧ Continuous g ∧ (∀ z, star (f z) = f z) ∧ ∀ z ∈ s, g (f z) = z := by
  classical
  let e := Fintype.equivFin (↥s)
  let k (x : ℂ) : ℕ := if h : x ∈ s then (e ⟨x,h⟩).val else 0
  let f (x : ℂ) : ℂ := (k x : ℂ) - (k 0 : ℂ)
  have hf : Set.InjOn f (↑s : Set ℂ) := by
    intro a ha b hb h
    change a ∈ s at ha
    change b ∈ s at hb
    have he : k a = k b := Nat.cast_injective (R := ℂ) (sub_left_inj.mp h)
    have hev : (e ⟨a,ha⟩).val = (e ⟨b,hb⟩).val := by simpa [k, ha, hb] using he
    exact congrArg Subtype.val (e.injective (Fin.ext hev))
  let p := Lagrange.interpolate s f id
  have hg (z) (hz : z ∈ s) : p.eval (f z) = z := Lagrange.eval_interpolate_at_node id hf hz
  have hf0 : f 0 = 0 := sub_self _
  exact ⟨f, p.eval, hf0, by simpa only [hf0] using hg 0 h0, p.continuous, by intro z; simp [f], hg⟩

theorem OMA.solution : type_of% @OMA.S_mo_358999.main := by
  classical
  intro n B _ φ hsurj y hy
  have hfin : (quasispectrum ℂ y).Finite := by rw [quasispectrum_eq_spectrum_union_zero]; exact y.finite_spectrum.union (Set.finite_singleton _)
  have hz : 0 ∈ hfin.toFinset := by simp [quasispectrum_eq_spectrum_union_zero]
  obtain ⟨f,g,hf0,hg0,hgc,hfs,hgf⟩ := encodeSet _ hz
  let s := cfcₙ f y
  have hs : star s = s := by
    change star (cfcₙ f y) = _
    rw [← cfcₙ_star]; exact cfcₙ_congr (fun z _ => hfs z)
  obtain ⟨a,ha⟩ := hsurj s
  let t := (2 : ℂ)⁻¹ • (a + star a)
  have ht : IsSelfAdjoint t := by simp [isSelfAdjoint_iff,t,star_smul,add_comm]
  have hφt : φ t = s := by dsimp [t]; rw [map_smul, map_add, map_star, ha, hs]; module
  have hc : Continuous φ := AddMonoidHomClass.continuous_of_bound φ 1 (fun x => by simpa using NonUnitalStarAlgHom.norm_apply_le φ x)
  refine ⟨cfcₙ g t, cfcₙ_predicate _ _, ?_⟩
  rw [φ.map_cfcₙ g t hgc.continuousOn hg0 hc ht.isStarNormal (hφt ▸ (show IsSelfAdjoint s from hs).isStarNormal), hφt]
  change cfcₙ g (cfcₙ f y) = y
  rw [← cfcₙ_comp g f y hgc.continuousOn hg0 (hfin.continuousOn f) hf0 hy]
  exact (cfcₙ_congr (g := id) (a := y) (fun z hz' => hgf z (by simpa using hz'))).trans (cfcₙ_id ℂ y hy)
