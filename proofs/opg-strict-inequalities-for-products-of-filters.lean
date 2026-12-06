import OMAStatements.S_opg_strict_inequalities_for_products_of_filters
import Mathlib.Order.Filter.Curry

open Filter Set
open scoped Topology
open OMA.S_opg_strict_inequalities_for_products_of_filters

theorem OMA.solution : type_of% @OMA.S_opg_strict_inequalities_for_products_of_filters.main := by
  let P := 𝓝[>] (0 : ℝ)
  have sp {S : Set ℝ} (h : Meshes P S) {t : ℝ} (ht : 0 < t) : ∃ x ∈ S, 0 < x ∧ x < t :=
    h (Ioo 0 t) (Ioo_mem_nhdsGT ht)
  let low : Set (ℝ × ℝ) := {p | p.1 < p.2}
  let upp : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have m2 {r : Set (ℝ × ℝ)} (hr : MeetsRectangles P P r) : r ∈ second P P :=
    iInf_le (fun r : {r : Set (ℝ × ℝ) // MeetsRectangles P P r} => 𝓟 r.1) ⟨r, hr⟩ (mem_principal_self r)
  have h2 : second P P = ⊥ := empty_mem_iff_bot.mp <| mem_of_superset (inter_mem
    (m2 (r := {p | p.1 < p.2}) fun X Y hx hy => let ⟨y, hyY, hy0, _⟩ := sp hy one_pos; let ⟨x, hxX, _, hxy⟩ := sp hx hy0; ⟨(x, y), ⟨hxX, hyY⟩, hxy⟩)
    (m2 (r := {p | p.2 < p.1}) fun X Y hx hy => let ⟨x, hxX, hx0, _⟩ := sp hx one_pos; let ⟨y, hyY, _, hyx⟩ := sp hy hx0; ⟨(x, y), ⟨hxX, hyY⟩, hyx⟩))
    fun p h => (lt_asymm (show p.1 < p.2 from h.1) h.2).elim
  have hne : oblique P P ≠ ⊥ := by
    have hle : Filter.map Prod.swap (P.curry P) ≤ oblique P P := le_iInf fun ⟨R, S, hS, hR⟩ => by
      refine le_principal_iff.mpr ?_
      change {y | {x | (x, y) ∈ R} ∈ P} ∈ P
      refine mem_of_superset hS fun y hy => ?_
      by_contra hn
      have hx : Meshes P {x | (x, y) ∉ R} := fun T ht => by
        by_contra h; exact hn <| mem_of_superset ht fun x hxt => by by_contra hxy; exact h ⟨x, hxy, hxt⟩
      obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩ := hR _ {y} hx fun T ht => ⟨y, rfl, ht hy⟩
      cases hb; exact ha hab
    intro eq
    obtain ⟨y, hy⟩ := (inferInstance : P.NeBot).nonempty_of_mem <| hle (eq ▸ empty_mem_iff_bot.mpr rfl)
    obtain ⟨_, h'⟩ := (inferInstance : P.NeBot).nonempty_of_mem hy
    exact h'
  have hle : oblique P P ≤ P ×ˢ P := fun R hR => by
    obtain ⟨A, hA, B, hB, sub⟩ := mem_prod_iff.mp hR
    exact (iInf_le (fun r : {r : Set (ℝ × ℝ) // ∃ t ∈ P, MeetsRectangles P (𝓟 t) r} => 𝓟 r.1)
      ⟨A ×ˢ B, B, hB, fun X Y hx hy => let ⟨x, hxX, hxa⟩ := hx A hA; let ⟨y, hyY, hyb⟩ := hy B Subset.rfl; ⟨(x, y), ⟨hxX, hyY⟩, hxa, hyb⟩⟩)
      (mem_principal.mpr sub)
  have hlow : low ∈ oblique P P :=
    (iInf_le (fun r : {r : Set (ℝ × ℝ) // ∃ t ∈ P, MeetsRectangles P (𝓟 t) r} => 𝓟 r.1)
      ⟨low, Ioi 0, self_mem_nhdsWithin, fun X Y hx hy =>
        let ⟨y, hyY, hy0⟩ := hy _ Subset.rfl; let ⟨x, hxX, _, hxy⟩ := sp hx hy0; ⟨(x, y), ⟨hxX, hyY⟩, hxy⟩⟩)
      (mem_principal_self low)
  have hnp : low ∉ P ×ˢ P := fun h => by
    obtain ⟨A, hA, B, hB, sub⟩ := mem_prod_iff.mp h
    have om {S : Set ℝ} (hm : S ∈ P) : Meshes P S := fun T ht => (inferInstance : P.NeBot).nonempty_of_mem (inter_mem hm ht)
    obtain ⟨x, hxA, hx0, _⟩ := sp (om hA) one_pos
    obtain ⟨y, hyB, _, hyx⟩ := sp (om hB) hx0
    exact (not_lt_of_ge hyx.le) (by dsimp [low] at sub; exact sub (show (x, y) ∈ A ×ˢ B from ⟨hxA, hyB⟩))
  have hc : BothStrict P P := ⟨h2 ▸ bot_lt_iff_ne_bot.mpr hne, lt_of_le_not_ge hle fun h => hnp (h hlow)⟩
  exact ⟨⟨ℝ, ℝ, P, P, hc⟩, hc⟩
