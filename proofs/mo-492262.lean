import OMAStatements.S_mo_492262

/-!
Write `e` for the unit `X → βX`. We show
`closure (e '' U) \ closure (e '' C) = (closure (e '' C) ∪ closure (e '' V))ᶜ`,
which is open as the complement of a closed set; the second claim is the same with `U` and `V`
exchanged.

Since `X = U ∪ C ∪ V` and `e` has dense range, `βX` is the union of the three closures, which
gives one inclusion. For the other, let `p` lie in the closures of `e '' U` and `e '' V` but not
in that of `e '' C`. Urysohn's lemma in the compact Hausdorff space `βX` gives a continuous `g`
with `g = 0` on `closure (e '' C)` and `g p = 1`. The frontier of `U` is contained in `C`, where
`g ∘ e` vanishes, so the indicator `h` of `U` applied to `g ∘ e` is continuous on `X`. Its
extension to `βX` (clamped to `[0, 1]`) agrees with `g` on `e '' U`, hence at `p`, and is `0` on
`e '' V`, hence at `p`: so `1 = 0`, a contradiction.
-/

namespace MO492262

open Set

theorem key {X : Type*} [TopologicalSpace X] (C U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V) (hCc : Cᶜ = U ∪ V) :
    closure (stoneCechUnit '' U) \ closure (stoneCechUnit '' C)
      = (closure (stoneCechUnit '' C) ∪ closure (stoneCechUnit '' V))ᶜ := by
  ext p
  simp only [mem_sdiff, mem_compl_iff, mem_union, not_or]
  constructor
  · rintro ⟨hpU, hpC⟩
    refine ⟨hpC, fun hpV => ?_⟩
    obtain ⟨g, hg0, hg1, -⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_closure (s := stoneCechUnit '' C)) (isClosed_singleton (x := p))
      (disjoint_singleton_right.mpr hpC)
    have hgp : g p = 1 := hg1 (mem_singleton p)
    have hgC : ∀ x ∈ C, g (stoneCechUnit x) = 0 := fun x hx =>
      hg0 (subset_closure (mem_image_of_mem _ hx))
    have hfr : frontier U ⊆ C := by
      intro x hx
      by_contra hxC
      have hxUV : x ∈ U ∪ V := by
        rw [← hCc]
        exact hxC
      rcases hxUV with hxU | hxV
      · exact hx.2 (by rw [hU.interior_eq]; exact hxU)
      · obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.mp hx.1 V hV hxV
        exact Set.disjoint_left.mp hUV hyU hyV
    have hh : Continuous (U.indicator (fun x => g (stoneCechUnit x))) :=
      (g.continuous.comp continuous_stoneCechUnit).indicator (fun x hx => hgC x (hfr hx))
    have hk : Continuous (fun x => projIcc (0 : ℝ) 1 zero_le_one
        (U.indicator (fun x => g (stoneCechUnit x)) x)) := continuous_projIcc.comp hh
    have hcont := continuous_stoneCechExtend hk
    have h1 : stoneCechExtend hk p = projIcc (0 : ℝ) 1 zero_le_one (g p) := by
      have hcl : IsClosed {q | stoneCechExtend hk q = projIcc (0 : ℝ) 1 zero_le_one (g q)} :=
        isClosed_eq hcont (continuous_projIcc.comp g.continuous)
      refine closure_minimal ?_ hcl hpU
      rintro _ ⟨x, hx, rfl⟩
      show stoneCechExtend hk (stoneCechUnit x) = _
      rw [stoneCechExtend_stoneCechUnit hk x, indicator_of_mem hx]
    have h2 : stoneCechExtend hk p = projIcc (0 : ℝ) 1 zero_le_one 0 := by
      have hcl : IsClosed {q | stoneCechExtend hk q = projIcc (0 : ℝ) 1 zero_le_one 0} :=
        isClosed_eq hcont continuous_const
      refine closure_minimal ?_ hcl hpV
      rintro _ ⟨x, hx, rfl⟩
      show stoneCechExtend hk (stoneCechUnit x) = _
      rw [stoneCechExtend_stoneCechUnit hk x,
        indicator_of_notMem (fun hxU => Set.disjoint_left.mp hUV hxU hx)]
    rw [h1, hgp, projIcc_right, projIcc_left] at h2
    have h3 : (1 : ℝ) = 0 := congrArg Subtype.val h2
    exact one_ne_zero h3
  · rintro ⟨hpC, hpV⟩
    refine ⟨?_, hpC⟩
    have hcov : (univ : Set X) = U ∪ C ∪ V := by
      ext x
      simp only [mem_univ, true_iff, mem_union]
      by_cases hx : x ∈ C
      · exact Or.inl (Or.inr hx)
      · have hxUV : x ∈ U ∪ V := by
          rw [← hCc]
          exact hx
        rcases hxUV with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
    have hd : p ∈ closure (stoneCechUnit '' (univ : Set X)) := by
      rw [image_univ]
      exact denseRange_stoneCechUnit p
    rw [hcov, image_union, image_union, closure_union, closure_union] at hd
    rcases hd with (h | h) | h
    · exact h
    · exact absurd h hpC
    · exact absurd h hpV

end MO492262

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_492262.main := by
  intro X _ _ A B C U V _ hU hV hUV hCc _ _
  constructor
  · rw [MO492262.key C U V hU hV hUV hCc]
    exact (isClosed_closure.union isClosed_closure).isOpen_compl
  · rw [MO492262.key C V U hV hU hUV.symm (by rw [hCc, union_comm])]
    exact (isClosed_closure.union isClosed_closure).isOpen_compl
