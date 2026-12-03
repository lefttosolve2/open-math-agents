import OMAStatements.S_arxiv_2410_05598
import Mathlib

/-!
The completion map sends `mk a s` to `mk (M a) (M s)`. If two images agree, there is `c` with
`M (s₂ + a₁) + c = M (s₁ + a₂) + c`; the stabilization hypothesis replaces `c` by `n • M unit`,
injectivity of `M` gives `s₂ + a₁ + n • unit = s₁ + a₂ + n • unit`, and `n • unit` then witnesses
the equality of the two classes in the group completion of `A`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_05598.main := by
  intro A B _ _ M unit hinj hstable
  have hmap : ∀ (a : A) (s : (⊤ : AddSubmonoid A)),
      OMA.S_arxiv_2410_05598.completionMap M (AddLocalization.mk a s) =
        AddLocalization.mk (M a) ⟨M s, AddSubmonoid.mem_top _⟩ := by
    intro a s
    simp only [OMA.S_arxiv_2410_05598.completionMap,
      AddLocalization.mk_eq_addMonoidOf_mk'_apply, AddSubmonoid.LocalizationMap.map_mk']
  intro x y hxy
  obtain ⟨⟨a1, s1⟩, rfl⟩ : ∃ p : A × (⊤ : AddSubmonoid A), AddLocalization.mk p.1 p.2 = x :=
    AddLocalization.induction_on (p := fun x => ∃ p : A × (⊤ : AddSubmonoid A),
      AddLocalization.mk p.1 p.2 = x) x fun p => ⟨p, rfl⟩
  obtain ⟨⟨a2, s2⟩, rfl⟩ : ∃ p : A × (⊤ : AddSubmonoid A), AddLocalization.mk p.1 p.2 = y :=
    AddLocalization.induction_on (p := fun x => ∃ p : A × (⊤ : AddSubmonoid A),
      AddLocalization.mk p.1 p.2 = x) y fun p => ⟨p, rfl⟩
  rw [hmap, hmap, AddLocalization.mk_eq_mk_iff, AddLocalization.r_iff_exists] at hxy
  obtain ⟨c, hc⟩ := hxy
  obtain ⟨n, hn⟩ := hstable (↑s2 + a1) (↑s1 + a2) ⟨c, by
    rw [map_add, map_add, add_comm _ (c : B), add_comm _ (c : B)]
    exact hc⟩
  rw [AddLocalization.mk_eq_mk_iff, AddLocalization.r_iff_exists]
  refine ⟨⟨n • unit, AddSubmonoid.mem_top _⟩, hinj ?_⟩
  rw [← map_nsmul M, ← map_add M, ← map_add M] at hn
  show M (n • unit + (↑s2 + a1)) = M (n • unit + (↑s1 + a2))
  rw [add_comm (n • unit), add_comm (n • unit)]
  exact hn
