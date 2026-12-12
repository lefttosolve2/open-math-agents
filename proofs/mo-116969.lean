import OMAStatements.S_mo_116969
import Mathlib

/-!
# Tame duality and the annihilator of the Kummer image

Characters of the quotient by s−1 separate classes and correspond
to fixed points. Apply this at every torsion level, where compatibility
of the pairings turns inclusion into projection. Descending subgroups of
the finite first level stabilize, so there is a single annihilator formula.

The separation step uses the Mathlib character argument also seen in
the proof of mo-120120. Here the character is taken on coinvariants.
-/

namespace OMA.P116969
open OMA.S_mo_116969
variable {G : Type} [AddCommGroup G] [Finite G]
    (s : G ≃+ G) (e : G ≃+ AddChar G ℂ)
    (inv : ∀ x y, e (s x) (s y) = e x y)

include inv in
omit [Finite G] in
theorem dual (χ : AddChar G ℂ) : (∀ x, χ (s x) = χ x) ↔
    ∃! a, s a = a ∧ e a = χ := by
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := e.surjective χ
    refine ⟨a, ⟨?_,rfl⟩, fun b hb => e.injective hb.2⟩
    apply e.injective
    apply AddChar.ext
    intro y
    obtain ⟨x,rfl⟩ := s.surjective y
    rw [inv, h]
  · rintro ⟨a, ⟨ha, rfl⟩, _⟩ x
    simpa only [ha] using inv a x

include inv in
theorem detect (y : G) : boundary s y ↔ ∀ x, s x = x → e x y = 1 := by
  constructor
  · rintro ⟨a, rfl⟩ x hx
    have he : e x (s a) = e x a := by simpa only [hx] using inv x a
    rw [AddChar.map_sub_eq_div, he]
    have q := (e x).map_sub_eq_div a a
    rwa [sub_self, AddChar.map_zero_eq_one, eq_comm] at q
  · intro hy
    let f : G →+ G := s.toAddMonoidHom - AddMonoidHom.id G
    let q := QuotientAddGroup.mk' f.range
    change y ∈ f.range
    rw [← QuotientAddGroup.eq_zero_iff, ← AddChar.forall_apply_eq_zero]
    intro χ
    have h : ∀ x, (χ.compAddMonoidHom q) (s x) = (χ.compAddMonoidHom q) x := by
      intro x
      have hq : q (s x) = q x := QuotientAddGroup.eq_iff_sub_mem.mpr ⟨x,rfl⟩
      simp only [AddChar.compAddMonoidHom_apply, hq]
    obtain ⟨a,⟨ha,he⟩,_⟩ := (dual s e inv _).mp h
    have h' := hy a ha
    rw [he] at h'
    exact h'

omit [AddCommGroup G] in
theorem stabilize (S : ℕ → Set G) (hs : Antitone S) : ∃ n, S n = ⋂ k, S k := by
  obtain ⟨_,⟨n,rfl⟩,hm⟩ := (Set.toFinite (Set.range S)).exists_minimal (Set.range_nonempty S)
  refine ⟨n, Set.Subset.antisymm ?_ (Set.iInter_subset S n)⟩
  apply Set.subset_iInter
  intro k
  exact (hm (Set.mem_range_self (max n k)) (hs (le_max_left _ _))).trans
    (hs (le_max_right _ _))

end OMA.P116969

open OMA.S_mo_116969 OMA.P116969

theorem OMA.solution : type_of% @OMA.S_mo_116969.main := by
  intro G _ _ s e inv
  refine ⟨dual s e inv, detect s e inv, ?_⟩
  intro T _ _ t w u r hi hp ha
  let S := fun n => fixedImage (t n) (r n)
  have level (n : ℕ) (y : G) : boundary (t n) (u n y) ↔ ∀ x ∈ S n, e x y = 1 := by
    rw [detect (t n) (w n) (hi n)]
    constructor
    · rintro h _ ⟨a,ha,rfl⟩
      rw [← hp]
      exact h a ha
    · intro h a hfix
      rw [hp]
      exact h _ ⟨a,hfix,rfl⟩
  have allLevels (y : G) : (∃ n, boundary (t n) (u n y)) ↔
      ∀ x ∈ ⋂ n, S n, e x y = 1 := by
    constructor
    · rintro ⟨n,hn⟩ x hx
      exact (level n y).mp hn x (Set.mem_iInter.mp hx n)
    · intro h
      obtain ⟨n,hn⟩ := stabilize S ha
      refine ⟨n,(level n y).mpr ?_⟩
      rwa [hn]
  refine ⟨level, allLevels, ?_, ?_⟩
  · constructor
    · intro h x hx
      apply e.injective
      apply AddChar.ext
      intro y
      rw [map_zero, AddChar.zero_apply]
      exact (allLevels y).mp (h y) x hx
    · intro h y
      apply (allLevels y).mpr
      intro x hx
      rw [h x hx, map_zero, AddChar.zero_apply]
  · intro hs ht hu y hy
    constructor
    · rintro ⟨n,x,hx⟩
      rw [ht, sub_self] at hx
      exact hy (hu n (hx.symm.trans (map_zero _).symm))
    · rintro ⟨x,hx⟩
      rw [hs, sub_self] at hx
      exact hy hx.symm
