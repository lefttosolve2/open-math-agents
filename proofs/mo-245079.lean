import OMAStatements.S_mo_245079
import Mathlib
open OMA.S_mo_245079
private def R (a : U) : Set U := {z | ∃ b, mulU a b = mulU (mulU b a) z}
private def centerLine (u : Bool) : Set H := {z | z.1 = 0 ∧ z.2.1 = 0 ∧ (u = false → z.2.2 = 0)}
private noncomputable def active (a : H) : Bool := decide (a.1 ≠ 0 ∨ a.2.1 ≠ 0)
private lemma oneRange (a z : H) : (∃ b, hm a b = hm (hm b a) z) ↔ z ∈ centerLine (active a) := by
  rcases a with ⟨x,y,c⟩
  rcases z with ⟨i,j,k⟩
  simp only [hm, Prod.mk.injEq, centerLine, Set.mem_setOf_eq, active]
  constructor
  · rintro ⟨⟨v,w,d⟩,h₁,h₂,h₃⟩
    dsimp at *
    have hi : i = 0 := by linear_combination -h₁
    have hj : j = 0 := by linear_combination -h₂
    refine ⟨hi,hj,?_⟩
    intro h
    simp at h
    rcases h with ⟨rfl,rfl⟩
    subst j
    linear_combination -h₃
  · rintro ⟨rfl,rfl,h⟩
    by_cases hx : x = 0
    · subst x
      by_cases hy : y = 0
      · subst y
        have hk := h (by simp)
        subst k
        exact ⟨(0,0,0), by simp⟩
      · exact ⟨(-k/y,0,0), by simp; field_simp; ring⟩
    · refine ⟨(0,k/x,0), ?_⟩
      dsimp [hm]
      constructor
      · ring
      · constructor
        · ring
        · field_simp
          ring
private lemma ranges (a : U) : R a = centerLine (active a.1) ×ˢ centerLine (active a.2) := by
  ext z
  change (∃ b : U, (hm a.1 b.1,hm a.2 b.2) = (hm (hm b.1 a.1) z.1, hm (hm b.2 a.2) z.2)) ↔ _ ∧ _
  rw [← oneRange, ← oneRange]
  constructor
  · rintro ⟨b,h⟩
    exact ⟨⟨b.1,congrArg Prod.fst h⟩,⟨b.2,congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨v,hv⟩,⟨w,hw⟩⟩
    exact ⟨(v,w),Prod.ext hv hw⟩
private lemma transport (f : Equiv.Perm U) (hf : ∀ a b, f (mulU a b) = mulU (f a) (f b)) (a : U) : f '' R a = R (f a) := by
  ext z
  obtain ⟨z,rfl⟩ := f.surjective z
  rw [Set.mem_image_equiv]
  simp only [Equiv.symm_apply_apply]
  constructor
  · rintro ⟨b,h⟩
    exact ⟨f b, by simpa only [hf] using congrArg f h⟩
  · rintro ⟨b,h⟩
    obtain ⟨b,rfl⟩ := f.surjective b
    exact ⟨b, f.injective (by simpa only [hf] using h)⟩
theorem OMA.solution : type_of% @OMA.S_mo_245079.main := by
  rintro ⟨n,ρ,t,hρ,ht⟩
  have roots (i : Fin n) : ∃ u : ℂˣ, u*u = t i := by
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (t i : ℂ) (by norm_num : 0 < 2)
    have hn : z ≠ 0 := by
      intro h
      subst z
      have hz' : (0 : ℂ) = (t i : ℂ) := by simpa using hz
      exact (Units.ne_zero (t i)) hz'.symm
    exact ⟨Units.mk0 z hn, Units.ext (by simpa [pow_two] using hz)⟩
  choose u hu using roots
  let f := ρ u
  have sq (a : U) : f (f a) = (a.2,a.1) := by
    have e : u*u = t := funext hu
    simpa [f, ← e, map_mul] using ht a
  let a : U := ((1,0,0),(0,0,0))
  let b : U := (a.2,a.1)
  have fa : f (f a) = b := sq a
  have comm (x : U) : f (x.2,x.1) = ((f x).2,(f x).1) := by rw [← sq x, sq (f x)]
  have diff : R a ≠ R b := by
    intro e
    have h : ((0,0,1),(0,0,0)) ∈ R a := by simp [ranges,a,active,centerLine]
    rw [e] at h
    simpa [ranges,b,a,active,centerLine] using h
  have tr (x : U) := transport f (hρ u) x
  have nofix : R (f a) ≠ R (f b) := by
    rw [← tr, ← tr]; exact fun h => diff (Set.image_injective.mpr f.injective h)
  have eb : f b = ((f a).2,(f a).1) := comm a
  have ra : R a = centerLine true ×ˢ centerLine false := by simp [ranges,a,active]
  have rb : R b = centerLine false ×ˢ centerLine true := by simp [ranges,b,a,active]
  cases h₁ : active (f a).1 <;> cases h₂ : active (f a).2
  · apply nofix; simp [ranges,eb,h₁,h₂]
  · have e : R (f a) = R b := by rw [ranges,rb,h₁,h₂]
    apply nofix; rw [← tr b, ← e, tr,fa,e]
  · have e : R (f a) = R a := by rw [ranges,ra,h₁,h₂]
    apply diff; rw [← fa, ← tr (f a), e, tr,e]
  · apply nofix; simp [ranges,eb,h₁,h₂]
