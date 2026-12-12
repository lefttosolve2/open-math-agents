import OMAStatements.S_mo_378313
import Mathlib
-- Credit: @pankajarm
namespace OMA.X175B

open OMA.S_mo_378313

section Gl

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

theorem rel_equiv (D : AffineGluingDatum A B C) (O : Set (PrimeSpec C)) :
    Equivalence (GluingRel D O) := by
  have hα := D.α_open.1
  have hβ := D.β_open.1
  refine ⟨?_, ?_, ?_⟩
  · intro x; cases x <;> exact rfl
  · intro x y h
    rcases x with p | q <;> rcases y with p' | q'
    · exact (show p = p' from h).symm
    · exact h
    · exact h
    · exact (show q = q' from h).symm
  · intro x y z h1 h2
    rcases x with p | q <;> rcases y with p' | q' <;> rcases z with p'' | q''
    · exact (show p = p' from h1).trans h2
    · have e : p = p' := h1
      subst e; exact h2
    · obtain ⟨r, -, ha, hb⟩ := h1
      obtain ⟨r', -, ha', hb'⟩ := h2
      have : r = r' := hβ (hb.trans hb'.symm)
      subst this
      exact ha.symm.trans ha'
    · have e : q' = q'' := h2
      subst e; exact h1
    · have e : p' = p'' := h2
      subst e; exact h1
    · obtain ⟨r, -, ha, hb⟩ := h1
      obtain ⟨r', -, ha', hb'⟩ := h2
      have : r = r' := hα (ha.trans ha'.symm)
      subst this
      exact hb.symm.trans hb'
    · have e : q = q' := h1
      subst e; exact h2
    · exact (show q = q' from h1).trans h2

theorem mk_eq_iff (D : AffineGluingDatum A B C) (O : Set (PrimeSpec C))
    (x y : PrimeSpec A ⊕ PrimeSpec B) :
    Quot.mk (GluingRel D O) x = Quot.mk (GluingRel D O) y ↔ GluingRel D O x y :=
  ⟨fun h => (rel_equiv D O).eqvGen_iff.mp (Quot.eqvGen_exact h), Quot.sound⟩

theorem inl_inl (D : AffineGluingDatum A B C) (O : Set (PrimeSpec C)) (p p' : PrimeSpec A) :
    glueInl D O p = glueInl D O p' ↔ p = p' :=
  mk_eq_iff D O _ _

theorem inr_inr (D : AffineGluingDatum A B C) (O : Set (PrimeSpec C)) (q q' : PrimeSpec B) :
    glueInr D O q = glueInr D O q' ↔ q = q' :=
  mk_eq_iff D O _ _

theorem inl_inr (D : AffineGluingDatum A B C) (O : Set (PrimeSpec C)) (p : PrimeSpec A)
    (q : PrimeSpec B) :
    glueInl D O p = glueInr D O q ↔ ∃ r ∈ O, specMap D.α r = p ∧ specMap D.β r = q :=
  mk_eq_iff D O _ _

theorem inr_inl (D : AffineGluingDatum A B C) (O : Set (PrimeSpec C)) (p : PrimeSpec A)
    (q : PrimeSpec B) :
    glueInr D O q = glueInl D O p ↔ ∃ r ∈ O, specMap D.α r = p ∧ specMap D.β r = q :=
  mk_eq_iff D O _ _

theorem zo_univ {R : Type} [CommRing R] : IsZariskiOpen (Set.univ : Set (PrimeSpec R)) := by
  intro P _
  refine ⟨1, ?_, Set.subset_univ _⟩
  intro h
  exact P.2.ne_top ((Ideal.eq_top_iff_one _).mpr h)

theorem zo_dist {R : Type} [CommRing R] (s : R) : IsZariskiOpen (distOpen s) :=
  fun _ h => ⟨s, h, le_rfl⟩

theorem zo_inter {R : Type} [CommRing R] {S T : Set (PrimeSpec R)} (hS : IsZariskiOpen S)
    (hT : IsZariskiOpen T) : IsZariskiOpen (S ∩ T) := by
  intro P hP
  obtain ⟨s, hs, hsS⟩ := hS P hP.1
  obtain ⟨t, ht, htT⟩ := hT P hP.2
  refine ⟨s * t, ?_, ?_⟩
  · intro h
    rcases P.2.mem_or_mem h with h' | h'
    · exact hs h'
    · exact ht h'
  · intro Q hQ
    refine ⟨hsS ?_, htT ?_⟩
    · intro h; exact hQ (Q.1.mul_mem_right t h)
    · intro h; exact hQ (Q.1.mul_mem_left s h)

theorem zo_gen {R : Type} [CommRing R] {S : Set (PrimeSpec R)} (hS : IsZariskiOpen S)
    {P Q : PrimeSpec R} (hP : P ∈ S) (hQP : Q.1 ≤ P.1) : Q ∈ S := by
  obtain ⟨s, hs, hsS⟩ := hS P hP
  exact hsS (fun h => hs (hQP h))

theorem specMap_mono {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {P Q : PrimeSpec S}
    (h : P.1 ≤ Q.1) : (specMap φ P).1 ≤ (specMap φ Q).1 :=
  Ideal.comap_mono h

theorem proj_inl (D : AffineGluingDatum A B C) (f : C) (p : PrimeSpec A) :
    glueProj D f (glueInl D (distOpen f) p) = glueInl D Set.univ p := rfl

theorem proj_inr (D : AffineGluingDatum A B C) (f : C) (q : PrimeSpec B) :
    glueProj D f (glueInr D (distOpen f) q) = glueInr D Set.univ q := rfl

theorem glued_cases (D : AffineGluingDatum A B C) (O : Set (PrimeSpec C)) (y : GluedSpace D O) :
    (∃ p, y = glueInl D O p) ∨ (∃ q, y = glueInr D O q) := by
  induction y using Quot.ind with
  | mk z =>
    rcases z with p | q
    · exact Or.inl ⟨p, rfl⟩
    · exact Or.inr ⟨q, rfl⟩

theorem proj_inr_unique (D : AffineGluingDatum A B C) (f : C) (q : PrimeSpec B)
    (hq : ∀ r' : PrimeSpec C, specMap D.β r' ≠ q) (y : GluedSpace D (distOpen f))
    (hy : glueProj D f y = glueInr D Set.univ q) : y = glueInr D (distOpen f) q := by
  rcases glued_cases D _ y with ⟨p, rfl⟩ | ⟨q', rfl⟩
  · rw [proj_inl, inl_inr] at hy
    obtain ⟨r, -, -, hb⟩ := hy
    exact absurd hb (hq r)
  · rw [proj_inr, inr_inr] at hy
    rw [hy]

theorem proj_inl_unique (D : AffineGluingDatum A B C) (f : C) (p : PrimeSpec A)
    (hp : ∀ r' : PrimeSpec C, specMap D.α r' ≠ p) (y : GluedSpace D (distOpen f))
    (hy : glueProj D f y = glueInl D Set.univ p) : y = glueInl D (distOpen f) p := by
  rcases glued_cases D _ y with ⟨p', rfl⟩ | ⟨q, rfl⟩
  · rw [proj_inl, inl_inl] at hy
    rw [hy]
  · rw [proj_inr, inr_inl] at hy
    obtain ⟨r, -, ha, -⟩ := hy
    exact absurd ha (hp r)

theorem p1a_cont (D : AffineGluingDatum A B C) (f : C) :
    IsGluedContinuous D (distOpen f) Set.univ (glueProj D f) := by
  intro S hS
  exact hS

theorem p1a_surj (D : AffineGluingDatum A B C) (f : C) :
    Function.Surjective (glueProj D f) := by
  intro x
  rcases glued_cases D _ x with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · exact ⟨_, proj_inl D f p⟩
  · exact ⟨_, proj_inr D f q⟩

theorem p1a_uniq (D : AffineGluingDatum A B C) (f : C) (x : GluedSpace D Set.univ)
    (hx : ¬ ∃ r : PrimeSpec C, f ∈ r.1 ∧ glueInl D Set.univ (specMap D.α r) = x) :
    ∃! y : GluedSpace D (distOpen f), glueProj D f y = x := by
  obtain ⟨y0, hy0⟩ := p1a_surj D f x
  refine ⟨y0, hy0, ?_⟩
  intro y hy
  rw [← hy0] at hy hx
  rcases glued_cases D _ y with ⟨p, rfl⟩ | ⟨q, rfl⟩ <;>
    rcases glued_cases D _ y0 with ⟨p', rfl⟩ | ⟨q', rfl⟩
  · rw [proj_inl, proj_inl, inl_inl] at hy; rw [hy]
  · rw [proj_inl, proj_inr, inl_inr] at hy
    obtain ⟨r, -, ha, hb⟩ := hy
    rw [inl_inr]
    refine ⟨r, ?_, ha, hb⟩
    intro hf
    apply hx
    refine ⟨r, hf, ?_⟩
    rw [proj_inr, inl_inr]
    exact ⟨r, trivial, rfl, hb⟩
  · rw [proj_inr, proj_inl, inr_inl] at hy
    obtain ⟨r, -, ha, hb⟩ := hy
    rw [inr_inl]
    refine ⟨r, ?_, ha, hb⟩
    intro hf
    apply hx
    refine ⟨r, hf, ?_⟩
    rw [proj_inl, ha]
  · rw [proj_inr, proj_inr, inr_inr] at hy; rw [hy]

theorem p1a_fib (D : AffineGluingDatum A B C) (f : C) (r : PrimeSpec C) (hf : f ∈ r.1) :
    glueInl D (distOpen f) (specMap D.α r) ≠ glueInr D (distOpen f) (specMap D.β r) ∧
        ∀ y : GluedSpace D (distOpen f),
          glueProj D f y = glueInl D Set.univ (specMap D.α r) ↔
            (y = glueInl D (distOpen f) (specMap D.α r) ∨
             y = glueInr D (distOpen f) (specMap D.β r)) := by
  have hα := D.α_open.1
  have hβ := D.β_open.1
  constructor
  · rw [Ne, inl_inr]
    rintro ⟨r', hr', ha, -⟩
    have : r' = r := hα ha
    subst this
    exact hr' hf
  · intro y
    rcases glued_cases D _ y with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · rw [proj_inl, inl_inl, inl_inl, inl_inr]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨r', hr', ha, hb⟩)
        · exact h
        · have : r' = r := hβ hb
          subst this
          exact absurd hf hr'
    · rw [proj_inr, inr_inl, inr_inl, inr_inr]
      constructor
      · rintro ⟨r', -, ha, hb⟩
        have : r' = r := hα ha
        subst this
        exact Or.inr hb.symm
      · rintro (⟨r', hr', ha, -⟩ | h)
        · have : r' = r := hα ha
          subst this
          exact absurd hf hr'
        · exact ⟨r, trivial, rfl, h.symm⟩

theorem p1b (D : AffineGluingDatum A B C) (f : C) (P Q : PrimeSpec C) (hP : f ∈ P.1)
    (hQ : Q ∈ distOpen f) (hQP : Q.1 ≤ P.1)
    (O₁ O₂ : Set (GluedSpace D (distOpen f)))
    (h1 : IsGluedOpen D (distOpen f) O₁) (h2 : IsGluedOpen D (distOpen f) O₂)
    (m1 : glueInl D (distOpen f) (specMap D.α P) ∈ O₁)
    (m2 : glueInr D (distOpen f) (specMap D.β P) ∈ O₂) : (O₁ ∩ O₂).Nonempty := by
  have a1 : specMap D.α Q ∈ glueInl D (distOpen f) ⁻¹' O₁ :=
    zo_gen h1.1 m1 (specMap_mono D.α hQP)
  have a2 : specMap D.β Q ∈ glueInr D (distOpen f) ⁻¹' O₂ :=
    zo_gen h2.2 m2 (specMap_mono D.β hQP)
  refine ⟨glueInl D (distOpen f) (specMap D.α Q), a1, ?_⟩
  have : glueInl D (distOpen f) (specMap D.α Q) = glueInr D (distOpen f) (specMap D.β Q) := by
    rw [inl_inr]; exact ⟨Q, hQ, rfl, rfl⟩
  rw [this]; exact a2

end Gl

end OMA.X175B
namespace OMA.X175B

open OMA.S_mo_378313

section Sec

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

open Classical in
noncomputable def secFunU (D : AffineGluingDatum A B C) (f : C) :
    PrimeSpec A ⊕ PrimeSpec B → GluedSpace D (distOpen f)
  | Sum.inl p => if h : ∃ r : PrimeSpec C, f ∈ r.1 ∧ specMap D.α r = p then
      glueInr D (distOpen f) (specMap D.β h.choose) else glueInl D (distOpen f) p
  | Sum.inr q => glueInr D (distOpen f) q

theorem secFunU_alpha (D : AffineGluingDatum A B C) (f : C) (r : PrimeSpec C) :
    secFunU D f (Sum.inl (specMap D.α r)) = glueInr D (distOpen f) (specMap D.β r) := by
  have hα := D.α_open.1
  by_cases hf : f ∈ r.1
  · have h : ∃ r' : PrimeSpec C, f ∈ r'.1 ∧ specMap D.α r' = specMap D.α r := ⟨r, hf, rfl⟩
    simp only [secFunU, dif_pos h]
    rw [hα h.choose_spec.2]
  · have h : ¬ ∃ r' : PrimeSpec C, f ∈ r'.1 ∧ specMap D.α r' = specMap D.α r := by
      rintro ⟨r', hr', ha⟩
      have : r' = r := hα ha
      subst this
      exact hf hr'
    simp only [secFunU, dif_neg h]
    rw [inl_inr]
    exact ⟨r, hf, rfl, rfl⟩

theorem secFunU_not (D : AffineGluingDatum A B C) (f : C) (p : PrimeSpec A)
    (h : ¬ ∃ r : PrimeSpec C, f ∈ r.1 ∧ specMap D.α r = p) :
    secFunU D f (Sum.inl p) = glueInl D (distOpen f) p := by
  simp only [secFunU, dif_neg h]

noncomputable def secU (D : AffineGluingDatum A B C) (f : C) :
    GluedSpace D Set.univ → GluedSpace D (distOpen f) :=
  Quot.lift (secFunU D f) (by
    intro x y h
    rcases x with p | q <;> rcases y with p' | q'
    · have e : p = p' := h
      rw [e]
    · obtain ⟨r, -, ha, hb⟩ := h
      subst ha; subst hb
      exact secFunU_alpha D f r
    · obtain ⟨r, -, ha, hb⟩ := h
      subst ha; subst hb
      exact (secFunU_alpha D f r).symm
    · have e : q = q' := h
      rw [e])

theorem p1c (D : AffineGluingDatum A B C) (f : C)
    (hU : IsZariskiOpen { p : PrimeSpec A | ¬ ∃ r : PrimeSpec C, f ∈ r.1 ∧ specMap D.α r = p }) :
    ∃ s : GluedSpace D Set.univ → GluedSpace D (distOpen f),
      IsGluedContinuous D Set.univ (distOpen f) s ∧
      (∀ x, glueProj D f (s x) = x) ∧
      (∀ r : PrimeSpec C, f ∈ r.1 →
        s (glueInl D Set.univ (specMap D.α r)) = glueInr D (distOpen f) (specMap D.β r)) := by
  refine ⟨secU D f, ?_, ?_, ?_⟩
  · intro S hS
    refine ⟨?_, hS.2⟩
    intro p hp
    change secFunU D f (Sum.inl p) ∈ S at hp
    by_cases h : ∃ r : PrimeSpec C, f ∈ r.1 ∧ specMap D.α r = p
    · obtain ⟨r, -, rfl⟩ := h
      rw [secFunU_alpha] at hp
      obtain ⟨b, hb, hbS⟩ := hS.2 _ hp
      have hW : IsZariskiOpen (specMap D.β ⁻¹' distOpen b) := D.β_open.2.2 _ (zo_dist b)
      have hW2 : IsZariskiOpen (specMap D.α '' (specMap D.β ⁻¹' distOpen b)) :=
        D.α_open.2.1 _ hW
      obtain ⟨c, hc, hcS⟩ := hW2 _ ⟨r, hb, rfl⟩
      refine ⟨c, hc, ?_⟩
      intro p' hp'
      obtain ⟨r', hr', rfl⟩ := hcS hp'
      change secFunU D f (Sum.inl (specMap D.α r')) ∈ S
      rw [secFunU_alpha]
      exact hbS hr'
    · rw [secFunU_not D f p h] at hp
      obtain ⟨c, hc, hcS⟩ := zo_inter hU hS.1 p ⟨h, hp⟩
      refine ⟨c, hc, ?_⟩
      intro p' hp'
      have := hcS hp'
      change secFunU D f (Sum.inl p') ∈ S
      rw [secFunU_not D f p' this.1]
      exact this.2
  · intro x
    rcases glued_cases D _ x with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · change glueProj D f (secFunU D f (Sum.inl p)) = _
      by_cases h : ∃ r : PrimeSpec C, f ∈ r.1 ∧ specMap D.α r = p
      · obtain ⟨r, -, rfl⟩ := h
        rw [secFunU_alpha, proj_inr, inr_inl]
        exact ⟨r, trivial, rfl, rfl⟩
      · rw [secFunU_not D f p h, proj_inl]
    · rfl
  · intro r _
    exact secFunU_alpha D f r

open Classical in
noncomputable def secFunV (D : AffineGluingDatum A B C) (f : C) :
    PrimeSpec A ⊕ PrimeSpec B → GluedSpace D (distOpen f)
  | Sum.inl p => glueInl D (distOpen f) p
  | Sum.inr q => if h : ∃ r : PrimeSpec C, f ∈ r.1 ∧ specMap D.β r = q then
      glueInl D (distOpen f) (specMap D.α h.choose) else glueInr D (distOpen f) q

theorem secFunV_beta (D : AffineGluingDatum A B C) (f : C) (r : PrimeSpec C) :
    secFunV D f (Sum.inr (specMap D.β r)) = glueInl D (distOpen f) (specMap D.α r) := by
  have hβ := D.β_open.1
  by_cases hf : f ∈ r.1
  · have h : ∃ r' : PrimeSpec C, f ∈ r'.1 ∧ specMap D.β r' = specMap D.β r := ⟨r, hf, rfl⟩
    simp only [secFunV, dif_pos h]
    rw [hβ h.choose_spec.2]
  · have h : ¬ ∃ r' : PrimeSpec C, f ∈ r'.1 ∧ specMap D.β r' = specMap D.β r := by
      rintro ⟨r', hr', hb⟩
      have : r' = r := hβ hb
      subst this
      exact hf hr'
    simp only [secFunV, dif_neg h]
    rw [inr_inl]
    exact ⟨r, hf, rfl, rfl⟩

theorem secFunV_not (D : AffineGluingDatum A B C) (f : C) (q : PrimeSpec B)
    (h : ¬ ∃ r : PrimeSpec C, f ∈ r.1 ∧ specMap D.β r = q) :
    secFunV D f (Sum.inr q) = glueInr D (distOpen f) q := by
  simp only [secFunV, dif_neg h]

noncomputable def secV (D : AffineGluingDatum A B C) (f : C) :
    GluedSpace D Set.univ → GluedSpace D (distOpen f) :=
  Quot.lift (secFunV D f) (by
    intro x y h
    rcases x with p | q <;> rcases y with p' | q'
    · have e : p = p' := h
      rw [e]
    · obtain ⟨r, -, ha, hb⟩ := h
      subst ha; subst hb
      exact (secFunV_beta D f r).symm
    · obtain ⟨r, -, ha, hb⟩ := h
      subst ha; subst hb
      exact secFunV_beta D f r
    · have e : q = q' := h
      rw [e])

theorem p1c' (D : AffineGluingDatum A B C) (f : C)
    (hV : IsZariskiOpen { q : PrimeSpec B | ¬ ∃ r : PrimeSpec C, f ∈ r.1 ∧ specMap D.β r = q }) :
    ∃ s : GluedSpace D Set.univ → GluedSpace D (distOpen f),
      IsGluedContinuous D Set.univ (distOpen f) s ∧
      (∀ x, glueProj D f (s x) = x) ∧
      (∀ r : PrimeSpec C, f ∈ r.1 →
        s (glueInl D Set.univ (specMap D.α r)) = glueInl D (distOpen f) (specMap D.α r)) := by
  refine ⟨secV D f, ?_, ?_, ?_⟩
  · intro S hS
    refine ⟨hS.1, ?_⟩
    intro q hq
    change secFunV D f (Sum.inr q) ∈ S at hq
    by_cases h : ∃ r : PrimeSpec C, f ∈ r.1 ∧ specMap D.β r = q
    · obtain ⟨r, -, rfl⟩ := h
      rw [secFunV_beta] at hq
      obtain ⟨a, ha, haS⟩ := hS.1 _ hq
      have hW : IsZariskiOpen (specMap D.α ⁻¹' distOpen a) := D.α_open.2.2 _ (zo_dist a)
      have hW2 : IsZariskiOpen (specMap D.β '' (specMap D.α ⁻¹' distOpen a)) :=
        D.β_open.2.1 _ hW
      obtain ⟨c, hc, hcS⟩ := hW2 _ ⟨r, ha, rfl⟩
      refine ⟨c, hc, ?_⟩
      intro q' hq'
      obtain ⟨r', hr', rfl⟩ := hcS hq'
      change secFunV D f (Sum.inr (specMap D.β r')) ∈ S
      rw [secFunV_beta]
      exact haS hr'
    · rw [secFunV_not D f q h] at hq
      obtain ⟨c, hc, hcS⟩ := zo_inter hV hS.2 q ⟨h, hq⟩
      refine ⟨c, hc, ?_⟩
      intro q' hq'
      have := hcS hq'
      change secFunV D f (Sum.inr q') ∈ S
      rw [secFunV_not D f q' this.1]
      exact this.2
  · intro x
    rcases glued_cases D _ x with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · rfl
    · change glueProj D f (secFunV D f (Sum.inr q)) = _
      by_cases h : ∃ r : PrimeSpec C, f ∈ r.1 ∧ specMap D.β r = q
      · obtain ⟨r, -, rfl⟩ := h
        rw [secFunV_beta, proj_inl, inl_inr]
        exact ⟨r, trivial, rfl, rfl⟩
      · rw [secFunV_not D f q h, proj_inr]
  · intro r _
    rfl

theorem rangeInr_open (D : AffineGluingDatum A B C) (f : C) :
    IsGluedOpen D (distOpen f) (Set.range (glueInr D (distOpen f))) := by
  constructor
  · intro p hp
    obtain ⟨q, hq⟩ := hp
    rw [inr_inl] at hq
    obtain ⟨r, hr, ha, -⟩ := hq
    have hW : IsZariskiOpen (specMap D.α '' distOpen f) := D.α_open.2.1 _ (zo_dist f)
    obtain ⟨c, hc, hcS⟩ := hW p ⟨r, hr, ha⟩
    refine ⟨c, hc, ?_⟩
    intro p' hp'
    obtain ⟨r', hr', rfl⟩ := hcS hp'
    refine ⟨specMap D.β r', ?_⟩
    rw [inr_inl]
    exact ⟨r', hr', rfl, rfl⟩
  · have : glueInr D (distOpen f) ⁻¹' Set.range (glueInr D (distOpen f)) = Set.univ := by
      ext q; simp
    rw [this]; exact zo_univ

theorem rangeInl_open (D : AffineGluingDatum A B C) (f : C) :
    IsGluedOpen D (distOpen f) (Set.range (glueInl D (distOpen f))) := by
  constructor
  · have : glueInl D (distOpen f) ⁻¹' Set.range (glueInl D (distOpen f)) = Set.univ := by
      ext q; simp
    rw [this]; exact zo_univ
  · intro q hq
    obtain ⟨p, hp⟩ := hq
    rw [inl_inr] at hp
    obtain ⟨r, hr, -, hb⟩ := hp
    have hW : IsZariskiOpen (specMap D.β '' distOpen f) := D.β_open.2.1 _ (zo_dist f)
    obtain ⟨c, hc, hcS⟩ := hW q ⟨r, hr, hb⟩
    refine ⟨c, hc, ?_⟩
    intro q' hq'
    obtain ⟨r', hr', rfl⟩ := hcS hq'
    refine ⟨specMap D.α r', ?_⟩
    rw [inl_inr]
    exact ⟨r', hr', rfl, rfl⟩

theorem p1d (D : AffineGluingDatum A B C) (f : C) (r : PrimeSpec C) (pU : PrimeSpec A)
    (pV : PrimeSpec B) (hf : f ∈ r.1)
    (hU : ∀ r' : PrimeSpec C, specMap D.α r' ≠ pU)
    (hV : ∀ r' : PrimeSpec C, specMap D.β r' ≠ pV)
    (hrU : (specMap D.α r).1 ≤ pU.1) (hrV : (specMap D.β r).1 ≤ pV.1) :
    ¬ ∃ s : GluedSpace D Set.univ → GluedSpace D (distOpen f),
        IsGluedContinuous D Set.univ (distOpen f) s ∧ (∀ x, glueProj D f (s x) = x) := by
  rintro ⟨s, hc, hs⟩
  have hα := D.α_open.1
  have sV : s (glueInr D Set.univ pV) = glueInr D (distOpen f) pV :=
    proj_inr_unique D f pV hV _ (hs _)
  have sU : s (glueInl D Set.univ pU) = glueInl D (distOpen f) pU :=
    proj_inl_unique D f pU hU _ (hs _)
  have oV := (hc _ (rangeInr_open D f)).2
  have oU := (hc _ (rangeInl_open D f)).1
  have mV : specMap D.β r ∈
      glueInr D Set.univ ⁻¹' (s ⁻¹' Set.range (glueInr D (distOpen f))) :=
    zo_gen oV (P := pV) (by simp only [Set.mem_preimage, sV]; exact ⟨pV, rfl⟩) hrV
  have mU : specMap D.α r ∈
      glueInl D Set.univ ⁻¹' (s ⁻¹' Set.range (glueInl D (distOpen f))) :=
    zo_gen oU (P := pU) (by simp only [Set.mem_preimage, sU]; exact ⟨pU, rfl⟩) hrU
  obtain ⟨q, hq⟩ := mV
  obtain ⟨p, hp⟩ := mU
  have hx : glueInl D Set.univ (specMap D.α r) = glueInr D Set.univ (specMap D.β r) := by
    rw [inl_inr]; exact ⟨r, trivial, rfl, rfl⟩
  rw [← hx] at hq
  have hpq : glueInl D (distOpen f) p = glueInr D (distOpen f) q := hp.trans hq.symm
  rw [inl_inr] at hpq
  obtain ⟨r'', hr'', ha'', -⟩ := hpq
  have h1 := hs (glueInl D Set.univ (specMap D.α r))
  rw [← hp, proj_inl, inl_inl] at h1
  have : r'' = r := hα (ha''.trans h1)
  subst this
  exact hr'' hf

end Sec

end OMA.X175B
namespace OMA.X175B

open OMA.S_mo_378313

section Sch

variable {K : Type} [Field K]

theorem coeff_mul_ne {p q : Laurent2 K} {x : ℤ × ℤ} (h : (p * q).coeff x ≠ 0) :
    ∃ a b : ℤ × ℤ, a + b = x ∧ p.coeff a ≠ 0 ∧ q.coeff b ≠ 0 := by
  classical
  have hx : x ∈ (p * q).coeff.support := Finsupp.mem_support_iff.mpr h
  have := AddMonoidAlgebra.support_coeff_mul_subset p q hx
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp this
  exact ⟨a, b, hab, Finsupp.mem_support_iff.mp ha, Finsupp.mem_support_iff.mp hb⟩

theorem coeff_monom (i j : ℤ) (x : ℤ × ℤ) :
    (monom2 K i j).coeff x = if (i, j) = x then 1 else 0 := by
  classical
  simp only [monom2, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

def subOf (P : ℤ → ℤ → Prop) (h0 : P 0 0)
    (hadd : ∀ i j i' j', P i j → P i' j' → P (i + i') (j + j')) : Subring (Laurent2 K) where
  carrier := { p | ∀ i j : ℤ, p.coeff (i, j) ≠ 0 → P i j }
  zero_mem' := by
    intro i j h
    exact absurd rfl h
  one_mem' := by
    intro i j h
    have h' : (monom2 K 0 0).coeff (i, j) ≠ 0 := h
    rw [coeff_monom] at h'
    split_ifs at h' with e
    · simp only [Prod.mk.injEq] at e
      rw [← e.1, ← e.2]; exact h0
    · exact absurd rfl h'
  add_mem' := by
    intro a b ha hb i j h
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h
    by_cases h1 : a.coeff (i, j) = 0
    · rw [h1, zero_add] at h
      exact hb i j h
    · exact ha i j h1
  neg_mem' := by
    intro a ha i j h
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, neg_ne_zero] at h
    exact ha i j h
  mul_mem' := by
    intro a b ha hb i j h
    obtain ⟨⟨i1, j1⟩, ⟨i2, j2⟩, e, h1, h2⟩ := coeff_mul_ne h
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at e
    rw [← e.1, ← e.2]
    exact hadd _ _ _ _ (ha _ _ h1) (hb _ _ h2)

theorem mem_subOf (P : ℤ → ℤ → Prop) (h0 : P 0 0)
    (hadd : ∀ i j i' j', P i j → P i' j' → P (i + i') (j + j')) (p : Laurent2 K) :
    p ∈ subOf P h0 hadd ↔ ∀ i j : ℤ, p.coeff (i, j) ≠ 0 → P i j := Iff.rfl

abbrev sA : Subring (Laurent2 K) :=
  subOf (fun i j => 0 ≤ i ∧ 0 ≤ j) (by simp) (by intros; omega)
abbrev sC : Subring (Laurent2 K) :=
  subOf (fun _ j => 0 ≤ j) (by simp) (by intros; omega)
abbrev sAy : Subring (Laurent2 K) :=
  subOf (fun i _ => 0 ≤ i) (by simp) (by intros; omega)
abbrev sR : Subring (Laurent2 K) :=
  subOf (fun i j => 0 ≤ i ∧ (i = 0 → 0 ≤ j)) (by simp) (by intros; omega)

theorem monom_mem_R (i j : ℤ) (h : 0 ≤ i ∧ (i = 0 → 0 ≤ j)) : monom2 K i j ∈ (sR : Subring _) := by
  intro a b hab
  rw [coeff_monom] at hab
  split_ifs at hab with e
  · simp only [Prod.mk.injEq] at e
    rw [← e.1, ← e.2]; exact h
  · exact absurd rfl hab

theorem monom_mem_A (i j : ℤ) (h : 0 ≤ i ∧ 0 ≤ j) : monom2 K i j ∈ (sA : Subring _) := by
  intro a b hab
  rw [coeff_monom] at hab
  split_ifs at hab with e
  · simp only [Prod.mk.injEq] at e
    rw [← e.1, ← e.2]; exact h
  · exact absurd rfl hab

theorem monom_mul (i j i' j' : ℤ) : monom2 K i j * monom2 K i' j' = monom2 K (i + i') (j + j') := by
  simp [monom2, AddMonoidAlgebra.single_mul_single]

theorem monom_pow (i j : ℤ) (n : ℕ) : monom2 K i j ^ n = monom2 K (n * i) (n * j) := by
  induction n with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; rfl
  | succ n ih => rw [pow_succ, ih, monom_mul]; push_cast; ring_nf

theorem coeff_monom_mul (p : Laurent2 K) (i j a b : ℤ) :
    (monom2 K i j * p).coeff (a, b) = p.coeff (a - i, b - j) := by
  rw [monom2, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  congr 1
  ext <;> simp <;> ring

theorem coeff_mul_monom (p : Laurent2 K) (i j a b : ℤ) :
    (p * monom2 K i j).coeff (a, b) = p.coeff (a - i, b - j) := by
  rw [mul_comm, coeff_monom_mul]

end Sch

end OMA.X175B
namespace OMA.X175B

open OMA.S_mo_378313

section Sch2

variable {K : Type} [Field K]

theorem natAbs_bound (p : Laurent2 K) (a : ℤ × ℤ) (ha : p.coeff a ≠ 0) :
    (a.1.natAbs : ℤ) ≤ ((∑ b ∈ p.coeff.support, b.1.natAbs : ℕ) : ℤ) := by
  have : a.1.natAbs ≤ ∑ b ∈ p.coeff.support, b.1.natAbs :=
    Finset.single_le_sum (f := fun b : ℤ × ℤ => b.1.natAbs) (fun _ _ => Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr ha)
  exact_mod_cast this

theorem p2b (p : Laurent2 K) : ∃ n : ℕ, monom2 K (n : ℤ) 0 * p ∈ (sR : Subring _) := by
  refine ⟨(∑ b ∈ p.coeff.support, b.1.natAbs) + 1, ?_⟩
  intro i j h
  rw [coeff_monom_mul] at h
  have hb := natAbs_bound p _ h
  simp only at hb
  have h3 : -|i - ((∑ b ∈ p.coeff.support, b.1.natAbs) + 1 : ℕ)| ≤
      i - ((∑ b ∈ p.coeff.support, b.1.natAbs) + 1 : ℕ) := neg_abs_le _
  rw [Int.natCast_natAbs] at hb
  push_cast at hb h3 ⊢
  constructor <;> [skip; intro] <;> linarith

theorem coeff_zero_A (a : (sA : Subring (Laurent2 K))) (i j : ℤ) (hj : j < 0) :
    (a : Laurent2 K).coeff (i, j) = 0 := by
  by_contra h
  have := a.2 i j h
  simp only at this
  omega

theorem coeff_zero_R (a : (sR : Subring (Laurent2 K))) (i j : ℤ) (hj : i = 0 ∧ j < 0) :
    (a : Laurent2 K).coeff (i, j) = 0 := by
  by_contra h
  have := a.2 i j h
  simp only at this
  omega

theorem ev_mul (p q : Laurent2 K) (hp : p ∈ (sR : Subring _)) (hq : q ∈ (sR : Subring _)) :
    (p * q).coeff (0, 0) = p.coeff (0, 0) * q.coeff (0, 0) := by
  classical
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  have key : ∀ a ∈ p.coeff.support, ∀ b ∈ q.coeff.support, a + b = (0, 0) → a = 0 ∧ b = 0 := by
    rintro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb e
    have h1 := hp a1 a2 (Finsupp.mem_support_iff.mp ha)
    have h2 := hq b1 b2 (Finsupp.mem_support_iff.mp hb)
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at e
    simp only at h1 h2
    refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;> simp <;> omega
  by_cases h0p : (0 : ℤ × ℤ) ∈ p.coeff.support
  · rw [Finset.sum_eq_single_of_mem (0 : ℤ × ℤ) h0p]
    · rw [Finsupp.sum]
      by_cases h0q : (0 : ℤ × ℤ) ∈ q.coeff.support
      · rw [Finset.sum_eq_single_of_mem (0 : ℤ × ℤ) h0q]
        · simp; rfl
        · intro b _ hb
          rw [if_neg]
          rw [zero_add]; exact hb
      · rw [Finset.sum_eq_zero]
        · rw [Finsupp.notMem_support_iff] at h0q
          rw [show ((0 : ℤ), (0 : ℤ)) = 0 from rfl, h0q, mul_zero]
        · intro b hb
          rw [if_neg]
          rw [zero_add]
          rintro rfl
          exact h0q hb
    · intro a ha hne
      rw [Finsupp.sum]
      apply Finset.sum_eq_zero
      intro b hb
      rw [if_neg]
      intro e
      exact hne (key a ha b hb e).1
  · rw [Finset.sum_eq_zero]
    · rw [Finsupp.notMem_support_iff] at h0p
      rw [show ((0 : ℤ), (0 : ℤ)) = 0 from rfl, h0p, zero_mul]
    · intro a ha
      rw [Finsupp.sum]
      apply Finset.sum_eq_zero
      intro b hb
      rw [if_neg]
      intro e
      have := (key a ha b hb e).1
      subst this
      exact h0p ha

def ev : (sR : Subring (Laurent2 K)) →+* K where
  toFun r := (r : Laurent2 K).coeff (0, 0)
  map_one' := by
    show (monom2 K 0 0).coeff (0, 0) = 1
    rw [coeff_monom, if_pos rfl]
  map_mul' := by
    intro a b
    exact ev_mul _ _ a.2 b.2
  map_zero' := rfl
  map_add' := by
    intro a b
    rfl

theorem incl_le : (sA : Subring (Laurent2 K)) ≤ sR := by
  intro p hp i j h
  have := hp i j h
  simp only at this
  constructor <;> [skip; intro] <;> omega

noncomputable def xA : (sA : Subring (Laurent2 K)) := ⟨monom2 K 1 0, monom_mem_A 1 0 (by omega)⟩
noncomputable def yA : (sA : Subring (Laurent2 K)) := ⟨monom2 K 0 1, monom_mem_A 0 1 (by omega)⟩

noncomputable def fR (n : ℕ) : (sR : Subring (Laurent2 K)) :=
  ⟨monom2 K 1 (-(n : ℤ)), monom_mem_R 1 _ (by omega)⟩

theorem incl_mem_M (a : (sA : Subring (Laurent2 K))) :
    a ∈ (specMap (Subring.inclusion (incl_le (K := K)))
      (⟨RingHom.ker (ev (K := K)), RingHom.ker_isPrime (ev (K := K))⟩ : PrimeSpec (sR : Subring (Laurent2 K)))).1 ↔
      (a : Laurent2 K).coeff (0, 0) = 0 := Iff.rfl

theorem p2c :
    ∃ qy mxy : PrimeSpec (sA : Subring (Laurent2 K)),
      qy.1 ≤ mxy.1 ∧
      (¬ ∃ P : PrimeSpec (sR : Subring (Laurent2 K)),
        specMap (Subring.inclusion (incl_le (K := K))) P = qy) ∧
      (∃ M : PrimeSpec (sR : Subring (Laurent2 K)),
        specMap (Subring.inclusion (incl_le (K := K))) M = mxy) ∧
      ¬ IsZariskiOpen (Set.range (specMap (Subring.inclusion (incl_le (K := K))))) := by
  set M : PrimeSpec (sR : Subring (Laurent2 K)) := ⟨RingHom.ker (ev (K := K)), RingHom.ker_isPrime (ev (K := K))⟩
  set mxy := specMap (Subring.inclusion (incl_le (K := K))) M with hmxy
  have : mxy.1.IsPrime := mxy.2
  let S : Submonoid (sA : Subring (Laurent2 K)) :=
    (Ideal.primeCompl mxy.1) ⊔ Submonoid.powers (xA (K := K))
  have hdis : Disjoint ((Ideal.span {yA (K := K)} : Ideal _) : Set _) ((S : Submonoid (sA : Subring (Laurent2 K))) : Set (sA : Subring (Laurent2 K))) := by
    rw [Set.disjoint_left]
    intro z hz hzS
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    obtain ⟨u, hu, w, hw, e⟩ := Submonoid.mem_sup.mp hzS
    obtain ⟨n, rfl⟩ := hw
    have hu' : ¬ ((u : Laurent2 K).coeff (0, 0) = 0) := hu
    have e2 := congrArg (fun z : (sA : Subring (Laurent2 K)) => (z : Laurent2 K).coeff ((n : ℤ), 0)) e
    simp only [Subring.coe_mul, SubmonoidClass.coe_pow, xA, yA, monom_pow, coeff_mul_monom] at e2
    rw [coeff_zero_A a _ _ (by norm_num)] at e2
    apply hu'
    rw [← e2]
    congr 1
    ext <;> simp
  obtain ⟨p, hp, hIp, hpS⟩ := Ideal.exists_le_prime_disjoint _ S hdis
  have hpm : p ≤ mxy.1 := by
    intro z hz
    by_contra hzm
    exact Set.disjoint_left.mp hpS hz (Submonoid.mem_sup_left (show z ∈ Ideal.primeCompl mxy.1 from hzm))
  have hxS : xA (K := K) ∈ S := Submonoid.mem_sup_right (Submonoid.mem_powers _)
  have hnot : ¬ ∃ P : PrimeSpec (sR : Subring (Laurent2 K)),
      specMap (Subring.inclusion (incl_le (K := K))) P = ⟨p, hp⟩ := by
    rintro ⟨P, hP⟩
    have hP1 : (specMap (Subring.inclusion (incl_le (K := K))) P).1 = p := congrArg Subtype.val hP
    have hy : yA ∈ p := hIp (Ideal.mem_span_singleton_self _)
    rw [← hP1] at hy
    have hy' : Subring.inclusion (incl_le (K := K)) yA ∈ P.1 := hy
    have hx : Subring.inclusion (incl_le (K := K)) (xA (K := K)) ∈ P.1 := by
      have e : Subring.inclusion (incl_le (K := K)) (xA (K := K)) = Subring.inclusion (incl_le (K := K)) yA *
          ⟨monom2 K 1 (-1), monom_mem_R 1 _ (by omega)⟩ := by
        apply Subtype.ext
        simp only [Subring.coe_mul, Subring.coe_inclusion, xA, yA, monom_mul]
        norm_num
      rw [e]
      exact P.1.mul_mem_right _ hy'
    have hx' : xA (K := K) ∈ p := by
      rw [← hP1]; exact hx
    exact Set.disjoint_left.mp hpS hx' hxS
  refine ⟨⟨p, hp⟩, mxy, hpm, hnot, ⟨M, rfl⟩, ?_⟩
  intro hopen
  obtain ⟨s, hs, hsub⟩ := hopen mxy ⟨M, rfl⟩
  exact hnot (hsub (fun h => hs (hpm h)))

theorem p2d :
    ∃ xA' yA' : (sA : Subring (Laurent2 K)),
      (xA' : Laurent2 K) = monom2 K 1 0 ∧
      (yA' : Laurent2 K) = monom2 K 0 1 ∧
      (∀ n : ℕ, ∃ r : (sR : Subring (Laurent2 K)),
        (Subring.inclusion (incl_le (K := K)) yA') ^ n * r = Subring.inclusion (incl_le (K := K)) xA') ∧
      (∀ p q : (sA : Subring (Laurent2 K)), (q : Laurent2 K).coeff (0, 0) ≠ 0 →
        xA' * q ≠ yA' * p) := by
  refine ⟨xA, yA, rfl, rfl, ?_, ?_⟩
  · intro n
    refine ⟨fR n, ?_⟩
    apply Subtype.ext
    simp only [Subring.coe_mul, SubmonoidClass.coe_pow, Subring.coe_inclusion, xA, yA, fR,
      monom_pow, monom_mul]
    congr 1 <;> ring
  · intro p q hq e
    have e2 := congrArg (fun z : (sA : Subring (Laurent2 K)) => (z : Laurent2 K).coeff (1, 0)) e
    simp only [Subring.coe_mul, xA, yA, coeff_monom_mul] at e2
    rw [coeff_zero_A p _ _ (by norm_num)] at e2
    apply hq
    rw [← e2]
    congr 1

def idealJ (n : ℕ) : Ideal (sR : Subring (Laurent2 K)) where
  carrier := { z | ∀ i j : ℤ, (z : Laurent2 K).coeff (i, j) ≠ 0 → 1 ≤ i ∧ (i = 1 → -(n : ℤ) ≤ j) }
  zero_mem' := by
    intro i j h
    exact absurd rfl h
  add_mem' := by
    intro a b ha hb i j h
    simp only [Subring.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h
    by_cases h1 : (a : Laurent2 K).coeff (i, j) = 0
    · rw [h1, zero_add] at h
      exact hb i j h
    · exact ha i j h1
  smul_mem' := by
    intro c z hz i j h
    simp only [smul_eq_mul, Subring.coe_mul] at h
    obtain ⟨⟨i1, j1⟩, ⟨i2, j2⟩, e, h1, h2⟩ := coeff_mul_ne h
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at e
    have c1 := c.2 i1 j1 h1
    have c2 := hz i2 j2 h2
    simp only at c1 c2
    constructor <;> [skip; intro] <;> omega

theorem p2e :
    ∃ f_seq : ℕ → (sR : Subring (Laurent2 K)),
      (∀ n : ℕ, (f_seq n : Laurent2 K) = monom2 K 1 (-(n : ℤ))) ∧
      (∀ n : ℕ, f_seq (n + 1) ∉
        Ideal.span { r : (sR : Subring (Laurent2 K)) | ∃ k ≤ n, r = f_seq k }) := by
  refine ⟨fR, fun n => rfl, ?_⟩
  intro n hmem
  have hle : Ideal.span { r : (sR : Subring (Laurent2 K)) | ∃ k ≤ n, r = fR k } ≤ idealJ n := by
    rw [Ideal.span_le]
    rintro r ⟨k, hk, rfl⟩ i j h
    change (monom2 K 1 (-(k : ℤ))).coeff (i, j) ≠ 0 at h
    rw [coeff_monom] at h
    split_ifs at h with e
    · simp only [Prod.mk.injEq] at e
      rw [← e.1, ← e.2]
      constructor <;> [skip; intro] <;> omega
    · exact absurd rfl h
  have := hle hmem 1 (-((n + 1 : ℕ) : ℤ)) (by
    change (monom2 K 1 (-((n + 1 : ℕ) : ℤ))).coeff _ ≠ 0
    rw [coeff_monom, if_pos rfl]
    exact one_ne_zero)
  have := this.2 rfl
  push_cast at this
  omega

theorem part2 : ∃ (subA subC subAy subR : Subring (Laurent2 K)),
        (subA : Set (Laurent2 K)) = polyCarrier K ∧
        (subC : Set (Laurent2 K)) = locXCarrier K ∧
        (subAy : Set (Laurent2 K)) = locYCarrier K ∧
        (subR : Set (Laurent2 K)) = schwedeCarrier K ∧
        (∀ p : Laurent2 K, (p ∈ subR ∧ p ∈ subC) ↔ p ∈ subA) ∧
        (∀ p : Laurent2 K, ∃ n : ℕ, monom2 K (n : ℤ) 0 * p ∈ subR) ∧
        (∃ incl : subA →+* subR,
          (∀ a : subA, (incl a : Laurent2 K) = (a : Laurent2 K)) ∧
          (∃ qy mxy : PrimeSpec subA,
            qy.1 ≤ mxy.1 ∧
            (¬ ∃ P : PrimeSpec subR, specMap incl P = qy) ∧
            (∃ M : PrimeSpec subR, specMap incl M = mxy) ∧
            ¬ IsZariskiOpen (Set.range (specMap incl))) ∧
          (∃ xA yA : subA,
            (xA : Laurent2 K) = monom2 K 1 0 ∧
            (yA : Laurent2 K) = monom2 K 0 1 ∧
            (∀ n : ℕ, ∃ r : subR, (incl yA) ^ n * r = incl xA) ∧
            (∀ p q : subA, (q : Laurent2 K).coeff (0, 0) ≠ 0 → xA * q ≠ yA * p))) ∧
        (∃ f_seq : ℕ → subR,
          (∀ n : ℕ, (f_seq n : Laurent2 K) = monom2 K 1 (-(n : ℤ))) ∧
          (∀ n : ℕ, f_seq (n + 1) ∉ Ideal.span { r : subR | ∃ k ≤ n, r = f_seq k })) := by
  refine ⟨sA, sC, sAy, sR, rfl, rfl, rfl, rfl, ?_, p2b, ⟨Subring.inclusion (incl_le (K := K)),
    fun a => rfl, p2c, p2d⟩, p2e⟩
  intro p
  constructor
  · rintro ⟨h1, h2⟩ i j h
    exact ⟨(h1 i j h).1, h2 i j h⟩
  · intro h
    refine ⟨fun i j hij => ?_, fun i j hij => (h i j hij).2⟩
    have := h i j hij
    exact ⟨this.1, fun _ => this.2⟩

end Sch2

end OMA.X175B

theorem OMA.solution : type_of% @OMA.S_mo_378313.main := by
  refine ⟨?_, fun K _ => OMA.X175B.part2⟩
  intro A B C _ _ _ D f
  exact ⟨OMA.X175B.p1a_cont D f, OMA.X175B.p1a_surj D f, OMA.X175B.p1a_uniq D f,
    OMA.X175B.p1a_fib D f, OMA.X175B.p1b D f, OMA.X175B.p1c D f, OMA.X175B.p1c' D f,
    OMA.X175B.p1d D f⟩
