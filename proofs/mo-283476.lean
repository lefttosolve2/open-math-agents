import OMAStatements.S_mo_283476

open OMA.S_mo_283476

private theorem intersects (a d p e : Point) (h : d.1*e.2 - d.2*e.1 ≠ 0) :
    ¬ Disjoint (line p e) (line a d) := by
  intro hd
  let D := d.1*e.2 - d.2*e.1
  have hD : D ≠ 0 := h
  let s := ((p.1-a.1)*e.2-(p.2-a.2)*e.1)/D
  let t := ((p.1-a.1)*d.2-(p.2-a.2)*d.1)/D
  let x : Point := (p.1+t*e.1,p.2+t*e.2)
  have hpe : x ∈ line p e := ⟨t, rfl⟩
  have had : x ∈ line a d := by
    refine ⟨s, ?_⟩
    apply Prod.ext <;> dsimp [x,s,t,D] <;> field_simp [h] <;> ring
  exact Set.disjoint_left.mp hd hpe had

private theorem sameDirection (d e : Point) (hd : d ≠ 0) (he : e ≠ 0)
    (h : d.1*e.2 - d.2*e.1 = 0) :
    ∃ k : ℝ, k ≠ 0 ∧ e.1 = k*d.1 ∧ e.2 = k*d.2 := by
  by_cases h₁ : d.1 = 0
  · have h₂ : d.2 ≠ 0 := fun hn => hd (Prod.ext h₁ hn)
    have he₁ : e.1 = 0 := by
      rw [h₁,zero_mul,zero_sub,neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left h₂
    have he₂ : e.2 ≠ 0 := fun hn => he (Prod.ext he₁ hn)
    refine ⟨e.2/d.2, div_ne_zero he₂ h₂, ?_, ?_⟩
    · simp [h₁, he₁]
    · field_simp
  · have h₂ : e.2 = (e.1/d.1)*d.2 := by
      field_simp
      linarith only [h]
    have he₁ : e.1 ≠ 0 := by
      intro hn
      apply he
      exact Prod.ext hn (by simpa [hn] using h₂)
    exact ⟨e.1/d.1, div_ne_zero he₁ h₁, by field_simp, h₂⟩

theorem OMA.solution : type_of% @OMA.S_mo_283476.main := by
  intro a d p hd hp
  refine ⟨line p d, ⟨⟨d, hd, rfl⟩, ?_⟩, ?_⟩
  · apply Set.disjoint_left.mpr
    rintro x ⟨s, hs⟩ ⟨t, ht⟩
    apply hp
    refine ⟨t-s, ?_⟩
    apply Prod.ext
    · have h := congrArg Prod.fst (hs.symm.trans ht)
      dsimp at h ⊢
      linarith
    · have h := congrArg Prod.snd (hs.symm.trans ht)
      dsimp at h ⊢
      linarith
  · rintro L ⟨⟨e, he, rfl⟩, hdis⟩
    have h : d.1*e.2 - d.2*e.1 = 0 := by
      by_contra hn
      exact intersects a d p e hn hdis
    obtain ⟨k, hk, h₁, h₂⟩ := sameDirection d e hd he h
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨t*k, ?_⟩
      rw [h₁,h₂]
      congr 1 <;> ring
    · rintro ⟨t, rfl⟩
      refine ⟨t/k, ?_⟩
      rw [h₁,h₂]
      congr 1 <;> field_simp