import OMAStatements.S_mo_275349
import Mathlib.Tactic

open OMA.S_mo_275349

theorem OMA.solution : type_of% @OMA.S_mo_275349.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M S _ _ dM dS f hm hs hf hmm hss hc
    have hm0 (q : ℤ) : dM q 0 = 0 := by
      apply add_left_cancel (a := dM q 0)
      simpa only [zero_add, add_zero] using (hm q 0 0).symm
    have hf0 (q : ℤ) : f q 0 = 0 := by
      apply add_left_cancel (a := f q 0)
      simpa only [zero_add, add_zero] using (hf q 0 0).symm
    refine ⟨?_, fun _ => rfl, ?_, ?_, ?_, ?_, fun _ _ => rfl⟩
    · intro q x
      apply Prod.ext
      · exact hmm q x.1
      · change f (q + 1) (dM q x.1) - dS (q + 1 - 1)
          (f q x.1 - dS (q - 1) x.2) = 0
        have hz := hss (q - 1) x.2
        rw [show q - 1 + 1 = q by omega] at hz
        rw [show q + 1 - 1 = q by omega, hs, hc, hz, sub_zero, sub_self]
    · intro a b h
      exact congrArg Prod.snd h
    · intro a
      exact ⟨(a, 0), rfl⟩
    · rintro ⟨a, b⟩
      constructor
      · intro h
        exact ⟨b, Prod.ext h.symm rfl⟩
      · rintro ⟨θ, h⟩
        exact (congrArg Prod.fst h).symm
    · intro q θ
      apply Prod.ext
      · exact hm0 _
      · change f (q + 1) 0 - dS (q + 1 - 1) θ = -dS q θ
        rw [hf0, show q + 1 - 1 = q by omega, zero_sub]
  · intro M S _ _ dM dS f hm0 hs hs0 hf0 hf hmm hss hc
    have hneg (q : ℤ) (a : S) : dS q (-a) = -dS q a := by
      simpa only [zero_sub, hs0] using hs q 0 a
    refine ⟨?_, ?_, ?_⟩
    · intro q ω hω
      constructor
      · rintro ⟨x, hx, η, hη⟩
        have h₂ : f q x.1 - dS (q - 1) x.2 = 0 := congrArg Prod.snd hx
        change x.1 - ω = dM (q - 1) η at hη
        refine ⟨x.2 - f (q - 1) η, ?_⟩
        rw [hs, hc, show q - 1 + 1 = q by omega, ← hη, hf, ← sub_eq_zero.mp h₂]
        abel
      · rintro ⟨θ, hθ⟩
        refine ⟨(ω, θ), Prod.ext hω (sub_eq_zero.mpr hθ), 0, ?_⟩
        change ω - ω = dM (q - 1) 0
        rw [sub_self, hm0]
    · intro q θ _
      constructor
      · rintro ⟨x, hx⟩
        have h₂ : f q x.1 - dS (q - 1) x.2 = θ := congrArg Prod.snd hx
        refine ⟨x.1, -x.2, congrArg Prod.fst hx, ?_⟩
        rw [← h₂, hneg]
        abel
      · rintro ⟨ω, η, hω, hη⟩
        refine ⟨(ω, -η), Prod.ext hω ?_⟩
        change f q ω - dS (q - 1) (-η) = θ
        rw [hneg, ← hη]
        abel
    · intro q x hx
      constructor
      · rintro ⟨θ, _, y, hy⟩
        refine ⟨y.1, ?_⟩
        have h₁ : x.1 - 0 = dM q y.1 := congrArg Prod.fst hy
        simpa only [coneBeta, sub_zero] using h₁
      · rintro ⟨η, hη⟩
        change x.1 = dM q η at hη
        have h₂ : f (q + 1) x.1 - dS (q + 1 - 1) x.2 = 0 := congrArg Prod.snd hx
        refine ⟨x.2 - f q η, ?_, (η, 0), Prod.ext ?_ ?_⟩
        · rw [show q + 1 - 1 = q by omega] at h₂
          rw [hs, hc, ← hη, sub_eq_zero.mp h₂, sub_self]
        · change x.1 - 0 = dM q η
          rwa [sub_zero]
        · change x.2 - (x.2 - f q η) = f q η - dS (q - 1) 0
          rw [hs0]
          abel
  · intro M S _ _ dM dS f mM mS haM haS hs hn hf hc hlM hlS
    refine ⟨?_, ?_, fun _ _ _ => rfl⟩
    · intro p q x y
      apply Prod.ext
      · exact hlM p q x.1 y.1
      · change f (p + q) (mM x.1 y.1) - dS (p + q - 1) (mS x.2 (f q y.1)) =
          mS (f p x.1 - dS (p - 1) x.2) (f q y.1) +
            signAction p (mS x.2 (f (q + 1) (dM q y.1)))
        rw [hf, show p + q - 1 = (p - 1) + q by omega, hlS, ← hc, hs]
        by_cases h : p % 2 = 0
        · have h' : (p - 1) % 2 ≠ 0 := by omega
          simp only [signAction, if_pos h, if_neg h']
          abel
        · have h' : (p - 1) % 2 = 0 := by omega
          simp only [signAction, if_neg h, if_pos h']
          abel
    · intro q r x y z
      apply Prod.ext
      · exact haM x.1 y.1 z.1
      · exact (haS x.2 (f q y.1) (f r z.1)).trans
          (congrArg (mS x.2) (hf q r y.1 z.1).symm)
  · intro M S _ _ dM dS f g K hs hk
    refine ⟨?_, ?_, ?_⟩
    · intro q x
      refine Prod.ext ?_ ?_
      · rfl
      · change f q x.1 - dS (q - 1) x.2 - K (q + 1) (dM q x.1) =
          g q x.1 - dS (q - 1) (x.2 - K q x.1)
        rw [hs, sub_eq_iff_eq_add.mp (hk q x.1)]
        abel
    · intro q x
      refine Prod.ext ?_ ?_
      · rfl
      · change x.2 - K q x.1 - -K q x.1 = x.2
        abel
    · intro q x
      refine Prod.ext ?_ ?_
      · rfl
      · change x.2 - -K q x.1 - K q x.1 = x.2
        abel
  · intro M S _ _ dM dS f hm hmm hs0 hf hc hsurj
    constructor
    · intro q x hx
      have h₁ : dM q x.1 = 0 := congrArg Prod.fst hx
      have h₂ : f q x.1 - dS (q - 1) x.2 = 0 := congrArg Prod.snd hx
      obtain ⟨η, hη⟩ := hsurj (q - 1) x.2
      have he : q - 1 + 1 = q := by omega
      refine ⟨x.1 - dM (q - 1) η, η, ?_, ?_, Prod.ext ?_ ?_⟩
      · have hz := hmm (q - 1) η
        rw [he] at hz
        rw [hm, h₁, hz, sub_zero]
      · have hchain := hc (q - 1) η
        rw [he, hη] at hchain
        rw [hf, ← hchain, sub_eq_zero.mp h₂, sub_self]
      · change x.1 - (x.1 - dM (q - 1) η) = dM (q - 1) η
        abel
      · change x.2 - 0 = f (q - 1) η - dS (q - 1 - 1) 0
        rw [hη, hs0, sub_zero]
    · intro q ω y _ hy
      have h₁ : ω = dM (q - 1) y.1 := congrArg Prod.fst hy
      have h₂ : 0 = f (q - 1) y.1 - dS (q - 1 - 1) y.2 := congrArg Prod.snd hy
      obtain ⟨z, hz⟩ := hsurj (q - 1 - 1) y.2
      have he : q - 1 - 1 + 1 = q - 1 := by omega
      refine ⟨y.1 - dM (q - 1 - 1) z, ?_, ?_⟩
      · have hchain := hc (q - 1 - 1) z
        rw [he, hz] at hchain
        rw [hf, ← hchain, sub_eq_zero.mp h₂.symm, sub_self]
      · have hMz := hmm (q - 1 - 1) z
        rw [he] at hMz
        rw [hm, h₁, hMz, sub_zero]
