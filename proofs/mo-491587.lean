import OMAStatements.S_mo_491587
import Mathlib

/-!
Everything follows from one observation: if a twist of E by N is normalized and E
tensor M has a section, then deg N is at most deg M (apply the vanishing condition
to M - N). This gives uniqueness of the invariant, the base-change inequality and
the equality criterion. Decomposable bundles are normalized after twisting by the
inverse of the summand of larger degree. The jump witness lives on the projective
line with the doubling map as pullback.
-/

open OMA.S_mo_491587 in
theorem OMA.solution : type_of% @OMA.S_mo_491587.main := by
  have hc : ∀ (C : CurvePic) (a b : C.Pic), C.add a (C.add (C.neg a) b) = b := by
    intro C a b
    rw [← C.add_assoc, C.add_neg, C.zero_add]
  have hswap : ∀ (C : CurvePic) (a b c d : C.Pic),
      C.add (C.add a b) (C.add c d) = C.add (C.add a c) (C.add b d) := by
    intro C a b c d
    rw [C.add_assoc, C.add_assoc, ← C.add_assoc b c d, C.add_comm b c, C.add_assoc c b d]
  have hI : ∀ (C : CurvePic) (E : Rank2Bundle C) (N : C.Pic),
      hartshorneInv (twist E N) = -(C.deg E.det) - 2 * C.deg N := by
    intro C E N
    show -(C.deg (C.add E.det (C.add N N))) = _
    rw [C.deg_add, C.deg_add]
    ring
  have K : ∀ (C : CurvePic) (E : Rank2Bundle C) (N M : C.Pic),
      IsNormalized (twist E N) → E.HasTwistSec M → C.deg N ≤ C.deg M := by
    intro C E N M hN hM
    by_contra hlt
    rw [not_le] at hlt
    refine hN.2 (C.add (C.neg N) M) ?_ ?_
    · rw [C.deg_add, C.deg_neg]
      linarith
    · show E.HasTwistSec (C.add N (C.add (C.neg N) M))
      rw [hc]
      exact hM
  have D1 : ∀ (C : CurvePic) (L₁ L₂ : C.Pic), C.deg L₂ ≤ C.deg L₁ →
      IsNormalized (twist (decompBundle L₁ L₂) (C.neg L₁)) := by
    intro C L₁ L₂ h
    refine ⟨Or.inl ?_, ?_⟩
    · show C.HasSec (C.add L₁ (C.add (C.neg L₁) C.zero))
      rw [hc]
      exact C.hasSec_zero
    · intro L hL hs
      have hs' : C.HasSec (C.add L₁ (C.add (C.neg L₁) L)) ∨
          C.HasSec (C.add L₂ (C.add (C.neg L₁) L)) := hs
      rcases hs' with h1 | h1
      · rw [hc] at h1
        have h2 := C.deg_nonneg_of_hasSec _ h1
        linarith
      · have h2 := C.deg_nonneg_of_hasSec _ h1
        rw [C.deg_add, C.deg_add, C.deg_neg] at h2
        linarith
  have D2 : ∀ (C : CurvePic) (L₁ L₂ : C.Pic), C.deg L₁ ≤ C.deg L₂ →
      IsNormalized (twist (decompBundle L₁ L₂) (C.neg L₂)) := by
    intro C L₁ L₂ h
    refine ⟨Or.inr ?_, ?_⟩
    · show C.HasSec (C.add L₂ (C.add (C.neg L₂) C.zero))
      rw [hc]
      exact C.hasSec_zero
    · intro L hL hs
      have hs' : C.HasSec (C.add L₁ (C.add (C.neg L₂) L)) ∨
          C.HasSec (C.add L₂ (C.add (C.neg L₂) L)) := hs
      rcases hs' with h1 | h1
      · have h2 := C.deg_nonneg_of_hasSec _ h1
        rw [C.deg_add, C.deg_add, C.deg_neg] at h2
        linarith
      · rw [hc] at h1
        have h2 := C.deg_nonneg_of_hasSec _ h1
        linarith
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro C E
    refine ⟨?_, ?_, ?_⟩
    · intro N₁ N₂ h1 h2
      have a := K C E N₁ (C.add N₂ C.zero) h1 h2.1
      have b := K C E N₂ (C.add N₁ C.zero) h2 h1.1
      rw [C.deg_add, C.deg_zero] at a b
      have e : C.deg N₁ = C.deg N₂ := by linarith
      refine ⟨e, ?_⟩
      rw [hI, hI, e]
    · intro N M hN
      refine ⟨C.add (C.neg M) N, ⟨?_, ?_⟩, ?_⟩
      · show E.HasTwistSec (C.add M (C.add (C.add (C.neg M) N) C.zero))
        rw [C.add_assoc, hc]
        exact hN.1
      · intro L hL
        show ¬ E.HasTwistSec (C.add M (C.add (C.add (C.neg M) N) L))
        rw [C.add_assoc, hc]
        exact hN.2 L hL
      · rw [hI, hI]
        show -(C.deg (C.add E.det (C.add M M))) - 2 * C.deg (C.add (C.neg M) N) = _
        simp only [C.deg_add, C.deg_neg]
        ring
    · intro N hN
      refine ⟨?_, ?_⟩
      · rw [hI, C.deg_neg]
        show -(C.deg E.det) - 2 * C.deg N = 2 * -C.deg N - C.deg E.det
        ring
      · intro L hL
        have k := K C E N (C.neg L) hN hL
        rw [C.deg_neg] at k
        rw [hI]
        show 2 * C.deg L - C.deg E.det ≤ _
        linarith
  · intro C B f E₀ E_B hN hP
    have hsec : E_B.HasTwistSec B.zero := by
      have h := hP.2 C.zero hN.1
      rw [f.pull_zero] at h
      exact h
    refine ⟨hsec, ?_⟩
    intro M hM
    have hM0 : B.deg M ≤ 0 := by
      have h := K B E_B M B.zero hM hsec
      rw [B.deg_zero] at h
      exact h
    have hd : B.deg E_B.det = (f.degMap : ℤ) * C.deg E₀.det := by
      rw [hP.1, f.deg_pull]
    have hi : hartshorneInv (twist E_B M) =
        (f.degMap : ℤ) * hartshorneInv E₀ + 2 * (-B.deg M) := by
      rw [hI, hd]
      show _ = (f.degMap : ℤ) * (-(C.deg E₀.det)) + 2 * (-B.deg M)
      ring
    refine ⟨hM0, hi, ?_, ?_, ?_⟩
    · rw [hi]
      linarith
    · rw [hi]
      exact ⟨-B.deg M, by ring⟩
    · constructor
      · intro h
        have hz : B.deg M = 0 := by
          rw [hi] at h
          linarith
        refine ⟨hsec, ?_⟩
        intro L hL hs
        refine hM.2 (B.add (B.neg M) L) ?_ ?_
        · rw [B.deg_add, B.deg_neg]
          linarith
        · show E_B.HasTwistSec (B.add M (B.add (B.neg M) L))
          rw [hc]
          exact hs
      · intro hNB
        have hge : ¬ B.deg M < 0 := by
          intro hlt
          refine hNB.2 (B.add M B.zero) ?_ hM.1
          rw [B.deg_add, B.deg_zero]
          linarith
        rw [hi]
        linarith
  · intro C L₁ L₂
    rcases le_total (C.deg L₂) (C.deg L₁) with h | h
    · refine ⟨C.neg L₁, D1 C L₁ L₂ h, ?_⟩
      rw [hI]
      show -(C.deg (C.add L₁ L₂)) - 2 * C.deg (C.neg L₁) = _
      rw [C.deg_add, C.deg_neg, abs_of_nonneg (by linarith)]
      ring
    · refine ⟨C.neg L₂, D2 C L₁ L₂ h, ?_⟩
      rw [hI]
      show -(C.deg (C.add L₁ L₂)) - 2 * C.deg (C.neg L₂) = _
      rw [C.deg_add, C.deg_neg, abs_of_nonpos (by linarith)]
      ring
  · intro C B f L₁ L₂ h
    have hd : (0 : ℤ) < f.degMap := by exact_mod_cast f.degMap_pos
    refine ⟨D1 C L₁ L₂ h, ⟨?_, ?_⟩, ⟨Or.inl ?_, ?_⟩, ?_⟩
    · show B.add (f.pull (C.add L₁ (C.neg L₁))) (f.pull (C.add L₂ (C.neg L₁))) =
        f.pull (C.add (C.add L₁ L₂) (C.add (C.neg L₁) (C.neg L₁)))
      rw [← f.pull_add, hswap C L₁ (C.neg L₁) L₂ (C.neg L₁)]
    · intro L hL
      have hL' : C.HasSec (C.add L₁ (C.add (C.neg L₁) L)) ∨
          C.HasSec (C.add L₂ (C.add (C.neg L₁) L)) := hL
      show B.HasSec (B.add (f.pull (C.add L₁ (C.neg L₁))) (f.pull L)) ∨
        B.HasSec (B.add (f.pull (C.add L₂ (C.neg L₁))) (f.pull L))
      rcases hL' with h1 | h1
      · left
        have h2 := f.hasSec_pull _ h1
        rw [← C.add_assoc, f.pull_add] at h2
        exact h2
      · right
        have h2 := f.hasSec_pull _ h1
        rw [← C.add_assoc, f.pull_add] at h2
        exact h2
    · show B.HasSec (B.add (f.pull (C.add L₁ (C.neg L₁))) B.zero)
      rw [C.add_neg, f.pull_zero, B.zero_add]
      exact B.hasSec_zero
    · intro L hL hs
      have hs' : B.HasSec (B.add (f.pull (C.add L₁ (C.neg L₁))) L) ∨
          B.HasSec (B.add (f.pull (C.add L₂ (C.neg L₁))) L) := hs
      rcases hs' with h1 | h1
      · have h2 := B.deg_nonneg_of_hasSec _ h1
        rw [B.deg_add, f.deg_pull, C.deg_add, C.deg_neg] at h2
        nlinarith
      · have h2 := B.deg_nonneg_of_hasSec _ h1
        rw [B.deg_add, f.deg_pull, C.deg_add, C.deg_neg] at h2
        nlinarith [mul_nonneg hd.le (sub_nonneg.mpr h)]
    · show -(B.deg (B.add (f.pull (C.add L₁ (C.neg L₁))) (f.pull (C.add L₂ (C.neg L₁))))) =
        (f.degMap : ℤ) * -(C.deg (C.add (C.add L₁ L₂) (C.add (C.neg L₁) (C.neg L₁))))
      simp only [B.deg_add, f.deg_pull, C.deg_add, C.deg_neg]
      ring
  · intro B f e he
    have hd : (0 : ℤ) < f.degMap := by exact_mod_cast f.degMap_pos
    have e0 : f.pull (projLineO 0) = B.zero := f.pull_zero
    have hinv : hartshorneInv (decompBundle (f.pull (projLineO 0)) (f.pull (projLineO (-e)))) =
        (f.degMap : ℤ) * e := by
      show -(B.deg (B.add (f.pull (projLineO 0)) (f.pull (projLineO (-e))))) = (f.degMap : ℤ) * e
      rw [B.deg_add, f.deg_pull, f.deg_pull]
      show -((f.degMap : ℤ) * 0 + (f.degMap : ℤ) * (-e)) = _
      ring
    refine ⟨⟨Or.inl ?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨Or.inl ?_, ?_⟩, hinv, ?_⟩
    · show (0 : ℤ) ≤ 0 + 0
      norm_num
    · intro (L : ℤ) (hL : L < 0) hs
      have hs' : (0 : ℤ) ≤ 0 + L ∨ (0 : ℤ) ≤ -e + L := hs
      omega
    · show -((0 : ℤ) + -e) = e
      ring
    · exact (f.pull_add (projLineO 0) (projLineO (-e))).symm
    · intro L hL
      have hL' : projLinePic.HasSec (projLinePic.add (projLineO 0) L) ∨
          projLinePic.HasSec (projLinePic.add (projLineO (-e)) L) := hL
      show B.HasSec (B.add (f.pull (projLineO 0)) (f.pull L)) ∨
        B.HasSec (B.add (f.pull (projLineO (-e))) (f.pull L))
      rcases hL' with h1 | h1
      · left
        have h2 := f.hasSec_pull _ h1
        rw [f.pull_add] at h2
        exact h2
      · right
        have h2 := f.hasSec_pull _ h1
        rw [f.pull_add] at h2
        exact h2
    · show B.HasSec (B.add (f.pull (projLineO 0)) B.zero)
      rw [e0, B.zero_add]
      exact B.hasSec_zero
    · intro L hL hs
      have hs' : B.HasSec (B.add (f.pull (projLineO 0)) L) ∨
          B.HasSec (B.add (f.pull (projLineO (-e))) L) := hs
      rcases hs' with h1 | h1
      · have h2 := B.deg_nonneg_of_hasSec _ h1
        rw [B.deg_add, e0, B.deg_zero] at h2
        linarith
      · have h2 := B.deg_nonneg_of_hasSec _ h1
        rw [B.deg_add, f.deg_pull] at h2
        have h3 : (0 : ℤ) ≤ (f.degMap : ℤ) * (-e) + B.deg L := h2
        nlinarith [mul_nonneg hd.le he]
    · intro h2
      rw [hinv, h2, Nat.cast_ofNat]
  · rintro e d k ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [numInter, numPull]
    exact ⟨by ring, by ring, by ring, by ring⟩
  · refine ⟨projLinePic, projLinePic,
      { degMap := 2
        degMap_pos := by decide
        pull := fun n : ℤ => 2 * n
        pull_zero := by
          show (2 : ℤ) * 0 = 0
          norm_num
        pull_add := fun (a b : ℤ) => by
          show 2 * (a + b) = 2 * a + 2 * b
          ring
        pull_neg := fun (a : ℤ) => by
          show 2 * (-a) = -(2 * a)
          ring
        deg_pull := fun (L : ℤ) => by
          show (2 : ℤ) * L = ((2 : ℕ) : ℤ) * L
          norm_num
        hasSec_pull := fun (L : ℤ) (h : (0 : ℤ) ≤ L) => by
          show (0 : ℤ) ≤ 2 * L
          omega },
      ⟨(1 : ℤ), fun L : ℤ => 0 ≤ L⟩, ⟨(2 : ℤ), fun L : ℤ => -1 ≤ L⟩, (-1 : ℤ),
      rfl, ?_, rfl, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · refine ⟨le_refl (0 : ℤ), ?_⟩
      intro (L : ℤ) (hL : L < 0) (h : (0 : ℤ) ≤ L)
      omega
    · show (2 : ℤ) = 2 * 1
      norm_num
    · intro (L : ℤ) (h : (0 : ℤ) ≤ L)
      show (-1 : ℤ) ≤ 2 * L
      omega
    · intro h
      exact h.2 (-1 : ℤ) (show (-1 : ℤ) < 0 by norm_num) (show (-1 : ℤ) ≤ -1 from le_refl _)
    · show (-1 : ℤ) ≤ -1 + 0
      norm_num
    · intro (L : ℤ) (hL : L < 0) (h : (-1 : ℤ) ≤ -1 + L)
      omega
    · show -((2 : ℤ) + (-1 + -1)) = 0
      norm_num
    · show ((2 : ℕ) : ℤ) * -(1 : ℤ) < -((2 : ℤ) + (-1 + -1))
      norm_num
