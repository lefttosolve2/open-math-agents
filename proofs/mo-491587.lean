import OMAStatements.S_mo_491587
import Mathlib

-- Problem: mo-491587
-- Upstream: https://mathoverflow.net/questions/491587
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_491587 in
theorem OMA.solution : type_of% @OMA.S_mo_491587.main := by
  have h0 : ∀ (C : CurvePic) (a : C.Pic), C.add a C.zero = a := fun C a => by
    rw [C.add_comm]; exact C.zero_add a
  have hc : ∀ (C : CurvePic) (a b : C.Pic), C.add a (C.add (C.neg a) b) = b := fun C a b => by
    rw [← C.add_assoc, C.add_neg, C.zero_add]
  have gen : ∀ (C : CurvePic) (A A' : C.Pic), C.deg A' ≤ C.deg A →
      IsNormalized (twist (decompBundle A A') (C.neg A)) ∧
      IsNormalized (twist (decompBundle A' A) (C.neg A)) ∧
      hartshorneInv (twist (decompBundle A A') (C.neg A)) = C.deg A - C.deg A' ∧
      hartshorneInv (twist (decompBundle A' A) (C.neg A)) = C.deg A - C.deg A' := by
    intro C A A' h
    have s0 : C.HasSec (C.add A (C.add (C.neg A) C.zero)) := by
      rw [hc]; exact C.hasSec_zero
    have n1 : ∀ L : C.Pic, C.deg L < 0 → ¬ C.HasSec (C.add A (C.add (C.neg A) L)) := by
      intro L hL hs
      rw [hc] at hs
      have := C.deg_nonneg_of_hasSec _ hs; omega
    have n2 : ∀ L : C.Pic, C.deg L < 0 → ¬ C.HasSec (C.add A' (C.add (C.neg A) L)) := by
      intro L hL hs
      have := C.deg_nonneg_of_hasSec _ hs
      rw [C.deg_add, C.deg_add, C.deg_neg] at this; omega
    refine ⟨⟨Or.inl s0, fun L hL hs => ?_⟩, ⟨Or.inr s0, fun L hL hs => ?_⟩, ?_, ?_⟩
    · rcases hs with hs | hs
      · exact n1 L hL hs
      · exact n2 L hL hs
    · rcases hs with hs | hs
      · exact n2 L hL hs
      · exact n1 L hL hs
    · simp only [hartshorneInv, bundleDeg, twist, decompBundle, C.deg_add, C.deg_neg]; omega
    · simp only [hartshorneInv, bundleDeg, twist, decompBundle, C.deg_add, C.deg_neg]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C E
    have key : ∀ N₁ N₂ : C.Pic, IsNormalized (twist E N₁) → E.HasTwistSec N₂ →
        C.deg N₁ ≤ C.deg N₂ := by
      intro N₁ N₂ h1 h2
      by_contra hlt
      apply h1.2 (C.add (C.neg N₁) N₂) (by rw [C.deg_add, C.deg_neg]; omega)
      show E.HasTwistSec (C.add N₁ (C.add (C.neg N₁) N₂))
      rw [hc]; exact h2
    have sec : ∀ N, IsNormalized (twist E N) → E.HasTwistSec N := by
      intro N h
      have := h.1
      change E.HasTwistSec (C.add N C.zero) at this
      rwa [h0] at this
    refine ⟨fun N₁ N₂ h1 h2 => ?_, fun N M h => ?_, fun N h => ?_⟩
    · have a := key N₁ N₂ h1 (sec N₂ h2)
      have b := key N₂ N₁ h2 (sec N₁ h1)
      refine ⟨le_antisymm a b, ?_⟩
      simp only [hartshorneInv, bundleDeg, twist, C.deg_add]; omega
    · refine ⟨C.add (C.neg M) N, ⟨?_, fun L hL => ?_⟩, ?_⟩
      · show E.HasTwistSec (C.add M (C.add (C.add (C.neg M) N) C.zero))
        rw [h0, hc]; exact sec N h
      · show ¬ E.HasTwistSec (C.add M (C.add (C.add (C.neg M) N) L))
        rw [C.add_assoc, hc]
        exact h.2 L hL
      · simp only [hartshorneInv, bundleDeg, twist, C.deg_add, C.deg_neg]; omega
    · refine ⟨?_, fun L hL => ?_⟩
      · simp only [hartshorneInv, bundleDeg, twist, C.deg_add, C.deg_neg]; omega
      · have := key N (C.neg L) h hL
        simp only [hartshorneInv, bundleDeg, twist, C.deg_add, C.deg_neg] at this ⊢; omega
  · intro C B f E₀ E_B hE hP
    have hB0 : E_B.HasTwistSec B.zero := by
      have := hP.2 C.zero hE.1; rwa [f.pull_zero] at this
    have hdet : B.deg E_B.det = (f.degMap : ℤ) * C.deg E₀.det := by rw [hP.1, f.deg_pull]
    refine ⟨hB0, fun M hM => ?_⟩
    have hMle : B.deg M ≤ 0 := by
      by_contra hlt
      apply hM.2 (B.neg M) (by rw [B.deg_neg]; omega)
      show E_B.HasTwistSec (B.add M (B.neg M))
      rw [B.add_neg]; exact hB0
    have hinv : hartshorneInv (twist E_B M) =
        (f.degMap : ℤ) * hartshorneInv E₀ + 2 * (-B.deg M) := by
      simp only [hartshorneInv, bundleDeg, twist, B.deg_add, hdet]; ring
    have hs : E_B.HasTwistSec M := by
      have := hM.1
      change E_B.HasTwistSec (B.add M B.zero) at this
      rwa [h0] at this
    rw [hinv]
    generalize (f.degMap : ℤ) * hartshorneInv E₀ = X
    refine ⟨hMle, rfl, by omega, ⟨-B.deg M, by ring⟩, ?_⟩
    constructor
    · intro heq
      have hM0 : B.deg M = 0 := by omega
      refine ⟨hB0, fun L hL hs' => ?_⟩
      apply hM.2 (B.add (B.neg M) L) (by rw [B.deg_add, B.deg_neg]; omega)
      show E_B.HasTwistSec (B.add M (B.add (B.neg M) L))
      rw [hc]; exact hs'
    · intro hN
      have : 0 ≤ B.deg M := by
        by_contra hlt
        exact hN.2 M (by omega) hs
      omega
  · refine ⟨fun C L₁ L₂ => ?_, fun C B f L₁ L₂ hle => ?_, fun B f e he => ?_⟩
    · rcases le_total (C.deg L₂) (C.deg L₁) with h | h
      · obtain ⟨g1, -, g3, -⟩ := gen C L₁ L₂ h
        refine ⟨C.neg L₁, g1, ?_⟩
        rw [g3, abs_of_nonneg (by omega)]
      · obtain ⟨-, g2, -, g4⟩ := gen C L₂ L₁ h
        refine ⟨C.neg L₂, g2, ?_⟩
        rw [g4, abs_of_nonpos (by omega)]; omega
    · dsimp only
      have hd : (0 : ℤ) ≤ (f.degMap : ℤ) := Int.natCast_nonneg _
      obtain ⟨g1, -, g3, -⟩ := gen C L₁ L₂ hle
      have hz : f.pull (C.add L₁ (C.neg L₁)) = B.zero := by rw [C.add_neg, f.pull_zero]
      refine ⟨g1, ⟨?_, fun L hs => ?_⟩, ⟨?_, fun L hL hs => ?_⟩, ?_⟩
      · show B.add (f.pull (C.add L₁ (C.neg L₁))) (f.pull (C.add L₂ (C.neg L₁))) =
          f.pull (C.add (C.add L₁ L₂) (C.add (C.neg L₁) (C.neg L₁)))
        rw [← f.pull_add]
        congr 1
        rw [C.add_neg, C.zero_add, C.add_comm L₁ L₂, C.add_assoc, hc]
      · change C.HasSec (C.add L₁ (C.add (C.neg L₁) L)) ∨
          C.HasSec (C.add L₂ (C.add (C.neg L₁) L)) at hs
        show B.HasSec (B.add (f.pull (C.add L₁ (C.neg L₁))) (f.pull L)) ∨
          B.HasSec (B.add (f.pull (C.add L₂ (C.neg L₁))) (f.pull L))
        rw [← f.pull_add, ← f.pull_add, C.add_assoc, C.add_assoc]
        exact hs.imp (f.hasSec_pull _) (f.hasSec_pull _)
      · show B.HasSec (B.add (f.pull (C.add L₁ (C.neg L₁))) B.zero) ∨
          B.HasSec (B.add (f.pull (C.add L₂ (C.neg L₁))) B.zero)
        left; rw [hz, h0]; exact B.hasSec_zero
      · change B.HasSec (B.add (f.pull (C.add L₁ (C.neg L₁))) L) ∨
          B.HasSec (B.add (f.pull (C.add L₂ (C.neg L₁))) L) at hs
        rcases hs with hs | hs
        · rw [hz, B.zero_add] at hs
          have := B.deg_nonneg_of_hasSec _ hs; omega
        · have := B.deg_nonneg_of_hasSec _ hs
          rw [B.deg_add, f.deg_pull, C.deg_add, C.deg_neg] at this
          have hm := Int.mul_le_mul_of_nonneg_left
            (show C.deg L₂ + -C.deg L₁ ≤ 0 by omega) hd
          rw [Int.mul_zero] at hm
          generalize (f.degMap : ℤ) * (C.deg L₂ + -C.deg L₁) = X at *
          omega
      · rw [g3]
        simp only [hartshorneInv, bundleDeg, decompBundle, B.deg_add, f.deg_pull,
          C.deg_add, C.deg_neg]
        ring
    · dsimp only
      have hd : (0 : ℤ) ≤ (f.degMap : ℤ) := Int.natCast_nonneg _
      have hz : f.pull (projLineO 0) = B.zero := f.pull_zero
      have hde : B.deg (f.pull (projLineO (-e))) = (f.degMap : ℤ) * (-e) := f.deg_pull _
      have hinv : hartshorneInv (decompBundle (f.pull (projLineO 0)) (f.pull (projLineO (-e))))
          = (f.degMap : ℤ) * e := by
        simp only [hartshorneInv, bundleDeg, decompBundle, B.deg_add, hde, hz, B.deg_zero]
        ring
      refine ⟨⟨?_, fun (L : ℤ) hL hs => ?_⟩, ?_, ⟨?_, fun L hs => ?_⟩, ⟨?_, fun L hL hs => ?_⟩,
        hinv, fun h2 => ?_⟩
      · left; show (0 : ℤ) ≤ 0 + 0; decide
      · change (0 : ℤ) ≤ 0 + L ∨ (0 : ℤ) ≤ -e + L at hs
        change L < 0 at hL
        omega
      · show -((0 : ℤ) + -e) = e; omega
      · exact (f.pull_add _ _).symm
      · change projLinePic.HasSec (projLinePic.add (projLineO 0) L) ∨
          projLinePic.HasSec (projLinePic.add (projLineO (-e)) L) at hs
        show B.HasSec (B.add (f.pull (projLineO 0)) (f.pull L)) ∨
          B.HasSec (B.add (f.pull (projLineO (-e))) (f.pull L))
        rw [← f.pull_add, ← f.pull_add]
        exact hs.imp (f.hasSec_pull _) (f.hasSec_pull _)
      · show B.HasSec (B.add (f.pull (projLineO 0)) B.zero) ∨
          B.HasSec (B.add (f.pull (projLineO (-e))) B.zero)
        left; rw [hz, h0]; exact B.hasSec_zero
      · change B.HasSec (B.add (f.pull (projLineO 0)) L) ∨
          B.HasSec (B.add (f.pull (projLineO (-e))) L) at hs
        rcases hs with hs | hs
        · rw [hz, B.zero_add] at hs
          have := B.deg_nonneg_of_hasSec _ hs; omega
        · have := B.deg_nonneg_of_hasSec _ hs
          rw [B.deg_add, hde] at this
          have hm := Int.mul_le_mul_of_nonneg_left (show -e ≤ 0 by omega) hd
          rw [Int.mul_zero] at hm
          generalize (f.degMap : ℤ) * (-e) = X at *
          omega
      · rw [hinv, h2]; rfl
  · refine ⟨fun e d k D₁ D₂ => ?_, ?_⟩
    · simp only [numInter, numPull]
      refine ⟨by ring, by ring, by ring, by ring⟩
    · refine ⟨projLinePic, projLinePic,
        ⟨2, by decide, fun (n : ℤ) => projLineO (2 * n), ?_, ?_, ?_, ?_, ?_⟩,
        ⟨projLineO 1, fun L => projLinePic.HasSec L⟩,
        ⟨projLineO 2, fun L => projLinePic.HasSec (projLinePic.add L (projLineO 1))⟩,
        projLineO (-1), rfl, ⟨?_, fun (L : ℤ) hL hs => ?_⟩, rfl,
        ⟨rfl, fun (L : ℤ) hs => ?_⟩, ?_, ⟨?_, fun (L : ℤ) hL hs => ?_⟩, ?_, ?_⟩
      · show (2 : ℤ) * 0 = 0; decide
      · exact fun (a b : ℤ) => by show (2 : ℤ) * (a + b) = 2 * a + 2 * b; ring
      · exact fun (a : ℤ) => by show (2 : ℤ) * (-a) = -(2 * a); ring
      · exact fun (a : ℤ) => by show (2 : ℤ) * a = ((2 : ℕ) : ℤ) * a; rfl
      · exact fun (a : ℤ) h => by
          change (0 : ℤ) ≤ a at h; show (0 : ℤ) ≤ 2 * a; omega
      · show (0 : ℤ) ≤ 0; decide
      · change L < 0 at hL; change (0 : ℤ) ≤ L at hs; omega
      · change (0 : ℤ) ≤ L at hs; show (0 : ℤ) ≤ 2 * L + 1; omega
      · intro h
        exact h.2 (projLineO (-1)) (by decide) (by show (0 : ℤ) ≤ -1 + 1; decide)
      · show (0 : ℤ) ≤ (-1 + 0) + 1; decide
      · change L < 0 at hL; change (0 : ℤ) ≤ (-1 + L) + 1 at hs; omega
      · decide
      · decide
