import OMAStatements.S_arxiv_2607_19172
import Mathlib

-- Credit: @Oceanswave

namespace OMA.Sub6B56_Arxiv260719172

open OMA.S_arxiv_2607_19172

private theorem main_proof : type_of% @OMA.S_arxiv_2607_19172.main := by
  intro F S _ _ _ h A
  dsimp only
  set L := leftMul h
  have hleft : (∀ b, A.comp (L b) ∈ Set.range L) ↔
      ∃ a, A = L a ∧ ∀ b c, a * (b * c) = (a * b) * c := by
    constructor
    · intro hl
      rcases hl 1 with ⟨a, ha⟩
      have hA : A = L a := by
        ext x
        have hx := congrArg (fun f => f x) ha
        change a * x = A (1 * x) at hx
        rw [one_mul] at hx
        exact hx.symm
      refine ⟨a, hA, fun b c => ?_⟩
      rcases hl b with ⟨d, hd⟩
      have h1 := congrArg (fun f => f 1) hd
      change d * 1 = A (b * 1) at h1
      rw [hA] at h1
      change d * 1 = a * (b * 1) at h1
      rw [mul_one, mul_one] at h1
      have hc := congrArg (fun f => f c) hd
      change d * c = A (b * c) at hc
      rw [hA] at hc
      change d * c = a * (b * c) at hc
      rw [h1] at hc
      exact hc.symm
    · rintro ⟨a, rfl, hassoc⟩ b
      refine ⟨a * b, ?_⟩
      ext c
      exact (hassoc b c).symm
  have hmid : (∀ b, (L b).comp A ∈ Set.range L) ↔
      ∃ a, A = L a ∧ ∀ b c, b * (a * c) = (b * a) * c := by
    constructor
    · intro hm
      rcases hm 1 with ⟨a, ha⟩
      have hA : A = L a := by
        ext x
        have hx := congrArg (fun f => f x) ha
        change a * x = 1 * A x at hx
        rw [one_mul] at hx
        exact hx.symm
      refine ⟨a, hA, fun b c => ?_⟩
      rcases hm b with ⟨d, hd⟩
      have h1 := congrArg (fun f => f 1) hd
      change d * 1 = b * A 1 at h1
      rw [hA] at h1
      change d * 1 = b * (a * 1) at h1
      rw [mul_one, mul_one] at h1
      have hc := congrArg (fun f => f c) hd
      change d * c = b * A c at hc
      rw [hA] at hc
      change d * c = b * (a * c) at hc
      rw [h1] at hc
      exact hc.symm
    · rintro ⟨a, rfl, hassoc⟩ b
      refine ⟨b * a, ?_⟩
      ext c
      exact (hassoc b c).symm
  have hright : (∀ b, A.comp (L b) = (L b).comp A) ↔
      ∃ a, (∀ b, A b = b * a) ∧ ∀ b c, b * (c * a) = (b * c) * a := by
    constructor
    · intro hr
      have hA : ∀ b, A b = b * A 1 := fun b => by
        have h1 := congrArg (fun f => f 1) (hr b)
        change A (b * 1) = b * A 1 at h1
        rwa [mul_one] at h1
      refine ⟨A 1, hA, fun b c => ?_⟩
      have hc := congrArg (fun f => f c) (hr b)
      change A (b * c) = b * A c at hc
      rw [hA (b * c), hA c] at hc
      exact hc.symm
    · rintro ⟨a, hA, hassoc⟩ b
      ext c
      change A (b * c) = b * A c
      rw [hA (b * c), hA c, hassoc]
  refine ⟨hleft, hmid, hright, ?_⟩
  constructor
  · rintro ⟨hl, hr⟩
    rcases hleft.mp hl with ⟨a, hA, hlassoc⟩
    rcases hright.mp hr with ⟨a', hA', hrassoc⟩
    have haa' : a = a' := by
      have h1 := hA' 1
      rw [hA] at h1
      change a * 1 = 1 * a' at h1
      rwa [mul_one, one_mul] at h1
    rw [← haa'] at hA' hrassoc
    have hcomm : ∀ b, a * b = b * a := fun b => by
      have hb := hA' b
      rw [hA] at hb
      exact hb
    refine ⟨a, hA, hcomm, hlassoc, fun b c => ?_, hrassoc⟩
    calc b * (a * c) = b * (c * a) := by rw [hcomm c]
      _ = (b * c) * a := hrassoc b c
      _ = a * (b * c) := (hcomm (b * c)).symm
      _ = (a * b) * c := hlassoc b c
      _ = (b * a) * c := by rw [hcomm b]
  · rintro ⟨a, hA, hcomm, hlassoc, _, hrassoc⟩
    exact ⟨hleft.mpr ⟨a, hA, hlassoc⟩,
      hright.mpr ⟨a, fun b => by rw [hA]; exact hcomm b, hrassoc⟩⟩

end OMA.Sub6B56_Arxiv260719172

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_19172.main :=
  OMA.Sub6B56_Arxiv260719172.main_proof
