import OMAStatements.S_mo_106381

open OMA.S_mo_106381

theorem OMA.solution : type_of% @OMA.S_mo_106381.main := by
  intro M _ _ wedge hw
  constructor
  · rintro ⟨f, hf, hz⟩
    have key : ∀ z : M, z ≠ 0 → ∃ n, f n * z ≠ 0 := by
      intro z hz0
      by_contra h
      push_neg at h
      exact hz0 (by simpa using (hz z).1 ((hw f z).2 h))
    have equiv : ∀ a, Atom a → ∀ n, f n * a ≠ 0 → BLe a (f n) ∧ BLe (f n) a := by
      intro a ha n hn
      have h1 : BLe (f n * a) (f n) := fun z hz => by rw [mul_right_comm, hz, zero_mul]
      have h2 : BLe (f n * a) a := fun z hz => by rw [mul_assoc, hz, mul_zero]
      have ha' := ha.2 _ hn h2
      have hf' := (hf n).2 _ hn h1
      exact And.intro (fun z hz => ha' z (h1 z hz)) (fun z hz => hf' z (h2 z hz))
    refine ⟨⟨f, hf, fun a ha => ?_⟩, fun x hx => ?_, fun a ha haa => ?_⟩
    · obtain ⟨n, hn⟩ := key a ha.1
      exact ⟨n, equiv a ha n hn⟩
    · obtain ⟨n, hn⟩ := key x hx
      have h1 : BLe (f n * x) (f n) := fun z hz => by rw [mul_right_comm, hz, zero_mul]
      refine ⟨f n * x, And.intro hn (fun y hy hyle => ?_), fun z hz => by rw [mul_assoc, hz, mul_zero]⟩
      have h3 := (hf n).2 y hy (fun z hz => hyle z (h1 z hz))
      exact fun z hz => h1 z (h3 z hz)
    · obtain ⟨n, hn⟩ := key a ha.1
      exact hn ((equiv a ha n hn).2 a haa)
  · rintro ⟨⟨f, hf, hcov⟩, hbelow, hsq⟩
    refine ⟨f, hf, fun z => ?_⟩
    rw [hw, one_mul]
    constructor
    · intro h
      by_contra hz0
      obtain ⟨a, ha, haz⟩ := hbelow z hz0
      obtain ⟨n, h1, _⟩ := hcov a ha
      apply hsq a ha
      apply h1 a
      rw [mul_comm]
      exact haz (f n) (by rw [mul_comm]; exact h n)
    · rintro rfl n
      exact mul_zero _
