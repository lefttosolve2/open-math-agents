-- Upstream: statements/mo-224887.lean (declaration OMA.S_mo_224887.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_224887
import Mathlib

open OMA.S_mo_224887

theorem OMA.solution : type_of% @OMA.S_mo_224887.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ a b c h2 hΔ
    refine ⟨fun p => ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp only [invAct, Prod.mk.injEq]
      constructor <;> ring
    · simp only [projEq1, invAct]
      ring
    · rintro ⟨⟨p1, p2⟩, hp, hrel⟩
      simp only [projEq1, invAct] at hrel hp
      by_cases h1 : p1 = 0
      · subst h1
        have hp2 : p2 ≠ 0 := by simpa using hp
        have hb : b = 0 := by
          have : b * (p2 * p2) = 0 := by linear_combination hrel
          rcases mul_eq_zero.mp this with h | h
          · exact h
          · exact absurd (mul_self_eq_zero.mp h) hp2
        exact ⟨a, by rw [hb]; ring⟩
      · refine ⟨(a * p1 + b * p2) / p1, ?_⟩
        rw [div_mul_div_comm, div_eq_iff (mul_ne_zero h1 h1)]
        linear_combination b * hrel
    · rintro ⟨s, hs⟩
      by_cases hc : c = 0
      · by_cases has : a + s = 0
        · refine ⟨(b, s - a), Or.inr ?_, ?_⟩
          · intro hsa
            have ha : a = 0 := by
              have : (2 : k) * a = 0 := by linear_combination has - hsa
              exact (mul_eq_zero.mp this).resolve_left h2
            apply hΔ
            rw [hc, ha]
            ring
          · simp only [projEq1, invAct]
            linear_combination b * hs
        · refine ⟨(a + s, c), Or.inl has, ?_⟩
          simp only [projEq1, invAct]
          linear_combination (-c) * hs
      · refine ⟨(a + s, c), Or.inr hc, ?_⟩
        simp only [projEq1, invAct]
        linear_combination (-c) * hs
  · intro k _ a b c h2 hs
    dsimp only
    have hb : b ≠ 0 := by
      intro hb
      exact hs a (by rw [hb]; ring)
    have hc : c ≠ 0 := by
      intro hc
      exact hs a (by rw [hc]; ring)
    have hΔ0 : a * a + b * c ≠ 0 := by
      intro h
      exact hs 0 (by rw [h]; ring)
    have hN : ∀ u1 u2 : k, (u1 ≠ 0 ∨ u2 ≠ 0) → u1 * u1 - (a * a + b * c) * (u2 * u2) ≠ 0 := by
      intro u1 u2 hu hN
      by_cases h2' : u2 = 0
      · subst h2'
        rcases hu with hu | hu
        · exact hu (by simpa using hN)
        · exact hu rfl
      · apply hs (u1 / u2)
        rw [div_mul_div_comm, div_eq_iff (mul_ne_zero h2' h2')]
        linear_combination hN
    refine ⟨⟨hb, hc, hΔ0⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y z
      simp only [quadMul, Prod.mk.injEq]
      constructor <;> ring
    · intro x y
      simp only [quadMul, Prod.mk.injEq]
      constructor <;> ring
    · intro x
      ext <;> simp [quadMul]
    · intro x y z
      simp only [quadMul, quadAdd, Prod.mk.injEq]
      constructor <;> ring
    · intro z hz
      have hn := hN z.1 z.2 hz
      refine ⟨(z.1 / (z.1 * z.1 - (a * a + b * c) * (z.2 * z.2)),
        -z.2 / (z.1 * z.1 - (a * a + b * c) * (z.2 * z.2))), ?_⟩
      simp only [quadMul, Prod.mk.injEq]
      constructor
      · have e1 : z.1 * (z.1 / (z.1 * z.1 - (a * a + b * c) * (z.2 * z.2))) +
            (a * a + b * c) * (z.2 * (-z.2 / (z.1 * z.1 - (a * a + b * c) * (z.2 * z.2)))) =
            (z.1 * z.1 - (a * a + b * c) * (z.2 * z.2)) / (z.1 * z.1 - (a * a + b * c) * (z.2 * z.2)) := by
          ring
        rw [e1, div_self hn]
      · ring
    · simp only [quadProjEq, quadInvAct, quadAdd, quadMul, Prod.mk.injEq]
      constructor <;> ring
    · simp only [quadProjEq, quadInvAct, quadAdd, quadMul, Prod.mk.injEq]
      constructor <;> ring
    · intro h
      simp only [quadProjEq, quadMul, Prod.mk.injEq] at h
      apply hc
      have : (2 : k) * c = 0 := by linear_combination h.2
      exact (mul_eq_zero.mp this).resolve_left h2
    · rintro ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩ _ hP
      simp only [quadProjEq, quadInvAct, quadAdd, quadMul, Prod.mk.injEq] at hP ⊢
      have hA : (x1 * c - (a * y1 + (a * a + b * c) * y2)) * (x1 * c - (a * y1 - (a * a + b * c) * y2))
          + (a * a + b * c) * ((x2 * c - (a * y2 + y1)) * (x2 * c - (a * y2 - y1))) = 0 := by
        first
        | linear_combination (-c) * hP.1
        | linear_combination c * hP.1
      have hB : (x1 * c - (a * y1 + (a * a + b * c) * y2)) * (x2 * c - (a * y2 - y1))
          + (x2 * c - (a * y2 + y1)) * (x1 * c - (a * y1 - (a * a + b * c) * y2)) = 0 := by
        first
        | linear_combination (-c) * hP.2
        | linear_combination c * hP.2
      by_cases hu : x1 * c - (a * y1 + (a * a + b * c) * y2) = 0 ∧ x2 * c - (a * y2 + y1) = 0
      · left
        constructor
        · linear_combination hu.1
        · linear_combination hu.2
      · right
        have hn := hN _ _ (not_and_or.mp hu)
        have hv1 : x1 * c - (a * y1 - (a * a + b * c) * y2) = 0 := by
          have : ((x1 * c - (a * y1 + (a * a + b * c) * y2)) * (x1 * c - (a * y1 + (a * a + b * c) * y2))
              - (a * a + b * c) * ((x2 * c - (a * y2 + y1)) * (x2 * c - (a * y2 + y1))))
              * (x1 * c - (a * y1 - (a * a + b * c) * y2)) = 0 := by
            linear_combination (x1 * c - (a * y1 + (a * a + b * c) * y2)) * hA
              - (a * a + b * c) * (x2 * c - (a * y2 + y1)) * hB
          exact (mul_eq_zero.mp this).resolve_left hn
        have hv2 : x2 * c - (a * y2 - y1) = 0 := by
          have : ((x1 * c - (a * y1 + (a * a + b * c) * y2)) * (x1 * c - (a * y1 + (a * a + b * c) * y2))
              - (a * a + b * c) * ((x2 * c - (a * y2 + y1)) * (x2 * c - (a * y2 + y1))))
              * (x2 * c - (a * y2 - y1)) = 0 := by
            linear_combination (x1 * c - (a * y1 + (a * a + b * c) * y2)) * hB
              - (x2 * c - (a * y2 + y1)) * hA
          exact (mul_eq_zero.mp this).resolve_left hn
        constructor
        · linear_combination hv1
        · linear_combination hv2
    · refine ⟨by simp [quadConj], fun x y => ?_, fun x y => ?_, fun x => by simp [quadConj],
        fun P => ?_, by simp [quadConj], by simp [quadConj]⟩
      · ext <;> simp [quadConj, quadAdd] <;> ring
      · ext <;> simp [quadConj, quadMul] <;> ring
      · obtain ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩ := P
        simp only [quadConj, quadInvAct, quadAdd, quadMul, Prod.mk.injEq]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring
  · refine ⟨⟨ZMod 3, inferInstance, by decide, by decide⟩, ?_⟩
    intro k _ h3 hall
    have h2 : (2 : k) ≠ 0 := by
      intro h
      exact one_ne_zero (by linear_combination h3 - h : (1 : k) = 0)
    refine ⟨h2, fun s hs => ?_, ?_⟩
    · rcases hall s with h | h | h <;> rw [h] at hs
      · exact one_ne_zero (by linear_combination hs : (1 : k) = 0)
      · exact h2 (by linear_combination hs)
      · exact h2 (by linear_combination hs)
    · rintro ⟨lt, hirr, htr, hadd, h01 | h10⟩
      · have a1 := hadd 0 1 1 h01
        have a2 := hadd (0 + 1) (1 + 1) 1 a1
        rw [zero_add] at a1 a2
        rw [h3] at a2
        exact hirr 0 (htr _ _ _ (htr _ _ _ h01 a1) a2)
      · have b1 := hadd 1 0 1 h10
        have b2 := hadd (1 + 1) (0 + 1) 1 b1
        rw [zero_add] at b1 b2
        rw [h3] at b2
        exact hirr 0 (htr _ _ _ (htr _ _ _ b2 b1) h10)
  · refine ⟨?_, ?_⟩
    · intro k _ h2 hs u v h
      simp only [quadMul, Prod.mk.injEq] at h
      obtain ⟨h1, h2'⟩ := h
      have huv : u * v = 0 := by
        have : (2 : k) * (u * v) = 0 := by linear_combination h2'
        exact (mul_eq_zero.mp this).resolve_left h2
      rcases mul_eq_zero.mp huv with hu | hv
      · rw [hu] at h1
        exact (hs (2 * v)).2.2 (by linear_combination 2 * h1)
      · rw [hv] at h1
        exact (hs u).2.1 (by linear_combination h1)
    · have key : ∀ (r : ℕ) (_ : Fact r.Prime) (m : ℤ), padicValInt r m = 1 →
          ∀ p q : ℤ, q ≠ 0 → p * p ≠ m * (q * q) := by
        intro r hr m hm p q hq h
        have := hr
        have hm0 : m ≠ 0 := by
          intro h0
          rw [h0] at hm
          simp at hm
        have hp : p ≠ 0 := by
          intro hp0
          rw [hp0] at h
          simp [hm0, hq] at h
        have := congrArg (padicValInt r) h
        rw [padicValInt.mul hp hp, padicValInt.mul hm0 (mul_ne_zero hq hq),
          padicValInt.mul hq hq, hm] at this
        omega
      have h2v : padicValInt 2 (2 : ℤ) = 1 := by
        show padicValNat 2 2 = 1
        exact padicValNat.self (by norm_num)
      have h3v : padicValInt 3 (3 : ℤ) = 1 := by
        show padicValNat 3 3 = 1
        exact padicValNat.self (by norm_num)
      have h6v : padicValInt 2 (6 : ℤ) = 1 := by
        show padicValNat 2 (2 * 3) = 1
        rw [padicValNat.mul (by norm_num) (by norm_num), padicValNat.self (by norm_num),
          padicValNat.eq_zero_of_not_dvd (by norm_num)]
      intro p q hq
      exact ⟨key 2 ⟨Nat.prime_two⟩ 2 h2v p q hq, key 3 ⟨Nat.prime_three⟩ 3 h3v p q hq,
        key 2 ⟨Nat.prime_two⟩ 6 h6v p q hq⟩
