import OMAStatements.S_mo_347262
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_347262.main := by
  intro M
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, c⟩
    constructor
    · rintro ⟨hbal, hne, hatom⟩
      have hbal' : a + b = M * c := hbal
      have hc0 : c ≠ 0 := by
        intro hc
        subst hc
        apply hne
        rw [Nat.mul_zero] at hbal'
        have h1 : a = 0 := by omega
        have h2 : b = 0 := by omega
        subst h1
        subst h2
        rfl
      have hc2 : c < 2 := by
        by_contra hc
        obtain ⟨k, rfl⟩ : ∃ k, c = k + 2 := ⟨c - 2, by omega⟩
        have hk : M * (k + 2) = M * k + 2 * M := by ring
        have hk1 : M * (k + 1) = M * k + M := by ring
        rcases le_total a M with h | h
        · have hu : OMA.S_mo_347262.Balanced M (a, M - a, 1) := by
            show a + (M - a) = M * 1
            omega
          have hv : OMA.S_mo_347262.Balanced M (0, b - (M - a), k + 1) := by
            show 0 + (b - (M - a)) = M * (k + 1)
            omega
          have hsum : ((a, M - a, 1) : OMA.S_mo_347262.Triple) + (0, b - (M - a), k + 1)
              = (a, b, k + 2) := by
            simp only [Prod.mk_add_mk, Prod.mk.injEq]
            refine ⟨by omega, by omega, by omega⟩
          rcases hatom _ _ hu hv hsum with h0 | h0
          · have := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) h0
            simp at this
          · have := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) h0
            simp at this
        · have hu : OMA.S_mo_347262.Balanced M (M, 0, 1) := by
            show M + 0 = M * 1
            omega
          have hv : OMA.S_mo_347262.Balanced M (a - M, b, k + 1) := by
            show (a - M) + b = M * (k + 1)
            omega
          have hsum : ((M, 0, 1) : OMA.S_mo_347262.Triple) + (a - M, b, k + 1)
              = (a, b, k + 2) := by
            simp only [Prod.mk_add_mk, Prod.mk.injEq]
            refine ⟨by omega, by omega, by omega⟩
          rcases hatom _ _ hu hv hsum with h0 | h0
          · have := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) h0
            simp at this
          · have := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) h0
            simp at this
      obtain rfl : c = 1 := by omega
      rw [Nat.mul_one] at hbal'
      unfold OMA.S_mo_347262.generators
      refine Finset.mem_image.2 ⟨a, Finset.mem_range.2 (by omega), ?_⟩
      have hb : M - a = b := by omega
      rw [hb]
    · intro hx
      unfold OMA.S_mo_347262.generators at hx
      obtain ⟨i, hi, hx⟩ := Finset.mem_image.1 hx
      have hi' : i < M + 1 := Finset.mem_range.1 hi
      simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      refine ⟨?_, ?_, ?_⟩
      · show i + (M - i) = M * 1
        omega
      · intro h0
        have := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) h0
        simp at this
      · rintro ⟨u1, u2, u3⟩ ⟨v1, v2, v3⟩ hu hv huv
        have hu' : u1 + u2 = M * u3 := hu
        have hv' : v1 + v2 = M * v3 := hv
        simp only [Prod.mk_add_mk, Prod.mk.injEq] at huv
        obtain ⟨h1, h2, h3⟩ := huv
        rcases Nat.eq_zero_or_pos u3 with h | h
        · subst h
          rw [Nat.mul_zero] at hu'
          left
          have e1 : u1 = 0 := by omega
          have e2 : u2 = 0 := by omega
          subst e1
          subst e2
          rfl
        · have h' : v3 = 0 := by omega
          subst h'
          rw [Nat.mul_zero] at hv'
          right
          have e1 : v1 = 0 := by omega
          have e2 : v2 = 0 := by omega
          subst e1
          subst e2
          rfl
  · unfold OMA.S_mo_347262.generators
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro i j h
    simp only [Prod.mk.injEq] at h
    exact h.1
