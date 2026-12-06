import OMAStatements.S_mo_414360
import Mathlib

/-!
# Rings with trivial unit group have characteristic 2 and trivial Jacobson radical (MathOverflow 414360)

1. `-1 : Rˣ` equals `1`, so `(2 : R) = 1 + 1 = 0`; with `Nontrivial R` this gives `CharP R 2`.
2. Any `x ∈ Ideal.jacobson (⊥ : Ideal R)` satisfies `IsUnit (1 - x)`, hence `1 - x = 1`, so `x = 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_414360.main := by
  intro R _ _ hunit
  have hneg1 : (-1 : R) = 1 := by
    have hu : (-1 : Rˣ) = 1 := hunit (-1)
    exact congrArg Units.val hu
  have htwo : (2 : R) = 0 := by
    calc (2 : R) = 1 + 1 := one_add_one_eq_two.symm
      _ = 1 + (-1 : R) := by rw [hneg1]
      _ = 0 := add_neg_cancel 1
  refine ⟨?_, ?_⟩
  · refine ⟨fun n => ?_⟩
    constructor
    · intro hn
      have hmod : (n : R) = ((n % 2 : ℕ) : R) := by
        have hdiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
        conv_lhs => rw [hdiv]
        push_cast
        rw [htwo, zero_mul, zero_add]
      rw [hmod] at hn
      rcases Nat.mod_lt n (by norm_num : 0 < 2) with hlt
      interval_cases h : n % 2
      · exact Nat.dvd_of_mod_eq_zero h
      · simp at hn
    · rintro ⟨k, rfl⟩
      push_cast
      rw [htwo, zero_mul]
  · rw [eq_bot_iff]
    intro x hx
    have hxM : ∀ M : Ideal R, M.IsMaximal → x ∈ M := by
      intro M hM
      exact (show Ideal.jacobson (⊥ : Ideal R) ≤ M from sInf_le ⟨bot_le, hM⟩) hx
    have hleft_inv : ∀ a : R, (∀ M : Ideal R, M.IsMaximal → 1 - a ∈ M) → ∃ y : R, y * a = 1 := by
      intro a ha
      by_cases htop : Ideal.span ({a} : Set R) = ⊤
      · have h1 : (1 : R) ∈ Ideal.span ({a} : Set R) := htop.symm ▸ Submodule.mem_top
        rw [Submodule.mem_span_singleton] at h1
        obtain ⟨y, hy⟩ := h1
        exact ⟨y, by simpa [smul_eq_mul] using hy⟩
      · obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span ({a} : Set R)) htop
        have haM : a ∈ M := hle (Ideal.subset_span rfl)
        have h1aM : 1 - a ∈ M := ha M hM
        have h1M : (1 : R) ∈ M := by
          have := M.add_mem h1aM haM
          simpa using this
        exact False.elim (hM.ne_top ((Ideal.eq_top_iff_one M).mpr h1M))
    obtain ⟨y, hy⟩ := hleft_inv (1 + x) fun M hM => by
      have : 1 - (1 + x) = -x := by noncomm_ring
      rw [this]
      exact M.neg_mem (hxM M hM)
    obtain ⟨z, hz⟩ := hleft_inv y fun M hM => by
      have h1y : 1 - y = y * x := by
        calc 1 - y = y * (1 + x) - y := by rw [hy]
          _ = y * x := by noncomm_ring
      rw [h1y]
      exact M.mul_mem_left y (hxM M hM)
    have hzy : z = 1 + x := by
      calc z = z * (y * (1 + x)) := by rw [hy, mul_one]
        _ = (z * y) * (1 + x) := (mul_assoc _ _ _).symm
        _ = 1 + x := by rw [hz, one_mul]
    have hxy : (1 + x) * y = 1 := hzy ▸ hz
    let u : Rˣ := ⟨1 + x, y, hxy, hy⟩
    have hu1 : u = 1 := hunit u
    have hval : 1 + x = 1 := congrArg Units.val hu1
    have hx0 : x = 0 := by
      calc x = (1 + x) - 1 := by noncomm_ring
        _ = 1 - 1 := by rw [hval]
        _ = 0 := sub_self 1
    exact Ideal.mem_bot.mpr hx0
