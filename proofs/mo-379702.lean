import OMAStatements.S_mo_379702

open OMA.S_mo_379702
open NumberField
open scoped nonZeroDivisors

lemma oma379702_cyclic {G : Type} [CommGroup G] [Finite G] :
    IsCyclic G ↔
      ∀ p : ℕ, p.Prime → p ∣ Nat.card G → ∃ x : G, x ^ (Nat.card G / p) ≠ 1 := by
  classical
  rw [isCyclic_iff_exists_orderOf_eq_natCard]
  constructor
  · rintro ⟨x, hx⟩ p hp _
    refine ⟨x, ?_⟩
    intro he
    have hd := orderOf_dvd_iff_pow_eq_one.mpr he
    rw [hx] at hd
    have hpos : 0 < Nat.card G := Nat.card_pos
    have hlt := Nat.div_lt_self hpos hp.one_lt
    rcases Nat.eq_zero_or_pos (Nat.card G / p) with hz | hz
    · have hp' : p ≤ Nat.card G := Nat.le_of_dvd hpos ‹p ∣ Nat.card G›
      exact (Nat.ne_of_gt (Nat.div_pos hp' hp.pos)) hz
    · exact (not_le_of_gt hlt) (Nat.le_of_dvd hz hd)
  · intro h
    have he : Monoid.ExponentExists G := by
      unfold Monoid.ExponentExists
      exact ⟨Nat.card G, Nat.card_pos, fun _ => pow_card_eq_one'⟩
    obtain ⟨x, hx⟩ := Monoid.exists_orderOf_eq_exponent he
    refine ⟨x, ?_⟩
    obtain ⟨m, hm⟩ := orderOf_dvd_iff_pow_eq_one.mpr
      (pow_card_eq_one' (x := x))
    by_contra hne
    have hm1 : m ≠ 1 := by
      intro heq
      apply hne
      simpa [heq] using hm.symm
    obtain ⟨p, hp, k, hk⟩ := Nat.exists_prime_and_dvd hm1
    have hcard : Nat.card G = p * (orderOf x * k) := by
      rw [hm, hk]
      ac_rfl
    obtain ⟨y, hy⟩ := h p hp ⟨_, hcard⟩
    apply hy
    rw [hcard, Nat.mul_div_cancel_left _ hp.pos, hx, pow_mul,
      Monoid.pow_exponent_eq_one, one_pow]

lemma oma379702_principal {K : Type} [Field K] [NumberField K]
    (I : (Ideal (𝓞 K))⁰) (m : ℕ) :
    ClassGroup.mk0 I ^ m = 1 ↔ Submodule.IsPrincipal ((I : Ideal (𝓞 K)) ^ m) := by
  rw [← map_pow]
  exact ClassGroup.mk0_eq_one_iff (I ^ m).property

theorem OMA.solution : type_of% @OMA.S_mo_379702.main := by
  intro n hn
  let K := CyclotomicField n ℚ
  change IsCyclic (ClassGroup (𝓞 K)) ↔ _
  rw [oma379702_cyclic]
  have hc : classNumber K = Nat.card (ClassGroup (𝓞 K)) := by
    first | rfl | simp [classNumber, Nat.card_eq_fintype_card]
  change (∀ p : ℕ, p.Prime → p ∣ Nat.card (ClassGroup (𝓞 K)) →
    ∃ x : ClassGroup (𝓞 K), x ^ (Nat.card (ClassGroup (𝓞 K)) / p) ≠ 1) ↔
    (∀ p : ℕ, p.Prime → p ∣ classNumber K →
      ∃ I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ bound K ∧
        ¬ Submodule.IsPrincipal ((I : Ideal (𝓞 K)) ^ (classNumber K / p)))
  rw [hc]
  constructor
  · intro h p hp hd
    obtain ⟨x, hx⟩ := h p hp hd
    obtain ⟨I, hI, hnorm⟩ := exists_ideal_in_class_of_norm_le x
    refine ⟨I, hnorm, fun hpr => hx ?_⟩
    rw [← hI]
    exact (oma379702_principal I _).mpr hpr
  · intro h p hp hd
    obtain ⟨I, _, hpr⟩ := h p hp hd
    exact ⟨ClassGroup.mk0 I, fun he => hpr ((oma379702_principal I _).mp he)⟩
