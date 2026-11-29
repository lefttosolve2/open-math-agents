import OMAStatements.S_mo_212760

namespace OMA.P_mo_212760

open OMA.S_mo_212760 Finset

/-- Möbius inversion on the Boolean lattice, mod 2. -/
theorem mobius {n : ℕ} (a : Cube n → ZMod 2) (I : Cube n) :
    ∑ x ∈ I.powerset, ∑ J ∈ x.powerset, a J = a I := by
  rw [Finset.sum_comm' (t' := I.powerset) (s' := fun J => I.powerset.filter (J ⊆ ·))
    (fun x J => by
      simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun h => ⟨⟨h.1, h.2⟩, h.2.trans h.1⟩, fun h => ⟨h.1.1, h.1.2⟩⟩)]
  have h2 : ∀ J ∈ I.powerset, ∑ x ∈ I.powerset.filter (J ⊆ ·), a J =
      (2 : ZMod 2) ^ (I.card - J.card) * a J := by
    intro J hJ
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.Icc_eq_filter_powerset,
      Finset.card_Icc_finset (Finset.mem_powerset.1 hJ)]
    push_cast; ring
  rw [Finset.sum_congr rfl h2, Finset.sum_eq_single I]
  · simp
  · intro J hJ hne
    have hlt : J.card < I.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.mem_powerset.1 hJ, hne⟩)
    obtain ⟨k, hk⟩ : ∃ k, I.card - J.card = k + 1 := ⟨I.card - J.card - 1, by omega⟩
    rw [hk, pow_succ]
    have : (2 : ZMod 2) = 0 := rfl
    rw [this, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_powerset_self I) h

theorem fiber_sum {n m : ℕ} (p : Cube n → Cube m) (s : Cube m → ZMod 2) (I : Cube n) :
    ∑ y : Cube m, fiberParity p I y * s y = ∑ x ∈ I.powerset, s (p x) := by
  unfold fiberParity
  rw [← Finset.sum_fiberwise I.powerset p (fun x => s (p x))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.cast_card, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [(Finset.mem_filter.1 hx).2, one_mul]

end OMA.P_mo_212760

open OMA.S_mo_212760 OMA.P_mo_212760 in
theorem OMA.solution : type_of% @OMA.S_mo_212760.main := by
  intro n m d p s
  simp_rw [fiber_sum]
  constructor
  · rintro ⟨a, ha, hf⟩ I hI
    calc ∑ x ∈ I.powerset, s (p x) = ∑ x ∈ I.powerset, ∑ J ∈ x.powerset, a J :=
          Finset.sum_congr rfl fun x _ => hf x
      _ = a I := mobius a I
      _ = 0 := ha I hI
  · intro H
    refine ⟨fun I => ∑ x ∈ I.powerset, s (p x), H, fun x => ?_⟩
    exact (mobius (fun y => s (p y)) x).symm
