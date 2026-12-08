import OMAStatements.S_mo_456886
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_456886.main := by
  intro p n hp hp2 C
  classical
  have hp0 : NeZero p := ⟨hp.out.ne_zero⟩
  have hp2le := hp.out.two_le
  have two_ne : (2 : ZMod p) ≠ 0 := fun h => hp2
    ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1
      ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)))
  have hE : ∀ m : ZMod p, (Finset.univ.erase m).card = p - 1 := fun m => by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hS : ∀ d : ZMod p, d ≠ 0 → ∀ T : Finset (ZMod p), (∀ t ∈ T, ∃ y, t ^ 2 - y ^ 2 = d) →
      T.card ≤ (p + 1) / 2 := by
    intro d hd T hT
    obtain ⟨P, hP⟩ : ∃ P : Finset (ZMod p × ZMod p), ∀ q, q ∈ P ↔ q.1 ^ 2 - q.2 ^ 2 = d :=
      ⟨Finset.univ.filter fun q => q.1 ^ 2 - q.2 ^ 2 = d, fun q => by simp⟩
    obtain ⟨F, hF⟩ : ∃ F : Finset (ZMod p), ∀ t, t ∈ F ↔ t ^ 2 = d :=
      ⟨Finset.univ.filter fun t => t ^ 2 = d, fun t => by simp⟩
    have hdiff : ∀ q ∈ P, q.1 - q.2 ≠ 0 := fun q hq h0 =>
      hd (by rw [← (hP q).1 hq, sub_eq_zero.1 h0, sub_self])
    have hPc : P.card ≤ p - 1 := (Finset.card_le_card_of_injOn (fun q => q.1 - q.2)
      (fun q hq => Finset.mem_erase.2 ⟨hdiff q hq, Finset.mem_univ _⟩) (fun q hq q' hq' h => by
        have h : q.1 - q.2 = q'.1 - q'.2 := h
        have h1 := (hP q).1 hq
        have h2 := (hP q').1 hq'
        have hs : q.1 + q.2 = q'.1 + q'.2 := mul_left_cancel₀ (hdiff q hq)
          (by linear_combination h1 - h2 - (q'.1 + q'.2) * h)
        exact Prod.ext (mul_left_cancel₀ two_ne (by linear_combination h + hs))
          (mul_left_cancel₀ two_ne (by linear_combination hs - h)))).trans_eq (hE 0)
    have hF2 : F.card ≤ 2 := by
      rcases F.eq_empty_or_nonempty with h | ⟨t0, ht0⟩
      · simp [h]
      · refine (Finset.card_le_card (t := {t0, -t0}) fun t ht => ?_).trans Finset.card_le_two
        have : (t - t0) * (t + t0) = 0 := by linear_combination (hF t).1 ht - (hF t0).1 ht0
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases mul_eq_zero.1 this with h | h
        · exact Or.inl (sub_eq_zero.1 h)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    have hsum : P.card = ∑ t, (P.filter fun q => q.1 = t).card :=
      Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
        (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    have hFsum : F.card = ∑ t, if t ∈ F then 1 else 0 := by simp
    have hfib : ∀ t ∈ T, 2 ≤ (P.filter fun q => q.1 = t).card + if t ∈ F then 1 else 0 := by
      intro t ht
      obtain ⟨y, hy⟩ := hT t ht
      have h1 : (t, y) ∈ P.filter fun q => q.1 = t := Finset.mem_filter.2 ⟨(hP _).2 hy, rfl⟩
      by_cases hy0 : y = 0
      · rw [if_pos ((hF t).2 (by rw [← hy, hy0]; ring))]
        have := Finset.card_pos.2 ⟨_, h1⟩
        omega
      · have h2 : (t, -y) ∈ P.filter fun q => q.1 = t :=
          Finset.mem_filter.2 ⟨(hP _).2 (by rw [← hy]; ring), rfl⟩
        have hne : (t, y) ≠ (t, -y) := fun h =>
          hy0 (mul_left_cancel₀ two_ne (by linear_combination (Prod.mk.inj h).2))
        have := Finset.card_le_card (Finset.insert_subset h1 (Finset.singleton_subset_iff.2 h2))
        rw [Finset.card_pair hne] at this
        omega
    have key : 2 * T.card ≤ P.card + F.card :=
      calc 2 * T.card = ∑ _t ∈ T, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ t ∈ T, ((P.filter fun q => q.1 = t).card + if t ∈ F then 1 else 0) :=
            Finset.sum_le_sum hfib
        _ ≤ ∑ t, ((P.filter fun q => q.1 = t).card + if t ∈ F then 1 else 0) :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = P.card + F.card := by rw [Finset.sum_add_distrib, ← hsum, ← hFsum]
    omega
  refine ⟨fun z => Classical.epsilon (fun a => ∀ i, ∃ y, a + C i * y ^ 2 = z i),
    fun m => ⟨?_, ?_⟩⟩
  · intro x hx
    exact hx _ (Classical.epsilon_spec
      (p := fun a => ∀ i, ∃ y, a + C i * y ^ 2 = m + C i * x i ^ 2) ⟨m, fun i => ⟨x i, rfl⟩⟩)
  · have hT : ∀ a : ZMod p, a ≠ m → ∀ i,
        (Finset.univ.filter (fun t : ZMod p => ∃ y, a + C i * y ^ 2 = m + C i * t ^ 2)).card
          ≤ (p + 1) / 2 := by
      intro a ha i
      by_cases hc : C i = 0
      · simp [hc, ha]
      · refine hS ((a - m) / C i) (div_ne_zero (sub_ne_zero.2 ha) hc) _ fun t ht => ?_
        obtain ⟨y, hy⟩ := (Finset.mem_filter.1 ht).2
        exact ⟨y, by rw [eq_div_iff hc]; linear_combination -hy⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine (Finset.card_le_card (t := (Finset.univ.erase m).biUnion (fun a => Fintype.piFinset
      (fun i => Finset.univ.filter (fun t : ZMod p => ∃ y, a + C i * y ^ 2 = m + C i * t ^ 2))))
      fun x hx => ?_).trans ?_
    · simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_erase, Fintype.mem_piFinset]
        at hx ⊢
      obtain ⟨-, a, ha, hc⟩ := hx
      exact ⟨a, ⟨ha, Finset.mem_univ _⟩, fun i => ⟨Finset.mem_univ _, hc i⟩⟩
    · rw [← hE m]
      refine Finset.card_biUnion_le_card_mul _ _ _ (fun a ha => ?_)
      rw [Fintype.card_piFinset]
      exact (Finset.prod_le_pow_card _ _ _ fun i _ => hT a (Finset.mem_erase.1 ha).1 i).trans_eq
        (by simp)
