import OMAReductions.R_mo_512244_R1

namespace MO512244R1H1

open Function OMA.S_mo_512244 OMA.R_mo_512244_R1

private theorem exists_nonsquare {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ∃ u : ZMod p, ¬ IsSquare u := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  refine ⟨(g : ZMod p), fun hs => ?_⟩
  have hord : orderOf (g : ZMod p) = p - 1 := by
    rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units]
  have hd := orderOf_dvd_of_pow_eq_one ((ZMod.euler_criterion p g.ne_zero).mp hs)
  rw [hord] at hd
  have hle := Nat.le_of_dvd (show 0 < p / 2 by omega) hd
  omega

private theorem isSquare_mul_of_not_isSquare {p : ℕ} (hp : p.Prime)
    {a b : ZMod p} (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) : IsSquare (a * b) := by
  have : Fact p.Prime := ⟨hp⟩
  have ha0 : a ≠ 0 := fun h => ha (h.symm ▸ IsSquare.zero)
  have hb0 : b ≠ 0 := fun h => hb (h.symm ▸ IsSquare.zero)
  have hap : a ^ (p / 2) = -1 :=
    (ZMod.pow_div_two_eq_neg_one_or_one p ha0).resolve_left (fun h => ha ((ZMod.euler_criterion p ha0).mpr h))
  have hbp : b ^ (p / 2) = -1 :=
    (ZMod.pow_div_two_eq_neg_one_or_one p hb0).resolve_left (fun h => hb ((ZMod.euler_criterion p hb0).mpr h))
  rw [ZMod.euler_criterion p (mul_ne_zero ha0 hb0), mul_pow, hap, hbp]
  ring

private theorem not_isSquare_mul_of_not_isSquare_of_isSquare {p : ℕ} (hp : p.Prime)
    {c x : ZMod p} (hc : ¬ IsSquare c) (hx0 : x ≠ 0) (hxs : IsSquare x) : ¬ IsSquare (c * x) := by
  have : Fact p.Prime := ⟨hp⟩
  intro hcx
  have hdiv := hcx.div hxs
  rw [mul_div_cancel_right₀ c hx0] at hdiv
  exact hc hdiv

private theorem iter_quadraticMap {p : ℕ} (hp : p.Prime)
    {a b : ZMod p} (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) :
    ∀ k : ℕ,
      (quadraticMap a b)^[2 * k] 1 = (a * b) ^ k ∧
      (quadraticMap a b)^[2 * k + 1] 1 = a * (a * b) ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  have ha0 : a ≠ 0 := fun h => ha (h.symm ▸ IsSquare.zero)
  have hb0 : b ≠ 0 := fun h => hb (h.symm ▸ IsSquare.zero)
  have hab_sq : IsSquare (a * b) := isSquare_mul_of_not_isSquare hp ha hb
  intro k
  induction k with
  | zero =>
    constructor
    · simp
    · simp [quadraticMap, IsSquare.one]
  | succ k ih =>
    have hpow_sq : IsSquare ((a * b) ^ k) := hab_sq.pow k
    have hpow_ne : (a * b) ^ k ≠ 0 := pow_ne_zero k (mul_ne_zero ha0 hb0)
    have hodd_nsq : ¬ IsSquare (a * (a * b) ^ k) :=
      not_isSquare_mul_of_not_isSquare_of_isSquare hp ha hpow_ne hpow_sq
    have heven : (quadraticMap a b)^[2 * (k + 1)] 1 = (a * b) ^ (k + 1) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, iterate_succ_apply', ih.2]
      simp only [quadraticMap, if_neg hodd_nsq]
      ring
    refine ⟨heven, ?_⟩
    have hpow1_sq : IsSquare ((a * b) ^ (k + 1)) := hab_sq.pow (k + 1)
    rw [iterate_succ_apply', heven]
    simp only [quadraticMap, if_pos hpow1_sq]

private theorem bijective_of_nonsquares {p : ℕ} (hp : p.Prime)
    {a b : ZMod p} (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) :
    Bijective (quadraticMap a b) := by
  have : Fact p.Prime := ⟨hp⟩
  have ha0 : a ≠ 0 := fun h => ha (h.symm ▸ IsSquare.zero)
  have hb0 : b ≠ 0 := fun h => hb (h.symm ▸ IsSquare.zero)
  have hinj : Injective (quadraticMap a b) := by
    intro x y hxy
    by_cases hx0 : x = 0
    · subst hx0
      simp only [quadraticMap, IsSquare.zero, if_true, mul_zero] at hxy
      by_cases hys : IsSquare y
      · simp only [if_pos hys] at hxy
        exact ((mul_eq_zero.mp hxy.symm).resolve_left ha0).symm
      · simp only [if_neg hys] at hxy
        exact ((mul_eq_zero.mp hxy.symm).resolve_left hb0).symm
    by_cases hy0 : y = 0
    · subst hy0
      simp only [quadraticMap, IsSquare.zero, if_true, mul_zero] at hxy
      by_cases hxs : IsSquare x
      · simp only [if_pos hxs] at hxy
        exact (mul_eq_zero.mp hxy).resolve_left ha0
      · simp only [if_neg hxs] at hxy
        exact (mul_eq_zero.mp hxy).resolve_left hb0
    by_cases hxs : IsSquare x <;> by_cases hys : IsSquare y
    · simp only [quadraticMap, if_pos hxs, if_pos hys] at hxy
      exact mul_left_cancel₀ ha0 hxy
    · simp only [quadraticMap, if_pos hxs, if_neg hys] at hxy
      have h1 : ¬ IsSquare (a * x) := not_isSquare_mul_of_not_isSquare_of_isSquare hp ha hx0 hxs
      have h2 : IsSquare (b * y) := isSquare_mul_of_not_isSquare hp hb hys
      exact (h1 (hxy ▸ h2)).elim
    · simp only [quadraticMap, if_neg hxs, if_pos hys] at hxy
      have h1 : IsSquare (b * x) := isSquare_mul_of_not_isSquare hp hb hxs
      have h2 : ¬ IsSquare (a * y) := not_isSquare_mul_of_not_isSquare_of_isSquare hp ha hy0 hys
      exact (h2 (hxy ▸ h1)).elim
    · simp only [quadraticMap, if_neg hxs, if_neg hys] at hxy
      exact mul_left_cancel₀ hb0 hxy
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

private theorem fixed_zero_of_hasCycleType {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {a b : ZMod p} (hcyc : hasCycleType (quadraticMap a b)) :
    ∀ x : ZMod p, x ≠ 0 → ∀ y : ZMod p, y ≠ 0 → ∃ k : ℕ, (quadraticMap a b)^[k] x = y := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨_, s, hs, horb⟩ := hcyc
  have hf0 : quadraticMap a b 0 = 0 := by simp [quadraticMap, IsSquare.zero]
  have hs0 : s = 0 := by
    by_contra hne
    have hcard : 2 < Fintype.card (ZMod p) := by rw [ZMod.card]; omega
    have hex : ∃ y : ZMod p, y ≠ 0 ∧ y ≠ s := by
      have hsub : ({0, s} : Finset (ZMod p)).card < (Finset.univ : Finset (ZMod p)).card := by
        rw [Finset.card_univ]
        have := Finset.card_le_two (a := (0 : ZMod p)) (b := s)
        omega
      obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hsub
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      exact ⟨y, hy.1, hy.2⟩
    obtain ⟨y, hy0, hys⟩ := hex
    obtain ⟨k, hk⟩ := horb 0 (Ne.symm hne) y hys
    have hiter0 : ∀ n : ℕ, (quadraticMap a b)^[n] 0 = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply', ih, hf0]
    exact hy0 (hk.symm.trans (hiter0 k))
  subst hs0
  exact horb

end MO512244R1H1

theorem OMA.solution : OMA.R_mo_512244_R1.H1 := by
  intro p hp hp2 a b
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h <;> omega
  have hhalf : 2 * ((p - 1) / 2) = p - 1 := by omega
  have hdiv2 : p / 2 = (p - 1) / 2 := by omega
  have hf0 : Function.IsFixedPt (OMA.S_mo_512244.quadraticMap a b) (0 : ZMod p) := by
    simp [Function.IsFixedPt, OMA.S_mo_512244.quadraticMap, IsSquare.zero]
  constructor
  · intro hcyc
    have horb := MO512244R1H1.fixed_zero_of_hasCycleType hp hp2 hcyc
    obtain ⟨u, hu⟩ := MO512244R1H1.exists_nonsquare hp hp2
    have hu0 : u ≠ 0 := fun h => hu (h.symm ▸ IsSquare.zero)
    have ha_nsq : ¬ IsSquare a := by
      intro has
      have hall : ∀ k : ℕ, IsSquare ((OMA.S_mo_512244.quadraticMap a b)^[k] 1) := by
        intro k
        induction k with
        | zero => exact IsSquare.one
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          simp only [OMA.S_mo_512244.quadraticMap, if_pos ih]
          exact has.mul ih
      obtain ⟨k, hk⟩ := horb 1 one_ne_zero u hu0
      exact hu (hk ▸ hall k)
    have hb_nsq : ¬ IsSquare b := by
      intro hbs
      have ha0 : a ≠ 0 := fun h => ha_nsq (h.symm ▸ IsSquare.zero)
      have hb0 : b ≠ 0 := by
        intro h
        have hfu : OMA.S_mo_512244.quadraticMap a b u = 0 := by
          simp [OMA.S_mo_512244.quadraticMap, if_neg hu, h]
        have hf0' : OMA.S_mo_512244.quadraticMap a b 0 = 0 := hf0
        exact hu0 (hcyc.1.1 (hfu.trans hf0'.symm))
      have hall : ∀ k : ℕ, ¬ IsSquare ((OMA.S_mo_512244.quadraticMap a b)^[k] u) := by
        intro k
        induction k with
        | zero => exact hu
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          simp only [OMA.S_mo_512244.quadraticMap, if_neg ih]
          intro hsq
          have hdiv := hsq.div hbs
          rw [mul_comm, mul_div_cancel_right₀ _ hb0] at hdiv
          exact ih hdiv
      obtain ⟨k, hk⟩ := horb u hu0 1 one_ne_zero
      exact hall k (hk.symm ▸ IsSquare.one)
    refine ⟨ha_nsq, hb_nsq, ?_⟩
    have hmove : OMA.S_mo_512244.quadraticMap a b 1 ≠ 1 := by
      simp only [OMA.S_mo_512244.quadraticMap, if_pos IsSquare.one, mul_one]
      intro h
      exact ha_nsq (h.symm ▸ IsSquare.one)
    have hper := (OMA.R_mo_512244_R1.cycle_iff_minimalPeriod hcyc.1 hf0 hmove).mp hcyc
    have ha0 : a ≠ 0 := fun h => ha_nsq (h.symm ▸ IsSquare.zero)
    have hb0 : b ≠ 0 := fun h => hb_nsq (h.symm ▸ IsSquare.zero)
    have hab_sq : IsSquare (a * b) := MO512244R1H1.isSquare_mul_of_not_isSquare hp ha_nsq hb_nsq
    have hab_pow : (a * b) ^ ((p - 1) / 2) = 1 := by
      rw [← hdiv2]
      exact (ZMod.euler_criterion p (mul_ne_zero ha0 hb0)).mp hab_sq
    have hd_dvd : orderOf (a * b) ∣ (p - 1) / 2 := orderOf_dvd_of_pow_eq_one hab_pow
    have hd_pos : 0 < orderOf (a * b) := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    have hd_le : orderOf (a * b) ≤ (p - 1) / 2 := Nat.le_of_dvd (by omega) hd_dvd
    have hiter := (MO512244R1H1.iter_quadraticMap hp ha_nsq hb_nsq (orderOf (a * b))).1
    rw [pow_orderOf_eq_one] at hiter
    have hle_per : p - 1 ≤ 2 * orderOf (a * b) := by
      rw [← hper]
      exact Function.IsPeriodicPt.minimalPeriod_le (by omega) hiter
    omega
  · rintro ⟨ha_nsq, hb_nsq, hord⟩
    have hbij := MO512244R1H1.bijective_of_nonsquares hp ha_nsq hb_nsq
    have hmove : OMA.S_mo_512244.quadraticMap a b 1 ≠ 1 := by
      simp only [OMA.S_mo_512244.quadraticMap, if_pos IsSquare.one, mul_one]
      intro h
      exact ha_nsq (h.symm ▸ IsSquare.one)
    rw [OMA.R_mo_512244_R1.cycle_iff_minimalPeriod hbij hf0 hmove]
    have hiter_full : (OMA.S_mo_512244.quadraticMap a b)^[p - 1] 1 = 1 := by
      rw [← hhalf, (MO512244R1H1.iter_quadraticMap hp ha_nsq hb_nsq ((p - 1) / 2)).1,
        ← hord, pow_orderOf_eq_one]
    set m := Function.minimalPeriod (OMA.S_mo_512244.quadraticMap a b) 1
    have hm_pos : 0 < m :=
      Function.minimalPeriod_pos_of_mem_periodicPts (hbij.1.mem_periodicPts 1)
    have hm_le : m ≤ p - 1 :=
      Function.IsPeriodicPt.minimalPeriod_le (by omega) hiter_full
    have hm_eq : (OMA.S_mo_512244.quadraticMap a b)^[m] 1 = 1 := Function.iterate_minimalPeriod
    have hm_even : m % 2 = 0 := by
      by_contra hodd
      have hdecomp : m = 2 * (m / 2) + 1 := by omega
      rw [hdecomp, (MO512244R1H1.iter_quadraticMap hp ha_nsq hb_nsq (m / 2)).2] at hm_eq
      have ha0 : a ≠ 0 := fun h => ha_nsq (h.symm ▸ IsSquare.zero)
      have hb0 : b ≠ 0 := fun h => hb_nsq (h.symm ▸ IsSquare.zero)
      have hab_sq : IsSquare (a * b) := MO512244R1H1.isSquare_mul_of_not_isSquare hp ha_nsq hb_nsq
      have hnsq := MO512244R1H1.not_isSquare_mul_of_not_isSquare_of_isSquare hp ha_nsq
        (pow_ne_zero (m / 2) (mul_ne_zero ha0 hb0)) (hab_sq.pow (m / 2))
      exact hnsq (hm_eq.symm ▸ IsSquare.one)
    have hdecomp : m = 2 * (m / 2) := by omega
    rw [hdecomp, (MO512244R1H1.iter_quadraticMap hp ha_nsq hb_nsq (m / 2)).1] at hm_eq
    have hdvd : orderOf (a * b) ∣ m / 2 := orderOf_dvd_of_pow_eq_one hm_eq
    rw [hord] at hdvd
    have hge : (p - 1) / 2 ≤ m / 2 := Nat.le_of_dvd (by omega) hdvd
    omega
