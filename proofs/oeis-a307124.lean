import OMAStatements.S_oeis_a307124
import Mathlib

-- Problem: oeis-a307124
-- Upstream: https://oeis.org/A307124
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.AuxA307124
open Classical

noncomputable def F (m : ℕ) : ℕ :=
  Nat.card {x : ZMod m × ZMod m // IsUnit (x.2 - x.1) ∧ IsUnit (x.2 + x.1)}

lemma F_mul (m k : ℕ) (h : m.Coprime k) : F (m * k) = F m * F k := by
  set e := ZMod.chineseRemainder h
  unfold F
  rw [← Nat.card_prod]
  refine Nat.card_congr ?_
  refine (Equiv.subtypeEquiv ((e.toEquiv.prodCongr e.toEquiv).trans
    (Equiv.prodProdProdComm _ _ _ _)) ?_).trans Equiv.subtypeProdEquivProd
  intro x
  rw [← isUnit_map_iff e (x.2 - x.1), ← isUnit_map_iff e (x.2 + x.1), map_sub, map_add,
    Prod.isUnit_iff, Prod.isUnit_iff]
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.prodProdProdComm_apply,
    RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
    Prod.snd_add]
  tauto

lemma F_two : F 2 = 2 := by
  unfold F
  simp only [isUnit_iff_ne_zero]
  rw [Nat.card_eq_fintype_card]
  decide

lemma F_odd (p : ℕ) [hp : Fact p.Prime] (h2 : p ≠ 2) : F p = (p - 1) ^ 2 := by
  have h2' : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h')
  have e : {x : ZMod p × ZMod p // IsUnit (x.2 - x.1) ∧ IsUnit (x.2 + x.1)} ≃
      {u : ZMod p // u ≠ 0} × {v : ZMod p // v ≠ 0} :=
    { toFun := fun x => (⟨x.1.2 - x.1.1, x.2.1.ne_zero⟩, ⟨x.1.2 + x.1.1, x.2.2.ne_zero⟩)
      invFun := fun y => ⟨((y.2.1 - y.1.1) / 2, (y.1.1 + y.2.1) / 2), by
        have h1 : (y.1.1 + y.2.1) / 2 - (y.2.1 - y.1.1) / 2 = y.1.1 := by
          field_simp; ring
        have h3 : (y.1.1 + y.2.1) / 2 + (y.2.1 - y.1.1) / 2 = y.2.1 := by
          field_simp; ring
        simp only [h1, h3, isUnit_iff_ne_zero]
        exact ⟨y.1.2, y.2.2⟩⟩
      left_inv := by
        rintro ⟨⟨c, d⟩, hx⟩
        apply Subtype.ext
        simp only
        refine Prod.ext ?_ ?_
        · simp only; field_simp; ring
        · simp only; field_simp; ring
      right_inv := by
        rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · simp only; field_simp; ring
        · simp only; field_simp; ring }
  unfold F
  rw [Nat.card_congr e, Nat.card_prod, ← Nat.card_congr unitsEquivNeZero,
    Nat.card_eq_fintype_card, ZMod.card_units, sq]

lemma nth_lt {a b : ℕ} : Nat.nth Nat.Prime a < Nat.nth Nat.Prime b ↔ a < b :=
  Nat.nth_lt_nth Nat.infinite_setOfPred_prime

lemma nth_le {a b : ℕ} : Nat.nth Nat.Prime a ≤ Nat.nth Nat.Prime b ↔ a ≤ b :=
  Nat.nth_le_nth Nat.infinite_setOfPred_prime

lemma prime_dvd_iff (n : ℕ) (hn : 1 ≤ n) (p : ℕ) (hp : p.Prime) :
    p ∣ ∏ j ∈ Finset.range n, Nat.nth Nat.Prime j ↔ p ≤ Nat.nth Nat.Prime (n - 1) := by
  rw [Prime.dvd_finsetProd_iff hp.prime]
  constructor
  · rintro ⟨j, hj, hd⟩
    rw [(Nat.prime_dvd_prime_iff_eq hp (Nat.prime_nth_prime j)).1 hd]
    exact nth_le.2 (by simp at hj; omega)
  · intro hle
    refine ⟨Nat.count Nat.Prime p, ?_, by rw [Nat.nth_count hp]⟩
    simp only [Finset.mem_range]
    by_contra hc
    push Not at hc
    have := nth_lt.2
      (show n - 1 < Nat.count Nat.Prime p by omega)
    rw [Nat.nth_count hp] at this
    omega

lemma isUnit_intCast_iff' (N : ℕ) (z : ℤ) :
    IsUnit (z : ZMod N) ↔ ∀ p, p.Prime → p ∣ N → ¬ (p : ℤ) ∣ z := by
  have key : IsUnit (z : ZMod N) ↔ IsUnit ((z.natAbs : ℕ) : ZMod N) := by
    rcases Int.natAbs_eq z with h | h
    · conv_lhs => rw [h]
      rw [Int.cast_natCast]
    · conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast, IsUnit.neg_iff]
  rw [key, ZMod.isUnit_iff_coprime]
  simp only [Int.natCast_dvd]
  constructor
  · intro hc p hp hpN hpz
    exact hp.not_dvd_one (Nat.Coprime.gcd_eq_one hc ▸ Nat.dvd_gcd hpz hpN)
  · intro h
    exact Nat.coprime_of_dvd fun k hk h1 h2 => h k hk h2 h1

lemma F_primorial (n : ℕ) (hn : 1 ≤ n) :
    F (∏ j ∈ Finset.range n, Nat.nth Nat.Prime j) = OMA.S_oeis_a307124.a n := by
  induction n, hn using Nat.le_induction with
  | base => simp [F_two, OMA.S_oeis_a307124.a]
  | succ n hn ih =>
    have hpn := Nat.prime_nth_prime n
    have : Fact (Nat.nth Nat.Prime n).Prime := ⟨hpn⟩
    have hne : Nat.nth Nat.Prime n ≠ 2 := by
      have := nth_lt.2 (show 0 < n by omega)
      rw [Nat.nth_prime_zero_eq_two] at this
      omega
    have hcop : (∏ j ∈ Finset.range n, Nat.nth Nat.Prime j).Coprime (Nat.nth Nat.Prime n) := by
      refine Nat.Coprime.prod_left fun j hj => ?_
      rw [Nat.coprime_primes (Nat.prime_nth_prime j) hpn]
      have := nth_lt.2 (Finset.mem_range.1 hj)
      omega
    rw [Finset.prod_range_succ, F_mul _ _ hcop, ih, F_odd _ hne]
    unfold OMA.S_oeis_a307124.a
    rw [Finset.prod_range_succ]
    ring

end OMA.AuxA307124

open Classical in
theorem OMA.solution : type_of% @OMA.S_oeis_a307124.main := by
  intro n hn
  set N := OMA.S_oeis_a307124.primorialFirst n with hN
  have hNpos : 0 < N := Finset.prod_pos fun j _ => (Nat.prime_nth_prime j).pos
  have : NeZero N := ⟨hNpos.ne'⟩
  have hgood : ∀ c d : ℕ, OMA.S_oeis_a307124.GoodPair n c d ↔
      IsUnit ((d : ZMod N) - c) ∧ IsUnit ((d : ZMod N) + c) := by
    intro c d
    have e1 : ((d : ZMod N) - c) = (((d : ℤ) - c : ℤ) : ZMod N) := by push_cast; ring
    have e2 : ((d : ZMod N) + c) = (((d : ℤ) + c : ℤ) : ZMod N) := by push_cast; ring
    rw [e1, e2, OMA.AuxA307124.isUnit_intCast_iff', OMA.AuxA307124.isUnit_intCast_iff']
    unfold OMA.S_oeis_a307124.GoodPair
    simp only [Int.modEq_iff_dvd]
    constructor
    · intro h
      constructor
      · intro p hp hpN hd
        apply (h p hp ((OMA.AuxA307124.prime_dvd_iff n hn p hp).1 hpN)).1
        exact dvd_sub_comm.1 hd
      · intro p hp hpN hd
        apply (h p hp ((OMA.AuxA307124.prime_dvd_iff n hn p hp).1 hpN)).2
        have : (-(c : ℤ) - d) = -((d : ℤ) + c) := by ring
        rw [this, dvd_neg]; exact hd
    · rintro ⟨h1, h2⟩ p hp hle
      have hpN := (OMA.AuxA307124.prime_dvd_iff n hn p hp).2 hle
      refine ⟨fun hd => h1 p hp hpN (dvd_sub_comm.1 hd), fun hd => h2 p hp hpN ?_⟩
      have : (-(c : ℤ) - d) = -((d : ℤ) + c) := by ring
      rw [this, dvd_neg] at hd; exact hd
  let g : ZMod N → ℕ := fun x => if x = 0 then N else x.val
  have cast_g : ∀ x, ((g x : ℕ) : ZMod N) = x := by
    intro x
    simp only [g]
    split_ifs with h
    · simp [h]
    · exact ZMod.natCast_zmod_val x
  have g_mem : ∀ x, g x ∈ Finset.Icc 1 N := by
    intro x
    simp only [g, Finset.mem_Icc]
    split_ifs with h
    · exact ⟨hNpos, le_rfl⟩
    · exact ⟨Nat.one_le_iff_ne_zero.2 ((ZMod.val_ne_zero x).2 h), (ZMod.val_lt x).le⟩
  have g_cast : ∀ c ∈ Finset.Icc 1 N, g (c : ZMod N) = c := by
    intro c hc
    rw [Finset.mem_Icc] at hc
    simp only [g]
    split_ifs with h
    · rw [ZMod.natCast_eq_zero_iff] at h
      exact le_antisymm (Nat.le_of_dvd (by omega) h) hc.2
    · rw [ZMod.val_natCast]
      apply Nat.mod_eq_of_lt
      rcases lt_or_eq_of_le hc.2 with h' | h'
      · exact h'
      · exact absurd (by rw [h']; exact ZMod.natCast_self N) h
  have hcard : ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
      (fun cd : ℕ × ℕ => OMA.S_oeis_a307124.GoodPair n cd.1 cd.2)).card = OMA.AuxA307124.F N := by
    rw [OMA.AuxA307124.F, Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply Finset.card_nbij' (fun cd => ((cd.1 : ZMod N), (cd.2 : ZMod N)))
      (fun x => (g x.1, g x.2))
    · rintro ⟨c, d⟩ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h ⊢
      exact (hgood c d).1 h.2
    · rintro ⟨x, y⟩ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h ⊢
      refine ⟨⟨g_mem x, g_mem y⟩, ?_⟩
      rw [hgood, cast_g, cast_g]
      exact h
    · rintro ⟨c, d⟩ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h
      simp only [g_cast c h.1.1, g_cast d h.1.2]
    · rintro ⟨x, y⟩ _
      simp only [cast_g]
  rw [hcard]
  exact (OMA.AuxA307124.F_primorial n hn).symm
