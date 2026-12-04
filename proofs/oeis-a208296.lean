import OMAStatements.S_oeis_a208296

namespace OMA.S_oeis_a208296

lemma primeIndex (n : ℕ) (hn : 1 ≤ n) :
    (Nat.nth Nat.Prime (n + 1)).Prime ∧ 5 ≤ Nat.nth Nat.Prime (n + 1) := by
  have hi : Set.Infinite {p : ℕ | p.Prime} := Nat.infinite_setOfPred_prime
  refine ⟨Nat.nth_mem_of_infinite hi _, ?_⟩
  have h := (Nat.nth_monotone hi) (show 2 ≤ n + 1 by omega)
  simpa only [Nat.nth_prime_two_eq_five] using h

lemma signCases {G : Type*} [Group G] {s u : G} (hs : s ^ (2 : ℕ) = 1)
    (hu : u ∈ Subgroup.zpowers s) : u = 1 ∨ u = s := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
  have hs' : s ^ (2 : ℤ) = 1 := by exact_mod_cast hs
  have hk : k = k % 2 + 2 * (k / 2) := by omega
  have he : s ^ k = s ^ (k % 2) := by
    conv_lhs => rw [hk]
    rw [zpow_add, zpow_mul, hs', one_zpow, mul_one]
  rw [he]
  have h : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases h with h | h <;> simp [h]

lemma moddOfSquare {m a : ℕ} (hm : 1 < m) (ho : Odd m) (ha : Odd a)
    (hc : Nat.ModEq m (a ^ 2) 1) : modd m (a ^ 2) = 1 := by
  have hr : a ^ 2 % m = 1 := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hm] using hc
  have hd := Nat.mod_add_div (a ^ 2) m
  rw [hr] at hd
  have hs : a ^ 2 % 2 = 1 := by
    rw [pow_two, Nat.mul_mod, Nat.odd_iff.mp ha]
  have hp : (a ^ 2 / m) % 2 = 0 := by
    have h := congrArg (fun k : ℕ => k % 2) hd
    change (1 + m * (a ^ 2 / m)) % 2 = a ^ 2 % 2 at h
    rw [Nat.add_mod, Nat.mul_mod m, Nat.odd_iff.mp ho, hs] at h
    simp only [Nat.mod_mod, one_mul] at h
    omega
  simp [modd, hp, hr]

lemma zmodThreeSign (v : ZMod 3) (hv : v ≠ 0) : v = 1 ∨ v = -1 := by
  have hv' := ZMod.val_lt v
  have h0 : v.val ≠ 0 := by simpa [ZMod.val_eq_zero] using hv
  have h : v.val = 1 ∨ v.val = 2 := by omega
  rcases h with h | h
  · left
    simpa [h] using (ZMod.natCast_zmod_val v).symm
  · right
    calc
      v = ((v.val : ℕ) : ZMod 3) := (ZMod.natCast_zmod_val v).symm
      _ = -1 := by rw [h]; decide

lemma cyclicModd {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    IsCyclic (ModdGroup (3 * p)) := by
  let : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
  let e := ZMod.chineseRemainder ((Nat.coprime_primes Nat.prime_three hp).2 (by omega))
  let i : ZMod p →* ZMod 3 × ZMod p := (1 : ZMod p →* ZMod 3).prod (MonoidHom.id _)
  let j : (ZMod p)ˣ →* (ZMod (3 * p))ˣ := Units.map (e.symm.toRingHom.toMonoidHom.comp i)
  let q := QuotientGroup.mk' (signSubgroup (3 * p))
  have hq (u : (ZMod (3 * p))ˣ) : q (-u) = q u := by
    have hneg : q (-1) = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _)
    rw [← neg_one_mul, map_mul, hneg]
    exact one_mul (q u)
  have hl (u : (ZMod (3 * p))ˣ) (hu : (e (u : ZMod (3 * p))).1 = 1) :
      ∃ b : (ZMod p)ˣ, j b = u := by
    let b := Units.map ((RingHom.snd (ZMod 3) (ZMod p)).comp e.toRingHom).toMonoidHom u
    refine ⟨b, Units.ext ?_⟩
    change e.symm (1, (e (u : ZMod (3 * p))).2) = u.val
    rw [← hu]
    exact e.symm_apply_apply _
  apply isCyclic_of_surjective (q.comp j)
  intro g
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (signSubgroup (3 * p)) g
  let a := Units.map ((RingHom.fst (ZMod 3) (ZMod p)).comp e.toRingHom).toMonoidHom u
  have ha : (e (u : ZMod (3 * p))).1 ≠ 0 := (show (a : ZMod 3) ≠ 0 from a.ne_zero)
  rcases zmodThreeSign _ ha with h | h
  · obtain ⟨b, hb⟩ := hl u h
    exact ⟨b, congrArg q hb⟩
  · have hn : (e ((-u : (ZMod (3 * p))ˣ) : ZMod (3 * p))).1 = 1 := by
      simp only [Units.val_neg, map_neg, Prod.fst_neg, h, neg_neg]
    obtain ⟨b, hb⟩ := hl (-u) hn
    exact ⟨b, (congrArg q hb).trans (hq u)⟩

lemma squareWitness {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    ∃ a : ℕ, 0 < a ∧ a < 3 * p ∧ Odd a ∧ a ≠ 1 ∧ a ≠ 3 * p - 1 ∧
      Nat.ModEq (3 * p) (a ^ 2) 1 := by
  have h0 : p % 3 ≠ 0 := by
    intro h
    have he := (hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have hr : p % 3 = 1 ∨ p % 3 = 2 := by omega
  let k := p / 3
  have hd : p % 3 + 3 * k = p := Nat.mod_add_div p 3
  rcases hr with hr | hr
  · have hpk : p = 3 * k + 1 := by omega
    refine ⟨6 * k + 1, by omega, by omega, ⟨3 * k, by ring⟩, by omega, by omega, ?_⟩
    have hs : (6 * k + 1) ^ 2 = 1 + (3 * p) * (4 * k) := by rw [hpk]; ring
    simp [Nat.ModEq, hs]
  · have hpk : p = 3 * k + 2 := by omega
    refine ⟨6 * k + 5, by omega, by omega, ⟨3 * k + 2, by ring⟩, by omega, by omega, ?_⟩
    have hs : (6 * k + 5) ^ 2 = 1 + (3 * p) * (4 * (k + 1)) := by rw [hpk]; ring
    simp [Nat.ModEq, hs]

lemma uniqueInvolution {G : Type*} [Group G] [Finite G] [IsCyclic G] {g c : G}
    (hg : g ≠ 1) (hc : c ≠ 1) (hg2 : g ^ 2 = 1) (hc2 : c ^ 2 = 1) : g = c := by
  classical
  let := Fintype.ofFinite G
  by_contra hne
  have hsub : ({1, g, c} : Finset G) ⊆ Finset.univ.filter (fun x : G => x ^ (2 : ℕ) = 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · simp
    · simp [hg2]
    · simp [hc2]
  have hle := (Finset.card_le_card hsub).trans
    (IsCyclic.card_pow_eq_one_le (α := G) (show 0 < 2 by decide))
  simp [Finset.card_insert_of_notMem, hg, hc, hne, Ne.symm hg, Ne.symm hc] at hle

lemma squareClass {m a : ℕ} (hm : 1 < m) (hlt : a < m) (ha : a ≠ 1)
    (hb : a ≠ m - 1) (hs : Nat.ModEq m (a ^ 2) 1) (hcyc : IsCyclic (ModdGroup m)) :
    ∃ u : (ZMod m)ˣ,
      (u : ZMod m) = (a : ZMod m) ∧
      (let c : ModdGroup m := QuotientGroup.mk' (signSubgroup m) u
       c ≠ 1 ∧ c ^ 2 = 1 ∧ ∀ g : ModdGroup m, g ≠ 1 → g ^ 2 = 1 → g = c) := by
  let : NeZero m := ⟨by omega⟩
  let : IsCyclic (ModdGroup m) := hcyc
  have hz : (a : ZMod m) ^ 2 = 1 := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).2 hs
  have hmul : (a : ZMod m) * (a : ZMod m) = 1 := by simpa [pow_two] using hz
  let u : (ZMod m)ˣ := ⟨a, a, hmul, hmul⟩
  let q := QuotientGroup.mk' (signSubgroup m)
  have hu2 : u ^ 2 = 1 := Units.ext (by simpa [u] using hz)
  have hc2 : (q u) ^ 2 = 1 := by rw [← map_pow, hu2, map_one]
  have hc : q u ≠ 1 := by
    intro h
    have hh := (QuotientGroup.eq_one_iff u).mp h
    have hneg : (-(1 : (ZMod m)ˣ)) ^ (2 : ℕ) = 1 := by simp [pow_two]
    rcases signCases hneg hh with he | he
    · apply ha
      have hval := congrArg (fun v : (ZMod m)ˣ => (v : ZMod m).val) he
      simpa [u, ZMod.val_natCast_of_lt hlt, ZMod.val_one'' (by omega : m ≠ 1)] using hval
    · apply hb
      have hval := congrArg (fun v : (ZMod m)ˣ => (v : ZMod m).val) he
      have hvalNeg : (-1 : ZMod m).val = m - 1 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        simp [Nat.succ_eq_add_one]
      simpa only [u, Units.val_neg, Units.val_one, ZMod.val_natCast_of_lt hlt, hvalNeg] using hval
  exact ⟨u, rfl, hc, hc2, fun g hg hg2 => uniqueInvolution hg hc hg2 hc2⟩

end OMA.S_oeis_a208296

open OMA.S_oeis_a208296

theorem OMA.solution : type_of% @OMA.S_oeis_a208296.main := by
  intro n hn
  obtain ⟨hp, hp5⟩ := primeIndex n hn
  let p := Nat.nth Nat.Prime (n + 1)
  change IsCyclic (ModdGroup (3 * p)) ∧ _
  have hm : 1 < 3 * p := by change 5 ≤ p at hp5; omega
  have ho : Odd (3 * p) := (show Odd (3 : ℕ) by decide).mul
    (hp.eq_two_or_odd'.resolve_left (by change 5 ≤ p at hp5; omega))
  classical
  have h := squareWitness hp hp5
  let a := Nat.find h
  have ha := Nat.find_spec h
  refine ⟨cyclicModd hp hp5, a, ⟨ha, ?_⟩, ?_, ?_⟩
  · intro b hb
    exact Nat.find_min' h hb
  · exact moddOfSquare hm ho ha.2.2.1 ha.2.2.2.2.2
  · exact squareClass hm ha.2.1 ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2