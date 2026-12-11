import OMAStatements.S_mo_295162

open OMA.S_mo_295162

namespace OMA

private abbrev leaves (G : Type*) [Group G] : Set G :=
  {x | ((coprimeGraph G).neighborSet x).ncard = 1}

private lemma leaf_iff {G : Type*} [Group G] [Finite G] {x : G}
    (hx : x ≠ 1) :
    x ∈ leaves G ↔ ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ∣ orderOf x := by
  have h1 : (1 : G) ∈ (coprimeGraph G).neighborSet x := by
    change x ≠ 1 ∧ Nat.Coprime (orderOf x) (orderOf (1 : G))
    simp [hx]
  change ((coprimeGraph G).neighborSet x).ncard = 1 ↔ _
  rw [Set.ncard_eq_one]
  constructor
  · rintro ⟨y, hy⟩ p hp hd
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hd
    by_contra hn
    have hzmem : z ∈ (coprimeGraph G).neighborSet x := by
      change x ≠ z ∧ Nat.Coprime (orderOf x) (orderOf z)
      refine ⟨fun he => hn (he ▸ hz ▸ dvd_rfl), ?_⟩
      rw [hz, Nat.coprime_comm, hp.coprime_iff_not_dvd]
      exact hn
    rw [hy, Set.mem_singleton_iff] at h1 hzmem
    have h : z = 1 := hzmem.trans h1.symm
    rw [h, orderOf_one] at hz
    exact hp.ne_one hz.symm
  · intro hall
    refine ⟨1, Set.eq_singleton_iff_unique_mem.mpr ⟨h1, ?_⟩⟩
    intro z hz
    change x ≠ z ∧ Nat.Coprime (orderOf x) (orderOf z) at hz
    apply orderOf_eq_one_iff.mp
    apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
    intro p hp hpz
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, hp, hall p hp (hpz.trans (orderOf_dvd_natCard z)), hpz⟩) hz.2

private lemma one_not_leaf {G : Type*} [Group G] [Finite G]
    (hc : 2 < Nat.card G) : (1 : G) ∉ leaves G := by
  have he : (coprimeGraph G).neighborSet (1 : G) = Set.univ \ {1} := by
    ext y
    change (1 ≠ y ∧ Nat.Coprime (orderOf (1 : G)) (orderOf y)) ↔ _
    simp [ne_comm]
  change ((coprimeGraph G).neighborSet (1 : G)).ncard ≠ 1
  rw [he]
  have h := Set.ncard_sdiff_singleton_add_one
    (s := (Set.univ : Set G)) (Set.mem_univ (1 : G))
  rw [Set.ncard_univ] at h
  omega

private lemma leaf_count_of_prime_support {G : Type*} [Group G] [Finite G]
    (hc : 2 < Nat.card G) {p : ℕ} (_hp : p.Prime)
    (hs : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → q = p) :
    numLeaves G + 1 = Nat.card G := by
  have he : leaves G = Set.univ \ {1} := by
    ext x
    by_cases hx : x = 1
    · subst x
      simp [one_not_leaf hc]
    have ho : orderOf x ≠ 1 := fun h => hx (orderOf_eq_one_iff.mp h)
    have hd : p ∣ orderOf x := by
      by_contra hn
      apply ho
      apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
      intro q hq hqd
      exact hn ((hs q hq (hqd.trans (orderOf_dvd_natCard x))) ▸ hqd)
    simpa [hx] using (show (x ∈ leaves G ↔ True) from iff_true_intro
      ((leaf_iff hx).mpr (fun q hq hqd => (hs q hq hqd).symm ▸ hd)))
  change (leaves G).ncard + 1 = _
  rw [he, Set.ncard_sdiff_singleton_add_one (Set.mem_univ _), Set.ncard_univ]

private lemma card_fixed_mod {α : Type*} [Finite α] (σ : Equiv.Perm α)
    {p : ℕ} [Fact p.Prime] (hσ : σ ^ p = 1) :
    Nat.card α ≡ Nat.card {x : α // σ x = x} [MOD p] := by
  classical
  let : Fintype α := Fintype.ofFinite α
  have h := (Equiv.Perm.card_compl_support_modEq (n := 1)
    (by simpa only [pow_one] using hσ)).symm
  have he : (↑(σ.supportᶜ) : Set α) = {x | σ x = x} := by
    ext x
    simp [Equiv.Perm.mem_support]
  have hcard : (σ.supportᶜ).card = Nat.card {x : α // σ x = x} := calc
    (σ.supportᶜ).card = (↑(σ.supportᶜ) : Set α).ncard := (Set.ncard_coe_finset _).symm
    _ = ({x | σ x = x} : Set α).ncard := congrArg Set.ncard he
    _ = _ := rfl
  rwa [hcard, ← Nat.card_eq_fintype_card] at h

private lemma parity_of_involution {α : Type*} [Finite α] (f : α → α)
    (hf : Function.Involutive f) :
    Nat.card α ≡ Nat.card {x : α // f x = x} [MOD 2] := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let σ : Equiv.Perm α := ⟨f, f, hf, hf⟩
  exact card_fixed_mod σ (by ext x; exact hf x)

private lemma inverse_leaf {G : Type*} [Group G] [Finite G]
    {x : G} (hx : x ∈ leaves G) : x⁻¹ ∈ leaves G := by
  by_cases he : x = 1
  · simpa [he] using hx
  exact (leaf_iff (inv_ne_one.mpr he)).mpr
    (by simpa only [orderOf_inv] using (leaf_iff he).mp hx)

private lemma order_set_card {G : Type*} [Group G] [Finite G]
    (x : G) {n : ℕ} (hn : n ∣ orderOf x) :
    {y : G | y ∈ Subgroup.zpowers x ∧ orderOf y = n}.ncard = n.totient := by
  classical
  let H := Subgroup.zpowers x
  let : Fintype H := Fintype.ofFinite H
  have hd : n ∣ Fintype.card H := by
    rwa [← Nat.card_eq_fintype_card, Nat.card_zpowers]
  let e : {y : H // orderOf y = n} ≃
      {y : G // y ∈ H ∧ orderOf y = n} :=
    ⟨fun y => ⟨y.1, y.1.2, (Subgroup.orderOf_coe _).trans y.2⟩,
     fun y => ⟨⟨y.1, y.2.1⟩, (Subgroup.orderOf_coe _).symm.trans y.2.2⟩,
     fun _ => rfl, fun _ => rfl⟩
  change Nat.card {y : G // y ∈ H ∧ orderOf y = n} = n.totient
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  simpa only [Fintype.card_subtype] using IsCyclic.card_orderOf_eq_totient hd

private lemma totient_small {n : ℕ} (hn : n ≠ 0) (hφ : n.totient ≤ 4) :
    n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 := by
  have bound {d : ℕ} (hd : d ∣ n) : d.totient ≤ 4 :=
    (Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn))
      (Nat.totient_dvd_of_dvd hd)).trans hφ
  have hdiv : n ∣ 120 := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hd
    cases k with
    | zero => simp
    | succ j =>
      have hpd : p ∣ n := (dvd_pow_self p j.succ_ne_zero).trans hd
      have hl := bound hpd
      rw [Nat.totient_prime hp] at hl
      have he : p = 2 ∨ p = 3 ∨ p = 5 := by
        have := hp.two_le
        have : p ≤ 5 := by omega
        interval_cases p <;> norm_num at *
      rcases he with rfl | rfl | rfl
      · have hk : j + 1 ≤ 3 := by
          by_contra! hb
          have := bound ((pow_dvd_pow 2 (show 4 ≤ j + 1 by omega)).trans hd)
          norm_num [show 2 ^ 4 = 16 by decide, show Nat.totient 16 = 8 by decide] at this
        exact (pow_dvd_pow 2 hk).trans (by decide)
      · have hk : j + 1 ≤ 1 := by
          by_contra! hb
          have := bound ((pow_dvd_pow 3 (show 2 ≤ j + 1 by omega)).trans hd)
          norm_num [show 3 ^ 2 = 9 by decide, show Nat.totient 9 = 6 by decide] at this
        exact (pow_dvd_pow 3 hk).trans (by decide)
      · have hk : j + 1 ≤ 1 := by
          by_contra! hb
          have := bound ((pow_dvd_pow 5 (show 2 ≤ j + 1 by omega)).trans hd)
          norm_num [show 5 ^ 2 = 25 by decide, show Nat.totient 25 = 20 by decide] at this
        exact (pow_dvd_pow 5 hk).trans (by decide)
  have check : ∀ i : Fin 121, (i : ℕ) ∣ 120 → (i : ℕ).totient ≤ 4 →
      (i : ℕ) = 1 ∨ (i : ℕ) = 2 ∨ (i : ℕ) = 3 ∨ (i : ℕ) = 4 ∨ (i : ℕ) = 5 ∨
      (i : ℕ) = 6 ∨ (i : ℕ) = 8 ∨ (i : ℕ) = 10 ∨ (i : ℕ) = 12 := by decide
  exact check ⟨n, by have := Nat.le_of_dvd (by decide : 0 < 120) hdiv; omega⟩ hdiv hφ

private lemma prime_divisors {q p k : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hd : q ∣ p ^ k) : q = p :=
  (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)

private lemma support_twelve {q : ℕ} (hq : q.Prime) (hd : q ∣ 12) : q ∣ 6 := by
  have he : q ≤ 12 := Nat.le_of_dvd (by decide) hd
  have := hq.two_le
  interval_cases q <;> norm_num at *

private lemma small_leaf_order {G : Type*} [Group G] [Finite G]
    (hc : 2 < Nat.card G) (hn : numLeaves G ≤ 4) {x : G} (hx : x ∈ leaves G) :
    orderOf x = 2 ∨ orderOf x = 3 ∨ orderOf x = 4 ∨ orderOf x = 5 ∨
      orderOf x = 6 ∨ orderOf x = 8 ∨ orderOf x = 10 := by
  have hx1 : x ≠ 1 := fun h => one_not_leaf hc (h ▸ hx)
  have hp := (leaf_iff hx1).mp hx
  have subset {n : ℕ} (h1 : n ≠ 1)
      (hs : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → q ∣ n) :
      {y : G | y ∈ Subgroup.zpowers x ∧ orderOf y = n} ⊆ leaves G := by
    rintro y ⟨_, hy⟩
    have hy1 : y ≠ 1 := fun he => h1 (by simpa [he] using hy.symm)
    exact (leaf_iff hy1).mpr (hy.symm ▸ hs)
  have hφ := Set.ncard_le_ncard (subset (fun h => hx1 (orderOf_eq_one_iff.mp h)) hp)
  change _ ≤ numLeaves G at hφ
  rw [order_set_card x dvd_rfl] at hφ
  have hcand := totient_small (orderOf_pos x).ne' (hφ.trans hn)
  rcases hcand with h | h | h | h | h | h | h | h | h
  · exact (hx1 (orderOf_eq_one_iff.mp h)).elim
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  · exfalso
    let A : Set G := {y | y ∈ Subgroup.zpowers x ∧ orderOf y = 6}
    let B : Set G := {y | y ∈ Subgroup.zpowers x ∧ orderOf y = 12}
    have ha : A ⊆ leaves G := subset (by decide)
      (fun q hq hqd => support_twelve hq (h ▸ hp q hq hqd))
    have hb : B ⊆ leaves G := subset (by decide) (h ▸ hp)
    have hdis : Disjoint A B := Set.disjoint_left.mpr (by
      rintro y ⟨_, hy⟩ ⟨_, hy'⟩
      omega)
    have hsum := Set.ncard_le_ncard (Set.union_subset ha hb)
    change _ ≤ numLeaves G at hsum
    rw [Set.ncard_union_eq hdis, order_set_card x (h.symm ▸ (by decide : 6 ∣ 12)),
      order_set_card x (h.symm ▸ (by decide : 12 ∣ 12))] at hsum
    have : Nat.totient 6 + Nat.totient 12 = 6 := by decide
    omega

private lemma card_prime_support {G : Type*} [Group G] [Finite G]
    {p : ℕ} {k : ℕ} (hp : p.Prime) (hc : Nat.card G = p ^ k) :
    ∀ q : ℕ, q.Prime → q ∣ Nat.card G → q = p :=
  fun _ hq hd => prime_divisors hq hp (hc ▸ hd)

private lemma three_leaves {G : Type*} [Group G] [Finite G] :
    numLeaves G = 3 ↔ Nat.card G = 4 := by
  constructor
  · intro hn
    have hc : 2 < Nat.card G := by
      have h := Set.ncard_le_card (leaves G)
      change numLeaves G ≤ _ at h
      omega
    let invLeaf : leaves G → leaves G := fun x => ⟨x.1⁻¹, inverse_leaf x.2⟩
    have hi : Function.Involutive invLeaf := fun x => Subtype.ext (inv_inv x.1)
    have hm := parity_of_involution invLeaf hi
    change numLeaves G ≡ _ [MOD 2] at hm
    have hpos : 0 < Nat.card {x : leaves G // invLeaf x = x} := by
      by_contra! h
      rw [Nat.le_zero.mp h, hn] at hm
      exact (by decide : ¬ (3 ≡ 0 [MOD 2])) hm
    obtain ⟨⟨⟨x, hx⟩, hfix⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    have hx1 : x ≠ 1 := fun h => one_not_leaf hc (h ▸ hx)
    have he : x⁻¹ = x := congrArg Subtype.val hfix
    have hd : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one (by
      calc
        x ^ 2 = x⁻¹ * x := by rw [he, pow_two]
        _ = 1 := inv_mul_cancel x)
    have ho : orderOf x = 2 := (Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left
      (fun h => hx1 (orderOf_eq_one_iff.mp h))
    have hcount := leaf_count_of_prime_support hc Nat.prime_two
      (fun q hq hqG => (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
        (ho ▸ (leaf_iff hx1).mp hx q hq hqG))
    omega
  · intro hc
    have h := leaf_count_of_prime_support (by omega : 2 < Nat.card G) Nat.prime_two
      (card_prime_support Nat.prime_two (k := 2) hc)
    omega

private lemma centralizer_zpowers_iff {G : Type*} [Group G] {a b : G} :
    b ∈ Subgroup.centralizer (Subgroup.zpowers a : Set G) ↔ Commute b a := by
  constructor
  · intro h
    exact (Subgroup.mem_centralizer_iff.mp h a (Subgroup.mem_zpowers a)).symm
  · intro h
    apply Subgroup.mem_centralizer_iff.mpr
    rintro y ⟨k, rfl⟩
    exact (h.zpow_right k).symm.eq

private lemma leaves_two_primes {G : Type*} [Group G] [Finite G]
    (hc : 2 < Nat.card G) (hn : numLeaves G = 4) {p : ℕ}
    (hp : p = 3 ∨ p = 5) (h2 : 2 ∣ Nat.card G) (hd : p ∣ Nat.card G)
    (hs : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → q = 2 ∨ q = p) :
    leaves G = {x : G | orderOf x = 2 * p} := by
  have hprime : p.Prime := by rcases hp with rfl | rfl <;> decide
  ext x
  constructor
  · intro hx
    have hx1 : x ≠ 1 := fun h => one_not_leaf hc (h ▸ hx)
    have h2x := (leaf_iff hx1).mp hx 2 Nat.prime_two h2
    have hpx := (leaf_iff hx1).mp hx p hprime hd
    have hboth := And.intro h2x hpx
    change orderOf x = 2 * p
    have ho := small_leaf_order hc hn.le hx
    rcases hp with rfl | rfl <;>
      rcases ho with h | h | h | h | h | h | h <;>
      first
      | exact h
      | norm_num [h] at hboth
  · intro hx
    change orderOf x = 2 * p at hx
    have hx1 : x ≠ 1 := by
      rintro rfl
      rcases hp with rfl | rfl <;> norm_num at hx
    apply (leaf_iff hx1).mpr
    intro q hq hqd
    rcases hs q hq hqd with rfl | rfl
    · rw [hx]; exact dvd_mul_right _ _
    · rw [hx]; exact dvd_mul_left _ _

private lemma odd_prime_commutes_leaves {G : Type*} [Group G] [Finite G]
    (hn : numLeaves G = 4) {p : ℕ} (hp : p = 3 ∨ p = 5)
    (hL : leaves G = {x : G | orderOf x = 2 * p}) {b : G}
    (hb : b ^ p = 1) (x : leaves G) : Commute b x.1 := by
  have : Fact p.Prime := ⟨by rcases hp with rfl | rfl <;> decide⟩
  let f : Equiv.Perm G := (MulAut.conj b).toEquiv
  have hf (y : G) : f y ∈ leaves G ↔ y ∈ leaves G := by
    rw [hL]
    change orderOf ((MulAut.conj b) y) = 2 * p ↔ orderOf y = 2 * p
    rw [MulEquiv.orderOf_eq]
  let σ := f.subtypePerm hf
  have hpow : f ^ p = 1 := by
    change (MulAut.toPerm G (MulAut.conj b)) ^ p = 1
    rw [← map_pow, ← map_pow, hb, map_one, map_one]
  have hs : σ ^ p = 1 := by
    dsimp [σ]
    simp only [Equiv.Perm.subtypePerm_pow, hpow]
    exact Equiv.ext (fun _ => rfl)
  let F := {y : leaves G // σ y = y}
  have hmod := card_fixed_mod σ hs
  change numLeaves G ≡ Nat.card F [MOD p] at hmod
  have hle : Nat.card F ≤ 4 := by
    have h := Nat.card_le_card_of_injective (fun y : F => y.1) Subtype.val_injective
    change _ ≤ numLeaves G at h
    omega
  let rev : F → F := fun y =>
    ⟨⟨y.1.1⁻¹, inverse_leaf y.1.2⟩, Subtype.ext (by
      change (MulAut.conj b) y.1.1⁻¹ = y.1.1⁻¹
      rw [map_inv]
      exact congrArg Inv.inv (congrArg Subtype.val y.2))⟩
  have hrev : Function.Involutive rev := fun y =>
    Subtype.ext (Subtype.ext (inv_inv y.1.1))
  have hfree : IsEmpty {y : F // rev y = y} := ⟨by
    intro y
    let z := y.1.1.1
    have hz : z⁻¹ = z := congrArg (fun w : F => w.1.1) y.2
    have hz2 : z ^ 2 = 1 := by
      calc
        z ^ 2 = z⁻¹ * z := by rw [hz, pow_two]
        _ = 1 := inv_mul_cancel z
    have h := orderOf_dvd_of_pow_eq_one hz2
    have ho : orderOf z = 2 * p := by
      have hm : z ∈ leaves G := y.1.1.2
      have hm' : z ∈ {x : G | orderOf x = 2 * p} := hL ▸ hm
      exact hm'
    rw [ho] at h
    rcases hp with rfl | rfl <;> norm_num at h⟩
  have heven := parity_of_involution rev hrev
  rw [@Nat.card_of_isEmpty _ hfree] at heven
  have hcard : Nat.card F = 4 := by
    rw [hn] at hmod
    rcases hp with rfl | rfl <;> exact (by
      have h := hmod
      have h' := heven
      change 4 % _ = Nat.card F % _ at h
      change Nat.card F % 2 = 0 at h'
      omega)
  have hall : Set.univ ⊆ {y : leaves G | σ y = y} := by
    have he := Set.eq_of_subset_of_ncard_le
      (Set.subset_univ {y : leaves G | σ y = y}) (by
        rw [Set.ncard_univ]
        change numLeaves G ≤ Nat.card F
        omega)
    exact he.symm.subset
  have hx : σ x = x := hall (Set.mem_univ x)
  have he : b * x.1 * b⁻¹ = x.1 := congrArg Subtype.val hx
  exact mul_inv_eq_iff_eq_mul.mp he

private lemma classify_mixed {G : Type*} [Group G] [Finite G]
    (hn : numLeaves G = 4) {p : ℕ} (hp : p = 3 ∨ p = 5)
    (hL : leaves G = {x : G | orderOf x = 2 * p}) :
    ∃ U : Subgroup G, U.Normal ∧ Nat.card U = 5 ∧
      Nat.card (Subgroup.centralizer (U : Set G)) = 10 := by
  classical
  have hprime : p.Prime := by rcases hp with rfl | rfl <;> decide
  let : Fact p.Prime := ⟨hprime⟩
  have hp2 : p ≠ 2 := by rcases hp with rfl | rfl <;> decide
  obtain ⟨x, hx⟩ : (leaves G).Nonempty := (Set.ncard_pos (s := leaves G)).mp (by
    change 0 < numLeaves G
    omega)
  have hxo : orderOf x = 2 * p := by simpa only [hL, Set.mem_ofPred_eq] using hx
  let a := x ^ 2
  let t := x ^ p
  have ha : orderOf a = p := by
    rw [show a = x ^ 2 by rfl, orderOf_pow_of_dvd (by decide) (hxo.symm ▸ dvd_mul_right 2 p),
      hxo, Nat.mul_div_cancel_left _ (by decide)]
  have ht : orderOf t = 2 := by
    rw [show t = x ^ p by rfl, orderOf_pow_of_dvd hprime.ne_zero (hxo.symm ▸ dvd_mul_left p 2),
      hxo, Nat.mul_div_cancel _ hprime.pos]
  have hap : a ^ p = 1 := orderOf_dvd_iff_pow_eq_one.mp ha.dvd
  have ha1 : a ≠ 1 := fun h => hprime.ne_one (ha.symm.trans (orderOf_eq_one_iff.mpr h))
  let R : Set G := {b | b ^ p = 1}
  have hcomm (b : G) (hb : b ∈ R) : Commute b x :=
    odd_prime_commutes_leaves hn hp hL hb ⟨x, hx⟩
  have hRle : R.ncard ≤ 5 := by
    have h := Set.ncard_le_ncard_of_injOn (s := R \ {1}) (t := leaves G) (fun b => t * b)
      (by
        rintro b ⟨hb, hb1⟩
        rw [hL]
        change orderOf (t * b) = 2 * p
        rw [((hcomm b hb).pow_right p).symm.orderOf_mul_eq_mul_orderOf_of_coprime
          (by rw [ht, orderOf_eq_prime hb hb1]; exact (Nat.coprime_primes Nat.prime_two hprime).mpr hp2.symm),
          ht, orderOf_eq_prime hb hb1])
      (fun _ _ _ _ e => mul_left_cancel e)
    have hadd := Set.ncard_sdiff_singleton_add_one (s := R) (a := 1) (by simp [R])
    change _ ≤ numLeaves G at h
    omega
  have hRdvd : p ∣ R.ncard := by
    let E := Equiv.mulLeft a
    have hm (b : G) (hb : b ∈ R) : a * b ∈ R := by
      change (a * b) ^ p = 1
      rw [((hcomm b hb).pow_right 2).symm.mul_pow, hap, show b ^ p = 1 from hb, mul_one]
    have he (b : G) : E b ∈ R ↔ b ∈ R := by
      refine ⟨fun h => ?_, hm b⟩
      have h' : Commute a⁻¹ (a * b) := ((hcomm (E b) h).pow_right 2).symm.inv_left
      have hpow : (a⁻¹ * (a * b)) ^ p = 1 := by
        rw [h'.mul_pow, inv_pow, hap, show (a * b) ^ p = 1 from h, inv_one, mul_one]
      change b ^ p = 1
      simpa only [inv_mul_cancel_left] using hpow
    let σ := E.subtypePerm he
    have hσ : σ ^ p = 1 := by
      dsimp [σ, E]
      simp only [Equiv.Perm.subtypePerm_pow, Equiv.pow_mulLeft, hap, Equiv.mulLeft_one]
      exact Equiv.ext (fun _ => rfl)
    have hf : IsEmpty {b : R // σ b = b} := ⟨fun b => ha1 (mul_right_cancel
      (show a * b.1.1 = 1 * b.1.1 from (congrArg Subtype.val b.2).trans (one_mul _).symm))⟩
    have h := card_fixed_mod σ hσ
    rw [@Nat.card_of_isEmpty _ hf] at h
    exact Nat.modEq_zero_iff_dvd.mp h
  let U := Subgroup.zpowers a
  have hU : Nat.card U = p := (Nat.card_zpowers a).trans ha
  have hsub : (U : Set G) ⊆ R := by
    intro u hu
    exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_mem_zpowers hu).trans ha.dvd)
  have hroots : (U : Set G) = R := by
    apply Set.eq_of_subset_of_ncard_le hsub
    change R.ncard ≤ Nat.card U
    rw [hU]
    obtain ⟨k, hk⟩ := hRdvd
    rcases hp with rfl | rfl <;> omega
  have hnormal : U.Normal := ⟨fun b hb g => by
    change g * b * g⁻¹ ∈ (U : Set G)
    rw [hroots]
    change ((MulAut.conj g) b) ^ p = 1
    have hbp : b ^ p = 1 := hsub hb
    rw [← map_pow, hbp, map_one]⟩
  let C := Subgroup.centralizer (U : Set G)
  let T : Set G := {s | s ∈ C ∧ orderOf s = 2}
  let B : Set G := R \ {1}
  have htC : t ∈ C := centralizer_zpowers_iff.mpr ((Commute.refl x).pow_pow p 2)
  have htT : t ∈ T := ⟨htC, ht⟩
  have hB : B.ncard = p - 1 := by
    have h := Set.ncard_sdiff_singleton_add_one (s := R) (a := 1) (by simp [R])
    change B.ncard + 1 = R.ncard at h
    have hu : R.ncard = Nat.card U := congrArg Set.ncard hroots.symm
    omega
  have oddPow {s : G} (hs : orderOf s = 2) : s ^ p = s := by
    rcases hp with rfl | rfl <;> rw [← pow_mod_orderOf s, hs] <;> norm_num
  have cm {s b : G} (hs : s ∈ T) (hb : b ∈ B) : Commute s b := by
    exact (Subgroup.mem_centralizer_iff.mp hs.1 b (hroots.symm ▸ hb.1)).symm
  let prodLeaf : T × B → leaves G := fun ⟨s, b⟩ =>
    ⟨s.1 * b.1, by
      rw [hL]
      change orderOf (s.1 * b.1) = 2 * p
      have hb : orderOf b.1 = p := orderOf_eq_prime b.2.1 b.2.2
      rw [(cm s.2 b.2).orderOf_mul_eq_mul_orderOf_of_coprime
        (by rw [s.2.2, hb]; exact (Nat.coprime_primes Nat.prime_two hprime).mpr hp2.symm), s.2.2, hb]⟩
  have hprod (s : T) (b : B) : (prodLeaf (s, b)).1 ^ p = s.1 := by
    change (s.1 * b.1) ^ p = s.1
    rw [(cm s.2 b.2).mul_pow, oddPow s.2.2, show b.1 ^ p = 1 from b.2.1, mul_one]
  have hinj : Function.Injective prodLeaf := by
    rintro ⟨s, b⟩ ⟨s', b'⟩ he
    have he' := congrArg (fun y : leaves G => y.1 ^ p) he
    rw [hprod, hprod] at he'
    have hss : s = s' := Subtype.ext he'
    subst s'
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel (congrArg Subtype.val he)))
  have hsur : Function.Surjective prodLeaf := by
    intro y
    let s := y.1 ^ p
    have hy : orderOf y.1 = 2 * p := by simpa only [hL, Set.mem_ofPred_eq] using y.2
    have hs : orderOf s = 2 := by
      rw [show s = y.1 ^ p by rfl,
        orderOf_pow_of_dvd hprime.ne_zero (hy.symm ▸ dvd_mul_left p 2),
        hy, Nat.mul_div_cancel _ hprime.pos]
    have hs2 : s ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hs.dvd
    let b := s * y.1
    have hsy : Commute s y.1 := (Commute.refl y.1).pow_left p
    have hb : b ∈ R := by
      change (s * y.1) ^ p = 1
      rw [hsy.mul_pow, oddPow hs]
      change s * s = 1
      rwa [← pow_two]
    have hb1 : b ≠ 1 := by
      intro h
      have he : y.1 = s⁻¹ := eq_inv_of_mul_eq_one_right h
      rw [he, orderOf_inv, hs] at hy
      omega
    have hbo : orderOf b = p := orderOf_eq_prime hb hb1
    have hEq : Subgroup.zpowers b = U := by
      apply SetLike.coe_injective
      have hbU : b ∈ (U : Set G) := hroots.symm ▸ hb
      apply Set.eq_of_subset_of_ncard_le (Subgroup.zpowers_le.mpr hbU)
      change Nat.card U ≤ Nat.card (Subgroup.zpowers b)
      rw [hU, Nat.card_zpowers, hbo]
    have hsC : s ∈ C := by
      change s ∈ Subgroup.centralizer (U : Set G)
      rw [← hEq]
      exact centralizer_zpowers_iff.mpr ((Commute.refl s).mul_right hsy)
    refine ⟨(⟨s, hsC, hs⟩, ⟨b, hb, hb1⟩), Subtype.ext ?_⟩
    change s * (s * y.1) = y.1
    rw [← mul_assoc, ← pow_two, hs2, one_mul]
  have hcount := Nat.card_eq_of_bijective prodLeaf ⟨hinj, hsur⟩
  rw [Nat.card_prod] at hcount
  change T.ncard * B.ncard = numLeaves G at hcount
  rw [hn, hB] at hcount
  have hTpos : 0 < T.ncard := (Set.ncard_pos (s := T)).mpr ⟨t, htT⟩
  have hTodd : T.ncard % 2 = 1 := by
    let Q : Set C := {s | s⁻¹ = s}
    have hσ := parity_of_involution (fun z : C => z⁻¹) inv_inv
    change Nat.card C ≡ Q.ncard [MOD 2] at hσ
    have h2C : 2 ∣ Nat.card C := by
      have hd := orderOf_dvd_natCard (⟨t, htC⟩ : C)
      rwa [Subgroup.orderOf_mk, ht] at hd
    have hq : (Q \ {1}).ncard = T.ncard := by
      apply Set.ncard_congr'
      exact
        ⟨fun s => ⟨s.1.1, s.1.2, by
          rw [orderOf_eq_prime_iff]
          have he : s.1.1⁻¹ = s.1.1 := congrArg Subtype.val s.2.1
          refine ⟨?_, fun h => s.2.2 (Subtype.ext h)⟩
          calc
            s.1.1 ^ 2 = s.1.1⁻¹ * s.1.1 := by rw [he, pow_two]
            _ = 1 := inv_mul_cancel _⟩,
         fun s => ⟨⟨s.1, s.2.1⟩, Subtype.ext (by
           have h := pow_orderOf_eq_one s.1
           rw [s.2.2, pow_two] at h
           exact inv_eq_of_mul_eq_one_right h),
           fun h => (by
             have he : s.1 = 1 := congrArg Subtype.val h
             have ho := s.2.2
             simp [he] at ho)⟩,
         fun _ => rfl, fun _ => rfl⟩
    have h := Set.ncard_sdiff_singleton_add_one (s := Q) (a := 1) (by simp [Q])
    rw [hq] at h
    change Nat.card C % 2 = Q.ncard % 2 at hσ
    rw [Nat.mod_eq_zero_of_dvd h2C] at hσ
    omega
  have hp5 : p = 5 := by rcases hp with rfl | rfl <;> omega
  have hT1 : T.ncard = 1 := by rw [hp5] at hcount; omega
  have hTeq : T = {t} := by
    obtain ⟨s, hs⟩ := Set.ncard_eq_one.mp hT1
    have he : t = s := by simpa [hs] using htT
    simpa [he] using hs
  let K := Subgroup.zpowers x
  have hK : Nat.card K = 10 := by
    change Nat.card (Subgroup.zpowers x) = 10
    rw [Nat.card_zpowers, hxo, hp5]
  have hKC : K ≤ C := Subgroup.zpowers_le.mpr
    (centralizer_zpowers_iff.mpr ((Commute.refl x).pow_right 2))
  have hTK : t ∈ K := Subgroup.npow_mem_zpowers x p
  have hx1 : x ≠ 1 := by
    rintro rfl
    rcases hp with rfl | rfl <;> norm_num at hxo
  have hsupp := (leaf_iff hx1).mp hx
  have hLK : leaves G ⊆ K := by
    have hset : {y : G | y ∈ K ∧ orderOf y = 2 * p} = leaves G := by
      apply Set.eq_of_subset_of_ncard_le (fun y hy => by rw [hL]; exact hy.2)
      change numLeaves G ≤ _
      rw [order_set_card x (hxo.symm ▸ dvd_rfl), hn, hp5]
      decide
    intro y hy
    exact (hset.symm ▸ hy).1
  have heven_mem {y : G} (hy : y ∈ C) (he : 2 ∣ orderOf y) : y ∈ K := by
    by_cases hd : p ∣ orderOf y
    · have hmul : 2 * p ∣ orderOf y :=
        (Nat.coprime_primes Nat.prime_two hprime).mpr hp2.symm |>.mul_dvd_of_dvd_of_dvd he hd
      have h : y ∈ leaves G := by
        apply (leaf_iff (fun h => by simp [h] at he)).mpr
        intro q hq hqG
        exact (hxo ▸ hsupp q hq hqG).trans hmul
      exact hLK h
    · have hca := centralizer_zpowers_iff.mp hy
      have ho : orderOf (y * a) = orderOf y * p := by
        rw [hca.orderOf_mul_eq_mul_orderOf_of_coprime (by
          rw [ha, Nat.coprime_comm, hprime.coprime_iff_not_dvd]; exact hd), ha]
      have h : y * a ∈ leaves G := by
        apply (leaf_iff (fun h => by rw [h, orderOf_one] at ho; rcases hp with rfl | rfl <;> omega)).mpr
        intro q hq hqG
        rw [ho]
        exact (hxo ▸ hsupp q hq hqG).trans (mul_dvd_mul_right he p)
      have hyo : orderOf y = 2 := by
        rw [hL] at h
        change orderOf (y * a) = 2 * p at h
        rw [ho] at h
        exact Nat.eq_of_mul_eq_mul_right hprime.pos h
      have hyT : y ∈ T := ⟨hy, hyo⟩
      rw [hTeq, Set.mem_singleton_iff] at hyT
      simpa [hyT] using hTK
  have hCK : C ≤ K := by
    intro y hy
    by_cases he : 2 ∣ orderOf y
    · exact heven_mem hy he
    have hconj : y * t * y⁻¹ ∈ T := by
      refine ⟨C.mul_mem (C.mul_mem hy htC) (C.inv_mem hy), ?_⟩
      change orderOf ((MulAut.conj y) t) = 2
      rwa [MulEquiv.orderOf_eq]
    rw [hTeq, Set.mem_singleton_iff] at hconj
    have hcomm : Commute y t := mul_inv_eq_iff_eq_mul.mp hconj
    have ho := hcomm.orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [ht, Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]; exact he)
    have hty := heven_mem (C.mul_mem hy htC) (by rw [ho, ht]; exact dvd_mul_left _ _)
    simpa using K.mul_mem hty (K.inv_mem hTK)
  refine ⟨U, hnormal, hU.trans hp5, ?_⟩
  change Nat.card C = 10
  rwa [le_antisymm hCK hKC]

private lemma four_of_centralizer {G : Type*} [Group G] [Finite G]
    (U : Subgroup G) [U.Normal] (hU : Nat.card U = 5)
    (hC : Nat.card (Subgroup.centralizer (U : Set G)) = 10) : numLeaves G = 4 := by
  classical
  let C := Subgroup.centralizer (U : Set G)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : IsCyclic U := isCyclic_of_prime_card hU
  let ρ := MulAut.conjNormal (H := U)
  have haut : Nat.card (MulAut U) = 4 := by
    rw [IsCyclic.card_mulAut, hU]
    decide
  have hker (b : G) : ρ b = 1 ↔ b ∈ C := by
    change ρ b = 1 ↔ b ∈ Subgroup.centralizer (U : Set G)
    rw [Subgroup.mem_centralizer_iff]
    constructor
    · intro h a ha
      have he := congrArg (fun f : MulAut U => ((f ⟨a, ha⟩ : U) : G)) h
      change b * a * b⁻¹ = a at he
      exact (mul_inv_eq_iff_eq_mul.mp he).symm
    · intro h
      apply MulEquiv.ext
      intro a
      apply Subtype.ext
      change b * (a : G) * b⁻¹ = (a : G)
      exact mul_inv_eq_iff_eq_mul.mpr (h a a.2).symm
  have hodd {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) {b : G} (hb : orderOf b = q) :
      b ∈ C := by
    apply (hker b).mp
    apply orderOf_eq_one_iff.mp
    have hd1 := orderOf_map_dvd ρ b
    have hd2 := orderOf_dvd_natCard (ρ b)
    rw [hb] at hd1
    rw [haut] at hd2
    rcases (Nat.dvd_prime hq).mp hd1 with h | h
    · exact h
    · rw [h] at hd2
      exact (hq2 (prime_divisors hq Nat.prime_two (k := 2) hd2)).elim
  have hsupp (q : ℕ) (hq : q.Prime) (hd : q ∣ Nat.card G) : q = 2 ∨ q = 5 := by
    by_cases hq2 : q = 2
    · exact Or.inl hq2
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' q hd
    have h := orderOf_dvd_natCard (⟨b, hodd hq hq2 hb⟩ : C)
    rw [Subgroup.orderOf_mk, hb, show Nat.card C = 10 from hC] at h
    exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp
      ((hq.dvd_mul.mp (show q ∣ 2 * 5 from h)).resolve_left
        (fun hd2 => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd2))))
  obtain ⟨a, ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := U)
  have hao : orderOf (a : G) = 5 := (Subgroup.orderOf_coe a).trans (ha.trans hU)
  have hgen : Subgroup.zpowers (a : G) = U := by
    apply SetLike.coe_injective
    apply Set.eq_of_subset_of_ncard_le (Subgroup.zpowers_le.mpr a.2)
    change Nat.card U ≤ Nat.card (Subgroup.zpowers (a : G))
    rw [hU, Nat.card_zpowers, hao]
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := C) 2
    (show 2 ∣ Nat.card C from hC.symm ▸ (by decide : 2 ∣ 10))
  have ht' : orderOf (t : G) = 2 := (Subgroup.orderOf_coe t).trans ht
  have hcomm : Commute (t : G) (a : G) := (Subgroup.mem_centralizer_iff.mp t.2 a a.2).symm
  let x := (t : G) * (a : G)
  have hx : orderOf x = 10 := by
    change orderOf ((t : G) * (a : G)) = 10
    rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ht', hao]; decide), ht', hao]
  have haC : (a : G) ∈ C := by
    change (a : G) ∈ Subgroup.centralizer (U : Set G)
    rw [← congrArg (fun H : Subgroup G => (H : Set G)) hgen]
    exact centralizer_zpowers_iff.mpr (Commute.refl _)
  have hK : Subgroup.zpowers x = C := by
    apply SetLike.coe_injective
    apply Set.eq_of_subset_of_ncard_le (Subgroup.zpowers_le.mpr (C.mul_mem t.2 haC))
    change Nat.card C ≤ Nat.card (Subgroup.zpowers x)
    rw [Nat.card_zpowers, hx, show Nat.card C = 10 from hC]
  have h5mem {b : G} (hb : orderOf b = 5) : b ∈ U := by
    have hbC := hodd (by decide : Nat.Prime 5) (by decide) hb
    let S : Set G := {y | y ∈ Subgroup.zpowers x ∧ orderOf y = 5}
    have hS : S.ncard = 4 := by
      change {y : G | y ∈ Subgroup.zpowers x ∧ orderOf y = 5}.ncard = 4
      rw [order_set_card x (hx.symm ▸ (by decide : 5 ∣ 10))]
      decide
    have hsub : (U : Set G) \ {1} ⊆ S := by
      rintro y ⟨hy, hy1⟩
      refine ⟨hK.symm ▸ ?_, ?_⟩
      · have hc : Subgroup.zpowers (a : G) ≤ C := Subgroup.zpowers_le.mpr haC
        exact hc (hgen.symm ▸ hy)
      · have hd := orderOf_dvd_natCard (⟨y, hy⟩ : U)
        rw [Subgroup.orderOf_mk, hU] at hd
        exact ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd).resolve_left
          (fun h => hy1 (orderOf_eq_one_iff.mp h))
    have he := Set.eq_of_subset_of_ncard_le hsub (by
      have h := Set.ncard_sdiff_singleton_add_one (s := (U : Set G)) (a := 1) U.one_mem
      change _ + 1 = Nat.card U at h
      omega)
    have hbS : b ∈ S := ⟨hK.symm ▸ hbC, hb⟩
    exact (he.symm ▸ hbS).1
  have hsmall : 2 < Nat.card G := by
    have h : orderOf x ≤ Nat.card G := orderOf_le_card
    omega
  have hr : leaves G = {y : G | y ∈ Subgroup.zpowers x ∧ orderOf y = 10} := by
    ext y
    constructor
    · intro hy
      have hy1 : y ≠ 1 := fun h => one_not_leaf hsmall (h ▸ hy)
      have h := (leaf_iff hy1).mp hy
      have hd10 : 10 ∣ Nat.card G := hx ▸ orderOf_dvd_natCard x
      have h2 := h 2 Nat.prime_two ((by decide : 2 ∣ 10).trans hd10)
      have h5 := h 5 (by decide) ((by decide : 5 ∣ 10).trans hd10)
      let b := y ^ (orderOf y / 5)
      have hb : orderOf b = 5 := orderOf_pow_orderOf_div (orderOf_pos y).ne' h5
      have hbU := h5mem hb
      have he : Subgroup.zpowers b = U := by
        apply SetLike.coe_injective
        apply Set.eq_of_subset_of_ncard_le (Subgroup.zpowers_le.mpr hbU)
        change Nat.card U ≤ Nat.card (Subgroup.zpowers b)
        rw [hU, Nat.card_zpowers, hb]
      have hyC : y ∈ C := by
        change y ∈ Subgroup.centralizer (U : Set G)
        rw [← he]
        exact centralizer_zpowers_iff.mpr ((Commute.refl y).pow_right _)
      have hd := orderOf_dvd_natCard (⟨y, hyC⟩ : C)
      rw [Subgroup.orderOf_mk, show Nat.card C = 10 from hC] at hd
      exact ⟨hK.symm ▸ hyC, Nat.dvd_antisymm hd
        ((by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd h2 h5)⟩
    · rintro ⟨_, hy⟩
      have hy1 : y ≠ 1 := by rintro rfl; norm_num at hy
      apply (leaf_iff hy1).mpr
      intro q hq hd
      rw [hy]
      rcases hsupp q hq hd with rfl | rfl <;> decide
  change (leaves G).ncard = 4
  rw [hr, order_set_card x (hx.symm ▸ dvd_rfl)]
  decide

private lemma four_leaves {G : Type*} [Group G] [Finite G] :
    numLeaves G = 4 ↔ Nat.card G = 5 ∨
      ∃ U : Subgroup G, U.Normal ∧ Nat.card U = 5 ∧
        Nat.card (Subgroup.centralizer (U : Set G)) = 10 := by
  constructor
  · intro hn
    have hc : 2 < Nat.card G := by
      have h := Set.ncard_le_card (leaves G)
      change numLeaves G ≤ _ at h
      omega
    obtain ⟨x, hx⟩ : (leaves G).Nonempty := (Set.ncard_pos (s := leaves G)).mp (by
      change 0 < numLeaves G
      omega)
    have hx1 : x ≠ 1 := fun h => one_not_leaf hc (h ▸ hx)
    have hs := (leaf_iff hx1).mp hx
    have finish {p k : ℕ} (hp : p.Prime) (ho : orderOf x = p ^ k) : Nat.card G = 5 := by
      have h := leaf_count_of_prime_support hc hp (fun q hq hd => prime_divisors hq hp (ho ▸ hs q hq hd))
      omega
    have mixed {p : ℕ} (hp : p = 3 ∨ p = 5) (ho : orderOf x = 2 * p) :
        ∃ U : Subgroup G, U.Normal ∧ Nat.card U = 5 ∧
          Nat.card (Subgroup.centralizer (U : Set G)) = 10 := by
      have hprime : p.Prime := by rcases hp with rfl | rfl <;> decide
      have hd : 2 * p ∣ Nat.card G := ho ▸ orderOf_dvd_natCard x
      apply classify_mixed hn hp (leaves_two_primes hc hn hp
        ((dvd_mul_right 2 p).trans hd) ((dvd_mul_left p 2).trans hd) ?_)
      intro q hq hqd
      have hh : q ∣ 2 * p := ho ▸ hs q hq hqd
      exact (hq.dvd_mul.mp hh).imp
        (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
        (Nat.prime_dvd_prime_iff_eq hq hprime).mp
    rcases small_leaf_order hc hn.le hx with ho | ho | ho | ho | ho | ho | ho
    · exact Or.inl (finish (k := 1) Nat.prime_two ho)
    · exact Or.inl (finish (k := 1) (by decide : Nat.Prime 3) ho)
    · exact Or.inl (finish (k := 2) Nat.prime_two ho)
    · exact Or.inl (finish (k := 1) (by decide : Nat.Prime 5) ho)
    · exact Or.inr (mixed (p := 3) (Or.inl rfl) ho)
    · exact Or.inl (finish (k := 3) Nat.prime_two ho)
    · exact Or.inr (mixed (p := 5) (Or.inr rfl) ho)
  · rintro (h | ⟨U, hnormal, hU, hC⟩)
    · have hh := leaf_count_of_prime_support (by omega : 2 < Nat.card G)
        (by decide : Nat.Prime 5) (card_prime_support (by decide : Nat.Prime 5) (k := 1) h)
      omega
    · let : U.Normal := hnormal
      exact four_of_centralizer U hU hC

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_295162.main := by
  intro G _ _
  exact ⟨OMA.three_leaves, OMA.four_leaves⟩

