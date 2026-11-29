import OMAStatements.S_oeis_a398282
import Mathlib

namespace OMA.Proof_oeis_a398282

open OMA.S_oeis_a398282

/-- For any odd positive `m`, `m` and `2 * m` are distinct, share the same totient,
and have isomorphic unit groups `(ZMod m)ˣ ≃* (ZMod (2 * m))ˣ`. -/
private lemma pair_of_odd {m : ℕ} (_hm_pos : 0 < m) (hm_odd : m % 2 = 1) :
    m ≠ 2 * m ∧ Nat.totient (2 * m) = Nat.totient m ∧
      Nonempty ((ZMod m)ˣ ≃* (ZMod (2 * m))ˣ) := by
  have hcop : Nat.Coprime 2 m := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hm_odd)
  refine ⟨by omega, ?_, ?_⟩
  · rw [Nat.totient_mul hcop, Nat.totient_two, one_mul]
  · let eCRT : ZMod (2 * m) ≃+* ZMod 2 × ZMod m := ZMod.chineseRemainder hcop
    let eU : (ZMod (2 * m))ˣ ≃* (ZMod 2)ˣ × (ZMod m)ˣ :=
      (Units.mapEquiv eCRT.toMulEquiv).trans MulEquiv.prodUnits
    have hZ2 : ∀ u : (ZMod 2)ˣ, u = 1 := by
      intro u
      ext
      fin_cases u
      rfl
    let eDrop : (ZMod 2)ˣ × (ZMod m)ˣ ≃* (ZMod m)ˣ :=
      { toFun := Prod.snd
        invFun := fun y => (1, y)
        left_inv := fun ⟨x, y⟩ => Prod.ext (hZ2 x).symm rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    exact ⟨(eU.trans eDrop).symm⟩

/-- Every finite cyclic commutative group of cardinality `n > 0` is isomorphic to
`Multiplicative (ZMod n)`. -/
private lemma cyclic_mulEquiv_zmod {H : Type*} [CommGroup H] [Fintype H] [IsCyclic H]
    {n : ℕ} (hn : 0 < n) (hcard : Fintype.card H = n) :
    Nonempty (H ≃* Multiplicative (ZMod n)) := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
  have hord : orderOf g = n := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
  let f : Multiplicative (ZMod n) →* H :=
    { toFun := fun x => g ^ (Multiplicative.toAdd x).val
      map_one' := by simp
      map_mul' := fun x y => by
        change g ^ ((Multiplicative.toAdd x + Multiplicative.toAdd y : ZMod n).val) =
          g ^ (Multiplicative.toAdd x).val * g ^ (Multiplicative.toAdd y).val
        rw [ZMod.val_add, ← pow_add]
        have hmod := pow_mod_orderOf g ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val)
        rwa [hord] at hmod }
  have hinj : Function.Injective f := by
    intro x y hxy
    have h1 : g ^ (Multiplicative.toAdd x).val = g ^ (Multiplicative.toAdd y).val := hxy
    have hmod : (Multiplicative.toAdd x).val ≡ (Multiplicative.toAdd y).val [MOD n] := by
      have h := pow_inj_mod.mp h1
      rwa [hord] at h
    have hlt1 : (Multiplicative.toAdd x).val < n := ZMod.val_lt _
    have hlt2 : (Multiplicative.toAdd y).val < n := ZMod.val_lt _
    have hval : (Multiplicative.toAdd x).val = (Multiplicative.toAdd y).val := by
      have : (Multiplicative.toAdd x).val % n = (Multiplicative.toAdd y).val % n := hmod
      rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at this
    exact Multiplicative.toAdd.injective (ZMod.val_injective n hval)
  have hcard_eq : Fintype.card (Multiplicative (ZMod n)) = Fintype.card H := by
    rw [Fintype.card_multiplicative, ZMod.card, hcard]
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard_eq⟩
  exact ⟨(MulEquiv.ofBijective f hbij).symm⟩

private def mulProdEquiv (A B : Type*) [Add A] [Add B] :
    Multiplicative (A × B) ≃* Multiplicative A × Multiplicative B where
  toFun x := (Multiplicative.ofAdd (Multiplicative.toAdd x).1,
    Multiplicative.ofAdd (Multiplicative.toAdd x).2)
  invFun xy := Multiplicative.ofAdd (Multiplicative.toAdd xy.1, Multiplicative.toAdd xy.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- For distinct primes `F = 2^a + 1`, `G = 2^b + 1` and odd prime `p` with
`qF = p * 2^a + 1` and `qG = p * 2^b + 1` both prime, we have
`(ZMod (G * qF))ˣ ≃* (ZMod (F * qG))ˣ`. -/
private lemma units_equiv_swap {p a b : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (_ha : 0 < a) (_hb : 0 < b)
    (hF : (2 ^ a + 1).Prime) (hG : (2 ^ b + 1).Prime)
    (hqF : (p * 2 ^ a + 1).Prime) (hqG : (p * 2 ^ b + 1).Prime) :
    Nonempty ((ZMod ((2 ^ b + 1) * (p * 2 ^ a + 1)))ˣ ≃*
      (ZMod ((2 ^ a + 1) * (p * 2 ^ b + 1)))ˣ) := by
  let F := 2 ^ a + 1
  let G := 2 ^ b + 1
  let qF := p * 2 ^ a + 1
  let qG := p * 2 ^ b + 1
  have : Fact F.Prime := ⟨hF⟩
  have : Fact G.Prime := ⟨hG⟩
  have : Fact qF.Prime := ⟨hqF⟩
  have : Fact qG.Prime := ⟨hqG⟩
  have hcop_G_qF : Nat.Coprime G qF := by
    refine (Nat.coprime_primes hG hqF).mpr ?_
    intro hEq
    have h1 : 2 ^ b = p * 2 ^ a := by omega
    have hpdvd : p ∣ 2 ^ b := ⟨2 ^ a, h1⟩
    have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow hpdvd
    have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    omega
  have hcop_F_qG : Nat.Coprime F qG := by
    refine (Nat.coprime_primes hF hqG).mpr ?_
    intro hEq
    have h1 : 2 ^ a = p * 2 ^ b := by omega
    have hpdvd : p ∣ 2 ^ a := ⟨2 ^ b, h1⟩
    have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow hpdvd
    have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    omega
  have hcop_pa : Nat.Coprime p (2 ^ a) :=
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hp_odd)).pow_right a
  have hcop_pb : Nat.Coprime p (2 ^ b) :=
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hp_odd)).pow_right b
  have hcardF : Fintype.card (ZMod F)ˣ = 2 ^ a := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hF]; exact Nat.add_sub_cancel _ 1
  have hcardG : Fintype.card (ZMod G)ˣ = 2 ^ b := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hG]; exact Nat.add_sub_cancel _ 1
  have hcardqF : Fintype.card (ZMod qF)ˣ = p * 2 ^ a := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hqF]; exact Nat.add_sub_cancel _ 1
  have hcardqG : Fintype.card (ZMod qG)ˣ = p * 2 ^ b := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hqG]; exact Nat.add_sub_cancel _ 1
  obtain ⟨eF⟩ := cyclic_mulEquiv_zmod (H := (ZMod F)ˣ) (by positivity) hcardF
  obtain ⟨eG⟩ := cyclic_mulEquiv_zmod (H := (ZMod G)ˣ) (by positivity) hcardG
  obtain ⟨eqF⟩ := cyclic_mulEquiv_zmod (H := (ZMod qF)ˣ) (Nat.mul_pos hp.pos (by positivity)) hcardqF
  obtain ⟨eqG⟩ := cyclic_mulEquiv_zmod (H := (ZMod qG)ˣ) (Nat.mul_pos hp.pos (by positivity)) hcardqG
  let eSplitA : Multiplicative (ZMod (p * 2 ^ a)) ≃*
      Multiplicative (ZMod p) × Multiplicative (ZMod (2 ^ a)) :=
    (AddEquiv.toMultiplicative (ZMod.chineseRemainder hcop_pa).toAddEquiv).trans
      (mulProdEquiv _ _)
  let eSplitB : Multiplicative (ZMod (p * 2 ^ b)) ≃*
      Multiplicative (ZMod p) × Multiplicative (ZMod (2 ^ b)) :=
    (AddEquiv.toMultiplicative (ZMod.chineseRemainder hcop_pb).toAddEquiv).trans
      (mulProdEquiv _ _)
  let eL : (ZMod (G * qF))ˣ ≃*
      Multiplicative (ZMod (2 ^ b)) × (Multiplicative (ZMod p) × Multiplicative (ZMod (2 ^ a))) :=
    (Units.mapEquiv (ZMod.chineseRemainder hcop_G_qF).toMulEquiv).trans
      (MulEquiv.prodUnits.trans (MulEquiv.prodCongr eG (eqF.trans eSplitA)))
  let eR : (ZMod (F * qG))ˣ ≃*
      Multiplicative (ZMod (2 ^ a)) × (Multiplicative (ZMod p) × Multiplicative (ZMod (2 ^ b))) :=
    (Units.mapEquiv (ZMod.chineseRemainder hcop_F_qG).toMulEquiv).trans
      (MulEquiv.prodUnits.trans (MulEquiv.prodCongr eF (eqG.trans eSplitB)))
  let eSwap :
      Multiplicative (ZMod (2 ^ b)) × (Multiplicative (ZMod p) × Multiplicative (ZMod (2 ^ a))) ≃*
      Multiplicative (ZMod (2 ^ a)) × (Multiplicative (ZMod p) × Multiplicative (ZMod (2 ^ b))) :=
    { toFun := fun ⟨x, y, z⟩ => (z, y, x)
      invFun := fun ⟨z, y, x⟩ => (x, y, z)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl
      map_mul' := fun _ _ => rfl }
  exact ⟨(eL.trans eSwap).trans eR.symm⟩

/-- Binary product of Fermat primes `{3, 5, 17, 257, 65537}` producing any `2^k` for `k < 32`. -/
private def fermatProd (k : ℕ) : ℕ :=
  (if k % 2 = 1 then 3 else 1) *
  (if (k / 2) % 2 = 1 then 5 else 1) *
  (if (k / 4) % 2 = 1 then 17 else 1) *
  (if (k / 8) % 2 = 1 then 257 else 1) *
  (if (k / 16) % 2 = 1 then 65537 else 1)

private lemma fermatProd_props (k : ℕ) (hk : k < 32) :
    fermatProd k % 2 = 1 ∧ 0 < fermatProd k ∧ Nat.totient (fermatProd k) = 2 ^ k ∧
    fermatProd k ∣ 3 * 5 * 17 * 257 * 65537 := by
  have hp3 : Nat.Prime 3 := by norm_num
  have hp5 : Nat.Prime 5 := by norm_num
  have hp17 : Nat.Prime 17 := by norm_num
  have hp257 : Nat.Prime 257 := by norm_num
  have hp65537 : Nat.Prime 65537 := by norm_num
  let f0 := if k % 2 = 1 then 3 else 1
  let f1 := if (k / 2) % 2 = 1 then 5 else 1
  let f2 := if (k / 4) % 2 = 1 then 17 else 1
  let f3 := if (k / 8) % 2 = 1 then 257 else 1
  let f4 := if (k / 16) % 2 = 1 then 65537 else 1
  have hodd : f0 % 2 = 1 ∧ f1 % 2 = 1 ∧ f2 % 2 = 1 ∧ f3 % 2 = 1 ∧ f4 % 2 = 1 := by
    dsimp [f0, f1, f2, f3, f4]; split_ifs <;> decide
  have hpos : 0 < f0 ∧ 0 < f1 ∧ 0 < f2 ∧ 0 < f3 ∧ 0 < f4 := by
    dsimp [f0, f1, f2, f3, f4]; split_ifs <;> decide
  have hdvd : f0 ∣ 3 ∧ f1 ∣ 5 ∧ f2 ∣ 17 ∧ f3 ∣ 257 ∧ f4 ∣ 65537 := by
    dsimp [f0, f1, f2, f3, f4]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (split_ifs <;> decide)
  have hcop01 : Nat.Coprime f0 f1 :=
    Nat.Coprime.coprime_dvd_left hdvd.1 (Nat.Coprime.coprime_dvd_right hdvd.2.1 (by decide))
  have hcop012 : Nat.Coprime (f0 * f1) f2 :=
    Nat.Coprime.coprime_dvd_left (mul_dvd_mul hdvd.1 hdvd.2.1)
      (Nat.Coprime.coprime_dvd_right hdvd.2.2.1 (by decide))
  have hcop0123 : Nat.Coprime (f0 * f1 * f2) f3 :=
    Nat.Coprime.coprime_dvd_left (mul_dvd_mul (mul_dvd_mul hdvd.1 hdvd.2.1) hdvd.2.2.1)
      (Nat.Coprime.coprime_dvd_right hdvd.2.2.2.1 (by decide))
  have hcop01234 : Nat.Coprime (f0 * f1 * f2 * f3) f4 :=
    Nat.Coprime.coprime_dvd_left
      (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul hdvd.1 hdvd.2.1) hdvd.2.2.1) hdvd.2.2.2.1)
      (Nat.Coprime.coprime_dvd_right hdvd.2.2.2.2 (by decide))
  have ht0 : Nat.totient f0 = 2 ^ (k % 2) := by
    dsimp [f0]; rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h, Nat.totient_prime hp3]
  have ht1 : Nat.totient f1 = 2 ^ (2 * ((k / 2) % 2)) := by
    dsimp [f1]; rcases Nat.mod_two_eq_zero_or_one (k / 2) with h | h <;> simp [h, Nat.totient_prime hp5]
  have ht2 : Nat.totient f2 = 2 ^ (4 * ((k / 4) % 2)) := by
    dsimp [f2]; rcases Nat.mod_two_eq_zero_or_one (k / 4) with h | h <;>
      simp [h, Nat.totient_prime hp17]
  have ht3 : Nat.totient f3 = 2 ^ (8 * ((k / 8) % 2)) := by
    dsimp [f3]; rcases Nat.mod_two_eq_zero_or_one (k / 8) with h | h <;>
      simp [h, Nat.totient_prime hp257]
  have ht4 : Nat.totient f4 = 2 ^ (16 * ((k / 16) % 2)) := by
    dsimp [f4]; rcases Nat.mod_two_eq_zero_or_one (k / 16) with h | h <;>
      simp [h, Nat.totient_prime hp65537]
  have htot : Nat.totient (f0 * f1 * f2 * f3 * f4) = 2 ^ k := by
    rw [Nat.totient_mul hcop01234, Nat.totient_mul hcop0123, Nat.totient_mul hcop012,
      Nat.totient_mul hcop01, ht0, ht1, ht2, ht3, ht4]
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  refine ⟨?_, ?_, htot, ?_⟩
  · change (f0 * f1 * f2 * f3 * f4) % 2 = 1
    simp [Nat.mul_mod, hodd.1, hodd.2.1, hodd.2.2.1, hodd.2.2.2.1, hodd.2.2.2.2]
  · change 0 < f0 * f1 * f2 * f3 * f4
    have h1 := hpos.1; have h2 := hpos.2.1; have h3 := hpos.2.2.1
    have h4 := hpos.2.2.2.1; have h5 := hpos.2.2.2.2
    positivity
  · exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul hdvd.1 hdvd.2.1)
      hdvd.2.2.1) hdvd.2.2.2.1) hdvd.2.2.2.2

/-- If `q = p * 2^u + 1` is prime with `p` an odd prime and `u ≥ 1`, then for any `r` with
`u ≤ r < u + 32`, there is an odd `m` with `φ(m) = p * 2^r` (hence a pair `(m, 2m)`). -/
private lemma pair_of_prime_q {p u r : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hu : 1 ≤ u) (hq : (p * 2 ^ u + 1).Prime) (hur : u ≤ r) (hrlt : r < u + 32) :
    ∃ m n : ℕ, m ≠ n ∧ Nat.totient m = p * 2 ^ r ∧
      Nat.totient n = p * 2 ^ r ∧ Nonempty ((ZMod m)ˣ ≃* (ZMod n)ˣ) := by
  let q := p * 2 ^ u + 1
  have hfp := fermatProd_props (r - u) (by omega)
  have hcop : Nat.Coprime q (fermatProd (r - u)) := by
    refine Nat.Coprime.coprime_dvd_right hfp.2.2.2 ?_
    have hne : ∀ f ∈ ({3, 5, 17, 257, 65537} : Finset ℕ), q ≠ f := by
      intro f hf hEq
      have hdiv : p ∣ f - 1 := by
        refine ⟨2 ^ u, ?_⟩
        have : q - 1 = p * 2 ^ u := by omega
        rw [← hEq]; exact this
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      · have : p ∣ 2 := hdiv
        have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this; omega
      · have : p ∣ 2 ^ 2 := hdiv
        have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow this); omega
      · have : p ∣ 2 ^ 4 := hdiv
        have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow this); omega
      · have : p ∣ 2 ^ 8 := hdiv
        have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow this); omega
      · have : p ∣ 2 ^ 16 := hdiv
        have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow this); omega
    have hc3 : Nat.Coprime q 3 := (Nat.coprime_primes hq (by norm_num)).mpr (hne 3 (by decide))
    have hc5 : Nat.Coprime q 5 := (Nat.coprime_primes hq (by norm_num)).mpr (hne 5 (by decide))
    have hc17 : Nat.Coprime q 17 := (Nat.coprime_primes hq (by norm_num)).mpr (hne 17 (by decide))
    have hc257 : Nat.Coprime q 257 := (Nat.coprime_primes hq (by norm_num)).mpr (hne 257 (by decide))
    have hc65537 : Nat.Coprime q 65537 := (Nat.coprime_primes hq (by norm_num)).mpr (hne 65537 (by decide))
    exact (((hc3.mul_right hc5).mul_right hc17).mul_right hc257).mul_right hc65537
  let m := q * fermatProd (r - u)
  have hm_pos : 0 < m := Nat.mul_pos hq.pos hfp.2.1
  have hq_odd : q % 2 = 1 := by
    have h2 : 2 ^ u % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
    change (p * 2 ^ u + 1) % 2 = 1
    simp [Nat.add_mod, Nat.mul_mod, h2]
  have hm_odd : m % 2 = 1 := by
    change (q * fermatProd (r - u)) % 2 = 1
    rw [Nat.mul_mod, hq_odd, hfp.1]
  have hm_tot : Nat.totient m = p * 2 ^ r := by
    change Nat.totient (q * fermatProd (r - u)) = p * 2 ^ r
    rw [Nat.totient_mul hcop, Nat.totient_prime hq, hfp.2.2.1]
    have hqsub : q - 1 = p * 2 ^ u := by omega
    rw [hqsub, mul_assoc, ← pow_add, Nat.add_sub_of_le hur]
  obtain ⟨hne, htot2, heq⟩ := pair_of_odd hm_pos hm_odd
  exact ⟨m, 2 * m, hne, hm_tot, htot2.trans hm_tot, heq⟩

private lemma small_fermat_exp {F : ℕ} (hF : SmallFermatPrime F) :
    ∃ i : ℕ, i ≤ 4 ∧ F = 2 ^ (2 ^ i) + 1 := by
  rcases hF with ⟨_, i, rfl, hle⟩
  refine ⟨i, ?_, rfl⟩
  by_contra hgt
  have hi5 : 5 ≤ i := by omega
  have h2i : 32 ≤ 2 ^ i := le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by omega) hi5)
  have hpow : 2 ^ 32 ≤ 2 ^ (2 ^ i) := Nat.pow_le_pow_right (by omega) h2i
  omega

private lemma main_ordered {p i j r : ℕ} (hp : p.Prime) (hi4 : i ≤ 4) (hj4 : j ≤ 4) (hij : i < j)
    (hF : SmallFermatPrime (2 ^ (2 ^ i) + 1)) (hG : SmallFermatPrime (2 ^ (2 ^ j) + 1))
    (hqF : (p * (2 ^ (2 ^ i) + 1 - 1) + 1).Prime) (hqG : (p * (2 ^ (2 ^ j) + 1 - 1) + 1).Prime)
    (hr : 0 < r) (hm0 : ∃ m : ℕ, Nat.totient m = p * 2 ^ r) :
    ∃ m n : ℕ, m ≠ n ∧ Nat.totient m = p * 2 ^ r ∧
      Nat.totient n = p * 2 ^ r ∧ Nonempty ((ZMod m)ˣ ≃* (ZMod n)ˣ) := by
  -- First show p ≠ 2 (hence p is odd)
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    have hj1 : 1 ≤ j := by omega
    have hnot : ¬ (2 * (2 ^ (2 ^ j) + 1 - 1) + 1).Prime := by
      interval_cases j <;> norm_num
    exact hnot hqG
  have hp_odd : p % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · exfalso
      have h2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
        (Nat.dvd_of_mod_eq_zero h)).symm
      exact hp_ne2 h2
    · exact h
  set a := 2 ^ i
  set b := 2 ^ j
  have ha_pos : 1 ≤ a := Nat.one_le_pow i 2 (by omega)
  have hb_pos : 1 ≤ b := Nat.one_le_pow j 2 (by omega)
  have hab : a < b := Nat.pow_lt_pow_right (by omega) hij
  have ha_le8 : a ≤ 8 := by
    have : i ≤ 3 := by omega
    exact le_trans (Nat.pow_le_pow_right (by omega) this) (by decide)
  have hb_le16 : b ≤ 16 := le_trans (Nat.pow_le_pow_right (by omega) hj4) (by decide)
  have hqF' : (p * 2 ^ a + 1).Prime := by simpa [a] using hqF
  have hqG' : (p * 2 ^ b + 1).Prime := by simpa [b] using hqG
  -- Case 1: r ≥ a + b
  by_cases hr_big : a + b ≤ r
  · have heq_swap := units_equiv_swap hp hp_odd ha_pos hb_pos hF.1 hG.1 hqF' hqG'
    let M := (2 ^ b + 1) * (p * 2 ^ a + 1)
    let N := (2 ^ a + 1) * (p * 2 ^ b + 1)
    have hMN_ne : M ≠ N := by
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hpow_lt : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by omega) hab
      have hdiff : M + (p - 1) * (2 ^ b - 2 ^ a) = N := by
        dsimp [M, N]
        zify [show 1 ≤ p by omega, show 2 ^ a ≤ 2 ^ b by omega]
        ring
      have hpos : 0 < (p - 1) * (2 ^ b - 2 ^ a) := Nat.mul_pos (by omega) (by omega)
      omega
    have hcop_G_qF : Nat.Coprime (2 ^ b + 1) (p * 2 ^ a + 1) := by
      refine (Nat.coprime_primes hG.1 hqF').mpr fun hEq => ?_
      have hpdvd : p ∣ 2 ^ b := ⟨2 ^ a, by omega⟩
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpdvd)
      omega
    have hcop_F_qG : Nat.Coprime (2 ^ a + 1) (p * 2 ^ b + 1) := by
      refine (Nat.coprime_primes hF.1 hqG').mpr fun hEq => ?_
      have hpdvd : p ∣ 2 ^ a := ⟨2 ^ b, by omega⟩
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpdvd)
      omega
    have htotM : Nat.totient M = p * 2 ^ (a + b) := by
      dsimp [M]
      rw [Nat.totient_mul hcop_G_qF, Nat.totient_prime hG.1, Nat.totient_prime hqF']
      simp only [Nat.add_sub_cancel]
      rw [pow_add]; ring
    have htotN : Nat.totient N = p * 2 ^ (a + b) := by
      dsimp [N]
      rw [Nat.totient_mul hcop_F_qG, Nat.totient_prime hF.1, Nat.totient_prime hqG']
      simp only [Nat.add_sub_cancel]
      rw [pow_add]; ring
    by_cases hreq : r = a + b
    · subst hreq
      exact ⟨M, N, hMN_ne, htotM, htotN, heq_swap⟩
    · let k := r - (a + b) + 1
      have hk1 : 1 ≤ k := by omega
      have h2a_mod : 2 ^ a % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
      have h2b_mod : 2 ^ b % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
      have hM_odd : M % 2 = 1 := by
        dsimp [M]; simp [Nat.mul_mod, Nat.add_mod, h2a_mod, h2b_mod]
      have hN_odd : N % 2 = 1 := by
        dsimp [N]; simp [Nat.mul_mod, Nat.add_mod, h2a_mod, h2b_mod]
      have hcopM : Nat.Coprime (2 ^ k) M :=
        (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hM_odd)).pow_left k
      have hcopN : Nat.Coprime (2 ^ k) N :=
        (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hN_odd)).pow_left k
      have htot2M : Nat.totient (2 ^ k * M) = p * 2 ^ r := by
        rw [Nat.totient_mul hcopM, Nat.totient_prime_pow Nat.prime_two hk1, htotM]
        have hsub : 2 - 1 = 1 := rfl
        rw [hsub, mul_one]
        have : k - 1 + (a + b) = r := by omega
        calc 2 ^ (k - 1) * (p * 2 ^ (a + b)) = p * (2 ^ (k - 1) * 2 ^ (a + b)) := by ring
          _ = p * 2 ^ (k - 1 + (a + b)) := by rw [← pow_add]
          _ = p * 2 ^ r := by rw [this]
      have htot2N : Nat.totient (2 ^ k * N) = p * 2 ^ r := by
        rw [Nat.totient_mul hcopN, Nat.totient_prime_pow Nat.prime_two hk1, htotN]
        have hsub : 2 - 1 = 1 := rfl
        rw [hsub, mul_one]
        have : k - 1 + (a + b) = r := by omega
        calc 2 ^ (k - 1) * (p * 2 ^ (a + b)) = p * (2 ^ (k - 1) * 2 ^ (a + b)) := by ring
          _ = p * 2 ^ (k - 1 + (a + b)) := by rw [← pow_add]
          _ = p * 2 ^ r := by rw [this]
      obtain ⟨eMN⟩ := heq_swap
      let e1 : (ZMod (2 ^ k * M))ˣ ≃* (ZMod (2 ^ k))ˣ × (ZMod M)ˣ :=
        (Units.mapEquiv (ZMod.chineseRemainder hcopM).toMulEquiv).trans MulEquiv.prodUnits
      let e2 : (ZMod (2 ^ k * N))ˣ ≃* (ZMod (2 ^ k))ˣ × (ZMod N)ˣ :=
        (Units.mapEquiv (ZMod.chineseRemainder hcopN).toMulEquiv).trans MulEquiv.prodUnits
      refine ⟨2 ^ k * M, 2 ^ k * N, ?_, htot2M, htot2N,
        ⟨(e1.trans (MulEquiv.prodCongr (MulEquiv.refl _) eMN)).trans e2.symm⟩⟩
      intro hEq
      exact hMN_ne (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ k) hEq)
  -- Case 2: a ≤ r < a + b (so r < a + 16 < a + 32)
  · by_cases hra : a ≤ r
    · exact pair_of_prime_q hp hp_odd ha_pos hqF' hra (by omega)
    -- Case 3: 1 ≤ r < a (so r < 8)
    · by_cases hp3 : p = 3
      · subst hp3
        exact pair_of_prime_q hp hp_odd (by omega : 1 ≤ 1) (by decide) hr (by omega)
      · by_cases hp5 : p = 5
        · subst hp5
          exact pair_of_prime_q hp hp_odd (by omega : 1 ≤ 1) (by decide) hr (by omega)
        · -- Now p ≥ 7 is prime; extract prime factor q of m₀ with p ∣ φ(q^e)
          obtain ⟨m₀, hm₀⟩ := hm0
          have hm₀_ne0 : m₀ ≠ 0 := by
            rintro rfl; simp at hm₀
            have : 0 < p * 2 ^ r := Nat.mul_pos hp.pos (by positivity)
            omega
          have hpdvd : p ∣ Nat.totient m₀ := ⟨2 ^ r, hm₀⟩
          rw [Nat.totient_eq_prod_factorization hm₀_ne0] at hpdvd
          obtain ⟨q, hq_mem, hq_dvd⟩ :=
            (Nat.Prime.prime hp).dvd_finsetProd_iff (fun q => q ^ (m₀.factorization q - 1) * (q - 1)) |>.mp hpdvd
          have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
          rcases hp.dvd_mul.mp hq_dvd with hpow_dvd | hqm1_dvd
          · -- Branch 1: p ∣ q^(e - 1), so q = p and e ≥ 2, hence (p - 1) ∣ 2^r
            have hqp : p = q :=
              (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp (hp.dvd_of_dvd_pow hpow_dvd)
            subst hqp
            have he2 : 2 ≤ m₀.factorization p := by
              by_contra hlt
              have h1 : m₀.factorization p - 1 = 0 := by omega
              rw [h1, pow_zero] at hpow_dvd
              exact hp.not_dvd_one hpow_dvd
            have hpm1_dvd_tot : p * (p - 1) ∣ Nat.totient m₀ := by
              rw [Nat.totient_eq_prod_factorization hm₀_ne0]
              have hterm : p ^ (m₀.factorization p - 1) * (p - 1) ∣
                  ∏ x ∈ m₀.primeFactors, x ^ (m₀.factorization x - 1) * (x - 1) :=
                Finset.dvd_prod_of_mem _ hq_mem
              have hpe : p ∣ p ^ (m₀.factorization p - 1) := dvd_pow_self p (by omega)
              exact dvd_trans (mul_dvd_mul_right hpe (p - 1)) hterm
            rw [hm₀] at hpm1_dvd_tot
            have hpm1_dvd_2r : p - 1 ∣ 2 ^ r :=
              (Nat.mul_dvd_mul_iff_left hp.pos).mp hpm1_dvd_tot
            obtain ⟨u, hur, hu_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hpm1_dvd_2r
            have hu_lt : u < 8 := by omega
            have hp_eq : p = 2 ^ u + 1 := by have := hp.two_le; omega
            have hu_ge1 : 1 ≤ u := by
              by_contra hu0
              have hu0' : u = 0 := by omega
              rw [hu0', pow_zero] at hp_eq
              omega
            interval_cases u
            · omega
            · omega
            · exfalso; rw [hp_eq] at hp; revert hp; decide
            · -- p = 17: impossible since 17 * (F - 1) + 1 is never prime for F ≤ 65537!
              exfalso
              rw [hp_eq] at hqF
              have hnot : ¬ (17 * (2 ^ (2 ^ i) + 1 - 1) + 1).Prime := by
                interval_cases i <;> norm_num
              exact hnot hqF
            · exfalso; rw [hp_eq] at hp; revert hp; decide
            · exfalso; rw [hp_eq] at hp; revert hp; decide
            · exfalso; rw [hp_eq] at hp; revert hp; decide
          · -- Branch 2: p ∣ (q - 1), and (q - 1) ∣ φ(m₀) = p * 2^r, so q = p * 2^u + 1 with 1 ≤ u ≤ r < 8!
            have hqm1_dvd_tot : q - 1 ∣ Nat.totient m₀ := by
              rw [Nat.totient_eq_prod_factorization hm₀_ne0]
              have hterm : q ^ (m₀.factorization q - 1) * (q - 1) ∣
                  ∏ x ∈ m₀.primeFactors, x ^ (m₀.factorization x - 1) * (x - 1) :=
                Finset.dvd_prod_of_mem _ hq_mem
              exact dvd_trans (dvd_mul_left _ _) hterm
            rw [hm₀] at hqm1_dvd_tot
            obtain ⟨d, hd⟩ := hqm1_dvd
            have hd_dvd : d ∣ 2 ^ r := by
              rw [hd] at hqm1_dvd_tot
              exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hqm1_dvd_tot
            obtain ⟨u, hur, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd_dvd
            have hq_eq : q = p * 2 ^ u + 1 := by have := hq_prime.two_le; omega
            have hu1 : 1 ≤ u := by
              by_contra hu0
              have hu_eq0 : u = 0 := by omega
              rw [hu_eq0, pow_zero, mul_one] at hq_eq
              -- q = p + 1 is even > 2, contradicting q.Prime!
              have hq_even : 2 ∣ q := by omega
              have hq2 : q = 2 :=
                ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq_prime).mp hq_even).symm
              have := hp.two_le
              omega
            rw [hq_eq] at hq_prime
            exact pair_of_prime_q hp hp_odd hu1 hq_prime hur (by omega)

lemma main_proof : ∀ (p F G : ℕ), p.Prime → SmallFermatPrime F →
    SmallFermatPrime G → F ≠ G → (p * (F - 1) + 1).Prime →
    (p * (G - 1) + 1).Prime → ∀ (r : ℕ), 0 < r →
    (∃ m : ℕ, Nat.totient m = p * 2 ^ r) →
    ∃ m n : ℕ, m ≠ n ∧ Nat.totient m = p * 2 ^ r ∧
      Nat.totient n = p * 2 ^ r ∧ Nonempty ((ZMod m)ˣ ≃* (ZMod n)ˣ) := by
  intro p F G hp hF hG hFG hqF hqG r hr hm0
  obtain ⟨i, hi4, rfl⟩ := small_fermat_exp hF
  obtain ⟨j, hj4, rfl⟩ := small_fermat_exp hG
  have hij_ne : i ≠ j := fun h => hFG (by rw [h])
  rcases lt_or_gt_of_ne hij_ne with hij | hji
  · exact main_ordered hp hi4 hj4 hij hF hG hqF hqG hr hm0
  · exact main_ordered hp hj4 hi4 hji hG hF hqG hqF hr hm0

end OMA.Proof_oeis_a398282

theorem OMA.solution : type_of% @OMA.S_oeis_a398282.main :=
  OMA.Proof_oeis_a398282.main_proof
