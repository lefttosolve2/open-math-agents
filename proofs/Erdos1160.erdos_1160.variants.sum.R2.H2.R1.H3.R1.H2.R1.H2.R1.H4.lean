import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H2_R1

namespace M2Aut

variable {G : Type*} [Group G]

def centralLayer (G : Type*) [Group G] : Subgroup G where
  carrier := {x | x ∈ Subgroup.center G ∧ x ^ 2 = 1}
  one_mem' := ⟨Subgroup.one_mem _, one_pow _⟩
  mul_mem' := by
    rintro a b ⟨ha, ha2⟩ ⟨hb, hb2⟩
    have hab : Commute a b := (Subgroup.mem_center_iff.mp ha b).symm
    exact ⟨Subgroup.mul_mem _ ha hb, by rw [hab.mul_pow, ha2, hb2, one_mul]⟩
  inv_mem' := by
    rintro a ⟨ha, ha2⟩
    exact ⟨Subgroup.inv_mem _ ha, by rw [inv_pow, ha2, inv_one]⟩

instance centralLayer_characteristic : (centralLayer G).Characteristic := by
  apply Subgroup.characteristic_iff_le_comap.mpr
  intro e x hx
  change e x ∈ centralLayer G
  refine ⟨Subgroup.characteristic_iff_le_comap.mp
    (inferInstance : (Subgroup.center G).Characteristic) e hx.1, ?_⟩
  rw [← map_pow, hx.2, map_one]

def quotientAut (A : Subgroup G) [A.Characteristic] : MulAut G →* MulAut (G ⧸ A) where
  toFun e := QuotientGroup.congr A A e
    (Subgroup.characteristic_iff_map_eq.mp inferInstance e)
  map_one' := by
    apply MulEquiv.ext
    intro q
    induction q using QuotientGroup.induction_on with
    | H g => rfl
  map_mul' e f := by
    apply MulEquiv.ext
    intro q
    induction q using QuotientGroup.induction_on with
    | H g => rfl

def layerMap (A : Subgroup G) [A.Characteristic] :
    MulAut G →* MulAut A × MulAut (G ⧸ A) :=
  (MulAut.characteristic A).prod (quotientAut A)

lemma layer_injective (A : Subgroup G) [A.Characteristic]
    (ha2 : ∀ a ∈ A, a ^ 2 = 1) (p : ℕ) (hcop : Nat.Coprime 2 p)
    (H : Subgroup (MulAut G)) (hH : IsPGroup p H) :
    Function.Injective ((layerMap A).comp H.subtype) := by
  let f := (layerMap A).comp H.subtype
  have hk (s : H) (hs : f s = 1) : s = 1 := by
    have hr := congrArg Prod.fst hs
    have hq := congrArg Prod.snd hs
    change (MulAut.characteristic A) s.val = 1 at hr
    change quotientAut A s.val = 1 at hq
    have hfix (a : G) (ha : a ∈ A) : s.val a = a := by
      have h := congrArg (fun e : MulAut A => (e ⟨a, ha⟩).val) hr
      exact h
    have hs2 : s.val ^ 2 = 1 := by
      apply MulEquiv.ext
      intro g
      change s.val (s.val g) = g
      have hqg := congrArg (fun e : MulAut (G ⧸ A) => e ((QuotientGroup.mk' A) g)) hq
      change (QuotientGroup.mk' A) (s.val g) = (QuotientGroup.mk' A) g at hqg
      let a : G := g⁻¹ * s.val g
      have ha : a ∈ A := by
        apply (QuotientGroup.eq_one_iff a).mp
        change (QuotientGroup.mk' A) (g⁻¹ * s.val g) = 1
        rw [map_mul, map_inv, hqg, inv_mul_cancel]
      have he : s.val g = g * a := by dsimp [a]; group
      calc
        s.val (s.val g) = s.val (g * a) := congrArg s.val he
        _ = s.val g * a := by rw [map_mul, hfix a ha]
        _ = g * (a * a) := by rw [he, mul_assoc]
        _ = g := by rw [← pow_two, ha2 a ha, mul_one]
    have hsH : s ^ 2 = 1 := Subtype.ext hs2
    obtain ⟨k, hkp⟩ := hH s
    have hd : orderOf s ∣ Nat.gcd 2 (p ^ k) :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hsH) (orderOf_dvd_of_pow_eq_one hkp)
    rw [(hcop.pow_right k).gcd_eq_one] at hd
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd)
  intro x y hxy
  have he : f (x * y⁻¹) = 1 := by
    rw [map_mul, map_inv, hxy, mul_inv_cancel]
  exact mul_inv_eq_one.mp (hk (x * y⁻¹) he)

end M2Aut


open scoped BigOperators

namespace M2Aut

def Pair (p r : ℕ) : Prop := (p = 3 ∧ r = 2) ∨ (p = 5 ∧ r = 4) ∨ (p = 7 ∧ r = 3)

lemma pair_prime {p r : ℕ} (h : Pair p r) : p.Prime := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

lemma pair_odd {p r : ℕ} (h : Pair p r) : Odd p := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

lemma period_mod {p r : ℕ} (h : Pair p r) (j : ℕ) :
    2 ^ j % p = 2 ^ (j % r) % p := by
  have hp : 1 < p := (pair_prime h).one_lt
  have ht : 2 ^ r % p = 1 := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  calc
    2 ^ j % p = (2 ^ (j % r) * (2 ^ r) ^ (j / r)) % p := by
      congr 1
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ = 2 ^ (j % r) % p := by
      rw [Nat.mul_mod, Nat.pow_mod (2 ^ r), ht, one_pow, Nat.mod_eq_of_lt hp, mul_one, Nat.mod_mod]

lemma no_dvd {p r j : ℕ} (h : Pair p r) (hj : ¬r ∣ j) : ¬p ∣ 2 ^ j - 1 := by
  intro hd
  have hcong : 1 % p = 2 ^ j % p :=
    (Nat.modEq_iff_dvd' (by exact Nat.one_le_pow j 2 (by decide))).mpr hd
  rw [period_mod h] at hcong
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hr := Nat.mod_lt j (by decide : 0 < 2)
    have hn : j % 2 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hj
    interval_cases he : j % 2 <;> norm_num [he] at *
  · have hr := Nat.mod_lt j (by decide : 0 < 4)
    have hn : j % 4 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hj
    interval_cases he : j % 4 <;> norm_num [he] at *
  · have hr := Nat.mod_lt j (by decide : 0 < 3)
    have hn : j % 3 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hj
    interval_cases he : j % 3 <;> norm_num [he] at *

lemma base_val {p r : ℕ} (h : Pair p r) : padicValNat p (2 ^ r - 1) = 1 := by
  letI : Fact p.Prime := ⟨pair_prime h⟩
  have hn : 2 ^ r - 1 ≠ 0 := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hd : p ^ 1 ∣ 2 ^ r - 1 := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hnd : ¬p ^ 2 ∣ 2 ^ r - 1 := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hl := (padicValNat_dvd_iff_le hn).mp hd
  have hu : ¬2 ≤ padicValNat p (2 ^ r - 1) := by
    intro he
    exact hnd ((padicValNat_dvd_iff_le hn).mpr he)
  omega

lemma val_bound {p r : ℕ} (h : Pair p r) (j : ℕ) :
    padicValNat p (2 ^ j - 1) ≤ (if r ∣ j then 1 else 0) + padicValNat p j := by
  letI : Fact p.Prime := ⟨pair_prime h⟩
  by_cases hj : j = 0
  · simp [hj]
  by_cases hd : r ∣ j
  · rw [if_pos hd]
    obtain ⟨q, hq⟩ := hd
    have hr : r ≠ 0 := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hq0 : q ≠ 0 := by intro hz; simp [hz] at hq; exact hj hq
    have hx : 1 < 2 ^ r := Nat.one_lt_pow hr (by decide)
    have hd0 : p ∣ 2 ^ r - 1 := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hn0 : ¬p ∣ 2 ^ r := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hv := padicValNat.pow_sub_pow (pair_odd h) hx hd0 hn0 hq0
    simp only [one_pow] at hv
    rw [base_val h] at hv
    rw [hq, pow_mul, hv, padicValNat.mul hr hq0]
    omega
  · rw [if_neg hd, padicValNat.eq_zero_of_not_dvd (no_dvd h hd)]
    omega

lemma count_multiples {p r : ℕ} (h : Pair p r) (b : ℕ) :
    (∑ i ∈ Finset.range b, if r ∣ i + 1 then 1 else 0) = b / r := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Finset.sum_range_succ, ih]
      split_ifs with hd
      · have : (b + 1) % _ = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
        omega
      · have : (b + 1) % _ ≠ 0 := Nat.dvd_iff_mod_eq_zero.not.mp hd
        omega

lemma factorial_val_sum (p b : ℕ) [Fact p.Prime] :
    padicValNat p b.factorial = ∑ i ∈ Finset.range b, padicValNat p (i + 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero b),
      ih, Finset.sum_range_succ]
    omega

lemma sum_val_bound {p r : ℕ} (h : Pair p r) (b : ℕ) :
    (∑ i ∈ Finset.range b, padicValNat p (2 ^ (i + 1) - 1)) ≤ b := by
  letI : Fact p.Prime := ⟨pair_prime h⟩
  have hh := Finset.sum_le_sum (s := Finset.range b)
    (fun i _ => val_bound h (i + 1))
  rw [Finset.sum_add_distrib, count_multiples h, ← factorial_val_sum] at hh
  have hf := sub_one_mul_padicValNat_factorial (p := p) b
  have hf' : (p - 1) * padicValNat p b.factorial ≤ b := by omega
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

end M2Aut

open scoped BigOperators

namespace M2Aut

lemma val_prod (p : ℕ) [Fact p.Prime] (s : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValNat.mul (hf a (Finset.mem_insert_self _ _))
        (Finset.prod_ne_zero_iff.mpr (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma gl_val_bound {p r : ℕ} (h : Pair p r) (b : ℕ) :
    padicValNat p (Nat.card (Matrix.GeneralLinearGroup (Fin b) (ZMod 2))) ≤ b := by
  letI : Fact p.Prime := ⟨pair_prime h⟩
  have hc : Fintype.card (ZMod 2) = 2 := by decide
  rw [Matrix.card_GL_field (𝔽 := ZMod 2) b, hc, Fin.prod_univ_eq_prod_range (fun i : ℕ => 2 ^ b - 2 ^ i) b]
  rw [val_prod]
  · have h2 : padicValNat p 2 = 0 := by
      apply padicValNat.eq_zero_of_not_dvd
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    calc
      (∑ i ∈ Finset.range b, padicValNat p (2 ^ b - 2 ^ i)) =
          ∑ i ∈ Finset.range b, padicValNat p (2 ^ (b - i) - 1) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' : i < b := Finset.mem_range.mp hi
        have hp : 0 < 2 ^ i := pow_pos (by decide) _
        have hx : 1 < 2 ^ (b - i) := Nat.one_lt_pow (by omega) (by decide)
        have he : 2 ^ b - 2 ^ i = 2 ^ i * (2 ^ (b - i) - 1) := by
          rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le (by omega)]
        rw [he, padicValNat.mul (by omega) (by omega), padicValNat.pow, h2,
          mul_zero, zero_add]
      _ = ∑ i ∈ Finset.range b, padicValNat p (2 ^ (b - 1 - i + 1) - 1) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have he : b - i = b - 1 - i + 1 := by omega
        rw [he]
      _ = ∑ i ∈ Finset.range b, padicValNat p (2 ^ (i + 1) - 1) :=
        Finset.sum_range_reflect (fun i => padicValNat p (2 ^ (i + 1) - 1)) b
      _ ≤ b := sum_val_bound h b
  · intro i hi
    apply Nat.sub_ne_zero_of_lt
    exact Nat.pow_lt_pow_right (by decide) (Finset.mem_range.mp hi)

lemma gl_pgroup_bound {p r : ℕ} (h : Pair p r) (b : ℕ)
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin b) (ZMod 2)))
    (hH : IsPGroup p H) : Nat.card H ≤ p ^ b := by
  letI : Fact p.Prime := ⟨pair_prime h⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hH
  have hd : p ^ k ∣ Nat.card (Matrix.GeneralLinearGroup (Fin b) (ZMod 2)) := by
    rw [← hk]
    exact Subgroup.card_subgroup_dvd_card H
  have hn : Nat.card (Matrix.GeneralLinearGroup (Fin b) (ZMod 2)) ≠ 0 :=
    Nat.card_pos.ne'
  have hle := (padicValNat_dvd_iff_le hn).mp hd
  rw [hk]
  exact Nat.pow_le_pow_right (pair_prime h).pos (hle.trans (gl_val_bound h b))

variable {G : Type*}

noncomputable def linearAut [CommGroup G]
    [Module (ZMod 2) (Additive G)] :
    MulAut G →* (Additive G ≃ₗ[ZMod 2] Additive G) where
  toFun e := { e.toAdditive with map_smul' := ZMod.map_smul e.toAdditive }
  map_one' := by ext x; rfl
  map_mul' e f := by ext x; rfl

lemma linearAut_injective [CommGroup G] [Module (ZMod 2) (Additive G)] :
    Function.Injective (linearAut (G := G)) := by
  intro e f h
  apply MulEquiv.ext
  intro x
  exact congrArg (fun z : Additive G ≃ₗ[ZMod 2] Additive G =>
    (z (Additive.ofMul x)).toMul) h

lemma elementary_bound [Group G] [Finite G] {p r : ℕ} (h : Pair p r) (b : ℕ)
    (hc : Nat.card G = 2 ^ b) (hcomm : ∀ x y : G, x * y = y * x)
    (hexp : ∀ x : G, x ^ 2 = 1) (H : Subgroup (MulAut G)) (hH : IsPGroup p H) :
    Nat.card H ≤ p ^ b := by
  classical
  letI : CommGroup G := { (inferInstance : Group G) with mul_comm := hcomm }
  letI : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule
    (fun x => by
      change Additive.ofMul (x.toMul ^ 2) = Additive.ofMul 1
      exact congrArg Additive.ofMul (hexp x.toMul))
  letI : Module.Finite (ZMod 2) (Additive G) :=
    Module.Finite.of_fg_top (Submodule.fg_def.mpr
      ⟨Set.univ, Set.toFinite _, Submodule.span_univ⟩)
  have hd : Module.finrank (ZMod 2) (Additive G) = b := by
    have he := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Additive G)
    have hk : Nat.card (ZMod 2) = 2 := by
      rw [Nat.card_eq_fintype_card]
      decide
    rw [hk] at he
    have he' : 2 ^ Module.finrank (ZMod 2) (Additive G) = 2 ^ b :=
      he.symm.trans hc
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) he'
  let B := Module.finBasisOfFinrankEq (ZMod 2) (Additive G) hd
  let E := (Matrix.GeneralLinearGroup.toLin' B).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (Additive G))
  let f : MulAut G →* Matrix.GeneralLinearGroup (Fin b) (ZMod 2) :=
    E.symm.toMonoidHom.comp linearAut
  have hi : Function.Injective f :=
    E.symm.injective.comp linearAut_injective
  have hh := gl_pgroup_bound h b (H.map f) (hH.map f)
  have he : Nat.card H = Nat.card (H.map f) := by
    exact Nat.card_congr (H.equivMapOfInjective f hi).toEquiv
  rw [he]
  exact hh

end M2Aut

namespace M2Aut

universe u

lemma pgroup_bound {p r : ℕ} (hp : Pair p r) (b : ℕ) :
    ∀ (G : Type u) [Group G] [Finite G], Nat.card G = 2 ^ b →
      ∀ H : Subgroup (MulAut G), IsPGroup p H → Nat.card H ≤ p ^ b := by
  classical
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro G instG instFin hc H hH
    let A := centralLayer G
    by_cases htop : A = ⊤
    · apply elementary_bound hp b hc
      · intro x y
        have hx : x ∈ A := by rw [htop]; trivial
        exact (Subgroup.mem_center_iff.mp hx.1 y).symm
      · intro x
        have hx : x ∈ A := by rw [htop]; trivial
        exact hx.2
      · exact hH
    · letI : Fact (Nat.Prime 2) := ⟨by decide⟩
      have hG2 : IsPGroup 2 G := IsPGroup.of_card hc
      letI : Nontrivial G := by
        by_contra hn
        letI : Subsingleton G := not_nontrivial_iff_subsingleton.mp hn
        apply htop
        apply top_unique
        intro x _
        have hx : x = 1 := Subsingleton.elim _ _
        rw [hx]
        exact A.one_mem
      letI : Nontrivial (Subgroup.center G) := hG2.center_nontrivial
      have hC := hG2.to_subgroup (Subgroup.center G)
      obtain ⟨k, hk, hkc⟩ := hC.nontrivial_iff_card.mp inferInstance
      have hdC : 2 ∣ Nat.card (Subgroup.center G) := by
        rw [hkc]
        exact dvd_pow_self _ (by omega)
      obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' 2 hdC
      have hz2 : z.val ^ 2 = 1 := by
        have he : z ^ 2 = 1 := by rw [← hz]; exact pow_orderOf_eq_one z
        exact congrArg Subtype.val he
      have hzA : z.val ∈ A := ⟨z.property, hz2⟩
      have hzne : z.val ≠ 1 := by
        intro he
        have he' : z = 1 := Subtype.ext he
        simp [he'] at hz
      letI : Nontrivial A := ⟨⟨⟨z.val, hzA⟩, 1,
        fun he => hzne (congrArg Subtype.val he)⟩⟩
      obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp (hG2.to_subgroup A)
      obtain ⟨c, hc'⟩ := IsPGroup.iff_card.mp
        (hG2.of_surjective (QuotientGroup.mk' A) (QuotientGroup.mk'_surjective A))
      have habc : a + c = b := by
        apply Nat.pow_right_injective (by decide : 2 ≤ 2)
        change 2 ^ (a + c) = 2 ^ b
        rw [pow_add, ← ha, ← hc', mul_comm, ← Subgroup.card_eq_card_quotient_mul_card_subgroup A, hc]
      have ha0 : 0 < a := by
        have hnt : 1 < Nat.card A := Finite.one_lt_card
        rw [ha] at hnt
        by_contra hn
        have he : a = 0 := by omega
        simp [he] at hnt
      have hc0 : 0 < c := by
        by_contra hn
        have he : c = 0 := by omega
        have hi : A.index = 1 := by
          change Nat.card (G ⧸ A) = 1
          simpa [he] using hc'
        exact htop (Subgroup.index_eq_one.mp hi)
      let f := MulAut.characteristic A
      let g := quotientAut A
      let HA := H.map f
      let HQ := H.map g
      have hHA : Nat.card HA ≤ p ^ a :=
        ih a (by omega) A ha HA (hH.map f)
      have hHQ : Nat.card HQ ≤ p ^ c :=
        ih c (by omega) (G ⧸ A) hc' HQ (hH.map g)
      let d : H → HA × HQ := fun s =>
        (⟨f s.val, ⟨s.val, s.property, rfl⟩⟩, ⟨g s.val, ⟨s.val, s.property, rfl⟩⟩)
      have hcop : Nat.Coprime 2 p := by
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      have hd : Function.Injective d := by
        intro x y hxy
        apply layer_injective A (fun a ha => ha.2) p hcop H hH
        exact Prod.ext
          (congrArg (fun s : HA × HQ => s.1.val) hxy)
          (congrArg (fun s : HA × HQ => s.2.val) hxy)
      calc
        Nat.card H ≤ Nat.card (HA × HQ) := Nat.card_le_card_of_injective d hd
        _ = Nat.card HA * Nat.card HQ := Nat.card_prod _ _
        _ ≤ p ^ a * p ^ c := Nat.mul_le_mul hHA hHQ
        _ = p ^ b := by rw [← pow_add, habc]

end M2Aut

open scoped Pointwise

namespace M2Aut

variable {X : Type*} [Group X] [Finite X]

lemma class_in_sylow (p : ℕ) [Fact p.Prime] (P : Sylow p X) (x : X) (hx : x ^ p = 1) :
    ∃ y : P, ConjClasses.mk y.val = ConjClasses.mk x := by
  classical
  have hd : Nat.card (Subgroup.zpowers x) ∣ p ^ 1 := by
    rw [Nat.card_zpowers, pow_one]
    exact orderOf_dvd_of_pow_eq_one hx
  have hpg : IsPGroup p (Subgroup.zpowers x) := IsPGroup.of_card_dvd_pow hd
  obtain ⟨Q, hQ⟩ := hpg.exists_le_sylow
  have hxQ : x ∈ Q := hQ (Subgroup.mem_zpowers x)
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq X P Q
  rw [← hg] at hxQ
  change x ∈ (MulAut.conj g) • (P : Subgroup X) at hxQ
  have hm : x ∈ (MulAut.conj g) • (P : Set X) := hxQ
  obtain ⟨y, hy, he⟩ := hm
  refine ⟨⟨y, hy⟩, ConjClasses.mk_eq_mk_iff_isConj.mpr ?_⟩
  exact isConj_iff.mpr ⟨g, he⟩

lemma class_count (p : ℕ) [Fact p.Prime] (P : Sylow p X) :
    Nat.card {c : ConjClasses X // ∃ x : X,
      ConjClasses.mk x = c ∧ x ≠ 1 ∧ x ^ p = 1} ≤ Nat.card P := by
  classical
  let C := {c : ConjClasses X // ∃ x : X,
    ConjClasses.mk x = c ∧ x ≠ 1 ∧ x ^ p = 1}
  have hf (c : C) : ∃ y : P, ConjClasses.mk y.val = c.val := by
    obtain ⟨x, he, _, hx⟩ := c.property
    obtain ⟨y, hy⟩ := class_in_sylow p P x hx
    exact ⟨y, hy.trans he⟩
  let f : C → P := fun c => Classical.choose (hf c)
  have hi : Function.Injective f := by
    intro c d hcd
    apply Subtype.ext
    calc
      c.val = ConjClasses.mk (f c).val := (Classical.choose_spec (hf c)).symm
      _ = ConjClasses.mk (f d).val := congrArg (fun y : P => ConjClasses.mk y.val) hcd
      _ = d.val := Classical.choose_spec (hf d)
  exact Nat.card_le_card_of_injective f hi

lemma final_bound {G : Type*} [Group G] [Finite G] (p : ℕ)
    (hp : p = 3 ∨ p = 5 ∨ p = 7) (b : ℕ) (hc : Nat.card G = 2 ^ b) :
    Nat.card {c : ConjClasses (MulAut G) // ∃ x : MulAut G,
      ConjClasses.mk x = c ∧ x ≠ 1 ∧ x ^ p = 1} ≤ 2 ^ (3 * b) := by
  classical
  obtain ⟨r, hr⟩ : ∃ r, Pair p r := by
    rcases hp with rfl | rfl | rfl
    · exact ⟨2, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨4, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨3, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  letI : Fact p.Prime := ⟨pair_prime hr⟩
  let P : Sylow p (MulAut G) := default
  calc
    Nat.card {c : ConjClasses (MulAut G) // ∃ x : MulAut G,
        ConjClasses.mk x = c ∧ x ≠ 1 ∧ x ^ p = 1} ≤ Nat.card P := class_count p P
    _ ≤ p ^ b := pgroup_bound hr b G hc P.toSubgroup P.isPGroup'
    _ ≤ 8 ^ b := Nat.pow_le_pow_left (show p ≤ 8 by rcases hp with rfl | rfl | rfl <;> omega) b
    _ = 2 ^ (3 * b) := (pow_mul 2 3 b).symm

end M2Aut

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H2_R1.H4 := by
  intro p hp G b hc
  exact @M2Aut.final_bound G _ _ p hp b hc
