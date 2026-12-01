import OMAStatements.S_mo_160497
import Mathlib

open OMA.S_mo_160497 Function

namespace OMA.P_mo_160497

theorem nsmul_apply' {G : Type} [AddGroup G] (φ : AddAut G) (j : ℕ) (g : G) :
    (j • φ) g = (⇑φ)^[j] g := by
  induction j generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [succ_nsmul, iterate_succ_apply]
    exact ih (φ g)

open Classical in
/-- The indicator of the complement of an index-two subgroup, as a homomorphism. -/
noncomputable def chi {G : Type} [AddGroup G] (H : AddSubgroup G) (hH : H.index = 2) : G →+ ZMod 2 where
  toFun g := if g ∈ H then 0 else 1
  map_zero' := by simp
  map_add' a b := by
    have := AddSubgroup.add_mem_iff_of_index_two hH (a := a) (b := b)
    by_cases ha : a ∈ H <;> by_cases hb : b ∈ H <;> simp_all <;> decide

open Classical in
theorem chi_apply {G : Type} [AddGroup G] (H : AddSubgroup G) (hH : H.index = 2) (g : G) :
    chi H hH g = if g ∈ H then 0 else 1 := rfl

/-- The upper bound: the minimal period of `h` is at most `2 * (v / 2) + 1`. -/
theorem period_bound {G : Type} [AddGroup G] [Finite G] (H : AddSubgroup G) (hH : H.index = 2)
    (φ : AddAut G) (h : G) (hh : h ∈ H) (hO : orbit φ h ∩ (H : Set G) = {h}) :
    minimalPeriod (⇑φ) h ≤ 2 * ((Nat.card G).factorization 2 / 2) + 1 := by
  classical
  set f : G → G := ⇑φ with hf
  set P := minimalPeriod f h with hP
  have hper : h ∈ periodicPts f := φ.injective.mem_periodicPts h
  have hPpos : 0 < P := minimalPeriod_pos_of_mem_periodicPts hper
  -- membership of the iterates in H
  have hmem : ∀ j : ℕ, f^[j] h ∈ H ↔ j % P = 0 := by
    intro j
    rw [← iterate_mod_minimalPeriod_eq]
    constructor
    · intro hj
      by_contra hne
      have hin : f^[j % P] h ∈ orbit φ h ∩ (H : Set G) :=
        ⟨⟨j % P, by show ((j % P) • φ) h = _; rw [nsmul_apply']⟩, hj⟩
      rw [hO] at hin
      have h1 : f^[j % P] h = f^[0] h := hin
      rw [iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt _ hPpos) hPpos] at h1
      exact hne h1
    · intro hj
      rw [hj]
      exact hh
  -- the joint homomorphism
  let Φ : G →+ (Fin P → ZMod 2) :=
    AddMonoidHom.pi fun j => (chi H hH).comp ((j.val • φ : AddAut G) : G ≃+ G).toAddMonoidHom
  have hΦ : ∀ g j, Φ g j = chi H hH (f^[j.val] g) := by
    intro g j
    simp only [Φ, AddMonoidHom.pi_apply, AddMonoidHom.coe_comp, comp_apply,
      AddEquiv.coe_toAddMonoidHom]
    rw [nsmul_apply']
  -- the vectors u k = 1 - e k lie in the range
  have hu : ∀ k : Fin P, (fun j : Fin P => if j = k then (0 : ZMod 2) else 1) ∈ Φ.range := by
    intro k
    refine ⟨f^[P - k.val] h, ?_⟩
    funext j
    rw [hΦ, ← iterate_add_apply, chi_apply, hmem]
    have hk := k.isLt
    have hj := j.isLt
    by_cases hjk : j = k
    · subst hjk
      simp only [if_true]
      rw [if_pos]
      rw [show j.val + (P - j.val) = P by omega, Nat.mod_self]
    · rw [if_neg hjk, if_neg]
      intro hc
      apply hjk
      have hjk' : j.val ≠ k.val := fun e => hjk (Fin.ext e)
      rcases lt_or_gt_of_ne hjk' with hlt | hlt
      · rw [Nat.mod_eq_of_lt (by omega)] at hc
        omega
      · have : j.val + (P - k.val) = P + (j.val - k.val) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hc
        omega
  -- every vector differs from an element of the range by a constant
  have hall : ∀ v : Fin P → ZMod 2, ∃ c : ZMod 2, v + (fun _ => c) ∈ Φ.range := by
    intro v
    refine ⟨∑ k, v k, ?_⟩
    have hsum : v + (fun _ => ∑ k, v k) =
        ∑ k ∈ Finset.univ.filter (fun k => v k = 1),
          (fun j : Fin P => if j = k then (0 : ZMod 2) else 1) := by
      funext j
      simp only [Pi.add_apply, Finset.sum_apply]
      rw [Finset.sum_filter]
      have e : ∀ k, (if v k = 1 then (if j = k then (0 : ZMod 2) else 1) else 0) =
          v k - (if j = k then v k else 0) := by
        intro k
        have : ∀ x : ZMod 2, (if x = 1 then (if j = k then (0 : ZMod 2) else 1) else 0) =
            x - (if j = k then x else 0) := by
          intro x
          by_cases hjk : j = k
          · simp only [hjk, if_true]; revert x; decide
          · simp only [hjk, if_false]; revert x; decide
        exact this (v k)
      rw [Finset.sum_congr rfl (fun k _ => e k), Finset.sum_sub_distrib, Finset.sum_ite_eq,
        if_pos (Finset.mem_univ _)]
      have : ∀ x y : ZMod 2, x + y = y - x := by decide
      exact this _ _
    rw [hsum]
    exact AddSubgroup.sum_mem _ (fun k _ => hu k)
  -- cardinality of the range
  have hcardV : Nat.card (Fin P → ZMod 2) = 2 ^ P := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hge : 2 ^ P ≤ Nat.card Φ.range * 2 := by
    rw [← hcardV]
    have hsurj : Function.Surjective (fun p : Φ.range × ZMod 2 => (p.1 : Fin P → ZMod 2) +
        (fun _ => p.2)) := by
      intro v
      obtain ⟨c, hc⟩ := hall v
      refine ⟨(⟨v + (fun _ => c), hc⟩, c), ?_⟩
      funext j
      simp only [Pi.add_apply]
      have : ∀ x y : ZMod 2, x + y + y = x := by decide
      exact this _ _
    have := Nat.card_le_card_of_surjective _ hsurj
    rw [Nat.card_prod, Nat.card_zmod] at this
    exact this
  have heven : P % 2 = 0 → 2 ^ P ≤ Nat.card Φ.range := by
    intro hev
    have h1 : (fun _ : Fin P => (1 : ZMod 2)) ∈ Φ.range := by
      have hs := AddSubgroup.sum_mem Φ.range (t := Finset.univ) (fun k _ => hu k)
      convert hs using 1
      funext j
      rw [Finset.sum_apply]
      have e : ∀ k : Fin P, (if j = k then (0 : ZMod 2) else 1) = 1 - (if j = k then 1 else 0) := by
        intro k
        split_ifs <;> simp
      rw [Finset.sum_congr rfl (fun k _ => e k), Finset.sum_sub_distrib, Finset.sum_ite_eq,
        if_pos (Finset.mem_univ _), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      have hP0 : (P : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff P 2).2 (Nat.dvd_of_mod_eq_zero hev)
      rw [hP0]
      decide
    have htop : Φ.range = ⊤ := by
      rw [eq_top_iff]
      intro v _
      obtain ⟨c, hc⟩ := hall v
      have hc1 : (fun _ : Fin P => c) ∈ Φ.range := by
        have : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
        rcases this c with h0 | h0
        · rw [h0]; exact Φ.range.zero_mem
        · rw [h0]; exact h1
      have := Φ.range.sub_mem hc hc1
      simpa using this
    rw [htop, AddSubgroup.card_top, hcardV]
  -- the range is a 2-group dividing the order of G
  have hdvdG : Nat.card Φ.range ∣ Nat.card G := AddSubgroup.card_range_dvd Φ
  have hdvdV : Nat.card Φ.range ∣ 2 ^ P := by
    rw [← hcardV]; exact AddSubgroup.card_addSubgroup_dvd_card _
  obtain ⟨t, ht, hteq⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvdV
  have hG0 : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have htv : t ≤ (Nat.card G).factorization 2 := by
    rw [← Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hG0, ← hteq]
    exact hdvdG
  set v2 := (Nat.card G).factorization 2
  have hA : P ≤ v2 + 1 := by
    have h1 : 2 ^ P ≤ 2 ^ (t + 1) := by rw [pow_succ, ← hteq]; exact hge
    have := (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
    omega
  have hB : P % 2 = 0 → P ≤ v2 := by
    intro hev
    have h1 : 2 ^ P ≤ 2 ^ t := by rw [← hteq]; exact heven hev
    have := (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
    omega
  omega

theorem orbit_card_le {G : Type} [AddGroup G] [Finite G] (φ : AddAut G) (h : G) :
    Nat.card (orbit φ h) ≤ minimalPeriod (⇑φ) h := by
  classical
  have hper : h ∈ periodicPts (⇑φ) := φ.injective.mem_periodicPts h
  have hsub : orbit φ h ⊆ ((Finset.range (minimalPeriod (⇑φ) h)).image
      (fun j => (⇑φ)^[j] h) : Set G) := by
    rintro x ⟨j, rfl⟩
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    refine ⟨j % minimalPeriod (⇑φ) h, Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts hper), ?_⟩
    rw [iterate_mod_minimalPeriod_eq, nsmul_apply']
  rw [Nat.card_coe_set_eq]
  calc (orbit φ h).ncard ≤ (((Finset.range (minimalPeriod (⇑φ) h)).image
        (fun j => (⇑φ)^[j] h) : Finset G) : Set G).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = ((Finset.range (minimalPeriod (⇑φ) h)).image (fun j => (⇑φ)^[j] h)).card :=
        Set.ncard_coe_finset _
    _ ≤ (Finset.range (minimalPeriod (⇑φ) h)).card := Finset.card_image_le
    _ = minimalPeriod (⇑φ) h := Finset.card_range _

theorem upper {a d : ℕ} (hd : attainable a d) : d ≤ 2 * (a.factorization 2 / 2) + 1 := by
  obtain ⟨G, _, _, hcard, H, φ, h, hH, hh, hdle, hO⟩ := hd
  rw [← hcard]
  exact hdle.trans ((orbit_card_le φ h).trans (period_bound H hH φ h hh hO))

theorem necessary {a d : ℕ} (hd : attainable a d) : 0 < a ∧ 2 ∣ a := by
  obtain ⟨G, _, _, hcard, H, φ, h, hH, _, _, _⟩ := hd
  refine ⟨hcard ▸ Nat.card_pos, ?_⟩
  rw [← hcard, ← hH]
  exact AddSubgroup.index_dvd_card H

theorem attain_one (m : ℕ) (hm : 0 < m) : attainable (2 * m) 1 := by
  haveI : NeZero m := ⟨hm.ne'⟩
  refine ⟨ZMod 2 × ZMod m, inferInstance, inferInstance, ?_, ?_⟩
  · rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  refine ⟨(AddMonoidHom.fst (ZMod 2) (ZMod m)).ker, 0, 0, ?_, ?_, ?_, ?_⟩
  · rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 (fun x => ⟨(x, 0), rfl⟩),
      AddSubgroup.card_top, Nat.card_zmod]
  · exact AddSubgroup.zero_mem _
  · have : orbit (0 : AddAut (ZMod 2 × ZMod m)) 0 = {0} := by
      ext x
      simp only [orbit, Set.mem_range, Set.mem_singleton_iff, smul_zero]
      constructor
      · rintro ⟨j, rfl⟩; rfl
      · rintro rfl; exact ⟨0, rfl⟩
    rw [this, Nat.card_unique]
  · ext x
    simp only [orbit, Set.mem_inter_iff, Set.mem_range, smul_zero, SetLike.mem_coe,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨j, rfl⟩, _⟩; rfl
    · rintro rfl; exact ⟨⟨0, rfl⟩, AddSubgroup.zero_mem _⟩

section construction

variable (D : ℕ) [NeZero D]

/-- The sum of the coordinates. -/
def sumHom : (ZMod D → ZMod 2) →+ ZMod 2 where
  toFun v := ∑ i, v i
  map_zero' := by simp
  map_add' v w := by simp [Finset.sum_add_distrib]

/-- The vectors with coordinate sum zero. -/
abbrev W : AddSubgroup (ZMod D → ZMod 2) := (sumHom D).ker

/-- The cyclic shift. -/
def shift : (ZMod D → ZMod 2) ≃+ (ZMod D → ZMod 2) where
  toFun v i := v (i - 1)
  invFun v i := v (i + 1)
  left_inv v := by funext i; simp
  right_inv v := by funext i; simp
  map_add' v w := by funext i; simp

theorem sum_shift (v : ZMod D → ZMod 2) : ∑ i, shift D v i = ∑ i, v i :=
  Equiv.sum_comp (Equiv.subRight (1 : ZMod D)) v

/-- The cyclic shift on `W`. -/
def shiftW : W D ≃+ W D where
  toFun w := ⟨shift D w, by
    have := w.2
    simp only [AddMonoidHom.mem_ker, sumHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this ⊢
    rw [sum_shift]; exact this⟩
  invFun w := ⟨(shift D).symm w, by
    have := w.2
    simp only [AddMonoidHom.mem_ker, sumHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this ⊢
    rw [← sum_shift D ((shift D).symm w), AddEquiv.apply_symm_apply]; exact this⟩
  left_inv w := by ext1; simp
  right_inv w := by ext1; simp
  map_add' v w := by ext1; simp

/-- The vector with ones at `k` and `k + 1`. -/
def e (k : ZMod D) : ZMod D → ZMod 2 :=
  fun i => (if i = k then 1 else 0) + (if i = k + 1 then 1 else 0)

theorem shift_e (k : ZMod D) : shift D (e D k) = e D (k + 1) := by
  funext i
  simp only [shift, AddEquiv.coe_mk, Equiv.coe_fn_mk, e]
  congr 1
  · simp only [sub_eq_iff_eq_add]
  · rw [show k + 1 + 1 = (k + 1) + 1 from rfl]
    simp only [sub_eq_iff_eq_add, add_assoc]

theorem e_mem (k : ZMod D) : e D k ∈ W D := by
  simp only [AddMonoidHom.mem_ker, sumHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, e,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  decide

/-- The coefficients of the index-two subgroup. -/
def coef (i : ZMod D) : ZMod 2 := if i.val ≠ 0 ∧ i.val % 2 = 0 then 1 else 0

/-- The functional defining the index-two subgroup. -/
def chiW : W D →+ ZMod 2 where
  toFun w := ∑ i, coef D i * (w : ZMod D → ZMod 2) i
  map_zero' := by simp
  map_add' v w := by simp [mul_add, Finset.sum_add_distrib]

theorem chiW_e (hD : 2 ≤ D) (k : ZMod D) :
    chiW D ⟨e D k, e_mem D k⟩ = coef D k + coef D (k + 1) := by
  simp only [chiW, AddMonoidHom.coe_mk, ZeroHom.coe_mk, e, mul_add, Finset.sum_add_distrib,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem coef_sum (hD : 3 ≤ D) (hodd : D % 2 = 1) (k : ZMod D) :
    coef D k + coef D (k + 1) = if k = 0 then 0 else 1 := by
  haveI : Fact (1 < D) := ⟨by omega⟩
  have hk := ZMod.val_lt k
  have hval : (k + 1).val = (k.val + 1) % D := by
    rw [ZMod.val_add, ZMod.val_one]
  have hk0 : k = 0 ↔ k.val = 0 := (ZMod.val_eq_zero k).symm
  simp only [coef, hval, hk0]
  by_cases h1 : k.val + 1 < D
  · rw [Nat.mod_eq_of_lt h1]
    split_ifs <;> first | rfl | (exfalso; omega)
  · have h2 : k.val + 1 = D := by omega
    rw [h2, Nat.mod_self]
    split_ifs <;> first | rfl | (exfalso; omega)

theorem e_inj (hD : 3 ≤ D) {k l : ZMod D} (h : e D k = e D l) : k = l := by
  haveI : Fact (1 < D) := ⟨by omega⟩
  have h1 : (1 : ZMod D) ≠ 0 := by
    intro h0
    have := congrArg ZMod.val h0
    rw [ZMod.val_one, ZMod.val_zero] at this
    exact one_ne_zero this
  have h2 : (2 : ZMod D) ≠ 0 := by
    intro h0
    have := congrArg ZMod.val h0
    rw [ZMod.val_zero, show (2 : ZMod D) = ((2 : ℕ) : ZMod D) by norm_num, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega)] at this
    exact two_ne_zero this
  have hk1 : k ≠ k + 1 := fun hc => h1 (by
    have := congrArg (· - k) hc; simpa using this.symm)
  by_contra hkl
  have ha := congrFun h k
  simp only [e, if_pos rfl, if_neg hk1, if_neg hkl] at ha
  by_cases hkl1 : k = l + 1
  · have hb := congrFun h (k + 1)
    have hne1 : k + 1 ≠ k := fun hc => hk1 hc.symm
    have hne2 : k + 1 ≠ l := by
      intro hc
      apply h2
      have : (l + 1) + 1 = l := by rw [← hkl1]; exact hc
      have := congrArg (· - l) this
      simp only [add_sub_cancel_left, sub_self] at this
      rw [← this]; ring
    have hne3 : k + 1 ≠ l + 1 := fun hc => hkl (add_right_cancel hc)
    simp only [e, if_neg hne1, if_pos rfl, if_neg hne2, if_neg hne3] at hb
    revert hb; decide
  · simp only [if_neg hkl1] at ha
    revert ha; decide

theorem card_W : Nat.card (W D) = 2 ^ (D - 1) := by
  have hidx : (W D).index = 2 := by
    rw [AddSubgroup.index_ker]
    have : (sumHom D).range = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
      rcases hx x with rfl | rfl
      · exact AddSubgroup.zero_mem _
      · refine ⟨Pi.single 0 1, ?_⟩
        simp [sumHom]
    rw [this, AddSubgroup.card_top, Nat.card_zmod]
  have hc := AddSubgroup.card_mul_index (W D)
  rw [hidx, Nat.card_eq_fintype_card (α := ZMod D → ZMod 2), Fintype.card_fun, ZMod.card,
    ZMod.card] at hc
  have hD : 2 ^ D = 2 ^ (D - 1) * 2 := by
    rw [← pow_succ]; congr 1; have := NeZero.ne D; omega
  rw [hD] at hc
  omega

end construction

theorem attain_main (D : ℕ) (hD : 3 ≤ D) (hodd : D % 2 = 1) (m : ℕ) (hm : 0 < m) :
    attainable (2 ^ (D - 1) * m) D := by
  classical
  haveI : NeZero D := ⟨by omega⟩
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : Fact (1 < D) := ⟨by omega⟩
  let G := W D × ZMod m
  let φ : AddAut G := (shiftW D).prodCongr (AddEquiv.refl (ZMod m))
  let H : AddSubgroup G := ((chiW D).comp (AddMonoidHom.fst _ _)).ker
  let x : ZMod D → G := fun k => (⟨e D k, e_mem D k⟩, 0)
  have hiter : ∀ j : ℕ, (j • φ) (x 0) = x (j : ZMod D) := by
    intro j
    rw [nsmul_apply']
    induction j with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', ih, Nat.cast_succ]
      show ((shiftW D) ⟨e D (n : ZMod D), e_mem D _⟩, AddEquiv.refl (ZMod m) 0) =
        (⟨e D ((n : ZMod D) + 1), e_mem D _⟩, 0)
      exact Prod.ext (Subtype.ext (shift_e D _)) rfl
  have hmemH : ∀ k, x k ∈ H ↔ k = 0 := by
    intro k
    show chiW D ⟨e D k, e_mem D k⟩ = 0 ↔ k = 0
    rw [chiW_e D (by omega), coef_sum D hD hodd]
    split_ifs with hk
    · simp [hk]
    · simp [hk]
  have horbit : orbit φ (x 0) = Set.range x := by
    ext y
    simp only [orbit, Set.mem_range]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨j, (hiter j).symm⟩
    · rintro ⟨k, rfl⟩; exact ⟨k.val, by rw [hiter, ZMod.natCast_zmod_val]⟩
  refine ⟨G, inferInstance, inferInstance, ?_, H, φ, x 0, ?_, (hmemH 0).2 rfl, ?_, ?_⟩
  · rw [Nat.card_prod, card_W, Nat.card_zmod]
  · rw [AddSubgroup.index_ker]
    have : ((chiW D).comp (AddMonoidHom.fst (W D) (ZMod m))).range = ⊤ := by
      rw [eq_top_iff]
      intro y _
      have hy : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
      rcases hy y with rfl | rfl
      · exact AddSubgroup.zero_mem _
      · refine ⟨x 1, ?_⟩
        have h := (hmemH 1).not.2 (by
          intro h0
          have := congrArg ZMod.val h0
          rw [ZMod.val_one, ZMod.val_zero] at this
          exact one_ne_zero this)
        simp only [H, AddMonoidHom.mem_ker] at h
        have hz : ∀ y : ZMod 2, y ≠ 0 → y = 1 := by decide
        exact hz _ h
    rw [this, AddSubgroup.card_top, Nat.card_zmod]
  · rw [horbit]
    have hinj : Function.Injective (fun k : ZMod D => (⟨x k, k, rfl⟩ : Set.range x)) := by
      intro k l hkl
      have h1 : e D k = e D l :=
        congrArg (fun p : Set.range x => ((p.1.1 : W D) : ZMod D → ZMod 2)) hkl
      exact e_inj D hD h1
    have := Nat.card_le_card_of_injective _ hinj
    rwa [Nat.card_zmod] at this
  · rw [horbit]
    ext y
    simp only [Set.mem_inter_iff, Set.mem_range, SetLike.mem_coe, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨k, rfl⟩, hk⟩
      rw [(hmemH k).1 hk]
    · rintro rfl
      exact ⟨⟨0, rfl⟩, (hmemH 0).2 rfl⟩

theorem final : ∀ a : ℕ, if 0 < a ∧ 2 ∣ a then
    IsGreatest {d | attainable a d} (2 * (a.factorization 2 / 2) + 1)
  else {d | attainable a d} = ∅ := by
  intro a
  split_ifs with hc
  · refine ⟨?_, fun d hd => upper hd⟩
    obtain ⟨ha, h2⟩ := hc
    have hv : 1 ≤ a.factorization 2 :=
      (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two ha.ne').1 h2
    set v := a.factorization 2 with hvdef
    by_cases hv1 : v / 2 = 0
    · rw [hv1, mul_zero, zero_add]
      obtain ⟨m, hm⟩ := h2
      have hm0 : 0 < m := by omega
      show attainable a 1
      rw [hm]
      exact attain_one m hm0
    · set D := 2 * (v / 2) + 1
      have hdvd : 2 ^ (D - 1) ∣ a := by
        rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ha.ne']
        omega
      obtain ⟨m, hm⟩ := hdvd
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · rw [h0, mul_zero] at hm; omega
        · exact h0
      show attainable a D
      rw [hm]
      exact attain_main D (by omega) (by omega) m hm0
  · ext d
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro hd
    exact hc (necessary hd)

end OMA.P_mo_160497

theorem OMA.solution : type_of% @OMA.S_mo_160497.main :=
  OMA.P_mo_160497.final
