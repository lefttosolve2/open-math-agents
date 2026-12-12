import OMAStatements.S_mo_484394
import Mathlib

/-!
# Supersingular twists over 𝔽₂₃(t) with increasing 23-rank

The order of 23 modulo powers of 5 follows by lifting the exponent,
as in the arithmetic approach to OEIS A395746. Below the next orbit
length the power permutation matches point counts of the two covers.
The two central factors contribute exactly four per step.

For growth in torsion rank, the order alone would be insufficient.
Produce an order-23 subgroup in the kernel of corestriction. Its sum
with the restricted 23-torsion injects into the next 23-torsion group
since corestriction after restriction is multiplication by five.
-/

namespace OMA.P484394
open OMA.S_mo_484394

lemma genusFormula (m : ℕ) : 2*genus m+1 = 5^m ∧
    2*genus (m+1) = 2*genus m + degreeStep m := by
  have h : Odd (5^m) := (by decide : Odd 5).pow
  obtain ⟨a,ha⟩ := h
  unfold genus degreeStep
  rw [pow_succ]
  omega

lemma orderFive (r : ℕ) (h : 5 ∣ 23^r-1) : 4 ∣ r := by
  have he : (23 : ZMod 5)^r = 1 := by
    have h' := (ZMod.natCast_eq_zero_iff _ 5).mpr h
    rw [Nat.cast_sub (one_le_pow₀ (by decide : 1 ≤ (23:ℕ))), Nat.cast_pow,
      Nat.cast_one,sub_eq_zero] at h'
    exact h'
  have ht : orderOf (23 : ZMod 5) = 4 := by
    apply (orderOf_eq_iff (by decide : 0 < 4)).mpr
    refine ⟨by decide, ?_⟩
    intro i hi h0
    interval_cases i <;> decide
  rw [← ht]
  exact orderOf_dvd_of_pow_eq_one he

lemma orders (m r : ℕ) : 5^(m+1) ∣ 23^r-1 ↔ degreeStep m ∣ r := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  by_cases hr : r = 0
  · simp [hr]
  by_cases h4 : 4 ∣ r
  · obtain ⟨k,rfl⟩ := h4
    have hk : k ≠ 0 := by intro h; simp [h] at hr
    have ht := padicValNat.pow_sub_pow (p:=5) (x:=23^4) (y:=1)
      (by decide) (by decide) (by decide) (by decide) hk
    have he : padicValNat 5 (23^4-1) = 1 := by
      have h0 : 23^4-1 ≠ (0:ℕ) := by decide
      have h1 := (padicValNat_dvd_iff_le (p:=5) h0).mp (by decide : 5^1 ∣ 23^4-1)
      have h2 := mt (padicValNat_dvd_iff_le (p:=5) (n:=2) h0).mpr (by decide)
      omega
    rw [he,one_pow] at ht
    have h₀ : (23^4)^k-1 ≠ 0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by decide) hk)
    rw [pow_mul, padicValNat_dvd_iff_le h₀,ht,degreeStep,Nat.mul_dvd_mul_iff_left
      (by decide : 0<4),padicValNat_dvd_iff_le hk]
    omega
  · constructor
    · intro h
      exact (h4 (orderFive r (dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero _)) h))).elim
    · intro h
      exact (h4 (dvd_trans (dvd_mul_right 4 (5^m)) h)).elim

end OMA.P484394

namespace OMA.P484394
open OMA.S_mo_484394

lemma reorder (q m : ℕ) (hq : q ≠ 0) (h : ¬ 5^(m+1) ∣ q) :
    ∃ u : ℕ, u ≠ 0 ∧ q.Coprime u ∧ u * 5^m ≡ 5^(m+1) [MOD q] := by
  have h5 : Nat.Prime 5 := by decide
  let k := q.factorization 5
  let w := q / 5^k
  have he : 5^k * w = q := Nat.ordProj_mul_ordCompl_eq_self q 5
  have hc : Nat.Coprime 5 w := Nat.coprime_ordCompl h5 hq
  have hk : k ≤ m := by
    by_contra! hn
    exact h ((pow_dvd_pow 5 hn).trans ⟨w,he.symm⟩)
  refine ⟨5+w,by positivity,?_,?_⟩
  · have h1 : Nat.Coprime 5 (5+w) := (Nat.coprime_self_add_left.mpr hc.symm).symm
    have h2 : w.Coprime (5+w) := (Nat.coprime_add_self_left.mpr hc).symm
    exact he ▸ (h1.pow_left k).mul_left h2
  · rw [add_mul, pow_succ, mul_comm (5^m) 5]
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    rw [← he,mul_comm w]
    exact Nat.mul_dvd_mul (pow_dvd_pow 5 hk) (dvd_refl _)

lemma permute (m r : ℕ) (hr : 0 < r) (hlt : r < degreeStep m)
    (F : Type) [Field F] [Fintype F] (hc : Fintype.card F = 23^r) :
    ∃ σ : Equiv.Perm F, ∀ x, (σ x)^(5^m) = x^(5^(m+1)) := by
  classical
  have hq : 23^r-1 ≠ 0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by decide) hr.ne')
  have hd : ¬ 5^(m+1) ∣ 23^r-1 := fun h =>
    hlt.not_ge (Nat.le_of_dvd hr ((orders m r).mp h))
  obtain ⟨u,hu,hcop,he⟩ := reorder _ _ hq hd
  have hcard : (Nat.card Fˣ).Coprime u := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hc]
    exact hcop
  have hi : Function.Injective (fun x : F => x^u) := by
    intro x y h
    by_cases hx : x = 0
    · subst x
      by_contra hy
      exact pow_ne_zero u (Ne.symm hy) (h.symm.trans (zero_pow hu))
    by_cases hy : y = 0
    · subst y
      exact (pow_ne_zero u hx (h.trans (zero_pow hu))).elim
    have hj : (Units.mk0 x hx)^u = (Units.mk0 y hy)^u := Units.ext (by simpa using h)
    exact congrArg Units.val (hcard.pow_left_bijective.1 hj)
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi),?_⟩
  intro x
  change (x^u)^(5^m) = _
  by_cases hx : x = 0
  · simp [hx,zero_pow hu]
  rw [← pow_mul]
  exact pow_eq_pow_of_modEq he (by rw [← hc]; exact FiniteField.pow_card_sub_one_eq_one x hx)

end OMA.P484394

namespace OMA.P484394
open OMA.S_mo_484394

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 3000 in
lemma count : (∑ x : ZMod 23, ∑ y : ZMod 23, if y^2 = x^3-x then 1 else 0 : ℕ) = 23 := by
  decide +kernel

lemma central (z : ℂ) (h : z^2 = -23) (m : ℕ) : numerator m (z/23) = 2^m := by
  have hz : (23:ℂ)*(z/23)^2 = -1 := by linear_combination (1/23:ℂ)*h
  have term (i : ℕ) : (23:ℂ)^(2*5^i)*(z/23)^(degreeStep i) = 1 := by
    rw [show degreeStep i = 2*(2*5^i) by unfold degreeStep; ring,
      pow_mul (z/23),← mul_pow,hz,pow_mul]
    norm_num
  simp [numerator,term]
  norm_num

end OMA.P484394

namespace OMA.P484394
open OMA.S_mo_484394

lemma membership {G : Type} [AddCommGroup G] (x : G) :
    x ∈ killed G ↔ (23:ℕ) • x = 0 := Iff.rfl

lemma step {G H : Type} [AddCommGroup G] [AddCommGroup H] [Finite G] [Finite H]
    (hcop : (Nat.card G).Coprime 5) (hcard : Nat.card G * 23 ∣ Nat.card H)
    (u : G →+ H) (v : H →+ G) (hvu : ∀ x, v (u x) = 5 • x) :
    Nat.card (killed G) * 23 ≤ Nat.card (killed H) := by
  classical
  have hv : Nat.card H = Nat.card v.range * Nat.card v.ker := by
    rw [v.ker.card_eq_card_quotient_mul_card_addSubgroup,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange v).toEquiv]
  have hdiv : 23 ∣ Nat.card v.ker := by
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.card_pos (α:=G))
    refine hcard.trans ?_
    rw [hv]
    exact Nat.mul_dvd_mul (AddSubgroup.card_dvd_of_injective v.range.subtype
      Subtype.val_injective) (dvd_refl _)
  let _ := Fintype.ofFinite v.ker
  let _ : Fact (Nat.Prime 23) := ⟨by decide⟩
  rw [Nat.card_eq_fintype_card] at hdiv
  obtain ⟨z,hz⟩ := exists_prime_addOrderOf_dvd_card 23 hdiv
  let Z := AddSubgroup.zmultiples z
  have hZ : Nat.card Z = 23 := (Nat.card_zmultiples z).trans hz
  have mem (x : killed G) (y : Z) : u x.val + y.val.val ∈ killed H := by
    rw [membership,nsmul_add,← map_nsmul,(membership _).mp x.property,
      map_zero,zero_add]
    have ht : (23:ℕ) • y = 0 := by rw [← hZ,card_nsmul_eq_zero']
    exact congrArg (fun a : Z => a.val.val) ht
  let f : killed G × Z → killed H := fun t =>
    ⟨u t.1.val + t.2.val.val,mem t.1 t.2⟩
  have inj : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ he
    have eq : u x.val + y.val.val = u x'.val + y'.val.val := congrArg Subtype.val he
    have hg := congrArg v eq
    have h1 : v y.val.val = 0 := y.val.property
    have h2 : v y'.val.val = 0 := y'.val.property
    rw [map_add,map_add,hvu,hvu,h1,h2,add_zero,add_zero] at hg
    have ex : x = x' := Subtype.ext (hcop.nsmul_right_bijective.1 hg)
    subst x'
    have ey : y = y' := Subtype.ext (Subtype.ext (add_left_cancel eq))
    rw [ey]
  have h := Nat.card_le_card_of_injective f inj
  rwa [Nat.card_prod,hZ] at h

lemma growth (G : ℕ → Type) [∀ m, AddCommGroup (G m)] [∀ m, Finite (G m)]
    (hc : ∀ m, Nat.card (G m) = 23^(genus m))
    (hr : ∀ m, ∃ (u : G m →+ G (m+1)) (v : G (m+1) →+ G m), ∀ x, v (u x) = 5 • x)
    (m : ℕ) : 23^m ≤ Nat.card (killed (G m)) := by
  induction m with
  | zero => rw [pow_zero]; exact Nat.card_pos
  | succ m ih =>
    obtain ⟨u,v,h⟩ := hr m
    have hcop : (Nat.card (G m)).Coprime 5 := by
      rw [hc]; exact Nat.Coprime.pow_left _ (by decide)
    have hcard : Nat.card (G m) * 23 ∣ Nat.card (G (m+1)) := by
      rw [hc,hc,← pow_succ]
      apply pow_dvd_pow
      have hm := (genusFormula m).2
      unfold degreeStep at hm
      have h0 : 0 < 5^m := by positivity
      omega
    rw [pow_succ]
    exact (Nat.mul_le_mul_right _ ih).trans (step hcop hcard u v h)

end OMA.P484394

open OMA.S_mo_484394 OMA.P484394

theorem OMA.solution : type_of% @OMA.S_mo_484394.main := by
  refine ⟨OMA.P484394.count, fun m =>
    ⟨(genusFormula m).1,(genusFormula m).2, orders m⟩, permute, ?_, ?_, growth⟩
  · intro z hz m
    rw [central z hz, central (-z) (by rw [neg_sq,hz]),← mul_pow]
    norm_num
  · intro m N h
    rw [pow_add, mul_comm N] at h
    exact (Nat.eq_of_mul_eq_mul_left (by positivity) h).symm
