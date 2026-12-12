import OMAStatements.S_mo_217902
import Mathlib

open OMA.S_mo_217902

namespace OMA.P_mo_217902

lemma pOne {R : Type} [CommRing R] : principalIdeal (1 : R) = ⊤ :=
  (Ideal.eq_top_iff_one _).mpr ⟨1, by simp⟩

lemma condSub {R : Type} [CommRing R] (O : Subring R) (I : Ideal R) :
    I ≤ orderConductor O ↔ ∀ x ∈ I, x ∈ O := by
  constructor
  · intro h x hx
    have hh : ∀ r, x * r ∈ O := h hx
    simpa using hh 1
  · intro h x hx
    intro r
    exact h _ (by simpa [mul_comm x r] using I.smul_mem r hx)

lemma condMod {R : Type} [CommRing R] (O : Subring R) :
    IsDefiningModulus O (orderConductor O) := by
  intro x _ h
  have hd := (Ideal.Quotient.mk_eq_one_iff_sub_mem _).1 h
  have ho := (condSub O _).1 le_rfl _ hd
  exact ⟨1, by simpa using O.add_mem ho O.one_mem⟩

lemma topMod {R : Type} [CommRing R] (O : Subring R) :
    IsDefiningModulus O (principalIdeal (1 : R)) ↔
      ∀ x : R, IsUnit (Ideal.Quotient.mk (orderConductor O) x) →
        ∃ u : Rˣ, (u : R) * x ∈ O := by
  refine ⟨fun h x hx => h x hx ?_, fun h x hx _ => h x hx⟩
  exact (Ideal.Quotient.mk_eq_one_iff_sub_mem _).2 (by rw [pOne]; trivial)

def gIdeal (f : Nat) := principalIdeal (⟨(f : Int), 0⟩ : GaussInt)

lemma gMem (f : Nat) (z : GaussInt) :
    z ∈ gIdeal f ↔ (f : Int) ∣ z.re ∧ (f : Int) ∣ z.im := by
  change (∃ r : GaussInt, z = r * ⟨(f : Int), 0⟩) ↔ _
  constructor
  · rintro ⟨r, rfl⟩
    change ((f : Int) ∣ r.re * (f : Int) - r.im * 0) ∧
      ((f : Int) ∣ r.re * 0 + r.im * (f : Int))
    simp [mul_comm]
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨a, b⟩, ?_⟩
    cases z with
    | mk x y =>
      change x = (f : Int) * a at ha
      change y = (f : Int) * b at hb
      exact congrArg₂ GaussInt.mk
        (show x = a * (f : Int) - b * 0 by rw [ha]; ring)
        (show y = a * 0 + b * (f : Int) by rw [hb]; ring)

lemma gCond (f : Nat) : orderConductor (gaussOrder f) = gIdeal f := by
  ext z
  change (∀ r : GaussInt, (f : Int) ∣ (z * r).im) ↔ z ∈ gIdeal f
  rw [gMem]
  constructor
  · intro h
    have hi := h ⟨0, 1⟩
    change (f : Int) ∣ z.re * 1 + z.im * 0 at hi
    exact ⟨by simpa using hi, by simpa using h 1⟩
  · rintro ⟨hr, hi⟩ r
    change (f : Int) ∣ z.re * r.im + z.im * r.re
    exact dvd_add (dvd_mul_of_dvd_left hr _) (dvd_mul_of_dvd_left hi _)

def norm (z : GaussInt) : Int := z.re ^ 2 + z.im ^ 2

lemma normMul (z w : GaussInt) : norm (z * w) = norm z * norm w := by
  change (z.re * w.re - z.im * w.im)^2 + (z.re * w.im + z.im * w.re)^2 = _
  unfold norm
  ring

lemma unitNorm (u : GaussIntˣ) : norm (u : GaussInt) = 1 := by
  have h := congrArg norm u.val_inv
  rw [normMul] at h
  change _ = (1 : Int) at h
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h with hh | hh
  · exact hh.1
  · have hp : 0 ≤ norm (u : GaussInt) := add_nonneg (sq_nonneg _) (sq_nonneg _)
    omega

def rot : GaussIntˣ where
  val := ⟨0, 1⟩
  inv := ⟨0, -1⟩
  val_inv := rfl
  inv_val := rfl

lemma unitOrder (f : Nat) (z : GaussInt) :
    (∃ u : GaussIntˣ, (u : GaussInt) * z ∈ gaussOrder f) ↔
      ((f : Int) ∣ z.re ∨ (f : Int) ∣ z.im) := by
  constructor
  · rintro ⟨u, hu⟩
    let a : Int := (u : GaussInt).re
    let b : Int := (u : GaussInt).im
    have hn : a^2 + b^2 = 1 := unitNorm u
    have ha : a = -1 ∨ a = 0 ∨ a = 1 := by
      have := sq_nonneg b
      by_contra! hh
      rcases (show a ≤ -2 ∨ 2 ≤ a by omega) with h | h <;> nlinarith
    have hb : b = -1 ∨ b = 0 ∨ b = 1 := by
      have := sq_nonneg a
      by_contra! hh
      rcases (show b ≤ -2 ∨ 2 ≤ b by omega) with h | h <;> nlinarith
    change (f : Int) ∣ a * z.im + b * z.re at hu
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
      norm_num [ha, hb] at hn <;> norm_num [ha, hb] at hu <;> tauto
  · rintro (hr | hi)
    · exact ⟨rot, by change (f : Int) ∣ 0 * z.im + 1 * z.re; simpa using hr⟩
    · exact ⟨1, by simpa using (show z ∈ gaussOrder f from hi)⟩

lemma normUnit (f : Nat) (z : GaussInt) (s : Int)
    (h : (f : Int) ∣ s * norm z - 1) : IsUnit (Ideal.Quotient.mk (gIdeal f) z) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨Ideal.Quotient.mk _ ⟨s * z.re, -(s * z.im)⟩, ?_⟩
  rw [← map_mul, Ideal.Quotient.mk_eq_one_iff_sub_mem, gMem]
  change ((f : Int) ∣ z.re * (s * z.re) - z.im * (-(s * z.im)) - 1) ∧
    ((f : Int) ∣ z.re * (-(s * z.im)) + z.im * (s * z.re) - 0)
  constructor
  · convert h using 1
    congr 1
    unfold norm
    ring
  · rw [show z.re * -(s * z.im) + z.im * (s * z.re) - 0 = 0 by ring]
    exact dvd_zero _

lemma failTop (f : Nat) (hf : 3 ≤ f) :
    ¬ IsDefiningModulus (gaussOrder f) (principalIdeal (1 : GaussInt)) := by
  intro h
  let n : Int := f
  have hn : 3 ≤ n := by dsimp [n]; exact_mod_cast hf
  suffices hw : ∃ a s : Int, 0 < a ∧ a < n ∧ n ∣ s * (a^2 + 1) - 1 by
    obtain ⟨a, s, ha, han, hs⟩ := hw
    have hu := normUnit f ⟨a, 1⟩ s (by simpa [norm] using hs)
    rw [← gCond] at hu
    have hh := (unitOrder f ⟨a, 1⟩).1 ((topMod _).1 h _ hu)
    change n ∣ a ∨ n ∣ (1 : Int) at hh
    exact hh.elim (fun hd => by have := Int.le_of_dvd ha hd; omega)
      (fun hd => by have := Int.le_of_dvd (by decide : 0 < (1 : Int)) hd; omega)
  let k := n / 4
  have hk : n = 4 * k + n % 4 := by dsimp [k]; omega
  by_cases he : n % 2 = 1
  · refine ⟨1, (n + 1) / 2, by omega, by omega, 1, ?_⟩
    norm_num
    omega
  · by_cases hz : n % 4 = 0
    · refine ⟨2*k, 1, by omega, by omega, k, ?_⟩
      rw [show n = 4*k by omega]
      ring
    · refine ⟨2*k, 1 - 2*k^2, by omega, by omega, k^2 * (1-2*k), ?_⟩
      rw [show n = 4*k+2 by omega]
      ring

lemma twoTop : IsDefiningModulus (gaussOrder 2) (principalIdeal (1 : GaussInt)) := by
  apply (topMod _).2
  intro z hz
  rw [gCond] at hz
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hz
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective v
  rw [← map_mul, Ideal.Quotient.mk_eq_one_iff_sub_mem, gMem] at hv
  apply (unitOrder 2 z).2
  by_contra! hh
  have hr : z.re % 2 = 1 := by omega
  have hi : z.im % 2 = 1 := by omega
  obtain ⟨hrw, hiw⟩ := hv
  change (2 : Int) ∣ z.re * w.re - z.im * w.im - 1 at hrw
  change (2 : Int) ∣ z.re * w.im + z.im * w.re - 0 at hiw
  have e₁ := Int.emod_eq_zero_of_dvd hrw
  have e₂ := Int.emod_eq_zero_of_dvd hiw
  simp only [Int.sub_emod, Int.add_emod, Int.mul_emod _ _ 2, hr, hi,
    one_mul, sub_zero, Int.emod_emod] at e₁ e₂
  omega

lemma nonTop (f : Nat) (hf : 2 ≤ f) : gIdeal f ≠ principalIdeal (1 : GaussInt) := by
  intro h
  have hh : (1 : GaussInt) ∈ gIdeal f := by rw [h, pOne]; trivial
  have hd := ((gMem f 1).1 hh).1
  change (f : Int) ∣ (1 : Int) at hd
  have := Int.le_of_dvd (by decide : 0 < (1 : Int)) hd
  omega

lemma threeUnit (z : GaussInt) (hz : z ∉ gIdeal 3) :
    IsUnit (Ideal.Quotient.mk (gIdeal 3) z) := by
  have hs : norm z % 3 = 1 ∨ norm z % 3 = 2 := by
    rw [gMem] at hz
    unfold norm
    rw [Int.add_emod, pow_two, pow_two, Int.mul_emod z.re z.re, Int.mul_emod z.im z.im]
    have hr : 0 ≤ z.re % 3 := Int.emod_nonneg _ (by decide)
    have hi : 0 ≤ z.im % 3 := Int.emod_nonneg _ (by decide)
    have hr' : z.re % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
    have hi' : z.im % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
    interval_cases h₁ : z.re % 3 <;> interval_cases h₂ : z.im % 3 <;>
      norm_num at * <;> omega
  rcases hs with h | h
  · exact normUnit 3 z 1 (by change (3 : Int) ∣ 1 * norm z - 1; omega)
  · exact normUnit 3 z 2 (by change (3 : Int) ∣ 2 * norm z - 1; omega)

lemma threeMax : IsMaximalIdeal (gIdeal 3) := by
  refine ⟨nonTop 3 (by decide), fun J h => ?_⟩
  by_cases hj : J ≤ gIdeal 3
  · exact Or.inl (le_antisymm hj h)
  · right
    rw [pOne, Ideal.eq_top_iff_one]
    obtain ⟨z, hz, hzn⟩ : ∃ z ∈ J, z ∉ gIdeal 3 := by
      by_contra! hh
      exact hj hh
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp (threeUnit z hzn)
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [← map_mul, Ideal.Quotient.mk_eq_one_iff_sub_mem] at hv
    have hp : z * w ∈ J := by simpa [mul_comm z w] using J.smul_mem w hz
    simpa using J.sub_mem hp (h hv)

end OMA.P_mo_217902

open OMA.P_mo_217902

theorem OMA.solution : type_of% @OMA.S_mo_217902.main := by
  refine ⟨?_, ?_, ?_, ⟨?_, twoTop⟩, threeMax, ?_⟩
  · intro R _ O
    refine ⟨condSub O, ?_, ?_⟩
    · constructor
      · intro h x
        exact (condSub O _).1 le_rfl x (h.symm ▸ (show x ∈ principalIdeal (1 : R) by rw [pOne]; trivial))
      · intro h
        rw [pOne]
        exact top_le_iff.mp ((condSub O ⊤).2 fun x _ => h x)
    · intro x y h
      have hd := (Ideal.Quotient.eq).1 h
      constructor
      · rintro ⟨u, hu⟩
        have hh : (u : R) * (x-y) ∈ orderConductor O := (orderConductor O).smul_mem _ hd
        have hh' := (condSub O _).1 le_rfl _ hh
        rw [mul_sub] at hh'
        exact ⟨u, by simpa using O.sub_mem hu hh'⟩
      · rintro ⟨u, hu⟩
        have hh : (u : R) * (x-y) ∈ orderConductor O := (orderConductor O).smul_mem _ hd
        have hh' := (condSub O _).1 le_rfl _ hh
        rw [mul_sub] at hh'
        exact ⟨u, by simpa [add_comm] using O.add_mem hh' hu⟩
  · intro R _ O
    refine ⟨condMod O, ?_, topMod O⟩
    intro M₁ M₂ h h₁ x hx hm
    exact h₁ x hx ((Ideal.Quotient.mk_eq_one_iff_sub_mem _).2
      (h ((Ideal.Quotient.mk_eq_one_iff_sub_mem _).1 hm)))
  · intro f hf
    refine ⟨gCond f, unitOrder f, ?_⟩
    constructor
    · intro h
      by_contra! hh
      exact failTop f (by omega) h
    · rintro (rfl | rfl)
      · intro z _ _
        exact (unitOrder 1 z).2 (Or.inl (by simp))
      · exact twoTop
  · rw [gCond]
    exact nonTop 2 (by decide)
  · intro M h
    constructor
    · intro hm
      rcases threeMax.2 M (gCond 3 ▸ h) with hh | hh
      · exact hh.trans (gCond 3).symm
      · exact False.elim (failTop 3 (by decide) (hh ▸ hm))
    · rintro rfl
      exact condMod _
