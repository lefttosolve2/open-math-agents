import OMAStatements.S_mo_167442
import Mathlib

open OMA.S_mo_167442

namespace OMA.P_mo_167442

theorem scaled {k : Type} [CommRing k] (p m : ℕ) (hm : m ≠ 0)
    (φ : k →+* k) (hφ : ∀ a : k, φ a = a ^ p) :
    isLogPointEndo φ (scaledLogFrob p m) := by
  refine ⟨by simp [scaledLogFrob], ?_, ?_⟩
  · intro x y
    simp [scaledLogFrob, stdLogMul, mul_pow, Nat.mul_add]
  · intro x
    by_cases h : x.2 = 0
    · simp [scaledLogFrob, stdLogMap, h, hφ]
    · simp [scaledLogFrob, stdLogMap, h, hm]

theorem no_scale {W : Type} [CommRing W] [IsDomain W] {a u : W}
    (ha : a ≠ 0) (hu : ¬ IsUnit a) {p : ℕ} (hp : 2 ≤ p) :
    a ≠ u * a ^ p := by
  intro h
  have hs : p - 2 + 1 + 1 = p := by omega
  have hpow : a ^ p = a ^ (p - 2) * a * a := by
    rw [← pow_succ, ← pow_succ, hs]
  apply hu
  apply isUnit_iff_dvd_one.mpr
  refine ⟨u * a ^ (p - 2), mul_left_cancel₀ ha ?_⟩
  calc
    a * 1 = a := mul_one a
    _ = u * a ^ p := h
    _ = a * (a * (u * a ^ (p - 2))) := by rw [hpow]; ac_rfl

theorem expand_sum {W : Type} [CommRing W] (σ : W →+* W) (p : ℕ) (hp : 0 < p)
    (f g : ℕ → W) (n k : ℕ) (hk : k ≤ n) :
    cauchySum (hkFrob σ p f) (hkFrob σ p g) n k =
      if p ∣ n then σ (cauchySum f g (n / p) (k / p)) else 0 := by
  induction k with
  | zero =>
    by_cases h : p ∣ n <;> simp [cauchySum, hkFrob, h]
  | succ k ih =>
    have ih' := ih (by omega)
    rw [cauchySum, ih']
    by_cases h : p ∣ n
    · by_cases h' : p ∣ k + 1
      · have hd := (Nat.dvd_sub_iff_right hk h).mpr h'
        have hs : (n - (k + 1)) / p = n / p - (k + 1) / p := by
          have h1 := Nat.mul_div_cancel_left' h
          have h2 := Nat.mul_div_cancel_left' h'
          calc
            _ = (p * (n / p) - p * ((k + 1) / p)) / p := by rw [h1, h2]
            _ = _ := by rw [← Nat.mul_sub_left_distrib, Nat.mul_div_cancel_left _ hp]
        simp only [if_pos h, hkFrob, if_pos h', if_pos hd, hs]
        conv_rhs => rw [Nat.succ_div_of_dvd h', cauchySum, map_add, map_mul, ← Nat.succ_div_of_dvd h']
      · simp [h, hkFrob, h', Nat.succ_div_of_not_dvd h']
    · by_cases h' : p ∣ k + 1
      · have hd : ¬ p ∣ n - (k + 1) := fun hsub => h ((Nat.dvd_sub_iff_left hk h').mp hsub)
        simp [h, hkFrob, hd]
      · simp [h, hkFrob, h']

theorem frob_const {W : Type} [CommRing W] (σ : W →+* W) {p : ℕ} (hp : 0 < p)
    (c : W) : hkFrob σ p (constSeries c) = constSeries (σ c) := by
  funext m
  by_cases h : p ∣ m
  · have he : m / p = 0 ↔ m = 0 := by
      constructor
      · intro hz
        simpa [hz] using (Nat.mul_div_cancel_left' h).symm
      · rintro rfl
        simp
    by_cases hz : m = 0 <;> simp [hkFrob, constSeries, h, he, hz]
  · have hm : m ≠ 0 := by rintro rfl; exact h (dvd_zero p)
    simp [hkFrob, constSeries, h, hm]

theorem frob_t {W : Type} [CommRing W] (σ : W →+* W) {p : ℕ} (hp : 0 < p)
    (n : ℕ) : hkFrob σ p (tPow n) = tPow (p * n) := by
  funext m
  by_cases h : p ∣ m
  · have he : m / p = n ↔ m = p * n := by
      constructor
      · intro hh
        simpa [hh] using (Nat.mul_div_cancel_left' h).symm
      · rintro rfl
        exact Nat.mul_div_cancel_left _ hp
    by_cases hz : m = p * n <;> simp [hkFrob, tPow, h, he, hz, Nat.mul_div_cancel_left _ hp]
  · have hm : m ≠ p * n := fun hh => h ⟨n, hh⟩
    simp [hkFrob, tPow, h, hm]

theorem eval_low {W : Type} [CommRing W] (a : W) {p d : ℕ} (hd : d < p) :
    evalTrunc (seriesAdd (tPow p) (constSeries (-a))) a d = -a := by
  induction d with
  | zero => simp [evalTrunc, seriesAdd, tPow, constSeries, Nat.ne_of_lt hd]
  | succ d ih =>
    simp [evalTrunc, ih (by omega), seriesAdd, tPow, constSeries, Nat.ne_of_lt hd]

end OMA.P_mo_167442

open OMA.P_mo_167442

theorem OMA.solution : type_of% @OMA.S_mo_167442.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp k _ φ hφ
    have hp' : 0 < p := by omega
    refine ⟨fun m hm => scaled p m (by omega) φ hφ, scaled p 1 (by decide) φ hφ,
      scaled p p (by omega) φ hφ, ?_, by intro x; simp [wittInducedLogFrob, scaledLogFrob],
      fun _ _ => Nat.mul_left_cancel hp', ?_, ?_⟩
    · intro h hendo
      have hc := hendo.2.2 (1, 1)
      exact h (by simpa [scaledLogFrob, stdLogMap] using hc.symm)
    · rintro ⟨n, hn⟩
      have hd : p ∣ 1 := ⟨n, hn.symm⟩
      have := Nat.le_of_dvd (by decide) hd
      omega
    · intro hh
      have he := congrArg Prod.snd hh
      simp [wittInducedLogFrob, absLogFrob, scaledLogFrob] at he
      omega
  · intro p hp W _ σ
    refine ⟨map_natCast σ p, ?_, ?_, ?_⟩
    · intro f₁ f₂ h₁ h₂
      exact funext fun x => Subtype.ext ((h₁ x).trans (h₂ x).symm)
    · intro k _ π φ hφ hcomm u n
      refine ⟨by simp, Prod.ext ?_ (by simp [exactImmersionRed, wittInducedLogFrob, scaledLogFrob])⟩
      apply Units.ext
      simpa [exactImmersionRed, wittInducedLogFrob, scaledLogFrob] using
        (hcomm (u : W)).trans (hφ (π (u : W)))
    · rintro hdom hz hu ⟨u, he⟩
      letI := hdom
      exact no_scale hz hu hp ((map_natCast σ p).symm.trans he)
  · intro d p hd hp
    let i : Fin d := ⟨0, by omega⟩
    refine ⟨fun g => ⟨fun h n => (congrFun (h n) i).symm, ?_⟩, fun n => rfl, ?_⟩
    · intro h n
      rw [h n]
      rfl
    · intro h
      have hh : p * 1 = 1 := congrFun h i
      omega
  · intro p hp W _ σ
    have hp' : 0 < p := by omega
    refine ⟨by simpa using frob_const σ hp' 0, by simpa using frob_const σ hp' 1,
      frob_const σ hp', ?_, ?_, frob_t σ hp', ?_⟩
    · intro f g
      funext n
      by_cases h : p ∣ n <;> simp [hkFrob, seriesAdd, h]
    · intro f g
      funext n
      exact (expand_sum σ p hp' f g n n (le_refl n)).symm
    · intro hdom hz hu he
      letI := hdom
      rw [frob_t σ hp', mul_one] at he
      obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
      have he' : -(↑(d + 1) : W) + (↑(d + 1) : W) ^ (d + 1) = 0 := by
        rw [evalTrunc, eval_low _ (Nat.lt_succ_self d)] at he
        simpa [seriesAdd, tPow, constSeries] using he
      have hEq := eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using he' :
        (↑(d + 1) : W) ^ (d + 1) - (↑(d + 1) : W) = 0)
      exact no_scale (u := (1 : W)) hz hu hp (by simpa using hEq.symm)
  · intro p hp
    refine ⟨by exact_mod_cast (show p ≠ 0 by omega), ?_⟩
    simp [Int.isUnit_iff_natAbs_eq, show p ≠ 1 by omega]
