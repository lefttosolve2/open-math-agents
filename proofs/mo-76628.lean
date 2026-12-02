import OMAStatements.S_mo_76628
import Mathlib

open Zsqrtd

namespace OMA.X_mo_76628

private theorem norm_ne_two {d : ℕ} (hd : 2 < d) (z : ℤ√(-(d:ℤ))) : z.norm ≠ 2 := by
  intro h
  let a := z.re
  let b := z.im
  change a*a - (-(d:ℤ))*b*b = 2 at h
  by_cases hb : b=0
  · rw [hb] at h
    have ha : |a|^2 = 2 := by rw [sq_abs]; nlinarith
    by_cases hs : |a| ≤ 1
    · have hpow := (sq_le_sq₀ (abs_nonneg a) (by norm_num : (0:ℤ) ≤ 1)).mpr hs
      rw [ha] at hpow
      norm_num at hpow
    · have hpow := (sq_le_sq₀ (by norm_num : (0:ℤ) ≤ 2) (abs_nonneg a)).mpr (by omega)
      rw [ha] at hpow
      norm_num at hpow
  · have hb' : 1 ≤ b^2 := by have := sq_pos_of_ne_zero hb; omega
    have hp := mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ (d:ℤ))
    have hd' : (2:ℤ) < d := by exact_mod_cast hd
    nlinarith [sq_nonneg a]

end OMA.X_mo_76628

open OMA.X_mo_76628

theorem OMA.solution : type_of% @OMA.S_mo_76628.main := by
  intro d hd hm hdom hufd
  letI := hdom
  letI := hufd
  let R := ℤ√(-(d:ℤ))
  have hd₂ : 2 < d := by omega
  have hneg : -(d:ℤ) < 0 := by exact neg_neg_of_pos (by exact_mod_cast (by omega : 0 < d))
  have h₂ : ((2:ℤ) : R) = 2 := by norm_num [R]
  have hnorm : (2:R).norm = 4 := by rw [← h₂,Zsqrtd.norm_intCast]; norm_num
  have hbig (z : R) (hz : z ≠ 0) (hu : ¬IsUnit z) : 3 ≤ z.norm := by
    have h0 := norm_nonneg hneg.le z
    have hne0 := mt (norm_eq_zero_iff hneg z).mp hz
    have hne1 := mt (norm_eq_one_iff' hneg.le z).mp hu
    have hne2 := norm_ne_two hd₂ z
    omega
  have hirr : Irreducible (2:R) := by
    refine ⟨?_,?_⟩
    · intro hu
      have hu' := (norm_eq_one_iff' hneg.le (2:R)).mpr hu
      omega
    · intro a b hab
      by_cases hu : IsUnit a
      · exact Or.inl hu
      right
      by_contra! hv
      have ht : a.norm*b.norm = 4 := by rw [← Zsqrtd.norm_mul,← hab,hnorm]
      have ha : a ≠ 0 := by intro hz; rw [hz,Zsqrtd.norm_zero,zero_mul] at ht; omega
      have hb : b ≠ 0 := by intro hz; rw [hz,Zsqrtd.norm_zero,mul_zero] at ht; omega
      have h₁ := hbig a ha hu
      have h₂ := hbig b hb hv
      have hh := mul_le_mul h₁ h₂ (by norm_num) (by omega : 0 ≤ a.norm)
      omega
  have hp : Prime (2:R) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  let u : R := ⟨1,1⟩
  let v : R := ⟨1,-1⟩
  have hdv : (2:R) ∣ u*v := by
    rw [← h₂, Zsqrtd.intCast_dvd]
    constructor
    · change (2:ℤ) ∣ 1*1 + (-(d:ℤ))*1*(-1)
      have h : (2:ℤ) ∣ (d:ℤ)+1 := by omega
      simpa only [one_mul,mul_one,mul_neg_one,neg_neg,add_comm] using h
    · change (2:ℤ) ∣ 1*(-1)+1*1
      norm_num
  rcases hp.dvd_mul.mp hdv with h | h
  · rw [← h₂,Zsqrtd.intCast_dvd] at h
    exact (by decide : ¬ (2:ℤ) ∣ 1) h.2
  · rw [← h₂,Zsqrtd.intCast_dvd] at h
    exact (by decide : ¬ (2:ℤ) ∣ -1) h.2
