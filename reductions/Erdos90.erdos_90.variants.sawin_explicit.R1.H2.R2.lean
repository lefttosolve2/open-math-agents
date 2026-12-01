import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R1
import Mathlib

/-! Five completely split small primes suffice at the root discriminant bound
255255 used in Yamaguchi's totally real tower construction. Its qualitative
splitting theorem gives no size bound on those primes. The second input is
the separate discriminant and splitting calculation for adjoining i.
The elementary numerical certificate follows the power comparison method of
the proof of Sawin's R1.H2.R1.H2 in this project. -/
namespace OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H2_R2
open Real Finset NumberField

def H1 : Prop :=
  ∃ S : Finset ℕ, S.card = 5 ∧ (∀ p ∈ S, p.Prime ∧ p ≤ 101 ∧ p % 4 = 1) ∧
    ∀ N : ℕ, ∃ (F : Type) (_ : Field F) (_ : CharZero F) (_ : NumberField F)
        (_ : IsTotallyReal F),
      N ≤ Module.finrank ℚ F ∧ |(NumberField.discr F : ℝ)| ≤ (255255 : ℝ) ^ Module.finrank ℚ F ∧
      ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 F),
        P.ramificationIdx ℤ = 1 ∧ P.inertiaDeg ℤ = 1

def H2 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [NumberField F] [IsTotallyReal F],
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : NumberField K) (_ : IsTotallyComplex K)
        (_ : Algebra F K) (_ : Algebra.IsQuadraticExtension F K),
      |(NumberField.discr K : ℝ)| / |(NumberField.discr F : ℝ)| ≤
        (4 : ℝ) ^ Module.finrank ℚ F * |(NumberField.discr F : ℝ)| ∧
      ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 F),
        Nat.card (P.primesOver (𝓞 K)) = 2

lemma scalar (S : Finset ℕ) (hc : S.card = 5) (hsmall : ∀ p ∈ S, p ≤ 101) :
    (2 * 72 * (∏ p ∈ S, (p : ℝ) ^ (7 : ℕ)) + 1) ^ (0.014114 : ℝ) <
      (1-1/72) * sqrt (2*pi/exp 1) * (sqrt 15)^5 /
        ((1021020 : ℝ) ^ (1/4 : ℝ) * sqrt (log 1021020)) := by
  let M : ℝ := 145 * 101^35
  have hprod : (∏ p ∈ S, (p : ℝ)^7) ≤ (101 : ℝ)^35 := calc
    _ ≤ ∏ _p ∈ S, (101 : ℝ)^7 := Finset.prod_le_prod (fun _ _ => by positivity)
      (fun p hp => pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hsmall p hp) _)
    _ = _ := by rw [Finset.prod_const,hc]; norm_num
  have hbase : 2 * 72 * (∏ p ∈ S, (p : ℝ)^7) + 1 ≤ M := by
    dsimp [M]
    linarith only [hprod, show (1:ℝ) ≤ 101^35 by norm_num]
  have hM : 1 ≤ M := by norm_num [M]
  have hL : (2 * 72 * (∏ p ∈ S, (p : ℝ)^7) + 1) ^ (0.014114 : ℝ) ≤ 10.8 := calc
    _ ≤ M^(0.014114:ℝ) := Real.rpow_le_rpow (by positivity) hbase (by norm_num)
    _ ≤ M^((70:ℝ)⁻¹) := Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
    _ ≤ 10.8 := by
      apply le_of_pow_le_pow_left₀ (n:=70) (by decide) (by norm_num)
      rw [show (M^(70:ℝ)⁻¹)^70 = M by
        simpa only [Nat.cast_ofNat] using Real.rpow_inv_natCast_pow (n:=70) (by linarith : 0≤M) (by decide)]
      norm_num [M]
  have hpi : 1.51 ≤ sqrt (2*pi/exp 1) := by
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ (exp_pos _)).2
    have h := mul_le_mul_of_nonneg_left exp_one_lt_d9.le (by norm_num : 0 ≤ (1.51:ℝ)^2)
    linarith [Real.pi_gt_d6]
  have h15 : 3.8729 ≤ sqrt 15 := Real.le_sqrt_of_sq_le (by norm_num)
  have hr : (1021020:ℝ)^(1/4:ℝ) ≤ 32 := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by norm_num)
    rw [one_div,show ((1021020:ℝ)^(4:ℝ)⁻¹)^4 = 1021020 by
      simpa only [Nat.cast_ofNat] using Real.rpow_inv_natCast_pow (x:=(1021020:ℝ)) (n:=4) (by norm_num) (by decide)]
    norm_num
  have hlog : log 1021020 ≤ 14 := (log_le_iff_le_exp (by norm_num)).2 (calc
    (1021020:ℝ) ≤ 2.7^14 := by norm_num
    _ ≤ (exp 1)^14 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
    _ = _ := by rw [←exp_nat_mul]; norm_num)
  have hs : sqrt (log 1021020) ≤ 3.75 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,hlog.trans (by norm_num)⟩
  apply lt_of_le_of_lt hL
  apply (lt_div_iff₀ (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (sqrt_pos.2 (log_pos (by norm_num))))).2
  calc
    _ ≤ 10.8 * (32*3.75) := mul_le_mul_of_nonneg_left
      (mul_le_mul hr hs (sqrt_nonneg _) (by norm_num)) (by norm_num)
    _ < (1-1/72)*1.51*3.8729^5 := by norm_num
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hpi (by norm_num))
      (pow_le_pow_left₀ (by norm_num) h15 _) (by norm_num) (by positivity)

theorem main : H1 → H2 → OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1.H2 := by
  rintro ⟨S,hc,hp,tower⟩ transfer
  refine ⟨S,fun _ => 1,fun _ => 1,fun _ => 14,1021020,72,by norm_num,by norm_num,
    fun p h => ⟨(hp p h).1,by decide,by decide,by decide⟩,?_,?_⟩
  · have h := scalar S hc (fun p h => (hp p h).2.1)
    have ha (p : ℕ) : (p:ℝ)^((14:ℝ)/(2*1)) = (p:ℝ)^7 := by
      rw [show (14:ℝ)/(2*1)=(7:ℕ) by norm_num, Real.rpow_natCast]
    have hb : ((14:ℝ)+1)^((1:ℝ)/(2*1*1)) = sqrt 15 := by
      rw [Real.sqrt_eq_rpow]; norm_num
    change (2*72*(∏ p ∈ S, (p:ℝ)^((14:ℝ)/(2*1)))+1)^(0.014114:ℝ) <
      (1-1/72)*sqrt (2*pi/exp 1)*(∏ _p ∈ S, ((14:ℝ)+1)^((1:ℝ)/(2*1*1))) /
        ((1021020:ℝ)^(1/4:ℝ)*sqrt (log 1021020))
    simpa only [ha,hb,Finset.prod_const,hc] using h
  · intro N
    obtain ⟨F,ff,fc,fn,fr,hd,hD,hs⟩ := tower N
    letI := ff
    letI := fc
    letI := fn
    letI := fr
    obtain ⟨K,kf,kc,kn,kr,ak,qk,dr,spl⟩ := transfer F
    refine ⟨F,K,ff,fc,fn,fr,kf,kc,kn,kr,ak,qk,hd,?_,?_⟩
    · apply dr.trans
      calc
        _ ≤ (4:ℝ)^Module.finrank ℚ F * (255255:ℝ)^Module.finrank ℚ F :=
          mul_le_mul_of_nonneg_left hD (by positivity)
        _ = _ := by rw [←mul_pow]; norm_num
    · intro p h P hP
      obtain ⟨he,hf⟩ := hs p h P hP
      exact ⟨he,hf.le,spl p (hp p h).1 (hp p h).2.2 P hP⟩
end OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H2_R2
