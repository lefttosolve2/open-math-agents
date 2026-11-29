import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3
import Mathlib

/-!
Polynomial consequence of Behrend's lower bound for r_3: from Mathlib's `Behrend.roth_lower_bound`
(N * exp(-4 * sqrt(log N)) ≤ rothNumberNat N), transferred to `Erdos142.r 3 N`.
The bridge `r 3 N = addRothNumber (Icc 1 N)` is the one from the merged proof of
Erdos142.erdos_142.variants.lower.R1.H1.
-/

open Finset Function

namespace w1
open Erdos142 Finset
def yG (k N:ℕ):Set ℕ :=
 {Finset.card S | (S) (_:S⊆Finset.Icc 1 N) (_:(S:Set ℕ).IsAPOfLengthFree k)}
lemma qi {k N x:ℕ}:x∈yG k N ↔
  ∃ S:Finset ℕ,S⊆Finset.Icc 1 N∧(S:Set ℕ).IsAPOfLengthFree k∧S.card=x:=by
 constructor
 ·rintro ⟨S,h1,h2,h3⟩
  exact ⟨S,h1,h2,h3⟩
 ·rintro ⟨S,h1,h2,h3⟩
  exact ⟨S,h1,h2,h3⟩
lemma Cx (k:ℕ):(∅:Set ℕ).IsAPOfLengthFree k:=by
 intro t ht D3
 have h:=D3.card
 rw[Set.subset_empty_iff.mp ht] at h
 simp at h
 simp[←h]
lemma w2 (k N:ℕ):BddAbove (yG k N):=by
 refine ⟨N, ?_⟩
 intro x hx
 obtain ⟨S,hS, -,rfl⟩:=qi.1 hx
 simpa using card_le_card hS
lemma xi (k N:ℕ):(yG k N).Nonempty :=
 ⟨0,qi.2 ⟨∅,by simp,by simpa using Cx k,by simp⟩⟩
lemma M0 {k N:ℕ} (S:Finset ℕ) (hS:S⊆Finset.Icc 1 N)
  (hf:(S:Set ℕ).IsAPOfLengthFree k):S.card≤r k N :=
 le_csSup (w2 k N) (qi.2 ⟨S,hS,hf,rfl⟩)
lemma FL (k N:ℕ): ∃ S:Finset ℕ,S⊆Finset.Icc 1 N ∧
  (S:Set ℕ).IsAPOfLengthFree k∧S.card=r k N :=
 qi.1 (Nat.sSup_mem (xi k N) (w2 k N))
lemma FM {k:ℕ} (hk:2≤k) (S:Set ℕ) :
  S.IsAPOfLengthFree k↔ ∀ a d:ℕ,0<d→ ¬ (∀ i<k,a+i*d∈S):=by
 constructor
 ·intro h a d hd z9
  have hinj:Injective (fun i:ℕ=>a+i*d):=by
   intro i j hij
   have:i*d=j*d:=by simpa using hij
   exact Nat.eq_of_mul_eq_mul_right hd this
  have D3:Set.IsAPOfLength (((Finset.range k).image (fun i=>a+i*d):Finset ℕ):Set ℕ) (k:ℕ∞):=by
   refine ⟨a,d, ?_, ?_⟩
   ·show Set.encard _=_
    rw[Set.encard_coe_eq_coe_finsetCard,card_image_of_injective _ hinj,card_range]
   ·ext x
    simp[smul_eq_mul]
  have l4:(((Finset.range k).image (fun i=>a+i*d):Finset ℕ):Set ℕ)⊆S:=by
   intro x hx
   simp only[coe_image,coe_range,Set.mem_image,Set.mem_Iio] at hx
   obtain ⟨i,hi,rfl⟩:=hx
   exact z9 i hi
  have:=h _ l4 D3
  have:k≤1:=by exact_mod_cast this
  omega
 ·intro h t ht D3
  exfalso
  obtain ⟨a,d,ch,heq⟩:=D3
  rcases Nat.eq_zero_or_pos d with hd | hd
  ·subst hd
   have:t={a}:=by
    rw[heq]
    ext x
    simp only[smul_zero,add_zero,Set.mem_ofPred_eq,Set.mem_singleton_iff]
    constructor
    ·rintro ⟨n, -,rfl⟩
     rfl
    ·rintro rfl
     exact ⟨0,by exact_mod_cast(by omega:0<k),rfl⟩
   rw[this] at ch
   simp at ch
   have:k=1:=by exact_mod_cast ch.symm
   omega
  ·apply h a d hd
   intro i hi
   apply ht
   rw[heq]
   exact ⟨i,by exact_mod_cast hi,by simp[smul_eq_mul]⟩
lemma tR (S:Set ℕ):S.IsAPOfLengthFree ((3:ℕ):ℕ∞)↔ThreeAPFree S:=by
 rw[FM (by norm_num)]
 constructor
 ·intro h a ha b hb c hc pK
  by_contra vH
  rcases lt_or_gt_of_ne vH with xS | PY
  ·apply h a (b-a) (by omega)
   intro i hi
   interval_cases i
   ·simpa using ha
   ·have e:a+1*(b-a)=b:=by omega
    rw[e]
    exact hb
   ·have e:a+2*(b-a)=c:=by omega
    rw[e]
    exact hc
  ·apply h c (b-c) (by omega)
   intro i hi
   interval_cases i
   ·simpa using hc
   ·have e:c+1*(b-c)=b:=by omega
    rw[e]
    exact hb
   ·have e:c+2*(b-c)=a:=by omega
    rw[e]
    exact ha
 ·intro h a d hd z9
  have h0:=z9 0 (by norm_num)
  have h1:=z9 1 (by norm_num)
  have h2:=z9 2 (by norm_num)
  have:=h h0 h1 h2 (by ring)
  omega
lemma r4 (N:ℕ):r 3 N=addRothNumber (Finset.Icc 1 N):=by
 apply le_antisymm
 ·obtain ⟨S,hS,hf,hc⟩:=FL 3 N
  rw[←hc]
  exact((tR _).1 hf).le_addRothNumber hS
 ·obtain ⟨S,hS,hc,hf⟩:=addRothNumber_spec (Finset.Icc 1 N)
  rw[←hc]
  exact M0 S hS ((tR _).2 hf)
end w1

open Real Filter in
theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3.H1 := by
  have bridge : ∀ N : ℕ, Erdos142.r 3 N = rothNumberNat N := by
    intro N
    rw [w1.r4, ← Finset.Ico_add_one_right_eq_Icc, addRothNumber_Ico]
    simp
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ N : ℕ in atTop, N ^ 7 ≤ (Erdos142.r 3 N) ^ 8 := by
    filter_upwards [hlog.eventually (eventually_ge_atTop 1024), eventually_ge_atTop 1]
      with N hL hN1
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    set L := Real.log (N : ℝ) with hLdef
    have hb : (N : ℝ) * exp (-4 * √L) ≤ (rothNumberNat N : ℝ) := Behrend.roth_lower_bound
    have hs : (32 : ℝ) ≤ √L := by
      rw [show (32 : ℝ) = √1024 by
        rw [show (1024 : ℝ) = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hL
    have hsq : √L * √L = L := Real.mul_self_sqrt (by linarith)
    have hexp : exp (-(L / 8)) ≤ exp (-4 * √L) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hpow : (N : ℝ) ^ ((7 : ℝ) / 8) = N * exp (-(L / 8)) := by
      rw [Real.rpow_def_of_pos hN0, ← hLdef]
      conv_rhs => rw [← Real.exp_log hN0, ← hLdef, ← Real.exp_add]
      ring_nf
    have hkey : (N : ℝ) ^ ((7 : ℝ) / 8) ≤ (Erdos142.r 3 N : ℝ) := by
      rw [hpow, bridge]
      exact (mul_le_mul_of_nonneg_left hexp hN0.le).trans hb
    have h8 : ((N : ℝ) ^ ((7 : ℝ) / 8)) ^ (8 : ℕ) = (N : ℝ) ^ (7 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
      norm_num
    have hR : (N : ℝ) ^ (7 : ℕ) ≤ (Erdos142.r 3 N : ℝ) ^ (8 : ℕ) := by
      rw [← h8]
      exact pow_le_pow_left₀ (by positivity) hkey 8
    exact_mod_cast hR
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  refine ⟨N0 ^ 7 + 1, by positivity, fun N hN => ?_⟩
  have hr1 : 1 ≤ Erdos142.r 3 N := by
    rw [w1.r4]
    have hsub : ({1} : Finset ℕ) ⊆ Finset.Icc 1 N := by
      intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      exact Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
    have h : ({1} : Finset ℕ).card ≤ addRothNumber (Finset.Icc 1 N) :=
      ThreeAPFree.le_addRothNumber (by simpa using threeAPFree_singleton (1 : ℕ)) hsub
    simpa using h
  have hr8 : 1 ≤ (Erdos142.r 3 N) ^ 8 := Nat.one_le_pow _ _ hr1
  by_cases hbig : N0 ≤ N
  · calc N ^ 7 ≤ (Erdos142.r 3 N) ^ 8 := hN0 N hbig
      _ ≤ (N0 ^ 7 + 1) * (Erdos142.r 3 N) ^ 8 := Nat.le_mul_of_pos_left _ (by positivity)
  · push Not at hbig
    calc N ^ 7 ≤ N0 ^ 7 := Nat.pow_le_pow_left hbig.le 7
      _ ≤ N0 ^ 7 + 1 := Nat.le_succ _
      _ ≤ (N0 ^ 7 + 1) * (Erdos142.r 3 N) ^ 8 := Nat.le_mul_of_pos_right _ hr8
