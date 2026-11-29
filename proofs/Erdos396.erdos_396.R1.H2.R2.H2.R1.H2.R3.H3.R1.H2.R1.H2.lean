import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1_H2_R1
import Mathlib

/-!
Step `Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R3.H3.R1.H2.R1.H2`: the density bound `H2`.
Union bound over residue classes: for each `(i, p)` the solutions of
`p ^ 2 ∣ B! ^ (k+1) * (u + 1) - 1 - i` form one residue class modulo `p ^ 2`
(p does not divide `B!`), so at most `T / p ^ 2 + 1` values `u < T`; every
witness prime satisfies `p ≤ √(B! ^ (k+1) * T)`. With `B₀ = 8 * C * (k+1)` and
`T₀ = 16 * C ^ 2 * (k+1) ^ 2 * B! ^ (k+1) + 1` the total is at most `T / C`.
-/

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R3.H3.R1.H2.R1.H2: hypothesis H2 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R3.H3.R1.H2.R1
-- Credit: @theopavlove

open Finset
open scoped Classical

private lemma div_sq_add (T m : ℕ) (hm : 1 ≤ m) :
    T / (m + 1) ^ 2 + T / (m + 1) ≤ T / m := by
  have hm0 : 0 < m := by omega
  have hdm : (m + 1) * (T / (m + 1)) + T % (m + 1) = T := Nat.div_add_mod T (m + 1)
  have hq : (m + 1) * (T / (m + 1)) = m * (T / (m + 1)) + T / (m + 1) := by ring
  have hsplit : T / m = (T / (m + 1) + T % (m + 1)) / m + T / (m + 1) := by
    have hT : m * (T / (m + 1)) + (T / (m + 1) + T % (m + 1)) = T := by omega
    rw [← Nat.add_mul_div_left (T / (m + 1) + T % (m + 1)) (T / (m + 1)) hm0,
      Nat.add_comm (T / (m + 1) + T % (m + 1)) (m * (T / (m + 1))), hT]
  have hfn : T / (m + 1) ^ 2 * (m + 1) ≤ T / (m + 1) := by
    refine (Nat.le_div_iff_mul_le (by omega : 0 < m + 1)).mpr ?_
    have hf : T / (m + 1) ^ 2 * (m + 1) ^ 2 ≤ T := Nat.div_mul_le_self T ((m + 1) ^ 2)
    have e : T / (m + 1) ^ 2 * (m + 1) * (m + 1) = T / (m + 1) ^ 2 * (m + 1) ^ 2 := by ring
    omega
  have hlast : T / (m + 1) ^ 2 ≤ (T / (m + 1) + T % (m + 1)) / m := by
    refine (Nat.le_div_iff_mul_le hm0).mpr ?_
    have e1 : T / (m + 1) ^ 2 * m ≤ T / (m + 1) ^ 2 * (m + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  omega

private lemma telesc (T B : ℕ) (hB : 1 ≤ B) (d : ℕ) :
    ∑ n ∈ Finset.range (B + d + 1), (if B < n then T / n ^ 2 else 0) + T / (B + d) ≤ T / B := by
  induction d with
  | zero =>
    have hall : ∀ n ∈ Finset.range (B + 0 + 1), (if B < n then T / n ^ 2 else 0) = 0 := by
      intro n hn
      have h := Finset.mem_range.mp hn
      simp only [if_neg (by omega : ¬ B < n)]
    rw [Finset.sum_congr rfl (fun n hn => hall n hn), Finset.sum_const_zero, Nat.add_zero]
    omega
  | succ d ih =>
    rw [Finset.sum_range_succ (fun n => if B < n then T / n ^ 2 else 0) (B + (d + 1))]
    simp only [if_pos (by omega : B < B + (d + 1))]
    have hterm := div_sq_add T (B + d) (by omega)
    rw [Nat.add_assoc B d 1] at hterm ih
    omega

private lemma dvd_sub_of_two (M c d u₁ u₂ : ℕ) (hcop : Nat.Coprime d M)
    (hcM : c + 1 ≤ M) (hu₁ : u₁ ≤ u₂)
    (h₁ : d ∣ M * (u₁ + 1) - 1 - c) (h₂ : d ∣ M * (u₂ + 1) - 1 - c) :
    d ∣ u₂ - u₁ := by
  obtain ⟨z₁, hz₁⟩ := h₁
  obtain ⟨z₂, hz₂⟩ := h₂
  have hM₁ : M ≤ M * (u₁ + 1) := Nat.le_mul_of_pos_right M (by omega)
  have hM₂ : M ≤ M * (u₂ + 1) := Nat.le_mul_of_pos_right M (by omega)
  have e₁ : M * (u₁ + 1) = d * z₁ + 1 + c := by omega
  have e₂ : M * (u₂ + 1) = d * z₂ + 1 + c := by omega
  have hmono : M * (u₁ + 1) ≤ M * (u₂ + 1) := Nat.mul_le_mul_left M (by omega)
  have hdiff : M * (u₂ + 1) - M * (u₁ + 1) = M * (u₂ - u₁) := by
    rw [← Nat.mul_sub, Nat.add_sub_add_right]
  have hz : M * (u₂ - u₁) + d * z₁ = d * z₂ := by omega
  have hdvdW : d ∣ M * (u₂ - u₁) := by
    refine (Nat.dvd_add_left (Nat.dvd_mul_right d z₁)).mp ?_
    rw [hz]
    exact Nat.dvd_mul_right d z₂
  exact hcop.dvd_of_dvd_mul_left hdvdW

private lemma card_filter_le (M c T d : ℕ) (hd : 0 < d) (hcop : Nat.Coprime d M)
    (hcM : c + 1 ≤ M) :
    ((Finset.range T).filter (fun u => d ∣ M * (u + 1) - 1 - c)).card ≤ T / d + 1 := by
  have hcore : ∀ u₁ u₂ : ℕ,
      u₁ ∈ (Finset.range T).filter (fun u => d ∣ M * (u + 1) - 1 - c) →
      u₂ ∈ (Finset.range T).filter (fun u => d ∣ M * (u + 1) - 1 - c) → u₁ ≤ u₂ →
      u₁ / d = u₂ / d → u₁ = u₂ := by
    intro u₁ u₂ h₁mem h₂mem hle hdiv
    obtain ⟨-, hd₁⟩ := Finset.mem_filter.mp h₁mem
    obtain ⟨-, hd₂⟩ := Finset.mem_filter.mp h₂mem
    have hdvd := dvd_sub_of_two M c d u₁ u₂ hcop hcM hle hd₁ hd₂
    obtain ⟨w, hw⟩ := hdvd
    have hu : u₂ = u₁ + d * w := by omega
    have hsplitdiv : (u₁ + d * w) / d = u₁ / d + w := Nat.add_mul_div_left u₁ w hd
    rw [hu, hsplitdiv] at hdiv
    have hw : w = 0 := by omega
    have hdw : d * w = 0 := by rw [hw, Nat.mul_zero]
    omega
  have hinj : Set.InjOn (fun u => u / d)
      ((Finset.range T).filter (fun u => d ∣ M * (u + 1) - 1 - c) : Finset ℕ) := by
    intro a ha b hb hab
    by_cases hle : a ≤ b
    · exact hcore a b ha hb hle hab
    · exact (hcore b a hb ha (by omega) hab.symm).symm
  have himg : ∀ u ∈ (Finset.range T).filter (fun u => d ∣ M * (u + 1) - 1 - c),
      u / d ∈ Finset.range (T / d + 1) := by
    intro u hu
    obtain ⟨huT, -⟩ := Finset.mem_filter.mp hu
    have hlt : u < T := Finset.mem_range.mp huT
    have hle : u / d ≤ T / d := Nat.div_le_div_right (by omega : u ≤ T)
    exact Finset.mem_range.mpr (by omega)
  have hcard := Finset.card_image_of_injOn (f := fun u => u / d) hinj
  rw [← hcard]
  have hsub : ((Finset.range T).filter (fun u => d ∣ M * (u + 1) - 1 - c)).image
      (fun u => u / d) ⊆ Finset.range (T / d + 1) := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    exact himg u hu
  have h := Finset.card_le_card hsub
  rwa [Finset.card_range] at h

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1_H2_R1.H2 := by
  intro k hk C hC
  refine ⟨8 * C * (k + 1), ?_⟩
  intro B hB
  have hB8 : 8 * C * (k + 1) ≤ B := by omega
  have hfac : B ≤ B.factorial := Nat.self_le_factorial B
  have hfacpow : B.factorial ≤ B.factorial ^ (k + 1) := by
    have h := Nat.pow_le_pow_right (Nat.factorial_pos B) (by omega : (1 : ℕ) ≤ k + 1)
    rwa [pow_one] at h
  have hMk : k + 2 ≤ B.factorial ^ (k + 1) := by omega
  refine ⟨16 * C * C * (k + 1) * (k + 1) * B.factorial ^ (k + 1) + 1, ?_⟩
  intro T hT
  have hT1 : 1 ≤ T := by omega
  set M := B.factorial ^ (k + 1) with hM
  set X := Nat.sqrt (M * T) with hX
  set P := (Finset.range (X + 1)).filter (fun p => p.Prime ∧ B < p) with hP
  have hM1 : 1 ≤ M := by omega
  have hMT : 1 ≤ M * T := by
    have hle : M ≤ M * T := Nat.le_mul_of_pos_right M (by omega)
    omega
  have hXsq : X * X ≤ M * T := by
    rw [hX]
    exact Nat.sqrt_le (M * T)
  have hX1 : 1 ≤ X := by
    rw [hX]
    exact (Nat.le_sqrt).mpr (by omega)
  have hXle : 4 * C * (k + 1) * X ≤ T := by
    have hT2 : (4 * C * (k + 1)) * (4 * C * (k + 1)) * M ≤ T := by
      have e : (4 * C * (k + 1)) * (4 * C * (k + 1)) * M = 16 * C * C * (k + 1) * (k + 1) * M := by ring
      omega
    have hA : (4 * C * (k + 1) * X) * (4 * C * (k + 1) * X) ≤ T * T := by
      have e1 : (4 * C * (k + 1) * X) * (4 * C * (k + 1) * X)
          = (4 * C * (k + 1)) * (4 * C * (k + 1)) * (X * X) := by ring
      have e2 : (4 * C * (k + 1)) * (4 * C * (k + 1)) * (X * X)
          ≤ (4 * C * (k + 1)) * (4 * C * (k + 1)) * (M * T) := Nat.mul_le_mul_left _ hXsq
      have e3 : (4 * C * (k + 1)) * (4 * C * (k + 1)) * (M * T)
          = ((4 * C * (k + 1)) * (4 * C * (k + 1)) * M) * T := by ring
      have e4 : ((4 * C * (k + 1)) * (4 * C * (k + 1)) * M) * T ≤ T * T :=
        Nat.mul_le_mul_right T hT2
      omega
    exact Nat.mul_self_le_mul_self_iff.mp hA
  have hPc : P.card ≤ X + 1 := by
    rw [hP]
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range (X + 1))
  have hsub : (Finset.range T).filter (fun u =>
      let n := M * (u + 1) - 1
      ∃ i ≤ k, ∃ p, p.Prime ∧ B < p ∧ p ^ 2 ∣ n - i) ⊆
    (Finset.range (k + 1)).biUnion (fun i => P.biUnion (fun p =>
      (Finset.range T).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i))) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    have hu2 : ∃ i ≤ k, ∃ p, p.Prime ∧ B < p ∧ p ^ 2 ∣ M * (u + 1) - 1 - i := hu.2
    obtain ⟨i, hi, p, hp, hpB, hdvd⟩ := hu2
    have hu' : u < T := Finset.mem_range.mp hu.1
    have hik : i ≤ k := hi
    have hMu : M ≤ M * (u + 1) := Nat.le_mul_of_pos_right M (by omega)
    have hnpos : 1 ≤ M * (u + 1) - 1 - i := by omega
    have hp2 : p ^ 2 ≤ M * (u + 1) - 1 - i := Nat.le_of_dvd hnpos hdvd
    have hMuT : M * (u + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
    rw [Nat.pow_two p] at hp2
    have hpp : p * p ≤ M * T := by omega
    have hpX : p ≤ X := by
      rw [hX]
      exact (Nat.le_sqrt).mpr hpp
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
    refine Finset.mem_biUnion.mpr ⟨p, ?_, ?_⟩
    · rw [hP]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hpB⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hdvd⟩
  have hper : ∀ i ∈ Finset.range (k + 1), ∀ p ∈ P,
      ((Finset.range T).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i)).card ≤ T / p ^ 2 + 1 := by
    intro i hi p hpP
    have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
    rw [hP] at hpP
    obtain ⟨hr, hp, hpB⟩ := Finset.mem_filter.mp hpP
    have hpdvdF : ¬ p ∣ B.factorial := by
      intro h
      have h2 : p ≤ B := (Nat.Prime.dvd_factorial hp).mp h
      omega
    have hpdvdM : ¬ p ∣ M := by
      intro h
      rw [hM] at h
      exact hpdvdF (Nat.Prime.dvd_of_dvd_pow hp h)
    have hcop : (p ^ 2).Coprime M :=
      Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpdvdM)
    have hcM : i + 1 ≤ M := by omega
    have hd2 : 0 < p ^ 2 := pow_pos hp.pos 2
    exact card_filter_le M i T (p ^ 2) hd2 hcop hcM
  have hsumbound : ((Finset.range T).filter (fun u =>
      let n := M * (u + 1) - 1
      ∃ i ≤ k, ∃ p, p.Prime ∧ B < p ∧ p ^ 2 ∣ n - i)).card ≤
      (k + 1) * (∑ p ∈ P, T / p ^ 2 + P.card) := by
    calc ((Finset.range T).filter (fun u =>
        let n := M * (u + 1) - 1
        ∃ i ≤ k, ∃ p, p.Prime ∧ B < p ∧ p ^ 2 ∣ n - i)).card
        ≤ ((Finset.range (k + 1)).biUnion (fun i => P.biUnion (fun p =>
            (Finset.range T).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i)))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ i ∈ Finset.range (k + 1),
            (P.biUnion (fun p =>
              (Finset.range T).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ i ∈ Finset.range (k + 1),
            ∑ p ∈ P, ((Finset.range T).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i)).card :=
          Finset.sum_le_sum (fun i _ => Finset.card_biUnion_le)
      _ ≤ ∑ i ∈ Finset.range (k + 1), ∑ p ∈ P, (T / p ^ 2 + 1) :=
          Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun p hp => hper i hi p hp))
      _ = (k + 1) * (∑ p ∈ P, (T / p ^ 2 + 1)) := by
          rw [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]
      _ = (k + 1) * (∑ p ∈ P, T / p ^ 2 + ∑ p ∈ P, 1) := by
          rw [Finset.sum_add_distrib]
      _ = (k + 1) * (∑ p ∈ P, T / p ^ 2 + P.card) := by
          simp only [Finset.sum_const, Nat.nsmul_eq_mul, mul_one]
  have hsubP : P ⊆ (Finset.range (X + 1)).filter (fun n => B < n) := by
    intro x hx
    rw [hP] at hx
    obtain ⟨h1, -, h3⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨h1, h3⟩
  have hU : ∑ p ∈ P, T / p ^ 2 ≤ T / B := by
    by_cases hXB : B ≤ X
    · have hBXeq : B + (X - B) = X := by omega
      have h1 : ∑ p ∈ P, T / p ^ 2 ≤
          ∑ n ∈ (Finset.range (X + 1)).filter (fun n => B < n), T / n ^ 2 :=
        Finset.sum_le_sum_of_subset hsubP
      have h2 : ∑ n ∈ (Finset.range (X + 1)).filter (fun n => B < n), T / n ^ 2
          = ∑ n ∈ Finset.range (X + 1), (if B < n then T / n ^ 2 else 0) := by
        rw [Finset.sum_filter]
      have h3 := telesc T B (by omega) (X - B)
      rw [hBXeq] at h3
      have htX : 0 ≤ T / X := Nat.zero_le (T / X)
      omega
    · have hempty : (Finset.range (X + 1)).filter (fun n => B < n) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr ?_
        intro n hn
        have h := Finset.mem_range.mp hn
        omega
      have hPE : P = ∅ := by
        refine Finset.subset_empty.mp ?_
        intro x hx
        have hxe := hsubP hx
        rw [hempty] at hxe
        exact hxe
      rw [hPE, Finset.sum_empty]
      exact Nat.zero_le _
  have key1 : C * (k + 1) * (T / B) ≤ T / 8 := by
    have e1 : 8 * (C * (k + 1) * (T / B)) = (8 * C * (k + 1)) * (T / B) := by ring
    have e2 : (8 * C * (k + 1)) * (T / B) ≤ B * (T / B) := Nat.mul_le_mul_right _ hB8
    have e3 : B * (T / B) ≤ T := Nat.mul_div_le T B
    omega
  have key2 : C * (k + 1) * (2 * X) ≤ T / 2 := by
    have e1 : 2 * (C * (k + 1) * (2 * X)) = (4 * C * (k + 1)) * X := by ring
    have e2 : (4 * C * (k + 1)) * X ≤ T := hXle
    omega
  have h5 : (k + 1) * (∑ p ∈ P, T / p ^ 2 + P.card) ≤ (k + 1) * (T / B + (X + 1)) := by
    refine Nat.mul_le_mul_left _ ?_
    have hA := hU
    have hBc := hPc
    omega
  have h6 : C * ((Finset.range T).filter (fun u =>
      let n := M * (u + 1) - 1
      ∃ i ≤ k, ∃ p, p.Prime ∧ B < p ∧ p ^ 2 ∣ n - i)).card
      ≤ C * ((k + 1) * (T / B + (X + 1))) :=
    Nat.mul_le_mul_left _ (le_trans hsumbound h5)
  have e7 : C * ((k + 1) * (T / B + (X + 1))) = C * (k + 1) * (T / B + (X + 1)) := by ring
  have e8 : C * (k + 1) * (T / B + (X + 1))
      = C * (k + 1) * (T / B) + C * (k + 1) * (X + 1) := by ring
  have e9 : C * (k + 1) * (X + 1) ≤ C * (k + 1) * (2 * X) := Nat.mul_le_mul_left _ (by omega)
  omega
