import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R3_H2_R1

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R1.H2.R3.H2.R1.H2: hypothesis H2 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R1.H2.R3.H2.R1
-- Credit: @itsdior01
-- H2 := ∀ k B U : ℕ, k + 2 ≤ B → 0 < U →     let M := B.factorial ^ (k + 1)     ((range U).filter fun u =>       let n := M * (u + 1) - 1       ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ n - i).card ≤     (k + 1) * (U / B + Nat.sqrt (M * U))

open Finset

namespace SieveAux

lemma step_ineq (U c : ℕ) (hc : 1 ≤ c) : U / ((c+1)*(c+1)) + U / (c+1) ≤ U / c := by
  set a := U / (c+1) with ha
  have h1 : a * (c+1) ≤ U := Nat.div_mul_le_self U (c+1)
  have hb : U / ((c+1)*(c+1)) = a / (c+1) := by
    rw [ha, Nat.div_div_eq_div_mul]
  rw [hb]
  have h2 : a / (c+1) * (c+1) ≤ a := Nat.div_mul_le_self a (c+1)
  rw [Nat.le_div_iff_mul_le (by omega)]
  nlinarith

lemma tele (U B : ℕ) (hB : 1 ≤ B) : ∀ N, B ≤ N → (∑ m ∈ Ioc B N, U / (m*m)) + U / N ≤ U / B := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hBN ih =>
    rw [Finset.sum_Ioc_succ_top (by omega)]
    have := step_ineq U N (by omega)
    omega

lemma class_card (U q : ℕ) (_hq : 0 < q) (S : Finset ℕ) (hS : S ⊆ range U)
    (hmod : ∀ u ∈ S, ∀ v ∈ S, u % q = v % q) : S.card ≤ U / q + 1 := by
  have hinj : Set.InjOn (fun u => u / q) (S : Set ℕ) := by
    intro u hu v hv huv
    simp only at huv
    have := hmod u hu v hv
    rw [← Nat.div_add_mod u q, ← Nat.div_add_mod v q, huv, this]
  have himg : S.image (fun u => u / q) ⊆ range (U / q + 1) := by
    intro x hx
    simp only [mem_image] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    have := mem_range.mp (hS hu)
    rw [mem_range]
    have : u / q ≤ U / q := Nat.div_le_div_right (by omega)
    omega
  calc S.card = (S.image (fun u => u / q)).card := (card_image_of_injOn hinj).symm
    _ ≤ (range (U / q + 1)).card := card_le_card himg
    _ = U / q + 1 := card_range _

lemma residue (q M i u v : ℕ) (hcop : Nat.Coprime M q) (hu : 1 + i ≤ M*(u+1)) (hv : 1 + i ≤ M*(v+1))
    (du : q ∣ M*(u+1) - 1 - i) (dv : q ∣ M*(v+1) - 1 - i) : u % q = v % q := by
  rw [Nat.sub_sub] at du dv
  have eu := (ZMod.natCast_eq_zero_iff _ q).mpr du
  have ev := (ZMod.natCast_eq_zero_iff _ q).mpr dv
  rw [Nat.cast_sub hu] at eu
  rw [Nat.cast_sub hv] at ev
  push_cast at eu ev
  have hM : IsUnit (M : ZMod q) := (ZMod.unitOfCoprime M hcop).isUnit
  have : (M : ZMod q) * ((u : ZMod q) + 1) = (M : ZMod q) * ((v : ZMod q) + 1) := by
    rw [sub_eq_zero] at eu ev; rw [eu, ev]
  have h2 := hM.mul_left_cancel this
  have h3 : (u : ZMod q) = (v : ZMod q) := by simpa using h2
  exact (ZMod.natCast_eq_natCast_iff' u v q).mp h3


open scoped Classical in
lemma main (k B U : ℕ) (hkB : k + 2 ≤ B) (_hU : 0 < U) :
    ((range U).filter fun u =>
      ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ B.factorial ^ (k + 1) * (u + 1) - 1 - i).card ≤
    (k + 1) * (U / B + Nat.sqrt (B.factorial ^ (k + 1) * U)) := by
  set M := B.factorial ^ (k + 1) with hMdef
  set s := Nat.sqrt (M * U) with hs
  set P := (Ioc B s).filter Nat.Prime with hP
  have hM : k + 2 ≤ M := by
    have h1 : B ≤ B.factorial := Nat.self_le_factorial B
    have h2 : B.factorial ≤ B.factorial ^ (k + 1) :=
      Nat.le_self_pow (by omega) _
    omega
  have hcop : ∀ p, p.Prime → B < p → Nat.Coprime M (p * p) := by
    intro p hp hBp
    have hnd : ¬ p ∣ B.factorial := by
      rw [hp.dvd_factorial]; omega
    have hc : Nat.Coprime p B.factorial := (Nat.Prime.coprime_iff_not_dvd hp).mpr hnd
    have hc2 : Nat.Coprime p M := Nat.Coprime.pow_right _ hc
    exact (Nat.Coprime.mul_left hc2 hc2).symm
  -- bound for one i and one p
  have hC : ∀ i ≤ k, ∀ p ∈ P,
      ((range U).filter fun u => p ^ 2 ∣ M * (u + 1) - 1 - i).card ≤ U / (p * p) + 1 := by
    intro i hi p hpP
    have hpP' := mem_filter.mp hpP
    have hp : p.Prime := hpP'.2
    have hBp : B < p := (mem_Ioc.mp hpP'.1).1
    apply SieveAux.class_card U (p * p) (Nat.mul_pos hp.pos hp.pos) _ (filter_subset _ _)
    intro u hu v hv
    have hu' := mem_filter.mp hu
    have hv' := mem_filter.mp hv
    have hMu : M ≤ M * (u + 1) := Nat.le_mul_of_pos_right M (by omega)
    have hMv : M ≤ M * (v + 1) := Nat.le_mul_of_pos_right M (by omega)
    exact SieveAux.residue (p * p) M i u v (hcop p hp hBp) (by omega) (by omega)
      (by rw [← sq]; exact hu'.2) (by rw [← sq]; exact hv'.2)
  -- bound for one i
  have hA : ∀ i ≤ k,
      ((range U).filter fun u => ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ M * (u + 1) - 1 - i).card
        ≤ U / B + s := by
    intro i hi
    have hsub : ((range U).filter fun u => ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ M * (u + 1) - 1 - i)
        ⊆ P.biUnion (fun p => (range U).filter fun u => p ^ 2 ∣ M * (u + 1) - 1 - i) := by
      intro u hu
      obtain ⟨huU, p, hp, hBp, hdvd⟩ := mem_filter.mp hu
      have huU' := mem_range.mp huU
      rw [mem_biUnion]
      refine ⟨p, ?_, mem_filter.mpr ⟨huU, hdvd⟩⟩
      rw [hP, mem_filter, mem_Ioc]
      refine ⟨⟨hBp, ?_⟩, hp⟩
      have hMu : M ≤ M * (u + 1) := Nat.le_mul_of_pos_right M (by omega)
      have hMU : M * (u + 1) ≤ M * U := Nat.mul_le_mul_left M (by omega)
      have hpos : 0 < M * (u + 1) - 1 - i := by omega
      have hle : p ^ 2 ≤ M * (u + 1) - 1 - i := Nat.le_of_dvd hpos hdvd
      rw [hs, Nat.le_sqrt]
      rw [sq] at hle
      omega
    calc _ ≤ (P.biUnion (fun p => (range U).filter fun u => p ^ 2 ∣ M * (u + 1) - 1 - i)).card :=
          card_le_card hsub
      _ ≤ ∑ p ∈ P, ((range U).filter fun u => p ^ 2 ∣ M * (u + 1) - 1 - i).card := card_biUnion_le
      _ ≤ ∑ p ∈ P, (U / (p * p) + 1) := sum_le_sum (fun p hp => hC i hi p hp)
      _ = (∑ p ∈ P, U / (p * p)) + P.card := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      _ ≤ U / B + s := by
        have h1 : ∑ p ∈ P, U / (p * p) ≤ ∑ m ∈ Ioc B s, U / (m * m) :=
          sum_le_sum_of_subset (filter_subset _ _)
        have h2 : ∑ m ∈ Ioc B s, U / (m * m) ≤ U / B := by
          by_cases hBs : B ≤ s
          · exact le_trans (Nat.le_add_right _ _) (SieveAux.tele U B (by omega) s hBs)
          · rw [Ioc_eq_empty (by omega)]; simp
        have h3 : P.card ≤ s := by
          calc P.card ≤ (Ioc B s).card := card_filter_le _ _
            _ = s - B := Nat.card_Ioc B s
            _ ≤ s := Nat.sub_le s B
        omega
  have hsub : ((range U).filter fun u =>
      ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ M * (u + 1) - 1 - i)
      ⊆ (range (k + 1)).biUnion (fun i =>
          (range U).filter fun u => ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ M * (u + 1) - 1 - i) := by
    intro u hu
    obtain ⟨huU, i, hi, hrest⟩ := mem_filter.mp hu
    rw [mem_biUnion]
    exact ⟨i, mem_range.mpr (by omega), mem_filter.mpr ⟨huU, hrest⟩⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ i ∈ range (k + 1), ((range U).filter fun u =>
          ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ M * (u + 1) - 1 - i).card := card_biUnion_le
    _ ≤ ∑ i ∈ range (k + 1), (U / B + s) :=
          sum_le_sum (fun i hi => hA i (by have := mem_range.mp hi; omega))
    _ = (k + 1) * (U / B + s) := by rw [sum_const, card_range, smul_eq_mul]

end SieveAux


theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R3_H2_R1.H2 := by
  intro k B U hkB hU
  exact SieveAux.main k B U hkB hU
