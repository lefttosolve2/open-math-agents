import OMAReductions.R_Erdos396_erdos_396_R13
import Mathlib

open Finset

namespace OMAR13H1Aux

theorem step (T m : ℕ) (hm : 0 < m) : T / ((m + 1) ^ 2) + T / (m + 1) ≤ T / m := by
  rw [Nat.le_div_iff_mul_le hm]
  have ha : T / (m + 1) * (m + 1) ≤ T := Nat.div_mul_le_self T (m + 1)
  have hb : T / ((m + 1) ^ 2) * (m + 1) ≤ T / (m + 1) := by
    rw [pow_two, ← Nat.div_div_eq_div_mul]
    exact Nat.div_mul_le_self _ _
  generalize T / (m + 1) = a at ha hb ⊢
  generalize T / ((m + 1) ^ 2) = b at hb ⊢
  nlinarith

theorem tele (T B : ℕ) (hB : 0 < B) : ∀ m : ℕ,
    (∑ n ∈ Ioc B (B + m), T / n ^ 2) + T / (B + m) ≤ T / B := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show B + (m + 1) = (B + m) + 1 by omega, Finset.sum_Ioc_succ_top (by omega)]
    have := step T (B + m) (by omega)
    omega

theorem sum_le (T B s : ℕ) (hB : 0 < B) : (∑ n ∈ Ioc B s, T / n ^ 2) ≤ T / B := by
  calc (∑ n ∈ Ioc B s, T / n ^ 2) ≤ ∑ n ∈ Ioc B (B + (s - B)), T / n ^ 2 :=
        Finset.sum_le_sum_of_subset (Finset.Ioc_subset_Ioc_right (by omega))
    _ ≤ T / B := le_trans (Nat.le_add_right _ _) (tele T B hB (s - B))

/-- residue-class count -/
theorem card_S (M T i p : ℕ) (hp : p.Prime) (hcop : Nat.Coprime (p ^ 2) M) (hiM : i + 1 < M) :
    ((range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - 1 - i)).card ≤ T / p ^ 2 + 1 := by
  have hq : 0 < p ^ 2 := pow_pos hp.pos 2
  calc ((range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - 1 - i)).card
      ≤ (range (T / p ^ 2 + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun t => t / p ^ 2)
        · intro t ht
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at ht
          simp only [Finset.coe_range, Set.mem_Iio]
          exact Nat.lt_succ_of_le (Nat.div_le_div_right ht.1.le)
        · intro t ht t' ht' heq
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at ht ht'
          have hmod : ∀ u, M * (u + 1) - 1 - i = M * (u + 1) - (1 + i) := fun u => by omega
          have hle : ∀ u, 1 + i ≤ M * (u + 1) := fun u => by
            have : M ≤ M * (u + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos u)
            omega
          have e1 : 1 + i ≡ M * (t + 1) [MOD p ^ 2] :=
            (Nat.modEq_iff_dvd' (hle t)).mpr (by rw [← hmod]; exact ht.2)
          have e2 : 1 + i ≡ M * (t' + 1) [MOD p ^ 2] :=
            (Nat.modEq_iff_dvd' (hle t')).mpr (by rw [← hmod]; exact ht'.2)
          have e3 : M * (t + 1) ≡ M * (t' + 1) [MOD p ^ 2] := e1.symm.trans e2
          have e4 : t + 1 ≡ t' + 1 [MOD p ^ 2] :=
            Nat.ModEq.cancel_left_of_coprime hcop e3
          have e5 : t % p ^ 2 = t' % p ^ 2 := Nat.ModEq.add_right_cancel' 1 e4
          have h1 := Nat.div_add_mod t (p ^ 2)
          have h2 := Nat.div_add_mod t' (p ^ 2)
          simp only at heq
          rw [heq, e5] at h1
          omega
    _ = T / p ^ 2 + 1 := Finset.card_range _

end OMAR13H1Aux

open OMAR13H1Aux in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R13.H1 := by
  intro k B M T hkM hB hkB hM
  classical
  set s := Nat.sqrt (M * T) with hs
  let P := (Ioc B s).filter Nat.Prime
  let S := fun i p => (range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - 1 - i)
  refine ⟨(range (k + 1)).biUnion (fun i => P.biUnion (fun p => S i p)), ?_, ?_⟩
  · have hper : ∀ i ∈ range (k + 1), (P.biUnion (fun p => S i p)).card ≤ T / B + s := by
      intro i hi
      have hi' : i + 1 < M := by rw [Finset.mem_range] at hi; omega
      calc (P.biUnion (fun p => S i p)).card ≤ ∑ p ∈ P, (S i p).card := Finset.card_biUnion_le
        _ ≤ ∑ p ∈ P, (T / p ^ 2 + 1) := by
            apply Finset.sum_le_sum
            intro p hp
            simp only [P, Finset.mem_filter, Finset.mem_Ioc] at hp
            have hpM : ¬ p ∣ M := fun h => by have := hM p hp.2 h; omega
            have hcop : Nat.Coprime (p ^ 2) M :=
              Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp.2).mpr hpM)
            exact card_S M T i p hp.2 hcop hi'
        _ ≤ ∑ p ∈ Ioc B s, (T / p ^ 2 + 1) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = (∑ p ∈ Ioc B s, T / p ^ 2) + (Ioc B s).card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ T / B + s := by
            have h1 := sum_le T B s (by omega)
            have h2 : (Ioc B s).card = s - B := Nat.card_Ioc B s
            omega
    calc ((range (k + 1)).biUnion (fun i => P.biUnion (fun p => S i p))).card
        ≤ ∑ i ∈ range (k + 1), (P.biUnion (fun p => S i p)).card := Finset.card_biUnion_le
      _ ≤ ∑ i ∈ range (k + 1), (T / B + s) := Finset.sum_le_sum hper
      _ = (k + 1) * (T / B + s) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  · intro t ht i hi p hp hBp hdvd
    simp only [Finset.mem_biUnion, Finset.mem_range]
    refine ⟨i, by omega, p, ?_, ?_⟩
    · simp only [P, Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨hBp, ?_⟩, hp⟩
      rw [hs, Nat.le_sqrt']
      have hpos : 0 < M * (t + 1) - 1 - i := by
        have : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
        omega
      have h1 := Nat.le_of_dvd hpos hdvd
      have h2 : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M ht
      omega
    · simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨ht, hdvd⟩
