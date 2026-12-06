import OMAStatements.S_mo_182266
import Mathlib

namespace OMA.X182266
open Finset

theorem choose_mono_half (n r : ℕ) : ∀ d, 2 * (r + d) ≤ n → n.choose r ≤ n.choose (r + d) := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro h
    have h1 := ih (by omega)
    have h2 : r + d < n / 2 := by omega
    have := Nat.choose_le_succ_of_lt_half_left h2
    calc n.choose r ≤ n.choose (r + d) := h1
      _ ≤ n.choose (r + d + 1) := this
      _ = n.choose (r + (d+1)) := by rw [Nat.add_assoc]

theorem choose_le_of_bounds (v k j : ℕ) (hj : j ≤ v) (h1 : k ≤ j) (h2 : k + j ≤ v) :
    v.choose k ≤ v.choose j := by
  by_cases hh : 2 * j ≤ v
  · have := choose_mono_half v k (j - k) (by omega)
    rwa [show k + (j - k) = j by omega] at this
  · rw [← Nat.choose_symm hj]
    have := choose_mono_half v k (v - j - k) (by omega)
    rwa [show k + (v - j - k) = v - j by omega] at this

theorem inner_card {v : ℕ} [NeZero v] (D : Finset (ZMod v)) (a : ZMod v) :
    (univ.filter fun b => a + b ∈ D).card = D.card := by
  apply Finset.card_nbij' (fun b => a + b) (fun c => c - a)
  · intro b hb
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hb
    simpa using hb
  · intro c hc
    simp only [mem_coe] at hc
    simp [hc]
  · intro b _
    simp
  · intro c _
    simp

theorem sum_diff {v : ℕ} [NeZero v] (D : Finset (ZMod v)) :
    ∑ b : ZMod v, OMA.S_mo_182266.differenceCount D b = D.card * D.card := by
  unfold OMA.S_mo_182266.differenceCount
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  rw [Finset.sum_const_nat (m := D.card)]
  intro a _
  rw [← Finset.card_filter]
  exact inner_card D a

theorem key {v : ℕ} [NeZero v] (n : ℕ) (D : Finset (ZMod v))
    (hD : D ∈ OMA.S_mo_182266.ofOrder v n) :
    D.card * D.card + v * n = v * D.card + n ∧ D.card ≤ v := by
  unfold OMA.S_mo_182266.ofOrder at hD
  simp only [mem_filter, mem_univ, true_and] at hD
  obtain ⟨hn, hb⟩ := hD
  have hcard : D.card ≤ v := by
    have := Finset.card_le_univ D
    rwa [ZMod.card] at this
  refine ⟨?_, hcard⟩
  have hs := sum_diff D
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod v))] at hs
  have h0 : OMA.S_mo_182266.differenceCount D 0 = D.card := by
    unfold OMA.S_mo_182266.differenceCount
    simp
  have hrest : ∑ x ∈ univ.erase (0 : ZMod v), OMA.S_mo_182266.differenceCount D x
      = (v - 1) * (D.card - n) := by
    rw [Finset.sum_congr rfl (g := fun _ => D.card - n)]
    · rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card,
        smul_eq_mul]
    · intro x hx
      exact hb x (Finset.ne_of_mem_erase hx)
  rw [h0, hrest] at hs
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by have := NeZero.ne v; omega⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  rw [hm] at hs ⊢
  simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left] at hs
  nlinarith [hs]

theorem arith (v n k : ℕ) (hv : 2 ≤ v) (h : k * k + v * n = v * k + n) (hk : 2 * k < v) :
    k ≤ 2 * n ∧ k + 2 * n ≤ v := by
  constructor
  · by_contra hc
    push Not at hc
    nlinarith
  · by_contra hc
    push Not at hc
    nlinarith

theorem bound (v n : ℕ) [NeZero v] (hv : 2 ≤ v) :
    (OMA.S_mo_182266.ofOrder v n).card ≤ 2 * v.choose (2 * n) := by
  rcases (OMA.S_mo_182266.ofOrder v n).eq_empty_or_nonempty with h | ⟨D0, hD0⟩
  · simp [h]
  obtain ⟨hk, hkv⟩ := key n D0 hD0
  set k := D0.card with hkdef
  have hsub : OMA.S_mo_182266.ofOrder v n ⊆ powersetCard k univ ∪ powersetCard (v - k) univ := by
    intro D hD
    obtain ⟨h1, h2⟩ := key n D hD
    have hor : D.card = k ∨ D.card = v - k := by
      have h1' : ((D.card:ℤ)) * D.card + (v:ℤ) * n = v * D.card + n := by exact_mod_cast h1
      have hk' : ((k:ℤ)) * k + (v:ℤ) * n = v * k + n := by exact_mod_cast hk
      have hz : ((D.card:ℤ) - k) * ((D.card:ℤ) + k - v) = 0 := by
        linear_combination h1' - hk'
      rcases mul_eq_zero.mp hz with hz | hz
      · left; omega
      · right; omega
    rcases hor with hor | hor
    · exact mem_union_left _ (mem_powersetCard.mpr ⟨subset_univ _, hor⟩)
    · exact mem_union_right _ (mem_powersetCard.mpr ⟨subset_univ _, hor⟩)
  have hc := Finset.card_le_card hsub
  by_cases h2k : 2 * k = v
  · -- then v = 2, k = 1, n = 1
    have hk1 : 1 ≤ k := by omega
    have hk' : ((k:ℤ)) * k + (v:ℤ) * n = v * k + n := by exact_mod_cast hk
    have hvk : (v:ℤ) = 2 * k := by exact_mod_cast h2k.symm
    have hm : (2 * (k:ℤ) - 1) * (4 * n - (2 * k - 1) - 2) = 1 := by
      rw [hvk] at hk'
      linear_combination 4 * hk'
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hm with h | h
    · have hk1 : k = 1 := by omega
      have hv2 : v = 2 := by omega
      have hn : n = 1 := by
        rw [hk1, hv2] at hk
        omega
      have : v - k = k := by omega
      rw [this, Finset.union_self, Finset.card_powersetCard, Finset.card_univ, ZMod.card] at hc
      subst hn
      have e1 : v.choose k = 2 := by rw [hk1, Nat.choose_one_right]; omega
      have e2 : v.choose (2 * 1) = 1 := by rw [show 2 * 1 = v by omega, Nat.choose_self]
      omega
    · omega
  · have hu := (Finset.card_union_le _ _).trans' hc
    rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ, ZMod.card,
      Nat.choose_symm hkv] at hu
    have hkey : v.choose k ≤ v.choose (2 * n) := by
      rcases Nat.lt_or_ge (2 * k) v with hlt | hge
      · obtain ⟨a1, a2⟩ := arith v n k hv hk hlt
        exact choose_le_of_bounds v k (2 * n) (by omega) a1 a2
      · have hk2 : (v - k) * (v - k) + v * n = v * (v - k) + n := by
          have hk' : ((k:ℤ)) * k + (v:ℤ) * n = v * k + n := by exact_mod_cast hk
          zify [hkv]
          linear_combination hk'
        obtain ⟨a1, a2⟩ := arith v n (v - k) hv hk2 (by omega)
        rw [← Nat.choose_symm hkv]
        exact choose_le_of_bounds v (v - k) (2 * n) (by omega) a1 a2
    omega

end OMA.X182266

theorem OMA.solution : type_of% @OMA.S_mo_182266.main := by
  intro v n _
  split_ifs with hv1
  · subst hv1
    calc (OMA.S_mo_182266.ofOrder 1 n).card ≤ Fintype.card (Finset (ZMod 1)) :=
          Finset.card_le_univ _
      _ = 2 := by simp [Fintype.card_finset]
  · have hv : 2 ≤ v := by have := NeZero.ne v; omega
    exact OMA.X182266.bound v n hv
