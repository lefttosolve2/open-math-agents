import OMAStatements.S_mo_182266

namespace OMA.Sol182266
open OMA.S_mo_182266 Finset

theorem choose_mono_half {v a b : ℕ} (hab : a ≤ b) (hb : b ≤ v / 2) :
    v.choose a ≤ v.choose b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem choose_between {v j m : ℕ} (h1 : j ≤ m) (h2 : m ≤ v - j) :
    v.choose j ≤ v.choose m := by
  by_cases hm : m ≤ v / 2
  · exact choose_mono_half h1 hm
  · rw [← Nat.choose_symm (show m ≤ v by omega)]
    exact choose_mono_half (by omega) (by omega)

theorem term_half (v n k : ℕ) (hv : 2 ≤ v) (hk2 : 2 * k ≤ v) (hne : ¬ (v = 2 ∧ n = 1))
    (h : (k : ℤ) * ((v : ℤ) - k) = ((v : ℤ) - 1) * n) : v.choose k ≤ v.choose (2 * n) := by
  rcases Nat.lt_or_ge (2 * k) v with hlt | hge
  · have h1 : k ≤ 2 * n := by
      by_contra hc
      have hc' : (2 * n + 1 : ℤ) ≤ k := by exact_mod_cast (by omega : 2 * n + 1 ≤ k)
      have hw : (k : ℤ) ≤ (v : ℤ) - k := by
        have : (2 * k : ℤ) ≤ v := by exact_mod_cast hk2
        linarith
      nlinarith
    have h2 : 2 * n ≤ v - k := by
      have hlt' : (2 * k + 1 : ℤ) ≤ v := by exact_mod_cast hlt
      have hv' : (2 : ℤ) ≤ v := by exact_mod_cast hv
      have : (2 * n : ℤ) ≤ (v : ℤ) - k := by
        by_contra hc
        push_neg at hc
        nlinarith
      have hkv : k ≤ v := by omega
      zify [hkv]
      linarith
    exact choose_between h1 h2
  · exfalso
    have hv2 : v = 2 * k := by omega
    subst hv2
    have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have e : (k : ℤ) * k = (2 * k - 1) * n := by push_cast at h; linarith
    rcases le_or_gt (2 * (n : ℤ)) k with c | c
    · nlinarith
    rcases le_or_gt (k + 2 : ℤ) (2 * n) with d | d
    · nlinarith
    have hn : 2 * (n : ℤ) = k + 1 := by omega
    have hk : (k : ℤ) = 1 := by nlinarith
    have hk' : k = 1 := by exact_mod_cast hk
    have hn' : n = 1 := by omega
    exact hne ⟨by omega, hn'⟩

theorem term_bound (v n k : ℕ) (hv : 2 ≤ v) (hkv : k ≤ v) (hne : ¬ (v = 2 ∧ n = 1))
    (h : (k : ℤ) * ((v : ℤ) - k) = ((v : ℤ) - 1) * n) : v.choose k ≤ v.choose (2 * n) := by
  by_cases hk2 : 2 * k ≤ v
  · exact term_half v n k hv hk2 hne h
  · rw [← Nat.choose_symm hkv]
    apply term_half v n (v - k) hv (by omega) hne
    push_cast [hkv]
    linarith [h]

theorem dc_sum {v : ℕ} [NeZero v] (D : Finset (ZMod v)) :
    ∑ b, differenceCount D b = D.card * D.card := by
  classical
  unfold differenceCount
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have : ∀ a, (∑ b : ZMod v, if a + b ∈ D then 1 else 0) = D.card := by
    intro a
    rw [show (∑ b : ZMod v, if a + b ∈ D then 1 else 0) = ∑ c : ZMod v, if c ∈ D then 1 else 0 from
      Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun b => rfl)]
    rw [Finset.sum_boole]
    simp
  rw [Finset.sum_congr rfl (fun a _ => this a), Finset.sum_const, smul_eq_mul]

theorem case21 : (ofOrder 2 1).card ≤ 2 * Nat.choose 2 (2 * 1) := by decide

end OMA.Sol182266

open OMA.S_mo_182266 OMA.Sol182266 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_182266.main := by
  intro v n _
  classical
  by_cases hv1 : v = 1
  · subst hv1
    rw [if_pos rfl]
    calc (ofOrder 1 n).card ≤ (Finset.univ : Finset (Finset (ZMod 1))).card := Finset.card_le_univ _
      _ = 2 := by simp
  rw [if_neg hv1]
  have hv : 2 ≤ v := by have := NeZero.ne v; omega
  by_cases h21 : v = 2 ∧ n = 1
  · obtain ⟨rfl, rfl⟩ := h21
    exact case21
  let S := (Finset.range (v + 1)).filter
    (fun k : ℕ => (k : ℤ) * ((v : ℤ) - k) = ((v : ℤ) - 1) * n)
  have hsub : ofOrder v n ⊆ S.biUnion (fun k => Finset.powersetCard k Finset.univ) := by
    intro D hD
    simp only [ofOrder, Finset.mem_filter, Finset.mem_univ, true_and] at hD
    rw [Finset.mem_biUnion]
    have hDv : D.card ≤ v := by
      have := Finset.card_le_univ D
      rwa [ZMod.card] at this
    refine ⟨D.card, ?_, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have hs := dc_sum D
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)] at hs
    have h0 : differenceCount D 0 = D.card := by
      unfold differenceCount
      simp
    have hrest : ∑ b ∈ Finset.univ.erase (0 : ZMod v), differenceCount D b
        = (v - 1) * (D.card - n) := by
      rw [Finset.sum_congr rfl (fun b hb => hD.2 b (Finset.ne_of_mem_erase hb)),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ZMod.card, smul_eq_mul]
    rw [h0, hrest] at hs
    have hs' : ((D.card * D.card : ℕ) : ℤ) = ((D.card + (v - 1) * (D.card - n) : ℕ) : ℤ) := by
      rw [hs]
    push_cast [hD.1, show 1 ≤ v by omega] at hs'
    linear_combination (-1 : ℤ) * hs'
  have hcard : (ofOrder v n).card ≤ ∑ k ∈ S, v.choose k := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (le_of_eq ?_))
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.card_powersetCard, Finset.card_univ, ZMod.card]
  have hterm : ∀ k ∈ S, v.choose k ≤ v.choose (2 * n) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    exact term_bound v n k hv (by omega) h21 hk.2
  have hS2 : S.card ≤ 2 := by
    rcases S.eq_empty_or_nonempty with he | ⟨k1, hk1⟩
    · rw [he]; simp
    have hsub2 : S ⊆ {k1, v - k1} := by
      intro k hk
      have hk1' := (Finset.mem_filter.mp hk1)
      have hk' := (Finset.mem_filter.mp hk)
      rw [Finset.mem_range] at hk1' hk'
      have e : ((k : ℤ) - k1) * ((v : ℤ) - k - k1) = 0 := by
        linear_combination hk'.2 - hk1'.2
      rcases mul_eq_zero.mp e with e1 | e2
      · rw [Finset.mem_insert]; left; omega
      · rw [Finset.mem_insert, Finset.mem_singleton]; right; omega
    exact (Finset.card_le_card hsub2).trans Finset.card_le_two
  calc (ofOrder v n).card ≤ ∑ k ∈ S, v.choose k := hcard
    _ ≤ S.card • v.choose (2 * n) := Finset.sum_le_card_nsmul _ _ _ hterm
    _ ≤ 2 * v.choose (2 * n) := by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hS2
