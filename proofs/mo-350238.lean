import OMAStatements.S_mo_350238
import Mathlib

namespace OMA_mo_350238

private lemma sign_addRight_one (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    Equiv.Perm.sign (Equiv.addRight (1 : ZMod n)) = (-1 : ℤˣ) ^ (n - 1) := by
  let r : Equiv.Perm (ZMod n) := Equiv.addRight (1 : ZMod n)
  have h1ne : (1 : ZMod n) ≠ 0 := by
    intro h
    have hdvd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using h)
    have : n ≤ 1 := Nat.le_of_dvd one_pos hdvd
    omega
  have hsupp : r.support = Finset.univ := by
    ext x
    simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
    change x + 1 ≠ x
    intro h
    have : (1 : ZMod n) = 0 := by
      have := congrArg (fun y => y - x) h
      simpa using this
    exact h1ne this
  have hpow : ∀ k : ℕ, (r ^ k) (0 : ZMod n) = (k : ZMod n) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      change (k : ZMod n) + 1 = ((k + 1 : ℕ) : ZMod n)
      push_cast; rfl
  have hcyc : r.IsCycle := by
    refine ⟨0, ?_, ?_⟩
    · change (0 : ZMod n) + 1 ≠ 0
      simpa using h1ne
    · intro x _
      refine ⟨(x.val : ℤ), ?_⟩
      rw [zpow_natCast, hpow, ZMod.natCast_zmod_val]
  rw [hcyc.sign, hsupp, Finset.card_univ, ZMod.card]
  have hn1 : n = (n - 1) + 1 := by omega
  conv_lhs => rw [hn1]
  rw [pow_succ, mul_neg_one, neg_neg]

private lemma sign_neg_odd (m : ℕ) [NeZero (2 * m + 1)] :
    Equiv.Perm.sign (Equiv.neg (ZMod (2 * m + 1))) = (-1 : ℤˣ) ^ m := by
  let n := 2 * m + 1
  haveI : NeZero n := inferInstance
  -- Express Equiv.neg as product of m disjoint swaps (k, -k) for k = 1..m
  let f : ℕ → Equiv.Perm (ZMod n) := fun k => Equiv.swap ((k + 1 : ℕ) : ZMod n) (-((k + 1 : ℕ) : ZMod n))
  have hne : ∀ k < m, ((k + 1 : ℕ) : ZMod n) ≠ -((k + 1 : ℕ) : ZMod n) := by
    intro k hk h
    have h2 : ((2 * (k + 1) : ℕ) : ZMod n) = 0 := by
      have hadd : ((2 * (k + 1) : ℕ) : ZMod n) = ((k + 1 : ℕ) : ZMod n) + ((k + 1 : ℕ) : ZMod n) := by
        push_cast; ring
      rw [hadd]
      conv_lhs => rhs; rw [h]
      exact add_neg_cancel _
    have hdvd : n ∣ 2 * (k + 1) := (ZMod.natCast_eq_zero_iff (2 * (k + 1)) n).mp h2
    have hle : n ≤ 2 * (k + 1) := Nat.le_of_dvd (by omega) hdvd
    omega
  have hval_pos : ∀ k < m, (((k + 1 : ℕ) : ZMod n)).val = k + 1 := by
    intro k hk
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hval_neg : ∀ k < m, (-((k + 1 : ℕ) : ZMod n)).val = n - (k + 1) := by
    intro k hk
    have h1 : (((k + 1 : ℕ) : ZMod n)) ≠ 0 := by
      intro h0
      have := congrArg ZMod.val h0
      rw [hval_pos k hk, ZMod.val_zero] at this
      omega
    rw [ZMod.neg_val, if_neg h1, hval_pos k hk]
  have hdisj : ∀ i < m, ∀ j < m, i ≠ j → Equiv.Perm.Disjoint (f i) (f j) := by
    intro i hi j hj hij
    apply Equiv.Perm.disjoint_iff_disjoint_support.mpr
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have hxi' : x = ((i + 1 : ℕ) : ZMod n) ∨ x = -((i + 1 : ℕ) : ZMod n) := by
      have := Equiv.Perm.support_swap (hne i hi)
      rw [this] at hxi
      simpa using hxi
    have hxj' : x = ((j + 1 : ℕ) : ZMod n) ∨ x = -((j + 1 : ℕ) : ZMod n) := by
      have := Equiv.Perm.support_swap (hne j hj)
      rw [this] at hxj
      simpa using hxj
    rcases hxi' with rfl | rfl <;> rcases hxj' with h | h <;>
      (have hv := congrArg ZMod.val h;
       try rw [hval_pos i hi] at hv;
       try rw [hval_neg i hi] at hv;
       try rw [hval_pos j hj] at hv;
       try rw [hval_neg j hj] at hv;
       omega)
  have hprod_eq : ∀ k ≤ m, ∀ x : ZMod n,
      ((List.range k).map f).prod x =
        if (1 ≤ x.val ∧ x.val ≤ k) ∨ (n - k ≤ x.val ∧ x.val < n) then -x else x := by
    intro k hk
    induction k with
    | zero =>
      intro x
      simp only [List.range_zero, List.map_nil, List.prod_nil, Equiv.Perm.coe_one, id_eq]
      split_ifs with h
      · omega
      · rfl
    | succ k ih =>
      intro x
      rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
        Equiv.Perm.mul_apply]
      have ihx := ih (by omega) (f k x)
      rw [ihx]
      have hkp : (((k + 1 : ℕ) : ZMod n)).val = k + 1 := hval_pos k (by omega)
      have hkn : (-((k + 1 : ℕ) : ZMod n)).val = n - (k + 1) := hval_neg k (by omega)
      by_cases hx1 : x = ((k + 1 : ℕ) : ZMod n)
      · subst hx1
        have hfx : f k (((k + 1 : ℕ) : ZMod n)) = -((k + 1 : ℕ) : ZMod n) := Equiv.swap_apply_left _ _
        rw [hfx, hkn, hkp]
        split_ifs <;> first | rfl | omega
      · by_cases hx2 : x = -((k + 1 : ℕ) : ZMod n)
        · subst hx2
          have hfx : f k (-((k + 1 : ℕ) : ZMod n)) = ((k + 1 : ℕ) : ZMod n) := Equiv.swap_apply_right _ _
          rw [hfx, hkp, hkn, neg_neg]
          split_ifs <;> first | rfl | omega
        · have hfx : f k x = x := Equiv.swap_apply_of_ne_of_ne hx1 hx2
          rw [hfx]
          have hv1 : x.val ≠ k + 1 := by
            intro hv
            apply hx1
            apply ZMod.val_injective n
            rw [hv, hkp]
          have hv2 : x.val ≠ n - (k + 1) := by
            intro hv
            apply hx2
            apply ZMod.val_injective n
            rw [hv, hkn]
          split_ifs <;> first | rfl | omega
  have hneg_eq : Equiv.neg (ZMod n) = ((List.range m).map f).prod := by
    ext x
    rw [hprod_eq m le_rfl x]
    change -x = _
    have hlt : x.val < n := ZMod.val_lt x
    by_cases hx0 : x.val = 0
    · have hx : x = 0 := by
        apply ZMod.val_injective n
        rw [hx0, ZMod.val_zero]
      subst hx
      split_ifs with h
      · omega
      · simp
    · split_ifs with h
      · rfl
      · omega
  rw [hneg_eq, map_list_prod]
  have hmap : (((List.range m).map f).map (Equiv.Perm.sign : Equiv.Perm (ZMod n) →* ℤˣ)) =
      List.replicate m (-1 : ℤˣ) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
      exact Equiv.Perm.sign_swap (hne i (by simpa using hi2))
  rw [hmap, List.prod_replicate]

end OMA_mo_350238

theorem OMA.solution : type_of% @OMA.S_mo_350238.main := by
  intro n _ hn
  rw [Subgroup.closure_le]
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe,
    Equiv.Perm.mem_alternatingGroup]
  rw [OMA_mo_350238.sign_addRight_one n hn]
  have hneg1_pow : ∀ k : ℕ, ((-1 : ℤˣ) ^ k = 1 ↔ Even k) := by
    intro k
    rw [neg_one_pow_eq_one_iff_even]
    decide
  constructor
  · rintro ⟨hr, hs⟩
    have heven : Even (n - 1) := (hneg1_pow (n - 1)).mp hr
    obtain ⟨m, hm⟩ := heven
    have hn_eq : n = 2 * m + 1 := by omega
    have hs' : Equiv.Perm.sign (Equiv.neg (ZMod n)) = (-1 : ℤˣ) ^ m := by
      clear hr hs hm hn
      revert ‹NeZero n›
      rw [hn_eq]
      intro _
      exact OMA_mo_350238.sign_neg_odd m
    rw [hs'] at hs
    have hm_even : Even m := (hneg1_pow m).mp hs
    obtain ⟨q, hq⟩ := hm_even
    omega
  · intro hmod
    let m := 2 * (n / 4)
    have hm_eq : n = 2 * m + 1 := by omega
    constructor
    · rw [hneg1_pow]
      exact ⟨m, by omega⟩
    · have hs' : Equiv.Perm.sign (Equiv.neg (ZMod n)) = (-1 : ℤˣ) ^ m := by
        clear hmod hn
        revert ‹NeZero n›
        rw [hm_eq]
        intro _
        exact OMA_mo_350238.sign_neg_odd m
      rw [hs', hneg1_pow]
      exact ⟨n / 4, by omega⟩
