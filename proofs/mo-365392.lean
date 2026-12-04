import OMAStatements.S_mo_365392

namespace OMA.S_mo_365392

private theorem chain_bounds {p q : ℕ} {gaps : List ℕ} (chain : GapChain p q gaps) :
    3 ≤ p ∧ q = p + 2 * gaps.sum ∧ ∀ k ∈ gaps, 0 < k := by
  induction chain with
  | single p hp ho =>
    simp [ho]
  | @step p q s k ks hp ho hk he hgap tail ih =>
    rcases ih with ⟨_, hs, hks⟩
    refine ⟨ho, ?_, ?_⟩
    · simp only [List.sum_cons]
      omega
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hk
      · exact hks j hj

private theorem chain_twin {p q : ℕ} {gaps : List ℕ}
    (chain : GapChain p q gaps) (one : 1 ∈ gaps) :
    ∃ t ≥ p, t.Prime ∧ (t + 2).Prime := by
  induction chain with
  | single p hp ho => simp at one
  | @step p q s k ks hp ho hk he hgap tail ih =>
    rcases List.mem_cons.mp one with rfl | one
    · refine ⟨p, le_rfl, hp, ?_⟩
      have hq : q.Prime := by
        cases tail with
        | single _ h _ => exact h
        | step h _ _ _ _ _ => exact h
      simpa [he] using hq
    · obtain ⟨t, ht, htPrime, htNext⟩ := ih one
      exact ⟨t, by omega, htPrime, htNext⟩

private theorem weight_lower {k : ℕ} (hk : 0 < k) : k + 1 ≤ gapWeight k := by
  unfold gapWeight
  have h := Nat.add_two_le_nth_prime (k - 1)
  omega

private theorem weight_strict {k : ℕ} (hk : 3 ≤ k) : k + 1 < gapWeight k := by
  unfold gapWeight
  have h := Nat.add_two_le_nth_prime (k - 1)
  have hp := (Nat.prime_nth_prime (k - 1)).eq_two_or_odd
  by_cases he : k % 2 = 1
  · omega
  · have hprev := Nat.add_two_le_nth_prime (k - 2)
    have hpPrev := (Nat.prime_nth_prime (k - 2)).eq_two_or_odd
    have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
      (show k - 2 < k - 1 by omega)
    change Nat.nth Nat.Prime (k - 2) < Nat.nth Nat.Prime (k - 1) at hmono
    omega

private theorem product_lower (gaps : List ℕ) (positive : ∀ k ∈ gaps, 0 < k) :
    gaps.sum + 1 ≤ (gaps.map gapWeight).prod := by
  induction gaps with
  | nil => simp
  | cons k ks ih =>
    have hk := weight_lower (positive k (by simp))
    have ht := ih (fun j hj => positive j (List.mem_cons_of_mem _ hj))
    simp only [List.sum_cons, List.map_cons, List.prod_cons]
    calc
      k + ks.sum + 1 ≤ k * ks.sum + (k + ks.sum + 1) := Nat.le_add_left _ _
      _ = (k + 1) * (ks.sum + 1) := by ring
      _ ≤ gapWeight k * (ks.map gapWeight).prod := Nat.mul_le_mul hk ht

private theorem product_rigidity (gaps : List ℕ) (positive : ∀ k ∈ gaps, 0 < k)
    (eqWeight : (gaps.map gapWeight).prod = gaps.sum + 1) : gaps.sum ≤ 2 := by
  cases gaps with
  | nil => simp
  | cons k ks =>
    have hk : 0 < k := positive k (by simp)
    have ht := product_lower ks (fun j hj => positive j (List.mem_cons_of_mem _ hj))
    have hmul := Nat.mul_le_mul (weight_lower hk) ht
    simp only [List.map_cons, List.prod_cons, List.sum_cons] at eqWeight ⊢
    have hz : ks.sum = 0 := by
      by_contra hn
      have hpos : 0 < k * ks.sum := Nat.mul_pos hk (Nat.pos_of_ne_zero hn)
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hmul
      omega
    have hsmall : k ≤ 2 := by
      by_contra hn
      have hw := weight_strict (k := k) (by omega)
      have hp : 1 ≤ (ks.map gapWeight).prod := by omega
      have hb := Nat.mul_le_mul_left (gapWeight k) hp
      rw [Nat.mul_one] at hb
      omega
    omega

private theorem extract_one (gaps : List ℕ) (positive : ∀ k ∈ gaps, 0 < k)
    (evenProduct : 2 ∣ (gaps.map gapWeight).prod) :
    ∃ rest : List ℕ, 1 ∈ gaps ∧ gaps.sum = rest.sum + 1 ∧
      (gaps.map gapWeight).prod = 2 * (rest.map gapWeight).prod ∧
      ∀ j ∈ rest, 0 < j := by
  induction gaps with
  | nil => simp at evenProduct
  | cons k ks ih =>
    simp only [List.map_cons, List.prod_cons] at evenProduct
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp evenProduct with hd | hd
    · have hw : 2 = gapWeight k :=
        (Nat.dvd_prime_two_le (Nat.prime_nth_prime (k - 1)) (by decide)).mp hd
      have hk := weight_lower (positive k (by simp))
      have hone : k = 1 := by
        have hp := positive k (by simp)
        omega
      subst k
      refine ⟨ks, by simp, by simp [Nat.add_comm], ?_, ?_⟩
      · simp [gapWeight, Nat.nth_prime_zero_eq_two]
      · exact fun j hj => positive j (List.mem_cons_of_mem _ hj)
    · obtain ⟨rest, hone, hsum, hprod, hpos⟩ :=
        ih (fun j hj => positive j (List.mem_cons_of_mem _ hj)) hd
      refine ⟨k :: rest, List.mem_cons_of_mem _ hone, ?_, ?_, ?_⟩
      · simp only [List.sum_cons]
        omega
      · simp only [List.map_cons, List.prod_cons, hprod]
        ac_rfl
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact positive j (by simp)
        · exact hpos j hj

private theorem twin_midpoint {p : ℕ} (hp3 : 3 ≤ p) (hp : p.Prime)
    (ht : (p + 2).Prime) : FixedPoint (p + 1) := by
  have hodd := (hp.mod_two_eq_one_iff_ne_two).mpr (by omega)
  have hmid : ¬ (p + 1).Prime := by
    intro hm
    rcases hm.eq_two_or_odd with hm | hm <;> omega
  have hleft : p + 1 - 1 = p := by omega
  have hright : p + 1 + 1 = p + 2 := by omega
  refine ⟨by omega, hmid, 1, [1], ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · change GoldbachRadius (p + 1) 1
      exact ⟨by decide, hleft ▸ hp, hright ▸ ht⟩
    · intro r hr
      exact hr.1
  · rw [hleft, hright]
    refine GapChain.step hp hp3 (by decide) (by omega) ?_ (GapChain.single _ ht (by omega))
    intro j hj hj'
    have he : j = p + 1 := by omega
    exact he ▸ hmid
  · simp [gapWeight, Nat.nth_prime_zero_eq_two]

end OMA.S_mo_365392

open OMA.S_mo_365392

theorem OMA.solution : type_of% @OMA.S_mo_365392.main := by
  constructor
  · intro fixed N
    obtain ⟨n, hn, _, _, r, gaps, _, chain, hprod⟩ := fixed (N + 3)
    obtain ⟨hleft, hright, hpos⟩ := chain_bounds chain
    have hr : r = gaps.sum := by omega
    obtain ⟨rest, hone, hsum, hsplit, hrest⟩ :=
      extract_one gaps hpos ⟨r, hprod⟩
    have he : (rest.map gapWeight).prod = rest.sum + 1 := by omega
    have hb := product_rigidity rest hrest he
    obtain ⟨p, hp, hpPrime, hpNext⟩ := chain_twin chain hone
    exact ⟨p, by omega, hpPrime, hpNext⟩
  · intro twins N
    obtain ⟨p, hp, hpPrime, hpNext⟩ := twins (max N 3)
    exact ⟨p + 1, by omega, twin_midpoint (by omega) hpPrime hpNext⟩
