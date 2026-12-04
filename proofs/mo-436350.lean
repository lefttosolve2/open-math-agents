import OMAStatements.S_mo_436350

-- Credit: @Oceanswave

open OMA.S_mo_436350

private lemma combine_eq_sum_mod (N : ℕ) (hN : 0 < N) :
    ∀ L : List ℕ, (∀ a ∈ L, a < N) → combine N L = L.sum % N
  | [], _ => by simp [combine]
  | a :: tail, hL => by
    have ha : a < N := hL a List.mem_cons_self
    have ih : combine N tail = tail.sum % N :=
      combine_eq_sum_mod N hN tail fun b hb => hL b (List.mem_cons_of_mem a hb)
    have ht : combine N tail < N := by
      rw [ih]
      exact Nat.mod_lt _ hN
    simp only [combine, List.sum_cons]
    rw [Nat.add_mod, ← ih, Nat.mod_eq_of_lt ha]
    split_ifs with hs
    · rw [Nat.mod_eq_sub_mod hs, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]

private lemma list_sum_map_modEq {α : Type*} (L : List α) (f g : α → ℕ) (m : ℕ)
    (h : ∀ x ∈ L, f x ≡ g x [MOD m]) :
    (L.map f).sum ≡ (L.map g).sum [MOD m] := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact (h x List.mem_cons_self).add (ih fun y hy => h y (List.mem_cons_of_mem x hy))

private lemma odd_list_prod : ∀ L : List ℕ, (∀ a ∈ L, Odd a) → Odd L.prod
  | [], _ => by
    rw [List.prod_nil]
    exact odd_one
  | a :: tail, h => by
    rw [List.prod_cons]
    exact (h a List.mem_cons_self).mul
      (odd_list_prod tail fun b hb => h b (List.mem_cons_of_mem a hb))

theorem OMA.solution : type_of% @OMA.S_mo_436350.main := by
  intro k p hp hc hodd N z _ hzN
  have hN_eq : N = ((List.finRange k).map p).prod := by
    change (List.ofFn p).prod = ((List.finRange k).map p).prod
    rw [List.ofFn_eq_map]
  have hN_pos : 0 < N := by omega
  have hcomb : combine N (List.ofFn fun i => lookup p hp hc i (z % p i)) =
      (List.ofFn fun i => lookup p hp hc i (z % p i)).sum % N := by
    refine combine_eq_sum_mod N hN_pos _ fun a ha => ?_
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp ha
    rw [hN_eq]
    exact Nat.chineseRemainderOfList_lt_prod (fun j => if j = i then z % p i else 0) p
      (List.finRange k) hc fun j _ => hp j
  have hmod : (List.ofFn fun i => lookup p hp hc i (z % p i)).sum ≡ z [MOD N] := by
    rw [hN_eq, Nat.modEq_list_map_prod_iff hc]
    intro j hj
    rw [List.ofFn_eq_map]
    have h1 : ((List.finRange k).map fun i => lookup p hp hc i (z % p i)).sum ≡
        ((List.finRange k).map fun i => if j = i then z % p i else 0).sum [MOD p j] :=
      list_sum_map_modEq (List.finRange k) _ _ (p j) fun i _ =>
        (Nat.chineseRemainderOfList (fun r => if r = i then z % p i else 0) p
          (List.finRange k) hc).prop j hj
    have h2 : ((List.finRange k).map fun i => if j = i then z % p i else 0).sum = z % p j := by
      rw [← Fin.sum_univ_def, Finset.sum_ite_eq Finset.univ j fun i => z % p i,
        if_pos (Finset.mem_univ j)]
    rw [h2] at h1
    exact h1.trans (Nat.mod_modEq z (p j))
  have heq : combine N (List.ofFn fun i => lookup p hp hc i (z % p i)) = z := by
    rw [Nat.ModEq] at hmod
    rw [hcomb, hmod, Nat.mod_eq_of_lt hzN]
  rw [heq]
  have hN_odd : Odd N := odd_list_prod (List.ofFn p) fun a ha => by
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp ha
    exact (hodd i).2
  rcases hN_odd with ⟨m, hm⟩
  omega
