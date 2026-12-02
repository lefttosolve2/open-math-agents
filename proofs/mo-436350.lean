import OMAStatements.S_mo_436350

private lemma combine_lt_and_modEq (N : ℕ) (hN : 0 < N) :
    ∀ L : List ℕ, (∀ a ∈ L, a < N) →
      OMA.S_mo_436350.combine N L < N ∧ OMA.S_mo_436350.combine N L ≡ L.sum [MOD N]
  | [], _ => ⟨hN, by simp [OMA.S_mo_436350.combine]; exact Nat.ModEq.refl 0⟩
  | a :: tail, hL => by
    have ha : a < N := hL a List.mem_cons_self
    have htail := combine_lt_and_modEq N hN tail (fun b hb => hL b (List.mem_cons_of_mem a hb))
    simp only [OMA.S_mo_436350.combine, List.sum_cons]
    split_ifs with hle
    · refine ⟨by omega, ?_⟩
      have hsub : a + OMA.S_mo_436350.combine N tail - N ≡ a + OMA.S_mo_436350.combine N tail [MOD N] := by
        rw [Nat.ModEq]
        have h1 : a + OMA.S_mo_436350.combine N tail =
            (a + OMA.S_mo_436350.combine N tail - N) + N := by omega
        conv_rhs => rw [h1]
        rw [Nat.add_mod_right]
      exact hsub.trans (Nat.ModEq.add_left a htail.2)
    · exact ⟨by omega, Nat.ModEq.add_left a htail.2⟩

private lemma list_sum_modEq_of_forall {α : Type*} (m : ℕ) (f g : α → ℕ) :
    ∀ l : List α, (∀ x ∈ l, f x ≡ g x [MOD m]) →
      (l.map f).sum ≡ (l.map g).sum [MOD m]
  | [], _ => by simp only [List.map_nil, List.sum_nil]; exact Nat.ModEq.refl 0
  | x :: xs, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.ModEq.add (h x List.mem_cons_self)
      (list_sum_modEq_of_forall m f g xs (fun y hy => h y (List.mem_cons_of_mem x hy)))

private lemma list_prod_odd : ∀ l : List ℕ, (∀ x ∈ l, Odd x) → Odd l.prod
  | [], _ => odd_one
  | x :: xs, h => by
    simp only [List.prod_cons]
    exact (h x List.mem_cons_self).mul (list_prod_odd xs (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem OMA.solution : type_of% @OMA.S_mo_436350.main := by
  intro k p hp hc hpo N z hzpos hzlt
  have hN_eq : N = ((List.finRange k).map p).prod := by
    simp only [N, List.ofFn_eq_map]
  have hN_pos : 0 < N := by omega
  let L : List ℕ := List.ofFn (fun i => OMA.S_mo_436350.lookup p hp hc i (z % p i))
  have hL_lt : ∀ a ∈ L, a < N := by
    intro a ha
    rw [List.mem_ofFn] at ha
    rcases ha with ⟨i, rfl⟩
    unfold OMA.S_mo_436350.lookup
    rw [hN_eq]
    exact Nat.chineseRemainderOfList_lt_prod (a := fun j => if j = i then z % p i else 0) (s := p)
      (List.finRange k) hc (fun j _ => hp j)
  obtain ⟨hcomb_lt, hcomb_modN⟩ := combine_lt_and_modEq N hN_pos L hL_lt
  have hcomb_mod_each : ∀ j ∈ List.finRange k, OMA.S_mo_436350.combine N L ≡ z [MOD p j] := by
    intro j _
    have hdiv : p j ∣ N := by
      rw [hN_eq]
      exact List.dvd_prod (List.mem_map_of_mem (List.mem_finRange j))
    have h1 : OMA.S_mo_436350.combine N L ≡ L.sum [MOD p j] := hcomb_modN.of_dvd hdiv
    have hL_eq : L = (List.finRange k).map (fun i => OMA.S_mo_436350.lookup p hp hc i (z % p i)) :=
      List.ofFn_eq_map
    have h2 : L.sum ≡ ((List.finRange k).map (fun i => if j = i then z % p i else 0)).sum [MOD p j] := by
      rw [hL_eq]
      apply list_sum_modEq_of_forall
      intro i _
      have hcrt := (Nat.chineseRemainderOfList (fun j' => if j' = i then z % p i else 0) p
        (List.finRange k) hc).prop j (List.mem_finRange j)
      exact hcrt
    have h3 : ((List.finRange k).map (fun i => if j = i then z % p i else 0)).sum = z % p j := by
      have hsum : ((List.finRange k).map (fun i => if j = i then z % p i else 0)).sum =
          ∑ i : Fin k, (if j = i then z % p i else 0) := by
        rw [Fin.sum_univ_def]
      rw [hsum, Finset.sum_ite_eq Finset.univ j (fun i => z % p i)]
      simp
    have h4 : z % p j ≡ z [MOD p j] := Nat.mod_modEq z (p j)
    exact (h1.trans h2).trans (h3.symm ▸ h4)
  have hcomb_modN_z : OMA.S_mo_436350.combine N L ≡ z [MOD N] := by
    have hc1 := Nat.chineseRemainderOfList_modEq_unique (a := fun _ => z) (s := p)
      (List.finRange k) hc hcomb_mod_each
    have hc2 := Nat.chineseRemainderOfList_modEq_unique (a := fun _ => z) (s := p)
      (List.finRange k) hc (fun j _ => Nat.ModEq.refl z)
    simpa [hN_eq] using hc1.trans hc2.symm
  have hcomb_eq_z : OMA.S_mo_436350.combine N L = z := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt hcomb_lt, Nat.mod_eq_of_lt hzlt] at hcomb_modN_z
    exact hcomb_modN_z
  change OMA.S_mo_436350.combine N L < (N + 1) / 2 ↔ 2 * z < N
  rw [hcomb_eq_z]
  have hN_odd : Odd N := by
    apply list_prod_odd
    intro x hx
    rw [List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩
    exact (hpo i).2
  rcases hN_odd with ⟨m, hm⟩
  omega
