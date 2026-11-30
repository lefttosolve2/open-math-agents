import OMAStatements.S_mo_436350

open OMA.S_mo_436350

private lemma combine_spec (N : ℕ) (hN : 0 < N) (l : List ℕ) (hl : ∀ a ∈ l, a < N) :
    combine N l < N ∧ combine N l ≡ l.sum [MOD N] := by
  induction l with
  | nil => exact ⟨hN, Nat.ModEq.refl _⟩
  | cons a l ih =>
    obtain ⟨hbound, hmod⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    have ha := hl a (List.mem_cons_self)
    have hsum := (Nat.ModEq.refl a).add hmod
    rw [List.sum_cons]
    change (if N ≤ a + combine N l then a + combine N l - N else a + combine N l) < N ∧
      (if N ≤ a + combine N l then a + combine N l - N else a + combine N l) ≡ a + l.sum [MOD N]
    split_ifs with h
    · refine ⟨by omega, ?_⟩
      have hm : a + combine N l - N + N ≡ a + combine N l - N [MOD N] := by simp
      rw [Nat.sub_add_cancel h] at hm
      exact hm.symm.trans hsum
    · exact ⟨by omega, hsum⟩

theorem OMA.solution : type_of% @OMA.S_mo_436350.main := by
  intro k p hp hc _ N z _ hz
  let entries (i : Fin k) := lookup p hp hc i (z % p i)
  have hprod : ((List.finRange k).map p).prod = N := by
    change ((List.finRange k).map p).prod = (List.ofFn p).prod
    rw [List.ofFn_eq_map]
  have hentries (i : Fin k) : entries i < N := by
    rw [← hprod]
    exact Nat.chineseRemainderOfList_lt_prod _ _ _ hc (fun j _ => hp j)
  obtain ⟨hless, hmod⟩ := combine_spec N (Nat.zero_lt_of_lt hz) (List.ofFn entries)
    (by simpa using hentries)
  have heq : (List.ofFn entries).sum ≡ z [MOD N] := by
    rw [← hprod]
    apply (Nat.modEq_list_map_prod_iff hc).mpr
    intro j _
    rw [List.sum_ofFn]
    apply (Nat.sum_modEq_single (a := j) (by simp) (fun i _ hij => ?_)).trans
    · have h := (Nat.chineseRemainderOfList (fun l => if l = j then z % p j else 0)
          p (List.finRange k) hc).property j (List.mem_finRange j)
      have hj : entries j ≡ z % p j [MOD p j] := by
        simpa [entries, lookup] using h
      exact hj.trans (Nat.mod_modEq z (p j))
    · have h := (Nat.chineseRemainderOfList (fun l => if l = i then z % p i else 0)
          p (List.finRange k) hc).property j (List.mem_finRange j)
      simpa [entries, lookup, Ne.symm hij] using h
  have hresult := hmod.trans heq
  have hresult' : combine N (List.ofFn entries) = z := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hless, Nat.mod_eq_of_lt hz] using hresult
  change combine N (List.ofFn entries) < (N + 1) / 2 ↔ 2 * z < N
  rw [hresult']
  omega
