import OMAStatements.S_mo_436350

open OMA.S_mo_436350

private theorem combine_lt (N : ℕ) (hN : 0 < N) (l : List ℕ)
    (hl : ∀ a ∈ l, a < N) : combine N l < N := by
  induction l with
  | nil => exact hN
  | cons a t ih =>
    have ha := hl a List.mem_cons_self
    have ht := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    simp only [combine]
    split <;> omega

private theorem combine_modEq {ι : Type} {m N : ℕ} (hdiv : m ∣ N)
    (f g : ι → ℕ) (h : ∀ j, f j ≡ g j [MOD m]) (l : List ι) :
    combine N (l.map f) ≡ (l.map g).sum [MOD m] := by
  induction l with
  | nil => exact Nat.ModEq.refl 0
  | cons j t ih =>
    have hsum := (h j).add ih
    simp only [List.map_cons, combine, List.sum_cons]
    split
    · rename_i hle
      have hzero : N ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr hdiv
      have hsub := (Nat.ModEq.refl (f j + combine N (t.map f) - N)).add hzero
      rw [Nat.sub_add_cancel hle, Nat.add_zero] at hsub
      exact hsub.symm.trans hsum
    · exact hsum

private theorem sum_residue {ι : Type} [DecidableEq ι] (i : ι) (z : ℕ)
    (l : List ι) (hn : l.Nodup) :
    (l.map (fun j => if j = i then z else 0)).sum = if i ∈ l then z else 0 := by
  induction l with
  | nil => simp
  | cons j t ih =>
    obtain ⟨hj, ht⟩ := List.nodup_cons.mp hn
    by_cases h : j = i
    · subst j
      simp [ih ht, hj]
    · simp [ih ht, h, Ne.symm h]

private theorem odd_list_prod (l : List ℕ) (h : ∀ a ∈ l, Odd a) : Odd l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    exact (h a List.mem_cons_self).mul (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem OMA.solution : type_of% @OMA.S_mo_436350.main := by
  intro k p hp hc hprime N z hz hzN
  let l := List.finRange k
  let f := fun i => lookup p hp hc i (z % p i)
  have hN : N = (l.map p).prod := by
    change (List.ofFn p).prod = _
    rw [List.ofFn_eq_map]
  have hlookup (i : Fin k) : f i < N := by
    rw [hN]
    exact Nat.chineseRemainderOfList_lt_prod _ p l hc (fun j _ => hp j)
  have hbound := combine_lt N (by omega) (l.map f) (by
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact hlookup i)
  have hcrt : combine N (l.map f) ≡ z [MOD N] := by
    rw [hN]
    apply (Nat.modEq_list_map_prod_iff hc).mpr
    intro i hi
    change i ∈ l at hi
    rw [← hN]
    have hdiv : p i ∣ N := by
      rw [hN]
      exact List.dvd_prod (List.mem_map.mpr ⟨i, hi, rfl⟩)
    let g := fun j : Fin k => if j = i then z else 0
    have hentry (j : Fin k) : f j ≡ g j [MOD p i] := by
      have h := (Nat.chineseRemainderOfList
        (fun a => if a = j then z % p j else 0) p l hc).property i hi
      change f j ≡ (if i = j then z % p j else 0) [MOD p i] at h
      by_cases hij : j = i
      · subst j
        rw [if_pos rfl] at h
        change f i ≡ (if i = i then z else 0) [MOD p i]
        rw [if_pos rfl]
        exact h.trans (Nat.mod_modEq z (p i))
      · simpa only [g, if_neg hij, if_neg (Ne.symm hij)] using h
    have hsum := combine_modEq hdiv f g hentry l
    have hsingle : (l.map g).sum = z := by
      simpa [g, hi] using sum_residue i z l (List.nodup_finRange k)
    rwa [hsingle] at hsum
  have heq := hcrt.eq_of_lt_of_lt hbound hzN
  have hodd : Odd N := by
    rw [hN]
    apply odd_list_prod
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact (hprime i).2
  change combine N (List.ofFn f) < (N + 1) / 2 ↔ 2 * z < N
  rw [List.ofFn_eq_map, heq]
  obtain ⟨t, ht⟩ := hodd
  omega
