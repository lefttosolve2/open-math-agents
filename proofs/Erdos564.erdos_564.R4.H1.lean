import OMAReductions.R_Erdos564_erdos_564_R4
import Mathlib

/-!
# Proof of Erdos564.erdos_564.R4.H1

Proves 3-uniform hypergraph Ramsey finiteness (Erdős–Rado double induction using
2-uniform Ramsey) and the ordered-triple lower-bound bridge `m < hypergraphRamsey 3 n`:

1. `exists_ramsey2`: Classical Erdős–Szekeres 2-uniform Ramsey finiteness by induction
   on `a + b`: for all `a b : ℕ`, there exists `N` such that every 2-coloring of
   2-element subsets of an `N`-element set contains a `false`-monochromatic `a`-subset
   or a `true`-monochromatic `b`-subset.
2. `exists_ramsey3`: Classical Erdős–Rado 3-uniform Ramsey finiteness by induction on
   `s + t`: pulling out a vertex `v` induces a 2-coloring `e ↦ c (insert v e)` on
   pairs of `V.erase v`, and `exists_ramsey2` feeds into the inductive hypotheses
   `(s - 1, t)` and `(s, t - 1)`.
3. Ordered-to-unordered lift: any 2-coloring `c : Fin m → Fin m → Fin m → Bool` on
   strictly increasing triples induces an unordered coloring `c_unord : Finset (Fin m) → Bool`
   via `e.sort (· ≤ ·)`. If `M = hypergraphRamsey 3 n ≤ m`, restricting `c_unord` along
   `Fin.castLE` produces a monochromatic `n`-subset in `Fin m`, contradicting the
   ordered-triple hypothesis on `c`.
-/

open Combinatorics Finset

namespace OMA.P_Erdos564_erdos_564_R4_H1

private lemma exists_ramsey2 : ∀ (k a b : ℕ), a + b = k →
    ∃ N : ℕ, ∀ {m : ℕ} (c : Finset (Fin m) → Bool) (V : Finset (Fin m)), N ≤ V.card →
      (∃ S ⊆ V, S.card = a ∧ ∀ e ⊆ S, e.card = 2 → c e = false) ∨
      (∃ S ⊆ V, S.card = b ∧ ∀ e ⊆ S, e.card = 2 → c e = true) := by
  intro k
  induction k with
  | zero =>
    intro a b hab
    have ha : a = 0 := by omega
    subst ha
    exact ⟨0, fun _ _ _ => Or.inl ⟨∅, Finset.empty_subset _, rfl, fun e he h2 => by
      have hle := Finset.card_le_card he; rw [Finset.card_empty] at hle; omega⟩⟩
  | succ k ih =>
    intro a b hab
    by_cases ha : a ≤ 1
    · refine ⟨a, fun _ V hV => Or.inl ?_⟩
      obtain ⟨S, hSV, hSc⟩ := Finset.exists_subset_card_eq hV
      exact ⟨S, hSV, hSc, fun e he h2 => by
        have := Finset.card_le_card he; omega⟩
    · by_cases hb : b ≤ 1
      · refine ⟨b, fun _ V hV => Or.inr ?_⟩
        obtain ⟨S, hSV, hSc⟩ := Finset.exists_subset_card_eq hV
        exact ⟨S, hSV, hSc, fun e he h2 => by
          have := Finset.card_le_card he; omega⟩
      · obtain ⟨N₁, hN₁⟩ := ih (a - 1) b (by omega)
        obtain ⟨N₂, hN₂⟩ := ih a (b - 1) (by omega)
        refine ⟨N₁ + N₂ + 1, fun c V hV => ?_⟩
        have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨v, hv⟩ := hVne
        let V' := V.erase v
        let V0 := V'.filter (fun u => c {v, u} = false)
        let V1 := V'.filter (fun u => c {v, u} = true)
        have hpart : V'.card = V0.card + V1.card := by
          have hu : V0 ∪ V1 = V' := by
            ext u
            simp only [V0, V1, Finset.mem_union, Finset.mem_filter]
            cases hcu : c {v, u} <;> simp [hcu]
          have hdisj : Disjoint V0 V1 := by
            rw [Finset.disjoint_left]
            intro u h0 h1
            have := (Finset.mem_filter.mp h0).2
            have := (Finset.mem_filter.mp h1).2
            simp_all
          rw [← hu, Finset.card_union_of_disjoint hdisj]
        have hV'_card : V'.card = V.card - 1 := Finset.card_erase_of_mem hv
        by_cases h0 : N₁ ≤ V0.card
        · rcases hN₁ c V0 h0 with ⟨S', hS'V0, hS'c, hS'col⟩ | ⟨T, hTV0, hTc, hTcol⟩
          · left
            have hv_notin : v ∉ S' := fun h =>
              (Finset.mem_erase.mp (Finset.mem_filter.mp (hS'V0 h)).1).1 rfl
            refine ⟨insert v S', ?_, ?_, ?_⟩
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hv
              · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hS'V0 hx')).1
            · rw [Finset.card_insert_of_notMem hv_notin, hS'c]; omega
            · intro e he he2
              by_cases hve : v ∈ e
              · have herase_sub : e.erase v ⊆ S' := by
                  intro u hu
                  have hu_ne : u ≠ v := (Finset.mem_erase.mp hu).1
                  have hu_in := he (Finset.mem_of_mem_erase hu)
                  exact (Finset.mem_insert.mp hu_in).resolve_left hu_ne
                have herase_card : (e.erase v).card = 1 := by
                  rw [Finset.card_erase_of_mem hve, he2]
                obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp herase_card
                have huS' : u ∈ S' := herase_sub (hu_eq ▸ Finset.mem_singleton_self u)
                have he_eq : e = {v, u} := by
                  rw [← Finset.insert_erase hve, hu_eq]
                rw [he_eq]
                exact (Finset.mem_filter.mp (hS'V0 huS')).2
              · have he_sub : e ⊆ S' := by
                  intro u hu
                  have hu_in := he hu
                  exact (Finset.mem_insert.mp hu_in).resolve_left (fun h => hve (h ▸ hu))
                exact hS'col e he_sub he2
          · right
            exact ⟨T, fun x hx => Finset.mem_of_mem_erase (Finset.mem_filter.mp (hTV0 hx)).1, hTc, hTcol⟩
        · have h1 : N₂ ≤ V1.card := by omega
          rcases hN₂ c V1 h1 with ⟨S, hSV1, hSc, hScol⟩ | ⟨T', hT'V1, hT'c, hT'col⟩
          · left
            exact ⟨S, fun x hx => Finset.mem_of_mem_erase (Finset.mem_filter.mp (hSV1 hx)).1, hSc, hScol⟩
          · right
            have hv_notin : v ∉ T' := fun h =>
              (Finset.mem_erase.mp (Finset.mem_filter.mp (hT'V1 h)).1).1 rfl
            refine ⟨insert v T', ?_, ?_, ?_⟩
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hv
              · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hT'V1 hx')).1
            · rw [Finset.card_insert_of_notMem hv_notin, hT'c]; omega
            · intro e he he2
              by_cases hve : v ∈ e
              · have herase_sub : e.erase v ⊆ T' := by
                  intro u hu
                  have hu_ne : u ≠ v := (Finset.mem_erase.mp hu).1
                  have hu_in := he (Finset.mem_of_mem_erase hu)
                  exact (Finset.mem_insert.mp hu_in).resolve_left hu_ne
                have herase_card : (e.erase v).card = 1 := by
                  rw [Finset.card_erase_of_mem hve, he2]
                obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp herase_card
                have huT' : u ∈ T' := herase_sub (hu_eq ▸ Finset.mem_singleton_self u)
                have he_eq : e = {v, u} := by
                  rw [← Finset.insert_erase hve, hu_eq]
                rw [he_eq]
                exact (Finset.mem_filter.mp (hT'V1 huT')).2
              · have he_sub : e ⊆ T' := by
                  intro u hu
                  have hu_in := he hu
                  exact (Finset.mem_insert.mp hu_in).resolve_left (fun h => hve (h ▸ hu))
                exact hT'col e he_sub he2

private lemma exists_ramsey3 : ∀ (k s t : ℕ), s + t = k →
    ∃ N : ℕ, ∀ {m : ℕ} (c : Finset (Fin m) → Bool) (V : Finset (Fin m)), N ≤ V.card →
      (∃ S ⊆ V, S.card = s ∧ ∀ e ⊆ S, e.card = 3 → c e = false) ∨
      (∃ S ⊆ V, S.card = t ∧ ∀ e ⊆ S, e.card = 3 → c e = true) := by
  intro k
  induction k with
  | zero =>
    intro s t hst
    have hs : s = 0 := by omega
    subst hs
    exact ⟨0, fun _ _ _ => Or.inl ⟨∅, Finset.empty_subset _, rfl, fun e he h3 => by
      have hle := Finset.card_le_card he; rw [Finset.card_empty] at hle; omega⟩⟩
  | succ k ih =>
    intro s t hst
    by_cases hs : s ≤ 2
    · refine ⟨s, fun _ V hV => Or.inl ?_⟩
      obtain ⟨S, hSV, hSc⟩ := Finset.exists_subset_card_eq hV
      exact ⟨S, hSV, hSc, fun e he h3 => by
        have := Finset.card_le_card he; omega⟩
    · by_cases ht : t ≤ 2
      · refine ⟨t, fun _ V hV => Or.inr ?_⟩
        obtain ⟨S, hSV, hSc⟩ := Finset.exists_subset_card_eq hV
        exact ⟨S, hSV, hSc, fun e he h3 => by
          have := Finset.card_le_card he; omega⟩
      · obtain ⟨A, hA⟩ := ih (s - 1) t (by omega)
        obtain ⟨B, hB⟩ := ih s (t - 1) (by omega)
        obtain ⟨R2, hR2⟩ := exists_ramsey2 (A + B) A B rfl
        refine ⟨R2 + 1, fun c V hV => ?_⟩
        have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨v, hv⟩ := hVne
        let V' := V.erase v
        have hV'_card : R2 ≤ V'.card := by
          rw [Finset.card_erase_of_mem hv]; omega
        let c2 : Finset (Fin _) → Bool := fun e => c (insert v e)
        rcases hR2 c2 V' hV'_card with ⟨W, hWV', hWc, hWcol⟩ | ⟨W, hWV', hWc, hWcol⟩
        · rcases hA c W (by omega) with ⟨S', hS'W, hS'c, hS'col⟩ | ⟨T, hTW, hTc, hTcol⟩
          · left
            have hv_notin : v ∉ S' := fun h =>
              (Finset.mem_erase.mp (hWV' (hS'W h))).1 rfl
            refine ⟨insert v S', ?_, ?_, ?_⟩
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hv
              · exact Finset.mem_of_mem_erase (hWV' (hS'W hx'))
            · rw [Finset.card_insert_of_notMem hv_notin, hS'c]; omega
            · intro e he he3
              by_cases hve : v ∈ e
              · have herase_sub : e.erase v ⊆ W := by
                  intro u hu
                  have hu_ne : u ≠ v := (Finset.mem_erase.mp hu).1
                  have hu_in := he (Finset.mem_of_mem_erase hu)
                  exact hS'W ((Finset.mem_insert.mp hu_in).resolve_left hu_ne)
                have herase_card : (e.erase v).card = 2 := by
                  rw [Finset.card_erase_of_mem hve, he3]
                have := hWcol (e.erase v) herase_sub herase_card
                simpa only [c2, Finset.insert_erase hve] using this
              · have he_sub : e ⊆ S' := by
                  intro u hu
                  exact (Finset.mem_insert.mp (he hu)).resolve_left (fun h => hve (h ▸ hu))
                exact hS'col e he_sub he3
          · right
            exact ⟨T, fun x hx => Finset.mem_of_mem_erase (hWV' (hTW hx)), hTc, hTcol⟩
        · rcases hB c W (by omega) with ⟨S, hSW, hSc, hScol⟩ | ⟨T', hT'W, hT'c, hT'col⟩
          · left
            exact ⟨S, fun x hx => Finset.mem_of_mem_erase (hWV' (hSW hx)), hSc, hScol⟩
          · right
            have hv_notin : v ∉ T' := fun h =>
              (Finset.mem_erase.mp (hWV' (hT'W h))).1 rfl
            refine ⟨insert v T', ?_, ?_, ?_⟩
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hv
              · exact Finset.mem_of_mem_erase (hWV' (hT'W hx'))
            · rw [Finset.card_insert_of_notMem hv_notin, hT'c]; omega
            · intro e he he3
              by_cases hve : v ∈ e
              · have herase_sub : e.erase v ⊆ W := by
                  intro u hu
                  have hu_ne : u ≠ v := (Finset.mem_erase.mp hu).1
                  have hu_in := he (Finset.mem_of_mem_erase hu)
                  exact hT'W ((Finset.mem_insert.mp hu_in).resolve_left hu_ne)
                have herase_card : (e.erase v).card = 2 := by
                  rw [Finset.card_erase_of_mem hve, he3]
                have := hWcol (e.erase v) herase_sub herase_card
                simpa only [c2, Finset.insert_erase hve] using this
              · have he_sub : e ⊆ T' := by
                  intro u hu
                  exact (Finset.mem_insert.mp (he hu)).resolve_left (fun h => hve (h ▸ hu))
                exact hT'col e he_sub he3

private lemma sort_triple {m : ℕ} {i j l : Fin m} (hij : i < j) (hjl : j < l) :
    ({i, j, l} : Finset (Fin m)).sort (· ≤ ·) = [i, j, l] := by
  have h1 : List.Pairwise (· ≤ ·) [i, j, l] := by
    simp [hij.le, hjl.le, (hij.trans hjl).le]
  have h2 : List.Nodup [i, j, l] := by
    simp [hij.ne, hjl.ne, (hij.trans hjl).ne]
  have hmem : ∀ x, x ∈ [i, j, l] ↔ x ∈ ({i, j, l} : Finset (Fin m)) := by
    intro x; simp
  have hperm : (({i, j, l} : Finset (Fin m)).sort (· ≤ ·)).Perm [i, j, l] := by
    rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) h2]
    intro x
    rw [Finset.mem_sort]
    exact (hmem x).symm
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (Finset.pairwise_sort _ _) h1

end OMA.P_Erdos564_erdos_564_R4_H1

theorem OMA.solution : OMA.R_Erdos564_erdos_564_R4.H1 := by
  unfold OMA.R_Erdos564_erdos_564_R4.H1
  intro m n ⟨c, hc⟩
  -- Step 1: Show the Ramsey threshold set for `r = 3` is nonempty.
  have hne : { M : ℕ | ∀ (f : Finset (Fin M) → Bool),
      ∃ (S : Finset (Fin M)), S.card = n ∧
        ∃ (color : Bool), ∀ (e : Finset (Fin M)), e ⊆ S → e.card = 3 → f e = color }.Nonempty := by
    obtain ⟨N, hN⟩ := OMA.P_Erdos564_erdos_564_R4_H1.exists_ramsey3 (n + n) n n rfl
    refine ⟨N, fun f => ?_⟩
    have huniv : N ≤ (Finset.univ : Finset (Fin N)).card := by simp
    rcases hN f Finset.univ huniv with ⟨S, _, hSc, hScol⟩ | ⟨S, _, hSc, hScol⟩
    · exact ⟨S, hSc, false, hScol⟩
    · exact ⟨S, hSc, true, hScol⟩
  have hmem := Nat.sInf_mem hne
  change ∀ (f : Finset (Fin (hypergraphRamsey 3 n)) → Bool),
      ∃ (S : Finset (Fin (hypergraphRamsey 3 n))), S.card = n ∧
        ∃ (color : Bool), ∀ (e : Finset (Fin (hypergraphRamsey 3 n))),
          e ⊆ S → e.card = 3 → f e = color at hmem
  -- Step 2: Show `m < hypergraphRamsey 3 n` by contradiction.
  by_contra hle
  push Not at hle
  let emb : Fin (hypergraphRamsey 3 n) ↪ Fin m := Fin.castLEEmb hle
  let cUnord : Finset (Fin m) → Bool := fun e =>
    match e.sort (· ≤ ·) with
    | [i, j, l] => c i j l
    | _ => false
  let f : Finset (Fin (hypergraphRamsey 3 n)) → Bool := fun e => cUnord (e.map emb)
  obtain ⟨S, hSc, b, hSb⟩ := hmem f
  let S' : Finset (Fin m) := S.map emb
  have hS'c : S'.card = n := by rw [Finset.card_map, hSc]
  obtain ⟨i, hi, j, hj, l, hl, hij, hjl, hne_b⟩ := hc S' hS'c b
  obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_map.mp hj
  obtain ⟨l₀, hl₀, rfl⟩ := Finset.mem_map.mp hl
  let e₀ : Finset (Fin (hypergraphRamsey 3 n)) := {i₀, j₀, l₀}
  have he₀_sub : e₀ ⊆ S := by
    intro x hx
    simp only [e₀, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hij0 : i₀ ≠ j₀ := fun h => hij.ne (congrArg emb h)
  have hil0 : i₀ ≠ l₀ := fun h => (hij.trans hjl).ne (congrArg emb h)
  have hjl0 : j₀ ≠ l₀ := fun h => hjl.ne (congrArg emb h)
  have he₀_card : e₀.card = 3 := by
    simp only [e₀]
    rw [Finset.card_insert_of_notMem (by simp [hij0, hil0]),
      Finset.card_insert_of_notMem (by simp [hjl0]), Finset.card_singleton]
  have hf_eq : f e₀ = b := hSb e₀ he₀_sub he₀_card
  have hmap_eq : e₀.map emb = {emb i₀, emb j₀, emb l₀} := by
    ext x
    simp [e₀, Finset.mem_map]
  have hsort := OMA.P_Erdos564_erdos_564_R4_H1.sort_triple hij hjl
  have hval : f e₀ = c (emb i₀) (emb j₀) (emb l₀) := by
    dsimp only [f, cUnord]
    rw [hmap_eq, hsort]
  exact hne_b (hval.symm.trans hf_eq)
