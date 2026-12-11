import OMAReductions.R_oeis_a055174_R1

namespace OeisA055174H1

open OMA.S_oeis_a055174

private def lookup : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (x, c) :: rest, y => if x == y then c else lookup rest y

private def addOne : List (ℕ × ℕ) → ℕ → List (ℕ × ℕ)
  | [], k => [(k, 1)]
  | (x, c) :: rest, k => if x == k then (x, c + 1) :: rest else (x, c) :: addOne rest k

private def addMany (T : List (ℕ × ℕ)) (ks : List ℕ) : List (ℕ × ℕ) :=
  ks.foldl addOne T

private def stepTable (T : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  addMany T (T.flatMap fun p => [p.1, p.2])

private def table : ℕ → List (ℕ × ℕ)
  | 0 => [(2, 1)]
  | n + 1 => stepTable (table n)

private lemma mem_map_fst_addOne (T : List (ℕ × ℕ)) (k z : ℕ) :
    z ∈ (addOne T k).map Prod.fst ↔ z = k ∨ z ∈ T.map Prod.fst := by
  induction T with
  | nil => simp [addOne]
  | cons p rest ih =>
    rcases p with ⟨x, c⟩
    dsimp only [addOne]
    by_cases hxk : x = k
    · subst hxk
      simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.mem_cons]
      tauto
    · simp only [beq_iff_eq, hxk, ↓reduceIte, List.map_cons, List.mem_cons, ih]
      tauto

private lemma nodup_addOne {T : List (ℕ × ℕ)} (hnd : (T.map Prod.fst).Nodup) (k : ℕ) :
    ((addOne T k).map Prod.fst).Nodup := by
  induction T with
  | nil => simp [addOne]
  | cons p rest ih =>
    rcases p with ⟨x, c⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    dsimp only [addOne]
    by_cases hxk : x = k
    · subst hxk
      simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
      exact hnd
    · simp only [beq_iff_eq, hxk, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      rw [mem_map_fst_addOne]
      push Not
      exact ⟨hxk, hnd.1⟩

private lemma pos_addOne {T : List (ℕ × ℕ)} (hpos : ∀ p ∈ T, 0 < p.2) (k : ℕ) :
    ∀ p ∈ addOne T k, 0 < p.2 := by
  induction T with
  | nil =>
    intro p hp
    simp only [addOne, List.mem_singleton] at hp
    rw [hp]
    omega
  | cons q rest ih =>
    rcases q with ⟨x, c⟩
    dsimp only [addOne]
    by_cases hxk : x = k
    · subst hxk
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons]
      rintro p (rfl | hp)
      · omega
      · exact hpos p (List.mem_cons_of_mem _ hp)
    · simp only [beq_iff_eq, hxk, ↓reduceIte, List.mem_cons]
      rintro p (rfl | hp)
      · exact hpos (x, c) (by simp)
      · exact ih (fun r hr => hpos r (List.mem_cons_of_mem _ hr)) p hp

private lemma lookup_addOne {T : List (ℕ × ℕ)} (hnd : (T.map Prod.fst).Nodup) (k y : ℕ) :
    lookup (addOne T k) y = lookup T y + if y = k then 1 else 0 := by
  induction T with
  | nil =>
    dsimp only [addOne, lookup]
    by_cases hyk : y = k
    · subst hyk; simp
    · have hky : k ≠ y := Ne.symm hyk
      simp [hyk, hky]
  | cons q rest ih =>
    rcases q with ⟨x, c⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    dsimp only [addOne]
    by_cases hxk : x = k
    · subst hxk
      simp only [beq_self_eq_true, ↓reduceIte, lookup]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hyx : y ≠ x := Ne.symm hxy
        simp [hxy, hyx]
    · simp only [beq_iff_eq, hxk, ↓reduceIte, lookup]
      by_cases hxy : x = y
      · subst hxy
        simp only [beq_self_eq_true, ↓reduceIte, hxk, add_zero]
      · simp only [beq_iff_eq, hxy, ↓reduceIte]
        exact ih hnd.2

private lemma addMany_props (T : List (ℕ × ℕ)) (ks : List ℕ)
    (hnd : (T.map Prod.fst).Nodup) (hpos : ∀ p ∈ T, 0 < p.2) :
    ((addMany T ks).map Prod.fst).Nodup ∧
    (∀ p ∈ addMany T ks, 0 < p.2) ∧
    (∀ y : ℕ, lookup (addMany T ks) y = lookup T y + ks.count y) := by
  induction ks generalizing T with
  | nil => exact ⟨hnd, hpos, fun _ => by simp [addMany]⟩
  | cons k rest ih =>
    dsimp only [addMany] at ih ⊢
    rw [List.foldl_cons]
    obtain ⟨hnd', hpos', hlk'⟩ := ih (addOne T k) (nodup_addOne hnd k) (pos_addOne hpos k)
    refine ⟨hnd', hpos', fun y => ?_⟩
    rw [hlk' y, lookup_addOne hnd k y, List.count_cons]
    by_cases hyk : y = k
    · subst hyk; simp [beq_self_eq_true]; omega
    · have hky : (k == y) = false := beq_false_of_ne (Ne.symm hyk)
      simp [hyk, hky]

private lemma lookup_mem_of_nodup {T : List (ℕ × ℕ)} (hnd : (T.map Prod.fst).Nodup)
    {p : ℕ × ℕ} (hp : p ∈ T) : lookup T p.1 = p.2 := by
  induction T with
  | nil => cases hp
  | cons q rest ih =>
    rcases q with ⟨x, c⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hp with rfl | hrest
    · simp [lookup]
    · have hne : x ≠ p.1 := fun heq => hnd.1 (heq ▸ List.mem_map.mpr ⟨p, hrest, rfl⟩)
      simp only [lookup, beq_iff_eq, hne, ↓reduceIte]
      exact ih hnd.2 hrest

private lemma mem_map_fst_iff_lookup_pos {T : List (ℕ × ℕ)}
    (hnd : (T.map Prod.fst).Nodup) (hpos : ∀ p ∈ T, 0 < p.2) (y : ℕ) :
    y ∈ T.map Prod.fst ↔ 0 < lookup T y := by
  constructor
  · intro hy
    rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
    rw [lookup_mem_of_nodup hnd hp]
    exact hpos p hp
  · intro hlt
    induction T with
    | nil => simp [lookup] at hlt
    | cons q rest ih =>
      rcases q with ⟨x, c⟩
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [lookup] at hlt
      by_cases hxy : x = y
      · subst hxy; simp
      · simp only [beq_iff_eq, hxy, ↓reduceIte] at hlt
        exact List.mem_cons_of_mem _ (ih hnd.2 (fun r hr => hpos r (List.mem_cons_of_mem _ hr)) hlt)

private lemma flatMap_perm_of_perm {α β : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) (f : α → List β) :
    (l₁.flatMap f).Perm (l₂.flatMap f) := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons x _ ih => simp only [List.flatMap_cons]; exact ih.append_left (f x)
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact (List.perm_append_comm).append_right _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private lemma nodup_eraseDups_loop (l acc : List ℕ) (hacc : acc.Nodup) :
    (List.eraseDupsBy.loop (· == ·) l acc).Nodup := by
  induction l generalizing acc with
  | nil =>
    simp only [List.eraseDupsBy.loop]
    exact List.nodup_reverse.mpr hacc
  | cons x xs ih =>
    unfold List.eraseDupsBy.loop
    split
    · exact ih acc hacc
    · next h =>
      apply ih (x :: acc)
      rw [List.nodup_cons]
      refine ⟨?_, hacc⟩
      intro hx
      have htrue : acc.any (fun b => x == b) = true := List.any_eq_true.mpr ⟨x, hx, by simp⟩
      rw [h] at htrue
      exact Bool.false_ne_true htrue

private lemma nodup_eraseDups (l : List ℕ) : l.eraseDups.Nodup :=
  nodup_eraseDups_loop l [] List.nodup_nil

private lemma table_valid (n : ℕ) :
    ((table n).map Prod.fst).Nodup ∧
    (∀ p ∈ table n, 0 < p.2) ∧
    (∀ y : ℕ, lookup (table n) y = (stage n).count y) := by
  induction n with
  | zero =>
    refine ⟨by decide, fun p hp => by simp [table] at hp; rw [hp]; omega, fun y => ?_⟩
    simp only [table, lookup, stage, List.count_cons, List.count_nil]
    by_cases h2y : 2 = y
    · subst h2y; simp
    · simp [h2y]
  | succ n ih =>
    obtain ⟨hnd, hpos, hlk⟩ := ih
    obtain ⟨hnd', hpos', hlk'⟩ := addMany_props (table n) ((table n).flatMap fun p => [p.1, p.2]) hnd hpos
    refine ⟨hnd', hpos', fun y => ?_⟩
    change lookup (addMany (table n) ((table n).flatMap fun p => [p.1, p.2])) y =
      (stage n ++ nextSegment (stage n)).count y
    rw [hlk' y, hlk y, List.count_append]
    congr 1
    have hflat_eq : ((table n).flatMap fun p => [p.1, p.2]) =
        ((table n).map Prod.fst).flatMap fun x => [x, (stage n).count x] := by
      rw [List.flatMap_map]
      apply List.flatMap_congr
      intro p hp
      have hcnt : (stage n).count p.1 = p.2 := (hlk p.1).symm.trans (lookup_mem_of_nodup hnd hp)
      rw [hcnt]
    have hperm_keys : ((table n).map Prod.fst).Perm (stage n).eraseDups := by
      refine (List.perm_ext_iff_of_nodup hnd (nodup_eraseDups _)).mpr fun z => ?_
      rw [mem_map_fst_iff_lookup_pos hnd hpos z, hlk z, List.mem_eraseDups, List.count_pos_iff]
    rw [hflat_eq]
    exact (flatMap_perm_of_perm hperm_keys (fun x => [x, (stage n).count x])).count_eq y

private lemma check_188 :
    (List.range 188).all (fun k => decide (0 < lookup (table 64) (k + 1))) = true := by
  decide +kernel

end OeisA055174H1

theorem OMA.solution : OMA.R_oeis_a055174_R1.H1 := by
  intro m hm0 hm188
  refine ⟨64, ?_⟩
  have hchk := List.all_eq_true.mp OeisA055174H1.check_188 (m - 1) (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq, show m - 1 + 1 = m by omega] at hchk
  rw [(OeisA055174H1.table_valid 64).2.2 m] at hchk
  exact List.count_pos_iff.mp hchk
