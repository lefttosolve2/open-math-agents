import OMAReductions.R_opg_linial_berge_path_partition_duality_R2

-- Step opg-linial-berge-path-partition-duality.R2.H2: hypothesis H2 (Gallai-Milgram 1960)
-- Credit: @scipher888

namespace OMA.P_opg_linial_berge_path_partition_duality_R2_H2

open OMA.S_opg_linial_berge_path_partition_duality

section Core

variable {V : Type} [DecidableEq V] (D : Digraph V)

private lemma list_getElem_set_eq {α : Type*} (l : List α) {i j : ℕ} (a : α)
    (hj : j < (l.set i a).length) (h : j = i) : (l.set i a)[j] = a := by
  subst h; exact List.getElem_set_self (by simpa using hj)

private lemma head_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    l₁.head h₁ = l₂.head h₂ := by
  subst h; rfl

private def IsDPath (U : Finset V) (L : List V) : Prop :=
  L ≠ [] ∧ L.Nodup ∧ (∀ x ∈ L, x ∈ U) ∧ L.IsChain D.Adj

private structure PathPart (U : Finset V) where
  paths : List (List V)
  valid : ∀ L ∈ paths, IsDPath D U L
  cover : ∀ v ∈ U, ∃! i : Fin paths.length, v ∈ paths[i]

private def initOf {U : Finset V} (P : PathPart D U) (i : Fin P.paths.length) : V :=
  P.paths[i].head (P.valid _ (List.getElem_mem i.isLt)).1

omit [DecidableEq V] in
private lemma initOf_mem_path {U : Finset V} (P : PathPart D U) (i : Fin P.paths.length) :
    initOf D P i ∈ P.paths[i] :=
  List.head_mem _

private lemma initOf_mem_U {U : Finset V} (P : PathPart D U) (i : Fin P.paths.length) :
    initOf D P i ∈ U :=
  (P.valid _ (List.getElem_mem i.isLt)).2.2.1 _ (initOf_mem_path D P i)

private lemma initOf_injective {U : Finset V} (P : PathPart D U) :
    Function.Injective (initOf D P) := by
  intro i j h
  have hvU := initOf_mem_U D P i
  obtain ⟨k, hk, huniq⟩ := P.cover (initOf D P i) hvU
  have hi : i = k := huniq i (initOf_mem_path D P i)
  have hj : j = k := huniq j (h ▸ initOf_mem_path D P j)
  exact hi.trans hj.symm

private def initSet {U : Finset V} (P : PathPart D U) : Finset V :=
  Finset.univ.image (initOf D P)

private lemma card_initSet {U : Finset V} (P : PathPart D U) :
    (initSet D P).card = P.paths.length := by
  unfold initSet
  rw [Finset.card_image_of_injective _ (initOf_injective D P), Finset.card_fin]

private lemma initSet_subset {U : Finset V} (P : PathPart D U) :
    initSet D P ⊆ U := by
  intro v hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
  exact initOf_mem_U D P i

private lemma mem_initSet_iff {U : Finset V} (P : PathPart D U) {v : V} :
    v ∈ initSet D P ↔ ∃ i : Fin P.paths.length, initOf D P i = v := by
  simp [initSet]

omit [DecidableEq V] in
private lemma path_disjoint {U : Finset V} (P : PathPart D U)
    {i j : Fin P.paths.length} (hij : i ≠ j) {v : V}
    (hi : v ∈ P.paths[i]) (hj : v ∈ P.paths[j]) : False := by
  have hvU : v ∈ U := (P.valid _ (List.getElem_mem i.isLt)).2.2.1 v hi
  obtain ⟨k, _, huniq⟩ := P.cover v hvU
  exact hij ((huniq i hi).trans (huniq j hj).symm)

/-- Prepend `v₁` (not in `U'`) to path `j` of a path partition `Q'` of `U' = U.erase v₁`. -/
private def prependToPath {U : Finset V} {v₁ : V} (hv₁ : v₁ ∈ U)
    (Q' : PathPart D (U.erase v₁)) (j : Fin Q'.paths.length)
    (hadj : D.Adj v₁ (initOf D Q' j)) : PathPart D U where
  paths := Q'.paths.set j.val (v₁ :: Q'.paths[j.val])
  valid := by
    intro L hL
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hL
    rw [List.length_set] at hk
    by_cases hkj : k = j.val
    · rw [list_getElem_set_eq _ _ _ hkj]
      have hQj := Q'.valid _ (List.getElem_mem j.isLt)
      refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩
      · rw [List.nodup_cons]
        refine ⟨?_, hQj.2.1⟩
        intro hmem
        exact (Finset.mem_erase.mp (hQj.2.2.1 v₁ hmem)).1 rfl
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hv₁
        · exact (Finset.mem_erase.mp (hQj.2.2.1 x hx')).2
      · cases hL' : Q'.paths[j.val] with
        | nil => exact absurd hL' hQj.1
        | cons b bs =>
          have hchain := hQj.2.2.2
          rw [hL'] at hchain
          have hb : b = initOf D Q' j := by
            simp [initOf, hL']
          rw [hb]
          exact List.IsChain.cons_cons hadj (hb ▸ hchain)
    · rw [List.getElem_set_of_ne (Ne.symm hkj)]
      have hQk := Q'.valid _ (List.getElem_mem hk)
      exact ⟨hQk.1, hQk.2.1, fun x hx => (Finset.mem_erase.mp (hQk.2.2.1 x hx)).2, hQk.2.2.2⟩
  cover := by
    intro v hv
    by_cases hvv₁ : v = v₁
    · subst hvv₁
      refine ⟨⟨j.val, by rw [List.length_set]; exact j.isLt⟩, ?_, ?_⟩
      · simp [List.getElem_set_self]
      · intro ⟨k, hk⟩ hmem
        ext
        by_contra hne
        dsimp only at hne
        rw [List.length_set] at hk
        simp only [Fin.getElem_fin, List.getElem_set_of_ne (Ne.symm hne)] at hmem
        exact (Finset.mem_erase.mp ((Q'.valid _ (List.getElem_mem hk)).2.2.1 v hmem)).1 rfl
    · have hv' : v ∈ U.erase v₁ := Finset.mem_erase.mpr ⟨hvv₁, hv⟩
      obtain ⟨i, hi, huniq⟩ := Q'.cover v hv'
      refine ⟨⟨i.val, by rw [List.length_set]; exact i.isLt⟩, ?_, ?_⟩
      · by_cases hij : i.val = j.val
        · simp only [Fin.getElem_fin, list_getElem_set_eq _ _ _ hij, List.mem_cons]
          right; have : i = j := Fin.ext hij; rwa [← this]
        · simp only [Fin.getElem_fin, List.getElem_set_of_ne (Ne.symm hij)]
          exact hi
      · intro ⟨k, hk⟩ hmem
        ext
        dsimp only
        rw [List.length_set] at hk
        have hmem' : v ∈ Q'.paths[k] := by
          by_cases hkj : k = j.val
          · simp only [Fin.getElem_fin, list_getElem_set_eq _ _ _ hkj, List.mem_cons] at hmem
            rcases hmem with rfl | h'
            · exact absurd rfl hvv₁
            · simpa [hkj] using h'
          · simp only [Fin.getElem_fin, List.getElem_set_of_ne (Ne.symm hkj)] at hmem
            exact hmem
        exact congrArg Fin.val (huniq ⟨k, hk⟩ hmem')

private lemma prependToPath_length {U : Finset V} {v₁ : V} (hv₁ : v₁ ∈ U)
    (Q' : PathPart D (U.erase v₁)) (j : Fin Q'.paths.length)
    (hadj : D.Adj v₁ (initOf D Q' j)) :
    (prependToPath D hv₁ Q' j hadj).paths.length = Q'.paths.length :=
  List.length_set

private lemma prependToPath_initSet_subset {U : Finset V} {v₁ : V} (hv₁ : v₁ ∈ U)
    (Q' : PathPart D (U.erase v₁)) (j : Fin Q'.paths.length)
    (hadj : D.Adj v₁ (initOf D Q' j)) :
    initSet D (prependToPath D hv₁ Q' j hadj) ⊆ insert v₁ ((initSet D Q').erase (initOf D Q' j)) := by
  intro x hx
  obtain ⟨⟨k, hk⟩, _, rfl⟩ := Finset.mem_image.mp hx
  have hk' : k < Q'.paths.length := by simpa [prependToPath] using hk
  by_cases hkj : k = j.val
  · have hhead : initOf D (prependToPath D hv₁ Q' j hadj) ⟨k, hk⟩ = v₁ := by
      unfold initOf prependToPath
      exact head_eq_of_eq (list_getElem_set_eq _ _ hk hkj) _ (List.cons_ne_nil _ _)
    rw [hhead]
    exact Finset.mem_insert_self _ _
  · have hhead : initOf D (prependToPath D hv₁ Q' j hadj) ⟨k, hk⟩ = initOf D Q' ⟨k, hk'⟩ := by
      unfold initOf prependToPath
      exact head_eq_of_eq (List.getElem_set_of_ne (Ne.symm hkj) _ hk) _ _
    rw [hhead]
    apply Finset.mem_insert_of_mem
    refine Finset.mem_erase.mpr ⟨?_, (mem_initSet_iff D Q').mpr ⟨⟨k, hk'⟩, rfl⟩⟩
    intro heq
    exact hkj (congrArg Fin.val (initOf_injective D Q' heq))

/-- Prepend singleton path `[v₁]` to a path partition `Q'` of `U.erase v₁`. -/
private def consSingleton {U : Finset V} {v₁ : V} (hv₁ : v₁ ∈ U)
    (Q' : PathPart D (U.erase v₁)) : PathPart D U where
  paths := [v₁] :: Q'.paths
  valid := by
    intro L hL
    rcases List.mem_cons.mp hL with rfl | hL'
    · refine ⟨List.cons_ne_nil _ _, List.nodup_singleton _, ?_, List.isChain_singleton _⟩
      intro x hx; rw [List.mem_singleton.mp hx]; exact hv₁
    · have hQ := Q'.valid L hL'
      exact ⟨hQ.1, hQ.2.1, fun x hx => (Finset.mem_erase.mp (hQ.2.2.1 x hx)).2, hQ.2.2.2⟩
  cover := by
    intro v hv
    by_cases hvv₁ : v = v₁
    · subst hvv₁
      refine ⟨⟨0, Nat.succ_pos _⟩, by simp, ?_⟩
      intro ⟨k, hk⟩ hmem
      ext
      cases k with
      | zero => rfl
      | succ k =>
        simp only [Fin.getElem_fin, List.getElem_cons_succ] at hmem
        exact absurd rfl (Finset.mem_erase.mp ((Q'.valid _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hk))).2.2.1 v hmem)).1
    · have hv' : v ∈ U.erase v₁ := Finset.mem_erase.mpr ⟨hvv₁, hv⟩
      obtain ⟨i, hi, huniq⟩ := Q'.cover v hv'
      refine ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, by simpa using hi, ?_⟩
      intro ⟨k, hk⟩ hmem
      ext
      cases k with
      | zero =>
        simp only [Fin.getElem_fin, List.getElem_cons_zero, List.mem_singleton] at hmem
        exact absurd hmem hvv₁
      | succ k =>
        simp only [Fin.getElem_fin, List.getElem_cons_succ] at hmem
        exact congrArg Nat.succ (congrArg Fin.val (huniq ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hmem))

private lemma consSingleton_initSet_subset {U : Finset V} {v₁ : V} (hv₁ : v₁ ∈ U)
    (Q' : PathPart D (U.erase v₁)) :
    initSet D (consSingleton D hv₁ Q') ⊆ insert v₁ (initSet D Q') := by
  intro x hx
  obtain ⟨⟨k, hk⟩, _, rfl⟩ := Finset.mem_image.mp hx
  cases k with
  | zero =>
    have : initOf D (consSingleton D hv₁ Q') ⟨0, hk⟩ = v₁ := by simp [initOf, consSingleton]
    rw [this]; exact Finset.mem_insert_self _ _
  | succ k =>
    have hk' : k < Q'.paths.length := Nat.lt_of_succ_lt_succ hk
    have : initOf D (consSingleton D hv₁ Q') ⟨k + 1, hk⟩ = initOf D Q' ⟨k, hk'⟩ := by
      simp [initOf, consSingleton]
    rw [this]
    exact Finset.mem_insert_of_mem ((mem_initSet_iff D Q').mpr ⟨⟨k, hk'⟩, rfl⟩)

/-- Delete singleton path `i₁` (equal to `[v₁]`) from `P` to get a path partition of `U.erase v₁`. -/
private def eraseSingletonPath {U : Finset V} (P : PathPart D U)
    (i₁ : Fin P.paths.length) (hsingle : P.paths[i₁] = [initOf D P i₁]) :
    PathPart D (U.erase (initOf D P i₁)) where
  paths := P.paths.eraseIdx i₁.val
  valid := by
    intro L hL
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hL
    have hk_lt : k < P.paths.length - 1 := by simpa [List.length_eraseIdx_of_lt i₁.isLt] using hk
    rw [List.getElem_eraseIdx]
    split_ifs with hlt
    · have hPk := P.valid P.paths[k] (List.getElem_mem (by omega))
      refine ⟨hPk.1, hPk.2.1, fun x hx => Finset.mem_erase.mpr ⟨?_, hPk.2.2.1 x hx⟩, hPk.2.2.2⟩
      intro heq
      subst heq
      exact path_disjoint D P (show (⟨k, by omega⟩ : Fin P.paths.length) ≠ i₁ by
        intro h; have hval : k = i₁.val := congrArg Fin.val h; omega) hx (initOf_mem_path D P i₁)
    · have hPk := P.valid P.paths[k + 1] (List.getElem_mem (by omega))
      refine ⟨hPk.1, hPk.2.1, fun x hx => Finset.mem_erase.mpr ⟨?_, hPk.2.2.1 x hx⟩, hPk.2.2.2⟩
      intro heq
      subst heq
      exact path_disjoint D P (show (⟨k + 1, by omega⟩ : Fin P.paths.length) ≠ i₁ by
        intro h; have hval : k + 1 = i₁.val := congrArg Fin.val h; omega) hx (initOf_mem_path D P i₁)
  cover := by
    intro v hv
    obtain ⟨hvne, hvU⟩ := Finset.mem_erase.mp hv
    obtain ⟨i, hi, huniq⟩ := P.cover v hvU
    have hine : i ≠ i₁ := by
      intro heq
      subst heq
      rw [hsingle, List.mem_singleton] at hi
      exact hvne hi
    have hlen : (P.paths.eraseIdx i₁.val).length = P.paths.length - 1 :=
      List.length_eraseIdx_of_lt i₁.isLt
    by_cases hlt : i.val < i₁.val
    · refine ⟨⟨i.val, by omega⟩, ?_, ?_⟩
      · simp only [Fin.getElem_fin, List.getElem_eraseIdx, dif_pos hlt]; exact hi
      · intro ⟨k, hk⟩ hmem
        ext; dsimp only
        simp only [Fin.getElem_fin] at hmem
        rw [List.getElem_eraseIdx] at hmem
        split_ifs at hmem with hklt
        · exact congrArg Fin.val (huniq ⟨k, by omega⟩ hmem)
        · have : (⟨k + 1, by omega⟩ : Fin P.paths.length) = i := huniq ⟨k + 1, by omega⟩ hmem
          have hval : k + 1 = i.val := congrArg Fin.val this; omega
    · have hi_ne : i.val ≠ i₁.val := fun h => hine (Fin.ext h)
      refine ⟨⟨i.val - 1, by omega⟩, ?_, ?_⟩
      · have hnot : ¬ (i.val - 1 < i₁.val) := by omega
        have hadd : i.val - 1 + 1 = i.val := by omega
        simp only [Fin.getElem_fin, List.getElem_eraseIdx, dif_neg hnot, hadd]; exact hi
      · intro ⟨k, hk⟩ hmem
        ext; dsimp only
        simp only [Fin.getElem_fin] at hmem
        rw [List.getElem_eraseIdx] at hmem
        split_ifs at hmem with hklt
        · have : (⟨k, by omega⟩ : Fin P.paths.length) = i := huniq ⟨k, by omega⟩ hmem
          have hval : k = i.val := congrArg Fin.val this; omega
        · have : (⟨k + 1, by omega⟩ : Fin P.paths.length) = i := huniq ⟨k + 1, by omega⟩ hmem
          have hval : k + 1 = i.val := congrArg Fin.val this; omega

/-- Drop the head `v₁` from path `i₁` (when `P.paths[i₁] = v₁ :: u :: rest`) to get a path partition of `U.erase v₁`. -/
private def popHeadPath {U : Finset V} (P : PathPart D U)
    (i₁ : Fin P.paths.length) (u : V) (rest : List V)
    (hpath : P.paths[i₁] = initOf D P i₁ :: u :: rest) :
    PathPart D (U.erase (initOf D P i₁)) where
  paths := P.paths.set i₁.val (u :: rest)
  valid := by
    intro L hL
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hL
    rw [List.length_set] at hk
    by_cases hki : k = i₁.val
    · rw [list_getElem_set_eq _ _ _ hki]
      have hPi := P.valid _ (List.getElem_mem i₁.isLt)
      have hpath' : P.paths[i₁.val] = initOf D P i₁ :: u :: rest := hpath
      rw [hpath'] at hPi
      refine ⟨List.cons_ne_nil _ _, (List.nodup_cons.mp hPi.2.1).2, ?_, ?_⟩
      · intro x hx
        refine Finset.mem_erase.mpr ⟨?_, hPi.2.2.1 x (List.mem_cons_of_mem _ hx)⟩
        intro heq
        subst heq
        exact (List.nodup_cons.mp hPi.2.1).1 hx
      · exact List.IsChain.tail hPi.2.2.2
    · rw [List.getElem_set_of_ne (Ne.symm hki)]
      have hPk := P.valid _ (List.getElem_mem hk)
      refine ⟨hPk.1, hPk.2.1, fun x hx => Finset.mem_erase.mpr ⟨?_, hPk.2.2.1 x hx⟩, hPk.2.2.2⟩
      intro heq
      subst heq
      exact path_disjoint D P (show (⟨k, hk⟩ : Fin P.paths.length) ≠ i₁ by
        intro h; exact hki (congrArg Fin.val h)) hx (initOf_mem_path D P i₁)
  cover := by
    intro v hv
    obtain ⟨hvne, hvU⟩ := Finset.mem_erase.mp hv
    obtain ⟨i, hi, huniq⟩ := P.cover v hvU
    refine ⟨⟨i.val, by rw [List.length_set]; exact i.isLt⟩, ?_, ?_⟩
    · simp only [Fin.getElem_fin]
      by_cases hii : i.val = i₁.val
      · rw [list_getElem_set_eq _ _ _ hii]
        have hi' : v ∈ P.paths[i₁] := (Fin.ext hii) ▸ hi
        rw [hpath, List.mem_cons] at hi'
        exact hi'.resolve_left hvne
      · rw [List.getElem_set_of_ne (Ne.symm hii)]
        exact hi
    · intro ⟨k, hk⟩ hmem
      ext; dsimp only
      simp only [Fin.getElem_fin] at hmem
      rw [List.length_set] at hk
      have hmem' : v ∈ P.paths[k] := by
        by_cases hki : k = i₁.val
        · rw [list_getElem_set_eq _ _ _ hki] at hmem
          have hmem'' : v ∈ P.paths[i₁] := by rw [hpath]; exact List.mem_cons_of_mem _ hmem
          simpa [hki] using hmem''
        · rwa [List.getElem_set_of_ne (Ne.symm hki)] at hmem
      exact congrArg Fin.val (huniq ⟨k, hk⟩ hmem')

/-- Gallai–Milgram inductive step: given any path partition `P` of `U`, either there is an
independent set `S ⊆ U` of size `P.paths.length`, or a strictly smaller path partition `Q` of `U`
with `initSet Q ⊆ initSet P`. -/
private lemma gallai_milgram_step (hloop : ∀ v, ¬ D.Adj v v) :
    ∀ (n : ℕ) (U : Finset V), U.card = n → ∀ (P : PathPart D U),
      (∃ S : Finset V, S ⊆ U ∧ S.card = P.paths.length ∧ ∀ x ∈ S, ∀ y ∈ S, ¬ D.Adj x y) ∨
      (∃ Q : PathPart D U, Q.paths.length < P.paths.length ∧ initSet D Q ⊆ initSet D P) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U hU P
    by_cases hind : ∀ x ∈ initSet D P, ∀ y ∈ initSet D P, ¬ D.Adj x y
    · left
      exact ⟨initSet D P, initSet_subset D P, card_initSet D P, hind⟩
    · push Not at hind
      obtain ⟨v₁, hv₁I, v₂, hv₂I, hadj12⟩ := hind
      obtain ⟨i₁, rfl⟩ := (mem_initSet_iff D P).mp hv₁I
      obtain ⟨i₂, rfl⟩ := (mem_initSet_iff D P).mp hv₂I
      have hne12 : initOf D P i₁ ≠ initOf D P i₂ := fun h => hloop _ (h ▸ hadj12)
      have hi12 : i₁ ≠ i₂ := fun h => hne12 (by rw [h])
      have hv₁U : initOf D P i₁ ∈ U := initOf_mem_U D P i₁
      cases hpath : P.paths[i₁] with
      | nil => exact absurd hpath (P.valid _ (List.getElem_mem i₁.isLt)).1
      | cons a tail =>
        have ha : a = initOf D P i₁ := by simp [initOf, hpath]
        subst ha
        cases tail with
        | nil =>
          -- Case 1: P.paths[i₁] = [v₁]; erase i₁ and prepend v₁ to i₂
          right
          let P' := eraseSingletonPath D P i₁ hpath
          have hP'len : P'.paths.length = P.paths.length - 1 :=
            List.length_eraseIdx_of_lt i₁.isLt
          -- Find the index of v₂ in P'
          have hv₂U' : initOf D P i₂ ∈ U.erase (initOf D P i₁) :=
            Finset.mem_erase.mpr ⟨hne12.symm, initOf_mem_U D P i₂⟩
          have hv₂_in_initP' : initOf D P i₂ ∈ initSet D P' := by
            by_cases hlt : i₂.val < i₁.val
            · refine (mem_initSet_iff D P').mpr ⟨⟨i₂.val, by omega⟩, ?_⟩
              unfold initOf P' eraseSingletonPath
              refine head_eq_of_eq ?_ _ _
              change (P.paths.eraseIdx i₁.val)[i₂.val]'(by rw [List.length_eraseIdx_of_lt i₁.isLt]; omega) = P.paths[i₂.val]
              rw [List.getElem_eraseIdx, dif_pos hlt]
            · have hne_val : i₂.val ≠ i₁.val := fun h => hi12 (Fin.ext h).symm
              refine (mem_initSet_iff D P').mpr ⟨⟨i₂.val - 1, by omega⟩, ?_⟩
              have hnot : ¬ (i₂.val - 1 < i₁.val) := by omega
              have hadd : i₂.val - 1 + 1 = i₂.val := by omega
              unfold initOf P' eraseSingletonPath
              refine head_eq_of_eq ?_ _ _
              change (P.paths.eraseIdx i₁.val)[i₂.val - 1]'(by rw [List.length_eraseIdx_of_lt i₁.isLt]; omega) = P.paths[i₂.val]
              rw [List.getElem_eraseIdx, dif_neg hnot]
              simp only [hadd]
          obtain ⟨j₂, hj₂⟩ := (mem_initSet_iff D P').mp hv₂_in_initP'
          let Q := prependToPath D hv₁U P' j₂ (hj₂.symm ▸ hadj12)
          refine ⟨Q, ?_, ?_⟩
          · rw [prependToPath_length, hP'len]
            have := i₁.isLt; omega
          · intro x hx
            have hx' := prependToPath_initSet_subset D hv₁U P' j₂ (hj₂.symm ▸ hadj12) hx
            rcases Finset.mem_insert.mp hx' with rfl | hx''
            · exact hv₁I
            · obtain ⟨k, rfl⟩ := (mem_initSet_iff D P').mp (Finset.mem_erase.mp hx'').2
              have hk_lt : k.val < P.paths.length - 1 := by omega
              by_cases hklt : k.val < i₁.val
              · have : initOf D P' k = initOf D P ⟨k.val, by omega⟩ := by
                  unfold initOf P' eraseSingletonPath
                  refine head_eq_of_eq ?_ _ _
                  change (P.paths.eraseIdx i₁.val)[k.val] = P.paths[k.val]
                  rw [List.getElem_eraseIdx, dif_pos hklt]
                rw [this]; exact (mem_initSet_iff D P).mpr ⟨⟨k.val, by omega⟩, rfl⟩
              · have : initOf D P' k = initOf D P ⟨k.val + 1, by omega⟩ := by
                  unfold initOf P' eraseSingletonPath
                  refine head_eq_of_eq ?_ _ _
                  change (P.paths.eraseIdx i₁.val)[k.val] = P.paths[k.val + 1]
                  rw [List.getElem_eraseIdx, dif_neg hklt]
                rw [this]; exact (mem_initSet_iff D P).mpr ⟨⟨k.val + 1, by omega⟩, rfl⟩
        | cons u rest =>
          -- Case 2: P.paths[i₁] = v₁ :: u :: rest; pop v₁ and apply IH on U.erase v₁
          have hadj1u : D.Adj (initOf D P i₁) u := by
            have hc := (P.valid _ (List.getElem_mem i₁.isLt)).2.2.2
            have hpath' : P.paths[i₁.val] = initOf D P i₁ :: u :: rest := hpath
            rw [hpath'] at hc
            exact List.IsChain.rel hc
          let P' := popHeadPath D P i₁ u rest hpath
          have hP'len : P'.paths.length = P.paths.length := List.length_set
          have hP'init : initSet D P' ⊆ insert u ((initSet D P).erase (initOf D P i₁)) := by
            intro x hx
            obtain ⟨⟨k, hk⟩, _, rfl⟩ := Finset.mem_image.mp hx
            have hk' : k < P.paths.length := by simpa [P', popHeadPath] using hk
            by_cases hki : k = i₁.val
            · have : initOf D P' ⟨k, hk⟩ = u := by
                unfold initOf P' popHeadPath
                exact head_eq_of_eq (list_getElem_set_eq _ _ hk hki) _ (List.cons_ne_nil _ _)
              rw [this]; exact Finset.mem_insert_self _ _
            · have : initOf D P' ⟨k, hk⟩ = initOf D P ⟨k, hk'⟩ := by
                unfold initOf P' popHeadPath
                exact head_eq_of_eq (List.getElem_set_of_ne (Ne.symm hki) _ hk) _ _
              rw [this]
              apply Finset.mem_insert_of_mem
              refine Finset.mem_erase.mpr ⟨?_, (mem_initSet_iff D P).mpr ⟨⟨k, hk'⟩, rfl⟩⟩
              intro heq
              exact hki (congrArg Fin.val (initOf_injective D P heq))
          have hcard' : (U.erase (initOf D P i₁)).card < n := by
            rw [← hU]; exact Finset.card_erase_lt_of_mem hv₁U
          rcases ih (U.erase (initOf D P i₁)).card hcard' (U.erase (initOf D P i₁)) rfl P' with
            ⟨S, hSU', hScard, hSind⟩ | ⟨Q', hQ'len, hQ'init⟩
          · -- Subcase 2a: independent set S of size P'.paths.length = P.paths.length
            left
            exact ⟨S, hSU'.trans (Finset.erase_subset _ _), hScard.trans hP'len, hSind⟩
          · -- Subcase 2b: smaller path partition Q' of U.erase v₁
            right
            by_cases huQ : u ∈ initSet D Q'
            · obtain ⟨ju, hju⟩ := (mem_initSet_iff D Q').mp huQ
              let Q := prependToPath D hv₁U Q' ju (hju.symm ▸ hadj1u)
              refine ⟨Q, ?_, ?_⟩
              · rw [prependToPath_length]; omega
              · intro x hx
                have hx' := prependToPath_initSet_subset D hv₁U Q' ju (hju.symm ▸ hadj1u) hx
                rcases Finset.mem_insert.mp hx' with rfl | hx''
                · exact hv₁I
                · have ⟨hxne, hxQ'⟩ := Finset.mem_erase.mp hx''
                  rw [hju] at hxne
                  have hxP' := hP'init (hQ'init hxQ')
                  exact (Finset.mem_erase.mp ((Finset.mem_insert.mp hxP').resolve_left hxne)).2
            · by_cases hv2Q : initOf D P i₂ ∈ initSet D Q'
              · obtain ⟨j2, hj2⟩ := (mem_initSet_iff D Q').mp hv2Q
                let Q := prependToPath D hv₁U Q' j2 (hj2.symm ▸ hadj12)
                refine ⟨Q, ?_, ?_⟩
                · rw [prependToPath_length]; omega
                · intro x hx
                  have hx' := prependToPath_initSet_subset D hv₁U Q' j2 (hj2.symm ▸ hadj12) hx
                  rcases Finset.mem_insert.mp hx' with rfl | hx''
                  · exact hv₁I
                  · have hxQ' := (Finset.mem_erase.mp hx'').2
                    have hxne_u : x ≠ u := fun h => huQ (h ▸ hxQ')
                    have hxP' := hP'init (hQ'init hxQ')
                    exact (Finset.mem_erase.mp ((Finset.mem_insert.mp hxP').resolve_left hxne_u)).2
              · -- Neither u nor v₂ is in initSet Q': prepend singleton [v₁]
                have hQ'sub : initSet D Q' ⊆ ((initSet D P).erase (initOf D P i₁)).erase (initOf D P i₂) := by
                  intro x hx
                  have hxne_u : x ≠ u := fun h => huQ (h ▸ hx)
                  have hxne_v2 : x ≠ initOf D P i₂ := fun h => hv2Q (h ▸ hx)
                  have hxP' := (Finset.mem_insert.mp (hP'init (hQ'init hx))).resolve_left hxne_u
                  exact Finset.mem_erase.mpr ⟨hxne_v2, hxP'⟩
                have hcard_le : Q'.paths.length ≤ P.paths.length - 2 := by
                  have h1 : (initSet D Q').card ≤ (((initSet D P).erase (initOf D P i₁)).erase (initOf D P i₂)).card :=
                    Finset.card_le_card hQ'sub
                  have hv2_in_e1 : initOf D P i₂ ∈ (initSet D P).erase (initOf D P i₁) :=
                    Finset.mem_erase.mpr ⟨hne12.symm, hv₂I⟩
                  rw [Finset.card_erase_of_mem hv2_in_e1, Finset.card_erase_of_mem hv₁I,
                      card_initSet, card_initSet] at h1
                  omega
                have h2le : 2 ≤ P.paths.length := by
                  have hsub2 : ({initOf D P i₁, initOf D P i₂} : Finset V) ⊆ initSet D P := by
                    intro x hx
                    rcases Finset.mem_insert.mp hx with rfl | hx'
                    · exact hv₁I
                    · rw [Finset.mem_singleton.mp hx']; exact hv₂I
                  have := Finset.card_le_card hsub2
                  rw [Finset.card_pair hne12, card_initSet] at this
                  exact this
                let Q := consSingleton D hv₁U Q'
                refine ⟨Q, ?_, ?_⟩
                · show Q'.paths.length + 1 < P.paths.length
                  omega
                · intro x hx
                  have hx' := consSingleton_initSet_subset D hv₁U Q' hx
                  rcases Finset.mem_insert.mp hx' with rfl | hxQ'
                  · exact hv₁I
                  · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hQ'sub hxQ')).2).2

/-- Iterating `gallai_milgram_step` on `P.paths.length` yields a path partition and an independent
set of the same cardinality. -/
private lemma gallai_milgram_of_part (hloop : ∀ v, ¬ D.Adj v v) (U : Finset V) :
    ∀ (m : ℕ) (P : PathPart D U), P.paths.length = m →
      ∃ (Q : PathPart D U) (S : Finset V),
        S ⊆ U ∧ S.card = Q.paths.length ∧ ∀ x ∈ S, ∀ y ∈ S, ¬ D.Adj x y := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro P hPm
    rcases gallai_milgram_step D hloop U.card U rfl P with
      ⟨S, hSU, hScard, hSind⟩ | ⟨Q, hQlt, _⟩
    · exact ⟨P, S, hSU, hScard, hSind⟩
    · exact ih Q.paths.length (hPm ▸ hQlt) Q rfl

/-- The trivial singleton path partition of `U`. -/
private noncomputable def singletonPart (U : Finset V) : PathPart D U where
  paths := U.toList.map (fun v => [v])
  valid := by
    intro L hL
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hL
    refine ⟨List.cons_ne_nil _ _, List.nodup_singleton _, ?_, List.isChain_singleton _⟩
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact Finset.mem_toList.mp hv
  cover := by
    intro v hv
    have hvL : v ∈ U.toList := Finset.mem_toList.mpr hv
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hvL
    refine ⟨⟨k, by rw [List.length_map]; exact hk⟩, ?_, ?_⟩
    · simp only [Fin.getElem_fin, List.getElem_map, List.mem_singleton, hget]
    · intro ⟨j, hj⟩ hmem
      ext; dsimp only
      rw [List.length_map] at hj
      simp only [Fin.getElem_fin, List.getElem_map, List.mem_singleton] at hmem
      have hnodup : U.toList.Nodup := U.nodup_toList
      exact (List.Nodup.getElem_inj_iff hnodup).mp (hmem.symm.trans hget.symm)

end Core

private theorem main_H2 : OMA.R_opg_linial_berge_path_partition_duality_R2.H2 := by
  intro V _ D hloop k hk
  subst hk
  classical
  obtain ⟨Q, S, _, hScard, hSind⟩ :=
    gallai_milgram_of_part D hloop Finset.univ (singletonPart D Finset.univ).paths.length
      (singletonPart D Finset.univ) rfl
  let N := Q.paths.length
  let len : Fin N → ℕ := fun j => Q.paths[j.val].length - 1
  have hlen_pos : ∀ j : Fin N, 0 < Q.paths[j.val].length := fun j =>
    List.length_pos_of_ne_nil (Q.valid _ (List.getElem_mem j.isLt)).1
  have hlen_eq : ∀ j : Fin N, len j + 1 = Q.paths[j.val].length := fun j =>
    Nat.sub_add_cancel (hlen_pos j)
  let p : ∀ j : Fin N, Fin (len j + 1) → V := fun j i =>
    Q.paths[j.val][i.val]'(by rw [← hlen_eq j]; exact i.isLt)
  refine ⟨N, len, p, ?_, ?_, S, fun _ => (0 : Fin 1), ?_, ?_⟩
  · intro j
    have hQj := Q.valid _ (List.getElem_mem j.isLt)
    refine ⟨?_, ?_⟩
    · intro a b hab
      ext
      exact (List.Nodup.getElem_inj_iff hQj.2.1).mp hab
    · intro i
      exact List.isChain_iff_getElem.mp hQj.2.2.2 i.val (by
        have := i.isLt; have := hlen_eq j; omega)
  · intro v
    obtain ⟨j, hj, huniq_j⟩ := Q.cover v (Finset.mem_univ v)
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hj
    have hidx' : idx < len j + 1 := by rw [hlen_eq j]; exact hidx
    refine ⟨⟨j, ⟨idx, hidx'⟩⟩, hget, ?_⟩
    rintro ⟨j', ⟨idx', hidx''⟩⟩ hEq
    have hj'_mem : v ∈ Q.paths[j'.val] := by
      rw [← hEq]; exact List.getElem_mem _
    have hjj' : j' = j := huniq_j j' hj'_mem
    subst hjj'
    have hnodup := (Q.valid _ (List.getElem_mem j'.isLt)).2.1
    have hidx_eq : idx' = idx :=
      (List.Nodup.getElem_inj_iff hnodup).mp (hEq.trans hget.symm)
    subst hidx_eq
    rfl
  · intro u hu v hv hadj
    exact absurd hadj (hSind u hu v hv)
  · have hsum : ∑ j : Fin N, min (len j + 1) 1 = N := by
      simp
    omega

end OMA.P_opg_linial_berge_path_partition_duality_R2_H2

theorem OMA.solution : OMA.R_opg_linial_berge_path_partition_duality_R2.H2 :=
  OMA.P_opg_linial_berge_path_partition_duality_R2_H2.main_H2
