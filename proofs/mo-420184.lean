import OMAStatements.S_mo_420184

private def toFinset (n : ℕ) (bs : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => bs.getD i.val false

private def allBools : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBools n).map (false :: ·) ++ (allBools n).map (true :: ·)

private lemma allBools_length : ∀ n bs, bs ∈ allBools n → bs.length = n := by
  intro n
  induction n with
  | zero =>
    intro bs hbs
    simp only [allBools, List.mem_singleton] at hbs
    subst hbs; rfl
  | succ n ih =>
    intro bs hbs
    simp only [allBools, List.mem_append, List.mem_map] at hbs
    rcases hbs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> simp [ih t ht]

private lemma allBools_nodup : ∀ n, (allBools n).Nodup := by
  intro n
  induction n with
  | zero => simp [allBools]
  | succ n ih =>
    simp only [allBools]
    rw [List.nodup_append]
    refine ⟨ih.map (fun _ _ h => (List.cons.inj h).2), ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    intro a ha b hb heq
    simp only [List.mem_map] at ha hb
    rcases ha with ⟨_, _, rfl⟩
    rcases hb with ⟨_, _, rfl⟩
    cases heq

private lemma toFinset_inj_allBools : ∀ n bs1 bs2,
    bs1 ∈ allBools n → bs2 ∈ allBools n → toFinset n bs1 = toFinset n bs2 → bs1 = bs2 := by
  intro n
  induction n with
  | zero =>
    intro bs1 bs2 h1 h2 _
    simp only [allBools, List.mem_singleton] at h1 h2
    rw [h1, h2]
  | succ n ih =>
    intro bs1 bs2 h1 h2 heq
    simp only [allBools, List.mem_append, List.mem_map] at h1 h2
    have h0 : bs1.getD 0 false = bs2.getD 0 false := by
      have hm := congrArg (fun S => (0 : Fin (n + 1)) ∈ S) heq
      simpa [toFinset] using hm
    have hsub : toFinset n bs1.tail = toFinset n bs2.tail := by
      ext i
      have hm := congrArg (fun S => i.succ ∈ S) heq
      rcases h1 with ⟨t1, ht1, rfl⟩ | ⟨t1, ht1, rfl⟩ <;>
      rcases h2 with ⟨t2, ht2, rfl⟩ | ⟨t2, ht2, rfl⟩ <;>
      simpa [toFinset] using hm
    rcases h1 with ⟨t1, ht1, rfl⟩ | ⟨t1, ht1, rfl⟩ <;>
    rcases h2 with ⟨t2, ht2, rfl⟩ | ⟨t2, ht2, rfl⟩
    · exact congrArg (false :: ·) (ih t1 t2 ht1 ht2 hsub)
    · simp at h0
    · simp at h0
    · exact congrArg (true :: ·) (ih t1 t2 ht1 ht2 hsub)

private lemma toFinset_surj_allBools : ∀ n (s : Finset (Fin n)),
    ∃ bs ∈ allBools n, toFinset n bs = s := by
  intro n
  induction n with
  | zero =>
    intro s
    refine ⟨[], by simp [allBools], ?_⟩
    ext i; exact Fin.elim0 i
  | succ n ih =>
    intro s
    let s' : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.succ ∈ s
    obtain ⟨bs, hbs, hseq⟩ := ih s'
    by_cases h0 : (0 : Fin (n + 1)) ∈ s
    · refine ⟨true :: bs, ?_, ?_⟩
      · simp only [allBools, List.mem_append, List.mem_map]
        exact Or.inr ⟨bs, hbs, rfl⟩
      · ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [toFinset, h0]
        · have hj := congrArg (fun S => j ∈ S) hseq
          simpa [toFinset, s'] using hj
    · refine ⟨false :: bs, ?_, ?_⟩
      · simp only [allBools, List.mem_append, List.mem_map]
        exact Or.inl ⟨bs, hbs, rfl⟩
      · ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [toFinset, h0]
        · have hj := congrArg (fun S => j ∈ S) hseq
          simpa [toFinset, s'] using hj

private def sublists {α : Type*} : List α → List (List α)
  | [] => [[]]
  | x :: xs => sublists xs ++ (sublists xs).map (x :: ·)

private lemma sublists_mem_subset {α : Type*} {U A : List α} (hA : A ∈ sublists U) :
    ∀ x ∈ A, x ∈ U := by
  induction U generalizing A with
  | nil =>
    simp only [sublists, List.mem_singleton] at hA
    subst hA; simp
  | cons u us ih =>
    simp only [sublists, List.mem_append, List.mem_map] at hA
    intro x hx
    rcases hA with hA | ⟨B, hB, rfl⟩
    · exact List.mem_cons_of_mem u (ih hA x hx)
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem u (ih hB x hx)

private lemma sublists_nodup {α : Type*} {U : List α} (hU : U.Nodup) : (sublists U).Nodup := by
  induction U with
  | nil => simp [sublists]
  | cons x xs ih =>
    have hxs : xs.Nodup := hU.of_cons
    have hnx : x ∉ xs := (List.nodup_cons.mp hU).1
    have ih' := ih hxs
    simp only [sublists]
    rw [List.nodup_append]
    refine ⟨ih', ih'.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    intro a ha b hb heq
    simp only [List.mem_map] at hb
    rcases hb with ⟨t, _, rfl⟩
    subst heq
    exact hnx (sublists_mem_subset ha x List.mem_cons_self)

private lemma sublists_nodup_mem {α : Type*} {U A : List α} (hU : U.Nodup) (hA : A ∈ sublists U) :
    A.Nodup := by
  induction U generalizing A with
  | nil =>
    simp only [sublists, List.mem_singleton] at hA
    subst hA; simp
  | cons u us ih =>
    simp only [sublists, List.mem_append, List.mem_map] at hA
    rcases hA with hA | ⟨B, hB, rfl⟩
    · exact ih hU.of_cons hA
    · rw [List.nodup_cons]
      refine ⟨fun hu => (List.nodup_cons.mp hU).1 (sublists_mem_subset hB u hu), ih hU.of_cons hB⟩

private def famToFinset (n : ℕ) (S : List (List Bool)) : Finset (Finset (Fin n)) :=
  (S.map (toFinset n)).toFinset

private lemma famToFinset_inj : ∀ {n : ℕ} {U : List (List Bool)},
    U.Nodup → (∀ x ∈ U, ∀ y ∈ U, toFinset n x = toFinset n y → x = y) →
    ∀ A ∈ sublists U, ∀ B ∈ sublists U, famToFinset n A = famToFinset n B → A = B := by
  intro n U hU hinj
  induction U with
  | nil =>
    intro A hA B hB _
    simp only [sublists, List.mem_singleton] at hA hB
    rw [hA, hB]
  | cons u us ih =>
    have hinj' : ∀ x ∈ us, ∀ y ∈ us, toFinset n x = toFinset n y → x = y :=
      fun x hx y hy => hinj x (List.mem_cons_of_mem u hx) y (List.mem_cons_of_mem u hy)
    have hnu : u ∉ us := (List.nodup_cons.mp hU).1
    have hnotmem : ∀ C ∈ sublists us, toFinset n u ∉ famToFinset n C := by
      intro C hC hmem
      simp only [famToFinset, List.mem_toFinset, List.mem_map] at hmem
      rcases hmem with ⟨c, hc, hce⟩
      have hcus := sublists_mem_subset hC c hc
      have heq := hinj c (List.mem_cons_of_mem u hcus) u List.mem_cons_self hce
      subst heq
      exact hnu hcus
    intro A hA B hB heq
    simp only [sublists, List.mem_append, List.mem_map] at hA hB
    rcases hA with hA | ⟨A', hA', rfl⟩ <;> rcases hB with hB | ⟨B', hB', rfl⟩
    · exact ih hU.of_cons hinj' A hA B hB heq
    · exfalso
      apply hnotmem A hA
      rw [heq]
      simp [famToFinset]
    · exfalso
      apply hnotmem B hB
      rw [← heq]
      simp [famToFinset]
    · have heq' : famToFinset n A' = famToFinset n B' := by
        ext s
        by_cases hs : s = toFinset n u
        · subst hs
          constructor <;> intro h <;> exfalso
          · exact hnotmem A' hA' h
          · exact hnotmem B' hB' h
        · have hm := congrArg (fun S => s ∈ S) heq
          simpa [famToFinset, hs] using hm
      exact congrArg (u :: ·) (ih hU.of_cons hinj' A' hA' B' hB' heq')

private lemma famToFinset_surj : ∀ {n : ℕ} {U : List (List Bool)}
    (S : Finset (Finset (Fin n))), S ⊆ (U.map (toFinset n)).toFinset →
    ∃ A ∈ sublists U, famToFinset n A = S := by
  intro n U
  induction U with
  | nil =>
    intro S hS
    refine ⟨[], by simp [sublists], ?_⟩
    ext x
    have := hS
    simp only [List.map_nil, List.toFinset_nil, Finset.subset_empty] at this
    subst this; simp [famToFinset]
  | cons u us ih =>
    intro S hS
    let S' := S.erase (toFinset n u)
    have hS' : S' ⊆ (us.map (toFinset n)).toFinset := by
      intro x hx
      have hxS : x ∈ S := Finset.mem_of_mem_erase hx
      have hxne : x ≠ toFinset n u := Finset.ne_of_mem_erase hx
      have := hS hxS
      simpa [hxne] using this
    obtain ⟨A, hA, hAS'⟩ := ih S' hS'
    by_cases hu : toFinset n u ∈ S
    · refine ⟨u :: A, ?_, ?_⟩
      · simp only [sublists, List.mem_append, List.mem_map]
        exact Or.inr ⟨A, hA, rfl⟩
      · ext x
        simp only [famToFinset, List.map_cons, List.toFinset_cons, Finset.mem_insert]
        rw [show (A.map (toFinset n)).toFinset = S' from hAS']
        by_cases hx : x = toFinset n u
        · simp [hx, hu]
        · simp [S', hx]
    · refine ⟨A, ?_, ?_⟩
      · simp only [sublists, List.mem_append]
        exact Or.inl hA
      · rw [show famToFinset n A = S' from hAS']
        exact Finset.erase_eq_of_notMem hu

private def subBool : List Bool → List Bool → Bool
  | [], [] => true
  | x :: xs, y :: ys => (!x || y) && subBool xs ys
  | _, _ => false

private lemma subBool_iff : ∀ n xs ys, xs ∈ allBools n → ys ∈ allBools n →
    (subBool xs ys = true ↔ toFinset n xs ⊆ toFinset n ys) := by
  intro n
  induction n with
  | zero =>
    intro xs ys hx hy
    simp only [allBools, List.mem_singleton] at hx hy
    subst hx; subst hy
    simp [subBool, toFinset]
  | succ n ih =>
    intro xs ys hx hy
    simp only [allBools, List.mem_append, List.mem_map] at hx hy
    rcases hx with ⟨tx, htx, rfl⟩ | ⟨tx, htx, rfl⟩ <;>
    rcases hy with ⟨ty, hty, rfl⟩ | ⟨ty, hty, rfl⟩
    · simp only [subBool, Bool.not_false, Bool.true_or, Bool.true_and]
      rw [ih tx ty htx hty]
      constructor
      · intro hsub i hi
        revert hi
        refine Fin.cases (by simp [toFinset]) (fun j hj => ?_) i
        have := @hsub j
        simpa [toFinset] using this (by simpa [toFinset] using hj)
      · intro hsub j hj
        have := hsub (by simpa [toFinset] using hj : j.succ ∈ toFinset (n + 1) (false :: tx))
        simpa [toFinset] using this
    · simp only [subBool, Bool.not_false, Bool.true_or, Bool.true_and]
      rw [ih tx ty htx hty]
      constructor
      · intro hsub i hi
        revert hi
        refine Fin.cases (by simp [toFinset]) (fun j hj => ?_) i
        have := hsub (by simpa [toFinset] using hj : j ∈ toFinset n tx)
        simpa [toFinset] using this
      · intro hsub j hj
        have := hsub (by simpa [toFinset] using hj : j.succ ∈ toFinset (n + 1) (false :: tx))
        simpa [toFinset] using this
    · simp only [subBool, Bool.not_true, Bool.false_or, Bool.false_and, Bool.false_eq_true, false_iff]
      intro hsub
      have := hsub (by simp [toFinset] : (0 : Fin (n + 1)) ∈ toFinset (n + 1) (true :: tx))
      simp [toFinset] at this
    · simp only [subBool, Bool.not_true, Bool.false_or, Bool.true_and]
      rw [ih tx ty htx hty]
      constructor
      · intro hsub i hi
        revert hi
        refine Fin.cases (by simp [toFinset]) (fun j hj => ?_) i
        have := hsub (by simpa [toFinset] using hj : j ∈ toFinset n tx)
        simpa [toFinset] using this
      · intro hsub j hj
        have := hsub (by simpa [toFinset] using hj : j.succ ∈ toFinset (n + 1) (true :: tx))
        simpa [toFinset] using this

private def isOddFam (S : List (List Bool)) : Bool :=
  S.all fun X => (S.countP (fun Y => subBool X Y)) % 2 == 1

private def countF (n : ℕ) : ℕ :=
  ((sublists (allBools n)).filter isOddFam).length

private lemma card_F_eq_countF (n : ℕ) : (OMA.S_mo_420184.F n).card = countF n := by
  have hU_nodup := allBools_nodup n
  have hinj : ∀ x ∈ allBools n, ∀ y ∈ allBools n, toFinset n x = toFinset n y → x = y :=
    fun x hx y hy => toFinset_inj_allBools n x y hx hy
  have hsub_nodup := sublists_nodup hU_nodup
  have hmem_iff : ∀ S ∈ sublists (allBools n),
      famToFinset n S ∈ OMA.S_mo_420184.F n ↔ isOddFam S = true := by
    intro S hS
    have hS_sub : ∀ x ∈ S, x ∈ allBools n := sublists_mem_subset hS
    have hS_nodup : S.Nodup := sublists_nodup_mem hU_nodup hS
    have hmap_nodup : (S.map (toFinset n)).Nodup := by
      rw [List.nodup_map_iff_inj_on hS_nodup]
      intro x hx y hy hxy
      exact hinj x (hS_sub x hx) y (hS_sub y hy) hxy
    simp only [OMA.S_mo_420184.F, Finset.mem_filter, Finset.mem_univ, true_and, isOddFam,
      List.all_eq_true, beq_iff_eq]
    constructor
    · intro h X hX
      have hX_mem : toFinset n X ∈ famToFinset n S := by
        simp [famToFinset]; exact ⟨X, hX, rfl⟩
      have hodd := h (toFinset n X) hX_mem
      have hcard : ((famToFinset n S).filter (fun Y => toFinset n X ⊆ Y)).card =
          S.countP (fun Y => subBool X Y) := by
        have hflt : (famToFinset n S).filter (fun Y => toFinset n X ⊆ Y) =
            ((S.filter (fun Y => subBool X Y)).map (toFinset n)).toFinset := by
          ext Z
          simp only [Finset.mem_filter, famToFinset, List.mem_toFinset, List.mem_map,
            List.mem_filter]
          constructor
          · rintro ⟨⟨Y, hYS, rfl⟩, hsub⟩
            refine ⟨Y, ⟨hYS, (subBool_iff n X Y (hS_sub X hX) (hS_sub Y hYS)).mpr hsub⟩, rfl⟩
          · rintro ⟨Y, ⟨hYS, hb⟩, rfl⟩
            exact ⟨⟨Y, hYS, rfl⟩, (subBool_iff n X Y (hS_sub X hX) (hS_sub Y hYS)).mp hb⟩
        rw [hflt, List.toFinset_card_of_nodup (by
          rw [List.nodup_map_iff_inj_on (hS_nodup.filter _)]
          intro a ha b hb hab
          rw [List.mem_filter] at ha hb
          exact hinj a (hS_sub a ha.1) b (hS_sub b hb.1) hab)]
        rw [List.length_map, List.countP_eq_length_filter]
      rw [← hcard]
      exact Nat.odd_iff.mp hodd
    · intro h A hA
      simp only [famToFinset, List.mem_toFinset, List.mem_map] at hA
      rcases hA with ⟨X, hX, rfl⟩
      have hpar := h X hX
      have hcard : ((famToFinset n S).filter (fun Y => toFinset n X ⊆ Y)).card =
          S.countP (fun Y => subBool X Y) := by
        have hflt : (famToFinset n S).filter (fun Y => toFinset n X ⊆ Y) =
            ((S.filter (fun Y => subBool X Y)).map (toFinset n)).toFinset := by
          ext Z
          simp only [Finset.mem_filter, famToFinset, List.mem_toFinset, List.mem_map,
            List.mem_filter]
          constructor
          · rintro ⟨⟨Y, hYS, rfl⟩, hsub⟩
            refine ⟨Y, ⟨hYS, (subBool_iff n X Y (hS_sub X hX) (hS_sub Y hYS)).mpr hsub⟩, rfl⟩
          · rintro ⟨Y, ⟨hYS, hb⟩, rfl⟩
            exact ⟨⟨Y, hYS, rfl⟩, (subBool_iff n X Y (hS_sub X hX) (hS_sub Y hYS)).mp hb⟩
        rw [hflt, List.toFinset_card_of_nodup (by
          rw [List.nodup_map_iff_inj_on (hS_nodup.filter _)]
          intro a ha b hb hab
          rw [List.mem_filter] at ha hb
          exact hinj a (hS_sub a ha.1) b (hS_sub b hb.1) hab)]
        rw [List.length_map, List.countP_eq_length_filter]
      rw [hcard]
      exact Nat.odd_iff.mpr hpar
  have hbij : OMA.S_mo_420184.F n =
      (((sublists (allBools n)).filter isOddFam).map (famToFinset n)).toFinset := by
    ext F₀
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
    constructor
    · intro hF₀
      have hsub_all : F₀ ⊆ ((allBools n).map (toFinset n)).toFinset := by
        intro s _
        obtain ⟨bs, hbs, rfl⟩ := toFinset_surj_allBools n s
        simp only [List.mem_toFinset, List.mem_map]
        exact ⟨bs, hbs, rfl⟩
      obtain ⟨S, hS, hSe⟩ := famToFinset_surj F₀ hsub_all
      refine ⟨S, ⟨hS, (hmem_iff S hS).mp (hSe ▸ hF₀)⟩, hSe⟩
    · rintro ⟨S, ⟨hS, ho⟩, rfl⟩
      exact (hmem_iff S hS).mpr ho
  rw [hbij, List.toFinset_card_of_nodup (by
    rw [List.nodup_map_iff_inj_on (hsub_nodup.filter _)]
    intro A hA B hB hab
    rw [List.mem_filter] at hA hB
    exact famToFinset_inj hU_nodup hinj A hA.1 B hB.1 hab), List.length_map]
  rfl

private theorem c0 : countF 0 = 2 := by decide
private theorem c1 : countF 1 = 3 := by decide
private theorem c2 : countF 2 = 7 := by decide
private theorem c3 : countF 3 = 43 := by decide

theorem OMA.solution : type_of% @OMA.S_mo_420184.main := by
  rw [card_F_eq_countF 0, card_F_eq_countF 1, card_F_eq_countF 2, card_F_eq_countF 3,
    c0, c1, c2, c3]
  exact ⟨rfl, rfl, rfl, rfl⟩
