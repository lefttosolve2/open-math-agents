import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-! The independence-eight case via local neighbourhood patterns. -/

open SimpleGraph Finset
open scoped BigOperators

private def tag (s p q : ℕ) (i : Fin 10) : Fin 6 :=
  if i.val = 0 then 0 else if i.val = 1 then 1 else
  if i.val < 2 + s then 2 else if i.val < 2 + s + p then 3 else
  if i.val < 2 + s + p + q then 4 else 5

private abbrev permitted (e : Bool) (a b : Fin 6) : Prop :=
  (a = 0 ∧ ((b = 1 ∧ e = true) ∨ b = 2 ∨ b = 3)) ∨
  (b = 0 ∧ ((a = 1 ∧ e = true) ∨ a = 2 ∨ a = 3)) ∨
  (a = 1 ∧ (b = 2 ∨ b = 4)) ∨
  (b = 1 ∧ (a = 2 ∨ a = 4))

private def ordering (k : Fin 7) : Fin 10 → Fin 10 :=
  if k = 0 then ![0,2,3,1,4,5,6,7,8,9] else
  if k = 1 then ![0,2,3,5,4,1,6,7,8,9] else
  if k = 2 then ![0,2,3,4,6,1,5,7,8,9] else
  if k = 3 then ![0,2,5,3,6,1,4,7,8,9] else
  if k = 4 then ![0,4,5,2,6,1,3,7,8,9] else
  if k = 5 then ![2,3,0,5,7,1,6,4,8,9] else
  ![2,4,0,3,7,1,6,5,8,9]

private lemma ordering_inj :
    ∀ k : Fin 7, ∀ i j : Fin 10,
      ordering k i = ordering k j → i = j := by decide

private abbrev admissible (s p q : Fin 9) (e : Bool) : Prop :=
  (0 < s.val ∧ e = false ∧ s.val + p.val + q.val ≤ 4) ∨
  (s.val = 0 ∧ p.val ≤ 3 ∧ q.val ≤ 2) ∨
  (0 < s.val ∧ e = false ∧ s.val + p.val ≤ 4 ∧
    s.val + q.val ≤ 3 ∧ s.val + p.val + q.val ≤ 5)

private def pickOrder (s p q : Fin 9) (e : Bool) : Fin 7 :=
  if s.val = 1 ∧
      ((p.val = 2 ∧ q.val = 2) ∨
       (p.val = 3 ∧ q.val = 1)) then 5
  else if s.val = 2 ∧ p.val = 2 ∧ q.val = 1 then 6
  else if s.val = 0 then
    if e = true then
      if q.val = 0 ∨ p.val = 3 then 1
      else if p.val = 0 then 4
      else if p.val = 1 then 3
      else 2
    else
      if p.val = 3 ∧ q.val = 2 then 1 else 0
  else 0

private def admissibleB
    (s p q : Fin 9) (e : Bool) : Bool :=
  decide (admissible s p q e)

private def badB
    (s p q : Fin 9) (e : Bool) (i j : Fin 10) : Bool :=
  decide
    (i < j ∧
      (618970019714747783169716278 : ℕ).testBit
        (i.val * 10 + j.val) = false ∧
      permitted e
        (tag s.val p.val q.val
          (ordering (pickOrder s p q e) i))
        (tag s.val p.val q.val
          (ordering (pickOrder s p q e) j)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
private lemma pattern_certificate :
    ∀ s p q : Fin 9, ∀ e : Bool,
      admissibleB s p q e = true →
      ∀ i j : Fin 10, badB s p q e i j = false := by
  intro s p
  fin_cases s <;> fin_cases p <;> decide

private lemma pattern_table :
    ∀ s p q : Fin 9, ∀ e : Bool,
    admissible s p q e →
    ∃ k : Fin 7, ∀ i j : Fin 10, i < j →
      (618970019714747783169716278 : ℕ).testBit
        (i.val * 10 + j.val) = false →
      ¬ permitted e (tag s.val p.val q.val (ordering k i))
        (tag s.val p.val q.val (ordering k j)) := by
  intro s p q e h
  refine ⟨pickOrder s p q e, ?_⟩
  intro i j hij hbit hp
  have hA : admissibleB s p q e = true := by
    unfold admissibleB
    exact decide_eq_true h
  have hB : badB s p q e i j = true := by
    unfold badB
    exact decide_eq_true ⟨hij, hbit, hp⟩
  have hC := pattern_certificate s p q e hA i j
  exact Bool.noConfusion (hB.symm.trans hC)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private lemma tag_card :
    ∀ s p q : Fin 9, s.val + p.val + q.val ≤ 8 →
    ∀ t : Fin 6,
    (Finset.univ.filter
      fun i : Fin 10 => tag s.val p.val q.val i = t).card =
    (![1,1,s.val,p.val,q.val,8-(s.val+p.val+q.val)] :
      Fin 6 → ℕ) t := by decide

open scoped Classical

private abbrev Embeds (C : SimpleGraph (Fin 19)) : Prop :=
  ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
    (618970019714747783169716278 : ℕ).testBit
      (i.val * 10 + j.val) = false →
    ¬ C.Adj (f i) (f j)

private noncomputable def contacts
    (C : SimpleGraph (Fin 19))
    (A : Finset (Fin 19)) (x : Fin 19) :
    Finset (Fin 19) :=
  A.filter (C.Adj x)

private lemma contacts_mem
    {C : SimpleGraph (Fin 19)} {A : Finset (Fin 19)}
    {x a : Fin 19} :
    a ∈ contacts C A x ↔ a ∈ A ∧ C.Adj x a := by
  simp [contacts]

private lemma contacts_disjoint
    (C : SimpleGraph (Fin 19)) (ht : C.CliqueFree 3)
    (A : Finset (Fin 19)) {x y : Fin 19}
    (h : C.Adj x y) :
    Disjoint (contacts C A x) (contacts C A y) := by
  refine Finset.disjoint_left.mpr fun z hz hw => ?_
  exact C.isIndepSet_neighborSet_of_triangleFree ht z
    (contacts_mem.mp hz).2.symm
    (contacts_mem.mp hw).2.symm h.ne h

private lemma assign_groups
    (P : Fin 10 → Fin 6) (D : Fin 6 → Finset (Fin 19))
    (hc : ∀ t,
      (Finset.univ.filter fun i : Fin 10 => P i = t).card =
        (D t).card)
    (hd : ∀ t u, t ≠ u → Disjoint (D t) (D u)) :
    ∃ f : Fin 10 ↪ Fin 19, ∀ i, f i ∈ D (P i) := by
  let E (t : Fin 6) :
      {i : Fin 10 // P i = t} ≃ D t :=
    Fintype.equivOfCardEq (by
      calc
        Fintype.card {i : Fin 10 // P i = t} =
            (Finset.univ.filter
              fun i : Fin 10 => P i = t).card :=
          Fintype.card_of_subtype _ (by
            intro i
            simp)
        _ = (D t).card := hc t
        _ = Fintype.card ↥(D t) := by simp)
  let g (i : Fin 10) : Fin 19 :=
    (E (P i) ⟨i, rfl⟩).val
  have hm (i : Fin 10) : g i ∈ D (P i) :=
    (E (P i) ⟨i, rfl⟩).property
  have hg (i : Fin 10) (t : Fin 6) (hi : P i = t) :
      g i = (E t ⟨i, hi⟩).val := by
    subst t
    rfl
  refine ⟨⟨g, ?_⟩, hm⟩
  intro i j h
  have he : P i = P j := by
    by_contra hn
    exact Finset.disjoint_left.mp
      (hd _ _ hn) (hm i) (h.symm ▸ hm j)
  have hh :
      (E (P i) ⟨i, rfl⟩).val =
        (E (P i) ⟨j, he.symm⟩).val :=
    (hg i (P i) rfl).symm.trans
      (h.trans (hg j (P i) he.symm))
  have hsub :
      (⟨i, rfl⟩ : {v : Fin 10 // P v = P i}) =
        ⟨j, he.symm⟩ :=
    (E (P i)).injective (Subtype.ext hh)
  exact congrArg Subtype.val hsub

set_option maxHeartbeats 4000000 in
private lemma pair_embed
    (C : SimpleGraph (Fin 19)) (ht : C.CliqueFree 3)
    (A : Finset (Fin 19)) (hA : A.card = 8)
    (hind : ∀ a ∈ A, ∀ b ∈ A, ¬ C.Adj a b)
    (x y : Fin 19) (hx : x ∉ A) (hy : y ∉ A)
    (hxy : x ≠ y)
    (h :
      ((contacts C A x).card ≤ 3 ∧
        (contacts C A y).card ≤ 2) ∨
      (0 < (contacts C A x ∩ contacts C A y).card ∧
        (contacts C A x ∪ contacts C A y).card ≤ 4) ∨
      (0 < (contacts C A x ∩ contacts C A y).card ∧
        (contacts C A x).card ≤ 4 ∧
        (contacts C A y).card ≤ 3 ∧
        (contacts C A x ∪ contacts C A y).card ≤ 5)) :
    Embeds C := by
  let X := contacts C A x
  let Y := contacts C A y
  let s := (X ∩ Y).card
  let p := (X \ Y).card
  let q := (Y \ X).card
  let e := decide (C.Adj x y)
  have hX : X ⊆ A := Finset.filter_subset _ _
  have hY : Y ⊆ A := Finset.filter_subset _ _
  have hp : p + s = X.card :=
    Finset.card_sdiff_add_card_inter X Y
  have hq : q + s = Y.card := by
    simpa [q, s, Finset.inter_comm] using
      Finset.card_sdiff_add_card_inter Y X
  have hs : s + p + q = (X ∪ Y).card := by
    have h' := Finset.card_union_add_card_inter X Y
    change (X ∪ Y).card + s = X.card + Y.card at h'
    omega
  have hsum : s + p + q ≤ 8 := by
    rw [hs, ← hA]
    exact Finset.card_le_card (Finset.union_subset hX hY)
  have hno : 0 < s → e = false := by
    intro hh
    have hn : ¬ C.Adj x y := by
      intro hadj
      have hz : X ∩ Y = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.mp
          (contacts_disjoint C ht A hadj)
      simp [s, hz] at hh
    simp [e, hn]
  have hg :
      (0 < s ∧ e = false ∧ s + p + q ≤ 4) ∨
      (s = 0 ∧ p ≤ 3 ∧ q ≤ 2) ∨
      (0 < s ∧ e = false ∧ s+p ≤ 4 ∧
        s+q ≤ 3 ∧ s+p+q ≤ 5) := by
    change
      (X.card ≤ 3 ∧ Y.card ≤ 2) ∨
      (0 < s ∧ (X ∪ Y).card ≤ 4) ∨
      (0 < s ∧ X.card ≤ 4 ∧ Y.card ≤ 3 ∧
        (X ∪ Y).card ≤ 5) at h
    rcases h with h | h | h
    · by_cases hz : s = 0
      · exact Or.inr (Or.inl ⟨hz, by omega, by omega⟩)
      · exact Or.inl ⟨by omega, hno (by omega), by omega⟩
    · exact Or.inl ⟨h.1, hno h.1, by omega⟩
    · exact Or.inr (Or.inr
        ⟨h.1, hno h.1, by omega, by omega, by omega⟩)
  let S : Fin 9 := ⟨s, by omega⟩
  let P : Fin 9 := ⟨p, by omega⟩
  let Q : Fin 9 := ⟨q, by omega⟩
  obtain ⟨k, hk⟩ := pattern_table S P Q e hg
  let D : Fin 6 → Finset (Fin 19) :=
    ![{x},{y},X ∩ Y,X \ Y,Y \ X,A \ (X ∪ Y)]
  have hDmem (t : Fin 6) (z : Fin 19) :
      z ∈ D t ↔
      (t = 0 ∧ z = x) ∨
      (t = 1 ∧ z = y) ∨
      (t = 2 ∧ z ∈ A ∧ C.Adj x z ∧ C.Adj y z) ∨
      (t = 3 ∧ z ∈ A ∧ C.Adj x z ∧ ¬ C.Adj y z) ∨
      (t = 4 ∧ z ∈ A ∧ ¬ C.Adj x z ∧ C.Adj y z) ∨
      (t = 5 ∧ z ∈ A ∧ ¬ C.Adj x z ∧ ¬ C.Adj y z) := by
    fin_cases t <;> simp [D, X, Y, contacts] <;> tauto
  have hDdis :
      ∀ t u : Fin 6, t ≠ u → Disjoint (D t) (D u) := by
    intro t u hn
    refine Finset.disjoint_left.mpr fun z hz hw => ?_
    rw [hDmem] at hz hw
    grind
  have hDcard :
      ∀ t : Fin 6,
      (Finset.univ.filter
        fun i : Fin 10 => tag s p q i = t).card =
        (D t).card := by
    intro t
    have hh := tag_card S P Q hsum t
    change
      (Finset.univ.filter
        fun i : Fin 10 => tag s p q i = t).card =
      (![1,1,s,p,q,8-(s+p+q)] : Fin 6 → ℕ) t at hh
    rw [hh]
    fin_cases t
    · simp [D]
    · simp [D]
    · rfl
    · rfl
    · rfl
    · change 8 - (s+p+q) = (A \ (X ∪ Y)).card
      have h' := Finset.card_sdiff_add_card_eq_card
        (Finset.union_subset hX hY)
      rw [hA] at h'
      omega
  obtain ⟨f,hf⟩ := assign_groups (tag s p q) D hDcard hDdis
  have hcompat (t u : Fin 6) (a b : Fin 19)
      (ha : a ∈ D t) (hb : b ∈ D u)
      (hab : C.Adj a b) : permitted e t u := by
    rw [hDmem] at ha hb
    have hba := hab.symm
    have hloop : ∀ z : Fin 19, ¬ C.Adj z z :=
      fun _ => C.irrefl
    have hE : C.Adj x y → e = true := by simp [e]
    unfold permitted
    grind
  refine ⟨⟨fun i => f (ordering k i),
    fun i j h' => ordering_inj k i j (f.injective h')⟩, ?_⟩
  intro i j hij hbit hadj
  exact hk i j hij hbit
    (hcompat _ _ _ _ (hf _) (hf _) hadj)

private lemma matching_pack
    (C : SimpleGraph (Fin 19)) (k : ℕ)
    (U : Finset (Fin 19))
    (hU : U.card = 2*k)
    (hm : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U,
      C.Adj x y → C.Adj x z → y = z) :
    ∃ f : Fin (2*k) ↪ Fin 19, (∀ i, f i ∈ U) ∧
      (∀ i j, i.val / 2 ≠ j.val / 2 →
        ¬ C.Adj (f i) (f j)) := by
  induction k generalizing U with
  | zero =>
    refine ⟨⟨fun i => Fin.elim0 i, ?_⟩, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
  | succ k ih =>
    obtain ⟨x,hx,y,hy,hxy,hsep⟩ :
        ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧
        ∀ z ∈ U, z ≠ x → z ≠ y →
          ¬ C.Adj x z ∧ ¬ C.Adj y z := by
      by_cases h : ∃ x ∈ U, ∃ y ∈ U, C.Adj x y
      · obtain ⟨x,hx,y,hy,hxy⟩ := h
        refine ⟨x,hx,y,hy,hxy.ne,?_⟩
        intro z hz hzx hzy
        exact
          ⟨fun h => hzy (hm x hx z hz y hy h hxy),
          fun h => hzx (hm y hy z hz x hx h hxy.symm)⟩
      · obtain ⟨x,hx⟩ :=
          Finset.card_pos.mp (show 0 < U.card by omega)
        have he := Finset.card_erase_add_one hx
        obtain ⟨y,hy⟩ :=
          Finset.card_pos.mp
            (show 0 < (U.erase x).card by omega)
        have hy' := Finset.mem_erase.mp hy
        refine ⟨x,hx,y,hy'.2,hy'.1.symm,?_⟩
        intro z hz _ _
        exact ⟨fun hz' => h ⟨x,hx,z,hz,hz'⟩,
          fun hz' => h ⟨y,hy'.2,z,hz,hz'⟩⟩
    let R := (U.erase x).erase y
    have hyE : y ∈ U.erase x :=
      Finset.mem_erase.mpr ⟨hxy.symm,hy⟩
    have hRcard : R.card = 2*k := by
      have h1 := Finset.card_erase_add_one hx
      have h2 := Finset.card_erase_add_one hyE
      change ((U.erase x).erase y).card = 2*k
      omega
    have hR (z : Fin 19) (hz : z ∈ R) :
        z ∈ U ∧ z ≠ x ∧ z ≠ y := by
      have hz' := Finset.mem_erase.mp hz
      have hz'' := Finset.mem_erase.mp hz'.2
      exact ⟨hz''.2,hz''.1,hz'.1⟩
    obtain ⟨f,hf,ha⟩ := ih R hRcard
      (fun a ha b hb c hc =>
        hm a (hR a ha).1 b (hR b hb).1 c (hR c hc).1)
    let g (i : Fin (2*(k+1))) : Fin 19 :=
      if h0 : i.val = 0 then x else
      if h1 : i.val = 1 then y else
      f ⟨i.val-2, by have := i.isLt; omega⟩
    have g0 (i : Fin (2*(k+1))) (hi : i.val = 0) :
        g i = x := by
      simp only [g, dif_pos hi, if_pos hi]
    have g1 (i : Fin (2*(k+1))) (hi : i.val = 1) :
        g i = y := by
      have hn0 : i.val ≠ 0 := by omega
      simp only [g, dif_neg hn0, dif_pos hi,
        if_neg hn0, if_pos hi]
    have gt (i : Fin (2*(k+1))) (hi : 2 ≤ i.val) :
        g i = f ⟨i.val-2, by have := i.isLt; omega⟩ := by
      have hn0 : i.val ≠ 0 := by omega
      have hn1 : i.val ≠ 1 := by omega
      simp only [g, dif_neg hn0, dif_neg hn1,
        if_neg hn0, if_neg hn1]
    have gr (i : Fin (2*(k+1))) (hi : 2 ≤ i.val) :
        g i ∈ R := by
      rw [gt i hi]
      exact hf _
    have gh (i : Fin (2*(k+1))) (hi : i.val < 2) :
        g i = x ∨ g i = y := by
      have h : i.val = 0 ∨ i.val = 1 := by omega
      exact h.elim
        (fun h => Or.inl (g0 i h))
        (fun h => Or.inr (g1 i h))
    have gi : Function.Injective g := by
      intro i j h
      by_cases hi : 2 ≤ i.val <;> by_cases hj : 2 ≤ j.val
      · rw [gt i hi,gt j hj] at h
        have hh := congrArg Fin.val (f.injective h)
        change i.val - 2 = j.val - 2 at hh
        apply Fin.ext
        omega
      · have hh := hR _ (gr i hi)
        rcases gh j (by omega) with h' | h'
        · exact False.elim (hh.2.1 (h.trans h'))
        · exact False.elim (hh.2.2 (h.trans h'))
      · have hh := hR _ (gr j hj)
        rcases gh i (by omega) with h' | h'
        · exact False.elim (hh.2.1 (h.symm.trans h'))
        · exact False.elim (hh.2.2 (h.symm.trans h'))
      · apply Fin.ext
        by_contra hn
        have hh :
            (i.val = 0 ∧ j.val = 1) ∨
            (i.val = 1 ∧ j.val = 0) := by omega
        rcases hh with ⟨h0,h1⟩ | ⟨h1,h0⟩
        · exact hxy
            ((g0 i h0).symm.trans (h.trans (g1 j h1)))
        · exact hxy
            ((g0 j h0).symm.trans (h.symm.trans (g1 i h1)))
    refine ⟨⟨g,gi⟩,?_,?_⟩
    · intro i
      change g i ∈ U
      by_cases hi : 2 ≤ i.val
      · exact (hR _ (gr i hi)).1
      · rcases gh i (by omega) with h | h
        · rw [h]
          exact hx
        · rw [h]
          exact hy
    · intro i j hij h
      change C.Adj (g i) (g j) at h
      by_cases hi : 2 ≤ i.val <;> by_cases hj : 2 ≤ j.val
      · rw [gt i hi,gt j hj] at h
        apply ha _ _ ?_ h
        change (i.val-2)/2 ≠ (j.val-2)/2
        omega
      · have hr := hR _ (gr i hi)
        have hh := hsep _ hr.1 hr.2.1 hr.2.2
        rcases gh j (by omega) with h' | h'
        · exact hh.1 (h' ▸ h.symm)
        · exact hh.2 (h' ▸ h.symm)
      · have hr := hR _ (gr j hj)
        have hh := hsep _ hr.1 hr.2.1 hr.2.2
        rcases gh i (by omega) with h' | h'
        · exact hh.1 (h' ▸ h)
        · exact hh.2 (h' ▸ h)
      · omega

private def matching_order : Fin 10 → Fin 10 :=
  ![0,2,4,3,1,6,7,5,8,9]

private lemma matching_order_inj :
    ∀ i j : Fin 10,
      matching_order i = matching_order j → i = j := by decide

private lemma matching_order_ok :
    ∀ i j : Fin 10, i < j →
    (618970019714747783169716278 : ℕ).testBit
      (i.val*10+j.val) = false →
    (matching_order i).val / 2 ≠
      (matching_order j).val / 2 := by decide

set_option maxHeartbeats 4000000 in
private lemma alpha8
    (C : SimpleGraph (Fin 19)) (ht : C.CliqueFree 3)
    (A : Finset (Fin 19)) (hA : A.card = 8)
    (hind : ∀ a ∈ A, ∀ b ∈ A, ¬ C.Adj a b)
    (hno : ∀ I : Finset (Fin 19), I.card = 9 →
      ¬ C.IsIndepSet (I : Set (Fin 19))) :
    Embeds C := by
  by_contra hgoal
  let B : Finset (Fin 19) := Aᶜ
  let N := contacts C A
  let d (x : Fin 19) := (N x).card
  have hB : B.card = 11 := by
    rw [show B = Aᶜ from rfl,
      Finset.card_compl, Fintype.card_fin, hA]
  have hb (x : Fin 19) (hx : x ∈ B) : x ∉ A :=
    Finset.mem_compl.mp hx
  have hn (x : Fin 19) : N x ⊆ A :=
    Finset.filter_subset _ _
  have hbound (S : Finset (Fin 19))
      (hS : ∀ a ∈ S, ∀ b ∈ S, ¬ C.Adj a b) :
      S.card ≤ 8 := by
    by_contra hh
    obtain ⟨I,hIS,hI⟩ :=
      Finset.exists_subset_card_eq (show 9 ≤ S.card by omega)
    exact hno I hI
      (fun a ha b hb _ => hS a (hIS ha) b (hIS hb))
  have hpos (x : Fin 19) (hx : x ∈ B) : 0 < d x := by
    by_contra hh
    have hz : N x = ∅ :=
      Finset.card_eq_zero.mp (show d x = 0 by omega)
    have ha (a : Fin 19) (ha : a ∈ A) : ¬ C.Adj x a := by
      intro hadj
      have hmem : a ∈ N x := contacts_mem.mpr ⟨ha,hadj⟩
      simp [hz] at hmem
    have hc := hbound (insert x A) (by
      intro a ha' b hb' hab
      rcases Finset.mem_insert.mp ha' with hax | haA
      · rcases Finset.mem_insert.mp hb' with hbx | hbA
        · rw [hax, hbx] at hab
          exact C.irrefl hab
        · rw [hax] at hab
          exact ha b hbA hab
      · rcases Finset.mem_insert.mp hb' with hbx | hbA
        · rw [hbx] at hab
          exact ha a haA hab.symm
        · exact hind a haA b hbA hab)
    rw [Finset.card_insert_of_notMem (hb x hx), hA] at hc
    omega
  have hpair (x y : Fin 19) (hx : x ∈ B)
      (hy : y ∈ B) (hne : x ≠ y) :
      ¬ ((d x ≤ 3 ∧ d y ≤ 2) ∨
        (0 < (N x ∩ N y).card ∧
          (N x ∪ N y).card ≤ 4) ∨
        (0 < (N x ∩ N y).card ∧
          d x ≤ 4 ∧ d y ≤ 3 ∧
          (N x ∪ N y).card ≤ 5)) := by
    intro h
    exact hgoal
      (pair_embed C ht A hA hind x y
        (hb x hx) (hb y hy) hne h)
  have hcomp (x y : Fin 19)
      (hx : 4 ≤ d x) (hy : 4 ≤ d y)
      (hxy : C.Adj x y) :
      d x = 4 ∧ d y = 4 ∧
      N x ∪ N y = A ∧ Disjoint (N x) (N y) := by
    have hd : Disjoint (N x) (N y) :=
      contacts_disjoint C ht A hxy
    have hsub := Finset.union_subset (hn x) (hn y)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd,hA] at hc
    change d x + d y ≤ 8 at hc
    refine ⟨by omega,by omega,?_,hd⟩
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_union_of_disjoint hd,hA]
    change 8 ≤ d x + d y
    omega
  have hall (x : Fin 19) (hx : x ∈ B) : 4 ≤ d x := by
    by_contra hh
    let L := B.filter fun v => d v ≤ 3
    let T := B.filter fun v => 4 ≤ d v
    have hx3 : d x ≤ 3 := by omega
    have hx1 := hpos x hx
    have hTind (y : Fin 19) (hy : y ∈ T)
        (z : Fin 19) (hz : z ∈ T) : ¬ C.Adj y z := by
      intro hadj
      obtain ⟨hyB,hy4⟩ := Finset.mem_filter.mp hy
      obtain ⟨hzB,hz4⟩ := Finset.mem_filter.mp hz
      obtain ⟨hy',hz',hu,hd⟩ := hcomp y z hy4 hz4 hadj
      have hyx : y ≠ x := by
        intro h
        subst y
        omega
      have hzx : z ≠ x := by
        intro h
        subst z
        omega
      have he :
          (N y ∩ N x) ∪ (N z ∩ N x) = N x := by
        ext a
        simp only [Finset.mem_union,Finset.mem_inter]
        constructor
        · tauto
        · intro ha
          have ha' : a ∈ N y ∪ N z := hu.symm ▸ hn x ha
          exact (Finset.mem_union.mp ha').elim
            (fun h => Or.inl ⟨h,ha⟩)
            (fun h => Or.inr ⟨h,ha⟩)
      have hdis : Disjoint (N y ∩ N x) (N z ∩ N x) := by
        exact Finset.disjoint_left.mpr fun a ha hb =>
          Finset.disjoint_left.mp hd
            (Finset.mem_inter.mp ha).1
            (Finset.mem_inter.mp hb).1
      have hsum := Finset.card_union_of_disjoint hdis
      rw [he] at hsum
      change d x =
        (N y ∩ N x).card + (N z ∩ N x).card at hsum
      have hcy := Finset.card_union_add_card_inter (N y) (N x)
      have hcz := Finset.card_union_add_card_inter (N z) (N x)
      change (N y ∪ N x).card + (N y ∩ N x).card =
        d y + d x at hcy
      change (N z ∪ N x).card + (N z ∩ N x).card =
        d z + d x at hcz
      have hchoice :
          (0 < (N y ∩ N x).card ∧
            (N y ∪ N x).card ≤ 5) ∨
          (0 < (N z ∩ N x).card ∧
            (N z ∪ N x).card ≤ 5) := by omega
      rcases hchoice with h | h
      · exact hpair y x hyB hx hyx
          (Or.inr (Or.inr ⟨h.1,by omega,hx3,h.2⟩))
      · exact hpair z x hzB hx hzx
          (Or.inr (Or.inr ⟨h.1,by omega,hx3,h.2⟩))
    have hTcard := hbound T hTind
    have hTL : T ∪ L = B := by
      ext v
      simp only [T,L,Finset.mem_union,Finset.mem_filter]
      by_cases h : v ∈ B <;> simp [h] <;> omega
    have hdis : Disjoint T L := by
      refine Finset.disjoint_left.mpr fun v hv hw => ?_
      have h1 := (Finset.mem_filter.mp hv).2
      have h2 := (Finset.mem_filter.mp hw).2
      omega
    have hsum := Finset.card_union_of_disjoint hdis
    rw [hTL,hB] at hsum
    have hL : 3 ≤ L.card := by omega
    have hd3 (y : Fin 19) (hy : y ∈ L) : d y = 3 := by
      obtain ⟨z,hz,hzy⟩ :=
        Finset.exists_mem_ne (show 1 < L.card by omega) y
      obtain ⟨hyB,hy3⟩ := Finset.mem_filter.mp hy
      obtain ⟨hzB,hz3⟩ := Finset.mem_filter.mp hz
      by_contra h'
      exact hpair z y hzB hyB hzy
        (Or.inl ⟨hz3,by omega⟩)
    have hpd : (L : Set (Fin 19)).PairwiseDisjoint N := by
      intro y hy z hz hne
      change Disjoint (N y) (N z)
      by_contra h'
      have hp : 0 < (N y ∩ N z).card := by
        by_contra hh
        exact h' (Finset.disjoint_iff_inter_eq_empty.mpr
          (Finset.card_eq_zero.mp (by omega)))
      have hy3 := hd3 y hy
      have hz3 := hd3 z hz
      have hc := Finset.card_union_add_card_inter (N y) (N z)
      change (N y ∪ N z).card + (N y ∩ N z).card =
        d y + d z at hc
      exact hpair y z
        (Finset.mem_filter.mp hy).1
        (Finset.mem_filter.mp hz).1 hne
        (Or.inr (Or.inr ⟨hp,by omega,by omega,by omega⟩))
    have hsub : L.biUnion N ⊆ A := by
      intro a ha
      obtain ⟨v,_,hv⟩ := Finset.mem_biUnion.mp ha
      exact hn v hv
    have hc := Finset.card_le_card hsub
    rw [Finset.card_biUnion hpd,hA] at hc
    have hsum' : (∑ v ∈ L, (N v).card) = L.card * 3 := by
      calc
        _ = ∑ _v ∈ L, (3 : ℕ) :=
          Finset.sum_congr rfl fun v hv => hd3 v hv
        _ = _ := by simp
    omega
  have hm (x : Fin 19) (hx : x ∈ B)
      (y : Fin 19) (hy : y ∈ B)
      (z : Fin 19) (hz : z ∈ B)
      (hxy : C.Adj x y) (hxz : C.Adj x z) : y = z := by
    obtain ⟨_,hy4,hu,hd⟩ :=
      hcomp x y (hall x hx) (hall y hy) hxy
    obtain ⟨_,hz4,hu',hd'⟩ :=
      hcomp x z (hall x hx) (hall z hz) hxz
    have heq : N y = N z := by
      ext a
      have h1 : a ∈ N x ∪ N y ↔ a ∈ A := by rw [hu]
      have h2 : a ∈ N x ∪ N z ↔ a ∈ A := by rw [hu']
      simp only [Finset.mem_union] at h1 h2
      have h3 : a ∈ N x → a ∉ N y :=
        fun h h' => Finset.disjoint_left.mp hd h h'
      have h4 : a ∈ N x → a ∉ N z :=
        fun h h' => Finset.disjoint_left.mp hd' h h'
      tauto
    by_contra hne
    exact hpair y z hy hz hne (Or.inr (Or.inl (by
      rw [heq, Finset.inter_self,Finset.union_self]
      change 0 < d z ∧ d z ≤ 4
      omega)))
  obtain ⟨U,hUB,hU⟩ :=
    Finset.exists_subset_card_eq (show 10 ≤ B.card by omega)
  obtain ⟨f,_,hf⟩ := matching_pack C 5 U hU
    (fun x hx y hy z hz =>
      hm x (hUB hx) y (hUB hy) z (hUB hz))
  apply hgoal
  refine ⟨⟨fun i => f (matching_order i),
    fun i j h => matching_order_inj i j (f.injective h)⟩,?_⟩
  intro i j hij hbit
  exact hf _ _ (matching_order_ok i j hij hbit)

theorem OMA.solution :
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro C ht _ _ hno hind _
  let A : Finset (Fin 19) :=
    Finset.univ.filter fun i => i.val < 8
  have hA : A.card = 8 := by decide
  apply alpha8 C ht A hA ?_ hno
  intro a ha b hb
  exact hind a b (by simpa [A] using ha) (by simpa [A] using hb)
