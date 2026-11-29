import OMAStatements.S_arxiv_2210_14762

-- Disproof of Petyuk's conjecture (arXiv:2210.14762): S(4, 3) is 3-colorable, and every finite
-- 3-colorable simple graph is word-representable, so S(4, 3) is word-representable.
-- Upstream: statements/arxiv-2210.14762.lean (declaration OMA.S_arxiv_2210_14762.main)
-- Credit: @rterzini

namespace OMA.Disproof_arxiv_2210_14762

open OMA.S_arxiv_2210_14762

section GeneralThreeColorable

variable {V : Type*} [DecidableEq V]

private def filt (w : List V) (x y : V) : List V :=
  w.filter (fun z => z = x ∨ z = y)

private lemma filt_append (w₁ w₂ : List V) (x y : V) :
    filt (w₁ ++ w₂) x y = filt w₁ x y ++ filt w₂ x y :=
  List.filter_append w₁ w₂

private lemma filt_comm (w : List V) (x y : V) :
    filt w x y = filt w y x := by
  unfold filt
  apply List.filter_congr
  intro z _
  simp [or_comm]

private lemma filt_reverse (w : List V) (x y : V) :
    filt w.reverse x y = (filt w x y).reverse :=
  List.filter_reverse

private lemma alternate_symm {w : List V} {x y : V} (h : Alternate w x y) :
    Alternate w y x := by
  intro i hi
  have hcomm : filt w y x = filt w x y := filt_comm w y x
  change i + 1 < (filt w y x).length at hi
  change (filt w y x).getD i y ≠ (filt w y x).getD (i + 1) y
  have hi' : i + 1 < (filt w x y).length := by rwa [← hcomm]
  have h1 : (filt w y x).getD i y = (filt w x y).getD i x := by
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    simp only [hcomm]
  have h2 : (filt w y x).getD (i + 1) y = (filt w x y).getD (i + 1) x := by
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi']
    simp only [hcomm]
  rw [h1, h2]
  exact h i hi'

private inductive IsXYRep (x y : V) : List V → Prop
  | nil : IsXYRep x y []
  | step {l : List V} : IsXYRep x y l → IsXYRep x y (x :: y :: l)

omit [DecidableEq V] in
private lemma isXYRep_append {x y : V} {l₁ l₂ : List V}
    (h₁ : IsXYRep x y l₁) (h₂ : IsXYRep x y l₂) : IsXYRep x y (l₁ ++ l₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | step _ ih => exact IsXYRep.step ih

private lemma isXYRep_flatten {x y : V} {bs : List (List V)}
    (hbs : ∀ b ∈ bs, IsXYRep x y (filt b x y)) :
    IsXYRep x y (filt bs.flatten x y) := by
  induction bs with
  | nil => exact IsXYRep.nil
  | cons b t ih =>
    simp only [List.flatten_cons, filt_append]
    exact isXYRep_append (hbs b (List.mem_cons_self ..))
      (ih (fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb')))

omit [DecidableEq V] in
private lemma isXYRep_getD_zero {x y : V} {l : List V}
    (h : IsXYRep x y l) (hl : 0 < l.length) : l.getD 0 x = x := by
  cases h with
  | nil => simp at hl
  | step _ => rfl

private lemma alternate_of_isXYRep {w : List V} {x y : V} (hxy : x ≠ y)
    (hrep : IsXYRep x y (filt w x y)) : Alternate w x y := by
  change ∀ i : ℕ, i + 1 < (filt w x y).length →
    (filt w x y).getD i x ≠ (filt w x y).getD (i + 1) x
  generalize hl : filt w x y = l at hrep ⊢
  clear hl
  induction hrep with
  | nil =>
    intro i hi
    simp at hi
  | @step t ht ih =>
    intro i hi
    match i with
    | 0 => exact hxy
    | 1 =>
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      have htpos : 0 < t.length := by simp at hi; omega
      rw [isXYRep_getD_zero ht htpos]
      exact hxy.symm
    | j + 2 =>
      simp only [List.getD_cons_succ]
      exact ih j (by simp at hi; omega)

private lemma not_alternate_of_adj_eq {w : List V} {x y a : V} {p q : List V}
    (heq : filt w x y = p ++ [a, a] ++ q) : ¬ Alternate w x y := by
  intro halt
  have hlen : p.length + 1 < (filt w x y).length := by
    rw [heq]
    simp
  have hneq := halt p.length hlen
  change (filt w x y).getD p.length x ≠ (filt w x y).getD (p.length + 1) x at hneq
  rw [heq] at hneq
  have h1 : (p ++ [a, a] ++ q).getD p.length x = a := by
    rw [List.append_assoc, List.getD_eq_getElem _ _ (by simp),
      List.getElem_append_right (le_refl p.length)]
    simp
  have h2 : (p ++ [a, a] ++ q).getD (p.length + 1) x = a := by
    rw [List.append_assoc, List.getD_eq_getElem _ _ (by simp),
      List.getElem_append_right (by omega)]
    simp
  exact hneq (h1.trans h2.symm)

private lemma not_alternate_of_mem_flatten {bs : List (List V)} {b : List V}
    {x y a : V} {p q : List V}
    (hb : b ∈ bs) (heq : filt b x y = p ++ [a, a] ++ q) :
    ¬ Alternate bs.flatten x y := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hb
  have hflt : filt (pre ++ b :: post).flatten x y =
      (filt pre.flatten x y ++ p) ++ [a, a] ++ (q ++ filt post.flatten x y) := by
    simp only [List.flatten_append, List.flatten_cons, filt_append, heq, List.append_assoc]
  exact not_alternate_of_adj_eq hflt

private lemma filt_eq_nil_of_not_mem {L : List V} {x y : V}
    (hx : x ∉ L) (hy : y ∉ L) : filt L x y = [] := by
  unfold filt
  rw [List.filter_eq_nil_iff]
  intro z hz
  simp only [decide_eq_true_eq, not_or]
  exact ⟨fun h => hx (h ▸ hz), fun h => hy (h ▸ hz)⟩

private lemma filt_eq_singleton_left {L : List V} {x y : V}
    (hnd : L.Nodup) (hx : x ∈ L) (hy : y ∉ L) : filt L x y = [x] := by
  induction L with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have hya : y ≠ a := fun h => hy (h ▸ List.mem_cons_self ..)
    have hyt : y ∉ t := fun h => hy (List.mem_cons_of_mem _ h)
    by_cases hax : a = x
    · subst hax
      change (a :: t).filter (fun z => z = a ∨ z = y) = [a]
      simp only [List.filter_cons, true_or, decide_true, ↓reduceIte]
      change a :: filt t a y = [a]
      rw [filt_eq_nil_of_not_mem hnd.1 hyt]
    · have hxt : x ∈ t := by
        rcases List.mem_cons.mp hx with rfl | h
        · exact absurd rfl hax
        · exact h
      change (a :: t).filter (fun z => z = x ∨ z = y) = [x]
      have hne : ¬ (a = x ∨ a = y) := by
        rintro (rfl | rfl)
        · exact hax rfl
        · exact hya rfl
      simp only [List.filter_cons, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2 hxt hyt

private lemma filt_eq_singleton_right {L : List V} {x y : V}
    (hnd : L.Nodup) (hx : x ∉ L) (hy : y ∈ L) : filt L x y = [y] := by
  rw [filt_comm]
  exact filt_eq_singleton_left hnd hy hx

private lemma filt_eq_pair_of_mem_both {L : List V} {x y : V}
    (hnd : L.Nodup) (hx : x ∈ L) (hy : y ∈ L) (hxy : x ≠ y) :
    filt L x y = [x, y] ∨ filt L x y = [y, x] := by
  induction L with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    by_cases hax : a = x
    · subst hax
      have hyt : y ∈ t := by
        rcases List.mem_cons.mp hy with rfl | h
        · exact absurd rfl hxy
        · exact h
      left
      change (a :: t).filter (fun z => z = a ∨ z = y) = [a, y]
      simp only [List.filter_cons, true_or, decide_true, ↓reduceIte]
      change a :: filt t a y = [a, y]
      rw [filt_eq_singleton_right hnd.2 hnd.1 hyt]
    · by_cases hay : a = y
      · subst hay
        have hxt : x ∈ t := by
          rcases List.mem_cons.mp hx with rfl | h
          · exact absurd rfl hax
          · exact h
        right
        change (a :: t).filter (fun z => z = x ∨ z = a) = [a, x]
        simp only [List.filter_cons, or_true, decide_true, ↓reduceIte]
        change a :: filt t x a = [a, x]
        rw [filt_eq_singleton_left hnd.2 hxt hnd.1]
      · have hxt : x ∈ t := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
        have hyt : y ∈ t := (List.mem_cons.mp hy).resolve_left (Ne.symm hay)
        have hne : ¬ (a = x ∨ a = y) := by
          rintro (rfl | rfl)
          · exact hax rfl
          · exact hay rfl
        have hstep : filt (a :: t) x y = filt t x y := by
          change (a :: t).filter (fun z => z = x ∨ z = y) = filt t x y
          simp only [List.filter_cons, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
          rfl
        rw [hstep]
        exact ih hnd.2 hxt hyt

private lemma mem_erase_iff_of_nodup {L : List V} (hnd : L.Nodup) (u z : V) :
    z ∈ L.erase u ↔ z ∈ L ∧ z ≠ u := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    by_cases hau : a = u
    · subst hau
      simp only [List.erase_cons_head, List.mem_cons]
      constructor
      · intro hz
        exact ⟨Or.inr hz, fun h => hnd.1 (h ▸ hz)⟩
      · rintro ⟨rfl | hz, hne⟩
        · exact absurd rfl hne
        · exact hz
    · have hbeq : (a == u) = false := beq_false_of_ne hau
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih hnd.2]
      constructor
      · rintro (rfl | ⟨hz, hne⟩)
        · exact ⟨Or.inl rfl, hau⟩
        · exact ⟨Or.inr hz, hne⟩
      · rintro ⟨rfl | hz, hne⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hz, hne⟩

private lemma fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a <;> simp

private lemma fin3_lt_cases {a b : Fin 3} (h : a < b) :
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) := by
  fin_cases a <;> fin_cases b <;> simp_all

private lemma wordRepresentable_of_threeColoring [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Fin 3) (hc : ∀ u v, G.Adj u v → c u ≠ c v) :
    WordRepresentable G := by
  let allV : List V := (Finset.univ : Finset V).toList
  have hall_nd : allV.Nodup := Finset.nodup_toList _
  have hall_mem : ∀ v : V, v ∈ allV := fun v => Finset.mem_toList.mpr (Finset.mem_univ v)
  let C : Fin 3 → List V := fun k => allV.filter (fun v => c v = k)
  have hC_nd : ∀ k, (C k).Nodup := fun k => hall_nd.filter _
  have hC_mem : ∀ k v, v ∈ C k ↔ c v = k := by
    intro k v
    simp [C, hall_mem]
  let B_fwd : List V := C 0 ++ C 1 ++ C 2
  let B_rev : List V := (C 0).reverse ++ (C 1).reverse ++ (C 2).reverse
  let B_same : List V := B_fwd ++ B_rev
  let B_01 (u v : V) : List V := B_fwd ++ (C 0).erase u ++ [v, u] ++ (C 1).erase v ++ C 2
  let B_12 (u v : V) : List V := B_fwd ++ C 0 ++ (C 1).erase u ++ [v, u] ++ (C 2).erase v
  let B_02 (u v : V) : List V :=
    C 0 ++ C 1 ++ (C 2).erase v ++ [u, v] ++ (C 0).erase u ++ C 1 ++ C 2
  let bs01 : List (List V) :=
    (C 0).flatMap fun u => (C 1).flatMap fun v => if G.Adj u v then [] else [B_01 u v]
  let bs12 : List (List V) :=
    (C 1).flatMap fun u => (C 2).flatMap fun v => if G.Adj u v then [] else [B_12 u v]
  let bs02 : List (List V) :=
    (C 0).flatMap fun u => (C 2).flatMap fun v => if G.Adj u v then [] else [B_02 u v]
  let blocks : List (List V) := [B_same] ++ bs01 ++ bs12 ++ bs02
  let w : List V := blocks.flatten
  have hfilt_C_self : ∀ k x y, c x = k → c y ≠ k → filt (C k) x y = [x] := by
    intro k x y hx hy
    exact filt_eq_singleton_left (hC_nd k) ((hC_mem k x).mpr hx) (fun h => hy ((hC_mem k y).mp h))
  have hfilt_C_other : ∀ k x y, c x ≠ k → c y = k → filt (C k) x y = [y] := by
    intro k x y hx hy
    exact filt_eq_singleton_right (hC_nd k) (fun h => hx ((hC_mem k x).mp h)) ((hC_mem k y).mpr hy)
  have hfilt_C_none : ∀ k x y, c x ≠ k → c y ≠ k → filt (C k) x y = [] := by
    intro k x y hx hy
    exact filt_eq_nil_of_not_mem (fun h => hx ((hC_mem k x).mp h)) (fun h => hy ((hC_mem k y).mp h))
  have hfilt_erase_none : ∀ k u x y, c x ≠ k → c y ≠ k → filt ((C k).erase u) x y = [] := by
    intro k u x y hx hy
    apply filt_eq_nil_of_not_mem
    · intro h; exact hx ((hC_mem k x).mp ((mem_erase_iff_of_nodup (hC_nd k) u x).mp h).1)
    · intro h; exact hy ((hC_mem k y).mp ((mem_erase_iff_of_nodup (hC_nd k) u y).mp h).1)
  have hfilt_erase_left : ∀ k u x y, c x = k → c y ≠ k →
      filt ((C k).erase u) x y = if x = u then [] else [x] := by
    intro k u x y hx hy
    split_ifs with hxu
    · subst hxu
      apply filt_eq_nil_of_not_mem
      · intro h; exact ((mem_erase_iff_of_nodup (hC_nd k) x x).mp h).2 rfl
      · intro h; exact hy ((hC_mem k y).mp ((mem_erase_iff_of_nodup (hC_nd k) x y).mp h).1)
    · apply filt_eq_singleton_left ((hC_nd k).erase u)
      · exact (mem_erase_iff_of_nodup (hC_nd k) u x).mpr ⟨(hC_mem k x).mpr hx, hxu⟩
      · intro h; exact hy ((hC_mem k y).mp ((mem_erase_iff_of_nodup (hC_nd k) u y).mp h).1)
  have hfilt_erase_right : ∀ k u x y, c x ≠ k → c y = k →
      filt ((C k).erase u) x y = if y = u then [] else [y] := by
    intro k u x y hx hy
    rw [filt_comm]
    exact hfilt_erase_left k u y x hy hx
  have hfilt_Bfwd : ∀ x y, c x < c y → filt B_fwd x y = [x, y] := by
    intro x y hlt
    simp only [B_fwd, filt_append]
    rcases fin3_lt_cases hlt with ⟨hcx, hcy⟩ | ⟨hcx, hcy⟩ | ⟨hcx, hcy⟩
    · rw [hfilt_C_self 0 x y hcx (by simp [hcy]), hfilt_C_other 1 x y (by simp [hcx]) hcy,
        hfilt_C_none 2 x y (by simp [hcx]) (by simp [hcy])]
      rfl
    · rw [hfilt_C_self 0 x y hcx (by simp [hcy]), hfilt_C_none 1 x y (by simp [hcx]) (by simp [hcy]),
        hfilt_C_other 2 x y (by simp [hcx]) hcy]
      rfl
    · rw [hfilt_C_none 0 x y (by simp [hcx]) (by simp [hcy]), hfilt_C_self 1 x y hcx (by simp [hcy]),
        hfilt_C_other 2 x y (by simp [hcx]) hcy]
      rfl
  have hfilt_Brev : ∀ x y, c x < c y → filt B_rev x y = [x, y] := by
    intro x y hlt
    simp only [B_rev, filt_append, filt_reverse]
    rcases fin3_lt_cases hlt with ⟨hcx, hcy⟩ | ⟨hcx, hcy⟩ | ⟨hcx, hcy⟩
    · rw [hfilt_C_self 0 x y hcx (by simp [hcy]), hfilt_C_other 1 x y (by simp [hcx]) hcy,
        hfilt_C_none 2 x y (by simp [hcx]) (by simp [hcy])]
      rfl
    · rw [hfilt_C_self 0 x y hcx (by simp [hcy]), hfilt_C_none 1 x y (by simp [hcx]) (by simp [hcy]),
        hfilt_C_other 2 x y (by simp [hcx]) hcy]
      rfl
    · rw [hfilt_C_none 0 x y (by simp [hcx]) (by simp [hcy]), hfilt_C_self 1 x y hcx (by simp [hcy]),
        hfilt_C_other 2 x y (by simp [hcx]) hcy]
      rfl
  have hfilt_Bsame : ∀ x y, c x < c y → filt B_same x y = [x, y, x, y] := by
    intro x y hlt
    simp only [B_same, filt_append, hfilt_Bfwd x y hlt, hfilt_Brev x y hlt]
    rfl
  have hfilt_pair_2 : ∀ (a b x y : V),
      filt [a, b] x y =
        (if a = x ∨ a = y then [a] else []) ++ (if b = x ∨ b = y then [b] else []) := by
    intro a b x y
    change ([a, b].filter (fun z => z = x ∨ z = y)) = _
    simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
    split_ifs <;> rfl
  have hfilt_B01 : ∀ u v x y, c u = 0 → c v = 1 → c x < c y → (x ≠ u ∨ y ≠ v) →
      filt (B_01 u v) x y = [x, y, x, y] := by
    intro u v x y hu hv hlt hne
    simp only [B_01, filt_append, hfilt_Bfwd x y hlt]
    rcases fin3_lt_cases hlt with ⟨hcx, hcy⟩ | ⟨hcx, hcy⟩ | ⟨hcx, hcy⟩
    · -- (0, 1)
      rw [hfilt_erase_left 0 u x y hcx (by simp [hcy]),
        hfilt_erase_right 1 v x y (by simp [hcx]) hcy,
        hfilt_C_none 2 x y (by simp [hcx]) (by simp [hcy]),
        hfilt_pair_2 v u x y]
      have hxv : v ≠ x := fun h => by rw [h, hcx] at hv; simp at hv
      have hyu : u ≠ y := fun h => by rw [h, hcy] at hu; simp at hu
      by_cases hxu : x = u <;> by_cases hyv : y = v
      · exfalso; rcases hne with h | h <;> contradiction
      · subst hxu; simp [hxv, hyu, hyv, Ne.symm hyv]
      · subst hyv; simp [hxv, hyu, hxu, Ne.symm hxu]
      · simp [hxv, hyu, hxu, hyv, Ne.symm hxu, Ne.symm hyv]
    · -- (0, 2)
      rw [hfilt_erase_left 0 u x y hcx (by simp [hcy]),
        hfilt_erase_none 1 v x y (by simp [hcx]) (by simp [hcy]),
        hfilt_C_other 2 x y (by simp [hcx]) hcy,
        hfilt_pair_2 v u x y]
      have hxv : v ≠ x := fun h => by rw [h, hcx] at hv; simp at hv
      have hyv : v ≠ y := fun h => by rw [h, hcy] at hv; simp at hv
      have hyu : u ≠ y := fun h => by rw [h, hcy] at hu; simp at hu
      by_cases hxu : x = u
      · subst hxu; simp [hxv, hyv, hyu]
      · simp [hxv, hyv, hyu, hxu, Ne.symm hxu]
    · -- (1, 2)
      rw [hfilt_erase_none 0 u x y (by simp [hcx]) (by simp [hcy]),
        hfilt_erase_left 1 v x y hcx (by simp [hcy]),
        hfilt_C_other 2 x y (by simp [hcx]) hcy,
        hfilt_pair_2 v u x y]
      have hxu : u ≠ x := fun h => by rw [h, hcx] at hu; simp at hu
      have hyu : u ≠ y := fun h => by rw [h, hcy] at hu; simp at hu
      have hyv : v ≠ y := fun h => by rw [h, hcy] at hv; simp at hv
      by_cases hxv : x = v
      · subst hxv; simp [hxu, hyu, hyv]
      · simp [hxu, hyu, hyv, hxv, Ne.symm hxv]
  have hfilt_B12 : ∀ u v x y, c u = 1 → c v = 2 → c x < c y → (x ≠ u ∨ y ≠ v) →
      filt (B_12 u v) x y = [x, y, x, y] := by
    intro u v x y hu hv hlt hne
    simp only [B_12, filt_append, hfilt_Bfwd x y hlt]
    rcases fin3_lt_cases hlt with ⟨hcx, hcy⟩ | ⟨hcx, hcy⟩ | ⟨hcx, hcy⟩
    · -- (0, 1)
      rw [hfilt_C_self 0 x y hcx (by simp [hcy]),
        hfilt_erase_right 1 u x y (by simp [hcx]) hcy,
        hfilt_erase_none 2 v x y (by simp [hcx]) (by simp [hcy]),
        hfilt_pair_2 v u x y]
      have hxv : v ≠ x := fun h => by rw [h, hcx] at hv; simp at hv
      have hyv : v ≠ y := fun h => by rw [h, hcy] at hv; simp at hv
      have hxu : u ≠ x := fun h => by rw [h, hcx] at hu; simp at hu
      by_cases hyu : y = u
      · subst hyu; simp [hxv, hyv, hxu]
      · simp [hxv, hyv, hxu, hyu, Ne.symm hyu]
    · -- (0, 2)
      rw [hfilt_C_self 0 x y hcx (by simp [hcy]),
        hfilt_erase_none 1 u x y (by simp [hcx]) (by simp [hcy]),
        hfilt_erase_right 2 v x y (by simp [hcx]) hcy,
        hfilt_pair_2 v u x y]
      have hxv : v ≠ x := fun h => by rw [h, hcx] at hv; simp at hv
      have hxu : u ≠ x := fun h => by rw [h, hcx] at hu; simp at hu
      have hyu : u ≠ y := fun h => by rw [h, hcy] at hu; simp at hu
      by_cases hyv : y = v
      · subst hyv; simp [hxv, hxu, hyu]
      · simp [hxv, hxu, hyu, hyv, Ne.symm hyv]
    · -- (1, 2)
      rw [hfilt_C_none 0 x y (by simp [hcx]) (by simp [hcy]),
        hfilt_erase_left 1 u x y hcx (by simp [hcy]),
        hfilt_erase_right 2 v x y (by simp [hcx]) hcy,
        hfilt_pair_2 v u x y]
      have hxv : v ≠ x := fun h => by rw [h, hcx] at hv; simp at hv
      have hyu : u ≠ y := fun h => by rw [h, hcy] at hu; simp at hu
      by_cases hxu : x = u <;> by_cases hyv : y = v
      · exfalso; rcases hne with h | h <;> contradiction
      · subst hxu; simp [hxv, hyu, hyv, Ne.symm hyv]
      · subst hyv; simp [hxv, hyu, hxu, Ne.symm hxu]
      · simp [hxv, hyu, hxu, hyv, Ne.symm hxu, Ne.symm hyv]
  have hfilt_B02 : ∀ u v x y, c u = 0 → c v = 2 → c x < c y → (x ≠ u ∨ y ≠ v) →
      filt (B_02 u v) x y = [x, y, x, y] := by
    intro u v x y hu hv hlt hne
    simp only [B_02, filt_append]
    rcases fin3_lt_cases hlt with ⟨hcx, hcy⟩ | ⟨hcx, hcy⟩ | ⟨hcx, hcy⟩
    · -- (0, 1)
      rw [hfilt_C_self 0 x y hcx (by simp [hcy]),
        hfilt_C_other 1 x y (by simp [hcx]) hcy,
        hfilt_erase_none 2 v x y (by simp [hcx]) (by simp [hcy]),
        hfilt_erase_left 0 u x y hcx (by simp [hcy]),
        hfilt_C_none 2 x y (by simp [hcx]) (by simp [hcy]),
        hfilt_pair_2 u v x y]
      have hyu : u ≠ y := fun h => by rw [h, hcy] at hu; simp at hu
      have hxv : v ≠ x := fun h => by rw [h, hcx] at hv; simp at hv
      have hyv : v ≠ y := fun h => by rw [h, hcy] at hv; simp at hv
      by_cases hxu : x = u
      · subst hxu; simp [hyu, hxv, hyv]
      · simp [hyu, hxv, hyv, hxu, Ne.symm hxu]
    · -- (0, 2)
      rw [hfilt_C_self 0 x y hcx (by simp [hcy]),
        hfilt_C_none 1 x y (by simp [hcx]) (by simp [hcy]),
        hfilt_erase_right 2 v x y (by simp [hcx]) hcy,
        hfilt_erase_left 0 u x y hcx (by simp [hcy]),
        hfilt_C_other 2 x y (by simp [hcx]) hcy,
        hfilt_pair_2 u v x y]
      have hyu : u ≠ y := fun h => by rw [h, hcy] at hu; simp at hu
      have hxv : v ≠ x := fun h => by rw [h, hcx] at hv; simp at hv
      by_cases hxu : x = u <;> by_cases hyv : y = v
      · exfalso; rcases hne with h | h <;> contradiction
      · subst hxu; simp [hyu, hxv, hyv, Ne.symm hyv]
      · subst hyv; simp [hyu, hxv, hxu, Ne.symm hxu]
      · simp [hyu, hxv, hxu, hyv, Ne.symm hxu, Ne.symm hyv]
    · -- (1, 2)
      rw [hfilt_C_none 0 x y (by simp [hcx]) (by simp [hcy]),
        hfilt_C_self 1 x y hcx (by simp [hcy]),
        hfilt_erase_right 2 v x y (by simp [hcx]) hcy,
        hfilt_erase_none 0 u x y (by simp [hcx]) (by simp [hcy]),
        hfilt_C_other 2 x y (by simp [hcx]) hcy,
        hfilt_pair_2 u v x y]
      have hxu : u ≠ x := fun h => by rw [h, hcx] at hu; simp at hu
      have hyu : u ≠ y := fun h => by rw [h, hcy] at hu; simp at hu
      have hxv : v ≠ x := fun h => by rw [h, hcx] at hv; simp at hv
      by_cases hyv : y = v
      · subst hyv; simp [hxu, hyu, hxv]
      · simp [hxu, hyu, hxv, hyv, Ne.symm hyv]
  refine ⟨w, ?_, ?_⟩
  · -- Every vertex occurs in w
    intro v
    have hmem_same : B_same ∈ blocks := by simp [blocks]
    have hv_fwd : v ∈ B_fwd := by
      simp only [B_fwd, List.mem_append, hC_mem]
      rcases fin3_cases (c v) with hcv | hcv | hcv <;> simp [hcv]
    have hv_same : v ∈ B_same := List.mem_append_left _ hv_fwd
    exact List.mem_flatten.mpr ⟨B_same, hmem_same, hv_same⟩
  · intro x y hxy
    constructor
    · -- G.Adj x y → Alternate w x y
      intro hadj
      have hne_c : c x ≠ c y := hc x y hadj
      suffices hlt_case : ∀ a b, G.Adj a b → c a < c b → Alternate w a b by
        rcases lt_or_gt_of_ne hne_c with hlt | hgt
        · exact hlt_case x y hadj hlt
        · exact alternate_symm (hlt_case y x hadj.symm hgt)
      intro a b hab hlt
      have hab_ne : a ≠ b := hab.ne
      apply alternate_of_isXYRep hab_ne
      apply isXYRep_flatten
      intro blk hblk
      have hrep4 : IsXYRep a b [a, b, a, b] := IsXYRep.step (IsXYRep.step IsXYRep.nil)
      simp only [blocks, List.mem_append, List.mem_singleton] at hblk
      rcases hblk with ((rfl | h01) | h12) | h02
      · rw [hfilt_Bsame a b hlt]; exact hrep4
      · simp only [bs01, List.mem_flatMap] at h01
        rcases h01 with ⟨u, hu, v, hv, hmem⟩
        split_ifs at hmem with huv
        · simp at hmem
        · simp only [List.mem_singleton] at hmem
          subst hmem
          have hne : a ≠ u ∨ b ≠ v := by
            by_contra h
            push Not at h
            exact huv (h.1 ▸ h.2 ▸ hab)
          rw [hfilt_B01 u v a b ((hC_mem 0 u).mp hu) ((hC_mem 1 v).mp hv) hlt hne]
          exact hrep4
      · simp only [bs12, List.mem_flatMap] at h12
        rcases h12 with ⟨u, hu, v, hv, hmem⟩
        split_ifs at hmem with huv
        · simp at hmem
        · simp only [List.mem_singleton] at hmem
          subst hmem
          have hne : a ≠ u ∨ b ≠ v := by
            by_contra h
            push Not at h
            exact huv (h.1 ▸ h.2 ▸ hab)
          rw [hfilt_B12 u v a b ((hC_mem 1 u).mp hu) ((hC_mem 2 v).mp hv) hlt hne]
          exact hrep4
      · simp only [bs02, List.mem_flatMap] at h02
        rcases h02 with ⟨u, hu, v, hv, hmem⟩
        split_ifs at hmem with huv
        · simp at hmem
        · simp only [List.mem_singleton] at hmem
          subst hmem
          have hne : a ≠ u ∨ b ≠ v := by
            by_contra h
            push Not at h
            exact huv (h.1 ▸ h.2 ▸ hab)
          rw [hfilt_B02 u v a b ((hC_mem 0 u).mp hu) ((hC_mem 2 v).mp hv) hlt hne]
          exact hrep4
    · -- Alternate w x y → G.Adj x y (contrapositive)
      intro halt
      by_contra hnadj
      by_cases heqc : c x = c y
      · -- Same color: broken in B_same
        have hmem_same : B_same ∈ blocks := by simp [blocks]
        have hpair : filt (C (c x)) x y = [x, y] ∨ filt (C (c x)) x y = [y, x] :=
          filt_eq_pair_of_mem_both (hC_nd (c x)) ((hC_mem _ x).mpr rfl)
            ((hC_mem _ y).mpr heqc.symm) hxy
        have hfb : filt B_fwd x y = filt (C (c x)) x y := by
          simp only [B_fwd, filt_append]
          rcases fin3_cases (c x) with hcx | hcx | hcx
          · rw [hcx, hfilt_C_none 1 x y (by simp [hcx]) (by simp [← heqc, hcx]),
              hfilt_C_none 2 x y (by simp [hcx]) (by simp [← heqc, hcx])]
            simp
          · rw [hcx, hfilt_C_none 0 x y (by simp [hcx]) (by simp [← heqc, hcx]),
              hfilt_C_none 2 x y (by simp [hcx]) (by simp [← heqc, hcx])]
            simp
          · rw [hcx, hfilt_C_none 0 x y (by simp [hcx]) (by simp [← heqc, hcx]),
              hfilt_C_none 1 x y (by simp [hcx]) (by simp [← heqc, hcx])]
            simp
        have hrb : filt B_rev x y = (filt (C (c x)) x y).reverse := by
          simp only [B_rev, filt_append, filt_reverse]
          rcases fin3_cases (c x) with hcx | hcx | hcx
          · rw [hcx, hfilt_C_none 1 x y (by simp [hcx]) (by simp [← heqc, hcx]),
              hfilt_C_none 2 x y (by simp [hcx]) (by simp [← heqc, hcx])]
            simp
          · rw [hcx, hfilt_C_none 0 x y (by simp [hcx]) (by simp [← heqc, hcx]),
              hfilt_C_none 2 x y (by simp [hcx]) (by simp [← heqc, hcx])]
            simp
          · rw [hcx, hfilt_C_none 0 x y (by simp [hcx]) (by simp [← heqc, hcx]),
              hfilt_C_none 1 x y (by simp [hcx]) (by simp [← heqc, hcx])]
            simp
        have hsb : filt B_same x y = filt (C (c x)) x y ++ (filt (C (c x)) x y).reverse := by
          simp only [B_same, filt_append, hfb, hrb]
        rcases hpair with hp | hp
        · rw [hp] at hsb
          exact not_alternate_of_mem_flatten hmem_same (p := [x]) (q := [x]) (a := y) (by simpa using hsb) halt
        · rw [hp] at hsb
          exact not_alternate_of_mem_flatten hmem_same (p := [y]) (q := [y]) (a := x) (by simpa using hsb) halt
      · -- Different colors: WLOG c x < c y
        suffices hlt_contra : ∀ a b, a ≠ b → ¬ G.Adj a b → c a < c b → ¬ Alternate w a b by
          rcases lt_or_gt_of_ne heqc with hlt | hgt
          · exact hlt_contra x y hxy hnadj hlt halt
          · exact hlt_contra y x hxy.symm (fun h => hnadj h.symm) hgt (alternate_symm halt)
        intro a b hab hn hlt ha
        rcases fin3_lt_cases hlt with ⟨hca, hcb⟩ | ⟨hca, hcb⟩ | ⟨hca, hcb⟩
        · -- (0, 1)
          have hmem : B_01 a b ∈ blocks := by
            have : B_01 a b ∈ bs01 := by
              simp only [bs01, List.mem_flatMap]
              exact ⟨a, (hC_mem 0 a).mpr hca, b, (hC_mem 1 b).mpr hcb, by simp [hn]⟩
            simp [blocks, this]
          have hflt : filt (B_01 a b) a b = [a] ++ [b, b] ++ [a] := by
            simp only [B_01, filt_append, hfilt_Bfwd a b hlt]
            rw [hfilt_erase_left 0 a a b hca (by simp [hcb]),
              hfilt_erase_right 1 b a b (by simp [hca]) hcb,
              hfilt_C_none 2 a b (by simp [hca]) (by simp [hcb]),
              hfilt_pair_2 b a a b]
            simp
          exact not_alternate_of_mem_flatten hmem hflt ha
        · -- (0, 2)
          have hmem : B_02 a b ∈ blocks := by
            have : B_02 a b ∈ bs02 := by
              simp only [bs02, List.mem_flatMap]
              exact ⟨a, (hC_mem 0 a).mpr hca, b, (hC_mem 2 b).mpr hcb, by simp [hn]⟩
            simp [blocks, this]
          have hflt : filt (B_02 a b) a b = [] ++ [a, a] ++ [b, b] := by
            simp only [B_02, filt_append]
            rw [hfilt_C_self 0 a b hca (by simp [hcb]),
              hfilt_C_none 1 a b (by simp [hca]) (by simp [hcb]),
              hfilt_erase_right 2 b a b (by simp [hca]) hcb,
              hfilt_erase_left 0 a a b hca (by simp [hcb]),
              hfilt_C_other 2 a b (by simp [hca]) hcb,
              hfilt_pair_2 a b a b]
            simp
          exact not_alternate_of_mem_flatten hmem hflt ha
        · -- (1, 2)
          have hmem : B_12 a b ∈ blocks := by
            have : B_12 a b ∈ bs12 := by
              simp only [bs12, List.mem_flatMap]
              exact ⟨a, (hC_mem 1 a).mpr hca, b, (hC_mem 2 b).mpr hcb, by simp [hn]⟩
            simp [blocks, this]
          have hflt : filt (B_12 a b) a b = [a] ++ [b, b] ++ [a] := by
            simp only [B_12, filt_append, hfilt_Bfwd a b hlt]
            rw [hfilt_C_none 0 a b (by simp [hca]) (by simp [hcb]),
              hfilt_erase_left 1 a a b hca (by simp [hcb]),
              hfilt_erase_right 2 b a b (by simp [hca]) hcb,
              hfilt_pair_2 b a a b]
            simp
          exact not_alternate_of_mem_flatten hmem hflt ha

end GeneralThreeColorable

section CounterexampleS43

private def colTable : List (Fin 3) :=
  [2, 0, 0, 1, 1, 1, 1, 1, 1,
   0, 0, 0, 2, 0, 0, 0, 0, 2,
   2, 0, 0, 2, 2, 0, 0, 0, 0,
   1, 2, 2, 1, 1, 1, 1, 1, 1,
   0, 0, 0, 2, 1, 2, 1, 1, 1,
   2, 2, 2, 2, 2, 2, 0, 0, 0,
   1, 0, 0, 1, 1, 1, 1, 1, 1,
   0, 0, 0, 1, 0, 0, 1, 1, 1,
   2, 2, 2, 2, 2, 2, 1, 1, 2]

private def code43 (v : Fin 4 → Fin 3) : ℕ :=
  27 * (v 0).val + 9 * (v 1).val + 3 * (v 2).val + (v 3).val

private def color43 (v : Fin 4 → Fin 3) : Fin 3 :=
  colTable.getD (code43 v) 0

private lemma colTable_ok :
    ∀ a b c d e : Fin 3,
      ¬ (a = b ∧ b = c ∧ c = d ∧ d = e) →
      colTable.getD (27 * a.val + 9 * b.val + 3 * c.val + d.val) 0 ≠
      colTable.getD (27 * b.val + 9 * c.val + 3 * d.val + e.val) 0 := by
  decide

private lemma color43_of_shift {u v : Fin 4 → Fin 3}
    (hne : u ≠ v) (hs : Shift 4 3 u v) : color43 u ≠ color43 v := by
  have h1 : u 1 = v 0 := hs 0 1 rfl
  have h2 : u 2 = v 1 := hs 1 2 rfl
  have h3 : u 3 = v 2 := hs 2 3 rfl
  have hnotall : ¬ (u 0 = u 1 ∧ u 1 = u 2 ∧ u 2 = u 3 ∧ u 3 = v 3) := by
    rintro ⟨e0, e1, e2, e3⟩
    apply hne
    funext i
    fin_cases i
    · exact e0.trans h1
    · exact e1.trans h2
    · exact e2.trans h3
    · exact e3
  have hok := colTable_ok (u 0) (u 1) (u 2) (u 3) (v 3) hnotall
  unfold color43 code43
  rw [← h1, ← h2, ← h3]
  exact hok

private lemma color43_proper : ∀ u v : Fin 4 → Fin 3, (S 4 3).Adj u v → color43 u ≠ color43 v := by
  intro u v hadj
  rcases hadj with ⟨hne, hs | hs⟩
  · exact color43_of_shift hne hs
  · exact (color43_of_shift (Ne.symm hne) hs).symm

private lemma S43_wordRepresentable : WordRepresentable (S 4 3) := by
  classical
  exact wordRepresentable_of_threeColoring (S 4 3) color43 color43_proper

end CounterexampleS43

end OMA.Disproof_arxiv_2210_14762

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2210_14762.main) := by
  intro h
  exact h 4 3 (by decide) (by decide) OMA.Disproof_arxiv_2210_14762.S43_wordRepresentable
