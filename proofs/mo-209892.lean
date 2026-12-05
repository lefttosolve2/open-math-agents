import OMAStatements.S_mo_209892
import Mathlib

open OMA.S_mo_209892

namespace L2c

variable {n : ℕ}

theorem exists_of_ne_none {α : Type} {o : Option α} (h : o ≠ none) : ∃ x, o = some x := by
  cases o with
  | none => exact absurd rfl h
  | some z => exact ⟨z, rfl⟩

theorem eqv_le {α : Type} {R S : α → α → Prop} (h : ∀ x y, R x y → Relation.EqvGen S x y)
    {x y : α} (hxy : Relation.EqvGen R x y) : Relation.EqvGen S x y := by
  induction hxy with
  | rel x y hr => exact h x y hr
  | refl x => exact Relation.EqvGen.refl x
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

theorem get_set {α : Type} (xs : Vector α n) (i : ℕ) (x : α) (h : i < n) (j : Fin n) :
    (xs.set i x h).get j = if i = j.val then x else xs.get j := by
  show (xs.set i x h)[j.val] = if i = j.val then x else xs[j.val]
  exact Vector.getElem_set h j.isLt

theorem get_set_fin {α : Type} (xs : Vector α n) (i : Fin n) (x : α) (j : Fin n) :
    (xs.set i.val x i.isLt).get j = if i = j then x else xs.get j := by
  rw [get_set]
  by_cases h : i = j
  · rw [if_pos h, if_pos (congrArg Fin.val h)]
  · rw [if_neg h, if_neg (fun h' => h (Fin.ext h'))]

theorem get_replicate {α : Type} (a : α) (j : Fin n) : (Vector.replicate n a).get j = a := by
  show (Vector.replicate n a)[j.val] = a
  exact Vector.getElem_replicate j.isLt

theorem addEdge_get (a : Adjacency n) (p q x : Fin n) :
    (addEdge a (p, q)).get x =
      if q = x then p :: (if p = q then q :: a.get p else a.get q)
      else (if p = x then q :: a.get p else a.get x) := by
  show ((a.set p.val (q :: a.get p) p.isLt).set q.val
    (p :: (a.set p.val (q :: a.get p) p.isLt).get q) q.isLt).get x = _
  simp only [get_set_fin]

theorem addEdge_mem (a : Adjacency n) (e : Edge n) (x y : Fin n) :
    y ∈ (addEdge a e).get x ↔ y ∈ a.get x ∨ (x, y) = e ∨ (y, x) = e := by
  obtain ⟨p, q⟩ := e
  rw [addEdge_get]
  split_ifs with h2 h1 h3 <;> simp only [List.mem_cons, Prod.mk.injEq] <;> first | aesop | grind

theorem addEdge_len (a : Adjacency n) (e : Edge n) :
    ∑ x : Fin n, ((addEdge a e).get x).length = ∑ x : Fin n, (a.get x).length + 2 := by
  obtain ⟨p, q⟩ := e
  have h : ∀ x : Fin n, ((addEdge a (p, q)).get x).length =
      (a.get x).length + ((if p = x then 1 else 0) + (if q = x then 1 else 0)) := by
    intro x
    rw [addEdge_get]
    rcases eq_or_ne q x with h2 | h2 <;> rcases eq_or_ne p x with h1 | h1 <;> simp_all <;> omega
  rw [Finset.sum_congr rfl (fun x _ => h x)]
  simp [Finset.sum_add_distrib]

theorem foldl_mem (es : List (Edge n)) (a : Adjacency n) (x y : Fin n) :
    y ∈ (es.foldl addEdge a).get x ↔ y ∈ a.get x ∨ (x, y) ∈ es ∨ (y, x) ∈ es := by
  induction es generalizing a with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons, ih, addEdge_mem]
    simp only [List.mem_cons]
    tauto

theorem foldl_len (es : List (Edge n)) (a : Adjacency n) :
    ∑ x : Fin n, ((es.foldl addEdge a).get x).length =
      ∑ x : Fin n, (a.get x).length + 2 * es.length := by
  induction es generalizing a with
  | nil => simp
  | cons e es ih => rw [List.foldl_cons, ih, addEdge_len, List.length_cons]; ring

def cost (s : List (List (Fin n))) : ℕ := (s.map (fun l => l.length + 1)).sum

theorem cost_nil : cost ([] : List (List (Fin n))) = 0 := rfl

theorem cost_cons (l : List (Fin n)) (s : List (List (Fin n))) :
    cost (l :: s) = l.length + 1 + cost s := by
  simp [cost]

def pot (a : Adjacency n) (L : Labels n) : ℕ :=
  ∑ x : Fin n, if L.get x = none then 1 + (a.get x).length else 0

theorem pot_le (a : Adjacency n) (L : Labels n) :
    pot a L ≤ ∑ x : Fin n, (1 + (a.get x).length) := by
  unfold pot
  apply Finset.sum_le_sum
  intro x _
  split_ifs <;> omega

theorem pot_set (a : Adjacency n) (L : Labels n) (v r : Fin n) (hv : L.get v = none) :
    pot a (L.set v.val (some r) v.isLt) + (1 + (a.get v).length) = pot a L := by
  have h1 := Finset.add_sum_erase Finset.univ
    (fun x => if (L.set v.val (some r) v.isLt).get x = none then 1 + (a.get x).length else 0)
    (Finset.mem_univ v)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun x => if L.get x = none then 1 + (a.get x).length else 0) (Finset.mem_univ v)
  have h3 : ∑ x ∈ Finset.univ.erase v,
      (if (L.set v.val (some r) v.isLt).get x = none then 1 + (a.get x).length else 0) =
      ∑ x ∈ Finset.univ.erase v, (if L.get x = none then 1 + (a.get x).length else 0) :=
    Finset.sum_congr rfl (fun x hx => by
      rw [get_set_fin, if_neg (Finset.ne_of_mem_erase hx).symm])
  have e1 : (if (L.set v.val (some r) v.isLt).get v = none then 1 + (a.get v).length else 0)
      = 0 := by
    rw [get_set_fin, if_pos rfl]; simp
  have e2 : (if L.get v = none then 1 + (a.get v).length else 0) = 1 + (a.get v).length :=
    if_pos hv
  rw [e1, h3] at h1
  rw [e2] at h2
  unfold pot
  omega

theorem walk_zero (a : Adjacency n) (r : Fin n) (L : Labels n) (w : ℕ) :
    walk a r 0 [] L w = (L, w) := by first | rfl | simp [walk]

theorem walk_nil (a : Adjacency n) (r : Fin n) (f : ℕ) (L : Labels n) (w : ℕ) :
    walk a r (f + 1) [] L w = (L, w) := by first | rfl | simp [walk]

theorem walk_pop (a : Adjacency n) (r : Fin n) (f : ℕ) (more : List (List (Fin n)))
    (L : Labels n) (w : ℕ) :
    walk a r (f + 1) ([] :: more) L w = walk a r f more L (w + 1) := by
  first | rfl | simp [walk]

theorem walk_none (a : Adjacency n) (r : Fin n) (f : ℕ) (v : Fin n) (vs : List (Fin n))
    (more : List (List (Fin n))) (L : Labels n) (w : ℕ) (hv : L.get v = none) :
    walk a r (f + 1) ((v :: vs) :: more) L w =
      walk a r f (a.get v :: vs :: more) (L.set v.val (some r) v.isLt) (w + 1) := by
  first | (rw [walk, if_pos hv]) | simp [walk, hv]

theorem walk_some (a : Adjacency n) (r : Fin n) (f : ℕ) (v : Fin n) (vs : List (Fin n))
    (more : List (List (Fin n))) (L : Labels n) (w : ℕ) (hv : ¬ L.get v = none) :
    walk a r (f + 1) ((v :: vs) :: more) L w = walk a r f (vs :: more) L (w + 1) := by
  first | (rw [walk, if_neg hv]) | simp [walk, hv]

abbrev Conn (a : Adjacency n) : Fin n → Fin n → Prop :=
  Relation.EqvGen (fun x y => y ∈ a.get x)

theorem walk_spec (a : Adjacency n) (sym : ∀ x y, y ∈ a.get x → x ∈ a.get y) (r : Fin n) :
    ∀ (fuel : ℕ) (s : List (List (Fin n))) (L : Labels n) (w : ℕ),
      (∀ x ρ, L.get x = some ρ → Conn a x ρ) →
      (∀ x y ρ, L.get x = some ρ → y ∈ a.get x →
        L.get y = some ρ ∨ (ρ = r ∧ ∃ l ∈ s, y ∈ l)) →
      (∀ l ∈ s, ∀ y ∈ l, Conn a y r) →
      cost s + pot a L ≤ fuel →
      (∀ x ρ, (walk a r fuel s L w).1.get x = some ρ → Conn a x ρ) ∧
      (∀ x y ρ, (walk a r fuel s L w).1.get x = some ρ → y ∈ a.get x →
        (walk a r fuel s L w).1.get y = some ρ) ∧
      (∀ x ρ, L.get x = some ρ → (walk a r fuel s L w).1.get x = some ρ) ∧
      (∀ l ∈ s, ∀ y ∈ l, (walk a r fuel s L w).1.get y ≠ none) ∧
      (walk a r fuel s L w).2 + pot a (walk a r fuel s L w).1 ≤ w + cost s + pot a L := by
  intro fuel
  induction fuel with
  | zero =>
    intro s L w ha hb he hf
    have hs : s = [] := by
      rcases s with _ | ⟨l, more⟩
      · rfl
      · rw [cost_cons] at hf; omega
    subst hs
    rw [walk_zero]
    refine ⟨ha, ?_, fun _ _ h => h, ?_, ?_⟩
    · intro x y ρ hx hy
      rcases hb x y ρ hx hy with h | ⟨_, l, hl, _⟩
      · exact h
      · exact absurd hl List.not_mem_nil
    · intro l hl; exact absurd hl List.not_mem_nil
    · show w + pot a L ≤ w + cost [] + pot a L
      omega
  | succ f ih =>
    intro s L w ha hb he hf
    rcases s with _ | ⟨l, more⟩
    · rw [walk_nil]
      refine ⟨ha, ?_, fun _ _ h => h, ?_, ?_⟩
      · intro x y ρ hx hy
        rcases hb x y ρ hx hy with h | ⟨_, l, hl, _⟩
        · exact h
        · exact absurd hl List.not_mem_nil
      · intro l hl; exact absurd hl List.not_mem_nil
      · show w + pot a L ≤ w + cost [] + pot a L
        omega
    · rcases l with _ | ⟨v, vs⟩
      · rw [walk_pop]
        have hf' : cost more + pot a L ≤ f := by
          simp only [cost_cons, List.length_nil] at hf; omega
        obtain ⟨A, B, C, D, E⟩ := ih more L (w + 1) ha
          (fun x y ρ hx hy => by
            rcases hb x y ρ hx hy with h | ⟨h1, l, hl, hyl⟩
            · exact Or.inl h
            · rcases List.mem_cons.mp hl with h2 | h2
              · rw [h2] at hyl; exact absurd hyl List.not_mem_nil
              · exact Or.inr ⟨h1, l, h2, hyl⟩)
          (fun l hl => he l (List.mem_cons_of_mem _ hl)) hf'
        refine ⟨A, B, C, ?_, ?_⟩
        · intro l hl y hy
          rcases List.mem_cons.mp hl with h2 | h2
          · rw [h2] at hy; exact absurd hy List.not_mem_nil
          · exact D l h2 y hy
        · simp only [cost_cons, List.length_nil]; omega
      · by_cases hv : L.get v = none
        · rw [walk_none a r f v vs more L w hv]
          have g2 : ∀ x, (L.set v.val (some r) v.isLt).get x =
              if v = x then some r else L.get x := fun x => get_set_fin L v (some r) x
          have hcv : Conn a v r := he (v :: vs) (by simp) v (by simp)
          have hp := pot_set a L v r hv
          have hf2 : cost (a.get v :: vs :: more) + pot a (L.set v.val (some r) v.isLt) ≤ f := by
            simp only [cost_cons, List.length_cons] at hf ⊢; omega
          obtain ⟨A, B, C, D, E⟩ := ih (a.get v :: vs :: more)
            (L.set v.val (some r) v.isLt) (w + 1)
            (fun x ρ hx => by
              rw [g2] at hx
              by_cases h : v = x
              · rw [if_pos h] at hx
                rw [← h, ← Option.some.inj hx]; exact hcv
              · rw [if_neg h] at hx; exact ha x ρ hx)
            (fun x y ρ hx hy => by
              rw [g2] at hx
              by_cases h : v = x
              · rw [if_pos h] at hx
                rw [← h] at hy
                exact Or.inr ⟨(Option.some.inj hx).symm, a.get v, by simp, hy⟩
              · rw [if_neg h] at hx
                rcases hb x y ρ hx hy with h1 | ⟨h1, l, hl, hyl⟩
                · left
                  have hvy : v ≠ y := by
                    intro h'; rw [← h', hv] at h1; exact absurd h1 (by simp)
                  rw [g2, if_neg hvy]; exact h1
                · rcases List.mem_cons.mp hl with h2 | h2
                  · rw [h2] at hyl
                    rcases List.mem_cons.mp hyl with h3 | h3
                    · left; rw [g2, if_pos h3.symm, h1]
                    · exact Or.inr ⟨h1, vs, by simp, h3⟩
                  · exact Or.inr ⟨h1, l, by simp [h2], hyl⟩)
            (fun l hl y hy => by
              rcases List.mem_cons.mp hl with h2 | h2
              · rw [h2] at hy
                exact Relation.EqvGen.trans _ _ _
                  (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hy)) hcv
              · rcases List.mem_cons.mp h2 with h3 | h3
                · rw [h3] at hy
                  exact he (v :: vs) (by simp) y (List.mem_cons_of_mem _ hy)
                · exact he l (List.mem_cons_of_mem _ h3) y hy)
            hf2
          refine ⟨A, B, ?_, ?_, ?_⟩
          · intro x ρ hx
            apply C
            have hvx : v ≠ x := by
              intro h'; rw [← h', hv] at hx; exact absurd hx (by simp)
            rw [g2, if_neg hvx]; exact hx
          · intro l hl y hy
            rcases List.mem_cons.mp hl with h2 | h2
            · rw [h2] at hy
              rcases List.mem_cons.mp hy with h3 | h3
              · rw [h3, C v r (by rw [g2, if_pos rfl])]; exact Option.some_ne_none r
              · exact D vs (by simp) y h3
            · exact D l (by simp [h2]) y hy
          · simp only [cost_cons, List.length_cons] at E ⊢; omega
        · rw [walk_some a r f v vs more L w hv]
          obtain ⟨ρ', hρ'⟩ := exists_of_ne_none hv
          have hf2 : cost (vs :: more) + pot a L ≤ f := by
            simp only [cost_cons, List.length_cons] at hf ⊢; omega
          obtain ⟨A, B, C, D, E⟩ := ih (vs :: more) L (w + 1) ha
            (fun x y ρ hx hy => by
              rcases hb x y ρ hx hy with h1 | ⟨h1, l, hl, hyl⟩
              · exact Or.inl h1
              · rcases List.mem_cons.mp hl with h2 | h2
                · rw [h2] at hyl
                  rcases List.mem_cons.mp hyl with h3 | h3
                  · left
                    rw [h3] at hy ⊢
                    rcases hb v x ρ' hρ' (sym x v hy) with h4 | ⟨h4, _⟩
                    · rw [hx] at h4; rw [hρ']; exact h4.symm
                    · rw [hρ', h4, h1]
                  · exact Or.inr ⟨h1, vs, by simp, h3⟩
                · exact Or.inr ⟨h1, l, by simp [h2], hyl⟩)
            (fun l hl y hy => by
              rcases List.mem_cons.mp hl with h2 | h2
              · rw [h2] at hy; exact he (v :: vs) (by simp) y (List.mem_cons_of_mem _ hy)
              · exact he l (List.mem_cons_of_mem _ h2) y hy)
            hf2
          refine ⟨A, B, C, ?_, ?_⟩
          · intro l hl y hy
            rcases List.mem_cons.mp hl with h2 | h2
            · rw [h2] at hy
              rcases List.mem_cons.mp hy with h3 | h3
              · rw [h3, C v ρ' hρ']; exact Option.some_ne_none ρ'
              · exact D vs (by simp) y h3
            · exact D l (by simp [h2]) y hy
          · simp only [cost_cons, List.length_cons] at E ⊢; omega

def stepF (a : Adjacency n) : Labels n × ℕ → Fin n → Labels n × ℕ :=
  fun state v => walk a v (5 * n + 2) [[v]] state.1 state.2

theorem fold_spec (a : Adjacency n) (sym : ∀ x y, y ∈ a.get x → x ∈ a.get y)
    (hP : ∑ x : Fin n, (1 + (a.get x).length) ≤ 5 * n) :
    ∀ (l : List (Fin n)) (L : Labels n) (w Bd : ℕ),
      (∀ x ρ, L.get x = some ρ → Conn a x ρ) →
      (∀ x y ρ, L.get x = some ρ → y ∈ a.get x → L.get y = some ρ) →
      w + pot a L ≤ Bd →
      (∀ x ρ, (l.foldl (stepF a) (L, w)).1.get x = some ρ → Conn a x ρ) ∧
      (∀ x y ρ, (l.foldl (stepF a) (L, w)).1.get x = some ρ → y ∈ a.get x →
        (l.foldl (stepF a) (L, w)).1.get y = some ρ) ∧
      (∀ x ρ, L.get x = some ρ → (l.foldl (stepF a) (L, w)).1.get x = some ρ) ∧
      (∀ v ∈ l, (l.foldl (stepF a) (L, w)).1.get v ≠ none) ∧
      (l.foldl (stepF a) (L, w)).2 + pot a (l.foldl (stepF a) (L, w)).1 ≤ Bd + 2 * l.length := by
  intro l
  induction l with
  | nil =>
    intro L w Bd ha hc hw
    exact ⟨ha, hc, fun _ _ h => h, fun v hv => absurd hv List.not_mem_nil, by simpa using hw⟩
  | cons v l ih =>
    intro L w Bd ha hc hw
    have hfold : List.foldl (stepF a) (L, w) (v :: l) = List.foldl (stepF a)
        ((walk a v (5 * n + 2) [[v]] L w).1, (walk a v (5 * n + 2) [[v]] L w).2) l := rfl
    rw [hfold]
    have hpl : pot a L ≤ 5 * n := le_trans (pot_le a L) hP
    obtain ⟨A, B', C, D, E⟩ := walk_spec a sym v (5 * n + 2) [[v]] L w ha
      (fun x y ρ hx hy => Or.inl (hc x y ρ hx hy))
      (fun l' hl y hy => by
        rw [List.mem_singleton] at hl; rw [hl, List.mem_singleton] at hy; rw [hy]
        exact Relation.EqvGen.refl _)
      (by simp only [cost_cons, cost_nil, List.length_cons, List.length_nil]; omega)
    obtain ⟨A2, B2, C2, D2, E2⟩ := ih (walk a v (5 * n + 2) [[v]] L w).1
      (walk a v (5 * n + 2) [[v]] L w).2 (Bd + 2) A B' (by
        simp only [cost_cons, cost_nil, List.length_cons, List.length_nil] at E; omega)
    refine ⟨A2, B2, fun x ρ hx => C2 x ρ (C x ρ hx), ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with h | h
      · have h1 := D [v] (by simp) v (by simp)
        obtain ⟨ρ, hρ⟩ := exists_of_ne_none h1
        rw [h, C2 v ρ hρ]; exact Option.some_ne_none ρ
      · exact D2 u h
    · rw [List.length_cons]; omega

abbrev EE (L : Labels n) (batch : List (Edge n)) : Fin n → Fin n → Prop :=
  Relation.EqvGen (fun x y => (L.get x).getD x = y ∨ (x, y) ∈ batch)

theorem labelBatch_aux (L0 : Labels n) (batch : List (Edge n)) (a : Adjacency n)
    (ha : a = buildAdj (batchEdges L0 batch)) (hb : batch.length ≤ n) :
    (∀ u, ∃ r, (labelBatch L0 batch).1.get u = some r ∧ EE L0 batch u r) ∧
    (∀ x y, EE L0 batch x y →
      (labelBatch L0 batch).1.get x = (labelBatch L0 batch).1.get y) ∧
    (labelBatch L0 batch).2 ≤ 5 * n + 2 * batch.length := by
  have hmemBE : ∀ x y, (x, y) ∈ batchEdges L0 batch ↔
      ((L0.get x).getD x = y ∨ (x, y) ∈ batch) := by
    intro x y
    unfold batchEdges
    rw [List.mem_append, List.mem_map]
    constructor
    · rintro (⟨v, _, hv⟩ | h)
      · left
        have h1 := (Prod.mk.inj hv).1
        have h2 := (Prod.mk.inj hv).2
        rw [← h1]; exact h2
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl ⟨x, List.mem_finRange x, by rw [h]⟩
      · exact Or.inr h
  have hmem : ∀ x y, y ∈ a.get x ↔
      ((x, y) ∈ batchEdges L0 batch ∨ (y, x) ∈ batchEdges L0 batch) := by
    intro x y
    rw [ha]
    unfold buildAdj
    rw [foldl_mem, get_replicate]
    simp
  have hlen : ∑ x : Fin n, (1 + (a.get x).length) = n + 2 * (n + batch.length) := by
    rw [ha]
    unfold buildAdj
    rw [Finset.sum_add_distrib, foldl_len]
    simp [get_replicate, batchEdges, List.length_finRange]
  have sym : ∀ x y, y ∈ a.get x → x ∈ a.get y :=
    fun x y h => (hmem y x).mpr ((hmem x y).mp h).symm
  have hConn : ∀ x y, Conn a x y ↔ EE L0 batch x y := by
    intro x y
    constructor
    · intro h
      refine eqv_le (fun x y hxy => ?_) h
      rcases (hmem x y).mp hxy with h1 | h1
      · exact Relation.EqvGen.rel _ _ ((hmemBE x y).mp h1)
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ((hmemBE y x).mp h1))
    · intro h
      exact eqv_le (fun x y hxy =>
        Relation.EqvGen.rel _ _ ((hmem x y).mpr (Or.inl ((hmemBE x y).mpr hxy)))) h
  have hlb : labelBatch L0 batch =
      (List.finRange n).foldl (stepF a) (Vector.replicate n none, 0) := by
    rw [ha]; rfl
  have hpot0 : 0 + pot a (Vector.replicate n none) ≤ n + 2 * (n + batch.length) := by
    have := pot_le a (Vector.replicate n none)
    rw [hlen] at this
    omega
  obtain ⟨A, B, C, D, Ew⟩ := fold_spec a sym (by rw [hlen]; omega) (List.finRange n)
    (Vector.replicate n none) 0 (n + 2 * (n + batch.length))
    (fun x ρ hx => by rw [get_replicate] at hx; exact absurd hx (by simp))
    (fun x y ρ hx hy => by rw [get_replicate] at hx; exact absurd hx (by simp))
    hpot0
  rw [hlb]
  refine ⟨?_, ?_, ?_⟩
  · intro u
    obtain ⟨r, hr⟩ := exists_of_ne_none (D u (List.mem_finRange u))
    exact ⟨r, hr, (hConn u r).mp (A u r hr)⟩
  · intro x y hxy
    have hlift : ∀ x y, Conn a x y →
        ((List.finRange n).foldl (stepF a) (Vector.replicate n none, 0)).1.get x =
        ((List.finRange n).foldl (stepF a) (Vector.replicate n none, 0)).1.get y := by
      intro x y h
      induction h with
      | rel x y h =>
        obtain ⟨ρ, hρ⟩ := exists_of_ne_none (D x (List.mem_finRange x))
        rw [hρ, B x y ρ hρ h]
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
    exact hlift x y ((hConn x y).mpr hxy)
  · rw [List.length_finRange] at Ew; omega

theorem flush_star (s : State n) (hb : s.batch.length ≤ n) :
    ∀ u v, EE (flush s).labels (flush s).batch u v ↔ EE s.labels s.batch u v := by
  obtain ⟨F1, F2, _⟩ := labelBatch_aux s.labels s.batch _ rfl hb
  intro u v
  show EE (labelBatch s.labels s.batch).1 [] u v ↔ _
  constructor
  · intro h
    refine eqv_le (fun x y hxy => ?_) h
    rcases hxy with h1 | h1
    · obtain ⟨r, hr, hE⟩ := F1 x
      rw [hr] at h1
      simp at h1
      rw [← h1]; exact hE
    · exact absurd h1 List.not_mem_nil
  · intro h
    have h1 := F2 u v h
    obtain ⟨r, hr, _⟩ := F1 u
    have hu : ((labelBatch s.labels s.batch).1.get u).getD u = r ∨
        (u, r) ∈ ([] : List (Edge n)) := Or.inl (by simp [hr])
    have hv : ((labelBatch s.labels s.batch).1.get v).getD v = r ∨
        (v, r) ∈ ([] : List (Edge n)) := Or.inl (by simp [← h1, hr])
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hu)
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hv))

theorem flush_work (s : State n) (hb : s.batch.length ≤ n) :
    (flush s).work ≤ s.work + 3 * n + s.count + (5 * n + 2 * s.batch.length) := by
  obtain ⟨_, _, F3⟩ := labelBatch_aux s.labels s.batch _ rfl hb
  show s.work + 3 * n + s.count + (labelBatch s.labels s.batch).2 ≤ _
  omega

def SInv (st : State n) (R : Fin n → Fin n → Prop) (c : ℕ) : Prop :=
  st.batch.length = st.count ∧ st.count ≤ n - 1 ∧
  (∀ u v, EE st.labels st.batch u v ↔ Relation.EqvGen R u v) ∧ st.work + 11 * st.count ≤ c

theorem readEdge_inv (st : State n) (R : Fin n → Fin n → Prop) (c : ℕ) (e : Edge n)
    (h : SInv st R c) : SInv (readEdge st e) (fun x y => R x y ∨ (x, y) = e) (c + 12) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hn : 0 < n := e.1.pos
  have hsem : ∀ u v, EE st.labels (e :: st.batch) u v ↔
      Relation.EqvGen (fun x y => R x y ∨ (x, y) = e) u v := by
    intro u v
    have hmono : ∀ x y, Relation.EqvGen R x y →
        Relation.EqvGen (fun x y => R x y ∨ (x, y) = e) x y :=
      fun x y h => eqv_le (fun x y hr => Relation.EqvGen.rel _ _ (Or.inl hr)) h
    constructor
    · intro h
      refine eqv_le (fun x y hxy => ?_) h
      rcases hxy with h5 | h5
      · exact hmono x y ((h3 x y).mp (Relation.EqvGen.rel _ _ (Or.inl h5)))
      · rcases List.mem_cons.mp h5 with h6 | h6
        · exact Relation.EqvGen.rel _ _ (Or.inr h6)
        · exact hmono x y ((h3 x y).mp (Relation.EqvGen.rel _ _ (Or.inr h6)))
    · intro h
      refine eqv_le (fun x y hxy => ?_) h
      rcases hxy with h5 | h5
      · exact eqv_le (fun x y hr => Relation.EqvGen.rel _ _
          (hr.imp id (List.mem_cons_of_mem _))) ((h3 x y).mpr (Relation.EqvGen.rel _ _ h5))
      · exact Relation.EqvGen.rel _ _ (Or.inr (by simp [h5]))
  have hre : readEdge st e = if st.count + 1 = n
      then flush ⟨st.labels, e :: st.batch, st.count + 1, st.work + 1⟩
      else ⟨st.labels, e :: st.batch, st.count + 1, st.work + 1⟩ := rfl
  rw [hre]
  have hl : (e :: st.batch).length = st.count + 1 := by rw [List.length_cons, h1]
  by_cases hcn : st.count + 1 = n
  · rw [if_pos hcn]
    have hbl : (e :: st.batch).length ≤ n := by omega
    refine ⟨rfl, Nat.zero_le _, ?_, ?_⟩
    · intro u v
      exact (flush_star ⟨st.labels, e :: st.batch, st.count + 1, st.work + 1⟩ hbl u v).trans
        (hsem u v)
    · have hw : (flush ⟨st.labels, e :: st.batch, st.count + 1, st.work + 1⟩).work ≤
          (st.work + 1) + 3 * n + (st.count + 1) + (5 * n + 2 * (e :: st.batch).length) :=
        flush_work ⟨st.labels, e :: st.batch, st.count + 1, st.work + 1⟩ hbl
      show (flush ⟨st.labels, e :: st.batch, st.count + 1, st.work + 1⟩).work + 11 * 0 ≤ c + 12
      omega
  · rw [if_neg hcn]
    exact ⟨hl, by show st.count + 1 ≤ n - 1; omega, hsem,
      by show st.work + 1 + 11 * (st.count + 1) ≤ c + 12; omega⟩

theorem inner_inv (u : Fin n) : ∀ (l : List (Fin n)) (st : State n)
    (R : Fin n → Fin n → Prop) (c : ℕ), SInv st R c →
    SInv (l.foldl (fun state v => readEdge state (u, v)) st)
      (fun x y => R x y ∨ (x = u ∧ y ∈ l)) (c + 12 * l.length) := by
  intro l
  induction l with
  | nil =>
    intro st R c h
    have hR : (fun x y : Fin n => R x y ∨ (x = u ∧ y ∈ ([] : List (Fin n)))) = R := by
      funext x y; simp
    rw [hR]
    simpa using h
  | cons v l ih =>
    intro st R c h
    have h2 := ih _ _ _ (readEdge_inv st R c (u, v) h)
    have hR : (fun x y : Fin n => R x y ∨ (x = u ∧ y ∈ v :: l)) =
        (fun x y : Fin n => (R x y ∨ (x, y) = (u, v)) ∨ (x = u ∧ y ∈ l)) := by
      funext x y
      apply propext
      simp only [List.mem_cons, Prod.mk.injEq]
      tauto
    have hc : c + 12 * (v :: l).length = c + 12 + 12 * l.length := by
      rw [List.length_cons]; omega
    rw [List.foldl_cons, hR, hc]
    exact h2

theorem outer_inv (rows : Rows n) : ∀ (us : List (Fin n)) (st : State n)
    (R : Fin n → Fin n → Prop) (c : ℕ), SInv st R c →
    SInv (us.foldl (fun (state : State n) u =>
        (rows u).foldl (fun state v => readEdge state (u, v))
          { state with work := state.work + 1 }) st)
      (fun x y => R x y ∨ (x ∈ us ∧ y ∈ rows x))
      (c + (us.map (fun u => 1 + 12 * (rows u).length)).sum) := by
  intro us
  induction us with
  | nil =>
    intro st R c h
    have hR : (fun x y : Fin n => R x y ∨ (x ∈ ([] : List (Fin n)) ∧ y ∈ rows x)) = R := by
      funext x y; simp
    rw [hR]
    simpa using h
  | cons u us ih =>
    intro st R c h
    obtain ⟨a1, a2, a3, a4⟩ := h
    have h0 : SInv ({ st with work := st.work + 1 } : State n) R (c + 1) :=
      ⟨a1, a2, a3, by show st.work + 1 + 11 * st.count ≤ c + 1; omega⟩
    have h1 := inner_inv u (rows u) _ _ _ h0
    have h2 := ih _ _ _ h1
    have hR : (fun x y : Fin n => R x y ∨ (x ∈ u :: us ∧ y ∈ rows x)) =
        (fun x y : Fin n => (R x y ∨ (x = u ∧ y ∈ rows u)) ∨ (x ∈ us ∧ y ∈ rows x)) := by
      funext x y
      apply propext
      simp only [List.mem_cons]
      constructor
      · rintro (h | ⟨h5 | h5, h6⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨h5, h5 ▸ h6⟩)
        · exact Or.inr ⟨h5, h6⟩
      · rintro ((h | ⟨h5, h6⟩) | ⟨h5, h6⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inl h5, h5 ▸ h6⟩
        · exact Or.inr ⟨Or.inr h5, h6⟩
    have hc : c + ((u :: us).map (fun u => 1 + 12 * (rows u).length)).sum =
        c + 1 + 12 * (rows u).length + (us.map (fun u => 1 + 12 * (rows u).length)).sum := by
      rw [List.map_cons, List.sum_cons]; omega
    rw [List.foldl_cons, hR, hc]
    exact h2

theorem sum_map (rows : Rows n) (l : List (Fin n)) :
    (l.map (fun u => 1 + 12 * (rows u).length)).sum =
      l.length + 12 * (l.map (fun v => (rows v).length)).sum := by
  induction l with
  | nil => simp
  | cons u l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

theorem rtg_symm (rows : Rows n) {x y : Fin n} (h : Relation.ReflTransGen (Adj rows) x y) :
    Relation.ReflTransGen (Adj rows) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    rcases hbc with h | h
    · exact Relation.ReflTransGen.head (Or.inr h) ih
    · exact Relation.ReflTransGen.head (Or.inl h) ih

theorem adj_iff (rows : Rows n) (u v : Fin n) :
    Relation.EqvGen (fun x y => False ∨ (x ∈ List.finRange n ∧ y ∈ rows x)) u v ↔
      Relation.ReflTransGen (Adj rows) u v := by
  constructor
  · intro h
    induction h with
    | rel x y h =>
      rcases h with h | ⟨_, h⟩
      · exact h.elim
      · exact Relation.ReflTransGen.single (Or.inl h)
    | refl x => exact Relation.ReflTransGen.refl
    | symm x y _ ih => exact rtg_symm rows ih
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  · intro h
    induction h with
    | refl => exact Relation.EqvGen.refl _
    | tail _ hbc ih =>
      refine Relation.EqvGen.trans _ _ _ ih ?_
      rcases hbc with h | h
      · exact Relation.EqvGen.rel _ _ (Or.inr ⟨List.mem_finRange _, h⟩)
      · exact Relation.EqvGen.symm _ _
          (Relation.EqvGen.rel _ _ (Or.inr ⟨List.mem_finRange _, h⟩))

theorem answer_iff (L : Labels n) :
    answer L = true ↔ (0 < n ∧ ∀ u v : Fin n, L.get u = L.get v) := by
  cases n with
  | zero => simp [answer]
  | succ k =>
    have key : answer L = true ↔ ∀ v : Fin (k + 1), L.get v = L.get 0 := by
      simp [answer]
    rw [key]
    exact ⟨fun h => ⟨Nat.succ_pos k, fun u v => (h u).trans (h v).symm⟩, fun h v => h.2 v 0⟩

theorem final (rows : Rows n) (st : State n) (c : ℕ)
    (h : SInv st (fun x y => False ∨ (x ∈ List.finRange n ∧ y ∈ rows x)) c)
    (hc : c = n + 12 * edgeCount rows) :
    (answer (flush st).labels = true ↔ WeaklyConnected rows) ∧
    (flush st).work + n ≤ 20 * (n + edgeCount rows + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hbl : st.batch.length ≤ n := by omega
  obtain ⟨F1, F2, _⟩ := labelBatch_aux st.labels st.batch _ rfl hbl
  have hw := flush_work st hbl
  refine ⟨?_, by omega⟩
  rw [answer_iff]
  unfold WeaklyConnected
  refine and_congr_right (fun _ => forall_congr' (fun u => forall_congr' (fun v => ?_)))
  have hfirst : (labelBatch st.labels st.batch).1.get u = (labelBatch st.labels st.batch).1.get v
      ↔ EE st.labels st.batch u v := by
    constructor
    · intro heq
      obtain ⟨r, hr, hE⟩ := F1 u
      obtain ⟨r', hr', hE'⟩ := F1 v
      rw [hr, hr'] at heq
      have hrr : r = r' := Option.some.inj heq
      rw [← hrr] at hE'
      exact Relation.EqvGen.trans _ _ _ hE (Relation.EqvGen.symm _ _ hE')
    · exact F2 u v
  exact hfirst.trans ((h3 u v).trans (adj_iff rows u v))

end L2c

theorem OMA.solution : type_of% @OMA.S_mo_209892.main := by
  intro n rows
  have hI0 : L2c.SInv (⟨Vector.replicate n none, [], 0, 0⟩ : State n) (fun _ _ => False) 0 := by
    refine ⟨rfl, Nat.zero_le _, ?_, by simp⟩
    intro u v
    constructor
    · intro h
      refine L2c.eqv_le (fun x y hxy => ?_) h
      rcases hxy with h1 | h1
      · have h2 : x = y := by simpa [L2c.get_replicate] using h1
        rw [h2]; exact Relation.EqvGen.refl _
      · exact absurd h1 List.not_mem_nil
    · intro h
      exact L2c.eqv_le (fun x y hxy => hxy.elim) h
  have hI := L2c.outer_inv rows (List.finRange n) _ _ _ hI0
  have hf := L2c.final rows _ _ hI (by
    rw [L2c.sum_map, List.length_finRange, Nat.zero_add]; rfl)
  exact ⟨hf.1, hf.2, by unfold workingWords; omega⟩
