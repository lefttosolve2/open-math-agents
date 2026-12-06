import OMAStatements.S_mo_209892

namespace OMA.S_mo_209892

theorem vget_set {α : Type*} {n : ℕ} (v : Vector α n) (i j : Fin n) (x : α) :
    (v.set i x i.isLt).get j = if i = j then x else v.get j := by
  rw [Vector.get_eq_getElem, Vector.get_eq_getElem, Vector.getElem_set]
  simp [Fin.ext_iff]

theorem vget_rep {α : Type*} {n : ℕ} (x : α) (j : Fin n) :
    (Vector.replicate n x).get j = x := by
  rw [Vector.get_eq_getElem, Vector.getElem_replicate]

def ER {n : ℕ} (E : List (Edge n)) (x y : Vertex n) : Prop := (x, y) ∈ E ∨ (y, x) ∈ E

theorem mem_addEdge {n : ℕ} (a : Adjacency n) (e : Edge n) (x y : Vertex n) :
    y ∈ (addEdge a e).get x ↔ y ∈ a.get x ∨ (x = e.1 ∧ y = e.2) ∨ (x = e.2 ∧ y = e.1) := by
  unfold addEdge
  simp only [vget_set]
  by_cases h2 : e.2 = x <;> by_cases h1 : e.1 = x <;> simp [h1, h2] <;> subst_vars <;> tauto

theorem len_addEdge {n : ℕ} (a : Adjacency n) (e : Edge n) (x : Vertex n) :
    ((addEdge a e).get x).length = (a.get x).length + (if e.1 = x then 1 else 0)
      + (if e.2 = x then 1 else 0) := by
  unfold addEdge
  simp only [vget_set]
  by_cases h2 : e.2 = x <;> by_cases h1 : e.1 = x <;> simp [h1, h2]

theorem mem_foldl_addEdge {n : ℕ} (E : List (Edge n)) : ∀ (a : Adjacency n) (x y : Vertex n),
    y ∈ (E.foldl addEdge a).get x ↔ y ∈ a.get x ∨ ER E x y := by
  induction E with
  | nil => intro a x y; simp [ER]
  | cons e E ih =>
    intro a x y
    rw [List.foldl_cons, ih, mem_addEdge]
    unfold ER
    rcases e with ⟨e1, e2⟩
    simp only [List.mem_cons, Prod.mk.injEq]
    tauto

theorem mem_buildAdj {n : ℕ} (E : List (Edge n)) (x y : Vertex n) :
    y ∈ (buildAdj E).get x ↔ ER E x y := by
  unfold buildAdj
  rw [mem_foldl_addEdge, vget_rep]
  simp

theorem sum_foldl_addEdge {n : ℕ} (E : List (Edge n)) : ∀ (a : Adjacency n),
    ∑ x, ((E.foldl addEdge a).get x).length = ∑ x, (a.get x).length + 2 * E.length := by
  induction E with
  | nil => intro a; simp
  | cons e E ih =>
    intro a
    rw [List.foldl_cons, ih]
    simp only [len_addEdge, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, List.length_cons]
    ring

theorem sum_buildAdj {n : ℕ} (E : List (Edge n)) :
    ∑ x, ((buildAdj E).get x).length = 2 * E.length := by
  unfold buildAdj
  rw [sum_foldl_addEdge]
  simp

def U {n : ℕ} (a : Adjacency n) (L : Labels n) : ℕ :=
  ∑ x, if L.get x = none then (a.get x).length + 1 else 0

def SP {n : ℕ} (S : List (List (Vertex n))) : ℕ := (S.map fun l => l.length + 1).sum

theorem U_set {n : ℕ} (a : Adjacency n) (L : Labels n) (v r : Vertex n) (hv : L.get v = none) :
    U a (L.set v (some r) v.isLt) + ((a.get v).length + 1) = U a L := by
  unfold U
  have : ∀ x, (if L.get x = none then (a.get x).length + 1 else 0) =
      (if (L.set v (some r) v.isLt).get x = none then (a.get x).length + 1 else 0) +
      (if v = x then (a.get v).length + 1 else 0) := by
    intro x
    rw [vget_set]
    by_cases h : v = x
    · subst h; simp [hv]
    · simp [h]
  rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

theorem U_le {n : ℕ} (a : Adjacency n) (L : Labels n) :
    U a L ≤ ∑ x, ((a.get x).length + 1) := by
  unfold U
  apply Finset.sum_le_sum
  intro x _
  split_ifs <;> omega

theorem U_none {n : ℕ} (a : Adjacency n) :
    U a (Vector.replicate n none) = ∑ x, ((a.get x).length + 1) := by
  unfold U
  simp

def Conn {n : ℕ} (a : Adjacency n) : Vertex n → Vertex n → Prop :=
  Relation.ReflTransGen (fun x y => y ∈ a.get x)

def WInv {n : ℕ} (a : Adjacency n) (r : Vertex n) (L0 L : Labels n)
    (S : List (List (Vertex n))) : Prop :=
  (∀ x s, L0.get x = some s → L.get x = some s) ∧
  (∀ x s, L0.get x = none → L.get x = some s →
      s = r ∧ ∀ y ∈ a.get x, L.get y ≠ none ∨ ∃ l ∈ S, y ∈ l) ∧
  (∀ x s, L.get x = some s → Conn a s x) ∧
  (∀ l ∈ S, ∀ y ∈ l, Conn a r y) ∧
  (L.get r ≠ none ∨ ∃ l ∈ S, r ∈ l)

theorem set_ne_none {n : ℕ} (L : Labels n) (v y : Vertex n) (r : Vertex n)
    (h : L.get y ≠ none) : (L.set v (some r) v.isLt).get y ≠ none := by
  rw [vget_set]; split_ifs <;> simp_all

theorem walk_spec {n : ℕ} (a : Adjacency n) (r : Vertex n) (L0 : Labels n) :
    ∀ fuel S L w, SP S + U a L ≤ fuel → WInv a r L0 L S →
      (walk a r fuel S L w).2 + U a (walk a r fuel S L w).1 = w + SP S + U a L ∧
      WInv a r L0 (walk a r fuel S L w).1 [] := by
  intro fuel
  induction fuel with
  | zero =>
    intro S L w hf hI
    cases S with
    | nil => simp only [walk]; exact ⟨by simp [SP], hI⟩
    | cons l S => simp [SP] at hf
  | succ fuel ih =>
    intro S L w hf hI
    rcases S with _ | ⟨l, more⟩
    · simp only [walk]; exact ⟨by simp [SP], hI⟩
    rcases l with _ | ⟨v, vs⟩
    · simp only [walk]
      have hs : SP ([] :: more) = 1 + SP more := by simp [SP]
      obtain ⟨h1, h2, h3, h4, h5⟩ := hI
      have := ih more L (w + 1) (by omega) ⟨h1, by simpa using h2, h3, by simpa using h4,
        by simpa using h5⟩
      exact ⟨by omega, this.2⟩
    · simp only [walk]
      have hs : SP ((v :: vs) :: more) = vs.length + 2 + SP more := by simp [SP]
      obtain ⟨h1, h2, h3, h4, h5⟩ := hI
      split_ifs with hv
      · have hU := U_set a L v r hv
        have hs' : SP (a.get v :: vs :: more) = (a.get v).length + 1 + vs.length + 1 + SP more := by
          simp [SP]; ring
        have hcv : Conn a r v := h4 _ (List.mem_cons_self) v List.mem_cons_self
        have := ih (a.get v :: vs :: more) (L.set v (some r) v.isLt) (w + 1) (by omega) (by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro x s hx
            rw [vget_set]
            split_ifs with h
            · subst h; rw [h1 _ _ hx] at hv; simp at hv
            · exact h1 _ _ hx
          · intro x s hx hL
            rw [vget_set] at hL
            split_ifs at hL with h
            · subst h
              simp at hL
              refine ⟨hL.symm, fun y hy => Or.inr ⟨_, List.mem_cons_self, hy⟩⟩
            · obtain ⟨hs1, hs2⟩ := h2 x s hx hL
              refine ⟨hs1, fun y hy => ?_⟩
              rcases hs2 y hy with h' | ⟨l, hl, hyl⟩
              · exact Or.inl (set_ne_none _ _ _ _ h')
              · simp only [List.mem_cons] at hl
                rcases hl with rfl | hl
                · simp only [List.mem_cons] at hyl
                  rcases hyl with rfl | hyl
                  · left; rw [vget_set]; simp
                  · right; exact ⟨vs, by simp, hyl⟩
                · right; exact ⟨l, by simp [hl], hyl⟩
          · intro x s hL
            rw [vget_set] at hL
            split_ifs at hL with h
            · subst h; simp at hL; subst hL; exact hcv
            · exact h3 _ _ hL
          · intro l hl y hy
            simp only [List.mem_cons] at hl
            rcases hl with rfl | rfl | hl
            · exact Relation.ReflTransGen.tail hcv hy
            · exact h4 _ List.mem_cons_self y (List.mem_cons_of_mem _ hy)
            · exact h4 l (List.mem_cons_of_mem _ hl) y hy
          · rcases h5 with h | ⟨l, hl, hrl⟩
            · exact Or.inl (set_ne_none _ _ _ _ h)
            · simp only [List.mem_cons] at hl
              rcases hl with rfl | hl
              · simp only [List.mem_cons] at hrl
                rcases hrl with rfl | hrl
                · left; rw [vget_set]; simp
                · right; exact ⟨vs, by simp, hrl⟩
              · right; exact ⟨l, by simp [hl], hrl⟩)
        exact ⟨by omega, this.2⟩
      · have hs' : SP (vs :: more) = vs.length + 1 + SP more := by simp [SP]
        have := ih (vs :: more) L (w + 1) (by omega) (by
          refine ⟨h1, ?_, h3, ?_, ?_⟩
          · intro x s hx hL
            obtain ⟨hs1, hs2⟩ := h2 x s hx hL
            refine ⟨hs1, fun y hy => ?_⟩
            rcases hs2 y hy with h' | ⟨l, hl, hyl⟩
            · exact Or.inl h'
            · simp only [List.mem_cons] at hl
              rcases hl with rfl | hl
              · simp only [List.mem_cons] at hyl
                rcases hyl with rfl | hyl
                · exact Or.inl hv
                · right; exact ⟨vs, by simp, hyl⟩
              · right; exact ⟨l, by simp [hl], hyl⟩
          · intro l hl y hy
            simp only [List.mem_cons] at hl
            rcases hl with rfl | hl
            · exact h4 _ List.mem_cons_self y (List.mem_cons_of_mem _ hy)
            · exact h4 l (List.mem_cons_of_mem _ hl) y hy
          · rcases h5 with h | ⟨l, hl, hrl⟩
            · exact Or.inl h
            · simp only [List.mem_cons] at hl
              rcases hl with rfl | hl
              · simp only [List.mem_cons] at hrl
                rcases hrl with rfl | hrl
                · exact Or.inl hv
                · right; exact ⟨vs, by simp, hrl⟩
              · right; exact ⟨l, by simp [hl], hrl⟩)
        exact ⟨by omega, this.2⟩

def Closed {n : ℕ} (a : Adjacency n) (L : Labels n) : Prop :=
  ∀ x s, L.get x = some s → (∀ y ∈ a.get x, L.get y = some s) ∧ Conn a s x

def Symm {n : ℕ} (a : Adjacency n) : Prop := ∀ x y, y ∈ a.get x → x ∈ a.get y

theorem walk_closed {n : ℕ} (a : Adjacency n) (hS : Symm a) (r : Vertex n) (L0 : Labels n)
    (hC : Closed a L0) (fuel w : ℕ) (hf : 2 + U a L0 ≤ fuel) :
    Closed a (walk a r fuel [[r]] L0 w).1 ∧ (walk a r fuel [[r]] L0 w).1.get r ≠ none ∧
    (∀ x, L0.get x ≠ none → (walk a r fuel [[r]] L0 w).1.get x ≠ none) ∧
    (walk a r fuel [[r]] L0 w).2 + U a (walk a r fuel [[r]] L0 w).1 = w + 2 + U a L0 := by
  have hsp : SP [[r]] = 2 := by simp [SP]
  have hI : WInv a r L0 L0 [[r]] := by
    refine ⟨fun x s h => h, fun x s h1 h2 => by simp_all, fun x s h => (hC x s h).2,
      ?_, Or.inr ⟨[r], by simp, by simp⟩⟩
    intro l hl y hy
    simp at hl; subst hl; simp at hy; subst hy; exact Relation.ReflTransGen.refl
  obtain ⟨hw, h1, h2, h3, h4, h5⟩ := walk_spec a r L0 fuel [[r]] L0 w (by omega) hI
  set L := (walk a r fuel [[r]] L0 w).1
  refine ⟨?_, ?_, ?_, by omega⟩
  · intro x s hx
    refine ⟨?_, h3 x s hx⟩
    cases h0 : L0.get x with
    | some t =>
      have := h1 x t h0
      rw [this] at hx; cases hx
      intro y hy
      exact h1 _ _ ((hC x _ h0).1 y hy)
    | none =>
      obtain ⟨hsr, hy⟩ := h2 x s h0 hx
      intro y hya
      rcases hy y hya with hy' | ⟨l, hl, _⟩
      · cases hLy : L.get y with
        | none => exact absurd hLy hy'
        | some t =>
          cases h0y : L0.get y with
          | some t' =>
            have := (hC y t' h0y).1 x (hS _ _ hya)
            rw [h0] at this; cases this
          | none =>
            obtain ⟨htr, _⟩ := h2 y t h0y hLy
            rw [hsr, htr]
      · simp at hl
  · rcases h5 with h | ⟨l, hl, _⟩
    · exact h
    · simp at hl
  · intro x hx
    cases h0 : L0.get x with
    | none => exact absurd h0 hx
    | some s => rw [h1 x s h0]; simp

theorem fold_walk {n : ℕ} (a : Adjacency n) (hS : Symm a)
    (hH : ∑ x, ((a.get x).length + 1) ≤ 5 * n) :
    ∀ (l : List (Vertex n)) (st : Labels n × ℕ), Closed a st.1 →
    let res := l.foldl
      (fun (state : Labels n × ℕ) v => walk a v (5 * n + 2) [[v]] state.1 state.2) st
    Closed a res.1 ∧ (∀ v ∈ l, res.1.get v ≠ none) ∧
      (∀ x, st.1.get x ≠ none → res.1.get x ≠ none) ∧
      res.2 + U a res.1 = st.2 + 2 * l.length + U a st.1 := by
  intro l
  induction l with
  | nil => intro st hC; simp; exact hC
  | cons v l ih =>
    intro st hC
    have hU := U_le a st.1
    obtain ⟨c1, c2, c3, c4⟩ := walk_closed a hS v st.1 hC (5 * n + 2) st.2 (by omega)
    obtain ⟨d1, d2, d3, d4⟩ := ih (walk a v (5 * n + 2) [[v]] st.1 st.2) c1
    simp only [List.foldl_cons, List.mem_cons, List.length_cons]
    refine ⟨d1, ?_, fun x hx => d3 x (c3 x hx), by omega⟩
    rintro w (rfl | hw)
    · exact d3 _ c2
    · exact d2 w hw

theorem symm_buildAdj {n : ℕ} (E : List (Edge n)) : Symm (buildAdj E) := by
  intro x y h
  rw [mem_buildAdj] at h ⊢
  unfold ER at *; tauto

theorem labelBatch_spec {n : ℕ} (L : Labels n) (batch : List (Edge n)) (hb : batch.length ≤ n) :
    Closed (buildAdj (batchEdges L batch)) (labelBatch L batch).1 ∧
    (∀ v, (labelBatch L batch).1.get v ≠ none) ∧
    (labelBatch L batch).2 ≤ 5 * n + 2 * batch.length := by
  have hsum := sum_buildAdj (batchEdges L batch)
  have hlen : (batchEdges L batch).length = n + batch.length := by
    simp [batchEdges]
  have hS : ∑ x, (((buildAdj (batchEdges L batch)).get x).length + 1) =
      3 * n + 2 * batch.length := by
    rw [Finset.sum_add_distrib, hsum, hlen]; simp; ring
  have hC0 : Closed (buildAdj (batchEdges L batch)) (Vector.replicate n none) := by
    intro x s h; simp at h
  obtain ⟨e1, e2, _, e4⟩ := fold_walk _ (symm_buildAdj _) (by omega) (List.finRange n)
    (Vector.replicate n none, 0) hC0
  have hU := U_none (buildAdj (batchEdges L batch))
  unfold labelBatch
  dsimp only
  refine ⟨e1, fun v => e2 v (List.mem_finRange v), ?_⟩
  simp only [List.length_finRange] at e4
  omega

theorem rt_lift {α : Type*} {A B : α → α → Prop} (H : ∀ x y, A x y → Relation.ReflTransGen B x y)
    {u v : α} (h : Relation.ReflTransGen A u v) : Relation.ReflTransGen B u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact ih.trans (H _ _ h)

theorem rt_symm {α : Type*} {A : α → α → Prop} (hA : ∀ x y, A x y → A y x)
    {u v : α} (h : Relation.ReflTransGen A u v) : Relation.ReflTransGen A v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact Relation.ReflTransGen.head (hA _ _ h) ih

theorem ER_symm {n : ℕ} (E : List (Edge n)) (x y : Vertex n) : ER E x y → ER E y x := by
  unfold ER; tauto

theorem conn_iff {n : ℕ} (E : List (Edge n)) (u v : Vertex n) :
    Conn (buildAdj E) u v ↔ Relation.ReflTransGen (ER E) u v := by
  unfold Conn
  constructor
  · exact rt_lift (fun x y h => Relation.ReflTransGen.single ((mem_buildAdj E x y).1 h))
  · exact rt_lift (fun x y h => Relation.ReflTransGen.single ((mem_buildAdj E x y).2 h))

theorem labels_iff {n : ℕ} (E : List (Edge n)) (L : Labels n) (hC : Closed (buildAdj E) L)
    (hall : ∀ v, L.get v ≠ none) (u v : Vertex n) :
    L.get u = L.get v ↔ Relation.ReflTransGen (ER E) u v := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 (hall u)
    have h1 := (conn_iff E _ _).1 (hC u s hs).2
    have h2 := (conn_iff E _ _).1 (hC v s (h ▸ hs)).2
    exact (rt_symm (ER_symm E) h1).trans h2
  · intro h
    induction h with
    | refl => rfl
    | tail _ hxy ih =>
      rename_i x y _
      rw [ih]
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 (hall x)
      rw [hs, (hC x s hs).1 y ((mem_buildAdj E x y).2 hxy)]

theorem mem_star {n : ℕ} (L : Labels n) (x y : Vertex n) :
    (x, y) ∈ batchEdges L [] ↔ y = (L.get x).getD x := by
  simp [batchEdges, eq_comm]

theorem star_iff {n : ℕ} (L : Labels n) (hall : ∀ v, L.get v ≠ none)
    (hfix : ∀ x s, L.get x = some s → L.get s = some s) (u v : Vertex n) :
    Relation.ReflTransGen (ER (batchEdges L [])) u v ↔ L.get u = L.get v := by
  have step : ∀ x y, (x, y) ∈ batchEdges L [] → L.get x = L.get y := by
    intro x y h
    rw [mem_star] at h
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 (hall x)
    rw [hs] at h; simp at h; subst h
    rw [hs, hfix x _ hs]
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hxy ih =>
      rw [ih]
      rcases hxy with h | h
      · exact step _ _ h
      · exact (step _ _ h).symm
  · intro h
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 (hall u)
    have hu : (u, s) ∈ batchEdges L [] := by rw [mem_star, hs]; rfl
    have hv : (v, s) ∈ batchEdges L [] := by rw [mem_star, ← h, hs]; rfl
    exact (Relation.ReflTransGen.single (show ER _ u s from Or.inl hu)).trans
      (Relation.ReflTransGen.single (show ER _ s v from Or.inr hv))

theorem flush_labels {n : ℕ} (L : Labels n) (batch : List (Edge n)) (hb : batch.length ≤ n) :
    (∀ v, (labelBatch L batch).1.get v ≠ none) ∧
    (∀ u v, (labelBatch L batch).1.get u = (labelBatch L batch).1.get v ↔
      Relation.ReflTransGen (ER (batchEdges L batch)) u v) ∧
    (∀ u v, Relation.ReflTransGen (ER (batchEdges (labelBatch L batch).1 [])) u v ↔
      Relation.ReflTransGen (ER (batchEdges L batch)) u v) ∧
    (labelBatch L batch).2 ≤ 5 * n + 2 * batch.length := by
  obtain ⟨hC, hall, hw⟩ := labelBatch_spec L batch hb
  have hli := labels_iff _ _ hC hall
  refine ⟨hall, hli, ?_, hw⟩
  intro u v
  rw [star_iff _ hall, hli]
  intro x s hs
  have : (labelBatch L batch).1.get s = (labelBatch L batch).1.get x :=
    (hli s x).2 ((conn_iff _ _ _).1 (hC x s hs).2)
  rw [this, hs]

theorem ext_rel {α : Type*} {A B C : α → α → Prop}
    (h : ∀ u v, Relation.ReflTransGen A u v ↔ Relation.ReflTransGen B u v) (u v : α) :
    Relation.ReflTransGen (fun x y => A x y ∨ C x y) u v ↔
      Relation.ReflTransGen (fun x y => B x y ∨ C x y) u v := by
  constructor
  · apply rt_lift
    rintro x y (hA | hC)
    · exact rt_lift (fun _ _ h => .single (Or.inl h)) ((h x y).1 (.single hA))
    · exact .single (Or.inr hC)
  · apply rt_lift
    rintro x y (hA | hC)
    · exact rt_lift (fun _ _ h => .single (Or.inl h)) ((h x y).2 (.single hA))
    · exact .single (Or.inr hC)

theorem ER_cons {n : ℕ} (e : Edge n) (P : List (Edge n)) :
    ER (e :: P) = fun x y => ER P x y ∨ ER [e] x y := by
  funext x y; apply propext; simp [ER]; tauto

theorem ER_batch_cons {n : ℕ} (L : Labels n) (e : Edge n) (b : List (Edge n)) :
    ER (batchEdges L (e :: b)) = fun x y => ER (batchEdges L b) x y ∨ ER [e] x y := by
  funext x y; apply propext; simp only [ER, batchEdges, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false]; tauto

def SInv {n : ℕ} (P : List (Edge n)) (i : ℕ) (st : State n) : Prop :=
  st.count = st.batch.length ∧ st.count < n ∧
  (∀ u v, Relation.ReflTransGen (ER P) u v ↔
    Relation.ReflTransGen (ER (batchEdges st.labels st.batch)) u v) ∧
  st.work + 11 * st.count ≤ i + 12 * P.length

theorem readEdge_spec {n : ℕ} (P : List (Edge n)) (i : ℕ) (st : State n) (e : Edge n)
    (h : SInv P i st) : SInv (e :: P) i (readEdge st e) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hR : ∀ u v, Relation.ReflTransGen (ER (e :: P)) u v ↔
      Relation.ReflTransGen (ER (batchEdges st.labels (e :: st.batch))) u v := by
    rw [ER_cons, ER_batch_cons]; exact ext_rel h3
  unfold readEdge
  dsimp only
  split_ifs with hc
  · have hb : (e :: st.batch).length ≤ n := by simp; omega
    obtain ⟨_, _, f3, f4⟩ := flush_labels st.labels (e :: st.batch) hb
    unfold flush
    dsimp only
    refine ⟨rfl, show 0 < n by omega, fun u v => (hR u v).trans (f3 u v).symm, ?_⟩
    simp only [List.length_cons] at f4 ⊢
    show st.work + 1 + 3 * n + (st.count + 1) + (labelBatch st.labels (e :: st.batch)).2
      + 11 * 0 ≤ i + 12 * (P.length + 1)
    omega
  · refine ⟨by simp [h1], show st.count + 1 < n by omega, hR, ?_⟩
    simp only [List.length_cons]
    show st.work + 1 + 11 * (st.count + 1) ≤ i + 12 * (P.length + 1)
    omega

theorem fold_readEdge {n : ℕ} (i : ℕ) : ∀ (es P : List (Edge n)) (st : State n),
    SInv P i st → SInv (es.reverse ++ P) i (es.foldl readEdge st) := by
  intro es
  induction es with
  | nil => intro P st h; simpa using h
  | cons e es ih =>
    intro P st h
    have := ih (e :: P) (readEdge st e) (readEdge_spec P i st e h)
    simpa using this

theorem outer_spec {n : ℕ} (rows : Rows n) : ∀ (us : List (Vertex n)) (P : List (Edge n)) (i : ℕ)
    (st : State n), SInv P i st →
    ∃ P' : List (Edge n), (∀ x y, (x, y) ∈ P' ↔ (x, y) ∈ P ∨ (x ∈ us ∧ y ∈ rows x)) ∧
      P'.length = P.length + (us.map fun u => (rows u).length).sum ∧
      SInv P' (i + us.length) (us.foldl (fun state u =>
        (rows u).foldl (fun state v => readEdge state (u, v))
          { state with work := state.work + 1 }) st) := by
  intro us
  induction us with
  | nil => intro P i st h; exact ⟨P, by simp, by simp, by simpa using h⟩
  | cons u us ih =>
    intro P i st h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have h' : SInv P (i + 1) { st with work := st.work + 1 } :=
      ⟨h1, h2, h3, by show st.work + 1 + 11 * st.count ≤ i + 1 + 12 * P.length; omega⟩
    have hf := fold_readEdge (i + 1) ((rows u).map (u, ·)) P _ h'
    rw [List.foldl_map] at hf
    obtain ⟨P', q1, q2, q3⟩ := ih _ _ _ hf
    refine ⟨P', ?_, ?_, ?_⟩
    · intro x y
      rw [q1]
      simp only [List.mem_append, List.mem_reverse, List.mem_map, Prod.mk.injEq, List.mem_cons]
      constructor
      · rintro ((⟨a, ha, rfl, rfl⟩ | h) | ⟨hx, hy⟩)
        · exact Or.inr ⟨Or.inl rfl, ha⟩
        · exact Or.inl h
        · exact Or.inr ⟨Or.inr hx, hy⟩
      · rintro (h | ⟨rfl | hx, hy⟩)
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl ⟨y, hy, rfl, rfl⟩)
        · exact Or.inr ⟨hx, hy⟩
    · rw [q2]; simp; ring
    · simp only [List.foldl_cons, List.length_cons]
      rwa [show i + 1 + us.length = i + (us.length + 1) by ring] at q3

theorem rt_eq {α : Type*} {A : α → α → Prop} (hA : ∀ x y, A x y → x = y) {u v : α}
    (h : Relation.ReflTransGen A u v) : u = v := by
  induction h with
  | refl => rfl
  | tail _ h ih => rw [ih, hA _ _ h]

theorem init_spec {n : ℕ} (hn : 0 < n) :
    SInv ([] : List (Edge n)) 0 ⟨Vector.replicate n none, [], 0, 0⟩ := by
  refine ⟨rfl, hn, ?_, by simp⟩
  intro u v
  constructor
  · intro h
    have := rt_eq (fun x y (h : ER [] x y) => by simp [ER] at h) h
    subst this; exact .refl
  · intro h
    have : u = v := rt_eq (fun x y (h : ER (batchEdges (Vector.replicate n none) []) x y) => by
      rcases h with h | h <;> rw [mem_star] at h <;> simp at h <;> simp [h]) h
    subst this; exact .refl

theorem main_pos {n : ℕ} (hn : 0 < n) (rows : Rows n) :
    (answer (run rows).labels = true ↔ WeaklyConnected rows) ∧
    (run rows).work + n ≤ 20 * (n + edgeCount rows + 1) := by
  obtain ⟨P, q1, q2, q3⟩ := outer_spec rows (List.finRange n) [] 0 _ (init_spec hn)
  set st := (List.finRange n).foldl (fun state u =>
        (rows u).foldl (fun state v => readEdge state (u, v))
          { state with work := state.work + 1 }) (⟨Vector.replicate n none, [], 0, 0⟩ : State n)
    with hst
  obtain ⟨s1, s2, s3, s4⟩ := q3
  simp only [List.length_finRange] at s4
  have hb : st.batch.length ≤ n := by omega
  obtain ⟨f1, f2, _, f4⟩ := flush_labels st.labels st.batch hb
  have hrun : run rows = flush st := rfl
  have hE : P.length = edgeCount rows := by rw [q2]; simp [edgeCount]
  rw [hrun]
  unfold flush
  dsimp only
  constructor
  · have hER : ER P = Adj rows := by
      funext x y; apply propext
      simp only [ER, Adj, q1, List.not_mem_nil, false_or, List.mem_finRange, true_and]
    rw [hER] at s3
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [answer, List.all_eq_true, List.mem_finRange, beq_iff_eq, true_implies]
    constructor
    · intro h
      refine ⟨hn, fun u v => ?_⟩
      have hu := (s3 u 0).2 ((f2 u 0).1 (h u))
      have hv := (s3 v 0).2 ((f2 v 0).1 (h v))
      exact hu.trans (rt_symm (fun x y (h : Adj rows x y) => by unfold Adj at *; tauto) hv)
    · rintro ⟨_, h⟩ v
      exact (f2 v 0).2 ((s3 v 0).1 (h v 0))
  · omega

end OMA.S_mo_209892

theorem OMA.solution : type_of% @OMA.S_mo_209892.main := by
  intro n rows
  refine ⟨?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [OMA.S_mo_209892.answer, OMA.S_mo_209892.WeaklyConnected]
    · exact (OMA.S_mo_209892.main_pos hn rows).1
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [OMA.S_mo_209892.run, OMA.S_mo_209892.flush, OMA.S_mo_209892.labelBatch]
    · exact (OMA.S_mo_209892.main_pos hn rows).2
  · simp [OMA.S_mo_209892.workingWords]; omega
