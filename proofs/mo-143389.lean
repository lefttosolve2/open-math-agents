import OMAStatements.S_mo_143389
namespace D8Greedy
open Finset Filter

def count {A : Type*} [DecidableEq A] (e : ℕ → A) (t : ℕ) (a : A) : ℕ :=
  ((Finset.range t).filter fun s => e s = a).card

lemma count_succ {A : Type*} [DecidableEq A] (e : ℕ → A) (t : ℕ) (a : A) :
    count e (t+1) a = count e t a + if e t = a then 1 else 0 := by
  classical
  by_cases h : e t = a <;> simp [count, Finset.range_add_one, Finset.filter_insert, h]

lemma count_mono {A : Type*} [DecidableEq A] (e : ℕ → A) (a : A) :
    Monotone (fun t => count e t a) := by
  intro s t h
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

lemma bounded_stable (f : ℕ → ℕ) (hf : Monotone f) (B : ℕ) (hb : ∀ t, f t ≤ B) :
    ∃ T, ∀ t, T ≤ t → f t = f T := by
  induction B with
  | zero => exact ⟨0, fun t _ => by have := hb t; have := hb 0; omega⟩
  | succ B ih =>
    by_cases h : ∃ t, f t = B+1
    · obtain ⟨T,hT⟩ := h
      exact ⟨T,fun t ht => le_antisymm ((hb t).trans_eq hT.symm) (hf ht)⟩
    · apply ih
      intro t
      have hn : f t ≠ B+1 := fun he => h ⟨t,he⟩
      have := hb t
      omega

lemma count_bound_of_avoid {A : Type*} [DecidableEq A] (e : ℕ → A) (a : A)
    (T : ℕ) (h : ∀ t, T ≤ t → e t ≠ a) (t : ℕ) : count e t a ≤ T := by
  apply le_trans (Finset.card_le_card (show (Finset.range t).filter (fun s => e s = a) ⊆ Finset.range T from ?_))
    (by simp)
  intro s hs
  obtain ⟨_,he⟩ := Finset.mem_filter.mp hs
  apply Finset.mem_range.mpr
  by_contra hn
  exact h s (by omega) he

lemma fresh_counts {A : Type*} [Fintype A] [DecidableEq A] (e : ℕ → A) (B : ℕ) :
    ∀ᶠ t in atTop, B < count e t (e t) := by
  have ha (a : A) : ∀ᶠ t in atTop, e t ≠ a ∨ B < count e t a := by
    by_cases h : ∃ C, ∀ t, count e t a ≤ C
    · obtain ⟨C,hC⟩ := h
      obtain ⟨T,hT⟩ := bounded_stable _ (count_mono e a) C hC
      apply eventually_atTop.mpr
      refine ⟨T,fun t ht => Or.inl ?_⟩
      intro he
      have h0 := hT t ht
      have h1 := hT (t+1) (by omega)
      rw [count_succ, if_pos he] at h1
      omega
    · push_neg at h
      obtain ⟨T,hT⟩ := h B
      apply eventually_atTop.mpr
      refine ⟨T,fun t ht => Or.inr ?_⟩
      exact lt_of_lt_of_le hT (count_mono e a ht)
  filter_upwards [Filter.eventually_all.mpr ha] with t ht
  exact (ht (e t)).resolve_left (by simp)

def uses {V : Type} [DecidableEq V] (w : ℕ → V) (t : ℕ) (a b : V) : ℕ :=
  count (fun s => s(w s, w (s+1))) t s(a,b)

def IsGreedyWalk {V : Type} [DecidableEq V] (G : SimpleGraph V) (w : ℕ → V) : Prop :=
  (∀ t, G.Adj (w t) (w (t+1))) ∧
  (∀ z, G.Adj (w 0) z → uses w 0 (w 0) (w 1) ≤ uses w 0 (w 0) z) ∧
  (∀ t z, G.Adj (w (t+1)) z → z ≠ w t →
    w (t+2) ≠ w t ∧ uses w (t+1) (w (t+1)) (w (t+2)) ≤ uses w (t+1) (w (t+1)) z)

def Recur {V : Type*} (w : ℕ → V) (v : V) : Prop := ∀ N, ∃ t, N ≤ t ∧ w t = v

lemma some_recur {V : Type} [Fintype V] (w : ℕ → V) : ∃ v, Recur w v := by
  classical
  by_contra h
  simp only [Recur, not_exists, not_forall, not_and] at h
  choose N hN using h
  let T := Finset.univ.sup N
  have ht (v : V) : N v ≤ T := Finset.le_sup (Finset.mem_univ v)
  exact hN (w T) T (ht _) rfl

lemma recur_adj {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : ℕ → V) (hw : IsGreedyWalk G w) {u z : V} (hu : Recur w u)
    (huz : G.Adj u z) : Recur w z := by
  classical
  by_contra hz
  simp only [Recur, not_forall, not_exists, not_and] at hz
  obtain ⟨N,hN⟩ := hz
  let e : ℕ → Sym2 V := fun s => s(w s,w (s+1))
  have he (t : ℕ) (ht : N ≤ t) : e t ≠ s(u,z) := by
    intro hh
    rcases Sym2.eq_iff.mp hh with h | h
    · exact hN (t+1) (by omega) h.2
    · exact hN t ht h.1
  have hb (t : ℕ) : uses w t u z ≤ N := count_bound_of_avoid e s(u,z) N he t
  obtain ⟨T,hT⟩ := eventually_atTop.mp (fresh_counts e N)
  obtain ⟨t,ht,hwt⟩ := hu (max T (N+1))
  have hprev : z ≠ w (t-1) := fun h => hN (t-1) (by omega) h.symm
  have h1 : t-1+1=t := by omega
  have h2 : t-1+2=t+1 := by omega
  have hstep : uses w t u (w (t+1)) ≤ uses w t u z := by
    have hh := (hw.2.2 (t-1) z (by simpa only [h1,hwt] using huz) hprev).2
    simpa only [h1,h2,hwt] using hh
  have hh := hT t (by omega)
  change N < uses w t (w t) (w (t+1)) at hh
  rw [hwt] at hh
  exact (not_le_of_gt hh) (hstep.trans (hb t))

lemma every_recur {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : G.Connected) (w : ℕ → V) (hw : IsGreedyWalk G w) (v : V) : Recur w v := by
  obtain ⟨u,hu⟩ := some_recur w
  obtain ⟨p⟩ := hG.preconnected u v
  have hp : ∀ {a b : V}, G.Walk a b → Recur w a → Recur w b := by
    intro a b p
    induction p with
    | nil => exact fun h => h
    | cons hab p ih => exact fun h => ih (recur_adj G w hw h hab)
  exact hp p hu

lemma continuous_uses {X V : Type} [TopologicalSpace X] [TopologicalSpace V]
    [DiscreteTopology V] [DecidableEq V] (w : X → ℕ → V) (hw : Continuous w)
    (a b : X → V) (ha : Continuous a) (hb : Continuous b) (t : ℕ) :
    Continuous (fun x => uses (w x) t (a x) (b x)) := by
  classical
  induction t with
  | zero => simpa [uses, count] using (continuous_const : Continuous (fun _ : X => (0 : ℕ)))
  | succ t ih =>
    have he : Continuous (fun x => ((w x t,w x (t+1)),(a x,b x))) :=
      (((continuous_apply t).comp hw).prodMk ((continuous_apply (t+1)).comp hw)).prodMk (ha.prodMk hb)
    have hi : Continuous (fun q : (V×V)×(V×V) =>
        if s(q.1.1,q.1.2) = s(q.2.1,q.2.2) then (1 : ℕ) else 0) := continuous_of_discreteTopology
    convert ih.add (hi.comp he) using 1 <;> ext x <;> simp [uses, count_succ]

lemma greedy_closed {V : Type} [TopologicalSpace V] [DiscreteTopology V] [DecidableEq V]
    (G : SimpleGraph V) : IsClosed {w : ℕ → V | IsGreedyWalk G w} := by
  classical
  have hwalk (t : ℕ) : IsClosed {w : ℕ → V | G.Adj (w t) (w (t+1))} := by
    exact (isClosed_discrete {q : V×V | G.Adj q.1 q.2}).preimage
      (show Continuous (fun w : ℕ → V => (w t,w (t+1))) from
        (continuous_apply t).prodMk (continuous_apply (t+1)))
  have hstep (t : ℕ) (z : V) : IsClosed {w : ℕ → V |
      G.Adj (w (t+1)) z → z ≠ w t →
        w (t+2) ≠ w t ∧ uses w (t+1) (w (t+1)) (w (t+2)) ≤ uses w (t+1) (w (t+1)) z} := by
    have hn := continuous_uses (fun w : ℕ → V => w) continuous_id
      (fun w => w (t+1)) (fun w => w (t+2)) (continuous_apply _) (continuous_apply _) (t+1)
    have hz := continuous_uses (fun w : ℕ → V => w) continuous_id
      (fun w => w (t+1)) (fun _ => z) (continuous_apply _) continuous_const (t+1)
    have hc : Continuous (fun w : ℕ → V =>
        (w t,w (t+1),w (t+2),uses w (t+1) (w (t+1)) (w (t+2)),uses w (t+1) (w (t+1)) z)) :=
      (continuous_apply _).prodMk ((continuous_apply _).prodMk ((continuous_apply _).prodMk (hn.prodMk hz)))
    exact (isClosed_discrete {q : V×V×V×ℕ×ℕ |
      G.Adj q.2.1 z → z ≠ q.1 → q.2.2.1 ≠ q.1 ∧ q.2.2.2.1 ≤ q.2.2.2.2}).preimage hc
  have hh := (isClosed_iInter hwalk).inter (isClosed_iInter fun t => isClosed_iInter (hstep t))
  convert hh using 1
  ext w
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, IsGreedyWalk]
  constructor
  · exact fun h => ⟨h.1,h.2.2⟩
  · intro h
    exact ⟨h.1,by simp [uses,count],h.2⟩

lemma uniform_vertex_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (v : V) :
    ∃ B, ∀ w : ℕ → V, IsGreedyWalk G w → ∃ t ≤ B, w t = v := by
  classical
  letI : TopologicalSpace V := ⊥
  letI : DiscreteTopology V := ⟨rfl⟩
  let K : Set (ℕ → V) := {w | IsGreedyWalk G w}
  let U : ℕ → Set (ℕ → V) := fun B => {w | ∃ t ≤ B, w t = v}
  have hU (B : ℕ) : IsOpen (U B) := by
    have heq : U B = ⋃ t ∈ Finset.range (B+1), {w : ℕ → V | w t = v} := by
      ext w
      simp only [U, Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_range]
      constructor
      · rintro ⟨t,ht,he⟩
        exact ⟨t,by omega,he⟩
      · rintro ⟨t,ht,he⟩
        exact ⟨t,by omega,he⟩
    rw [heq]
    apply isOpen_iUnion
    intro t
    apply isOpen_iUnion
    intro _
    exact (isOpen_discrete ({v} : Set V)).preimage
      (show Continuous (fun w : ℕ → V => w t) from continuous_apply t)
  have hcover : K ⊆ ⋃ B, U B := by
    intro w hw
    obtain ⟨t,_,ht⟩ := every_recur G hG w hw v 0
    exact Set.mem_iUnion.mpr ⟨t,t,le_rfl,ht⟩
  obtain ⟨s,hs⟩ := (greedy_closed G).isCompact.elim_finite_subcover U hU hcover
  refine ⟨s.sup id,fun w hw => ?_⟩
  obtain ⟨B,hB,t,ht,he⟩ := Set.mem_iUnion₂.mp (hs hw)
  exact ⟨t,ht.trans (Finset.le_sup (f := id) hB),he⟩


lemma uses_map {V W : Type} [DecidableEq V] [DecidableEq W] (e : V ≃ W)
    (w : ℕ → V) (t : ℕ) (a b : V) :
    uses (fun s => e (w s)) t (e a) (e b) = uses w t a b := by
  unfold uses count
  congr 1
  apply Finset.filter_congr
  intro s _
  simp only [Sym2.eq_iff, e.injective.eq_iff]

lemma greedy_map {V W : Type} [DecidableEq V] [DecidableEq W] (e : V ≃ W)
    (G : SimpleGraph V) (w : ℕ → V) (hw : IsGreedyWalk G w) :
    IsGreedyWalk (G.comap e.symm) (fun t => e (w t)) := by
  refine ⟨?_,?_,?_⟩
  · intro t
    simpa only [SimpleGraph.comap_adj, Equiv.symm_apply_apply] using hw.1 t
  · intro z hz
    simp [uses,count]
  · intro t z hz hn
    obtain ⟨z,rfl⟩ := e.surjective z
    have hadj : G.Adj (w (t+1)) z := by
      simpa only [SimpleGraph.comap_adj, Equiv.symm_apply_apply] using hz
    have hneq : z ≠ w t := fun he => hn (congrArg e he)
    obtain ⟨h1,h2⟩ := hw.2.2 t z hadj hneq
    refine ⟨fun he => h1 (e.injective he),?_⟩
    simpa only [uses_map] using h2

lemma finite_bound (n : ℕ) : ∃ B, ∀ (G : SimpleGraph (Fin n)), G.Connected →
    ∀ w : ℕ → Fin n, IsGreedyWalk G w → ∀ v, ∃ t ≤ B, w t = v := by
  classical
  have h (G : SimpleGraph (Fin n)) (v : Fin n) : ∃ B,
      ∀ w : ℕ → Fin n, G.Connected → IsGreedyWalk G w → ∃ t ≤ B, w t = v := by
    by_cases hG : G.Connected
    · obtain ⟨B,hB⟩ := uniform_vertex_bound G hG v
      exact ⟨B,fun w _ hw => hB w hw⟩
    · exact ⟨0,fun _ hc => (hG hc).elim⟩
  choose b hb using h
  let B := (Finset.univ : Finset (SimpleGraph (Fin n))).sup fun G => Finset.univ.sup (b G)
  refine ⟨B,fun G hG w hw v => ?_⟩
  obtain ⟨t,ht,he⟩ := hb G v w hG hw
  have h1 : b G v ≤ Finset.univ.sup (b G) := Finset.le_sup (Finset.mem_univ v)
  have h2 : Finset.univ.sup (b G) ≤ B :=
    Finset.le_sup (f := fun H => Finset.univ.sup (b H)) (Finset.mem_univ G)
  exact ⟨t,ht.trans (h1.trans h2),he⟩

theorem result : ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V), G.Connected → ∀ w : ℕ → V, IsGreedyWalk G w →
      ∀ v, ∃ t ≤ f (Fintype.card V), w t = v := by
  classical
  choose f hf using finite_bound
  refine ⟨f,fun V _ _ G hG w hw v => ?_⟩
  let e := Fintype.equivFin V
  let H : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  let iso : H ≃g G := { toEquiv := e.symm, map_rel_iff' := by intros; rfl }
  have hH : H.Connected := iso.connected_iff.mpr hG
  have hw' := greedy_map e G w hw
  obtain ⟨t,ht,he⟩ := hf (Fintype.card V) H hH (fun s => e (w s)) hw' (e v)
  exact ⟨t,ht,e.injective he⟩

end D8Greedy
theorem OMA.solution : type_of% @OMA.S_mo_143389.main := by
  exact D8Greedy.result

