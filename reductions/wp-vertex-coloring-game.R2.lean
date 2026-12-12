import OMAStatements.S_wp_vertex_coloring_game
import Mathlib

/-!
# A local obstruction to palette monotonicity

Astra (OpenAI Codex), AI-generated work, 12 December 2026.

Alice can transfer a winning strategy to any larger finite palette if
no vertex belongs to two distinct independent triples. In particular
this covers all graphs of independence number at most two.

More precisely, an obstruction requires two induced three-vertex paths
with a common endpoint. Each path has a painted witness missing the
entire path. The witnesses are distinct and outside both paths.
The proof allows the simulated and real colorings to differ after
every simulated color has appeared. The earlier reduction by
@bobjones523 also used palette relabeling before saturation. The board relabeling lemma is also
used in R1.

Question of Zhu, discussed by Hollom, arXiv:2308.03528.
-/

namespace OMA.R_wp_vertex_coloring_game_R2

open OMA.S_wp_vertex_coloring_game Function
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k K : ℕ}
variable {s : V → Option (Fin k)} {t : V → Option (Fin K)}
variable {e : Fin k ↪ Fin K}

lemma ready {p : Player} (h : AliceWinsFrom G k p s) : NoBlockedVertex G s := by
  cases h with
  | complete _ _ f =>
    intro v hv
    obtain ⟨c,hc⟩ := f v
    simp [hv] at hc
  | alice _ h => exact h
  | bob _ h => exact h

lemma legal_after {v x : V} {a c : Fin k} (hv : s v = none) :
    LegalMove G (update s v (some c)) x a ↔
      LegalMove G s x a ∧ x ≠ v ∧ (G.Adj x v → a ≠ c) := by
  by_cases xv : x = v
  · subst x
    simp [LegalMove]
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨⟨by simpa [update_of_ne xv] using hx, fun y hy => ?_⟩, xv, ?_⟩
    · by_cases yv : y = v
      · subst y
        simp [hv]
      simpa [update_of_ne yv] using h y hy
    · intro edge eq
      apply h v edge
      simp [eq]
  · rintro ⟨⟨hx,h⟩,_,d⟩
    refine ⟨by simp [update_of_ne xv,hx], fun y hy => ?_⟩
    by_cases yv : y = v
    · subst y
      simp [(d hy).symm]
    simpa [update_of_ne yv] using h y hy

lemma spent_after (full : ∀ c, ∃ x, s x = some c)
    {v : V} (hv : s v = none) (a : Fin k) :
    ∀ c, ∃ x, update s v (some a) x = some c := by
  intro c
  obtain ⟨x,hx⟩ := full c
  have ne : x ≠ v := by rintro rfl; simp [hv] at hx
  exact ⟨x, by rwa [update_of_ne ne]⟩

lemma colored_step {v : V} {c : Fin k}
    (proper : ∀ i j a, G.Adj i j → s i = some a → s j ≠ some a)
    (move : LegalMove G s v c) :
    ∀ i j a, G.Adj i j → update s v (some c) i = some a → update s v (some c) j ≠ some a := by
  intro i j a ij hi hj
  by_cases h : i = v
  · subst i
    have eq := Option.some.inj ((update_self v _ s).symm.trans hi)
    rw [update_of_ne ij.ne.symm, ← eq] at hj
    exact move.2 j ij hj
  rw [update_of_ne h] at hi
  by_cases g : j = v
  · subst j
    have eq := Option.some.inj ((update_self v _ s).symm.trans hj)
    exact move.2 i ij.symm (eq.symm ▸ hi)
  exact proper i j a ij hi (by rwa [update_of_ne g] at hj)

omit [DecidableEq V] in
lemma guide
    (blank : ∀ x, s x = none ↔ t x = none)
    (proper : ∀ i j a, G.Adj i j → t i = some a → t j ≠ some a)
    (keep : ∀ x a, LegalMove G s x a →
      (∀ p, s p = some a → ¬ G.neighborSet x ⊆ G.neighborSet p) → LegalMove G t x (e a))
    {v : V} {c : Fin k} (h : LegalMove G s v c) :
    ∃ d, LegalMove G t v d ∧ (d = e c ∨
      ∃ p, s p = some c ∧ t p = some d ∧ G.neighborSet v ⊆ G.neighborSet p) := by
  classical
  by_cases live : ∀ p, s p = some c → ¬ G.neighborSet v ⊆ G.neighborSet p
  · exact ⟨_,keep v c h live,.inl rfl⟩
  push Not at live
  obtain ⟨p,hp,sub⟩ := live
  cases real : t p with
  | none => have := (blank p).mpr real; simp [hp] at this
  | some d =>
    refine ⟨d, ⟨(blank v).mp h.1, fun y edge e' => ?_⟩, .inr ⟨p,hp,real,sub⟩⟩
    exact proper p y d (sub edge) real e'

/-- One real and one simulated move at v. If the real color is an
extra option at v, it cannot be wanted by a simulated neighbour.
If we substitute c, the path condition keeps that fact true. -/
lemma advance
    (blank : ∀ x, s x = none ↔ t x = none)
    (keep : ∀ x a, LegalMove G s x a →
      (∀ p, s p = some a → ¬ G.neighborSet x ⊆ G.neighborSet p) → LegalMove G t x (e a))
    (cross : ∀ x y a, G.Adj x y → LegalMove G s x a →
      (∀ p, s p = some a → ¬ G.neighborSet x ⊆ G.neighborSet p) →
      LegalMove G t y (e a) → LegalMove G s y a)
    {v : V} {c : Fin k} {d : Fin K}
    (sim : LegalMove G s v c) (real : LegalMove G t v d)
    (choose : ∀ x a, G.Adj x v → LegalMove G s x a →
      (∀ p, s p = some a → ¬ G.neighborSet x ⊆ G.neighborSet p) → e a = d → a = c)
    (path : d = e c ∨ ∀ y z, LegalMove G s y c → LegalMove G s z c →
      G.Adj v y → G.Adj y z → z ≠ v → G.Adj v z ∨ G.neighborSet z ⊆ G.neighborSet v) :
    (∀ x, update s v (some c) x = none ↔ update t v (some d) x = none) ∧
    (∀ x a, LegalMove G (update s v (some c)) x a →
      (∀ p, update s v (some c) p = some a → ¬ G.neighborSet x ⊆ G.neighborSet p) →
      LegalMove G (update t v (some d)) x (e a)) ∧
    (∀ x y a, G.Adj x y → LegalMove G (update s v (some c)) x a →
      (∀ p, update s v (some c) p = some a → ¬ G.neighborSet x ⊆ G.neighborSet p) →
      LegalMove G (update t v (some d)) y (e a) →
      LegalMove G (update s v (some c)) y a) := by
  have prior (x a) (live : ∀ p, update s v (some c) p = some a →
      ¬ G.neighborSet x ⊆ G.neighborSet p) :
      ∀ p, s p = some a → ¬ G.neighborSet x ⊆ G.neighborSet p := by
    intro p hp
    have ne : p ≠ v := by rintro rfl; simp [sim.1] at hp
    exact live p (by rwa [update_of_ne ne])
  refine ⟨fun x => ?_, fun x a ha live => ?_, fun x y a xy hx live hy => ?_⟩
  · by_cases h : x = v
    · simp [h]
    simp [update_of_ne h, blank x]
  · obtain ⟨old,xv,ban⟩ := (legal_after sim.1).mp ha
    refine (legal_after real.1).mpr ⟨keep x a old (prior x a live), xv, fun edge ed => ?_⟩
    exact ban edge (choose x a edge old (prior x a live) ed)
  · obtain ⟨ox,xv,bx⟩ := (legal_after sim.1).mp hx
    obtain ⟨oy,yv,by'⟩ := (legal_after real.1).mp hy
    have m := cross x y a xy ox (prior x a live) oy
    refine (legal_after sim.1).mpr ⟨m, yv, fun yv' ac => ?_⟩
    subst a
    rcases path with h|h
    · exact by' yv' h.symm
    · rcases h y x m ox yv'.symm xy.symm xv with edge|dom
      · exact bx edge.symm rfl
      · exact live v (update_self _ _ _) dom

/-- Positions after all old colors have been used. The last invariant
reflects a real option back into the smaller game only when it could
block a legal simulated option of a neighbour. -/
lemma spent
    (pick : ∀ (s : V → Option (Fin k)), (∀ c, ∃ x, s x = some c) →
      AliceWinsFrom G k .bob s → ∀ v, s v = none →
        ∃ c, LegalMove G s v c ∧ ∀ y z, LegalMove G s y c → LegalMove G s z c →
          G.Adj v y → G.Adj y z → z ≠ v → G.Adj v z ∨ G.neighborSet z ⊆ G.neighborSet v)
    {turn : Player} (win : AliceWinsFrom G k turn s)
    (full : ∀ c, ∃ x, s x = some c)
    (proper : ∀ i j a, G.Adj i j → t i = some a → t j ≠ some a)
    (blank : ∀ x, s x = none ↔ t x = none)
    (keep : ∀ x a, LegalMove G s x a →
      (∀ p, s p = some a → ¬ G.neighborSet x ⊆ G.neighborSet p) → LegalMove G t x (e a))
    (cross : ∀ x y a, G.Adj x y → LegalMove G s x a →
      (∀ p, s p = some a → ¬ G.neighborSet x ⊆ G.neighborSet p) →
      LegalMove G t y (e a) → LegalMove G s y a) :
    AliceWinsFrom G K turn t := by
  classical
  induction win generalizing t with
  | complete p s hs =>
    apply AliceWinsFrom.complete
    intro v
    obtain ⟨a,ha⟩ := hs v
    cases h : t v with
    | none => have := (blank v).mpr h; simp [ha] at this
    | some d => exact ⟨d,rfl⟩
  | alice s ok v c move _ ih =>
    obtain ⟨d,actual,h⟩ := guide blank proper keep move
    apply AliceWinsFrom.alice _ _ v d actual
    · have ch : ∀ x a, G.Adj x v → LegalMove G s x a →
          (∀ p, s p = some a → ¬ G.neighborSet x ⊆ G.neighborSet p) → e a = d → a = c := by
        intro x a edge hx live eq
        rcases h with hd|⟨p,_,hp,dom⟩
        · exact e.injective (eq.trans hd)
        · have xp : G.Adj p x := dom edge.symm
          exact ((keep x a hx live).2 p xp.symm (hp.trans (congrArg some eq.symm))).elim
      obtain ⟨b,kp,cr⟩ := advance blank keep cross move actual ch (by
        rcases h with h|⟨p,hp,_,dom⟩
        · exact .inl h
        · right
          intro y z hy _ vy _ _
          have py : G.Adj p y := dom vy
          exact (hy.2 p py.symm hp).elim)
      exact ih (spent_after full move.1 c) (colored_step proper actual) b kp cr
    · intro x hx
      obtain ⟨a,h⟩ := ok x ((blank x).mpr hx)
      exact (guide blank proper keep h).imp fun _ => And.left
  | bob s ok ws ih =>
    refine AliceWinsFrom.bob _ (fun x hx => ?_) (fun v d real => ?_)
    · obtain ⟨a,h⟩ := ok x ((blank x).mpr hx)
      exact (guide blank proper keep h).imp fun _ => And.left
    · have respond (c : Fin k) (move : LegalMove G s v c)
          (ch : ∀ a, e a = d → LegalMove G s v a → a = c)
          (path : d = e c ∨ ∀ y z, LegalMove G s y c → LegalMove G s z c →
            G.Adj v y → G.Adj y z → z ≠ v → G.Adj v z ∨ G.neighborSet z ⊆ G.neighborSet v) :
          AliceWinsFrom G K .alice (update t v (some d)) := by
        obtain ⟨b,kp,cr⟩ := advance blank keep cross move real
          (fun x a edge hx live eq =>
            ch a eq (cross x v a edge hx live (eq.symm ▸ real))) path
        exact ih v c move (spent_after full move.1 c) (colored_step proper real) b kp cr
      by_cases matchable : ∃ c, e c = d ∧ LegalMove G s v c
      · obtain ⟨c,hc,m⟩ := matchable
        exact respond c m (fun _ h _ => e.injective (h.trans hc.symm)) (.inl hc.symm)
      obtain ⟨c,m,safe⟩ := pick s full (.bob _ ok ws) v ((blank v).mpr real.1)
      exact respond c m (fun a ha h => (matchable ⟨a,ha,h⟩).elim) (.inr safe)

omit [DecidableEq V] in
lemma mapped (x : V) (c : Fin k) :
    LegalMove G (Option.map e ∘ s) x (e c) ↔ LegalMove G s x c := by
  have eq (y : V) : Option.map e (s y) = some (e c) ↔ s y = some c := by
    cases s y <;> simp
  simp [LegalMove, eq]

lemma paint_map (v : V) (c : Fin k) :
    update (Option.map e ∘ s) v (some (e c)) = Option.map e ∘ update s v (some c) := by
  ext x
  by_cases h : x = v
  · simp [h]
  simp [update_of_ne h]

omit [DecidableEq V] in
/-- A previously unused color lets us reset its image to Bob's choice. -/
lemma assign (d : Fin K) (out : ∀ c, e c ≠ d) (a : Fin k) (free : ∀ x, s x ≠ some a) :
    ∃ f : Fin k ↪ Fin K, f a = d ∧ Option.map f ∘ s = Option.map e ∘ s := by
  have inj : Injective (update e a d) := by
    intro x y h
    by_cases hx : x = a <;> by_cases hy : y = a
    · exact hx.trans hy.symm
    · simp [hx,update_of_ne hy,(out y).symm] at h
    · simp [hy,update_of_ne hx,out x] at h
    · rw [update_of_ne hx, update_of_ne hy] at h
      exact e.injective h
  refine ⟨⟨update e a d,inj⟩, update_self _ _ _, ?_⟩
  funext x
  simp only [comp_apply]
  cases h : s x with
  | none => rfl
  | some b =>
    have ne : b ≠ a := by rintro rfl; exact free x h
    exact congrArg some (update_of_ne ne d (⇑e))

lemma simulate
    (pick : ∀ (s : V → Option (Fin k)), (∀ c, ∃ x, s x = some c) →
      AliceWinsFrom G k .bob s → ∀ v, s v = none →
        ∃ c, LegalMove G s v c ∧ ∀ y z, LegalMove G s y c → LegalMove G s z c →
          G.Adj v y → G.Adj y z → z ≠ v → G.Adj v z ∨ G.neighborSet z ⊆ G.neighborSet v)
    {turn : Player} (win : AliceWinsFrom G k turn s)
    (proper : ∀ i j a, G.Adj i j → s i = some a → s j ≠ some a)
    (f : Fin k ↪ Fin K) :
    AliceWinsFrom G K turn (Option.map f ∘ s) := by
  classical
  have lift {u : V → Option (Fin k)} (g : Fin k ↪ Fin K)
      (h : NoBlockedVertex G u) : NoBlockedVertex G (Option.map g ∘ u) := by
    intro v hv
    obtain ⟨c,hc⟩ := h v (by simpa using hv)
    exact ⟨_,(mapped _ _).mpr hc⟩
  induction win generalizing f with
  | complete p s hs =>
    apply AliceWinsFrom.complete
    intro v
    obtain ⟨a,ha⟩ := hs v
    exact ⟨f a,by simp [ha]⟩
  | alice s ok v c move _ ih =>
    refine AliceWinsFrom.alice _ (lift f ok) v (f c) ((mapped v c).mpr move) ?_
    rw [paint_map]
    exact ih (colored_step proper move) f
  | bob s ok ws ih =>
    by_cases h : ∀ c, ∃ x, s x = some c
    · exact spent (e := f) pick (.bob _ ok ws) h (by
        intro i j a ij hi hj
        cases h1 : s i <;> cases h2 : s j <;> simp [h1,h2] at hi hj
        exact proper i j _ ij h1 (by rw [h2, f.injective (hi.trans hj.symm)])) (by simp)
        (fun x a ha _ => (mapped x a).mpr ha) (fun _ y a _ _ _ hy => (mapped y a).mp hy)
    push Not at h
    obtain ⟨a,free⟩ := h
    refine AliceWinsFrom.bob _ (lift f ok) (fun v d real => ?_)
    by_cases found : ∃ c, f c = d
    · obtain ⟨c,rfl⟩ := found
      rw [paint_map]
      exact ih v c ((mapped v c).mp real) (colored_step proper ((mapped v c).mp real)) f
    push Not at found
    obtain ⟨g,rfl,eq⟩ := assign d found a free
    rw [← eq] at real ⊢
    rw [paint_map]
    exact ih v a ((mapped v a).mp real) (colored_step proper ((mapped v a).mp real)) g

lemma alternative (win : AliceWinsFrom G k .bob s) {v y : V} {c : Fin k}
    (m : LegalMove G s v c) (n : LegalMove G s y c) (vy : G.Adj v y) :
    ∃ d, LegalMove G s v d ∧ d ≠ c := by
  cases win with
  | complete _ _ all =>
    obtain ⟨a,h⟩ := all v
    simp [m.1] at h
  | bob _ _ ws =>
    obtain ⟨d,move⟩ := ready (ws y c n) v (by rw [update_of_ne vy.ne, m.1])
    obtain ⟨old,_,diff⟩ := (legal_after n.1).mp move
    exact ⟨d,old,diff vy⟩

/-- A static necessary obstruction to failure of the simulation. -/
lemma obstruction (fail : ¬ (∀ (s : V → Option (Fin k)), (∀ c, ∃ x, s x = some c) →
      AliceWinsFrom G k .bob s → ∀ v, s v = none →
        ∃ c, LegalMove G s v c ∧ ∀ y z, LegalMove G s y c → LegalMove G s z c →
          G.Adj v y → G.Adj y z → z ≠ v → G.Adj v z ∨ G.neighborSet z ⊆ G.neighborSet v)) :
    ∃ v y z u w a b : V,
      G.Adj v y ∧ G.Adj y z ∧ z ≠ v ∧ ¬G.Adj v z ∧ ¬G.neighborSet z ⊆ G.neighborSet v ∧
      G.Adj v u ∧ G.Adj u w ∧ w ≠ v ∧ ¬G.Adj v w ∧ ¬G.neighborSet w ⊆ G.neighborSet v ∧
      a ≠ b ∧ a ∉ ({v,y,z,u,w} : Finset V) ∧ b ∉ ({v,y,z,u,w} : Finset V) ∧
      ¬G.Adj v a ∧ ¬G.Adj y a ∧ ¬G.Adj z a ∧ ¬G.Adj v b ∧ ¬G.Adj u b ∧ ¬G.Adj w b := by
  classical
  push Not at fail
  obtain ⟨s,full,win,v,blank,bad⟩ := fail
  obtain ⟨c,m⟩ := ready win v blank
  obtain ⟨y,z,my,mz,vy,yz,zv,vz,sub⟩ := bad c m
  obtain ⟨d,n,ne⟩ := alternative win m my vy
  obtain ⟨u,w,nu,nw,vu,uw,wv,vw,sub'⟩ := bad d n
  obtain ⟨a,ha⟩ := full c
  obtain ⟨b,hb⟩ := full d
  have outside (p : V) (hit : s p ≠ none) : p ∉ ({v,y,z,u,w} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl|rfl|rfl|rfl|rfl)
    · exact hit blank
    · exact hit my.1
    · exact hit mz.1
    · exact hit nu.1
    · exact hit nw.1
  have ab : a ≠ b := by rintro rfl; exact ne (Option.some.inj (hb.symm.trans ha))
  refine ⟨v,y,z,u,w,a,b,vy,yz,zv,vz,?_,vu,uw,wv,vw,?_,ab,
    outside a (by simp [ha]),outside b (by simp [hb]),
    fun h => m.2 a h ha,fun h => my.2 a h ha,fun h => mz.2 a h ha,
    fun h => n.2 b h hb,fun h => nu.2 b h hb,fun h => nw.2 b h hb⟩
  · exact sub
  · exact sub'

theorem necessary {k K : ℕ} (le : k ≤ K)
    (old : AliceWinsFrom G k .alice (fun _ => none))
    (bad : ¬ AliceWinsFrom G K .alice (fun _ => none)) :
    ∃ v y z u w a b : V,
      G.Adj v y ∧ G.Adj y z ∧ z ≠ v ∧ ¬G.Adj v z ∧ ¬G.neighborSet z ⊆ G.neighborSet v ∧
      G.Adj v u ∧ G.Adj u w ∧ w ≠ v ∧ ¬G.Adj v w ∧ ¬G.neighborSet w ⊆ G.neighborSet v ∧
      a ≠ b ∧ a ∉ ({v,y,z,u,w} : Finset V) ∧ b ∉ ({v,y,z,u,w} : Finset V) ∧
      ¬G.Adj v a ∧ ¬G.Adj y a ∧ ¬G.Adj z a ∧ ¬G.Adj v b ∧ ¬G.Adj u b ∧ ¬G.Adj w b := by
  apply obstruction (k := k)
  intro pick
  apply bad
  exact simulate pick old (by simp) (Fin.castLEEmb le)

/-- Every counterexample has a vertex in two different independent triples. -/
theorem triples (le : k ≤ K) (old : AliceWinsFrom G k .alice (fun _ => none))
    (bad : ¬ AliceWinsFrom G K .alice (fun _ => none)) :
    ∃ v a z b w : V, a ≠ v ∧ z ≠ v ∧ a ≠ z ∧ b ≠ v ∧ w ≠ v ∧ b ≠ w ∧
      a ≠ b ∧ a ≠ w ∧ b ≠ z ∧
      ¬G.Adj v a ∧ ¬G.Adj v z ∧ ¬G.Adj z a ∧
      ¬G.Adj v b ∧ ¬G.Adj v w ∧ ¬G.Adj w b := by
  obtain ⟨v,_,z,_,w,a,b,_,_,zv,vz,_,_,_,wv,vw,_,ab,ha,hb,va,_,za,vb,_,wb⟩ :=
    necessary le old bad
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
  exact ⟨v,a,z,b,w,ha.1,zv,ha.2.2.1,hb.1,wv,hb.2.2.2.2,ab,ha.2.2.2.2,hb.2.2.1,
    va,vz,za,vb,vw,wb⟩

/-- In particular the question has a positive answer for complements of
triangle-free graphs. -/
theorem alpha_two
    (h : ∀ v a z : V, a ≠ v → z ≠ v → a ≠ z → ¬G.Adj v a → ¬G.Adj v z → G.Adj z a)
    (le : k ≤ K) (win : AliceWinsFrom G k .alice (fun _ => none)) :
    AliceWinsFrom G K .alice (fun _ => none) := by
  by_contra bad
  obtain ⟨v,a,z,_,_,av,zv,az,_,_,_,_,_,_,va,vz,za,_⟩ := triples le win bad
  exact za (h v a z av zv az va vz)

/-- Every counterexample has a vertex with four different non-neighbours
other than itself, also when the two paths have the same endpoints. -/
theorem four_missing (le : k ≤ K) (old : AliceWinsFrom G k .alice (fun _ => none))
    (bad : ¬ AliceWinsFrom G K .alice (fun _ => none)) :
    ∃ v : V, ∃ F : Finset V, F.card = 4 ∧ ∀ x ∈ F, x ≠ v ∧ ¬G.Adj v x := by
  obtain ⟨v,_,z,_,w,a,b,_,_,zv,vz,sub,_,_,wv,vw,_,ab,ha,hb,va,_,za,vb,_,wb⟩ :=
    necessary le old bad
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
  obtain ⟨r,rv,ra,rb,rz,vr⟩ : ∃ r, r ≠ v ∧ a ≠ r ∧ b ≠ r ∧ z ≠ r ∧ ¬G.Adj v r := by
    by_cases eq : z = w
    · subst w
      obtain ⟨r,zr,vr⟩ := Set.not_subset.mp sub
      change G.Adj z r at zr
      exact ⟨r,fun e => vz (e ▸ zr.symm), fun e => za (e.symm ▸ zr),
        fun e => wb (e.symm ▸ zr), zr.ne, vr⟩
    · exact ⟨w,wv,ha.2.2.2.2,hb.2.2.2.2,eq,vw⟩
  refine ⟨v,{a,b,z,r},?_,?_⟩
  · simp [ab,ra,rb,rz,ha.2.2.1,hb.2.2.1]
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro x (rfl|rfl|rfl|rfl)
    · exact ⟨ha.1,va⟩
    · exact ⟨hb.1,vb⟩
    · exact ⟨zv,vz⟩
    · exact ⟨rv,vr⟩

/-- A further consequence. Deleting one arbitrary vertex to leave a
complete multipartite graph is enough. The parts can be represented
by any labels, including the vertices themselves. -/
theorem one_exception (p : V) (part : V → V)
    (h : ∀ i j : V, i ≠ p → j ≠ p → (G.Adj i j ↔ part i ≠ part j))
    (le : k ≤ K) (old : AliceWinsFrom G k .alice (fun _ => none)) :
    AliceWinsFrom G K .alice (fun _ => none) := by
  have iso (v y z a : V) (vy : G.Adj v y) (yz : G.Adj y z)
      (zv : z ≠ v) (sub : ¬G.neighborSet z ⊆ G.neighborSet v)
      (va : ¬G.Adj v a) (ya : ¬G.Adj y a) (za : ¬G.Adj z a) : a = p := by
    by_contra ap
    have eq (i) (ip : i ≠ p) (ia : ¬G.Adj i a) : part i = part a :=
      not_ne_iff.mp (fun ne => ia ((h i a ip ap).mpr ne))
    by_cases yp : y = p
    · subst y
      have vp := vy.ne
      have zp := yz.ne.symm
      have parts := (eq v vp va).trans (eq z zp za).symm
      apply sub
      intro x zx
      by_cases xp : x = p
      · subst x; exact vy
      exact (h v x vp xp).mpr (by rw [parts]; exact (h z x zp xp).mp zx)
    by_cases vp : v = p
    · have zp : z ≠ p := fun e => zv (e.trans vp.symm)
      exact (h y z yp zp).mp yz ((eq y yp ya).trans (eq z zp za).symm)
    exact (h v y vp yp).mp vy ((eq v vp va).trans (eq y yp ya).symm)
  by_contra bad
  obtain ⟨v,y,z,u,w,a,b,vy,yz,zv,_,sz,vu,uw,wv,_,sw,ab,_,_,va,ya,za,vb,ub,wb⟩ :=
    necessary le old bad
  exact ab ((iso v y z a vy yz zv sz va ya za).trans
    (iso v u w b vu uw wv sw vb ub wb).symm)

/-- Relabel a board to put both branches on standard finite sets. -/
lemma transfer {X : Type*} [DecidableEq X] (f : X ≃ V) {turn : Player}
    (win : AliceWinsFrom G k turn s) :
    AliceWinsFrom (G.comap f) k turn (s ∘ f) := by
  have move {s : V → Option (Fin k)} {x : X} {c : Fin k} :
      LegalMove (G.comap f) (s ∘ f) x c ↔ LegalMove G s (f x) c := by
    exact and_congr_right' ⟨fun b y => by
      obtain ⟨z,rfl⟩ := f.surjective y
      exact b z, fun b y => b (f y)⟩
  have upd (s : V → Option (Fin k)) (x : X) (c : Fin k) :
      update (s ∘ f) x (some c) = update s (f x) (some c) ∘ f := by
    funext y
    by_cases h : y = x
    · simp [h]
    simp [update_of_ne h,update_of_ne (f.injective.ne h)]
  have ok {s : V → Option (Fin k)} (h : NoBlockedVertex G s) :
      NoBlockedVertex (G.comap f) (s ∘ f) := by
    intro x hx
    obtain ⟨c,m⟩ := h (f x) hx
    exact ⟨c,move.mpr m⟩
  induction win with
  | complete p _ h => exact .complete p _ (fun i => h (f i))
  | alice s h v c m _ ih =>
    obtain ⟨x,rfl⟩ := f.surjective v
    exact .alice _ (ok h) x c (move.mpr m) (by rwa [upd])
  | bob s h _ ih =>
    refine .bob _ (ok h) (fun x c m => ?_)
    rw [upd]
    exact ih (f x) c (move.mp m)

/-- Two colors can witness paths with a common pair of endpoints. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ),
    (∃ v y z u w a b : Fin n, z = w ∧
      G.Adj v y ∧ G.Adj y z ∧ z ≠ v ∧ ¬G.Adj v z ∧ ¬G.neighborSet z ⊆ G.neighborSet v ∧
      G.Adj v u ∧ G.Adj u w ∧ w ≠ v ∧ ¬G.Adj v w ∧ ¬G.neighborSet w ⊆ G.neighborSet v ∧
      a ≠ b ∧ a ∉ ({v,y,z,u,w} : Finset (Fin n)) ∧ b ∉ ({v,y,z,u,w} : Finset (Fin n)) ∧
      ¬G.Adj v a ∧ ¬G.Adj y a ∧ ¬G.Adj z a ∧ ¬G.Adj v b ∧ ¬G.Adj u b ∧ ¬G.Adj w b) →
    AliceWinsFrom G k .alice (fun _ => none) →
    AliceWinsFrom G (k+1) .alice (fun _ => none)

/-- Paths from a single vertex to two different endpoints. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ),
    (∃ v y z u w a b : Fin n, z ≠ w ∧
      G.Adj v y ∧ G.Adj y z ∧ z ≠ v ∧ ¬G.Adj v z ∧ ¬G.neighborSet z ⊆ G.neighborSet v ∧
      G.Adj v u ∧ G.Adj u w ∧ w ≠ v ∧ ¬G.Adj v w ∧ ¬G.neighborSet w ⊆ G.neighborSet v ∧
      a ≠ b ∧ a ∉ ({v,y,z,u,w} : Finset (Fin n)) ∧ b ∉ ({v,y,z,u,w} : Finset (Fin n)) ∧
      ¬G.Adj v a ∧ ¬G.Adj y a ∧ ¬G.Adj z a ∧ ¬G.Adj v b ∧ ¬G.Adj u b ∧ ¬G.Adj w b) →
    AliceWinsFrom G k .alice (fun _ => none) →
    AliceWinsFrom G (k+1) .alice (fun _ => none)

theorem main : H1 → H2 → type_of% @OMA.S_wp_vertex_coloring_game.main := by
  intro h1 h2 V _ _ G k win
  let _ := Fintype.ofFinite V
  let f := (Fintype.equivFin V).symm
  have start := transfer f win
  have next : AliceWinsFrom (G.comap f) (k+1) .alice (fun _ => none) := by
    by_contra bad
    obtain ⟨v,y,z,u,w,a,b,obs⟩ := necessary (Nat.le_succ k) start bad
    by_cases e : z = w
    · exact bad (h1 _ _ k ⟨v,y,z,u,w,a,b,e,obs⟩ start)
    · exact bad (h2 _ _ k ⟨v,y,z,u,w,a,b,e,obs⟩ start)
  have idG : (G.comap f).comap f.symm = G := by
    ext
    simp
  have last := transfer f.symm next
  rw [idG] at last
  exact last

end OMA.R_wp_vertex_coloring_game_R2
