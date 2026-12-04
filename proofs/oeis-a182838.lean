import OMAStatements.S_oeis_a182838

namespace OMA.S_oeis_a182838

abbrev pe (p q : Vertex) : Edge := {p,q}
abbrev F (n : ℕ) := stages false (n+1)
abbrev Q (n : ℕ) := stages true n
abbrev seed : Edge := pe (0,0) (0,1)

def permitted (p q : Vertex) : Prop :=
  0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ (p.1 ≠ 0 ∨ q.1 ≠ 0)

def tip (s : Finset Edge) (p : Vertex) : Prop := (s.filter (fun e => p ∈ e)).card = 1

lemma net_iff (p q : Vertex) : q ∈ netNeighbors p ↔
    (q.1 = p.1 ∧ (p.2 % 2 = 0 ∧ q.2 = p.2 + 1 ∨ p.2 % 2 = 1 ∧ q.2 = p.2 - 1)) ∨
    ((q.1 = p.1 - 1 ∨ q.1 = p.1 + 1) ∧
      (p.2 % 2 = 0 ∧ q.2 = p.2 - 1 ∨ p.2 % 2 = 1 ∧ q.2 = p.2 + 1)) := by
  obtain ⟨px,py⟩ := p
  obtain ⟨qx,qy⟩ := q
  simp only [netNeighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  split <;> omega

lemma net_sym (p q : Vertex) : q ∈ netNeighbors p ↔ p ∈ netNeighbors q := by
  rw [net_iff, net_iff]
  omega

lemma net_ne {p q : Vertex} (h : q ∈ netNeighbors p) : p ≠ q := by
  rw [net_iff] at h
  rintro rfl
  omega

lemma tip_iff (s : Finset Edge) (p : Vertex) : tip s p ↔
    ∃ e ∈ s, p ∈ e ∧ ∀ f ∈ s, p ∈ f → f = e := by
  simp only [tip, Finset.card_eq_one]
  constructor
  · rintro ⟨e, he⟩
    have h : e ∈ s.filter (fun e => p ∈ e) := by rw [he]; simp
    obtain ⟨hs, hp⟩ := Finset.mem_filter.mp h
    exact ⟨e, hs, hp, fun f hf hpf => Finset.mem_singleton.mp (he ▸ Finset.mem_filter.mpr ⟨hf,hpf⟩)⟩
  · rintro ⟨e, he, hp, hu⟩
    refine ⟨e, Finset.ext fun f => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => hu _ h.1 h.2, fun h => h.symm ▸ ⟨he,hp⟩⟩

lemma tip_mem {s : Finset Edge} {p : Vertex} (h : tip s p) : ∃ e ∈ s, p ∈ e := by
  obtain ⟨e,he,hp,_⟩ := (tip_iff ..).mp h
  exact ⟨e,he,hp⟩

lemma mem_grow_any (b : Bool) (s : Finset Edge) (e : Edge) : e ∈ grow b s ↔
    e ∈ s ∨ ∃ p q, tip s p ∧ q ∈ netNeighbors p ∧ (b = false ∨ permitted p q) ∧ pe p q = e := by
  simp only [grow, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image,
    tip, permitted]
  constructor
  · rintro (h | ⟨p, ⟨_, hp⟩, q, ⟨hq, _, hb⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨p,q,hp,hq,hb,rfl⟩
  · rintro (h | ⟨p,q,hp,hq,hb,rfl⟩)
    · exact Or.inl h
    · by_cases he : pe p q ∈ s
      · exact Or.inl he
      · obtain ⟨f,hf,hpf⟩ := tip_mem hp
        exact Or.inr ⟨p, ⟨⟨f,hf,hpf⟩,hp⟩, q, ⟨hq,he,hb⟩, rfl⟩

lemma pe_swap (p q : Vertex) : pe p q = pe q p := by
  ext x
  simp [or_comm]

lemma pe_match {p q r s : Vertex} (h : pe p q = pe r s) (hne : p ≠ q) :
    (p = r ∧ q = s) ∨ (p = s ∧ q = r) := by
  have hp : p ∈ pe r s := h ▸ (by simp : p ∈ pe p q)
  have hq : q ∈ pe r s := h ▸ (by simp : q ∈ pe p q)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with hp | hp <;> rcases hq with hq | hq <;> aesop

lemma perm_sym (p q : Vertex) : permitted p q ↔ permitted q p := by
  unfold permitted
  tauto

lemma mem_grow_pair (b : Bool) (s : Finset Edge) {p q : Vertex}
    (hn : q ∈ netNeighbors p) (hb : b = false ∨ permitted p q) :
    pe p q ∈ grow b s ↔ pe p q ∈ s ∨ tip s p ∨ tip s q := by
  rw [mem_grow_any]
  constructor
  · rintro (h | ⟨r,t,hr,hn',_,he⟩)
    · exact Or.inl h
    · rcases pe_match he (net_ne hn') with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> tauto
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr ⟨p,q,h,hn,hb,rfl⟩
    · exact Or.inr ⟨q,p,h,(net_sym ..).mp hn,hb.imp_right ((perm_sym ..).mp),pe_swap ..⟩

lemma stages_step (b : Bool) (n : ℕ) : stages b (n + 1 + 1) = grow b (stages b (n+1)) := by
  simp [stages]

lemma F0 : F 0 = {seed} := rfl

lemma F1 : F 1 = {seed, pe (0,1) (1,2), pe (0,1) (-1,2), pe (0,0) (1,-1), pe (0,0) (-1,-1)} := by decide

lemma Fstep (n : ℕ) : F (n+1) = grow false (F n) := stages_step false n

lemma Fmono (n m : ℕ) (h : n ≤ m) : F n ⊆ F m := by
  induction m with
  | zero => simp [show n = 0 by omega]
  | succ m ih =>
    by_cases h' : n ≤ m
    · exact fun e he => Fstep m ▸ (mem_grow_any ..).mpr (Or.inl (ih h' he))
    · simp [show n = m+1 by omega]

lemma seed_mem (n : ℕ) : seed ∈ F n := Fmono 0 n (by omega) (by rw [F0]; simp)

def good (b : Bool) (e : Edge) : Prop :=
  ∃ p q, e = pe p q ∧ q ∈ netNeighbors p ∧ (b = false ∨ permitted p q)

lemma stage_good (b : Bool) (n : ℕ) {e : Edge} (h : e ∈ stages b n) : good b e := by
  induction n with
  | zero => simp [stages] at h
  | succ n ih =>
    cases n with
    | zero =>
      cases b
      · change e ∈ ({seed} : Finset Edge) at h
        obtain rfl := Finset.mem_singleton.mp h
        exact ⟨(0,0),(0,1),rfl,by decide,Or.inl rfl⟩
      · change e ∈ ({pe (0,1) (1,2)} : Finset Edge) at h
        obtain rfl := Finset.mem_singleton.mp h
        exact ⟨(0,1),(1,2),rfl,by decide,Or.inr (by unfold permitted; decide)⟩
    | succ n =>
      rw [stages_step, mem_grow_any] at h
      rcases h with h | ⟨p,q,_,hn,hb,rfl⟩
      · exact ih h
      · exact ⟨p,q,rfl,hn,hb⟩

lemma good_at {b : Bool} {e : Edge} {p : Vertex} (h : good b e) (hp : p ∈ e) :
    ∃ q, e = pe p q ∧ q ∈ netNeighbors p ∧ (b = false ∨ permitted p q) := by
  obtain ⟨r,q,rfl,hn,hb⟩ := h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact ⟨q,rfl,hn,hb⟩
  · exact ⟨r,pe_swap ..,(net_sym ..).mp hn,hb.imp_right ((perm_sym ..).mp)⟩

def rx : Vertex ≃ Vertex where
  toFun p := (-p.1,p.2)
  invFun p := (-p.1,p.2)
  left_inv p := by simp
  right_inv p := by simp

def ry : Vertex ≃ Vertex where
  toFun p := (p.1,1-p.2)
  invFun p := (p.1,1-p.2)
  left_inv p := by simp
  right_inv p := by simp

lemma mem_congr (f : Vertex ≃ Vertex) (p : Vertex) (e : Edge) :
    f p ∈ f.finsetCongr e ↔ p ∈ e := by simp

lemma pe_congr (f : Vertex ≃ Vertex) (p q : Vertex) :
    f.finsetCongr (pe p q) = pe (f p) (f q) := by simp

def netAuto (f : Vertex ≃ Vertex) : Prop :=
  ∀ p q, q ∈ netNeighbors p ↔ f q ∈ netNeighbors (f p)

lemma auto_rx : netAuto rx := by
  intro p q
  rw [net_iff, net_iff]
  dsimp [rx]
  omega

lemma auto_ry : netAuto ry := by
  intro p q
  rw [net_iff, net_iff]
  dsimp [ry]
  omega

lemma tip_congr (f : Vertex ≃ Vertex) {s : Finset Edge}
    (h : ∀ e, e ∈ s ↔ f.finsetCongr e ∈ s) (p : Vertex) :
    tip s p ↔ tip s (f p) := by
  have he : (s.filter (fun e => p ∈ e)).card = (s.filter (fun e => f p ∈ e)).card :=
    Finset.card_equiv f.finsetCongr (fun e => by simp only [Finset.mem_filter, ← h e, mem_congr])
  simp only [tip, he]

lemma Fcongr (f : Vertex ≃ Vertex) (ha : netAuto f) (hs : f.finsetCongr seed = seed)
    (n : ℕ) (e : Edge) : e ∈ F n ↔ f.finsetCongr e ∈ F n := by
  induction n generalizing e with
  | zero =>
    simp only [F0, Finset.mem_singleton]
    calc
      e = seed ↔ f.finsetCongr e = f.finsetCongr seed := f.finsetCongr.injective.eq_iff.symm
      _ ↔ _ := by rw [hs]
  | succ n ih =>
    simp only [Fstep, mem_grow_any, true_or, true_and]
    constructor
    · rintro (h | ⟨p,q,hp,hq,rfl⟩)
      · exact Or.inl ((ih _).mp h)
      · exact Or.inr ⟨f p,f q,(tip_congr f ih p).mp hp,(ha ..).mp hq,(pe_congr ..).symm⟩
    · rintro (h | ⟨r,t,hr,ht,he⟩)
      · exact Or.inl ((ih _).mpr h)
      · obtain ⟨p,rfl⟩ := f.surjective r
        obtain ⟨q,rfl⟩ := f.surjective t
        exact Or.inr ⟨p,q,(tip_congr f ih p).mpr hr,(ha ..).mpr ht,
          f.finsetCongr.injective ((pe_congr ..).trans he)⟩

lemma F_rx (n : ℕ) (e : Edge) : e ∈ F n ↔ rx.finsetCongr e ∈ F n := by
  apply Fcongr rx auto_rx _ n e
  rw [pe_congr]
  rfl

lemma F_ry (n : ℕ) (e : Edge) : e ∈ F n ↔ ry.finsetCongr e ∈ F n := by
  apply Fcongr ry auto_ry _ n e
  rw [pe_congr]
  exact pe_swap ..

lemma net_x_inj {p q r : Vertex} (hq : q ∈ netNeighbors p) (hr : r ∈ netNeighbors p)
    (h : q.1 = r.1) : q = r := by
  apply Prod.ext h
  rw [net_iff] at hq hr
  omega

lemma axis_tip (n : ℕ) {p : Vertex} (hx : p.1 = 0) (ht : tip (F n) p) :
    ∃ q, q.1 = 0 ∧ q ∈ netNeighbors p ∧ pe p q ∈ F n := by
  obtain ⟨e,he,hp,hu⟩ := (tip_iff ..).mp ht
  obtain ⟨q,rfl,hn,_⟩ := good_at (stage_good false _ he) hp
  have hx' : rx p = p := Prod.ext (by change -p.1 = p.1; omega) rfl
  have hm := (F_rx n _).mp he
  rw [pe_congr, hx'] at hm
  have hEq := hu _ hm (by simp)
  have hq : rx q = q := by
    rcases pe_match hEq (fun h => net_ne hn (rx.injective (hx'.trans h))) with h | h
    · exact h.2
    · exact (net_ne hn h.1).elim
  exact ⟨q, by have h := congrArg Prod.fst hq; change -q.1 = q.1 at h; omega, hn, he⟩

lemma axis_only (n : ℕ) {e : Edge} (he : e ∈ F n) (hx : ∀ p ∈ e, p.1 = 0) : e = seed := by
  induction n with
  | zero => simpa [F0] using he
  | succ n ih =>
    rw [Fstep, mem_grow_any] at he
    rcases he with he | ⟨p,q,hp,hq,_,rfl⟩
    · exact ih he
    · have hxp : p.1 = 0 := hx _ (by simp)
      obtain ⟨r,hxr,hr,he⟩ := axis_tip n hxp hp
      have hqr : q = r := net_x_inj hq hr ((hx q (by simp)).trans hxr.symm)
      subst r
      exact ih he

lemma no_axis_tip (n : ℕ) (hn : 1 ≤ n) {p : Vertex} (hx : p.1 = 0) : ¬ tip (F n) p := by
  intro ht
  obtain ⟨q,hq,_,he⟩ := axis_tip n hx ht
  have hs : pe p q = seed := axis_only n he (by simp [hx,hq])
  have hp : p ∈ seed := hs ▸ (by simp : p ∈ pe p q)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  obtain ⟨e,he,hpe,hu⟩ := (tip_iff ..).mp ht
  have hs' : seed = e := hu _ (seed_mem n) (by simpa using hp)
  rcases hp with rfl | rfl
  · have h : pe (0,0) (1,-1) ∈ F n := Fmono 1 n hn (by rw [F1]; simp)
    exact (by decide : pe (0,0) (1,-1) ≠ seed) ((hu _ h (by simp)).trans hs'.symm)
  · have h : pe (0,1) (1,2) ∈ F n := Fmono 1 n hn (by rw [F1]; simp)
    exact (by decide : pe (0,1) (1,2) ≠ seed) ((hu _ h (by simp)).trans hs'.symm)

def Right (e : Edge) : Prop := (∀ p ∈ e, 0 ≤ p.1) ∧ ∃ p ∈ e, 0 < p.1
def Up (e : Edge) : Prop := ∀ p ∈ e, 1 ≤ p.2
def Cut (e : Edge) : Prop := (∃ p ∈ e, p.2 = 0) ∧ (∃ p ∈ e, p.2 = 1)
def Reg (e : Edge) : Prop := Right e ∧ ∀ p ∈ e, 0 ≤ p.2
instance (e : Edge) : Decidable (Right e) := by unfold Right; infer_instance
instance (e : Edge) : Decidable (Up e) := by unfold Up; infer_instance
instance (e : Edge) : Decidable (Cut e) := by unfold Cut; infer_instance
instance (e : Edge) : Decidable (Reg e) := by unfold Reg; infer_instance

lemma Q1 : Q 1 = (F 1).filter Reg := by rw [F1]; decide

lemma reg_pair (p q : Vertex) : Reg (pe p q) ↔ permitted p q := by
  simp [Reg, Right, permitted]
  omega

lemma quadrant_tip_interior (n : ℕ) {p : Vertex} (hx : 0 < p.1) (hy : 1 ≤ p.2) :
    tip ((F n).filter Reg) p ↔ tip (F n) p := by
  have hh : ((F n).filter Reg).filter (fun e => p ∈ e) = (F n).filter (fun e => p ∈ e) := by
    ext e
    simp only [Finset.mem_filter]
    refine ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
    obtain ⟨q,rfl,hq,_⟩ := good_at (stage_good false _ h.1) h.2
    rw [reg_pair]
    unfold permitted
    rw [net_iff] at hq
    omega
  simp only [tip, hh]

lemma quadrant_tip_to_full (n : ℕ) {p q : Vertex}
    (hn : q ∈ netNeighbors p) (hr : permitted p q) (ht : tip ((F n).filter Reg) p) :
    pe p q ∈ F n ∨ tip (F n) p := by
  by_cases h : 0 < p.1 ∧ 1 ≤ p.2
  · exact Or.inr ((quadrant_tip_interior n h.1 h.2).mp ht)
  obtain ⟨e,he,hpe⟩ := tip_mem ht
  obtain ⟨hs,hreg⟩ := Finset.mem_filter.mp he
  obtain ⟨r,rfl,hrr,_⟩ := good_at (stage_good false _ hs) hpe
  rw [reg_pair] at hreg
  have hx : q.1 = r.1 := by
    rw [net_iff] at hn hrr
    unfold permitted at hr hreg
    omega
  exact Or.inl ((net_x_inj hn hrr hx).symm ▸ hs)

lemma full_tip_to_quadrant (n : ℕ) (hk : 1 ≤ n) {p q : Vertex}
    (hn : q ∈ netNeighbors p) (hr : permitted p q) (ht : tip (F n) p) :
    tip ((F n).filter Reg) p ∨ tip ((F n).filter Reg) q := by
  have hx : 0 < p.1 := by
    have h := hr.1
    by_contra! h'
    exact no_axis_tip n hk (by omega) ht
  by_cases hy : 1 ≤ p.2
  · exact Or.inl ((quadrant_tip_interior n hx hy).mpr ht)
  have hq : q = ry p := by
    rw [net_iff] at hn
    unfold permitted at hr
    apply Prod.ext <;> dsimp [ry] <;> omega
  have hp0 : p.2 = 0 := by have h := hr.2.1; omega
  subst q
  exact Or.inr ((quadrant_tip_interior n (p := ry p) hx (by change 1 ≤ 1-p.2; omega)).mpr
    ((tip_congr ry (F_ry n) p).mp ht))

set_option maxHeartbeats 2000000 in
lemma Q_filter (n : ℕ) : Q n = (F n).filter Reg := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => exact Q1
    | succ n =>
      ext e
      by_cases hg : good true e
      · obtain ⟨p,q,rfl,hn,hb⟩ := hg
        have hr : permitted p q := hb.resolve_left (by decide)
        have hreg := (reg_pair p q).mpr hr
        rw [show Q (n+1+1) = grow true (Q (n+1)) from stages_step true n, ih,
          Fstep (n+1), mem_grow_pair true _ hn hb]
        simp only [Finset.mem_filter, mem_grow_pair false (F (n+1)) hn (Or.inl rfl), hreg, and_true]
        have hl := quadrant_tip_to_full (n+1) hn hr
        have hr' := quadrant_tip_to_full (n+1) ((net_sym ..).mp hn) ((perm_sym ..).mp hr)
        rw [pe_swap q p] at hr'
        have h1 := full_tip_to_quadrant (n+1) (by omega) hn hr
        have h2 := full_tip_to_quadrant (n+1) (by omega) ((net_sym ..).mp hn) ((perm_sym ..).mp hr)
        constructor
        · rintro (h | h | h)
          · exact Or.inl h
          · exact (hl h).imp_right Or.inl
          · exact (hr' h).imp_right Or.inr
        · rintro (h | h | h)
          · exact Or.inl h
          · exact Or.inr (h1 h)
          · exact Or.inr (or_comm.mp (h2 h))
      · constructor
        · intro h
          exact (hg (stage_good true _ h)).elim
        · intro h
          obtain ⟨he,hr⟩ := Finset.mem_filter.mp h
          obtain ⟨p,q,rfl,hn,_⟩ := stage_good false _ he
          exact (hg ⟨p,q,rfl,hn,Or.inr ((reg_pair ..).mp hr)⟩).elim

lemma symmetry_count {α : Type*} [DecidableEq α] (s : Finset α) (f : α ≃ α)
    (P C : α → Prop) [DecidablePred P] [DecidablePred C]
    (hS : ∀ e, e ∈ s ↔ f e ∈ s)
    (hp : ∀ e ∈ s, (¬P e ↔ P (f e) ∨ C e) ∧ ¬ (P (f e) ∧ C e)) :
    s.card = 2*(s.filter P).card + (s.filter C).card := by
  have h : s.filter (fun e => ¬ P e) = (s.filter (fun e => P (f e))) ∪ (s.filter C) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_union]
    by_cases he : e ∈ s
    · simpa [he] using (hp e he).1
    · simp [he]
  have hd : Disjoint (s.filter (fun e => P (f e))) (s.filter C) := by
    rw [Finset.disjoint_left]
    intro e he hc
    obtain ⟨he,he'⟩ := Finset.mem_filter.mp he
    exact (hp e he).2 ⟨he',(Finset.mem_filter.mp hc).2⟩
  have hc : (s.filter (fun e => P (f e))).card = (s.filter P).card :=
    Finset.card_equiv f (fun e => by simp only [Finset.mem_filter, ← hS e])
  have hsum := Finset.card_filter_add_card_filter_not (s := s) P
  rw [h, Finset.card_union_of_disjoint hd, hc] at hsum
  omega

lemma right_ry (e : Edge) : Right (ry.finsetCongr e) ↔ Right e := by
  unfold Right
  constructor
  · rintro ⟨h, p,hp,hx⟩
    obtain ⟨q,rfl⟩ := ry.surjective p
    exact ⟨fun p hp => h (ry p) ((mem_congr ..).mpr hp),q,(mem_congr ..).mp hp,hx⟩
  · rintro ⟨h,p,hp,hx⟩
    refine ⟨?_,ry p,(mem_congr ..).mpr hp,hx⟩
    intro q hq
    obtain ⟨p,rfl⟩ := ry.surjective q
    exact h p ((mem_congr ..).mp hq)

abbrev R (n : ℕ) := (F n).filter Right

lemma F_count (n : ℕ) : (F n).card = 2*(R n).card+1 := by
  have hc : (F n).filter (fun e => e = seed) = {seed} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨And.right, fun h => ⟨h.symm ▸ seed_mem n,h⟩⟩
  have h := symmetry_count (F n) rx.finsetCongr Right (fun e => e = seed) (F_rx n) ?_
  · simpa [hc] using h
  · intro e he
    obtain ⟨p,q,rfl,hn,_⟩ := stage_good false _ he
    have hs : pe p q = seed ↔ p.1 = 0 ∧ q.1 = 0 := by
      constructor
      · intro h
        have hp : p ∈ seed := h ▸ (by simp : p ∈ pe p q)
        have hq : q ∈ seed := h ▸ (by simp : q ∈ pe p q)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> exact ⟨rfl,rfl⟩
      · rintro ⟨hp,hq⟩
        exact axis_only n he (by simp [hp,hq])
    rw [hs, pe_congr]
    simp [Right]
    dsimp [rx]
    rw [net_iff] at hn
    omega

lemma R_count (n : ℕ) : (R n).card = 2*((R n).filter Up).card + ((R n).filter Cut).card := by
  apply symmetry_count (R n) ry.finsetCongr Up Cut
  · intro e
    simp only [R, Finset.mem_filter, right_ry, ← F_ry n e]
  · intro e he
    obtain ⟨p,q,rfl,hn,_⟩ := stage_good false _ (Finset.mem_filter.mp he).1
    rw [pe_congr]
    simp [Up,Cut]
    dsimp [ry]
    rw [net_iff] at hn
    omega

lemma Q_count (n : ℕ) : (Q n).card = ((R n).filter Up).card + ((R n).filter Cut).card := by
  rw [Q_filter]
  have h : (F n).filter Reg = ((R n).filter Up) ∪ ((R n).filter Cut) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_union, R]
    by_cases he : e ∈ F n
    · obtain ⟨p,q,rfl,hn,_⟩ := stage_good false _ he
      simp only [he, true_and, Reg]
      have hc : (∀ p' ∈ pe p q, 0 ≤ p'.2) ↔ Up (pe p q) ∨ Cut (pe p q) := by
        simp [Up,Cut]
        rw [net_iff] at hn
        omega
      rw [hc]
      tauto
    · simp [he]
  rw [h, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro e hu hc
  obtain ⟨p,hp,hp0⟩ := (Finset.mem_filter.mp hc).2.1
  have h1 : 1 ≤ p.2 := (Finset.mem_filter.mp hu).2 p hp
  omega

lemma F_coords (n : ℕ) {e : Edge} {p : Vertex} (he : e ∈ F n) (hp : p ∈ e) :
    p.1 ≤ (n : ℤ) ∧ (p.1 + p.2/2)%2 = 0 := by
  induction n generalizing e p with
  | zero =>
    rw [F0, Finset.mem_singleton] at he
    subst e
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  | succ n ih =>
    rw [Fstep, mem_grow_any] at he
    rcases he with he | ⟨r,q,ht,hn,_,rfl⟩
    · have hh := ih he hp
      omega
    · obtain ⟨a,ha,hr⟩ := tip_mem ht
      have hh := ih ha hr
      rw [net_iff] at hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> omega

lemma F_vert (n : ℕ) {p q : Vertex} (hx : p.1 = q.1) (he : pe p q ∈ F n) :
    p.1 = 0 ∨ p.1 < (n : ℤ) := by
  induction n with
  | zero =>
    rw [F0, Finset.mem_singleton] at he
    have hp : p ∈ seed := he ▸ (by simp : p ∈ pe p q)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> exact Or.inl rfl
  | succ n ih =>
    rw [Fstep, mem_grow_any] at he
    rcases he with he | ⟨r,t,ht,hn,_,he⟩
    · have h := ih he
      omega
    · obtain ⟨a,ha,hr⟩ := tip_mem ht
      have hh := (F_coords n ha hr).1
      rcases pe_match he (net_ne hn) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

def zig (k : ℕ) : Vertex := (k, if k%2=0 then 1 else 2)

lemma zig_net (k : ℕ) : zig (k+1) ∈ netNeighbors (zig k) := by
  rw [net_iff]
  dsimp [zig]
  split_ifs <;> omega

lemma zig_tip (k : ℕ) : tip (F k) (zig k) := by
  induction k with
  | zero => rw [F0]; unfold tip zig; decide
  | succ k ih =>
    have hnew : pe (zig k) (zig (k+1)) ∈ F (k+1) := by
      rw [Fstep, mem_grow_pair false _ (zig_net k) (Or.inl rfl)]
      exact Or.inr (Or.inl ih)
    refine (tip_iff ..).mpr ⟨pe (zig (k+1)) (zig k),pe_swap .. ▸ hnew,by simp,?_⟩
    intro e he hp
    obtain ⟨q,rfl,hq,_⟩ := good_at (stage_good false _ he) hp
    have hbound := (F_coords (k+1) he (by simp : q ∈ pe (zig (k+1)) q)).1
    have hv : q.1 ≠ (zig (k+1)).1 := by
      intro h
      have hh := F_vert (k+1) h.symm he
      dsimp [zig] at hh
      omega
    have heq : q.1 = (zig k).1 := by
      rw [net_iff] at hq
      dsimp [zig] at hq hv ⊢
      omega
    rw [net_x_inj hq ((net_sym ..).mp (zig_net k)) heq]

abbrev ce (x : ℤ) : Edge := pe (x,1) (x,0)

lemma ce_inj : Function.Injective ce := by
  intro x y h
  have hh : (x,1) ∈ ce y := h ▸ (by simp : (x,1) ∈ ce x)
  simpa using hh

lemma cut_form {p q : Vertex} (hn : q ∈ netNeighbors p) (hc : Cut (pe p q)) : pe p q = ce p.1 := by
  simp [Cut] at hc
  rw [net_iff] at hn
  have hx : q.1 = p.1 := by omega
  rcases (show (p.2=1 ∧ q.2=0) ∨ (p.2=0 ∧ q.2=1) by omega) with ⟨hp,hq⟩ | ⟨hp,hq⟩
  · exact congrArg₂ pe (Prod.ext rfl hp) (Prod.ext hx hq)
  · exact (pe_swap ..).trans (congrArg₂ pe (Prod.ext hx hq) (Prod.ext rfl hp))

lemma ce_mem (n : ℕ) {x : ℤ} (hx : 0 < x) : ce x ∈ F n ↔ x%2=0 ∧ x < (n : ℤ) := by
  constructor
  · intro h
    have hp := (F_coords n h (by simp : (x,0) ∈ ce x)).2
    have hv := F_vert n (p := (x,1)) (q := (x,0)) rfl h
    dsimp at hp hv
    omega
  · rintro ⟨he,hn⟩
    have hcast : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (by omega)
    have hz : zig x.toNat = (x,1) := by
      have h : x.toNat%2=0 := by omega
      simp [zig,h,hcast]
    apply Fmono (x.toNat+1) n (by omega)
    have hlink : (x,0) ∈ netNeighbors (x,1) := by
      rw [net_iff]
      simp
    rw [Fstep, ce, mem_grow_pair false _ hlink (Or.inl rfl)]
    exact Or.inr (Or.inl (hz ▸ zig_tip _))

lemma cut_count (n : ℕ) : ((R n).filter Cut).card = (n-1)/2 := by
  let em : ℤ ↪ Edge := ⟨fun i => ce (2*i), by intro i j h; have hh := ce_inj h; omega⟩
  have hr (x : ℤ) : Right (ce x) ↔ 0 < x := by simp [Right]; omega
  have he : (R n).filter Cut = (Finset.Icc (1 : ℤ) (((n-1)/2 : ℕ) : ℤ)).map em := by
    ext e
    simp only [R, Finset.mem_filter, Finset.mem_map, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨he,hr'⟩,hc⟩
      obtain ⟨p,q,rfl,hn,_⟩ := stage_good false _ he
      have hh := cut_form hn hc
      rw [hh, hr] at hr'
      rw [hh, ce_mem n hr'] at he
      refine ⟨p.1/2,by omega,?_⟩
      change ce (2*(p.1/2)) = pe p q
      rw [hh, show 2*(p.1/2) = p.1 by omega]
    · rintro ⟨i,hi,rfl⟩
      change (ce (2*i) ∈ F n ∧ Right (ce (2*i))) ∧ Cut (ce (2*i))
      have hx : 0 < 2*i := by omega
      refine ⟨⟨(ce_mem n hx).mpr ?_,(hr _).mpr hx⟩,by simp [Cut]⟩
      omega
  rw [he, Finset.card_map, Int.card_Icc]
  omega

lemma r_step (n : ℕ) (x : ℤ) : rule133 (n+1) x = true ↔
    ((rule133 n (x-1) = true ↔ rule133 n (x+1) = true) ∧
      (rule133 n (x-1) = true → rule133 n x = true)) := by
  rw [rule133]
  cases rule133 n (x-1) <;> cases rule133 n x <;> cases rule133 n (x+1) <;> decide

lemma r_one (x : ℤ) : rule133 1 x = true ↔ x ≠ -1 ∧ x ≠ 1 := by
  rw [r_step]
  simp only [rule133, decide_eq_true_eq]
  omega

set_option maxHeartbeats 2000000 in
lemma r_rows (k : ℕ) :
    (∀ x : ℤ, rule133 (2*k+2) x = true ↔ x < -(2*k+2 : ℤ) ∨ (2*k+2 : ℤ) < x ∨
      x % 2 = 0 ∧ -(2*k : ℤ) ≤ x ∧ x ≤ (2*k : ℤ)) ∧
    (∀ x : ℤ, rule133 (2*k+3) x = true ↔ x < -(2*k+3 : ℤ) ∨ (2*k+3 : ℤ) < x ∨
      x % 2 = 0 ∧ -(2*k : ℤ) ≤ x ∧ x ≤ (2*k : ℤ)) := by
  have odd (j : ℕ) (h : ∀ x : ℤ, rule133 (2*j+2) x = true ↔ x < -(2*j+2 : ℤ) ∨ (2*j+2 : ℤ) < x ∨
      x % 2 = 0 ∧ -(2*j : ℤ) ≤ x ∧ x ≤ (2*j : ℤ)) (x : ℤ) :
      rule133 (2*j+3) x = true ↔ x < -(2*j+3 : ℤ) ∨ (2*j+3 : ℤ) < x ∨
      x % 2 = 0 ∧ -(2*j : ℤ) ≤ x ∧ x ≤ (2*j : ℤ) := by
    rw [r_step, h, h, h]
    omega
  induction k with
  | zero =>
    have h (x : ℤ) : rule133 (2*0+2) x = true ↔ x < -(2*0+2 : ℤ) ∨ (2*0+2 : ℤ) < x ∨
        x % 2 = 0 ∧ -(2*0 : ℤ) ≤ x ∧ x ≤ (2*0 : ℤ) := by
      rw [r_step, r_one, r_one, r_one]
      omega
    exact ⟨h, odd 0 h⟩
  | succ k ih =>
    have h (x : ℤ) : rule133 (2*(k+1)+2) x = true ↔ x < -(2*(k+1)+2 : ℤ) ∨ (2*(k+1)+2 : ℤ) < x ∨
        x % 2 = 0 ∧ -(2*(k+1) : ℤ) ≤ x ∧ x ≤ (2*(k+1) : ℤ) := by
      rw [show 2*(k+1)+2 = (2*k+3)+1 by omega, r_step, ih.2, ih.2, ih.2]
      omega
    exact ⟨h, odd (k+1) h⟩

lemma r_count (n : ℕ) : a267458 (n+1) = 2*((n-1)/2)+1 := by
  cases n with
  | zero =>
    have h : (Finset.Icc (-1 : ℤ) 1).filter (fun x => rule133 1 x = true) = {0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, r_one]
      omega
    simpa [a267458] using congrArg Finset.card h
  | succ n =>
    let k := n/2
    have hr (x : ℤ) : x ∈ (Finset.Icc (-(n+1+1 : ℕ) : ℤ) (n+1+1 : ℕ)).filter
        (fun x => rule133 (n+1+1) x = true) ↔
        x % 2 = 0 ∧ -(2*k : ℤ) ≤ x ∧ x ≤ 2*k := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      rcases (show n = 2*k ∨ n = 2*k+1 by dsimp [k]; omega) with h | h
      · rw [show n+1+1 = 2*k+2 by omega, (r_rows k).1]
        omega
      · rw [show n+1+1 = 2*k+3 by omega, (r_rows k).2]
        omega
    let emb : ℤ ↪ ℤ := ⟨fun x => 2*x, by intro x y h; change 2*x = 2*y at h; omega⟩
    have he : (Finset.Icc (-(n+1+1 : ℕ) : ℤ) (n+1+1 : ℕ)).filter
        (fun x => rule133 (n+1+1) x = true) = (Finset.Icc (-(k : ℤ)) (k : ℤ)).map emb := by
      ext x
      rw [hr, Finset.mem_map]
      simp only [Finset.mem_Icc]
      change _ ↔ ∃ y : ℤ, (-(k : ℤ) ≤ y ∧ y ≤ k) ∧ 2*y = x
      constructor
      · intro h
        exact ⟨x/2, by omega, by omega⟩
      · rintro ⟨y,hy,rfl⟩
        omega
    change _ = 2*((n+1-1)/2)+1
    rw [a267458, he, Finset.card_map, Int.card_Icc]
    dsimp [k]
    omega

end OMA.S_oeis_a182838

open OMA.S_oeis_a182838

theorem OMA.solution : type_of% @OMA.S_oeis_a182838.main := by
  intro n
  change 4 * (Q n).card + 2 = (F n).card + a267458 (n+1)
  rw [F_count, R_count, Q_count, r_count, cut_count]
  omega