import OMAStatements.S_oeis_a182839
import Mathlib

namespace OMA.A182839H
open OMA.S_oeis_a182839 Finset

def IsEdge (e : Edge) : Prop :=
  e.2.2 = e.1.2 + 1 ∧ ((e.1.2 % 2 = 0 ∧ e.2.1 = e.1.1) ∨ (e.1.2 % 2 = 1 ∧ (e.2.1 = e.1.1 + 1 ∨ e.2.1 = e.1.1 - 1)))
def Inc (e : Edge) (p : Point) : Prop := IsEdge e ∧ (e.1 = p ∨ e.2 = p)
def Free (S : Finset Edge) (p : Point) : Prop := ∃ a, Inc a p ∧ a ∈ S ∧ ∀ b, Inc b p → b ∈ S → b = a

lemma mem_inc (e : Edge) (p : Point) : e ∈ incidentEdges p ↔ Inc e p := by
  rcases e with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rcases p with ⟨x, y⟩
  simp only [incidentEdges, orderedEdge, Inc, IsEdge, mem_insert, mem_singleton]; split_ifs <;> simp only [Prod.mk.injEq] <;> omega

lemma card_one_iff (S : Finset Edge) (p : Point) : (incidentEdges p ∩ S).card = 1 ↔ Free S p := by
  rw [card_eq_one]; constructor
  · rintro ⟨a, ha⟩; have h1 : a ∈ incidentEdges p ∩ S := ha ▸ mem_singleton_self a
    rw [mem_inter] at h1
    exact ⟨a, (mem_inc a p).1 h1.1, h1.2, fun b hb hbS => mem_singleton.1 (ha ▸ mem_inter.2 ⟨(mem_inc b p).2 hb, hbS⟩)⟩
  · rintro ⟨a, ha, haS, hu⟩; exact ⟨a, by ext b; rw [mem_inter, mem_singleton, mem_inc]; exact ⟨fun ⟨h1, h2⟩ => hu b h1 h2, fun h => h ▸ ⟨ha, haS⟩⟩⟩

lemma mem_grow (al : Edge → Bool) (S : Finset Edge) (e : Edge) :
    e ∈ grow al S ↔ e ∈ S ∨ ∃ p, Free S p ∧ Inc e p ∧ al e = true := by
  simp only [grow, mem_union, mem_biUnion, mem_filter, mem_insert, mem_singleton, card_one_iff, mem_inc]
  exact ⟨by rintro (h | ⟨p, ⟨_, hc⟩, he, ha⟩); exacts [.inl h, .inr ⟨p, hc, he, ha⟩],
    by rintro (h | ⟨p, ⟨a, haI, haS, hu⟩, he, ha⟩); exacts [.inl h, .inr ⟨p, ⟨⟨a, haS, haI.2.imp Eq.symm Eq.symm⟩, ⟨a, haI, haS, hu⟩⟩, he, ha⟩]⟩

def F (m : ℕ) : Finset Edge := toothpicks (fun _ => true) ((0, 0), (0, 1)) m
def Q (m : ℕ) : Finset Edge := toothpicks inQuadrant ((0, 1), (1, 2)) m
lemma F_two : F 2 = {((0, 0), (0, 1)), ((0, 1), (1, 2)), ((0, 1), (-1, 2)), ((1, -1), (0, 0)), ((-1, -1), (0, 0))} := by decide

def rxp (p : Point) : Point := (-p.1, p.2)
def ryp (p : Point) : Point := (p.1, 1 - p.2)
def rx (e : Edge) : Edge := (rxp e.1, rxp e.2)
def ry (e : Edge) : Edge := (ryp e.2, ryp e.1)
def sx (e : Edge) : ℤ := e.1.1 + e.2.1

lemma rx_rx (e : Edge) : rx (rx e) = e := by rcases e with ⟨⟨a, b⟩, ⟨c, d⟩⟩; simp [rx, rxp]
lemma ry_ry (e : Edge) : ry (ry e) = e := by rcases e with ⟨⟨a, b⟩, ⟨c, d⟩⟩; simp [ry, ryp]
lemma inc_rx (e : Edge) (p : Point) : Inc (rx e) (rxp p) ↔ Inc e p := by
  rcases e with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rcases p with ⟨x, y⟩; simp only [Inc, IsEdge, rx, rxp, Prod.mk.injEq]; omega
lemma inc_ry (e : Edge) (p : Point) : Inc (ry e) (ryp p) ↔ Inc e p := by
  rcases e with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rcases p with ⟨x, y⟩; simp only [Inc, IsEdge, ry, ryp, Prod.mk.injEq]; omega

lemma free_map (S : Finset Edge) (g : Edge → Edge) (gp : Point → Point)
    (hS : ∀ e ∈ S, g e ∈ S) (hg : ∀ e, g (g e) = e) (hi : ∀ e p, Inc (g e) (gp p) ↔ Inc e p)
    (p : Point) : Free S p → Free S (gp p)
  | ⟨a, ha, haS, hu⟩ => ⟨g a, (hi a p).2 ha, hS a haS, fun b hb hbS => by
      have := hu (g b) ((hi (g b) p).1 (by rwa [hg])) (hS b hbS); rw [← this, hg]⟩

lemma grow_symm (S : Finset Edge) (g : Edge → Edge) (gp : Point → Point)
    (hS : ∀ e ∈ S, g e ∈ S) (hg : ∀ e, g (g e) = e) (hi : ∀ e p, Inc (g e) (gp p) ↔ Inc e p) :
    ∀ e ∈ grow (fun _ => true) S, g e ∈ grow (fun _ => true) S := fun e he => by
  rw [mem_grow] at he ⊢
  rcases he with h | ⟨p, hp, hep, _⟩
  · exact .inl (hS e h)
  · exact .inr ⟨gp p, free_map S g gp hS hg hi p hp, (hi e p).2 hep, rfl⟩

def seedF : Edge := ((0, 0), (0, 1))
def d1 : Edge := ((0, 1), (1, 2))

structure FInv (S : Finset Edge) : Prop where
  edge : ∀ e ∈ S, IsEdge e
  symx : ∀ e ∈ S, rx e ∈ S
  symy : ∀ e ∈ S, ry e ∈ S
  axis : ∀ e ∈ S, sx e = 0 → e = seedF
  seed : seedF ∈ S
  diag : d1 ∈ S

lemma free_x_ne (S : Finset Edge) (hS : FInv S) (p : Point) (h : Free S p) : p.1 ≠ 0 := fun hp => by
  obtain ⟨a, ha, haS, hu⟩ := h
  have h1 : Inc (rx a) p := by
    have := (inc_rx a p).2 ha
    rwa [show rxp p = p by rcases p with ⟨x, y⟩; dsimp only at hp; simp [rxp, hp]] at this
  have h2 := hu (rx a) h1 (hS.symx a haS)
  have h3 : sx a = 0 := by rcases a with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rcases p with ⟨x, y⟩; simp only [Inc, IsEdge, rx, rxp, sx, Prod.mk.injEq] at *; omega
  obtain rfl := hS.axis a haS h3
  rcases ha.2.imp Eq.symm Eq.symm with rfl | rfl
  · have := hu (ry d1) (by simp only [Inc, IsEdge, ry, ryp, d1]; decide) (hS.symy _ hS.diag); revert this; simp only [ry, ryp, d1, seedF]; decide
  · have := hu d1 (by simp only [Inc, IsEdge, d1]; decide) hS.diag; revert this; simp only [d1, seedF]; decide

lemma FInv_F (m : ℕ) : FInv (F (m + 2)) := by
  induction m with
  | zero =>
    rw [F_two]
    exact ⟨by simp only [IsEdge]; decide, by simp only [rx, rxp]; decide, by simp only [ry, ryp]; decide,
      by simp only [sx, seedF]; decide, by simp only [seedF]; decide, by simp only [d1]; decide⟩
  | succ k ih =>
    change FInv (grow (fun _ => true) (F (k + 2)))
    refine ⟨fun e he => ?_, grow_symm _ rx rxp ih.symx rx_rx inc_rx, grow_symm _ ry ryp ih.symy ry_ry inc_ry,
      fun e he hs => ?_, (mem_grow _ _ _).2 (.inl ih.seed), (mem_grow _ _ _).2 (.inl ih.diag)⟩
    · rcases (mem_grow _ _ _).1 he with h | ⟨_, _, hep, _⟩; exacts [ih.edge e h, hep.1]
    · rcases (mem_grow _ _ _).1 he with h | ⟨p, hp, hep, _⟩
      · exact ih.axis e h hs
      · exfalso; apply free_x_ne _ ih p hp
        rcases e with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rcases p with ⟨x, y⟩; simp only [Inc, IsEdge, sx, Prod.mk.injEq] at *; omega

lemma inQ_iff (e : Edge) (he : IsEdge e) : inQuadrant e = true ↔ 0 ≤ e.1.2 ∧ 0 < sx e := by
  rcases e with ⟨⟨a, b⟩, ⟨c, d⟩⟩; simp only [inQuadrant, decide_eq_true_eq, IsEdge, sx] at *; omega

lemma inQ_of_int (b : Edge) (p : Point) (hb : Inc b p) (h1 : 1 ≤ p.1) (h2 : 1 ≤ p.2) : inQuadrant b = true := by
  rw [inQ_iff b hb.1]; rcases b with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rcases p with ⟨x, y⟩; simp only [Inc, IsEdge, sx, Prod.mk.injEq] at *; omega

lemma restrict_step (S : Finset Edge) (hS : FInv S) :
    (grow (fun _ => true) S).filter (fun e => inQuadrant e = true) =
      grow inQuadrant (S.filter fun e => inQuadrant e = true) := by
  ext e; simp only [mem_filter, mem_grow]; constructor
  · rintro ⟨h | ⟨p, hp, hep, _⟩, hq⟩
    · exact .inl ⟨h, hq⟩
    · have key : ∃ p', Free S p' ∧ Inc e p' ∧ 1 ≤ p'.1 ∧ 1 ≤ p'.2 := by
        have hx := free_x_ne S hS p hp; have hq' := (inQ_iff e hep.1).1 hq
        if hy : p.2 = 0 then
          refine ⟨ryp p, free_map S ry ryp hS.symy ry_ry inc_ry p hp, ?_⟩
          rcases e with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rcases p with ⟨x, y⟩; simp only [Inc, IsEdge, sx, ryp, Prod.mk.injEq] at *; omega
        else
          refine ⟨p, hp, hep, ?_⟩
          rcases e with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rcases p with ⟨x, y⟩; simp only [Inc, IsEdge, sx, Prod.mk.injEq] at *; omega
      obtain ⟨p', ⟨a, ha, haS, hu⟩, hep', h1, h2⟩ := key
      exact .inr ⟨p', ⟨a, ha, mem_filter.2 ⟨haS, inQ_of_int a p' ha h1 h2⟩, fun b hb hbS => hu b hb (mem_filter.1 hbS).1⟩, hep', hq⟩
  · rintro (⟨h, hq⟩ | ⟨p, ⟨a, ha, haG, hu⟩, hep, hq⟩)
    · exact ⟨.inl h, hq⟩
    · rw [mem_filter] at haG; refine ⟨?_, hq⟩
      have hqe := (inQ_iff e hep.1).1 hq; have hqa := (inQ_iff a ha.1).1 haG.2
      by_cases hb : p.1 = 0 ∨ p.2 = 0
      · left; convert haG.1
        rcases e with ⟨⟨u, v⟩, ⟨w, z⟩⟩; rcases a with ⟨⟨a', b'⟩, ⟨c', d'⟩⟩; rcases p with ⟨x, y⟩
        simp only [Inc, IsEdge, sx, Prod.mk.injEq] at *; omega
      · right
        have h12 : 1 ≤ p.1 ∧ 1 ≤ p.2 := by
          rcases a with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rcases p with ⟨x, y⟩; simp only [Inc, IsEdge, sx, Prod.mk.injEq] at *; omega
        exact ⟨p, ⟨a, ha, haG.1, fun b hb' hbS => hu b hb' (mem_filter.2 ⟨hbS, inQ_of_int b p hb' h12.1 h12.2⟩)⟩, hep, trivial⟩

lemma Q_eq (n : ℕ) : Q (n + 1) = (F (n + 2)).filter fun e => inQuadrant e = true := by
  induction n with
  | zero => rw [F_two]; decide
  | succ k ih => show grow inQuadrant (Q (k + 1)) = (grow (fun _ => true) (F (k + 2))).filter _; rw [ih, restrict_step _ (FInv_F k)]

lemma split3 (S : Finset Edge) (f : Edge → ℤ) :
    S.card = (S.filter fun e => 0 < f e).card + (S.filter fun e => f e < 0).card + (S.filter fun e => f e = 0).card := by
  have h1 := card_filter_add_card_filter_not (s := S) fun e => 0 < f e
  have h2 := card_filter_add_card_filter_not (s := S.filter fun e => ¬ 0 < f e) fun e => f e < 0
  rw [filter_filter, filter_filter] at h2
  have h3 : (S.filter fun e => ¬ 0 < f e ∧ f e < 0) = S.filter fun e => f e < 0 := filter_congr fun _ _ => by constructor <;> omega
  have h4 : (S.filter fun e => ¬ 0 < f e ∧ ¬ f e < 0) = S.filter fun e => f e = 0 := filter_congr fun _ _ => by constructor <;> omega
  rw [h3, h4] at h2; omega

lemma split3' (S : Finset Edge) (P : Edge → Prop) [DecidablePred P] (f : Edge → ℤ) :
    (S.filter P).card = (S.filter fun e => P e ∧ 0 < f e).card + (S.filter fun e => P e ∧ f e < 0).card + (S.filter fun e => P e ∧ f e = 0).card := by
  simpa [filter_filter] using split3 (S.filter P) f

lemma card_symm (S : Finset Edge) (g : Edge → Edge) (hS : ∀ e ∈ S, g e ∈ S) (hg : ∀ e, g (g e) = e)
    (P P' : Edge → Prop) [DecidablePred P] [DecidablePred P'] (h : ∀ e ∈ S, P (g e) ↔ P' e) :
    (S.filter P).card = (S.filter P').card :=
  card_bij' (fun e _ => g e) (fun e _ => g e)
    (fun e he => mem_filter.2 ⟨hS e (mem_filter.1 he).1, by rw [← h (g e) (hS e (mem_filter.1 he).1), hg]; exact (mem_filter.1 he).2⟩)
    (fun e he => mem_filter.2 ⟨hS e (mem_filter.1 he).1, (h e (mem_filter.1 he).1).2 (mem_filter.1 he).2⟩)
    (fun e _ => hg e) (fun e _ => hg e)

lemma count (S : Finset Edge) (hS : FInv S) :
    S.card + 2 * (S.filter fun e => inQuadrant e = true ∧ e.1.2 = 0).card = 4 * (S.filter fun e => inQuadrant e = true).card + 1 := by
  have hy := split3 S fun e => e.1.2
  have hneg : (S.filter fun e => e.1.2 < 0).card = (S.filter fun e => 0 < e.1.2).card :=
    card_symm S ry hS.symy ry_ry _ _ fun e he => by have := hS.edge e he; rcases e with ⟨⟨a, b⟩, ⟨c, d⟩⟩; simp only [IsEdge, ry, ryp] at *; omega
  have hA := split3' S (fun e => 0 < e.1.2) sx
  have hA0 : S.filter (fun e => 0 < e.1.2 ∧ sx e = 0) = ∅ := filter_eq_empty_iff.2 fun e he h => by rw [hS.axis e he h.2] at h; simp [seedF] at h
  have hAs : (S.filter fun e => 0 < e.1.2 ∧ sx e < 0).card = (S.filter fun e => 0 < e.1.2 ∧ 0 < sx e).card :=
    card_symm S rx hS.symx rx_rx _ _ fun e _ => by rcases e with ⟨⟨a, b⟩, ⟨c, d⟩⟩; simp only [rx, rxp, sx] at *; omega
  have hC := split3' S (fun e => e.1.2 = 0) sx
  have hC0 : S.filter (fun e => e.1.2 = 0 ∧ sx e = 0) = {seedF} := by
    ext e; rw [mem_filter, mem_singleton]; exact ⟨fun ⟨he, _, h⟩ => hS.axis e he h, fun h => h ▸ ⟨hS.seed, by simp [seedF, sx]⟩⟩
  have hCs : (S.filter fun e => e.1.2 = 0 ∧ sx e < 0).card = (S.filter fun e => e.1.2 = 0 ∧ 0 < sx e).card :=
    card_symm S rx hS.symx rx_rx _ _ fun e _ => by rcases e with ⟨⟨a, b⟩, ⟨c, d⟩⟩; simp only [rx, rxp, sx] at *; omega
  have hG := split3' S (fun e => inQuadrant e = true) fun e => e.1.2
  have hG1 : S.filter (fun e => inQuadrant e = true ∧ 0 < e.1.2) = S.filter fun e => 0 < e.1.2 ∧ 0 < sx e :=
    filter_congr fun e he => by rw [inQ_iff e (hS.edge e he)]; omega
  have hG2 : S.filter (fun e => inQuadrant e = true ∧ e.1.2 < 0) = ∅ :=
    filter_eq_empty_iff.2 fun e he h => by rw [inQ_iff e (hS.edge e he)] at h; omega
  have hG3 : S.filter (fun e => inQuadrant e = true ∧ e.1.2 = 0) = S.filter fun e => e.1.2 = 0 ∧ 0 < sx e :=
    filter_congr fun e he => by rw [inQ_iff e (hS.edge e he)]; omega
  rw [hG1, hG2, hG3] at hG; rw [hA0, hAs] at hA; rw [hC0, hCs] at hC; rw [hG3]
  simp only [card_empty, card_singleton] at *; omega

def Good (n : ℤ) (e : Edge) : Prop :=
  IsEdge e ∧ 0 ≤ e.1.2 ∧ 0 < sx e ∧ ((e.1.2 % 4 = 0 ∨ e.1.2 % 4 = 1) → e.1.1 % 2 = 0) ∧
    ((e.1.2 % 4 = 2 ∨ e.1.2 % 4 = 3) → e.1.1 % 2 = 1) ∧ sx e < 2 * n

lemma good_Q (m : ℕ) : ∀ e ∈ Q (m + 1), Good ((m : ℤ) + 1) e := by
  induction m with
  | zero => intro e he; rw [show Q 1 = {((0, 1), (1, 2))} from rfl, mem_singleton] at he; subst he; simp only [Good, IsEdge, sx]; decide
  | succ k ih =>
    intro e he; rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring]
    rcases (mem_grow _ _ _).1 he with h | ⟨p, ⟨a, ha, haS, _⟩, hep, hq⟩
    · have hG := ih e h; rcases e with ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩; simp only [Good, IsEdge, sx] at *; omega
    · have hG := ih a haS; have hq' := (inQ_iff e hep.1).1 hq
      rcases a with ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩; rcases e with ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩; rcases p with ⟨x, y⟩
      simp only [Good, Inc, IsEdge, sx, Prod.mk.injEq] at *; omega

def tip (n : ℤ) : Point := if n % 2 = 0 then (n, 1) else (n, 2)
def pick (n : ℤ) : Edge := if n % 2 = 0 then ((n, 1), (n - 1, 2)) else ((n - 1, 1), (n, 2))

lemma zstep_bwd (n : ℤ) (hn : 1 ≤ n) (e : Edge) (hey : e.1.2 ≤ 2) (h : Good (n + 1) e) (h' : ¬ Good n e) :
    Inc (pick n) (tip n) ∧ Good n (pick n) ∧ (pick n).1.2 ≤ 2 ∧ Inc e (tip n) ∧
      ∀ b, Inc b (tip n) → b.1.2 ≤ 2 ∧ (Good n b → b = pick n) := by
  rcases e with ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩
  by_cases hp : n % 2 = 0 <;>
  · simp only [tip, pick, hp, ↓reduceIte]
    refine ⟨?_, ?_, by norm_num, ?_, ?_⟩
    · simp only [Inc, IsEdge, Prod.mk.injEq, and_true, true_or, or_true]; omega
    · simp only [Good, IsEdge, sx, and_true, or_true]; omega
    · simp only [Good, Inc, IsEdge, sx, Prod.mk.injEq] at *; omega
    · rintro ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ hb; simp only [Good, Inc, IsEdge, sx, Prod.mk.injEq] at *; omega

lemma Z_char (m : ℕ) : ∀ e : Edge, e.1.2 ≤ 2 → Good ((m : ℤ) + 1) e → e ∈ Q (m + 1) := by
  induction m with
  | zero => intro e hey hG; rw [show Q 1 = {((0, 1), (1, 2))} from rfl, mem_singleton]; rcases e with ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩; simp only [Good, IsEdge, sx, Prod.mk.injEq, Nat.cast_zero] at *; omega
  | succ k ih =>
    intro e hey hZ; rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring] at hZ
    change e ∈ grow inQuadrant (Q (k + 1)); rw [mem_grow]
    if h' : Good ((k : ℤ) + 1) e then exact .inl (ih e hey h') else
    obtain ⟨h1, h2, h3, h4, h5⟩ := zstep_bwd _ (by omega) e hey hZ h'
    exact .inr ⟨tip ((k : ℤ) + 1), ⟨pick ((k : ℤ) + 1), h1, ih _ h3 h2, fun b hb hbS => (h5 b hb).2 (good_Q k b hbS)⟩, h4, (inQ_iff e h4.1).2 ⟨hZ.2.1, hZ.2.2.1⟩⟩

lemma count_F (m : ℕ) : (F (m + 2)).card + 2 * (m / 2) = 4 * (Q (m + 1)).card + 1 := by
  have hc : ((Q (m + 1)).filter fun e => e.1.2 = 0).card = m / 2 := by
    have h : (Q (m + 1)).filter (fun e => e.1.2 = 0) = (Icc 1 (m / 2)).image fun j : ℕ => (((2 * j : ℤ), (0 : ℤ)), ((2 * j : ℤ), (1 : ℤ))) := by
      ext e; rw [mem_filter, mem_image]; constructor
      · rintro ⟨he, hy⟩; have hZ := good_Q m e he; rcases e with ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩
        simp only [Good, IsEdge, sx] at hZ hy; exact ⟨(e1 / 2).toNat, by rw [mem_Icc]; omega, by simp only [Prod.mk.injEq]; omega⟩
      · rintro ⟨j, hj, rfl⟩; rw [mem_Icc] at hj; exact ⟨Z_char m _ (by norm_num) (by simp only [Good, IsEdge, sx, and_true]; omega), rfl⟩
    rw [h, card_image_of_injective _ (fun _ _ hij => by simp only [Prod.mk.injEq] at hij; omega), Nat.card_Icc]; omega
  have h := count (F (m + 2)) (FInv_F m); rwa [← filter_filter, ← Q_eq, hc] at h

end OMA.A182839H

theorem OMA.solution : type_of% @OMA.S_oeis_a182839.main := fun n hn => by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have h1 := OMA.A182839H.count_F k; have h2 := OMA.A182839H.count_F (k + 1)
  rw [show k + 1 + 1 = k + 2 by omega, show k + 1 + 2 = k + 3 by omega] at h2
  have key : (4 : ℤ) * OMA.S_oeis_a182839.a182839 (k + 2) =
      OMA.S_oeis_a182839.a182841 (k + 2 + 1) + (OMA.S_oeis_a182839.a010673 (k + 2) : ℤ) := by
    simp only [OMA.S_oeis_a182839.a182839, OMA.S_oeis_a182839.a182841, OMA.S_oeis_a182839.a010673,
      OMA.S_oeis_a182839.a182838, OMA.S_oeis_a182839.a182840, Nat.add_sub_cancel]
    change (4 : ℤ) * (((OMA.A182839H.Q (k + 2)).card : ℤ) - (OMA.A182839H.Q (k + 1)).card) =
      ((OMA.A182839H.F (k + 3)).card : ℤ) - (OMA.A182839H.F (k + 2)).card + ((2 * ((k + 2) % 2) : ℕ) : ℤ)
    omega
  rw [eq_div_iff (by norm_num)]; have := congrArg (Int.cast : ℤ → ℚ) key; push_cast at this; linarith
