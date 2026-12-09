import OMAReductions.R_oeis_a076874_R1

-- Reused from the merged proof file proofs/oeis-a076874.lean of this repository (Apache 2.0): its upper-bound part.
import Mathlib

/-!
# Maximally two-constrained self-trapping walks

Hugo Pfoertner posed this problem in 2002 and tabulated short walks, including
extremal examples at https://www.randomwalk.de/stw2d.html. Frank Harary and
Heiko Harborth established the minimum polyomino perimeter in Extremal
animals, J. Combinatorics Information Syst. Sci. 1 (1976), 1–8.

For n steps and E edges joining occupied sites, charging each edge to the
later endpoint gives E=n+3+c₂+2c₁. The row and column extremities bound E.
This step is the upper bound; the attainment constructions are not needed.
-/

namespace TrapUpper
open OMA.S_oeis_a076874 Finset

def small : List Pt → Prop
  | [] => True
  | a::p => touch a p.toFinset ≤ 2 ∧ small p

def edges (s : Finset Pt) : ℕ :=
  (s.filter fun a => (a.1+1,a.2) ∈ s).card + (s.filter fun a => (a.1,a.2+1) ∈ s).card

private lemma axis_insert (s : Finset Pt) (a : Pt) (ha : a ∉ s)
    (f g : Pt → Pt) (hinv : ∀ x y, f x = y ↔ x = g y) (hne : f a ≠ a) :
    ((insert a s).filter fun x => f x ∈ insert a s).card =
    (s.filter fun x => f x ∈ s).card + (if f a ∈ s then 1 else 0) +
    (if g a ∈ s then 1 else 0) := by
  classical
  have hh (x : Pt) : (if f x ∈ insert a s then 1 else 0 : ℕ) =
      (if f x ∈ s then 1 else 0) + (if x = g a then 1 else 0) := by
    by_cases h : f x = a
    · rw [if_pos ((hinv x a).mp h)]
      simp [h,ha]
    · simp [h,mt (hinv x a).mpr h]
  simp only [Finset.card_filter, Finset.sum_insert ha, Finset.mem_insert, hne, false_or]
  simp_rw [show ∀ x : Pt, (if f x = a ∨ f x ∈ s then 1 else 0 : ℕ) =
      (if f x ∈ s then 1 else 0) + (if x = g a then 1 else 0) from
        fun x => by simpa only [Finset.mem_insert] using hh x]
  rw [Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq', Nat.add_comm, Nat.add_left_comm]

private lemma edges_insert (s : Finset Pt) (a : Pt) (ha : a ∉ s) :
    edges (insert a s) = edges s + touch a s := by
  classical
  obtain ⟨x,y⟩ := a
  have h := axis_insert s (x,y) ha (fun q => (q.1+1,q.2)) (fun q => (q.1-1,q.2))
    (by rintro ⟨i,j⟩ ⟨k,l⟩; simp only [Prod.mk.injEq]; omega)
    (by simp)
  have v := axis_insert s (x,y) ha (fun q => (q.1,q.2+1)) (fun q => (q.1,q.2-1))
    (by rintro ⟨i,j⟩ ⟨k,l⟩; simp only [Prod.mk.injEq]; omega)
    (by simp)
  unfold edges
  rw [h,v]
  have t : touch (x,y) s =
      (if (x+1,y) ∈ s then 1 else 0) + (if (x-1,y) ∈ s then 1 else 0) +
      (if (x,y+1) ∈ s then 1 else 0) + (if (x,y-1) ∈ s then 1 else 0) := by
    unfold touch nbr
    change (({(x+1,y),(x-1,y),(x,y+1),(x,y-1)} : Finset Pt) ∩ s).card = _
    by_cases h₁ : (x+1,y) ∈ s <;> by_cases h₂ : (x-1,y) ∈ s <;>
      by_cases h₃ : (x,y+1) ∈ s <;> by_cases h₄ : (x,y-1) ∈ s <;>
      simp [Finset.insert_inter_of_mem, Finset.insert_inter_of_notMem, Finset.singleton_inter_of_mem,
        Finset.singleton_inter_of_notMem,h₁,h₂,h₃,h₄,Prod.mk.injEq,
        show x+1 ≠ x-1 by omega, show y+1 ≠ y-1 by omega]
  rw [t]
  dsimp only
  omega

private lemma tailWalk {a : Pt} {p : List Pt} (h : Walk (a::p)) : Walk p :=
  ⟨h.1.tail,h.2.tail⟩

private lemma touch_pos {a b : Pt} {p : List Pt} (h : Walk (a::b::p)) :
    0 < touch a (b::p).toFinset :=
  Finset.card_pos.mpr ⟨b,Finset.mem_inter.mpr ⟨(List.isChain_cons_cons.mp h.2).1, by simp⟩⟩

private lemma walk_charge {p : List Pt} (w : Walk p) (hp : p ≠ []) :
    p.length + two p ≤ edges p.toFinset + 1 ∧
    (small p → p.length + two p = edges p.toFinset + 1) := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    cases p with
    | nil => obtain ⟨x,y⟩ := a; simp [edges,two,touch]
    | cons b t =>
      have ht := ih (tailWalk w) (by simp)
      have hpos := touch_pos w
      have fresh : a ∉ (b::t).toFinset := by simpa using (List.nodup_cons.mp w.1).1
      rw [List.toFinset_cons, edges_insert _ _ fresh]
      change ((b::t).length+1 + ((if touch a (b::t).toFinset=2 then 1 else 0)+two (b::t)) ≤ _) ∧ _
      constructor
      · split <;> omega
      · rintro ⟨hsmall,hrest⟩
        have := ht.2 hrest
        simp only [List.length_cons, two] at *; split <;> omega

private lemma trap_charge {a : Pt} {p : List Pt} (hw : Walk (a::p)) (ht : Trapped (a::p)) :
    p.length + 3 + two (a::p) ≤ edges (a::p).toFinset ∧
    (small p → edges (a::p).toFinset = p.length + 3 + two (a::p)) := by
  change touch a p.toFinset = 4 at ht
  have hp : p ≠ [] := by rintro rfl; simp [touch] at ht
  have h := walk_charge (tailWalk hw) hp
  have fresh : a ∉ p.toFinset := by simpa using (List.nodup_cons.mp hw.1).1
  rw [List.toFinset_cons, edges_insert _ _ fresh, two, ht]
  simp only [show ¬ (4:ℕ)=2 by decide, if_false, zero_add]
  exact ⟨by omega, fun hs => by have := h.2 hs; omega⟩

def eastEnds (s : Finset Pt) := s.filter fun a => (a.1+1,a.2) ∉ s
def northEnds (s : Finset Pt) := s.filter fun a => (a.1,a.2+1) ∉ s

theorem perimeter (s : Finset Pt) :
    edges s + (eastEnds s).card + (northEnds s).card = 2*s.card := by
  have he := s.card_filter_add_card_filter_not (fun a => (a.1+1,a.2) ∈ s)
  have hn := s.card_filter_add_card_filter_not (fun a => (a.1,a.2+1) ∈ s)
  unfold edges eastEnds northEnds
  omega

private lemma endpoint_bound (s : Finset Pt) (rank label : Pt → ℤ) (step : Pt → Pt)
    (same : ∀ a, label (step a) = label a) (inc : ∀ a, rank a < rank (step a)) :
    (s.image label).card ≤ (s.filter fun a => step a ∉ s).card := by
  classical
  have sub : s.image label ⊆ (s.filter fun a => step a ∉ s).image label := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
    let t := s.filter fun a' => label a' = label a
    obtain ⟨m,hm,hmax⟩ := t.exists_max_image rank ⟨a, Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
    obtain ⟨hms,heq⟩ := Finset.mem_filter.mp hm
    have hend : step m ∉ s := by
      intro hh
      exact (not_lt_of_ge (hmax (step m) (Finset.mem_filter.mpr ⟨hh,(same m).trans heq⟩))) (inc m)
    exact Finset.mem_image.mpr ⟨m,Finset.mem_filter.mpr ⟨hms,hend⟩,heq⟩
  exact (Finset.card_le_card sub).trans Finset.card_image_le

theorem grid_bound (s : Finset Pt) :
    edges s + (s.image Prod.fst).card + (s.image Prod.snd).card ≤ 2*s.card := by
  have v := endpoint_bound s Prod.snd Prod.fst (fun a => (a.1,a.2+1)) (fun _ => rfl) (by intro a; dsimp; omega)
  have h := endpoint_bound s Prod.fst Prod.snd (fun a => (a.1+1,a.2)) (fun _ => rfl) (by intro a; dsimp; omega)
  change _ ≤ (northEnds s).card at v
  change _ ≤ (eastEnds s).card at h
  have hp := perimeter s
  omega

private lemma area_bound (s : Finset Pt) :
    4*s.card ≤ ((s.image Prod.fst).card + (s.image Prod.snd).card)^2 := by
  have sub : s ⊆ (s.image Prod.fst) ×ˢ (s.image Prod.snd) := by
    intro a ha
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ ha⟩
  have h := Finset.card_le_card sub
  rw [Finset.card_product] at h
  generalize (s.image Prod.fst).card = w at *
  generalize (s.image Prod.snd).card = k at *
  exact_mod_cast (show 4*(s.card:ℤ) ≤ ((w:ℤ)+(k:ℤ))^2 by
    have hh : (s.card:ℤ) ≤ (w:ℤ)*(k:ℤ) := by exact_mod_cast h
    nlinarith [sq_nonneg ((w:ℤ)-(k:ℤ))])

theorem upper {n : ℕ} {p : List Pt} (hl : p.length = n+1) (hw : Walk p) (ht : Trapped p) :
    two p ≤ score n := by
  cases p with
  | nil => simp [Trapped] at ht
  | cons a p =>
    let s := (a::p).toFinset
    have hc : s.card = n+1 := (List.toFinset_card_of_nodup hw.1).trans hl
    have he := (trap_charge hw ht).1
    change p.length + 3 + two (a::p) ≤ edges s at he
    have hg := grid_bound s
    have ha := area_bound s
    rw [hc] at ha hg
    have hs : Nat.sqrt (4*n+1) < (s.image Prod.fst).card + (s.image Prod.snd).card :=
      Nat.sqrt_lt'.mpr (by omega)
    simp only [List.length_cons] at hl
    unfold score
    omega

end TrapUpper

theorem OMA.solution : OMA.R_oeis_a076874_R1.H2 := by
  unfold OMA.R_oeis_a076874_R1.H2
  rintro n hn k ⟨p,hl,hw,ht,rfl⟩
  exact TrapUpper.upper hl hw ht
