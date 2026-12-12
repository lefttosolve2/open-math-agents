import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
import Mathlib
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 100000 in
section
set_option synthInstance.maxSize 1000 in
section

section
namespace H1Prefix.Seals

abbrev Edge (V : Type) := V × V
abbrev Colored (V : Type) := Edge V × Fin 3
variable {V : Type} [DecidableEq V]

def tally (f : V → Nat) : List V → Nat
  | [] => 0
  | v :: r => f v + tally f r

def edgeTally (f : V → Nat) : List (Edge V) → Nat
  | [] => 0
  | (a,b) :: r => f a + f b + edgeTally f r

def hit (v u : V) : Nat := if u = v then 1 else 0

theorem tally_erase_add (f : V → Nat) (w : V) {r : List V} (hw : w ∈ r) :
    tally f (r.erase w) + f w = tally f r := by
  induction r with
  | nil => simp at hw
  | cons v r ih =>
    by_cases hv : v = w
    · subst v
      simp [tally, Nat.add_comm]
    · have hw' : w ∈ r := by simpa [hv, Ne.symm hv] using hw
      have h := ih hw'
      have hbeq : (v == w) = false := by
        cases he : (v == w)
        · rfl
        · exact False.elim (hv (beq_iff_eq.mp he))
      simp [List.erase, hbeq, tally]
      omega

inductive Suffix (allowed : V → V → Bool) : List V → List (Edge V) → Prop
  | nil : Suffix allowed [] []
  | pair {v w : V} {r : List V} {m : List (Edge V)} :
      w ∈ r → allowed v w = true →
      Suffix allowed (r.erase w) m →
      Suffix allowed (v :: r) ((v,w) :: m)

/-- A matching suffix uses each free endpoint with its original multiplicity.
The statement also holds for arbitrary Nat-valued endpoint charges. -/
theorem endpoint_identity {allowed : V → V → Bool} {r : List V}
    {m : List (Edge V)} (hm : Suffix allowed r m) (f : V → Nat) :
    edgeTally f m = tally f r := by
  induction hm with
  | nil => rfl
  | @pair v w r m hw ha hs ih =>
    change f v + f w + edgeTally f m = f v + tally f r
    rw [ih]
    have h := tally_erase_add f w hw
    omega

def colorDeg (v : V) (c : Fin 3) : List (Colored V) → Nat
  | [] => 0
  | ((a,b),d) :: r =>
    (if d = c then hit v a + hit v b else 0) + colorDeg v c r

def tag (d : Fin 3) (m : List (Edge V)) : List (Colored V) := m.map (fun e => (e,d))

@[simp] theorem colorDeg_append (v : V) (c : Fin 3) (a b : List (Colored V)) :
    colorDeg v c (a ++ b) = colorDeg v c a + colorDeg v c b := by
  induction a with
  | nil => simp [colorDeg]
  | cons q a ih =>
    rcases q with ⟨⟨x,y⟩,d⟩
    simp [colorDeg,ih,Nat.add_assoc]

theorem colorDeg_tag (v : V) (c d : Fin 3) (m : List (Edge V)) :
    colorDeg v c (tag d m) = if d = c then edgeTally (hit v) m else 0 := by
  induction m with
  | nil => by_cases h : d = c <;> simp [tag,colorDeg,edgeTally,h]
  | cons q m ih =>
    rcases q with ⟨a,b⟩
    by_cases h : d = c <;> simp [tag,colorDeg,edgeTally,h] at * <;> omega

def colorProperty (verts : List V) (es : List (Edge V)) (cols : List (Colored V)) :
    Prop :=
  cols.map Prod.fst = es ∧ ∀ v ∈ verts, ∀ c : Fin 3, colorDeg v c cols = 1

def colorSeal (verts r : List V) (es : List (Edge V))
    (cols : List (Colored V)) (d : Fin 3) : Bool :=
  decide (cols.map Prod.fst = es) &&
  (verts.all fun v => ([0,1,2] : List (Fin 3)).all fun c =>
    decide (colorDeg v c cols + (if d = c then tally (hit v) r else 0) = 1))

theorem colorSeal_sound {allowed : V → V → Bool} {verts r : List V}
    {es : List (Edge V)} {m : List (Edge V)} {cols : List (Colored V)} {d : Fin 3}
    (hs : Suffix allowed r m) (hc : colorSeal verts r es cols d = true) :
    colorProperty verts (es ++ m) (cols ++ tag d m) := by
  simp only [colorSeal, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨he,hcol⟩ := hc
  constructor
  · simp [tag,List.map_map,he,Function.comp_def]
  · intro v hv c
    have hm : c ∈ ([0,1,2] : List (Fin 3)) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]
      change c.val = 0 ∨ c.val = 1 ∨ c.val = 2
      omega
    have hv' := List.all_eq_true.mp (List.all_eq_true.mp hcol v hv) c hm
    exact (by
      rw [colorDeg_append,colorDeg_tag,endpoint_identity hs]
      exact of_decide_eq_true hv')

def crossCount (s : V → Bool) : List (Edge V) → Nat
  | [] => 0
  | (a,b) :: r => (if s a = s b then 0 else 1) + crossCount s r

@[simp] theorem crossCount_append (s : V → Bool) (a b : List (Edge V)) :
    crossCount s (a ++ b) = crossCount s a + crossCount s b := by
  induction a with
  | nil => simp [crossCount]
  | cons q a ih =>
    rcases q with ⟨u,v⟩
    simp [crossCount,ih,Nat.add_assoc]

inductive Evidence (V : Type) where
  | noSeal
  | color (cs : List (Colored V)) (c : Fin 3)
  | cut (shoreVerts : List V)

end H1Prefix.Seals

namespace H1Prefix.Seals
variable {V : Type} [DecidableEq V]

def verifyAny (allowed : V → V → Bool) (gate : List (Edge V) → List V → Bool)
    (leaf : List (Edge V) → Bool) :
    Nat → List (Edge V) → List V → Bool
  | 0, p, r => if gate p r then true else if r.isEmpty then leaf p else false
  | k+1, p, r =>
    if gate p r then true else
    match r with
    | [] => leaf p
    | v::rest => rest.all fun w => if allowed v w then
        verifyAny allowed gate leaf k (p ++ [(v,w)]) (rest.erase w) else true

theorem verifyAny_sound (allowed : V → V → Bool) (gate : List (Edge V) → List V → Bool)
    (leaf : List (Edge V) → Bool) (good : List (Edge V) → Prop)
    (hSeal : ∀ p r m, gate p r = true → Suffix allowed r m → good (p ++ m))
    (hLeaf : ∀ p, leaf p = true → good p) {r m} (hs : Suffix allowed r m) :
    ∀ (fuel : Nat) (p : List (Edge V)), verifyAny allowed gate leaf fuel p r = true →
      good (p ++ m) := by
  induction hs with
  | nil =>
    intro fuel p h
    by_cases hp : gate p [] = true
    · exact hSeal p [] [] hp Suffix.nil
    · cases fuel <;> simp [verifyAny,hp] at h <;> simpa using hLeaf p h
  | @pair v w r m hw ha ht ih =>
    intro fuel p h
    by_cases hp : gate p (v::r) = true
    · exact hSeal p (v::r) ((v,w)::m) hp (.pair hw ha ht)
    · cases fuel with
      | zero => simp [verifyAny,hp] at h
      | succ k =>
        simp only [verifyAny,hp,if_false] at h
        have hw' := List.all_eq_true.mp h w hw
        have h' : verifyAny allowed gate leaf k (p ++ [(v,w)]) (r.erase w) = true := by
          simpa only [ha,if_true] using hw'
        simpa only [List.append_assoc,List.singleton_append] using ih k (p ++ [(v,w)]) h'

end H1Prefix.Seals
end

section
namespace H1Prefix.FourSevenSeven
open H1Prefix.Seals

def rings : List (Edge Nat) :=
  [(0,1),(1,2),(2,3),(3,0),
   (4,5),(5,6),(6,7),(7,8),(8,9),(9,10),(10,4),
   (11,12),(12,13),(13,14),(14,15),(15,16),(16,17),(17,11)]

def verts : List Nat := List.range 18
def allowed (u v : Nat) : Bool := decide (u < 11) != decide (v < 11)

def code (m : List (Edge Nat)) : Nat :=
  m.foldl (fun x e => 512*x + 32*e.1 + e.2) 0

structure Entry where
  fixed : List (Edge Nat)
  free : List Nat
  certs : List (Nat × Nat)

def pickColor (bits i : Nat) : Fin 3 :=
  if bits.testBit (2*i+1) then 2 else if bits.testBit (2*i) then 1 else 0

def colours (es : List (Edge Nat)) (bits : Nat) : List (Colored Nat) :=
  es.zipIdx.map (fun ei => (ei.1,pickColor bits ei.2))

def certGate (e : Entry) (p : List (Edge Nat)) (r : List Nat) : Bool :=
  match e.certs.find? (fun z => z.1 == code p) with
  | none => false
  | some (_,bits) =>
    colorSeal verts r ((rings ++ e.fixed) ++ p) (colours ((rings ++ e.fixed) ++ p) bits) 2

def check (e : Entry) : Bool :=
  verifyAny allowed (certGate e) (fun _ => false) 6 [] e.free

def Colourable (e : Entry) (m : List (Edge Nat)) : Prop :=
  ∃ col, colorProperty verts ((rings ++ e.fixed) ++ m) col

end H1Prefix.FourSevenSeven
end

section
end

section
end

section
end

section
end

section
end

section
end

section
end

section
end

section
end

section
end

section

end

section
end

section
end

section
end

section
end

section
end

section
end

section
end

section

end

section
end

section
end

section
end

section

end

section
end

section
end

section

end

section
end

section
end

section
end

section

end

section
end

section
end

section

end

section
namespace H1Prefix.FourSevenSeven
open H1Prefix.Seals

-- The 4-ring's two endpoints heading to the first 7-ring are 0 and d.
def freeFromFixed (fixed : List (Edge Nat)) : List Nat :=
  verts.filter fun v => !(fixed.any fun p => v == p.1 || v == p.2)

end H1Prefix.FourSevenSeven
end

section
open H1Prefix.Seals

namespace H1Prefix.Seals

variable {V : Type} [DecidableEq V]

/-- An involutive matching closed on a duplicate-free free list produces an
actual suffix in the exact first-free-vertex format used by the checker. -/
theorem suffix_of_closed_matching (allowed : V → V → Bool) (mate : V → V)
    (hm : ∀ v, mate (mate v) = v) (hn : ∀ v, mate v ≠ v)
    (r : List V) (hd : r.Nodup)
    (hclosed : ∀ v ∈ r, mate v ∈ r)
    (ha : ∀ v ∈ r, allowed v (mate v) = true) :
    ∃ es : List (Edge V), Suffix allowed r es ∧
      ∀ x y, ((x,y) ∈ es ∨ (y,x) ∈ es) ↔ x ∈ r ∧ mate x = y := by
  have hmInj : Function.Injective mate := by
    intro x y h
    exact (hm x).symm.trans ((congrArg mate h).trans (hm y))
  cases r with
  | nil =>
    exact ⟨[], Suffix.nil, by simp⟩
  | cons v r =>
    have hv : v ∈ v :: r := by simp
    have hw : mate v ∈ r :=
      (List.mem_cons.mp (hclosed v hv)).resolve_left (hn v)
    have hd' : r.Nodup := (List.nodup_cons.mp hd).2
    have sub {x : V} (h : x ∈ r.erase (mate v)) : x ∈ v :: r :=
      List.mem_cons.mpr (Or.inr (List.mem_of_mem_erase h))
    have hclosed' (x : V) (hx : x ∈ r.erase (mate v)) : mate x ∈ r.erase (mate v) := by
      have hx' := hd'.mem_erase_iff.mp hx
      apply hd'.mem_erase_iff.mpr
      refine ⟨fun h => (List.nodup_cons.mp hd).1 (hmInj h ▸ hx'.2), ?_⟩
      apply (List.mem_cons.mp (hclosed x (sub hx))).resolve_left
      intro h
      exact hx'.1 ((hm x).symm.trans (congrArg mate h))
    obtain ⟨es, hs, he⟩ := suffix_of_closed_matching allowed mate hm hn
      (r.erase (mate v)) (hd'.erase _) hclosed' (fun x hx => ha x (sub hx))
    refine ⟨(v,mate v) :: es, Suffix.pair hw (ha v hv) hs, ?_⟩
    intro x y
    constructor
    · rintro (h | h)
      · rcases List.mem_cons.mp h with h | h
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
          exact ⟨hv,rfl⟩
        · exact ⟨sub ((he x y).1 (Or.inl h)).1, ((he x y).1 (Or.inl h)).2⟩
      · rcases List.mem_cons.mp h with h | h
        · obtain ⟨hy,hx⟩ := Prod.mk.inj h
          exact ⟨List.mem_cons.mpr (Or.inr (hx.symm ▸ hw)),
            (congrArg mate hx).trans ((hm v).trans hy.symm)⟩
        · exact ⟨sub ((he x y).1 (Or.inr h)).1, ((he x y).1 (Or.inr h)).2⟩
    · rintro ⟨hx, hxy⟩
      subst y
      by_cases hxv : x = v
      · subst x
        exact Or.inl (by simp)
      by_cases hxw : x = mate v
      · subst x
        exact Or.inr (by simp [hm v])
      have hxr : x ∈ r.erase (mate v) :=
        hd'.mem_erase_iff.mpr ⟨hxw, (List.mem_cons.mp hx).resolve_left hxv⟩
      rcases (he x (mate x)).2 ⟨hxr,rfl⟩ with h | h
      · exact Or.inl (List.mem_cons.mpr (Or.inr h))
      · exact Or.inr (List.mem_cons.mpr (Or.inr h))
termination_by r.length
decreasing_by
  subst_vars
  simp_wf
  have he := List.length_erase_of_mem hw
  omega

end H1Prefix.Seals

namespace H1Prefix.FourSevenSeven

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

end H1Prefix.FourSevenSeven

namespace H1Prefix.FourSevenSeven

def ringAdj {n : Nat} [NeZero n] (i j : Fin n) : Prop := j = i + 1 ∨ i = j + 1

end H1Prefix.FourSevenSeven

namespace H1Prefix.CycleIndex

open SimpleGraph

def polygonSucc {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (by have h := i.isLt; omega)⟩

def cycleVertex {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hc : p.IsCycle) : Fin p.length ↪ V where
  toFun i := p.getVert i.val
  inj' := by
    intro i j h
    apply Fin.ext
    apply hc.getVert_injOn'
    · change i.val ≤ p.length - 1
      have hi := i.isLt
      omega
    · change j.val ≤ p.length - 1
      have hj := j.isLt
      omega
    · exact h

theorem cycleVertex_range {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hc : p.IsCycle) :
    Set.range (cycleVertex p hc) = p.toSubgraph.verts := by
  ext v
  rw [Walk.mem_verts_toSubgraph]
  constructor
  · rintro ⟨i, rfl⟩
    exact Walk.getVert_mem_support p _
  · intro hv
    obtain ⟨i, hi, hb⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    by_cases h : i < p.length
    · exact ⟨⟨i, h⟩, hi⟩
    · have hei : i = p.length := by omega
      have hn := hc.three_le_length
      refine ⟨⟨0, by omega⟩, ?_⟩
      change p.getVert 0 = v
      simpa [hei, Walk.getVert_length, Walk.getVert_zero] using hi

private theorem cycleVertex_succ {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hc : p.IsCycle) (i : Fin p.length) :
    cycleVertex p hc (polygonSucc i) = p.getVert (i.val + 1) := by
  change p.getVert ((i.val + 1) % p.length) = p.getVert (i.val + 1)
  by_cases h : i.val + 1 < p.length
  · rw [Nat.mod_eq_of_lt h]
  · have hi := i.isLt
    have he : i.val + 1 = p.length := by omega
    simp [he, Walk.getVert_length, Walk.getVert_zero]

theorem cycleVertex_adj {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hc : p.IsCycle) (i j : Fin p.length) :
    p.toSubgraph.Adj (cycleVertex p hc i) (cycleVertex p hc j) ↔
      j = polygonSucc i ∨ i = polygonSucc j := by
  constructor
  · intro h
    obtain ⟨k, he, hk⟩ := p.toSubgraph_adj_iff.mp h
    let a : Fin p.length := ⟨k, hk⟩
    change s(cycleVertex p hc a, p.getVert (a.val + 1)) =
      s(cycleVertex p hc i, cycleVertex p hc j) at he
    rw [← cycleVertex_succ p hc a, Sym2.eq_iff] at he
    rcases he with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · have ha := (cycleVertex p hc).injective h1
      have hb := (cycleVertex p hc).injective h2
      exact Or.inl (hb.symm.trans (congrArg polygonSucc ha))
    · have ha := (cycleVertex p hc).injective h1
      have hb := (cycleVertex p hc).injective h2
      exact Or.inr (hb.symm.trans (congrArg polygonSucc ha))
  · rintro (h | h)
    · rw [h, cycleVertex_succ p hc i]
      exact p.toSubgraph_adj_getVert i.isLt
    · rw [h, cycleVertex_succ p hc j]
      exact (p.toSubgraph_adj_getVert j.isLt).symm

end H1Prefix.CycleIndex
namespace H1Prefix.CycleIndex

open SimpleGraph

theorem orderedCycle {V : Type*} {G : SimpleGraph V} {u : V} {n : Nat}
    [NeZero n] (p : G.Walk u u) (hc : p.IsCycle) (hl : p.length = n) (hn : 1 < n := by decide) :
    ∃ f : Fin n ↪ V, Set.range f = p.toSubgraph.verts ∧
      ∀ i j, p.toSubgraph.Adj (f i) (f j) ↔ j = i + 1 ∨ i = j + 1 := by
  let e : Fin n ≃ Fin p.length := finCongr hl.symm
  let f : Fin n ↪ V := e.toEmbedding.trans (cycleVertex p hc)
  refine ⟨f, ?_, ?_⟩
  · rw [← cycleVertex_range p hc]
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, rfl⟩ := e.surjective i
      exact ⟨j, rfl⟩
  · intro i j
    have ho : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt hn
    have hs (a : Fin n) : polygonSucc (e a) = e (a+1) := by
      apply Fin.ext
      change (a.val+1) % p.length = (a+1).val
      rw [hl, Fin.val_add, ho]
    change p.toSubgraph.Adj (cycleVertex p hc (e i)) (cycleVertex p hc (e j)) ↔ _
    rw [cycleVertex_adj, hs i, hs j, e.injective.eq_iff, e.injective.eq_iff]

end H1Prefix.CycleIndex

namespace H1Prefix.FourSevenSeven

open SimpleGraph

abbrev Chart477 := Sum (Fin 4) (Sum (Fin 7) (Fin 7))
abbrev L4 (x : Fin 4) : Chart477 := .inl x
abbrev A7 (x : Fin 7) : Chart477 := .inr (.inl x)
abbrev B7 (x : Fin 7) : Chart477 := .inr (.inr x)

def chartNumber : Chart477 ≃ Fin 18 :=
  (Equiv.sumCongr (Equiv.refl (Fin 4)) finSumFinEquiv).trans finSumFinEquiv

@[simp] theorem chartNumber_l (i : Fin 4) : (chartNumber (L4 i)).val = i.val := rfl
@[simp] theorem chartNumber_a (i : Fin 7) : (chartNumber (A7 i)).val = 4 + i.val := rfl
@[simp] theorem chartNumber_b (i : Fin 7) : (chartNumber (B7 i)).val = 11 + i.val := by
  change 4 + (7 + i.val) = 11 + i.val
  omega

def chartRingAdj : Chart477 → Chart477 → Prop
  | .inl i, .inl j => ringAdj i j
  | .inr (.inl i), .inr (.inl j) => ringAdj i j
  | .inr (.inr i), .inr (.inr j) => ringAdj i j
  | _, _ => False

instance decidableChartRingAdj : DecidableRel chartRingAdj := by
  intro x y
  rcases x with i | (i | i) <;> rcases y with j | (j | j) <;>
    unfold chartRingAdj <;> try unfold ringAdj <;> infer_instance

end H1Prefix.FourSevenSeven

namespace H1Prefix.FourSevenSeven

open Finset

end H1Prefix.FourSevenSeven

namespace H1Prefix.FourSevenSeven

open H1Prefix.Seals

def inFixed (v : Nat) (fixed : List (Edge Nat)) : Prop :=
  ∃ a b : Nat, (a,b) ∈ fixed ∧ (v = a ∨ v = b)

private theorem free_iff (fixed : List (Edge Nat)) (v : Nat) :
    v ∈ freeFromFixed fixed ↔ v ∈ verts ∧ ¬ inFixed v fixed := by
  simp only [freeFromFixed, List.mem_filter]
  have hA : (fixed.any (fun p => v == p.1 || v == p.2)) = true ↔ inFixed v fixed := by
    simp only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq, inFixed]
    constructor
    · rintro ⟨⟨a,b⟩,h,e⟩
      exact ⟨a,b,h,e⟩
    · rintro ⟨a,b,h,e⟩
      exact ⟨(a,b),h,e⟩
  rw [Bool.not_eq_true', ← Bool.not_eq_true, hA]

end H1Prefix.FourSevenSeven

namespace H1Prefix.FourSevenSeven

open H1Prefix.Seals

end H1Prefix.FourSevenSeven

namespace H1Prefix.FourSevenSeven

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

end H1Prefix.FourSevenSeven

namespace H1Prefix.FourSevenSeven

end H1Prefix.FourSevenSeven

namespace H1Prefix.FourSevenSeven

open Finset

end H1Prefix.FourSevenSeven

namespace H1Prefix.FourSevenSeven

open Finset

end H1Prefix.FourSevenSeven

namespace H1Prefix.FourSevenSeven

open Finset H1Prefix.Seals

end H1Prefix.FourSevenSeven

namespace H1Prefix.FourSevenSeven

open H1Prefix.Seals

end H1Prefix.FourSevenSeven

namespace H1Prefix.FourSevenSeven

open Finset H1Prefix.Seals

end H1Prefix.FourSevenSeven

namespace H1Prefix.FourSevenSeven

open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

end H1Prefix.FourSevenSeven

namespace H1Prefix.FourSevenSeven

open SimpleGraph H1Prefix.CycleIndex

private def sumEmbedding {U W V : Type*} (f : U ↪ V) (g : W ↪ V)
    (hfg : Disjoint (Set.range f) (Set.range g)) : Sum U W ↪ V where
  toFun := Sum.elim f g
  inj' := by
    intro a b h
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (f.injective h)
    · exact (Set.disjoint_left.mp hfg ⟨a,rfl⟩ ⟨b,h.symm⟩).elim
    · exact (Set.disjoint_left.mp hfg ⟨b,rfl⟩ ⟨a,h⟩).elim
    · exact congrArg Sum.inr (g.injective h)

private theorem sumEmbedding_range {U W V : Type*} (f : U ↪ V) (g : W ↪ V)
    (hfg : Disjoint (Set.range f) (Set.range g)) :
    Set.range (sumEmbedding f g hfg) = Set.range f ∪ Set.range g := by
  ext v
  constructor
  · rintro ⟨x,h⟩
    rcases x with a | b
    · exact Or.inl ⟨a,h⟩
    · exact Or.inr ⟨b,h⟩
  · rintro (⟨a,h⟩ | ⟨b,h⟩)
    · exact ⟨.inl a,h⟩
    · exact ⟨.inr b,h⟩

end H1Prefix.FourSevenSeven

namespace H1Prefix.FourSevenSeven

open Finset SimpleGraph H1Prefix.Seals

/-- Ordinary graph cut at a support; no cycle ownership or labeling occurs in its definition. -/
noncomputable def supportCut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter fun e => ∃ a b : V, e = s(a,b) ∧ a ∈ S ∧ b ∉ S

end H1Prefix.FourSevenSeven

namespace H1Prefix.Seals
open SimpleGraph

def otherEndpoints (v : Nat) (c : Fin 3) (cols : List (Colored Nat)) : List Nat :=
  cols.filterMap fun ((a,b),d) =>
    if d = c then
      if a = v then some b else if b = v then some a else none
    else none

theorem otherEndpoints_length {v : Nat} {c : Fin 3} {cols : List (Colored Nat)}
    (hl : ∀ i ∈ cols, i.1.1 ≠ i.1.2) :
    (otherEndpoints v c cols).length = colorDeg v c cols := by
  induction cols with
  | nil => rfl
  | cons i cols ih =>
    rcases i with ⟨⟨a,b⟩,d⟩
    have hab : a ≠ b := hl ((a,b),d) (by simp)
    have ht := ih (fun j hj => hl j (by simp [hj]))
    by_cases hd : d = c <;> by_cases ha : a = v <;> by_cases hb : b = v <;>
      simp_all [otherEndpoints, colorDeg,hit, Nat.add_comm]

theorem mem_otherEndpoints {v t : Nat} {c : Fin 3} {cols : List (Colored Nat)} :
    t ∈ otherEndpoints v c cols ↔ ((v,t),c) ∈ cols ∨ ((t,v),c) ∈ cols := by
  simp only [otherEndpoints, List.mem_filterMap]
  constructor
  · rintro ⟨⟨⟨a,b⟩,d⟩,hm,he⟩
    by_cases hd : d = c <;> simp [hd] at he
    subst d
    by_cases ha : a = v
    · subst a
      simp at he
      subst b
      exact Or.inl hm
    · by_cases hb : b = v <;> simp [ha,hb] at he
      subst b
      subst a
      exact Or.inr hm
  · rintro (h|h)
    · exact ⟨((v,t),c),h,by simp⟩
    · refine ⟨((t,v),c),h,?_⟩
      by_cases ht : t = v <;> simp [ht]

/-- A degree-one certificate on each color gives a symmetric proper edge labeling. -/
theorem tait_of_colorProperty_indexed {V : Type*} (G : SimpleGraph V)
    {HRange : List Nat} {es : List (Edge Nat)} {cols : List (Colored Nat)}
    (num : V → Nat) (hnum : Function.Injective num)
    (hv : ∀ v, num v ∈ HRange)
    (hadj : ∀ a b, G.Adj a b ↔ (num a,num b) ∈ es ∨ (num b,num a) ∈ es)
    (hl : ∀ p ∈ es, p.1 ≠ p.2)
    (hCol : colorProperty HRange es cols) :
    ∃ colour : V → V → Fin 3,
      (∀ a b, colour a b = colour b a) ∧
      ∀ v ⦃a b⦄, G.Adj v a → G.Adj v b → colour v a = colour v b → a = b := by
  classical
  let has (a b : V) (c : Fin 3) :=
    ((num a,num b),c) ∈ cols ∨ ((num b,num a),c) ∈ cols
  have hSym (a b : V) : (∃ c, has a b c) ↔ ∃ c, has b a c := by
    simp only [has, or_comm]
  have avail {a b : V} (h : G.Adj a b) : ∃ c, has a b c := by
    rcases (hadj a b).1 h with h|h
    · rw [← hCol.1] at h
      obtain ⟨p,hp,hpval⟩ := List.mem_map.mp h
      exact ⟨p.2, Or.inl (by simpa [← hpval] using hp)⟩
    · rw [← hCol.1] at h
      obtain ⟨p,hp,hpval⟩ := List.mem_map.mp h
      exact ⟨p.2, Or.inr (by simpa [← hpval] using hp)⟩
  let c (a b : V) : Fin 3 := if h : ∃ i, has a b i then Classical.choose h else 0
  refine ⟨c, ?_, ?_⟩
  · intro a b
    have hh : (fun d => has a b d) = (fun d => has b a d) := by
      funext d
      exact propext or_comm
    unfold c
    simp only [hh]
  · intro v a b ha hb hc
    apply hnum
    have ha' : has v a (c v a) := by simpa [c, dif_pos (avail ha)] using Classical.choose_spec (avail ha)
    have hb' : has v b (c v a) := by
      rw [hc]
      simpa [c, dif_pos (avail hb)] using Classical.choose_spec (avail hb)
    have len : (otherEndpoints (num v) (c v a) cols).length = 1 := by
      rw [otherEndpoints_length, hCol.2 _ (hv v)]
      exact fun p hp => hl p.1 (by rw [← hCol.1]; exact List.mem_map.mpr ⟨p,hp,rfl⟩)
    rcases List.length_eq_one_iff.mp len with ⟨x,hx⟩
    have hxa := mem_otherEndpoints.mpr ha'
    have hxb := mem_otherEndpoints.mpr hb'
    rw [hx] at hxa hxb
    simpa using (List.mem_singleton.mp hxa).trans (List.mem_singleton.mp hxb).symm

end H1Prefix.Seals

namespace H1Prefix.Seals
open SimpleGraph

noncomputable def excludeColor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (color : V → V → Fin 3) (hsym : ∀ a b, color a b = color b a) (k : Fin 3) :
    Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter (Sym2.lift ⟨fun a b => color a b ≠ k,
    fun a b => propext (by change color a b ≠ k ↔ color b a ≠ k; rw [hsym a b])⟩)

private theorem incident_adjacency_color_filter_card {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (color : V → V → Fin 3) (hsym : ∀ a b, color a b = color b a)
    (hinj : ∀ v ⦃a b⦄, G.Adj v a → G.Adj v b → color v a = color v b → a = b)
    (hcub : ∀ v, (G.neighborFinset v).card = 3) (v : V) (k : Fin 3) :
    let S := excludeColor G color hsym k
    (S.filter (v ∈ ·)).card = 2 := by
  classical
  let c := color v
  let R := (G.neighborFinset v).filter (fun a => c a ≠ k)
  let S := excludeColor G color hsym k
  change (S.filter (v ∈ ·)).card = 2
  have gInj : Set.InjOn c (G.neighborFinset v) := by
    intro a ha b hb h
    exact hinj v (G.mem_neighborFinset v a |>.mp ha) (G.mem_neighborFinset v b |>.mp hb) h
  have img : (G.neighborFinset v).image c = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn gInj, hcub]
    rfl
  have rimg : R.image c = Finset.univ.erase k := by
    ext x
    simp only [Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact (Finset.mem_filter.mp ha).2
    · intro h
      have hx : x ∈ (G.neighborFinset v).image c := by rw [img]; exact Finset.mem_univ _
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨a,Finset.mem_filter.mpr ⟨ha,h⟩,rfl⟩
  have nr : R.card = 2 := by
    rw [← Finset.card_image_of_injOn (s := R) (f := c)
      (fun _ ha _ hb h => gInj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 h),
      rimg,Finset.card_erase_of_mem (Finset.mem_univ k)]
    rfl
  have eqR : R.image (fun a => s(v,a)) = S.filter (v ∈ ·) := by
    ext z
    induction z using Sym2.inductionOn with
    | hf a b =>
      simp only [Finset.mem_image,Finset.mem_filter,S,R,excludeColor,SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet,Sym2.lift_mk,Sym2.mem_iff,Sym2.eq_iff]
      constructor
      · rintro ⟨x,⟨hx,hkx⟩, h | h⟩
        · rcases h with ⟨rfl,rfl⟩
          exact ⟨⟨(G.mem_neighborFinset _ _).mp hx,hkx⟩,Or.inl rfl⟩
        · rcases h with ⟨rfl,rfl⟩
          exact ⟨⟨((G.mem_neighborFinset _ _).mp hx).symm,by rwa [hsym]⟩,Or.inr rfl⟩
      · rintro ⟨⟨h,hk⟩, rfl | rfl⟩
        · exact ⟨b,⟨(G.mem_neighborFinset _ _).mpr h,hk⟩,Or.inl ⟨rfl,rfl⟩⟩
        · exact ⟨a,⟨(G.mem_neighborFinset _ _).mpr h.symm,by simpa only [c, ← hsym a v] using hk⟩,Or.inr ⟨rfl,rfl⟩⟩
  rw [← eqR, Finset.card_image_of_injective _ (fun a b h => by
    rcases Sym2.eq_iff.mp h with ⟨_,h⟩ | ⟨h₁,h₂⟩
    · exact h
    · exact h₂.trans h₁),nr]

theorem even_pair_of_symmetric_proper {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (color : V → V → Fin 3) (hsym : ∀ a b, color a b = color b a)
    (hinj : ∀ v ⦃a b⦄, G.Adj v a → G.Adj v b → color v a = color v b → a = b)
    (hcub : ∀ v, (G.neighborFinset v).card = 3) :
    ∃ X Y : Finset (Sym2 V), X ⊆ G.edgeFinset ∧ Y ⊆ G.edgeFinset ∧
      (∀ v, Even (X.filter (v ∈ ·)).card) ∧ (∀ v, Even (Y.filter (v ∈ ·)).card) ∧
      X ∪ Y = G.edgeFinset := by
  classical
  let S (k : Fin 3) := excludeColor G color hsym k
  refine ⟨S 1,S 2,(by apply Finset.filter_subset),(by apply Finset.filter_subset),?_,?_,?_⟩
  · intro v
    rw [incident_adjacency_color_filter_card G color hsym hinj hcub v 1]
    exact ⟨1,rfl⟩
  · intro v
    rw [incident_adjacency_color_filter_card G color hsym hinj hcub v 2]
    exact ⟨1,rfl⟩
  · ext z
    induction z using Sym2.inductionOn with
    | hf a b =>
      simp only [Finset.mem_union,S,excludeColor,Finset.mem_filter,Sym2.lift_mk]
      constructor
      · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
      · intro h
        by_cases k : color a b = 1
        · exact Or.inr ⟨h,by rw [k]; decide⟩
        · exact Or.inl ⟨h,k⟩

end H1Prefix.Seals

namespace H1Prefix.FourSevenSeven
open Finset SimpleGraph H1Prefix.Seals

def noSmallCyclicCut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ S : Set V, (∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.toSubgraph.verts ⊆ S) →
    (∃ (v : V) (q : G.Walk v v), q.IsCycle ∧ q.toSubgraph.verts ⊆ Sᶜ) →
    4 ≤ (supportCut G S).card

end H1Prefix.FourSevenSeven

namespace H1Prefix.FourSevenSeven
open Finset SimpleGraph H1Prefix.Seals

end H1Prefix.FourSevenSeven

end

section

/- The portable graph handlers and cloud graph handlers use the same proof
interfaces.  This module keeps the original import name while reusing the
single checked canonical definitions rather than redeclaring them. -/
end

section

namespace H1Prefix.FiveFiveSixLinked
open SimpleGraph H1Prefix.CycleIndex H1Prefix.Seals

abbrev Chart := Fin 5 ⊕ (Fin 5 ⊕ Fin 6)
abbrev S0 (i : Fin 5) : Chart := .inl i
abbrev S1 (i : Fin 5) : Chart := .inr (.inl i)
abbrev S2 (i : Fin 6) : Chart := .inr (.inr i)

def tag : Chart → Nat
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

def ringAdj : Chart → Chart → Prop
  | .inl i,.inl j => j=i+1 ∨ i=j+1
  | .inr (.inl i),.inr (.inl j) => j=i+1 ∨ i=j+1
  | .inr (.inr i),.inr (.inr j) => j=i+1 ∨ i=j+1
  | _,_ => False

instance : DecidableRel ringAdj := by
  intro x y
  rcases x with x | (x | x) <;> rcases y with y | (y | y) <;>
    unfold ringAdj <;> infer_instance

def number : Chart ≃ Fin 16 :=
  (Equiv.sumCongr (Equiv.refl (Fin 5)) finSumFinEquiv).trans finSumFinEquiv

def label (x : Chart) : Nat := (number x).val
def decode (z : Nat) : Chart := number.symm ⟨z%16,Nat.mod_lt _ (by decide)⟩
theorem label_inj : Function.Injective label := fun _ _ h => number.injective (Fin.ext h)
@[simp] theorem decode_label (x : Chart) : decode (label x) = x := by
  apply number.injective
  simp [decode,label,Nat.mod_eq_of_lt (number x).isLt]
theorem label_decode {x : Nat} (hx : x < 16) : label (decode x) = x := by
  simp [decode,label,Nat.mod_eq_of_lt hx]
private def sumEmbedding {U W V : Type*} (f : U ↪ V) (g : W ↪ V)
    (hfg : Disjoint (Set.range f) (Set.range g)) : Sum U W ↪ V where
  toFun := Sum.elim f g
  inj' := by
    intro a b h
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (f.injective h)
    · exact (Set.disjoint_left.mp hfg ⟨a,rfl⟩ ⟨b,h.symm⟩).elim
    · exact (Set.disjoint_left.mp hfg ⟨b,rfl⟩ ⟨a,h⟩).elim
    · exact congrArg Sum.inr (g.injective h)

private theorem sumEmbedding_range {U W V : Type*} (f : U ↪ V) (g : W ↪ V)
    (hfg : Disjoint (Set.range f) (Set.range g)) :
    Set.range (sumEmbedding f g hfg) = Set.range f ∪ Set.range g := by
  ext v
  constructor
  · rintro ⟨x,h⟩
    rcases x with a | b
    · exact Or.inl ⟨a,h⟩
    · exact Or.inr ⟨b,h⟩
  · rintro (⟨a,h⟩ | ⟨b,h⟩)
    · exact ⟨.inl a,h⟩
    · exact ⟨.inr b,h⟩

theorem ordered556 {V : Type*} [Finite V] {F : SimpleGraph V} {u v w : V}
    (p : F.Walk u u) (q : F.Walk v v) (r : F.Walk w w)
    (hp : p.IsCycle) (hq : q.IsCycle) (hr : r.IsCycle)
    (hp5 : p.length=5) (hq5 : q.length=5) (hr6 : r.length=6)
    (dpq : Disjoint p.toSubgraph.verts q.toSubgraph.verts)
    (dpr : Disjoint p.toSubgraph.verts r.toSubgraph.verts)
    (dqr : Disjoint q.toSubgraph.verts r.toSubgraph.verts)
    (hspan : p.toSubgraph.verts ∪ (q.toSubgraph.verts ∪ r.toSubgraph.verts) = Set.univ)
    (hF : ∀ a, (F.neighborSet a).ncard = 2) :
    ∃ E : Chart ≃ V,
      (∀ x, E x ∈ p.toSubgraph.verts ↔ tag x = 0) ∧
      (∀ x, E x ∈ r.toSubgraph.verts ↔ tag x = 2) ∧
      ∀ x y, F.Adj (E x) (E y) ↔ ringAdj x y := by
  obtain ⟨a,ar,aa⟩ := orderedCycle p hp hp5
  obtain ⟨b,br,ba⟩ := orderedCycle q hq hq5
  obtain ⟨c,cr,ca⟩ := orderedCycle r hr hr6
  have dbc : Disjoint (Set.range b) (Set.range c) := by rwa [br,cr]
  let bc := sumEmbedding b c dbc
  have bcr : Set.range bc = q.toSubgraph.verts ∪ r.toSubgraph.verts := by rw [sumEmbedding_range,br,cr]
  have dabc : Disjoint (Set.range a) (Set.range bc) := by
    rw [ar,bcr]
    exact disjoint_sup_right.mpr ⟨dpq,dpr⟩
  let f := sumEmbedding a bc dabc
  have fr : Set.range f = Set.univ := by rw [sumEmbedding_range,ar,bcr,hspan]
  have surj : Function.Surjective f := by
    intro t
    have h : t ∈ Set.range f := by rw [fr]; trivial
    exact h
  let E : Chart ≃ V := Equiv.ofBijective f ⟨f.injective,surj⟩
  have M0 (i : Fin 5) : E (S0 i) ∈ p.toSubgraph.verts := by rw [← ar]; exact ⟨i,rfl⟩
  have M1 (i : Fin 5) : E (S1 i) ∈ q.toSubgraph.verts := by rw [← br]; exact ⟨i,rfl⟩
  have M2 (i : Fin 6) : E (S2 i) ∈ r.toSubgraph.verts := by rw [← cr]; exact ⟨i,rfl⟩
  have subEq {z : V} (s : F.Walk z z) (hs : s.IsCycle) (t : V)
      (ht : t ∈ s.toSubgraph.verts) : s.toSubgraph.neighborSet t = F.neighborSet t := by
    have hsub : s.toSubgraph.neighborSet t ⊆ F.neighborSet t := fun _ h => h.adj_sub
    apply Set.eq_of_subset_of_ncard_le hsub _ (Set.toFinite _)
    rw [hF,hs.ncard_neighborSet_toSubgraph_eq_two (s.mem_verts_toSubgraph.mp ht)]
  have A0 (i : Fin 5) (j : Chart) :
      F.Adj (E (S0 i)) (E j) ↔ p.toSubgraph.Adj (E (S0 i)) (E j) := by
    change E j ∈ F.neighborSet _ ↔ E j ∈ p.toSubgraph.neighborSet _
    rw [subEq p hp _ (M0 i)]
  have A1 (i : Fin 5) (j : Chart) :
      F.Adj (E (S1 i)) (E j) ↔ q.toSubgraph.Adj (E (S1 i)) (E j) := by
    change E j ∈ F.neighborSet _ ↔ E j ∈ q.toSubgraph.neighborSet _
    rw [subEq q hq _ (M1 i)]
  have A2 (i : Fin 6) (j : Chart) :
      F.Adj (E (S2 i)) (E j) ↔ r.toSubgraph.Adj (E (S2 i)) (E j) := by
    change E j ∈ F.neighborSet _ ↔ E j ∈ r.toSubgraph.neighborSet _
    rw [subEq r hr _ (M2 i)]
  have tagP (z : Chart) : E z ∈ p.toSubgraph.verts ↔ tag z = 0 := by
    rcases z with z | (z | z)
    · exact iff_of_true (M0 z) rfl
    · exact iff_of_false (fun h => Set.disjoint_left.mp dpq h (M1 z)) (by simp [tag])
    · exact iff_of_false (fun h => Set.disjoint_left.mp dpr h (M2 z)) (by simp [tag])
  have tagR (z : Chart) : E z ∈ r.toSubgraph.verts ↔ tag z = 2 := by
    rcases z with z | (z | z)
    · exact iff_of_false (fun h => Set.disjoint_left.mp dpr (M0 z) h) (by simp [tag])
    · exact iff_of_false (fun h => Set.disjoint_left.mp dqr (M1 z) h) (by simp [tag])
    · exact iff_of_true (M2 z) rfl
  refine ⟨E,tagP,tagR,?_⟩
  intro i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j)
  · rw [A0]; exact aa i j
  · rw [A0]; exact iff_of_false (fun h => Set.disjoint_left.mp dpq (p.toSubgraph.edge_vert h.symm) (M1 j)) id
  · rw [A0]; exact iff_of_false (fun h => Set.disjoint_left.mp dpr (p.toSubgraph.edge_vert h.symm) (M2 j)) id
  · rw [A1]; exact iff_of_false (fun h => Set.disjoint_left.mp dpq (M0 j) (q.toSubgraph.edge_vert h.symm)) id
  · rw [A1]; exact ba i j
  · rw [A1]; exact iff_of_false (fun h => Set.disjoint_left.mp dqr (q.toSubgraph.edge_vert h.symm) (M2 j)) id
  · rw [A2]; exact iff_of_false (fun h => Set.disjoint_left.mp dpr (M0 j) (r.toSubgraph.edge_vert h.symm)) id
  · rw [A2]; exact iff_of_false (fun h => Set.disjoint_left.mp dqr (M1 j) (r.toSubgraph.edge_vert h.symm)) id
  · rw [A2]; exact ca i j

end H1Prefix.FiveFiveSixLinked
end

section
namespace H1Prefix.FiveFiveSixLinked
open Finset SimpleGraph
open H1Prefix.FourSevenSeven (supportCut noSmallCyclicCut)
theorem ringAdj_tag {x y : Chart} (h : ringAdj x y) : tag x = tag y := by
  rcases x with x | (x | x) <;> rcases y with y | (y | y) <;> first | rfl | exact h.elim
theorem tag_cases : ∀ x : Chart, tag x=0 ∨ tag x=1 ∨ tag x=2 := by decide +kernel

def crossPorts (m : Chart → Chart) (side : Nat → Bool) : Finset Chart :=
  univ.filter fun x => side (tag x)=true ∧ side (tag (m x))=false

theorem crossPorts_eq_cut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E : Chart ≃ V)
    (m : Chart → Chart) (side : Nat → Bool)
    (hG : ∀ x y, G.Adj (E x) (E y) ↔ ringAdj x y ∨ m x=y) :
    (crossPorts m side).card =
      (supportCut G {x | side (tag (E.symm x)) = true}).card := by
  classical
  have memP (x : Chart) : x ∈ crossPorts m side ↔
    side (tag x)=true ∧ side (tag (m x))=false := by simp [crossPorts]
  apply Finset.card_bij (fun x _ => s(E x,E (m x)))
  · intro x hx
    obtain ⟨h₀,h₁⟩ := (memP x).1 hx
    simp only [supportCut,Finset.mem_filter]
    refine ⟨SimpleGraph.mem_edgeFinset.mpr ((hG _ _).2 (Or.inr rfl)),E x,E (m x),rfl,?_,?_⟩ <;> simpa
  · intro x hx y hy h
    obtain ⟨h₀,h₁⟩ := (memP x).1 hx
    obtain ⟨h₂,h₃⟩ := (memP y).1 hy
    rcases Sym2.eq_iff.mp h with h|h
    · exact E.injective h.1
    · have hh := E.injective h.1
      rw [hh,h₃] at h₀
      cases h₀
  · intro z hz
    simp only [supportCut,Finset.mem_filter] at hz
    obtain ⟨hZ,⟨u,v,hpair,hu,hv⟩⟩ := hz
    obtain ⟨x,rfl⟩ := E.surjective u
    obtain ⟨y,rfl⟩ := E.surjective v
    have hx : side (tag x) = true := by simpa using hu
    have hy : side (tag y) = false := by simpa using hv
    have hadj : G.Adj (E x) (E y) := by rw [hpair] at hZ; exact SimpleGraph.mem_edgeFinset.mp hZ
    have hm : m x=y := ((hG x y).1 hadj).resolve_left (fun h => by
      have ht := ringAdj_tag h
      rw [ht,hy] at hx
      cases hx)
    exact ⟨x,(memP _).2 ⟨hx,by rwa [hm]⟩,by rw [hm,hpair]⟩

def tagPart (i : Nat) : Finset Chart :=
  univ.filter fun x => tag x=i

def pairPart (m : Chart → Chart) (i j : Nat) : Finset Chart :=
  (tagPart i).filter fun x => tag (m x)=j

def pairCount (m : Chart → Chart) (i j : Nat) : Nat := (pairPart m i j).card

theorem tagPart_card : (tagPart 0).card = 5 ∧ (tagPart 1).card = 5 ∧ (tagPart 2).card = 6 := by decide +kernel
theorem pairCount_symm (m : Chart → Chart) (hm : Function.Involutive m) (i j : Nat) :
    pairCount m i j = pairCount m j i := by
  apply Finset.card_bij (fun v _ => m v)
  · intro v h
    simp [pairPart,tagPart] at h ⊢
    exact ⟨h.2, (congrArg tag (hm v)).trans h.1⟩
  · intro v hv u hu h
    exact hm.injective h
  · intro v h
    refine ⟨m v, ?_, hm v⟩
    simp [pairPart,tagPart] at h ⊢
    exact ⟨h.2, (congrArg tag (hm v)).trans h.1⟩

private theorem pairPart_disjoint (m : Chart → Chart)
    (i j k l : Nat) (h : i ≠ k ∨ j ≠ l) :
    Disjoint (pairPart m i j) (pairPart m k l) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  simp only [pairPart,tagPart,Finset.mem_filter,Finset.mem_univ,true_and] at hx hy
  exact h.elim (fun ne => ne (hx.1.symm.trans hy.1)) (fun ne => ne (hx.2.symm.trans hy.2))

theorem pairCount_row (m : Chart → Chart) (i : Nat) :
    pairCount m i 0 + pairCount m i 1 + pairCount m i 2 = (tagPart i).card := by
  let A := pairPart m i 0
  let B := pairPart m i 1
  let C := pairPart m i 2
  have hAB : Disjoint A B := pairPart_disjoint _ _ _ _ _ (Or.inr (by decide))
  have hABC : Disjoint (A ∪ B) C :=
    disjoint_sup_left.mpr ⟨pairPart_disjoint _ _ _ _ _ (Or.inr (by decide)),
      pairPart_disjoint _ _ _ _ _ (Or.inr (by decide))⟩
  have hd : (A ∪ B) ∪ C = tagPart i := by
    ext v
    have ht := tag_cases (m v)
    simp only [A,B,C,pairPart,tagPart,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  change A.card + B.card + C.card = _
  rw [← Finset.card_union_of_disjoint hAB,← Finset.card_union_of_disjoint hABC,hd]

def sixSide (i : Nat) : Bool := decide (i = 2)
theorem cross_six (m : Chart → Chart) :
    (crossPorts m sixSide).card = pairCount m 2 0 + pairCount m 2 1 := by
  let A := pairPart m 2 0
  let B := pairPart m 2 1
  have hAB : Disjoint A B := pairPart_disjoint _ _ _ _ _ (Or.inr (by decide))
  have hE : crossPorts m sixSide = A ∪ B := by
    ext v
    have ht := tag_cases (m v)
    simp only [crossPorts,sixSide,Finset.mem_filter,Finset.mem_univ,true_and,
      decide_eq_true_eq,decide_eq_false_iff_not, A,B,pairPart,tagPart,Finset.mem_union]
    omega
  rw [hE,Finset.card_union_of_disjoint hAB]
  rfl

private theorem chord_options :
    ∀ x y : Chart, tag x=tag y → x≠y → ¬ ringAdj x y →
      (∃ z, ringAdj x z ∧ ringAdj y z) ∨ (∃ i : Fin 6, x=S2 i ∧ y=S2 (i+3)) :=
  by decide +kernel
theorem chord_classify {V : Type*} (G : SimpleGraph V) (E : Chart ≃ V)
    (m : Chart → Chart) (hn : ∀ x, m x ≠ x) (htri : G.CliqueFree 3)
    (hG : ∀ x y, G.Adj (E x) (E y) ↔ ringAdj x y ∨ m x=y)
    (hSep : ∀ x, ¬ ringAdj x (m x)) :
    ∀ x, tag x = tag (m x) → ∃ i : Fin 6, x=S2 i ∧ m x=S2 (i+3) := by
  intro x ht
  rcases chord_options x (m x) ht (Ne.symm (hn x)) (hSep x) with ⟨z,hz,hz'⟩ | hd
  · have a := (hG x (m x)).2 (Or.inr rfl)
    have b := (hG x z).2 (Or.inl hz)
    have c := (hG (m x) z).2 (Or.inl hz')
    exact ((G.isIndepSet_neighborSet_of_triangleFree htri (E z)) b.symm c.symm a.ne a).elim
  · exact hd

theorem diag_pent (m : Chart → Chart)
    (hc : ∀ x, tag x = tag (m x) → ∃ i : Fin 6, x=S2 i ∧ m x=S2 (i+3))
    (i : Nat) (hi : i ≠ 2 := by decide) : pairCount m i i = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have ht : tag x=i ∧ tag (m x)=i := by simpa [tagPart,pairPart] using hx
  obtain ⟨z,hz,_⟩ := hc x (ht.1.trans ht.2.symm)
  rw [hz] at ht
  exact hi ht.1.symm

theorem six_diag_cases (m : Chart → Chart) (hm : Function.Involutive m)
    (hn : ∀ x, m x ≠ x) (hc : 4 ≤ (crossPorts m sixSide).card) :
    pairCount m 2 2 = 0 ∨ pairCount m 2 2 = 2 := by
  have r := pairCount_row m 2
  rw [tagPart_card.2.2] at r
  rw [cross_six] at hc
  by_cases h : pairCount m 2 2 = 0
  · exact Or.inl h
  · right
    have hp : 0 < (pairPart m 2 2).card := by unfold pairCount at h; omega
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hp
    have hmx : m x ∈ pairPart m 2 2 := by
      simp [pairPart,tagPart] at hx ⊢
      exact ⟨hx.2,by simpa only [hm x] using hx.1⟩
    have hl : 1 < (pairPart m 2 2).card :=
      Finset.one_lt_card.mpr ⟨x,hx,m x,hmx,Ne.symm (hn x)⟩
    change 1 < pairCount m 2 2 at hl
    omega

theorem pent_pair_cases (m : Chart → Chart) (hm : Function.Involutive m)
    (h0 : pairCount m 0 0 = 0) (h1 : pairCount m 1 1 = 0)
    (hr : pairCount m 2 2 = 0 ∨ pairCount m 2 2 = 2) :
    (pairCount m 2 2 = 0 ∧ pairCount m 0 1 = 2) ∨
      (pairCount m 2 2 = 2 ∧ pairCount m 0 1 = 3) := by
  have a := pairCount_row m 0
  have b := pairCount_row m 1
  have c := pairCount_row m 2
  rw [tagPart_card.1] at a
  rw [tagPart_card.2.1] at b
  rw [tagPart_card.2.2] at c
  rw [pairCount_symm m hm 1 0] at b
  rw [pairCount_symm m hm 2 0,pairCount_symm m hm 2 1] at c
  omega

end H1Prefix.FiveFiveSixLinked
end

section
namespace H1Prefix.FiveFiveSixLinked
open Finset
abbrev Wire := Fin 5 × Fin 5
def idx0 : Chart → Fin 5 | .inl i => i | _ => 0
def idx1 : Chart → Fin 5 | .inr (.inl i) => i | _ => 0
theorem idx0_spec : ∀ x : Chart, tag x=0 → S0 (idx0 x)=x := by decide +kernel
theorem idx1_spec : ∀ x : Chart, tag x=1 → S1 (idx1 x)=x := by decide +kernel
noncomputable def wires (m : Chart → Chart) : List Wire :=
  (pairPart m 0 1).toList.map fun x => (idx0 x, idx1 (m x))
theorem wires_length (m : Chart → Chart) : (wires m).length = pairCount m 0 1 := by
  simp [wires,pairCount]
theorem wire_mem (m : Chart → Chart) (x y : Fin 5) :
    (x,y) ∈ wires m ↔ m (S0 x) = S1 y := by
  unfold wires
  rw [List.mem_map]
  constructor
  · rintro ⟨z,hz,hq⟩
    have ht : tag z=0 ∧ tag (m z)=1 := by simpa [pairPart,tagPart] using hz
    have h1 : idx0 z = x := congrArg Prod.fst hq
    have h2 : idx1 (m z) = y := congrArg Prod.snd hq
    rw [← h1,← h2,idx0_spec _ ht.1,idx1_spec _ ht.2]
  · intro h
    refine ⟨S0 x, ?_, by simp [idx0,idx1,h]⟩
    have hmTag : tag (m (S0 x)) = 1 := by rw [h]; rfl
    simpa only [pairPart,tagPart,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and] using And.intro (show tag (S0 x) = 0 from rfl) hmTag
theorem wires_nodup (m : Chart → Chart) (hm : Function.Involutive m) :
    ((wires m).map Prod.fst).Nodup ∧ ((wires m).map Prod.snd).Nodup := by
  unfold wires
  simp only [List.map_map,List.nodup_iff_pairwise_ne,List.pairwise_map,Function.comp_apply]
  have h := (pairPart m 0 1).nodup_toList
  rw [List.nodup_iff_pairwise_ne] at h
  constructor
  · apply h.imp_of_mem
    intro a b ha hb hn hh
    have ta : tag a=0 := by simpa [pairPart,tagPart] using And.left (show tag a=0 ∧ tag (m a)=1 by simpa [pairPart,tagPart] using ha)
    have tb : tag b=0 := by simpa [pairPart,tagPart] using And.left (show tag b=0 ∧ tag (m b)=1 by simpa [pairPart,tagPart] using hb)
    exact hn ((idx0_spec a ta).symm.trans ((congrArg S0 hh).trans (idx0_spec b tb)))
  · apply h.imp_of_mem
    intro a b ha hb hn hh
    have ta := (show tag a=0 ∧ tag (m a)=1 by simpa [pairPart,tagPart] using ha).2
    have tb := (show tag b=0 ∧ tag (m b)=1 by simpa [pairPart,tagPart] using hb).2
    exact hn (hm.injective ((idx1_spec (m a) ta).symm.trans ((congrArg S1 hh).trans (idx1_spec (m b) tb))))
end H1Prefix.FiveFiveSixLinked
end

section
namespace H1Prefix.FiveFiveSixLinked
def D {n : Nat} [NeZero n] (a : Fin n) (rev : Bool) : Fin n ≃ Fin n where
  toFun x := if rev then a-x else a+x
  invFun x := if rev then a-x else x-a
  left_inv x := by cases rev <;> simp
  right_inv x := by cases rev <;> simp

def shift (a b : Fin 5) (c : Fin 6) (l r sw : Bool) : Chart ≃ Chart :=
  (Equiv.sumCongr (D a l) (Equiv.sumCongr (D b r) (D c false))).trans
    (if sw then ((Equiv.sumAssoc _ _ _).symm.trans
       ((Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _)))
     else Equiv.refl _)

def moveWire (a b : Fin 5) (l r sw : Bool) (w : Wire) : Wire :=
  if sw then (D b r w.2, D a l w.1) else (D a l w.1,D b r w.2)

def shapeTwo (k : Fin 3) : List Wire :=
  if k=0 then [(0,0),(1,1)] else if k=1 then [(0,0),(1,2)] else [(0,0),(2,2)]
def shapeThree (k : Fin 6) : List Wire :=
  if k=0 then [(0,0),(1,1),(2,2)] else if k=1 then [(0,0),(1,1),(2,3)]
  else if k=2 then [(0,0),(1,1),(2,4)] else if k=3 then [(0,0),(1,1),(3,3)]
  else if k=4 then [(0,0),(1,2),(2,4)] else [(0,0),(1,2),(3,3)]

private theorem orbit2 :
    ∀ i r : Fin 5, i ≠ 0 → r ≠ 0 →
      ∃ (k : Fin 3) (a b : Fin 5) (l rr sw : Bool),
        ((shapeTwo k).map (moveWire a b l rr sw)).Perm [(0,0),(i,r)] := by
  decide +kernel

private theorem orbit3 :
    ∀ i j r s : Fin 5, i ≠ 0 → j ≠ 0 → i ≠ j → r ≠ 0 → s ≠ 0 → r ≠ s →
      ∃ (k : Fin 6) (a b : Fin 5) (l rr sw : Bool),
        ((shapeThree k).map (moveWire a b l rr sw)).Perm [(0,0),(i,r),(j,s)] := by
  intro i
  fin_cases i <;> decide +kernel

private theorem D5_pres :
    ∀ (a : Fin 5) (rev : Bool) (x y : Fin 5),
      (D a rev y = D a rev x+1 ∨ D a rev x = D a rev y+1) ↔ y=x+1 ∨ x=y+1 := by decide +kernel
private theorem D6_pres :
    ∀ (a : Fin 6) (x y : Fin 6),
      (D a false y = D a false x+1 ∨ D a false x = D a false y+1) ↔ y=x+1 ∨ x=y+1 := by decide +kernel
theorem shift_pres (a b : Fin 5) (c : Fin 6) (l r sw : Bool) (x y : Chart) :
    ringAdj (shift a b c l r sw x) (shift a b c l r sw y) ↔ ringAdj x y := by
  cases sw <;> rcases x with x | (x | x) <;> rcases y with y | (y | y)
  all_goals first | exact D5_pres _ _ _ _ | exact D6_pres _ _ _ | rfl

def conj (m : Chart → Chart) (e : Chart ≃ Chart) (x : Chart) : Chart := e.symm (m (e x))
theorem conj_invol (m : Chart → Chart) (e : Chart ≃ Chart) (hm : Function.Involutive m) :
    Function.Involutive (conj m e) := by
  intro x; simp [conj,hm (e x)]
theorem conj_apply (m : Chart → Chart) (e : Chart ≃ Chart) (x : Chart) :
    e (conj m e x) = m (e x) := e.apply_symm_apply _
theorem conj_compat (m : Chart → Chart) (e e' : Chart ≃ Chart) (x : Chart) :
    conj (conj m e) e' x = conj m (e'.trans e) x := rfl

theorem wire_shift (m : Chart → Chart) (hm : Function.Involutive m)
    (a b : Fin 5) (c : Fin 6) (l r sw : Bool) (x y : Fin 5) :
    conj m (shift a b c l r sw) (S0 x) = S1 y ↔
      moveWire a b l r sw (x,y) ∈ wires m := by
  rw [← (shift a b c l r sw).injective.eq_iff,conj_apply]
  cases sw
  · exact (wire_mem m _ _).symm
  · exact Iff.trans ⟨fun h => (congrArg m h).symm.trans (hm _),
        fun h => (congrArg m h).symm.trans (hm _)⟩ (wire_mem m _ _).symm

private theorem sub_nz : ∀ i a : Fin 5, i ≠ a → i-a ≠ 0 := by decide +kernel
private theorem add_shift : ∀ a i x : Fin 5, a+x = i ↔ x = i-a := by decide +kernel
private theorem moveWire_inj (a b : Fin 5) (l r sw : Bool) :
    Function.Injective (moveWire a b l r sw) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  cases sw <;> simp [moveWire] at h
  · exact Prod.ext h.1 h.2
  · exact Prod.ext h.2 h.1
theorem shift6_zero (a b : Fin 5) (l r sw : Bool) (x : Fin 6) :
    shift a b 0 l r sw (S2 x) = S2 x := by
  cases sw <;> simp [shift,D,Equiv.sumAssoc,Equiv.sumCongr]

theorem normalize_two (m : Chart → Chart) (hm : Function.Involutive m)
    (hc : pairCount m 0 1 = 2) :
    ∃ (e : Chart ≃ Chart) (k : Fin 3),
      (∀ x y, ringAdj (e x) (e y) ↔ ringAdj x y) ∧
      (∀ i : Fin 6, e (S2 i) = S2 i) ∧
      ∀ x y : Fin 5, conj m e (S0 x) = S1 y ↔ (x,y) ∈ shapeTwo k := by
  have hw := wires_length m
  rw [hc] at hw
  obtain ⟨⟨a,b⟩,⟨i,r⟩,hW⟩ : ∃ p q : Wire, wires m = [p,q] :=
    ⟨_,_,List.eq_getElem_of_length_eq_two _ hw⟩
  obtain ⟨hl,hr⟩ := wires_nodup m hm
  rw [hW] at hl hr
  have ha : i-a ≠ 0 := by simp at hl; exact sub_nz _ _ (Ne.symm hl)
  have hb : r-b ≠ 0 := by simp at hr; exact sub_nz _ _ (Ne.symm hr)
  let e0 := shift a b 0 false false false
  let n := conj m e0
  have anchored (x y : Fin 5) : (x,y) ∈ wires n ↔ (x,y) ∈ [(0,0),(i-a,r-b)] := by
    rw [wire_mem,wire_shift m hm,hW]
    simp [moveWire,D,Prod.mk.injEq,add_shift]
  obtain ⟨k,u,v,l,rr,sw,hmove⟩ := orbit2 (i-a) (r-b) ha hb
  let e1 := shift u v 0 l rr sw
  refine ⟨e1.trans e0,k, ?_, ?_, ?_⟩
  · intro x y
    exact (shift_pres a b 0 false false false (e1 x) (e1 y)).trans
      (shift_pres u v 0 l rr sw x y)
  · intro x
    change e0 (e1 (S2 x)) = S2 x
    rw [show e1 (S2 x) = S2 x from shift6_zero _ _ _ _ _ _]
    exact shift6_zero _ _ _ _ _ _
  · intro x y
    rw [← conj_compat,wire_shift n (conj_invol m e0 hm),anchored]
    rw [← hmove.mem_iff]
    exact ⟨fun hx => by
      obtain ⟨p,hp,he⟩ := List.mem_map.mp hx
      exact (moveWire_inj _ _ _ _ _ he) ▸ hp,
      fun hx => List.mem_map.mpr ⟨(x,y),hx,rfl⟩⟩
theorem normalize_three (m : Chart → Chart) (hm : Function.Involutive m)
    (hc : pairCount m 0 1 = 3) :
    ∃ (e : Chart ≃ Chart) (k : Fin 6),
      (∀ x y, ringAdj (e x) (e y) ↔ ringAdj x y) ∧
      (∀ i : Fin 6, e (S2 i) = S2 i) ∧
      ∀ x y : Fin 5, conj m e (S0 x) = S1 y ↔ (x,y) ∈ shapeThree k := by
  have hw := wires_length m
  rw [hc] at hw
  obtain ⟨⟨a,b⟩,⟨i,r⟩,⟨j,s⟩,hW⟩ : ∃ p q t : Wire, wires m = [p,q,t] :=
    ⟨_,_,_,List.eq_getElem_of_length_eq_three _ hw⟩
  obtain ⟨hl,hr⟩ := wires_nodup m hm
  rw [hW] at hl hr
  have ha : a ≠ i ∧ a ≠ j ∧ i ≠ j := by simpa [and_assoc] using hl
  have hb : b ≠ r ∧ b ≠ s ∧ r ≠ s := by simpa [and_assoc] using hr
  have hnz : i-a ≠ 0 ∧ j-a ≠ 0 ∧ r-b ≠ 0 ∧ s-b ≠ 0 :=
    ⟨sub_nz _ _ ha.1.symm, sub_nz _ _ ha.2.1.symm, sub_nz _ _ hb.1.symm, sub_nz _ _ hb.2.1.symm⟩
  have diff : ∀ a i j : Fin 5, i ≠ j → i-a ≠ j-a := by decide +kernel
  let e0 := shift a b 0 false false false
  let n := conj m e0
  have anchored (x y : Fin 5) : (x,y) ∈ wires n ↔ (x,y) ∈ [(0,0),(i-a,r-b),(j-a,s-b)] := by
    rw [wire_mem,wire_shift m hm,hW]
    simp [moveWire,D,Prod.mk.injEq,add_shift]
  obtain ⟨k,u,v,l,rr,sw,hmove⟩ := orbit3 (i-a) (j-a) (r-b) (s-b) hnz.1 hnz.2.1 (diff _ _ _ ha.2.2) hnz.2.2.1 hnz.2.2.2 (diff _ _ _ hb.2.2)
  let e1 := shift u v 0 l rr sw
  refine ⟨e1.trans e0,k, ?_, ?_, ?_⟩
  · intro x y
    exact (shift_pres a b 0 false false false (e1 x) (e1 y)).trans
      (shift_pres u v 0 l rr sw x y)
  · intro x
    change e0 (e1 (S2 x)) = S2 x
    rw [show e1 (S2 x) = S2 x from shift6_zero _ _ _ _ _ _]
    exact shift6_zero _ _ _ _ _ _
  · intro x y
    rw [← conj_compat,wire_shift n (conj_invol m e0 hm),anchored]
    rw [← hmove.mem_iff]
    exact ⟨fun hx => by
      obtain ⟨p,hp,he⟩ := List.mem_map.mp hx
      exact (moveWire_inj _ _ _ _ _ he) ▸ hp,
      fun hx => List.mem_map.mpr ⟨(x,y),hx,rfl⟩⟩
end H1Prefix.FiveFiveSixLinked
end

section

namespace H1Prefix.FiveFiveSix
export H1Prefix.FourSevenSeven (pickColor)
open H1Prefix.Seals

def rings : List (Edge Nat) :=
  [(0,1),(1,2),(2,3),(3,4),(4,0), (5,6),(6,7),(7,8),(8,9),(9,5),
    (10,11),(11,12),(12,13),(13,14),(14,15),(15,10)]

def verts : List Nat := List.range 16

def allowed (u v : Nat) : Bool := decide (u < 10) != decide (v < 10)

def code (m : List (Edge Nat)) : Nat :=
  m.foldl (fun x e => 256*x + 16*e.1 + e.2) 0

inductive Table where
  | empty
  | node (key bits : Nat) (left right : Table)

def Table.lookup (key : Nat) : Table → Option Nat
  | .empty => none
  | .node j bits left right =>
    if key < j then Table.lookup key left
    else if j < key then Table.lookup key right
    else some bits

def colors (es : List (Edge Nat)) (bits : Nat) : List (Colored Nat) :=
  es.zipIdx.map (fun ei => (ei.1,pickColor bits ei.2))

def check (base : List (Edge Nat)) (T : Table) (p : List (Edge Nat)) (r : List Nat) : Bool :=
  match T.lookup (code p) with
  | none => false
  | some bits => colorSeal verts r (base ++ p) (colors (base ++ p) bits) 2

def Colourable (base : List (Edge Nat)) (m : List (Edge Nat)) : Prop :=
  ∃ col, colorProperty verts (base ++ m) col

theorem check_sound (base : List (Edge Nat)) (T : Table) (p r m)
    (hp : check base T p r = true) (hs : Suffix allowed r m) :
    Colourable base (p ++ m) := by
  cases h : T.lookup (code p) with
  | none => simp [check,h] at hp
  | some bits =>
    have hc : colorSeal verts r (base ++ p) (colors (base ++ p) bits) 2 = true := by
      simpa only [check,h] using hp
    refine ⟨colors (base ++ p) bits ++ tag 2 m,?_⟩
    simpa only [List.append_assoc] using colorSeal_sound hs hc

theorem sound (base : List (Edge Nat)) (T : Table) (free : List Nat) (fuel : Nat)
    (ok : verifyAny allowed (check base T) (fun _ => false) fuel [] free = true)
    {m : List (Edge Nat)} (hm : Suffix allowed free m) : Colourable base m := by
  simpa using verifyAny_sound allowed (check base T) (fun _ => false) (Colourable base)
    (check_sound base T) (by intro p h; cases h) hm fuel [] ok

def base0 : List (Edge Nat) := rings ++ [(0,5),(1,6),(2,10)]
def free0 : List Nat := [3,4,7,8,9,11,12,13,14,15]

def T0 : Table :=
(.node 0 142879037510
.empty
.empty)

theorem checked0 :
    verifyAny allowed (check base0 T0) (fun _ => false) 5 [] free0 = true := by
  decide +kernel

theorem outcome0 {m} (hm : Suffix allowed free0 m) : Colourable base0 m :=
  sound base0 T0 free0 5 checked0 hm

def base1 : List (Edge Nat) := rings ++ [(0,5),(1,7),(2,10)]
def free1 : List Nat := [3,4,6,8,9,11,12,13,14,15]

def T1 : Table :=
(.node 4082799 2776982693144
(.node 3952491 2775696090392
(.node 3886958 27453891992
(.node 3886447 2776982693144
(.node 3886444 26950575512
(.node 3886191 371808347528
(.node 3886189 26950575512
.empty
.empty)
.empty)
(.node 3886446 369788790152
.empty
.empty))
(.node 3886703 2776982693144
(.node 3886701 369788790152
.empty
.empty)
(.node 3886956 371808347528
.empty
.empty)))
(.node 3951983 2776982693144
(.node 3951979 2775696090392
(.node 3951471 2776982693144
(.node 3951469 26950575512
.empty
.empty)
.empty)
(.node 3951982 726270024260
.empty
.empty))
(.node 3952237 726270024260
(.node 3952235 2775696090392
.empty
.empty)
(.node 3952239 2776982693144
.empty
.empty))))
(.node 4017775 371921593736
(.node 4017007 2776982693144
(.node 4017004 369675543944
(.node 3952494 727531461188
(.node 3952493 1415293508132
.empty
.empty)
.empty)
(.node 4017006 369776207240
.empty
.empty))
(.node 4017263 371820930440
(.node 4017259 369675543944
.empty
.empty)
(.node 4017771 369776207240
.empty
.empty)))
(.node 4082541 1414271146532
(.node 4018030 371921593736
(.node 4018028 371820930440
(.node 4018027 2775696090392
.empty
.empty)
.empty)
(.node 4082540 726144195140
.empty
.empty))
(.node 4082795 2775696090392
(.node 4082543 2776982693144
.empty
.empty)
(.node 4082797 727028144708
.empty
.empty)))))
(.node 994995343 29216586633289
(.node 4148333 371619603848
(.node 4083565 28337841560
(.node 4083055 2776982693144
(.node 4083052 727028144708
(.node 4083051 2775696090392
.empty
.empty)
.empty)
(.node 4083563 2775696090392
.empty
.empty))
(.node 4148078 369977533832
(.node 4148076 28212012440
.empty
.empty)
(.node 4148331 2775696090392
.empty
.empty)))
(.node 4148845 28337841560
(.node 4148590 28337841560
(.node 4148588 371619603848
(.node 4148587 2775696090392
.empty
.empty)
.empty)
(.node 4148843 369977533832
.empty
.empty))
(.node 994864783 29216586633289
(.node 994864781 27840282398857
.empty
.empty)
(.node 994995341 27497595179161
.empty
.empty))))
(.node 1045392523 29214655156297
(.node 1028419211 29214655156297
(.node 1011576461 27840282398857
(.node 995061134 27840534057097
(.node 995061132 27842201292937
.empty
.empty)
.empty)
(.node 1011576463 29216586633289
.empty
.empty))
(.node 1028549771 29214655156297
(.node 1028419215 29216586633289
.empty
.empty)
(.node 1028549775 29216586633289
.empty
.empty)))
(.node 1061973643 29214655156297
(.node 1061907852 27842201292937
(.node 1045392525 27842264207497
.empty
.empty)
(.node 1061907854 27840534057097
.empty
.empty))
(.node 1062104203 29214655156297
(.node 1061973645 27498831450265
.empty
.empty)
(.node 1062104205 27842264207497
.empty
.empty))))))

theorem checked1 :
    verifyAny allowed (check base1 T1) (fun _ => false) 5 [] free1 = true := by
  decide +kernel

theorem outcome1 {m} (hm : Suffix allowed free1 m) : Colourable base1 m :=
  sound base1 T1 free1 5 checked1 hm

def base2 : List (Edge Nat) := rings ++ [(0,5),(2,7),(1,10)]
def free2 : List Nat := [3,4,6,8,9,11,12,13,14,15]

def T2 : Table :=
(.node 4082540 726144195140
(.node 3952237 2363410687073
(.node 3886956 371808347528
(.node 3886447 2776982692937
(.node 3886444 2362526737505
(.node 3886191 371808347528
(.node 3886189 1401335915657
.empty
.empty)
.empty)
(.node 3886446 369788790152
.empty
.empty))
(.node 3886701 369788790152
(.node 3886700 2362526737505
.empty
.empty)
(.node 3886703 2776982692937
.empty
.empty)))
(.node 3951979 2362526737505
(.node 3951469 2363410687073
(.node 3886958 727531461188
.empty
.empty)
(.node 3951471 2776982692937
.empty
.empty))
(.node 3951983 2776982692937
(.node 3951982 726270024260
.empty
.empty)
(.node 3952235 2362526737505
.empty
.empty))))
(.node 4017262 2362652566625
(.node 4017004 369675543944
(.node 3952493 2363410687073
(.node 3952491 2362526737505
(.node 3952239 2776982692937
.empty
.empty)
.empty)
(.node 3952494 727531461188
.empty
.empty))
(.node 4017007 2776982692937
(.node 4017006 369776207240
.empty
.empty)
(.node 4017259 369675543944
.empty
.empty)))
(.node 4017775 371921593736
(.node 4017771 369776207240
(.node 4017263 371820930440
.empty
.empty)
(.node 4017772 2363410687073
.empty
.empty))
(.node 4018028 371820930440
(.node 4018027 2775696090185
.empty
.empty)
(.node 4018030 371921593736
.empty
.empty)))))
(.node 4148588 371619603848
(.node 4083563 2775696090185
(.node 4082799 2363914003553
(.node 4082795 2775696090185
(.node 4082543 2363914003553
(.node 4082541 2362652566625
.empty
.empty)
.empty)
(.node 4082797 2362652566625
.empty
.empty))
(.node 4083052 727028144708
(.node 4083051 2775696090185
.empty
.empty)
(.node 4083055 2363914003553
.empty
.empty)))
(.node 4148331 2775696090185
(.node 4148076 726144195140
(.node 4083565 2362652566625
.empty
.empty)
(.node 4148078 369977533832
.empty
.empty))
(.node 4148334 2363914003553
(.node 4148333 371619603848
.empty
.empty)
(.node 4148587 2775696090185
.empty
.empty))))
(.node 1011576461 29008512454948
(.node 994864781 26465897058712
(.node 4148843 369977533832
(.node 4148590 2363914003553
.empty
.empty)
(.node 4148845 1402458940553
.empty
.empty))
(.node 995061132 29009358655780
(.node 994864783 29216586633496
.empty
.empty)
(.node 995061134 19243753314841
.empty
.empty)))
(.node 1061907852 19242630289945
(.node 1045392523 29214655156504
(.node 1011576463 29216586633496
.empty
.empty)
(.node 1045392525 29009421570340
.empty
.empty))
(.node 1062104203 29214655156504
(.node 1061907854 29008764113188
.empty
.empty)
(.node 1062104205 26468143108504
.empty
.empty))))))

theorem checked2 :
    verifyAny allowed (check base2 T2) (fun _ => false) 5 [] free2 = true := by
  decide +kernel

theorem outcome2 {m} (hm : Suffix allowed free2 m) : Colourable base2 m :=
  sound base2 T2 free2 5 checked2 hm

end H1Prefix.FiveFiveSix

end

section
namespace H1Prefix.FiveFiveSixLinked
open H1Prefix.Seals
abbrev allowed := H1Prefix.FiveFiveSix.allowed
abbrev verts := H1Prefix.FiveFiveSix.verts
def mate556 (m : Chart → Chart) (v : Nat) : Nat :=
  if v < 16 then label (m (decode v)) else
    if v % 2 = 0 then v+1 else v-1

theorem mate556_code (m : Chart → Chart) (x : Chart) :
    mate556 m (label x) = label (m x) := by
  simp [mate556,show label x < 16 from (number x).isLt]

theorem mate556_props (m : Chart → Chart)
    (hm : Function.Involutive m) (hn : ∀ x, m x ≠ x) :
    Function.Involutive (mate556 m) ∧ (∀ v, mate556 m v ≠ v) ∧
      ∀ v ∈ verts, mate556 m v ∈ verts := by
  have hdr (v : Nat) (hv : v < 16) : ∃ x, label x = v := ⟨decode v,label_decode hv⟩
  refine ⟨?_,?_,?_⟩
  · intro v
    by_cases hv : v < 16
    · obtain ⟨x,rfl⟩ := hdr v hv
      rw [mate556_code,mate556_code,hm x]
    · by_cases he : v%2=0
      · have h' : ¬ v+1 < 16 := by omega
        have h'' : (v+1)%2 ≠ 0 := by omega
        have hh : mate556 m v = v+1 := by simp [mate556,hv,he]
        rw [hh, mate556,if_neg h',if_neg h'']
        omega
      · have h' : ¬ v-1 < 16 := by omega
        have h'' : (v-1)%2 = 0 := by omega
        have hh : mate556 m v = v-1 := by simp [mate556,hv,he]
        rw [hh, mate556,if_neg h',if_pos h'']
        omega
  · intro v
    by_cases hv : v < 16
    · obtain ⟨x,rfl⟩ := hdr v hv
      exact fun h => hn x (label_inj ((mate556_code m x).symm.trans h))
    · by_cases he : v%2=0
      · rw [mate556,if_neg hv,if_pos he]; omega
      · rw [mate556,if_neg hv,if_neg he]; omega
  · intro v hv
    obtain ⟨x,rfl⟩ := hdr v (List.mem_range.mp hv)
    rw [mate556_code]
    exact List.mem_range.mpr (number (m x)).isLt

def freeFromFixed (fixed : List (Edge Nat)) : List Nat :=
  verts.filter fun v => !(fixed.any fun p => v == p.1 || v == p.2)

def inFixed556 (v : Nat) (fixed : List (Edge Nat)) : Prop :=
  ∃ a b : Nat, (a,b) ∈ fixed ∧ (v = a ∨ v = b)

private theorem free_iff (fixed : List (Edge Nat)) (v : Nat) :
    v ∈ freeFromFixed fixed ↔ v ∈ verts ∧ ¬ inFixed556 v fixed := by
  simp only [freeFromFixed, List.mem_filter]
  have hA : (fixed.any (fun p => v == p.1 || v == p.2)) = true ↔ inFixed556 v fixed := by
    simp only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq, inFixed556]
    constructor
    · rintro ⟨⟨a,b⟩,h,e⟩
      exact ⟨a,b,h,e⟩
    · rintro ⟨a,b,h,e⟩
      exact ⟨(a,b),h,e⟩
  rw [Bool.not_eq_true', ← Bool.not_eq_true, hA]

theorem suffix_from_fixed556 (fixed : List (Edge Nat)) (mate : Nat → Nat)
    (hm : ∀ v, mate (mate v) = v) (hn : ∀ v, mate v ≠ v)
    (hV : ∀ v ∈ verts, mate v ∈ verts)
    (hF : ∀ a b, (a,b) ∈ fixed → mate a = b)
    (hFV : ∀ a b, (a,b) ∈ fixed → a ∈ verts ∧ b ∈ verts)
    (hA : ∀ v ∈ verts, ¬ inFixed556 v fixed → allowed v (mate v) = true) :
    ∃ m : List (Edge Nat), Suffix allowed (freeFromFixed fixed) m ∧
      ∀ a b, ((a,b) ∈ fixed ++ m ∨ (b,a) ∈ fixed ++ m) ↔ a ∈ verts ∧ mate a = b := by
  have hFC (v : Nat) (h : inFixed556 v fixed) : inFixed556 (mate v) fixed := by
    obtain ⟨a,b,hab,hv⟩ := h
    rcases hv with hv | hv
    · exact ⟨a,b,hab,Or.inr ((congrArg mate hv).trans (hF a b hab))⟩
    · have h := hm a
      rw [hF a b hab] at h
      exact ⟨a,b,hab,Or.inl ((congrArg mate hv).trans h)⟩
  have hnFree : (freeFromFixed fixed).Nodup := by
    unfold freeFromFixed verts
    exact List.nodup_range.filter _
  have hFree (v : Nat) (hv : v ∈ freeFromFixed fixed) : mate v ∈ freeFromFixed fixed := by
    obtain ⟨hv',hnv⟩ := (free_iff fixed v).mp hv
    apply (free_iff fixed (mate v)).mpr
    exact ⟨hV v hv', fun h => hnv (hm v ▸ hFC (mate v) h)⟩
  obtain ⟨m,hSuffix,he⟩ := suffix_of_closed_matching allowed mate hm hn _ hnFree hFree
    (fun v hv => hA v ((free_iff fixed v).mp hv).1 ((free_iff fixed v).mp hv).2)
  refine ⟨m,hSuffix,?_⟩
  intro a b
  simp only [List.mem_append]
  constructor
  · rintro ((hab | hab) | (hba | hba))
    · exact ⟨(hFV a b hab).1,hF a b hab⟩
    · have h := (he a b).1 (Or.inl hab)
      exact ⟨((free_iff fixed a).1 h.1).1,h.2⟩
    · have h := hm b
      rw [hF b a hba] at h
      exact ⟨(hFV b a hba).2,h⟩
    · have h := (he a b).1 (Or.inr hba)
      exact ⟨((free_iff fixed a).1 h.1).1,h.2⟩
  · rintro ⟨ha,hab⟩
    by_cases hf : inFixed556 a fixed
    · obtain ⟨x,y,hxy,h⟩ := hf
      rcases h with rfl | rfl
      · have hh : b = y := hab.symm.trans (hF a y hxy)
        rw [hh]
        exact Or.inl (Or.inl hxy)
      · have hm' := hm x
        rw [hF x a hxy] at hm'
        have hh : b = x := hab.symm.trans hm'
        rw [hh]
        exact Or.inr (Or.inl hxy)
    · have hf' : a ∈ freeFromFixed fixed := (free_iff fixed a).2 ⟨ha,hf⟩
      rcases (he a b).2 ⟨hf',hab⟩ with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)

theorem cross_allowed :
    ∀ x y : Chart, ((tag x=2 ∧ tag y≠2) ∨ (tag x≠2 ∧ tag y=2)) →
      allowed (label x) (label y) = true := by decide +kernel

theorem mate_chart_to_suffix (m : Chart → Chart)
    (hm : Function.Involutive m) (hn : ∀ x, m x ≠ x)
    (fixed : List (Edge Nat))
    (hf : ∀ a b, (a,b) ∈ fixed → mate556 m a = b)
    (hv : ∀ a b, (a,b) ∈ fixed → a ∈ verts ∧ b ∈ verts)
    (hr : ∀ x, ¬ inFixed556 (label x) fixed → allowed (label x) (label (m x)) = true) :
    ∃ s : List (Edge Nat), Suffix allowed (freeFromFixed fixed) s ∧
      ∀ x y : Chart, m x = y ↔ (label x,label y) ∈ fixed ++ s ∨ (label y,label x) ∈ fixed ++ s := by
  obtain ⟨hm',hn',hv'⟩ := mate556_props m hm hn
  have ha (v : Nat) (h : v ∈ verts) (hnv : ¬ inFixed556 v fixed) :
      allowed v (mate556 m v) = true := by
    obtain ⟨x,rfl⟩ : ∃ x, label x = v := ⟨decode v,label_decode (List.mem_range.mp h)⟩
    rw [mate556_code]
    exact hr x hnv
  obtain ⟨s,hs,he⟩ := suffix_from_fixed556 fixed (mate556 m) hm' hn' hv' hf hv ha
  refine ⟨s,hs,?_⟩
  intro x y
  rw [he,mate556_code,label_inj.eq_iff]
  exact ⟨fun h => ⟨List.mem_range.mpr (number x).isLt,h⟩, And.right⟩
end H1Prefix.FiveFiveSixLinked
end

section

namespace H1Prefix.FiveFiveSixChord
export H1Prefix.FiveFiveSix (rings verts allowed code colors Colourable)
export H1Prefix.FourSevenSeven (pickColor)
open H1Prefix.Seals

inductive Table where
  | empty
  | node (key bits : Nat) (left right : Table)

def Table.lookup (key : Nat) : Table → Option Nat
  | .empty => none
  | .node j bits left right =>
    if key < j then Table.lookup key left
    else if j < key then Table.lookup key right
    else some bits

def check (base : List (Edge Nat)) (T : Table) (p : List (Edge Nat)) (r : List Nat) : Bool :=
  match T.lookup (code p) with
  | none => false
  | some bits => colorSeal verts r (base ++ p) (colors (base ++ p) bits) 2

theorem check_sound (base : List (Edge Nat)) (T : Table) (p r m)
    (hp : check base T p r = true) (hs : Suffix allowed r m) :
    Colourable base (p ++ m) := by
  cases h : T.lookup (code p) with
  | none => simp [check,h] at hp
  | some bits =>
    have hc : colorSeal verts r (base ++ p) (colors (base ++ p) bits) 2 = true := by
      simpa only [check,h] using hp
    refine ⟨colors (base ++ p) bits ++ tag 2 m,?_⟩
    simpa only [List.append_assoc] using colorSeal_sound hs hc

theorem sound (base : List (Edge Nat)) (T : Table) (free : List Nat) (fuel : Nat)
    (ok : verifyAny allowed (check base T) (fun _ => false) fuel [] free = true)
    {m : List (Edge Nat)} (hm : Suffix allowed free m) : Colourable base m := by
  simpa using verifyAny_sound allowed (check base T) (fun _ => false) (Colourable base)
    (check_sound base T) (by intro p h; cases h) hm fuel [] ok

def fixed0 : List (Edge Nat) := [(0,5),(1,6),(2,7),(10,13)]
def free0 : List Nat := [3, 4, 8, 9, 11, 12, 14, 15]
def T0 : Table := (.node 0 628210345033 .empty .empty)
theorem checked0 : verifyAny allowed (check (rings++fixed0) T0) (fun _ => false) 4 [] free0 = true := by decide +kernel
theorem outcome0 {m} (hm : Suffix allowed free0 m) : Colourable (rings++fixed0) m :=
  sound _ T0 free0 4 checked0 hm

def fixed1 : List (Edge Nat) := [(0,5),(1,6),(2,8),(10,13)]
def free1 : List Nat := [3, 4, 7, 9, 11, 12, 14, 15]
def T1 : Table := (.node 0 692634851398 .empty .empty)
theorem checked1 : verifyAny allowed (check (rings++fixed1) T1) (fun _ => false) 4 [] free1 = true := by decide +kernel
theorem outcome1 {m} (hm : Suffix allowed free1 m) : Colourable (rings++fixed1) m :=
  sound _ T1 free1 4 checked1 hm

def fixed2 : List (Edge Nat) := [(0,5),(1,6),(2,9),(10,13)]
def free2 : List Nat := [3, 4, 7, 8, 11, 12, 14, 15]
def T2 : Table := (.node 0 692634851398 .empty .empty)
theorem checked2 : verifyAny allowed (check (rings++fixed2) T2) (fun _ => false) 4 [] free2 = true := by decide +kernel
theorem outcome2 {m} (hm : Suffix allowed free2 m) : Colourable (rings++fixed2) m :=
  sound _ T2 free2 4 checked2 hm

def fixed3 : List (Edge Nat) := [(0,5),(1,6),(3,8),(10,13)]
def free3 : List Nat := [2, 4, 7, 9, 11, 12, 14, 15]
def T3 : Table := (.node 0 705519962386 .empty .empty)
theorem checked3 : verifyAny allowed (check (rings++fixed3) T3) (fun _ => false) 4 [] free3 = true := by decide +kernel
theorem outcome3 {m} (hm : Suffix allowed free3 m) : Colourable (rings++fixed3) m :=
  sound _ T3 free3 4 checked3 hm

def fixed4 : List (Edge Nat) := [(0,5),(1,7),(2,9),(10,13)]
def free4 : List Nat := [3, 4, 6, 8, 11, 12, 14, 15]
def T4 : Table := (.node 3886956 2652448561732 (.node 15947 5537440272932 (.node 15435 6087118492196 (.node 15182 5537440272932 (.node 15180 6087118492196 .empty .empty) .empty) (.node 15439 5538462634532 .empty .empty)) (.node 16204 5538462634532 (.node 15951 5813377241636 .empty .empty) (.node 16206 5813377241636 .empty .empty))) (.node 4082795 2925167450692 (.node 3952235 2650403838532 (.node 3886958 2926554716740 .empty .empty) (.node 3952239 2926554716740 .empty .empty)) (.node 4148076 2925167450692 (.node 4082799 2652448561732 .empty .empty) (.node 4148078 2650403838532 .empty .empty))))
theorem checked4 : verifyAny allowed (check (rings++fixed4) T4) (fun _ => false) 4 [] free4 = true := by decide +kernel
theorem outcome4 {m} (hm : Suffix allowed free4 m) : Colourable (rings++fixed4) m :=
  sound _ T4 free4 4 checked4 hm

def fixed5 : List (Edge Nat) := [(0,5),(1,7),(3,8),(10,13)]
def free5 : List Nat := [2, 4, 6, 9, 11, 12, 14, 15]
def T5 : Table := (.node 2838380 28184724922441 (.node 11851 5576094683273 (.node 11339 6125772902537 (.node 11086 5576094683273 (.node 11084 6125772902537 .empty .empty) .empty) (.node 11343 5577117044873 .empty .empty)) (.node 12108 5577117044873 (.node 11855 5852031651977 .empty .empty) (.node 12110 5852031651977 .empty .empty))) (.node 3034219 27635046703177 (.node 2903659 28184724922441 (.node 2838382 27635046703177 .empty .empty) (.node 2903663 27636069064777 .empty .empty)) (.node 3099500 27636069064777 (.node 3034223 27910983671881 .empty .empty) (.node 3099502 27910983671881 .empty .empty))))
theorem checked5 : verifyAny allowed (check (rings++fixed5) T5) (fun _ => false) 4 [] free5 = true := by decide +kernel
theorem outcome5 {m} (hm : Suffix allowed free5 m) : Colourable (rings++fixed5) m :=
  sound _ T5 free5 4 checked5 hm

end H1Prefix.FiveFiveSixChord
end

section
namespace H1Prefix.FiveFiveSixLinked
open H1Prefix.Seals
abbrev ringEdges := H1Prefix.FiveFiveSix.rings
def wireEdges (ws : List Wire) : List (Edge Nat) :=
  ws.map (fun (i,j) => (label (S0 i),label (S1 j)))
def fresh (k : Fin 3) : Fin 5 := if k=2 then 1 else 2
def fixTwo (k : Fin 3) : List (Edge Nat) := wireEdges (shapeTwo k) ++ [(label (S0 (fresh k)),label (S2 0))]
def fixThree (k : Fin 6) : List (Edge Nat) := wireEdges (shapeThree k) ++ [(label (S2 0),label (S2 3))]
theorem fresh_out :
    ∀ k : Fin 3, ∀ y : Fin 5, (fresh k,y) ∉ shapeTwo k := by decide +kernel
theorem ringAdj_edges :
    ∀ x y : Chart, ringAdj x y ↔ (label x,label y) ∈ ringEdges ∨ (label y,label x) ∈ ringEdges :=
  by decide +kernel
theorem use_two (k : Fin 3) {s : List (Edge Nat)}
    (hs : Suffix allowed (freeFromFixed (fixTwo k)) s) :
    ∃ col, colorProperty verts ((ringEdges ++ fixTwo k) ++ s) col := by
  fin_cases k
  · exact H1Prefix.FiveFiveSix.outcome0 hs
  · exact H1Prefix.FiveFiveSix.outcome1 hs
  · exact H1Prefix.FiveFiveSix.outcome2 hs

theorem use_three (k : Fin 6) {s : List (Edge Nat)}
    (hs : Suffix allowed (freeFromFixed (fixThree k)) s) :
    ∃ col, colorProperty verts ((ringEdges ++ fixThree k) ++ s) col := by
  fin_cases k
  · exact H1Prefix.FiveFiveSixChord.outcome0 hs
  · exact H1Prefix.FiveFiveSixChord.outcome1 hs
  · exact H1Prefix.FiveFiveSixChord.outcome2 hs
  · exact H1Prefix.FiveFiveSixChord.outcome3 hs
  · exact H1Prefix.FiveFiveSixChord.outcome4 hs
  · exact H1Prefix.FiveFiveSixChord.outcome5 hs

theorem root_good_two : ∀ k : Fin 3, ((fixTwo k).all fun (a,b) =>
    decide (a < 16 ∧ b < 16 ∧ a ≠ b)) = true := by decide +kernel
theorem root_good_three : ∀ k : Fin 6, ((fixThree k).all fun (a,b) =>
    decide (a < 16 ∧ b < 16 ∧ a ≠ b)) = true := by decide +kernel
end H1Prefix.FiveFiveSixLinked
end

section
namespace H1Prefix.FiveFiveSixLinked
open Finset H1Prefix.Seals

theorem tag2_iff : ∀ x : Chart, tag x=2 ↔ ∃ i : Fin 6, x=S2 i := by decide +kernel
theorem sixShift (a b : Fin 5) (c : Fin 6) (l r sw : Bool) (i : Fin 6) :
    shift a b c l r sw (S2 i) = S2 (c+i) := by
  cases sw <;> rfl
theorem conj_ne (m : Chart → Chart) (e : Chart ≃ Chart) (hn : ∀ x, m x ≠ x) :
    ∀ x, conj m e x ≠ x := by
  intro x h
  exact hn (e x) ((conj_apply _ _ _).symm.trans (congrArg e h))
private theorem turn_pres₀ : ∀ c : Fin 6, ∀ i : Fin 5,
    shift 0 0 c false false false (S0 i) = S0 i := by decide +kernel
private theorem turn_pres₁ : ∀ c : Fin 6, ∀ i : Fin 5,
    shift 0 0 c false false false (S1 i) = S1 i := by decide +kernel
private theorem turn_pre (c j : Fin 6) :
    shift 0 0 c false false false (S2 (j-c)) = S2 j := by rw [sixShift]; simp
theorem pureSix_mem (e : Chart ≃ Chart) (r : ∀ i : Fin 6, ∃ j : Fin 6, e (S2 j) = S2 i)
    (s : ∀ i : Fin 6, ∃ j : Fin 6, e (S2 i) = S2 j) :
    ∀ x, tag (e x)=2 ↔ tag x=2 := by
  intro x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := (tag2_iff _).1 hx
    obtain ⟨j,hj⟩ := r i
    exact (tag2_iff _).2 ⟨j,e.injective (hi.trans hj.symm)⟩
  · intro hx
    obtain ⟨i,rfl⟩ := (tag2_iff _).1 hx
    exact (tag2_iff _).2 (s i)
theorem fixedSix_mem (e : Chart ≃ Chart) (h : ∀ i : Fin 6, e (S2 i) = S2 i) :
    ∀ x, tag (e x)=2 ↔ tag x=2 :=
  pureSix_mem e (fun i => ⟨i,h i⟩) (fun i => ⟨i,h i⟩)
theorem turnSix_mem (c : Fin 6) :
    ∀ x, tag (shift 0 0 c false false false x)=2 ↔ tag x=2 :=
  pureSix_mem _ (fun j => ⟨j-c,turn_pre c j⟩) (fun i => ⟨c+i,sixShift _ _ _ _ _ _ _⟩)

def edgeTagCase (m : Chart → Chart) (f : List (Edge Nat)) : Prop :=
  ∀ x, (tag x=2 ↔ tag (m x)=2) → inFixed556 (label x) f
theorem suffixViaTags (m : Chart → Chart) (hm : Function.Involutive m)
    (hn : ∀ x, m x≠x) (f : List (Edge Nat))
    (hfixed : ∀ (a b : Nat), (a,b) ∈ f → mate556 m a = b)
    (hgood : (f.all fun (a,b) => decide (a<16 ∧ b<16 ∧ a≠b)) = true)
    (ht : edgeTagCase m f) :
    ∃ s, Suffix allowed (freeFromFixed f) s ∧
      ∀ x y : Chart, m x = y ↔ (label x,label y) ∈ f ++ s ∨ (label y,label x) ∈ f ++ s := by
  apply mate_chart_to_suffix m hm hn f hfixed
  · intro a b h
    have hg := of_decide_eq_true (List.all_eq_true.mp hgood (a,b) h)
    exact ⟨List.mem_range.mpr hg.1,List.mem_range.mpr hg.2.1⟩
  · intro x hx
    by_cases ha : tag x=2 <;> by_cases hb : tag (m x)=2
    · exact (hx (ht x (iff_of_true ha hb))).elim
    · exact cross_allowed _ _ (Or.inl ⟨ha,hb⟩)
    · exact cross_allowed _ _ (Or.inr ⟨ha,hb⟩)
    · exact (hx (ht x (iff_of_false ha hb))).elim

theorem sameSide_fixed (m : Chart → Chart) (hm : Function.Involutive m)
    (ws : List Wire) (r : List (Edge Nat))
    (hw : ∀ i j : Fin 5, m (S0 i) = S1 j ↔ (i,j) ∈ ws)
    (hd : ∀ x, tag x=tag (m x) → tag x=2)
    (hz : ∀ x, tag x=2 → tag (m x)=2 → inFixed556 (label x) (wireEdges ws ++ r)) :
    edgeTagCase m (wireEdges ws ++ r) := by
  intro x hs
  by_cases h2 : tag x=2
  · exact hz x h2 (hs.1 h2)
  · have h2' : tag (m x)≠2 := fun ht => h2 (hs.2 ht)
    have hne : tag x≠tag (m x) := fun h => h2 (hd x h)
    cases x with
    | inl i =>
      have hmy : tag (m (S0 i)) = 1 := by
        rcases tag_cases (m (S0 i)) with hh | hh | hh
        · exact (hne hh.symm).elim
        · exact hh
        · exact (h2' hh).elim
      let j := idx1 (m (S0 i))
      have hm' : m (S0 i)=S1 j := (idx1_spec _ hmy).symm
      refine ⟨label (S0 i),label (S1 j),List.mem_append_left _ ?_,Or.inl rfl⟩
      exact List.mem_map.mpr ⟨(i,j),(hw _ _).1 hm',rfl⟩
    | inr y =>
      cases y with
      | inl j =>
        have hmy : tag (m (S1 j)) = 0 := by
          rcases tag_cases (m (S1 j)) with hh | hh | hh
          · exact hh
          · exact (hne hh.symm).elim
          · exact (h2' hh).elim
        let i := idx0 (m (S1 j))
        have hm' : m (S0 i)=S1 j := by
          rw [show S0 i=m (S1 j) from idx0_spec _ hmy, hm]
        refine ⟨label (S0 i),label (S1 j),List.mem_append_left _ ?_,Or.inr rfl⟩
        exact List.mem_map.mpr ⟨(i,j),(hw _ _).1 hm',rfl⟩
      | inr j => exact (h2 rfl).elim

theorem fixed_mate_wires (m : Chart → Chart) (ws : List Wire)
    (hw : ∀ i j : Fin 5, m (S0 i)=S1 j ↔ (i,j) ∈ ws) (a b : Nat)
    (h : (a,b) ∈ wireEdges ws) : mate556 m a=b := by
  obtain ⟨⟨i,j⟩,hp,he⟩ := List.mem_map.mp h
  have he' : (label (S0 i),label (S1 j))=(a,b) := he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he'
  rw [mate556_code,(hw _ _).2 hp]

theorem fixTwo_align (m : Chart → Chart) (k : Fin 3)
    (hd : ∀ x, tag x≠tag (m x))
    (hw : ∀ i j : Fin 5, m (S0 i)=S1 j ↔ (i,j)∈shapeTwo k) :
    ∃ c : Fin 6,
      let t := shift 0 0 c false false false
      (∀ i j : Fin 5, conj m t (S0 i)=S1 j ↔ (i,j)∈shapeTwo k) ∧
      conj m t (S0 (fresh k))=S2 0 := by
  have ht : tag (m (S0 (fresh k)))=2 := by
    rcases tag_cases (m (S0 (fresh k))) with h | h | h
    · exact (hd (S0 (fresh k)) h.symm).elim
    · obtain ⟨j,hj⟩ : ∃ j : Fin 5, m (S0 (fresh k))=S1 j := ⟨_,(idx1_spec _ h).symm⟩
      exact (fresh_out k j ((hw _ _).1 hj)).elim
    · exact h
  obtain ⟨c,hc⟩ := (tag2_iff _).1 ht
  refine ⟨c,?_,?_⟩
  · intro i j
    rw [← (shift 0 0 c false false false).injective.eq_iff,conj_apply,turn_pres₀,turn_pres₁]
    exact hw i j
  · apply (shift 0 0 c false false false).injective
    rw [conj_apply,turn_pres₀,sixShift,add_zero,hc]

theorem fixThree_align (m : Chart → Chart) (k : Fin 6) (c : Fin 6)
    (hm6 : m (S2 c)=S2 (c+3))
    (hw : ∀ i j : Fin 5, m (S0 i)=S1 j ↔ (i,j)∈shapeThree k) :
    let t := shift 0 0 c false false false
    (∀ i j : Fin 5, conj m t (S0 i)=S1 j ↔ (i,j)∈shapeThree k) ∧
    conj m t (S2 0)=S2 3 := by
  refine ⟨?_,?_⟩
  · intro i j
    rw [← (shift 0 0 c false false false).injective.eq_iff,conj_apply,turn_pres₀,turn_pres₁]
    exact hw i j
  · apply (shift 0 0 c false false false).injective
    rw [conj_apply,sixShift,sixShift,add_zero,hm6]

end H1Prefix.FiveFiveSixLinked
end

section
namespace H1Prefix.FiveFiveSixLinked
open SimpleGraph H1Prefix.Seals
open H1Prefix.FourSevenSeven (supportCut noSmallCyclicCut)

private theorem six_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] (E : Chart ≃ V)
    (m : Chart → Chart) (hG : ∀ x y, G.Adj (E x) (E y) ↔ ringAdj x y ∨ m x=y)
    (hle : F ≤ G) (hc : noSmallCyclicCut G)
    {u v : V} (p : F.Walk u u) (r : F.Walk v v) (hp : p.IsCycle) (hr : r.IsCycle)
    (hP : ∀ x, E x ∈ p.toSubgraph.verts ↔ tag x=0)
    (hR : ∀ x, E x ∈ r.toSubgraph.verts ↔ tag x=2) :
    4 ≤ (crossPorts m sixSide).card := by
  rw [crossPorts_eq_cut G E m sixSide hG]
  let T : Set V := {x | sixSide (tag (E.symm x)) = true}
  have A : (r.mapLe hle).toSubgraph.verts ⊆ T := by
    intro x hx
    have H := (hR (E.symm x)).1 (by simpa using hx)
    change sixSide (tag (E.symm x)) = true
    simp [sixSide,H]
  have B : (p.mapLe hle).toSubgraph.verts ⊆ Tᶜ := by
    intro x hx hx'
    have H := (hP (E.symm x)).1 (by simpa using hx)
    change sixSide (tag (E.symm x)) = true at hx'
    simp [sixSide,H] at hx'
  exact hc T ⟨v,r.mapLe hle,hr.mapLe hle,A⟩ ⟨u,p.mapLe hle,hp.mapLe hle,B⟩

private theorem actual_chart {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E : Chart ≃ V)
    (m : Chart → Chart) (hn : ∀ x, m x≠x)
    (hG : ∀ x y, G.Adj (E x) (E y) ↔ ringAdj x y ∨ m x=y)
    (f s : List (Edge Nat)) (cols : List (Colored Nat))
    (hcol : colorProperty verts ((ringEdges++f)++s) cols)
    (hM : ∀ x y : Chart, m x=y ↔ (label x,label y)∈f++s ∨ (label y,label x)∈f++s)
    (hs : Suffix allowed (freeFromFixed f) s)
    (hgood : (f.all fun (a,b) => decide (a<16 ∧ b<16 ∧ a≠b)) = true)
    (hcub : ∀ v, (G.neighborFinset v).card = 3) :
    ∃ X Y : Finset (Sym2 V), X ⊆ G.edgeFinset ∧ Y ⊆ G.edgeFinset ∧
      (∀ v, Even (X.filter (v ∈ ·)).card) ∧ (∀ v, Even (Y.filter (v ∈ ·)).card) ∧
      X ∪ Y = G.edgeFinset := by
  let num (v : V) := label (E.symm v)
  have numInj : Function.Injective num := label_inj.comp E.symm.injective
  have hv (v : V) : num v ∈ verts := List.mem_range.mpr (number (E.symm v)).isLt
  have hge (x y : Chart) : G.Adj (E x) (E y) ↔
      (label x,label y)∈(ringEdges++f)++s ∨ (label y,label x)∈(ringEdges++f)++s := by
    rw [hG,ringAdj_edges,hM]
    simp only [List.mem_append]
    tauto
  have hA (x y : V) : G.Adj x y ↔
      (num x,num y)∈(ringEdges++f)++s ∨ (num y,num x)∈(ringEdges++f)++s := by
    simpa only [num,Equiv.apply_symm_apply] using hge (E.symm x) (E.symm y)
  have ringN : (ringEdges.all fun e => e.1 != e.2) = true := by decide
  have sN : ∀ {r f}, Suffix allowed r f → ∀ e ∈ f, e.1 ≠ e.2 := by
    intro r f h
    induction h with
    | nil => simp
    | @pair v w r f hw ha hh ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · intro h
        change v=w at h
        subst w
        simp [allowed,H1Prefix.FiveFiveSix.allowed] at ha
      · exact ih e he
  have hL (e : Edge Nat) (he : e∈(ringEdges++f)++s) : e.1≠e.2 := by
    rcases List.mem_append.mp he with h | h
    · rcases List.mem_append.mp h with h | h
      · exact bne_iff_ne.mp (List.all_eq_true.mp ringN e h)
      · rcases e with ⟨u,v⟩
        exact (of_decide_eq_true (List.all_eq_true.mp hgood (u,v) h)).2.2
    · exact sN hs e h
  obtain ⟨colour,hSym,hProper⟩ := tait_of_colorProperty_indexed G num numInj hv hA hL hcol
  exact even_pair_of_symmetric_proper G colour hSym hProper hcub

private theorem no_six_chord (m : Chart → Chart) (h : pairCount m 2 2=0) :
    ∀ x, tag x=2 → tag (m x)=2 → False := by
  intro x hx hm
  have hx' : x ∈ pairPart m 2 2 := by simp [pairPart,tagPart,hx,hm]
  exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨x,hx'⟩)) h

private theorem unique_diameter (m : Chart → Chart)
    (hm : Function.Involutive m)
    (hc : ∀ x, tag x=tag (m x) → ∃ i : Fin 6, x=S2 i ∧ m x=S2 (i+3))
    (h : pairCount m 2 2=2) :
    ∃ c : Fin 6, m (S2 c)=S2 (c+3) ∧ pairPart m 2 2 = {S2 c,S2 (c+3)} := by
  have hp : 0 < (pairPart m 2 2).card := by change 0 < pairCount m 2 2; omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hp
  have hh : tag x=2 ∧ tag (m x)=2 := by simpa [pairPart,tagPart] using hx
  obtain ⟨c,rfl,hc⟩ := hc x (hh.1.trans hh.2.symm)
  have hx' : S2 (c+3) ∈ pairPart m 2 2 := by
    have h := hm (S2 c)
    rw [hc] at h
    simp only [pairPart,tagPart,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨rfl,by rw [h]; rfl⟩
  have sub : ({S2 c,S2 (c+3)} : Finset Chart) ⊆ pairPart m 2 2 := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  have hne : ∀ c : Fin 6, S2 c ≠ S2 (c+3) := by decide +kernel
  refine ⟨c,hc,(Finset.eq_of_subset_of_card_le sub ?_).symm⟩
  change (pairCount m 2 2) ≤ _
  rw [h]
  simp [hne]

private theorem conj_adj {V : Type*} (G : SimpleGraph V) (E : Chart ≃ V)
    (m : Chart → Chart) (e : Chart ≃ Chart)
    (hG : ∀ x y, G.Adj (E x) (E y) ↔ ringAdj x y ∨ m x=y)
    (hp : ∀ x y, ringAdj (e x) (e y) ↔ ringAdj x y) :
    ∀ x y, G.Adj ((e.trans E) x) ((e.trans E) y) ↔ ringAdj x y ∨ conj m e x=y := by
  intro x y
  change G.Adj (E (e x)) (E (e y)) ↔ _
  rw [hG,hp,← conj_apply m e x,e.injective.eq_iff]

private theorem conj_sep (m : Chart → Chart) (e : Chart ≃ Chart)
    (h : ∀ x, ¬ ringAdj x (m x))
    (hp : ∀ x y, ringAdj (e x) (e y) ↔ ringAdj x y) :
    ∀ x, ¬ ringAdj x (conj m e x) := by
  intro x hx
  have hh := (hp x (conj m e x)).2 hx
  rw [conj_apply] at hh
  exact h _ hh

theorem ambient556_even_pair {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] {u v w : V}
    (p : F.Walk u u) (q : F.Walk v v) (r : F.Walk w w)
    (hp : p.IsCycle) (hq : q.IsCycle) (hr : r.IsCycle)
    (hp5 : p.length=5) (hq5 : q.length=5) (hr6 : r.length=6)
    (dpq : Disjoint p.toSubgraph.verts q.toSubgraph.verts)
    (dpr : Disjoint p.toSubgraph.verts r.toSubgraph.verts)
    (dqr : Disjoint q.toSubgraph.verts r.toSubgraph.verts)
    (hSpans : p.toSubgraph.verts ∪ (q.toSubgraph.verts ∪ r.toSubgraph.verts) = Set.univ)
    (hF : ∀ a, (F.neighborSet a).ncard = 2)
    (hCyc : noSmallCyclicCut G)
    (mate : V → V) (hm : Function.Involutive mate)
    (hdecomp : ∀ a b, G.Adj a b ↔ F.Adj a b ∨ mate a=b)
    (hn : ∀ x, mate x ≠ x) (hsep : ∀ a, ¬ F.Adj a (mate a))
    (htri : G.CliqueFree 3) (hcub : ∀ v, (G.neighborFinset v).card = 3) :
    ∃ X Y : Finset (Sym2 V), X ⊆ G.edgeFinset ∧ Y ⊆ G.edgeFinset ∧
      (∀ v, Even (X.filter (v ∈ ·)).card) ∧ (∀ v, Even (Y.filter (v ∈ ·)).card) ∧
      X ∪ Y = G.edgeFinset := by
  obtain ⟨E,hP,hR,hEF⟩ := ordered556 p q r hp hq hr hp5 hq5 hr6 dpq dpr dqr hSpans hF
  let m (x : Chart) := E.symm (mate (E x))
  have mE (x : Chart) : E (m x) = mate (E x) := E.apply_symm_apply _
  have hmM : Function.Involutive m := fun x => E.injective (by rw [mE,mE,hm])
  have hmN (x : Chart) : m x≠x := fun h => hn (E x) ((mE x).symm.trans (congrArg E h))
  have hmA (x y : Chart) : G.Adj (E x) (E y) ↔ ringAdj x y ∨ m x=y := by
    rw [hdecomp,hEF,← mE,E.injective.eq_iff]
  have hmS (x : Chart) : ¬ ringAdj x (m x) := by rw [← hEF,mE]; exact hsep _
  have hc := chord_classify G E m hmN htri hmA hmS
  have hle : F ≤ G := fun a b h => (hdecomp a b).2 (Or.inl h)
  have hbd := six_bound G F E m hmA hle hCyc p r hp hr hP hR
  have hpot := six_diag_cases m hmM hmN hbd
  rcases pent_pair_cases m hmM (diag_pent m hc 0) (diag_pent m hc 1) hpot with ⟨hz,hpc⟩ | ⟨hz,hpc⟩
  · obtain ⟨e,k,he,he6,hw⟩ := normalize_two m hmM hpc
    let m' := conj m e
    have hx (x : Chart) : tag x = tag (m' x) → False := by
      intro h
      have ha := conj_adj G E m e hmA he
      have hb := conj_sep m e hmS he
      have hc' := chord_classify G (e.trans E) m' (conj_ne m e hmN) htri ha hb
      obtain ⟨j,hj,hj'⟩ := hc' x h
      apply no_six_chord m hz (e x)
      · rw [hj,he6]; rfl
      · change tag (m (e x))=2
        rw [← conj_apply m e x]
        change tag (e (m' x))=2
        rw [hj',he6]; rfl
    obtain ⟨c,hw',ha⟩ := fixTwo_align m' k (fun x h => hx x h) hw
    let t := shift 0 0 c false false false
    let R := t.trans e
    let d := conj m R
    have hdEq (x : Chart) : d x = conj m' t x := (conj_compat m e t x).symm
    have hwe (i j : Fin 5) : d (S0 i)=S1 j ↔ (i,j)∈shapeTwo k := by rw [hdEq]; exact hw' i j
    have hae : d (S0 (fresh k))=S2 0 := by rw [hdEq]; exact ha
    have hRng (x y : Chart) : ringAdj (R x) (R y) ↔ ringAdj x y :=
      (he _ _).trans (shift_pres 0 0 c false false false x y)
    have hSix (x : Chart) : tag (R x)=2 ↔ tag x=2 :=
      (fixedSix_mem e he6 (t x)).trans (turnSix_mem c x)
    have hAdj := conj_adj G E m R hmA hRng
    have hSep := conj_sep m R hmS hRng
    have hChord := chord_classify G (R.trans E) d (conj_ne m R hmN) htri hAdj hSep
    have hSame (x : Chart) (h : tag x=tag (d x)) : tag x=2 := by
      obtain ⟨j,rfl,_⟩ := hChord x h
      rfl
    let f := fixTwo k
    have hfx (a b : Nat) (h : (a,b)∈f) : mate556 d a=b := by
      rcases List.mem_append.mp h with h | h
      · exact fixed_mate_wires d _ hwe a b h
      · have hx := List.mem_singleton.mp h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj hx
        rw [mate556_code,hae]
    have hT : edgeTagCase d f := by
      apply sameSide_fixed d (conj_invol m R hmM) (shapeTwo k) _ hwe hSame
      intro x hx hy
      have hx' := (hSix x).2 hx
      have hy' := (hSix (d x)).2 hy
      change tag (R (conj m R x)) = 2 at hy'
      rw [conj_apply] at hy'
      exact (no_six_chord m hz (R x) hx' hy').elim
    obtain ⟨s,hs,hh⟩ := suffixViaTags d (conj_invol m R hmM) (conj_ne m R hmN) f hfx (root_good_two k) hT
    obtain ⟨cols,hcol⟩ := use_two k hs
    exact actual_chart G (R.trans E) d (conj_ne m R hmN) hAdj f s cols hcol hh hs (root_good_two k) hcub
  · obtain ⟨c,hmc,hset⟩ := unique_diameter m hmM hc hz
    obtain ⟨e,k,he,he6,hw⟩ := normalize_three m hmM hpc
    let m' := conj m e
    have hm'6 : m' (S2 c)=S2 (c+3) := by
      apply e.injective
      change e (conj m e (S2 c)) = e (S2 (c+3))
      rw [conj_apply,he6,he6,hmc]
    obtain ⟨hw',ha⟩ := fixThree_align m' k c hm'6 hw
    let t := shift 0 0 c false false false
    let R := t.trans e
    let d := conj m R
    have hdEq (x : Chart) : d x = conj m' t x := (conj_compat m e t x).symm
    have hwe (i j : Fin 5) : d (S0 i)=S1 j ↔ (i,j)∈shapeThree k := by rw [hdEq]; exact hw' i j
    have hae : d (S2 0)=S2 3 := by rw [hdEq]; exact ha
    have hRng (x y : Chart) : ringAdj (R x) (R y) ↔ ringAdj x y :=
      (he _ _).trans (shift_pres 0 0 c false false false x y)
    have hSix (x : Chart) : tag (R x)=2 ↔ tag x=2 :=
      (fixedSix_mem e he6 (t x)).trans (turnSix_mem c x)
    have hAdj := conj_adj G E m R hmA hRng
    have hSep := conj_sep m R hmS hRng
    have hChord := chord_classify G (R.trans E) d (conj_ne m R hmN) htri hAdj hSep
    have hSame (x : Chart) (h : tag x=tag (d x)) : tag x=2 := by
      obtain ⟨j,rfl,_⟩ := hChord x h
      rfl
    let f := fixThree k
    have hfx (a b : Nat) (h : (a,b)∈f) : mate556 d a=b := by
      rcases List.mem_append.mp h with h | h
      · exact fixed_mate_wires d _ hwe a b h
      · have hx := List.mem_singleton.mp h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj hx
        rw [mate556_code,hae]
    have hmove (j : Fin 6) : R (S2 j) = S2 (c+j) := by
      change e (t (S2 j)) = _
      rw [show t (S2 j) = S2 (c+j) from sixShift _ _ _ _ _ _ _,he6]
    have hT : edgeTagCase d f := by
      apply sameSide_fixed d (conj_invol m R hmM) (shapeThree k) _ hwe hSame
      intro x hx hy
      have hx' := (hSix x).2 hx
      have hy' := (hSix (d x)).2 hy
      change tag (R (conj m R x)) = 2 at hy'
      rw [conj_apply] at hy'
      have hp : R x ∈ pairPart m 2 2 := by simp [pairPart,tagPart,hx',hy']
      rw [hset] at hp
      have q0 : R (S2 0) = S2 c := by rw [hmove,add_zero]
      have q3 : R (S2 3) = S2 (c+3) := hmove _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      have eq : x=S2 0 ∨ x=S2 3 := hp.imp
        (fun h => R.injective (h.trans q0.symm))
        (fun h => R.injective (h.trans q3.symm))
      exact ⟨label (S2 0),label (S2 3),List.mem_append_right _ (by simp), eq.imp (congrArg label) (congrArg label)⟩
    obtain ⟨s,hs,hh⟩ := suffixViaTags d (conj_invol m R hmM) (conj_ne m R hmN) f hfx (root_good_three k) hT
    obtain ⟨cols,hcol⟩ := use_three k hs
    exact actual_chart G (R.trans E) d (conj_ne m R hmN) hAdj f s cols hcol hh hs (root_good_three k) hcub
end H1Prefix.FiveFiveSixLinked
end
open SimpleGraph Finset

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro V _ _ G F _ mate rs hCycle hd hu hF hm hn hs hG htri hc hcut hN hLen
  obtain ⟨p,t,rfl,hp,hLen⟩ := List.map_eq_cons_iff.mp hLen
  obtain ⟨q,t,rfl,hq,hLen⟩ := List.map_eq_cons_iff.mp hLen
  obtain ⟨r,t,rfl,hr,hLen⟩ := List.map_eq_cons_iff.mp hLen
  have ht : t=[] := List.map_eq_nil_iff.mp hLen
  subst t
  have hp' := hCycle p (by simp)
  have hq' := hCycle q (by simp)
  have hr' := hCycle r (by simp)
  have hd' := List.pairwise_cons.mp hd
  have hdpq := hd'.1 q (by simp)
  have hdpr := hd'.1 r (by simp)
  have hdqr := (List.pairwise_cons.mp hd'.2).1 r (by simp)
  have hU : p.2.toSubgraph.verts ∪ (q.2.toSubgraph.verts ∪ r.2.toSubgraph.verts) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro v
    obtain ⟨s,hs,hv⟩ := hu v
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl
    · exact Or.inl hv
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr hv)
  have hSafe : H1Prefix.FourSevenSeven.noSmallCyclicCut G := by
    intro S a b
    classical
    have hEq : (↑(H1Prefix.FourSevenSeven.supportCut G S) : Set (Sym2 V)) =
        {e | ∃ x y, e=s(x,y) ∧ x∈S ∧ y∉S ∧ G.Adj x y} := by
      ext e
      change e∈H1Prefix.FourSevenSeven.supportCut G S ↔ _
      rw [H1Prefix.FourSevenSeven.supportCut,Finset.mem_filter]
      constructor
      · rintro ⟨he,x,y,rfl,hx,hy⟩
        exact ⟨x,y,rfl,hx,hy,SimpleGraph.mem_edgeFinset.mp he⟩
      · rintro ⟨x,y,rfl,hx,hy,he⟩
        exact ⟨SimpleGraph.mem_edgeFinset.mpr he,x,y,rfl,hx,hy⟩
    rw [← Set.ncard_coe_finset,hEq]
    exact hcut S a b
  obtain ⟨X,Y,hX,hY,hXE,hYE,hUnion⟩ := H1Prefix.FiveFiveSixLinked.ambient556_even_pair G F p.2 q.2 r.2 hp' hq' hr' hp hq hr hdpq hdpr hdqr hU hF hSafe mate hm hG hn hs htri hc
  exact (hN ⟨X,Y,hX,hY,hUnion,hXE,hYE⟩).elim
