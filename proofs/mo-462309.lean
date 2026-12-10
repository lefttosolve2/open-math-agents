import OMAStatements.S_mo_462309
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Int
-- Problem: Čech cohomology refinement mapping
-- Disproof: a 5-point (Alexandrov-type) space with the sheaf of continuous Z-valued functions.
-- Cover A = {B1, B2, U}, refinement V = {B1, B2}. The alternating 2-cocycle given by the
-- indicator of one point of the disconnected triple intersection is not a coboundary on A,
-- but its refinement to V vanishes (all V-triples repeat an index).

namespace Cex
open CategoryTheory Opposite TopologicalSpace OMA.S_mo_462309

def P : Type := Fin 5

instance : DecidableEq P := inferInstanceAs (DecidableEq (Fin 5))
instance : Fintype P := inferInstanceAs (Fintype (Fin 5))
def p0 : P := (0 : Fin 5)
def p1 : P := (1 : Fin 5)
def p2 : P := (2 : Fin 5)
def p3 : P := (3 : Fin 5)
def p4 : P := (4 : Fin 5)

def OpenP (S : Set P) : Prop :=
  (p2 ∈ S ∨ p3 ∈ S ∨ p4 ∈ S) → p0 ∈ S ∧ p1 ∈ S

instance topP : TopologicalSpace P where
  IsOpen := OpenP
  isOpen_univ := fun _ => ⟨trivial, trivial⟩
  isOpen_inter := fun S T hS hT h => by
    rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨⟨(hS (Or.inl a)).1, (hT (Or.inl b)).1⟩, ⟨(hS (Or.inl a)).2, (hT (Or.inl b)).2⟩⟩
    · exact ⟨⟨(hS (Or.inr (Or.inl a))).1, (hT (Or.inr (Or.inl b))).1⟩,
        ⟨(hS (Or.inr (Or.inl a))).2, (hT (Or.inr (Or.inl b))).2⟩⟩
    · exact ⟨⟨(hS (Or.inr (Or.inr a))).1, (hT (Or.inr (Or.inr b))).1⟩,
        ⟨(hS (Or.inr (Or.inr a))).2, (hT (Or.inr (Or.inr b))).2⟩⟩
  isOpen_sUnion := fun K hK h => by
    have key : ∀ S ∈ K, (p2 ∈ S ∨ p3 ∈ S ∨ p4 ∈ S) →
        p0 ∈ ⋃₀ K ∧ p1 ∈ ⋃₀ K := fun S hS hh =>
      ⟨⟨S, hS, (hK S hS hh).1⟩, ⟨S, hS, (hK S hS hh).2⟩⟩
    rcases h with ⟨S, hS, a⟩ | ⟨S, hS, a⟩ | ⟨S, hS, a⟩
    · exact key S hS (Or.inl a)
    · exact key S hS (Or.inr (Or.inl a))
    · exact key S hS (Or.inr (Or.inr a))

abbrev XP : TopCat.{0} := TopCat.of P

instance : DecidableEq XP := inferInstanceAs (DecidableEq P)
instance : Fintype XP := inferInstanceAs (Fintype P)

def Fpre : XP.Presheaf AddCommGrpCat.{0} where
  obj U := AddCommGrpCat.of C(U.unop, ℤ)
  map {U V} i := AddCommGrpCat.ofHom
    { toFun := fun g => g.comp ⟨fun x => ⟨x.1, i.unop.le x.2⟩, by fun_prop⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

def isoTop : Fpre ⋙ forget AddCommGrpCat ≅ TopCat.presheafToTop XP (TopCat.of ℤ) :=
  NatIso.ofComponents (fun U => Equiv.toIso
    { toFun := fun g => TopCat.ofHom g
      invFun := fun f => f.hom
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }) (by intros; rfl)

def Fsh : XP.Sheaf AddCommGrpCat.{0} :=
  ⟨Fpre, (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat) Fpre).mpr
    (TopCat.Presheaf.isSheaf_of_iso isoTop.symm (TopCat.sheafToTop (X := XP) (TopCat.of ℤ)).2)⟩

def toC {O : Opens XP} (g : Sections Fsh.presheaf O) : C(O, ℤ) := g

def ev {O : Opens XP} (g : Sections Fsh.presheaf O) (x : O) : ℤ := toC g x

lemma ev_add {O : Opens XP} (g g' : Sections Fsh.presheaf O) (x : O) :
    ev (g + g') x = ev g x + ev g' x := rfl
lemma ev_sub {O : Opens XP} (g g' : Sections Fsh.presheaf O) (x : O) :
    ev (g - g') x = ev g x - ev g' x := rfl
lemma ev_zero {O : Opens XP} (x : O) : ev (0 : Sections Fsh.presheaf O) x = 0 := rfl
lemma ev_restrict {O O' : Opens XP} (h : O ≤ O') (g : Sections Fsh.presheaf O') (x : O) :
    ev (restrict Fsh.presheaf h g) x = ev g ⟨x.1, h x.2⟩ := rfl
lemma ext_ev {O : Opens XP} (g g' : Sections Fsh.presheaf O) (h : ∀ x, ev g x = ev g' x) :
    g = g' := ContinuousMap.ext h

lemma cont_small (O : Opens XP) (hO : ∀ x ∈ O, x = p0 ∨ x = p1)
    (f : O → ℤ) : Continuous f := by
  rw [continuous_def]
  intro s _
  rw [isOpen_induced_iff]
  refine ⟨Subtype.val '' (f ⁻¹' s), ?_, Set.preimage_image_eq _ Subtype.val_injective⟩
  intro h
  exfalso
  rcases h with ⟨y, -, hy⟩ | ⟨y, -, hy⟩ | ⟨y, -, hy⟩ <;>
  · rcases hO y.1 y.2 with h' | h' <;> rw [h'] at hy <;> exact absurd hy (by decide)

lemma const_big (O : Opens XP) (g : Sections Fsh.presheaf O) (p q : O)
    (hp : p.1 = p2 ∨ p.1 = p3 ∨ p.1 = p4)
    (hq : q.1 = p0 ∨ q.1 = p1) : ev g q = ev g p := by
  have := (toC g).continuous.isOpen_preimage {ev g p} (isOpen_discrete _)
  rw [isOpen_induced_iff] at this
  obtain ⟨T, hT, hTe⟩ := this
  have hpT : p.1 ∈ T := by
    have : p ∈ Subtype.val ⁻¹' T := by rw [hTe]; rfl
    exact this
  have h01 := hT (by rcases hp with h | h | h <;> rw [h] at hpT <;> simp [hpT])
  have hqT : q ∈ Subtype.val ⁻¹' T := by
    rcases hq with h | h
    · show q.1 ∈ T
      rw [h]; exact h01.1
    · show q.1 ∈ T
      rw [h]; exact h01.2
  rw [hTe] at hqT
  exact hqT

def B1 : Opens XP := ⟨{x : P | x ≠ p3}, fun _ => ⟨by decide, by decide⟩⟩
def B2 : Opens XP := ⟨{x : P | x ≠ p2}, fun _ => ⟨by decide, by decide⟩⟩
def Uo : Opens XP := ⟨{x : P | x ≠ p4}, fun _ => ⟨by decide, by decide⟩⟩

def Uc : Fin 3 → Opens XP := ![B1, B2, Uo]
def Vc : Fin 2 → Opens XP := ![B1, B2]
def tt : Fin 2 → Fin 3 := ![0, 1]

lemma htt : ∀ j, Vc j ≤ Uc (tt j) := by
  intro j; fin_cases j <;> exact le_rfl

def e (i j k : Fin 3) : ℤ := if i = j ∨ j = k ∨ i = k then 0 else if i + 1 = j then 1 else -1

lemma mem_Uc (i : Fin 3) (x : P) : x ∈ Uc i ↔
    (i = 0 ∧ x ≠ p3) ∨ (i = 1 ∧ x ≠ p2) ∨ (i = 2 ∧ x ≠ p4) := by
  fin_cases i <;> simp [Uc, B1, B2, Uo] <;> rfl

lemma tri_sub (i j k : Fin 3) (he : e i j k ≠ 0) :
    ∀ x ∈ Triple Uc i j k, x = p0 ∨ x = p1 := by
  intro x hx
  have h1 := (mem_Uc i x).1 hx.1.1
  have h2 := (mem_Uc j x).1 hx.1.2
  have h3 := (mem_Uc k x).1 hx.2
  clear hx
  revert he h1 h2 h3
  revert i j k x
  decide

def cfun (i j k : Fin 3) : C(Triple Uc i j k, ℤ) :=
  if he : e i j k ≠ 0 then
    e i j k • (⟨fun x => if x.1 = p0 then 1 else 0, cont_small _ (tri_sub i j k he) _⟩)
  else 0

def cval : C2 Fsh.presheaf Uc := fun i j k => cfun i j k

lemma ev_cval (i j k : Fin 3) (y : Triple Uc i j k) :
    ev (cval i j k) y = e i j k * (if y.1 = p0 then 1 else 0) := by
  show cfun i j k y = _
  by_cases he : e i j k = 0
  · simp [cfun, he]
  · simp [cfun, he]

lemma e_key : ∀ i j k l : Fin 3, e j k l - e i k l + e i j l - e i j k = 0 := by decide

lemma cocycle_cval : Cocycle Fsh.presheaf Uc cval := by
  intro i j k l
  apply ext_ev
  intro x
  show ev (cval j k l) ⟨x.1, ⟨⟨x.2.1.1.2, x.2.1.2⟩, x.2.2⟩⟩
    - ev (cval i k l) ⟨x.1, ⟨⟨x.2.1.1.1, x.2.1.2⟩, x.2.2⟩⟩
    + ev (cval i j l) ⟨x.1, ⟨x.2.1.1, x.2.2⟩⟩ - ev (cval i j k) ⟨x.1, x.2.1⟩ = 0
  rw [ev_cval, ev_cval, ev_cval, ev_cval]
  simp only
  rw [← sub_mul, ← add_mul, ← sub_mul, e_key, zero_mul]

lemma e_tt : ∀ i j k : Fin 2, e (tt i) (tt j) (tt k) = 0 := by decide

lemma refine_zero : coboundary Fsh.presheaf Vc 0 = refineCocycle Fsh.presheaf tt htt cval := by
  funext i j k
  apply ext_ev
  intro x
  show (0 : ℤ) - 0 + 0 = ev (cval (tt i) (tt j) (tt k))
    ⟨x.1, ⟨⟨htt i x.2.1.1, htt j x.2.1.2⟩, htt k x.2.2⟩⟩
  rw [ev_cval, e_tt]
  simp

lemma mU (i : Fin 3) (x : P)
    (h : (i = 0 ∧ x ≠ p3) ∨ (i = 1 ∧ x ≠ p2) ∨ (i = 2 ∧ x ≠ p4)) : x ∈ Uc i :=
  (mem_Uc i x).2 h

lemma mP (i j : Fin 3) (x : P) (hi : x ∈ Uc i) (hj : x ∈ Uc j) : x ∈ Pair Uc i j := ⟨hi, hj⟩
lemma mT (i j k : Fin 3) (x : P) (hi : x ∈ Uc i) (hj : x ∈ Uc j) (hk : x ∈ Uc k) :
    x ∈ Triple Uc i j k := ⟨⟨hi, hj⟩, hk⟩

end Cex

open Cex OMA.S_mo_462309 CategoryTheory Opposite TopologicalSpace in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462309.main) := by
  intro H
  have cU : Cover Uc := fun x => by
    by_cases h : x = p3
    · exact ⟨1, mU 1 x (Or.inr (Or.inl ⟨rfl, by rw [h]; decide⟩))⟩
    · exact ⟨0, mU 0 x (Or.inl ⟨rfl, h⟩)⟩
  have cV : Cover Vc := fun x => by
    by_cases h : x = p3
    · exact ⟨1, show x ≠ p2 by rw [h]; decide⟩
    · exact ⟨0, h⟩
  obtain ⟨b, hb⟩ := H XP Fsh (Fin 3) (Fin 2) Uc Vc cU cV tt htt cval cocycle_cval ⟨0, refine_zero⟩
  have h012 := congrFun (congrFun (congrFun hb 0) 1) 2
  have a1 : ev (b 1 2) ⟨p0, mP 1 2 p0 (mU 1 p0 (by decide)) (mU 2 p0 (by decide))⟩
      - ev (b 0 2) ⟨p0, mP 0 2 p0 (mU 0 p0 (by decide)) (mU 2 p0 (by decide))⟩
      + ev (b 0 1) ⟨p0, mP 0 1 p0 (mU 0 p0 (by decide)) (mU 1 p0 (by decide))⟩
      = ev (cval 0 1 2) ⟨p0, mT 0 1 2 p0 (mU 0 p0 (by decide)) (mU 1 p0 (by decide)) (mU 2 p0 (by decide))⟩ :=
    congrArg (fun g => ev g ⟨p0, mT 0 1 2 p0 (mU 0 p0 (by decide)) (mU 1 p0 (by decide)) (mU 2 p0 (by decide))⟩) h012
  have a2 : ev (b 1 2) ⟨p1, mP 1 2 p1 (mU 1 p1 (by decide)) (mU 2 p1 (by decide))⟩
      - ev (b 0 2) ⟨p1, mP 0 2 p1 (mU 0 p1 (by decide)) (mU 2 p1 (by decide))⟩
      + ev (b 0 1) ⟨p1, mP 0 1 p1 (mU 0 p1 (by decide)) (mU 1 p1 (by decide))⟩
      = ev (cval 0 1 2) ⟨p1, mT 0 1 2 p1 (mU 0 p1 (by decide)) (mU 1 p1 (by decide)) (mU 2 p1 (by decide))⟩ :=
    congrArg (fun g => ev g ⟨p1, mT 0 1 2 p1 (mU 0 p1 (by decide)) (mU 1 p1 (by decide)) (mU 2 p1 (by decide))⟩) h012
  rw [ev_cval] at a1 a2
  rw [const_big _ (b 1 2) ⟨p3, mP 1 2 p3 (mU 1 p3 (by decide)) (mU 2 p3 (by decide))⟩ _ (Or.inr (Or.inl rfl))
      (Or.inl rfl),
    const_big _ (b 0 2) ⟨p2, mP 0 2 p2 (mU 0 p2 (by decide)) (mU 2 p2 (by decide))⟩ _ (Or.inl rfl)
      (Or.inl rfl),
    const_big _ (b 0 1) ⟨p4, mP 0 1 p4 (mU 0 p4 (by decide)) (mU 1 p4 (by decide))⟩ _ (Or.inr (Or.inr rfl))
      (Or.inl rfl)] at a1
  rw [const_big _ (b 1 2) ⟨p3, mP 1 2 p3 (mU 1 p3 (by decide)) (mU 2 p3 (by decide))⟩ _ (Or.inr (Or.inl rfl))
      (Or.inr rfl),
    const_big _ (b 0 2) ⟨p2, mP 0 2 p2 (mU 0 p2 (by decide)) (mU 2 p2 (by decide))⟩ _ (Or.inl rfl)
      (Or.inr rfl),
    const_big _ (b 0 1) ⟨p4, mP 0 1 p4 (mU 0 p4 (by decide)) (mU 1 p4 (by decide))⟩ _ (Or.inr (Or.inr rfl))
      (Or.inr rfl)] at a2
  have he : e 0 1 2 = 1 := by decide
  have h10 : (p1 = p0) = False := by decide
  simp only [he, h10, if_true, if_false] at a1 a2
  omega
