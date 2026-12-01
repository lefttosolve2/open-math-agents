import OMAStatements.S_mo_355521

/-!
Explicit finite lifting tests: empty into a point, two incomparable points
into a diamond, and the square into the square with an interpolating point.
Source: Tim Campion, MathOverflow355521 (CC BY-SA, unrefereed, no DOI).
Statement and definitions: @ChaloupeMusic, PR92045.
Independent finite-order argument and Lean code; no mathematical novelty claimed.
Mathlib finite completion (Peter Nelson, Yaël Dillies) and minimality
(Aaron Anderson) are imported ingredients, not a proof of this target.
-/

namespace D8Lift
open OMA.S_mo_355521

structure Ranked (n : ℕ) (height : Fin n → ℕ) where
  val : Fin n
  deriving DecidableEq, Fintype

lemma ranked_ext {n : ℕ} {height : Fin n → ℕ} {x y : Ranked n height}
    (h : x.val=y.val) : x=y := by
  cases x
  cases y
  cases h
  rfl

instance rankedOrder (n : ℕ) (height : Fin n → ℕ) : PartialOrder (Ranked n height) where
  le x y := x=y ∨ height x.val<height y.val
  le_refl x := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl|hxy
    · exact hyz
    rcases hyz with rfl|hyz
    · exact Or.inr hxy
    exact Or.inr (lt_trans hxy hyz)
  le_antisymm x y hxy hyx := by
    rcases hxy with hxy|hxy
    · exact hxy
    rcases hyx with hyx|hyx
    · exact hyx.symm
    exact False.elim (lt_asymm hxy hyx)

instance rankedDecidableLE (n : ℕ) (height : Fin n → ℕ) :
    DecidableLE (Ranked n height) :=
  fun x y => inferInstanceAs (Decidable (x=y ∨ height x.val<height y.val))

abbrev Two := Ranked 2 (fun _ => 0)
abbrev Diamond := Ranked 4 (fun i => if i=2 then 0 else if i=3 then 2 else 1)
abbrev Square := Ranked 4 (fun i => if i<2 then 0 else 2)
abbrev Filled := Ranked 5 (fun i => if i<2 then 0 else if i<4 then 2 else 1)

def emptyEmbedding : Fin 0 ↪o Fin 1 where
  toFun := Fin.elim0
  inj' := by intro x;exact Fin.elim0 x
  map_rel_iff' := by intro x;exact Fin.elim0 x

def boundsEmbedding : Two ↪o Diamond where
  toFun x := ⟨⟨x.val.val,by have := x.val.isLt;omega⟩⟩
  inj' := by
    intro x y h
    apply ranked_ext
    apply Fin.ext
    exact congrArg (fun z : Diamond => z.val.val) h
  map_rel_iff' := by
    intro x y
    rcases x with ⟨x⟩
    rcases y with ⟨y⟩
    fin_cases x <;> fin_cases y <;> decide

def middleEmbedding : Square ↪o Filled where
  toFun x := ⟨⟨x.val.val,by have := x.val.isLt;omega⟩⟩
  inj' := by
    intro x y h
    apply ranked_ext
    apply Fin.ext
    exact congrArg (fun z : Filled => z.val.val) h
  map_rel_iff' := by
    intro x y
    rcases x with ⟨x⟩
    rcases y with ⟨y⟩
    fin_cases x <;> fin_cases y <;> decide

variable {L : Type} [PartialOrder L]

lemma lift_nonempty (h : HasRightLifting L emptyEmbedding) : Nonempty L := by
  let f : Fin 0 →o L := ⟨Fin.elim0,by intro x;exact Fin.elim0 x⟩
  obtain ⟨g,hg⟩ := h f
  exact ⟨g 0⟩

lemma lift_bounds (h : HasRightLifting L boundsEmbedding) (a b : L) :
    (∃ c, a≤c ∧ b≤c) ∧ (∃ d, d≤a ∧ d≤b) := by
  let f : Two →o L := {
    toFun x := ![a,b] x.val
    monotone' := by
      intro x y hxy
      change x=y ∨ (0 : ℕ)<0 at hxy
      rcases hxy with rfl|hxy
      · exact le_rfl
      · omega }
  obtain ⟨g,hg⟩ := h f
  have h0 : g (boundsEmbedding ⟨0⟩)=a := by exact hg ⟨0⟩
  have h1 : g (boundsEmbedding ⟨1⟩)=b := by exact hg ⟨1⟩
  constructor
  · refine ⟨g ⟨3⟩,?_,?_⟩
    · rw [← h0]
      exact g.monotone (Or.inr (by decide))
    · rw [← h1]
      exact g.monotone (Or.inr (by decide))
  · refine ⟨g ⟨2⟩,?_,?_⟩
    · rw [← h0]
      exact g.monotone (Or.inr (by decide))
    · rw [← h1]
      exact g.monotone (Or.inr (by decide))

lemma lift_interpolate (h : HasRightLifting L middleEmbedding)
    (a b c d : L) (hac : a≤c) (had : a≤d) (hbc : b≤c) (hbd : b≤d) :
    ∃ x, a≤x ∧ b≤x ∧ x≤c ∧ x≤d := by
  let f : Square →o L := {
    toFun x := ![a,b,c,d] x.val
    monotone' := by
      intro x y hxy
      rcases hxy with hxy|hxy
      · rw [hxy]
      rcases x with ⟨x⟩
      rcases y with ⟨y⟩
      fin_cases x <;> fin_cases y <;> simp_all }
  obtain ⟨g,hg⟩ := h f
  have h0 : g (middleEmbedding ⟨0⟩)=a := by exact hg ⟨0⟩
  have h1 : g (middleEmbedding ⟨1⟩)=b := by exact hg ⟨1⟩
  have h2 : g (middleEmbedding ⟨2⟩)=c := by exact hg ⟨2⟩
  have h3 : g (middleEmbedding ⟨3⟩)=d := by exact hg ⟨3⟩
  refine ⟨g ⟨4⟩,?_,?_,?_,?_⟩
  · rw [← h0]
    exact g.monotone (Or.inr (by decide))
  · rw [← h1]
    exact g.monotone (Or.inr (by decide))
  · rw [← h2]
    exact g.monotone (Or.inr (by decide))
  · rw [← h3]
    exact g.monotone (Or.inr (by decide))

end D8Lift

namespace D8Lift
open OMA.S_mo_355521

lemma exists_lub_of_interpolation {L : Type} [PartialOrder L] [Finite L]
    (hup : ∀ a b : L, ∃ c, a≤c ∧ b≤c)
    (hint : ∀ a b c d : L, a≤c → a≤d → b≤c → b≤d →
      ∃ x, a≤x ∧ b≤x ∧ x≤c ∧ x≤d) (a b : L) :
    ∃ s, IsLUB {a,b} s := by
  classical
  obtain ⟨c,hac,hbc⟩ := hup a b
  let S : Set L := {x | a≤x ∧ b≤x}
  have hn : S.Nonempty := ⟨c,hac,hbc⟩
  obtain ⟨m,hm,hmin⟩ := (Set.isPWO_of_finite (s := S)).exists_minimal hn
  refine ⟨m,?_,?_⟩
  · intro x hx
    rcases hx with rfl|hx
    · exact hm.1
    · rw [Set.mem_singleton_iff] at hx
      subst x
      exact hm.2
  · intro d hd
    have had : a≤d := hd (by simp)
    have hbd : b≤d := hd (by simp)
    obtain ⟨x,hax,hbx,hxm,hxd⟩ := hint a b m d hm.1 had hm.2 hbd
    exact (hmin ⟨hax,hbx⟩ hxm).trans hxd

lemma lattice_of_tests {L : Type} [PartialOrder L] [Finite L]
    (hne : Nonempty L)
    (hb : ∀ a b : L, (∃ c, a≤c ∧ b≤c) ∧ (∃ d, d≤a ∧ d≤b))
    (hint : ∀ a b c d : L, a≤c → a≤d → b≤c → b≤d →
      ∃ x, a≤x ∧ b≤x ∧ x≤c ∧ x≤d) : IsLatticePoset L := by
  refine ⟨hne,fun a b => ⟨?_,?_⟩⟩
  · exact exists_lub_of_interpolation (fun a b => (hb a b).1) hint a b
  · apply exists_lub_of_interpolation (L := Lᵒᵈ) (fun a b => (hb a b).2)
    intro c d e f hec hfc hed hfd
    obtain ⟨x,hex,hfx,hxc,hxd⟩ := hint e f c d hec hed hfc hfd
    exact ⟨x,hxc,hxd,hex,hfx⟩

lemma complete_lift {L : Type} [CompleteLattice L] {A B : Type}
    [PartialOrder A] [PartialOrder B] (e : A ↪o B) : HasRightLifting L e := by
  intro f
  let g : B →o L := {
    toFun b := ⨆ a : A, ⨆ (_h : e a≤b), f a
    monotone' := by
      intro b c hbc
      apply iSup_le
      intro a
      apply iSup_le
      intro hab
      exact le_iSup_of_le a (le_iSup_of_le (hab.trans hbc) le_rfl) }
  refine ⟨g,fun a => le_antisymm ?_ ?_⟩
  · apply iSup_le
    intro x
    apply iSup_le
    intro hxa
    exact f.monotone (e.le_iff_le.mp hxa)
  · exact le_iSup_of_le a (le_iSup_of_le le_rfl le_rfl)

lemma finite_lattice_lift {L : Type} [PartialOrder L] [Finite L]
    (hL : IsLatticePoset L) {A B : Type} [PartialOrder A] [PartialOrder B]
    (e : A ↪o B) : HasRightLifting L e := by
  classical
  letI : Nonempty L := hL.1
  letI : Fintype L := Fintype.ofFinite L
  let sup (a b : L) : L := Classical.choose (hL.2 a b).1
  let inf (a b : L) : L := Classical.choose (hL.2 a b).2
  letI : Lattice L := Lattice.ofIsLUBofIsGLB sup inf
    (fun a b => Classical.choose_spec (hL.2 a b).1)
    (fun a b => Classical.choose_spec (hL.2 a b).2)
  letI : CompleteLattice L := Fintype.toCompleteLatticeOfNonempty L
  exact complete_lift e

end D8Lift

namespace D8Lift
open OMA.S_mo_355521

def As (i : Fin 3) : Type := ![Fin 0,Two,Square] i
def Bs (i : Fin 3) : Type := ![Fin 1,Diamond,Filled] i

instance finiteAs (i : Fin 3) : Finite (As i) := by
  fin_cases i <;> dsimp [As] <;> infer_instance

instance finiteBs (i : Fin 3) : Finite (Bs i) := by
  fin_cases i <;> dsimp [Bs] <;> infer_instance

instance orderAs (i : Fin 3) : PartialOrder (As i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact inferInstanceAs (PartialOrder (Fin 0))
  · refine Fin.cases ?_ (fun k => ?_) j
    · exact inferInstanceAs (PartialOrder Two)
    · exact Fin.cases (inferInstanceAs (PartialOrder Square)) (fun j => Fin.elim0 j) k

instance orderBs (i : Fin 3) : PartialOrder (Bs i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact inferInstanceAs (PartialOrder (Fin 1))
  · refine Fin.cases ?_ (fun k => ?_) j
    · exact inferInstanceAs (PartialOrder Diamond)
    · exact Fin.cases (inferInstanceAs (PartialOrder Filled)) (fun j => Fin.elim0 j) k

def tests (i : Fin 3) : As i ↪o Bs i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact emptyEmbedding
  · refine Fin.cases ?_ (fun k => ?_) j
    · exact boundsEmbedding
    · exact Fin.cases middleEmbedding (fun j => Fin.elim0 j) k

lemma full :
    ∃ (k : ℕ) (A B : Fin k → Type) (_ : ∀ i, Finite (A i)) (_ : ∀ i, Finite (B i))
      (_ : ∀ i, PartialOrder (A i)) (_ : ∀ i, PartialOrder (B i)) (e : ∀ i, A i ↪o B i),
      ∀ (L : Type) [Finite L] [PartialOrder L],
        IsLatticePoset L ↔ ∀ i, HasRightLifting L (e i) := by
  refine ⟨3,As,Bs,fun i => inferInstance,fun i => inferInstance,
    fun i => inferInstance,fun i => inferInstance,tests,?_⟩
  intro L hfin hpo
  constructor
  · intro hL i
    exact finite_lattice_lift hL (tests i)
  · intro hL
    exact lattice_of_tests (lift_nonempty (hL 0)) (lift_bounds (hL 1))
      (lift_interpolate (hL 2))

end D8Lift

theorem OMA.solution : type_of% @OMA.S_mo_355521.main := by
  exact D8Lift.full
