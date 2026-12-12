import OMAStatements.S_mo_221438
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

open OMA.S_mo_221438 Module
namespace Proof_S_mo_221438

variable {V Q : Type} [AddCommGroup V] [Module K V]
variable {M : Machine Q V} {W U : Submodule K V} {x y : V}

private lemma unique {q t b b'} (h : Run M W q t b) (h' : Run M U q t b') : b = b' := by
  induction h with
  | halt h =>
    cases h' with
    | halt e => exact Sum.inl.inj (h.symm.trans e)
    | move e => cases h.symm.trans e
  | move h _ _ ih =>
    cases h' with
    | halt e => cases h.symm.trans e
    | move e _ k =>
      cases Sum.inr.inj (h.symm.trans e)
      exact ih k

private def Paired (U : Submodule K V) (x y v w : V) : Prop :=
  ∃ (a : K) (c : V), c ∈ U ∧ v = a • x + c ∧ w = a • y + c

private lemma const {c : V} (h : c ∈ U) : Paired U x y c c :=
  ⟨0,c,h,by simp,by simp⟩

private lemma plus {v w v' w' : V} (h : Paired U x y v w) (k : Paired U x y v' w') :
    Paired U x y (v + v') (w + w') := by
  obtain ⟨a,c,hc,rfl,rfl⟩ := h
  obtain ⟨b,d,hd,rfl,rfl⟩ := k
  exact ⟨a+b,c+d,U.add_mem hc hd,by rw [add_smul,add_add_add_comm],
    by rw [add_smul,add_add_add_comm]⟩

private lemma rigid (hx : x ∉ U) {a b : K} {c d : V} (hc : c ∈ U) (hd : d ∈ U)
    (h : a • x + c = b • x + d) : a = b ∧ c = d := by
  have hab : a = b := by
    by_contra hab
    have e : (a-b) • x = d-c := by
      rw [sub_smul,sub_eq_sub_iff_add_eq_add,add_comm d]
      exact h
    exact hx ((U.smul_mem_iff (sub_ne_zero.mpr hab)).mp (e.symm ▸ U.sub_mem hd hc))
  subst b
  exact ⟨rfl,add_left_cancel h⟩

private lemma same_test (hx : x ∉ U) (hy : y ∉ U)
    {v w v' w' : V} (h : Paired U x y v w) (k : Paired U x y v' w') :
    v = v' ↔ w = w' := by
  obtain ⟨a,c,hc,rfl,rfl⟩ := h
  obtain ⟨b,d,hd,rfl,rfl⟩ := k
  constructor
  · intro e
    obtain ⟨rfl,rfl⟩ := rigid hx hc hd e
    rfl
  · intro e
    obtain ⟨rfl,rfl⟩ := rigid hy hc hd e
    rfl

-- The computation follows the original path. Only constants used on that
-- path have to belong to U. The new computation may use a different span.
private lemma replay (hx : x ∉ U) (hy : y ∉ U) {q t b}
    (h : Run M W q t b) (hpar : ∀ i, M.parameter i ∈ W → M.parameter i ∈ U)
    {s : ℤ → V} (hs : ∀ i, Paired U x y (t i) (s i)) : Run M ⊤ q s b := by
  induction h generalizing s with
  | halt e => exact .halt e
  | @move q t b a e hc _ ih =>
    have h := hpar q hc
    have hj : jump a (M.parameter q) s = jump a (M.parameter q) t := by
      unfold jump
      classical
      exact if_congr (same_test hx hy (hs a.left) (plus (hs a.right) (const h))).symm rfl rfl
    apply Run.move e Submodule.mem_top
    rw [hj]
    apply ih
    intro i
    unfold update
    cases a.store with
    | none => exact hs _
    | some z =>
      rcases z with ⟨k,l,r⟩
      dsimp only
      split
      · exact plus (plus (hs l) (hs r)) (const h)
      · exact hs _

private lemma outside [Infinite V] (T : Submodule K V) [FiniteDimensional K T] :
    ∃ z : V, z ∉ T := by
  let _ : Finite T := Module.finite_of_finite K
  exact (Set.toFinite (T : Set V)).exists_notMem

private lemma lower [Infinite V] {d : ℕ} {f : V → Bool} (hf : Level d f) :
    Exceptional d f := by
  obtain ⟨Q,hQ,M,hM⟩ := hf
  let C := Submodule.span K (Set.range M.parameter)
  let _ : FiniteDimensional K C := Module.Finite.span_of_finite K (Set.finite_range _)
  obtain ⟨x,hx⟩ := outside C
  obtain ⟨W,hW,hd,hxw,run⟩ := hM x
  let U := W ⊓ C
  have hu : U < W := lt_of_le_not_ge inf_le_left (fun h => hx (h hxw).2)
  refine ⟨U,f x,by infer_instance,
    lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt hu) hd,?_⟩
  intro y hy
  obtain ⟨_,_,_,_,hr⟩ := hM y
  apply unique hr
  apply replay (U := U) (x := x) (y := y) (fun h => hx h.2) hy run
  · intro i hi
    exact ⟨hi,Submodule.subset_span (Set.mem_range_self _)⟩
  · intro i
    unfold initial
    split
    · exact ⟨1,0,U.zero_mem,by simp,by simp⟩
    · exact const U.zero_mem

private lemma adjoining (T : Submodule K V) [FiniteDimensional K T] (z : V) :
    finrank K (T ⊔ Submodule.span K {z} : Submodule K V) ≤ finrank K T + 1 := by
  apply (Submodule.finrank_add_le_finrank_add_finrank T _).trans
  exact Nat.add_le_add_left (le_trans (finrank_span_le_card {z}) (by simp)) _

-- A sequential table lookup, with the remaining keys stored in the
-- finite control. The input remains in cell zero throughout.
open scoped Classical

private noncomputable def scan (U : Submodule K V) [Fintype U] (b : Bool) (f : V → Bool) :
    Machine (Bool ⊕ Finset U) V where
  start := .inr Finset.univ
  parameter
    | .inl _ => 0
    | .inr s => if hs : s.Nonempty then hs.choose.val else 0
  code
    | .inl v => .inl v
    | .inr s =>
      if hs : s.Nonempty then
        .inr ⟨0,1,none,0,.inl (f hs.choose.val),.inr (s.erase hs.choose)⟩
      else .inl b

private lemma scan_run [Fintype U] {b : Bool} {f : V → Bool} (huw : U ≤ W)
    (s : Finset U) (hs : f x ≠ b → ∃ v ∈ s, (v : V) = x) :
    Run (scan U b f) W (.inr s) (initial x) (f x) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : s.Nonempty
    · let v := he.choose
      let a : Action (Bool ⊕ Finset U) :=
        ⟨0,1,none,0,.inl (f v.val),.inr (s.erase v)⟩
      have hc : (scan U b f).code (.inr s) = .inr a := by
        simp [scan,he,a,v]
      have hp : (scan U b f).parameter (.inr s) = v.val := by simp [scan,he,v]
      refine Run.move hc (hp.symm ▸ huw v.property) ?_
      rw [hp]
      have hu : update a v.val (initial x) = initial x := by
        funext i
        simp [update,a]
      rw [hu]
      by_cases h : x = v.val
      · have hj : jump a v.val (initial x) = .inl (f v.val) := by
          simp [jump,a,initial,h]
        rw [hj]
        exact Run.halt (by simp [scan,h])
      · have hj : jump a v.val (initial x) = .inr (s.erase v) := by
          simp [jump,a,initial,h]
        rw [hj]
        apply ih _ (Finset.erase_ssubset he.choose_spec)
        intro hx
        obtain ⟨w,hw,hwx⟩ := hs hx
        have hn : w ≠ v := by rintro rfl; exact h hwx.symm
        exact ⟨w,Finset.mem_erase.mpr ⟨hn,hw⟩,hwx⟩
    · have hb : f x = b := by
        by_contra hn
        obtain ⟨w,hw,_⟩ := hs hn
        exact he ⟨w,hw⟩
      exact Run.halt (by simp [scan,he,hb])

private lemma upper {d : ℕ} {f : V → Bool} (h : Exceptional d f) : Level d f := by
  obtain ⟨U,b,hU,hu,hb⟩ := h
  let _ : Finite U := Module.finite_of_finite K
  let _ : Fintype U := Fintype.ofFinite _
  refine ⟨Bool ⊕ Finset U,inferInstance,scan U b f,?_⟩
  intro x
  let W := U ⊔ Submodule.span K {x}
  refine ⟨W,by infer_instance,(adjoining U x).trans hu,?_,?_⟩
  · exact (show Submodule.span K {x} ≤ W from le_sup_right)
      (Submodule.subset_span (Set.mem_singleton _))
  · apply scan_run (U := U) (W := W) (x := x) le_sup_left Finset.univ
    intro hne
    exact ⟨⟨x,Classical.byContradiction (fun hn => hne (hb x hn))⟩,Finset.mem_univ _,rfl⟩

private lemma dimensions (V : Type) [AddCommGroup V] [Module K V] [Infinite V] (d : ℕ) :
    ∃ U : Submodule K V, FiniteDimensional K U ∧ finrank K U = d := by
  induction d with
  | zero => exact ⟨⊥,inferInstance,finrank_bot _ _⟩
  | succ d ih =>
    obtain ⟨U,hU,hu⟩ := ih
    obtain ⟨x,hx⟩ := outside U
    let W := U ⊔ Submodule.span K {x}
    have hxw : x ∈ W := (show Submodule.span K {x} ≤ W from le_sup_right)
      (Submodule.subset_span (Set.mem_singleton _))
    have lt : U < W := lt_of_le_not_ge le_sup_left fun h => hx (h hxw)
    have hlo := Submodule.finrank_lt_finrank_of_lt lt
    have hhi : finrank K W ≤ finrank K U + 1 := adjoining U x
    refine ⟨W,inferInstance,?_⟩
    omega

private lemma strict (V : Type) [AddCommGroup V] [Module K V] [Infinite V] (d : ℕ) :
    ∃ f : V → Bool, Level (d + 1) f ∧ ¬ Level d f := by
  obtain ⟨U,hU,hu⟩ := dimensions V d
  let f : V → Bool := fun x => decide (x ∈ U)
  refine ⟨f,upper ⟨U,false,hU,by omega,fun x hx => by simp [f,hx]⟩,?_⟩
  intro h
  obtain ⟨W,b,hW,hw,hb⟩ := lower h
  obtain ⟨z,hz⟩ := outside (U ⊔ W)
  have hzu : z ∉ U := fun hm => hz ((show U ≤ U ⊔ W from le_sup_left) hm)
  have hzw : z ∉ W := fun hm => hz ((show W ≤ U ⊔ W from le_sup_right) hm)
  have he : b = false := by rw [← hb z hzw]; simp [f,hzu]
  have hsub : U ≤ W := by
    intro x hx
    by_contra hn
    have ha := hb x hn
    simp [f,hx,he] at ha
  exact (not_lt_of_ge (Submodule.finrank_mono hsub)) (hu.symm ▸ hw)

private lemma binary (f : K → Bool) : Level 1 f := by
  apply upper
  refine ⟨⊥,f 1,inferInstance,by simp,?_⟩
  intro x hx
  have e : ∀ a : K, a ≠ 0 → a = 1 := by decide
  exact congrArg f (e x (fun hz => hx (by simp [hz])))

end Proof_S_mo_221438

open Proof_S_mo_221438

theorem OMA.solution : type_of% @OMA.S_mo_221438.main := by
  refine ⟨?_,binary⟩
  intro V _ _ _
  exact ⟨fun _ _ => ⟨lower,upper⟩,strict V⟩
