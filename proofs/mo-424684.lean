import OMAStatements.S_mo_424684
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_424684
namespace Fibers
variable {n m : ℕ}

lemma recover (M : Arr n) (sym : ∀ i j, M i j = M j i)
    (h : ∀ k, pol M M k = 0) : ∃ x, M = outer x := by
  have eq (d i j : Fin n) : M d d * M i j = M i d * M d j :=
    sub_eq_zero.mp (h (d,i,j))
  by_cases z : ∀ i, M i i = 0
  · refine ⟨fun _ => 0, ?_⟩
    funext i j
    have r := eq i j j
    rw [z i, zero_mul, sym j i] at r
    simpa [outer] using (mul_self_eq_zero.mp r.symm)
  push Not at z
  obtain ⟨d,hd⟩ := z
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_eq_mul_self (M d d)
  have hn : u ≠ 0 := by intro h0; apply hd; rw [hu,h0,zero_mul]
  refine ⟨fun i => M i d / u, ?_⟩
  funext i j
  unfold outer
  rw [div_mul_div_comm, ← hu, eq_div_iff hd, mul_comm, eq d i j, sym j d]

lemma reduce {T : Type} (A : Fin m → Arr n) (B : Fin m → ℂ) (Y : T → Arr n)
    (par : ∀ M, fits A B M ↔ ∃ t, M = Y t) :
    feasible A B ↔ ∃ t, ∀ k, pol (Y t) (Y t) k = 0 := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨t,ht⟩ := (par _).mp h
    refine ⟨t,fun k => ?_⟩
    rw [← ht]
    simp only [pol,outer]
    ring
  · rintro ⟨t,h⟩
    have f := (par (Y t)).mpr ⟨t,rfl⟩
    obtain ⟨x,hx⟩ := recover _ f.1 h
    exact ⟨x,hx ▸ f⟩


lemma root (a b c : ℂ) (ha : a ≠ 0) : ∃ x, a*x^2+b*x+c = 0 := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_eq_mul_self (b^2 - 4*a*c)
  let x := (u-b)/(2*a)
  have eq : 2*a*x+b = u := by
    dsimp [x]
    field_simp
    ring
  refine ⟨x, ?_⟩
  apply mul_left_cancel₀ (show (4:ℂ)*a ≠ 0 by exact mul_ne_zero (by norm_num) ha)
  rw [mul_zero]
  rw [← eq] at hu
  linear_combination -hu

lemma search {I : Type} (a b c : I → ℂ) :
    (∃ t, ∀ i, a i * t^2 + b i * t + c i = 0) ↔ scan a b c := by
  classical
  constructor
  · rintro ⟨t,h⟩
    have lin (u v : I → ℂ) (e : ∀ i, u i * t + v i = 0) :
        (∀ i, u i = 0 ∧ v i = 0) ∨
        (∃ i, u i ≠ 0 ∧ ∀ j, a j * (-v i / u i)^2 + b j * (-v i / u i) + c j = 0) := by
      by_cases hz : ∀ i, u i = 0
      · exact Or.inl fun i => ⟨hz i,by simpa [hz] using e i⟩
      push Not at hz
      obtain ⟨i,hi⟩ := hz
      have v' : -v i / u i = t := by
        rw [div_eq_iff hi]
        linear_combination -(e i)
      exact Or.inr ⟨i,hi,by rw [v']; exact h⟩
    by_cases hz : ∀ i, a i = 0
    · exact Or.inl ⟨hz,lin b c fun i => by simpa [hz] using h i⟩
    push Not at hz
    obtain ⟨k,hk⟩ := hz
    right
    refine ⟨k,hk,lin _ _ ?_⟩
    intro i
    linear_combination a k * h i - a i * h k
  · rintro (⟨hz,hz'|⟨i,_,ht⟩⟩|⟨k,hk,h0|⟨i,_,ht⟩⟩)
    · exact ⟨0,fun i => by simp [(hz' i).2]⟩
    · exact ⟨_,ht⟩
    · obtain ⟨t,ht⟩ := root _ (b k) (c k) hk
      refine ⟨t,fun i => ?_⟩
      apply mul_left_cancel₀ hk
      rw [mul_zero]
      linear_combination a i * ht + t * (h0 i).1 + (h0 i).2
    · exact ⟨_,ht⟩
end Fibers
open Fibers

theorem OMA.solution : type_of% @OMA.S_mo_424684.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n m r A B U V Y h
    exact reduce A B Y h
  · intro n m A B U V h
    rw [reduce A B (pencil U V) h, ← search]
    apply exists_congr
    intro t
    apply forall_congr'
    intro k
    simp only [pol,pencil]
    ring_nf
  · intro n m a b c
    constructor
    · rintro ⟨v,hv,hc⟩
      refine ⟨1,v,one_mul _,fun i => ?_, by simpa using hc⟩
      rcases hv i with h|h <;> simp [h]
    · rintro ⟨h,x,hh,hx,hc⟩
      refine ⟨fun i => h*x i,fun i => ?_,hc⟩
      change h*x i = 0 ∨ h*x i = 1
      have e : x i * (x i - h) = 0 := by linear_combination hx i
      rcases mul_eq_zero.mp e with z|z
      · left; rw [z,mul_zero]
      · right; rw [sub_eq_zero.mp z,hh]


