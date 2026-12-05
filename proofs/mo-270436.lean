import OMAStatements.S_mo_270436
import Mathlib
open OMA.S_mo_270436
namespace Aux270436
variable {G : Type} [Group G]
def C (w : ℕ → G) (n : ℕ) : Set (G → Bool) := {p | Good w n (fun i j => p ((w i)⁻¹ * w j))}
lemma closedC (w : ℕ → G) (n : ℕ) : IsClosed (C w n) := by
  let f : (G → Bool) → (Fin n → Fin n → Bool) := fun p i j => p ((w i)⁻¹ * w j)
  have hf : Continuous f := continuous_pi fun i => continuous_pi fun j => continuous_apply _
  exact (isClosed_discrete {r | Good w n r}).preimage hf
lemma monoC (w : ℕ → G) {n m : ℕ} (h : n ≤ m) : C w m ⊆ C w n := by
  intro p hp
  obtain ⟨a,b,c,d⟩ := hp
  let f (i : Fin n) : Fin m := i.castLE h
  exact ⟨fun i j => a (f i) (f j), fun i j => b (f i) (f j), fun i j k => c (f i) (f j) (f k), fun i j k l => d (f i) (f j) (f k) (f l)⟩
lemma nonemptyC (w : ℕ → G) (n : ℕ) (r) (hr : Good w n r) : (C w n).Nonempty := by
  classical
  let p (g : G) := decide (∃ i j : Fin n, (w i)⁻¹ * w j = g ∧ r i j = true)
  have e (i j : Fin n) : p ((w i)⁻¹ * w j) = r i j := by
    cases h : r i j with
    | true => simp [p, show ∃ k l : Fin n, (w k)⁻¹ * w l = (w i)⁻¹ * w j ∧ r k l = true from ⟨i,j,rfl,h⟩]
    | false => simp only [p, decide_eq_false_iff_not]; rintro ⟨k,l,he,ht⟩; rw [hr.2.2.2 k l i j he,h] at ht; contradiction
  exact ⟨p, by change Good w n _; simpa only [e] using hr⟩
end Aux270436
open Aux270436
theorem OMA.solution : type_of% @OMA.S_mo_270436.main := by
  intro G _ _ w hw
  classical
  constructor
  · intro hn
    by_contra! h
    have ne (n : ℕ) : (C w n).Nonempty := by
      have t := h n
      simp [rejects] at t
      obtain ⟨r,hr⟩ := t
      exact nonemptyC w n r hr
    obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (C w) (fun n => monoC w (Nat.le_succ n)) ne (closedC w 0).isCompact (closedC w)
    have H (n : ℕ) : p ∈ C w n := Set.mem_iInter.mp hp n
    let R (a b : G) := p (a⁻¹*b) = true
    have pair (a b : G) : ((R a b ∧ R b a) ↔ a = b) ∧ (R a b ∨ R b a) := by
      obtain ⟨i,rfl⟩ := hw a; obtain ⟨j,rfl⟩ := hw b
      let x : Fin (i+j+1) := ⟨i,by omega⟩
      let y : Fin (i+j+1) := ⟨j,by omega⟩
      exact ⟨(H _).1 x y,(H _).2.1 x y⟩
    have tr (a b c : G) : R a b → R b c → R a c := by
      obtain ⟨i,rfl⟩ := hw a; obtain ⟨j,rfl⟩ := hw b; obtain ⟨k,rfl⟩ := hw c
      exact (H (i+j+k+1)).2.2.1 ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨k,by omega⟩
    apply hn
    letI : LinearOrder G := { le := R, le_refl := fun a => ((pair a a).1.mpr rfl).1, le_trans := tr, le_antisymm := fun a b h k => (pair a b).1.mp ⟨h,k⟩, le_total := fun a b => (pair a b).2, toDecidableLE := Classical.decRel _ }
    exact ⟨inferInstance, fun a b c h => by change p ((a*b)⁻¹*(a*c)) = true; change p (b⁻¹*c) = true at h; simpa [mul_assoc] using h⟩
  · rintro ⟨n,hn⟩ ⟨o,ho⟩
    letI := o
    have eqv (a b : G) : a ≤ b ↔ 1 ≤ a⁻¹*b := by
      constructor
      · intro h; simpa using ho a⁻¹ a b h
      · intro h; simpa using ho a 1 (a⁻¹*b) h
    simp [rejects] at hn
    apply hn (fun i j => decide (w i ≤ w j))
    refine ⟨?_,?_,?_,?_⟩
    · intro i j; simp only [decide_eq_true_eq]; exact le_antisymm_iff.symm
    · simpa using fun i j : Fin n => le_total (w i) (w j)
    · simpa using fun i j k : Fin n => @le_trans _ _ (w i) (w j) (w k)
    · intro i j k l h
      simp only [eqv (w i) (w j),eqv (w k) (w l),h]
