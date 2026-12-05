import OMAStatements.S_mo_133561
import Mathlib

open OMA.S_mo_133561
open scoped BigOperators

private def weight (u v : Fin 3 × Fin 3) : ℝ :=
  if u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2) then 1 else 0

private def strip (u v : Bool × Fin 3) : ℝ :=
  if u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2) then 1 else 0

private lemma strip_energy (x : Bool × Fin 3 → ℝ) :
    energy strip x =
    (x (false,0)-x (false,1))^2 + (x (false,0)-x (false,2))^2 +
    (x (false,1)-x (false,2))^2 + (x (true,0)-x (true,1))^2 +
    (x (true,0)-x (true,2))^2 + (x (true,1)-x (true,2))^2 +
    (x (false,0)-x (true,0))^2 + (x (false,1)-x (true,1))^2 +
    (x (false,2)-x (true,2))^2 := by
  simp [energy, Fintype.sum_prod_type, Fin.sum_univ_succ, strip]
  ring

private noncomputable def spread (f : Fin 3 → ℝ) : ℝ :=
  (f 0 - f 1)^2 + (f 0 - f 2)^2 + (f 1 - f 2)^2

private lemma spread_nonneg (f : Fin 3 → ℝ) : 0 ≤ spread f := by
  unfold spread; positivity

private lemma spread_zero {f : Fin 3 → ℝ} (h : spread f = 0) : f 0 = f 1 ∧ f 0 = f 2 := by
  unfold spread at h
  have h' := (add_eq_zero_iff_of_nonneg (by positivity) (sq_nonneg (f 1 - f 2))).mp h
  have h'' := (add_eq_zero_iff_of_nonneg (sq_nonneg (f 0 - f 1)) (sq_nonneg (f 0 - f 2))).mp h'.1
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h''.1), sub_eq_zero.mp (sq_eq_zero_iff.mp h''.2)⟩

private lemma strip_bound (x : Bool × Fin 3 → ℝ) (hx : feasible x) :
    energy strip x = 2 + (spread (fun i => x (false,i)) + spread (fun i => x (true,i)) +
      spread (fun i => x (false,i) - x (true,i)))/3 := by
  obtain ⟨hs, hn⟩ := hx
  simp [Fintype.sum_prod_type, Fin.sum_univ_succ] at hs hn
  have hs2 := congrArg (fun t : ℝ => t^2) hs
  rw [strip_energy]
  unfold spread
  linear_combination 2 * hn - hs2 / 3

private lemma strip_good (ε : ℝ) (hε : 0 ≤ ε) :
    ∃ z : Bool × Fin 3 → ℝ, feasible z ∧ energy strip z > 0 ∧
      (∀ x, feasible x → energy strip z ≤ energy strip x) ∧
      (∀ x, feasible x → energy strip x = energy strip z → x = z ∨ x = -z) ∧
      ∃ a b : ℝ, (∑ u, (z u - (if u.1 then b else a))^2) ≤ ε := by
  let c : ℝ := Real.sqrt (1/6)
  have hc : c^2 = 1/6 := Real.sq_sqrt (by norm_num)
  let z : Bool × Fin 3 → ℝ := fun u => if u.1 then -c else c
  have hz : feasible z := by
    constructor <;> simp [z, Fintype.sum_prod_type, Fin.sum_univ_succ] <;> nlinarith
  have he : energy strip z = 2 := by rw [strip_energy]; simp [z]; nlinarith
  refine ⟨z, hz, by linarith, ?_, ?_, c, -c, by simpa [z] using hε⟩
  · intro x hx
    rw [he, strip_bound x hx]
    have h₁ := spread_nonneg (fun i => x (false,i))
    have h₂ := spread_nonneg (fun i => x (true,i))
    have h₃ := spread_nonneg (fun i => x (false,i) - x (true,i))
    linarith
  · intro x hx h
    rw [he, strip_bound x hx] at h
    have h₁ := spread_nonneg (fun i => x (false,i))
    have h₂ := spread_nonneg (fun i => x (true,i))
    have h₃ := spread_nonneg (fun i => x (false,i) - x (true,i))
    obtain ⟨h01, h02⟩ := spread_zero (show spread (fun i => x (false,i)) = 0 by linarith)
    obtain ⟨h11, h12⟩ := spread_zero (show spread (fun i => x (true,i)) = 0 by linarith)
    obtain ⟨hs, hn⟩ := hx
    simp [Fintype.sum_prod_type, Fin.sum_univ_succ, ← h01, ← h02, ← h11, ← h12] at hs hn
    have ht : x (true,0) = -x (false,0) := by linarith
    rw [ht] at hn
    have hf : x (false,0) = c ∨ x (false,0) = -c := by
      apply eq_or_eq_neg_of_sq_eq_sq
      nlinarith
    rcases hf with hf | hf
    · left; funext ⟨b,i⟩; cases b <;> fin_cases i <;> simp [z, ← h01, ← h02, ← h11, ← h12, ht, hf]
    · right; funext ⟨b,i⟩; cases b <;> fin_cases i <;> simp [z, ← h01, ← h02, ← h11, ← h12, ht, hf]

private lemma good (ε : ℝ) (hε : 0 ≤ ε) (e : Fin 3 × Fin 3 ≃ Fin 3 × Fin 3)
    (h : ∀ i j, i ≠ j → ∀ u v, weight (pairVertex e i j u) (pairVertex e i j v) = strip u v) :
    pairwiseGood ε weight e := by
  intro i j hij
  simpa only [h i j hij] using strip_good ε hε

private lemma point_agree {V : Type} [Fintype V] {k m : ℕ} (e : Fin k × Fin m ≃ V)
    (R : V → V → Bool) (h : errors e R = 0) (u v : V) :
    R u v = decide ((e.symm u).1 = (e.symm v).1) := by
  by_contra hn
  have hb : 1 ≤ errors e R := by
    unfold errors
    let f (p : V × V) : ℕ := if R p.1 p.2 = decide ((e.symm p.1).1 = (e.symm p.2).1) then 0 else 1
    have hf : f (u,v) ≤ ∑ p, f p := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (u,v))
    simpa [f, hn] using hf
  omega

 theorem OMA.solution : type_of% @OMA.S_mo_133561.main := by
  intro ε hε H
  have hw (u v) : 0 ≤ weight u v ∧ weight u v = weight v u := by
    constructor
    · unfold weight; split <;> norm_num
    · simp only [weight, ne_comm (a := u), eq_comm (a := u.1), eq_comm (a := u.2)]
  have h₁ : pairwiseGood ε weight (Equiv.refl (Fin 3 × Fin 3)) := by
    apply good ε hε
    rintro i j h ⟨a,r⟩ ⟨b,s⟩
    cases a <;> cases b <;> simp [weight, strip, pairVertex, h, Ne.symm h]
  have h₂ : pairwiseGood ε weight (Equiv.prodComm (Fin 3) (Fin 3)) := by
    apply good ε hε
    rintro i j h ⟨a,r⟩ ⟨b,s⟩
    cases a <;> cases b <;> simp [weight, strip, pairVertex, h, Ne.symm h]
  obtain ⟨recover, hr⟩ := H (Fin 3 × Fin 3) 3 3
  have ha := hr weight _ hw h₁
  have hb := hr weight _ hw h₂
  norm_num [Fintype.card_prod] at ha hb
  have ha' := point_agree _ _ (show errors (Equiv.refl (Fin 3 × Fin 3)) (recover (lap weight)) = 0 by omega) (0,0) (0,1)
  have hb' := point_agree _ _ (show errors (Equiv.prodComm (Fin 3) (Fin 3)) (recover (lap weight)) = 0 by omega) (0,0) (0,1)
  change recover (lap weight) (0,0) (0,1) = true at ha'
  change recover (lap weight) (0,0) (0,1) = false at hb'
  exact Bool.noConfusion (ha'.symm.trans hb')
