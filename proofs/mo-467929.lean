import OMAStatements.S_mo_467929

/-! Proof of the edge-mask decomposition for Joseph Zambrano, MO467929.
The independent choices in each mask fibre count relabellings, not distinct output graphs.
Formalization: @AndrewG179. -/
namespace OMA.S_mo_467929
open Finset
/-- The local filter exactly detects an admissible incidence column. -/
theorem mask_sum {n : ℕ} (u : Finset (Vertex n)) :
    ∑ t : {s : Finset (Vertex n) // allowed n s}, (∏ i : Vertex n, if (i ∈ t.val ↔ i ∈ u) then (1:ℕ) else 0) = if allowed n u then 1 else 0 := by
  classical
  have h (t : {s : Finset (Vertex n) // allowed n s}) : (∏ i : Vertex n, if (i ∈ t.val ↔ i ∈ u) then (1:ℕ) else 0) = if t.val = u then 1 else 0 := by
    by_cases h : t.val = u
    · simp [h]
    · obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ t.val ↔ i ∈ u) := by simpa only [not_forall] using mt Finset.ext h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)]
      simp [h]
  simp_rw [h]
  by_cases hu : allowed n u
  · let a : {s : Finset (Vertex n) // allowed n s} := ⟨u,hu⟩
    have he (x : {s : Finset (Vertex n) // allowed n s}) : x.val = u ↔ x = a := by simp [a,Subtype.ext_iff]
    simp [he,hu]
  · have he (x : {s : Finset (Vertex n) // allowed n s}) : x.val ≠ u := fun h => hu (h ▸ x.property)
    simp [he,hu]

private theorem allprod {I : Type*} [Fintype I] (P : I → Prop) [DecidablePred P] [Decidable (∀ i,P i)] :
    (∏ i, if P i then (1:ℕ) else 0) = if ∀ i,P i then 1 else 0 := by
  classical
  by_cases h : ∀ i, P i
  · simp [h]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)]
    simp [h]

private theorem core {n} (A : Vertex n → Vertex n → Vertex n → Bool) :
    countCoherent A = ∑ t : EdgePos n → Mask n, ∏ i : Vertex n, matchCard A i t := by
  classical
  let f (e : EdgePos n) (m : Mask n) (i : Vertex n) (p : Lab n) : ℕ := if (i ∈ m.val ↔ entry A i p e = true) then 1 else 0
  have hc (u : Vertex n → Lab n) (e : EdgePos n) : (∑ m : Mask n, ∏ i, f e m i (u i)) = if allowed n (column A u e) then 1 else 0 := by
    simpa only [f, column, Finset.mem_filter, Finset.mem_univ, true_and] using mask_sum (column A u e)
  have hm (t : EdgePos n → Mask n) (i : Vertex n) : (∑ p : Lab n, ∏ e, f e (t e) i p) = matchCard A i t := by
    simp only [f, allprod, matchCard, Finset.card_filter]
  calc
    countCoherent A = ∑ u : Vertex n → Lab n, ∏ e : EdgePos n, ∑ m : Mask n, ∏ i, f e m i (u i) := by
      simp only [hc, allprod, countCoherent, Finset.card_filter]
    _ = ∑ t : EdgePos n → Mask n, ∏ i : Vertex n, ∑ p : Lab n, ∏ e, f e (t e) i p := by
      simp_rw [Fintype.prod_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.prod_comm]
    _ = _ := by simp_rw [hm]


private theorem match_fibre {n} (A : Vertex n → Vertex n → Vertex n → Bool) (i : Vertex n) (t : EdgePos n → Mask n) : automs A i ∣ matchCard A i t := by
  classical
  let P (p : Lab n) := ∀ e : EdgePos n, (i ∈ (t e).val ↔ entry A i p e = true)
  change automs A i ∣ (univ.filter P).card
  by_cases h : ∃ p, P p
  · obtain ⟨p,hp⟩ := h
    have hq (q : Lab n) (hq : P q) (x y : Vertex n) : A i (q x) (q y) = A i (p x) (p y) := by
      have ha := hp (x,y)
      have hb := hq (x,y)
      simp only [entry] at ha hb
      grind
    apply dvd_of_eq
    unfold automs
    symm
    apply Finset.card_bij' (fun q _ => p.symm.trans q) (fun g _ => p.trans g)
    · intro q hq' 
      have hq' := (Finset.mem_filter.mp hq').2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply]
      intro x y
      simpa using hq q hq' (p.symm x) (p.symm y)
    · intro g hg
      have hg := (Finset.mem_filter.mp hg).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro e
      simpa [entry, hg] using hp e
    · intro q hq; ext x; simp
    · intro g hg; ext x; simp
  · have he : univ.filter P = ∅ := by ext x; simp [not_exists.mp h x]
    rw [he]; simp

theorem checked_dvd {n} (A : Vertex n → Vertex n → Vertex n → Bool) : (∏ i, automs A i) ∣ countCoherent A := by
  classical
  rw [core]
  apply Finset.dvd_sum
  intro t _
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => match_fibre A i t)
private theorem fiber_ext {n} {A : Vertex n → Vertex n → Vertex n → Bool} (x y : Fiberwise A) (ht : x.1 = y.1) (hu : ∀ i, (x.2 i).val = (y.2 i).val) : x = y := by
  rcases x with ⟨tx,vx⟩
  rcases y with ⟨ty,vy⟩
  dsimp only at ht
  subst ty
  have hh : vx = vy := funext (fun i => Subtype.ext (hu i))
  cases hh
  rfl

private def splitCoherent {n} (A : Vertex n → Vertex n → Vertex n → Bool) : Coherent A ≃ Fiberwise A where
  toFun u := ⟨fun e => ⟨column A u.val e, u.property e⟩, fun i => ⟨u.val i, fun e => by simp [column]⟩⟩
  invFun v := ⟨fun i => (v.2 i).val, fun e => by
    have he : column A (fun i => (v.2 i).val) e = (v.1 e).val := by
      ext i; simpa [column] using ((v.2 i).property e).symm
    rw [he]; exact (v.1 e).property⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨t,v⟩
    dsimp
    have h (e : EdgePos n) : column A (fun i => (v i).val) e = (t e).val := by
      ext i; simpa [column] using ((v i).property e).symm
    apply fiber_ext
    · funext e; exact Subtype.ext (h e)
    · intro i; rfl

end OMA.S_mo_467929

open OMA.S_mo_467929 in
theorem OMA.solution : type_of% @OMA.S_mo_467929.main := by
  intro n _ A
  exact ⟨⟨splitCoherent A⟩, core A, checked_dvd A⟩
