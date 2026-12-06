import OMAStatements.S_mo_50572
import Mathlib

open OMA.S_mo_50572

/-- Vertices: 0 = start switch X, 1 = switch Y, 2 = trap Z (returns to X), 3 = target. -/
noncomputable def OMA.mo50572G : SwitchGraph (Fin 4) where
  edges := fun x => if x = 0 then {2, 1} else if x = 1 then {2, 3} else if x = 2 then {0} else {3}
  weights := fun x y =>
    if x = 0 then (if y = 2 ∨ y = 1 then 1 / 2 else 0)
    else if x = 1 then (if y = 2 ∨ y = 3 then 1 / 2 else 0)
    else if x = 2 then (if y = 0 then 1 else 0)
    else (if y = 3 then 1 else 0)
  switches := {0, 1}
  next := fun x b => if x = 0 then (if b then 1 else 2) else (if b then 3 else 2)
  target := 3
  weights_nonneg := by
    intro x y
    split_ifs <;> norm_num
  weights_zero := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp
  weights_sum := by
    intro x
    fin_cases x <;> simp [Fin.sum_univ_four] <;> norm_num
  target_edges := by simp
  target_not_switch := by decide
  switch_edges := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> refine ⟨by decide, ?_⟩ <;> decide

theorem OMA.mo50572gt : OMA.mo50572G.target = 3 := rfl
theorem OMA.mo50572gs : OMA.mo50572G.switches = {0, 1} := rfl
theorem OMA.mo50572gn (x : Fin 4) (b : Bool) : OMA.mo50572G.next x b =
    if x = 0 then (if b then 1 else 2) else (if b then 3 else 2) := rfl
theorem OMA.mo50572gw (x y : Fin 4) : OMA.mo50572G.weights x y =
    if x = 0 then (if y = 2 ∨ y = 1 then 1 / 2 else 0)
    else if x = 1 then (if y = 2 ∨ y = 3 then 1 / 2 else 0)
    else if x = 2 then (if y = 0 then 1 else 0)
    else (if y = 3 then 1 else 0) := rfl

theorem OMA.mo50572A (p : Policy (Fin 4)) (hp : (p 1 : ℝ) = 0) :
    ∀ n, hitWithin OMA.mo50572G p n 0 = 0 ∧ hitWithin OMA.mo50572G p n 1 = 0 ∧
      hitWithin OMA.mo50572G p n 2 = 0 := by
  intro n
  induction n with
  | zero => simp [hitWithin, OMA.mo50572gt]
  | succ n ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · simp [hitWithin, OMA.mo50572gt, OMA.mo50572gs, OMA.mo50572gn, OMA.mo50572gw, h1, h2]
    · simp [hitWithin, OMA.mo50572gt, OMA.mo50572gs, OMA.mo50572gn, OMA.mo50572gw, hp, h2]
    · simp [hitWithin, OMA.mo50572gt, OMA.mo50572gs, OMA.mo50572gn, OMA.mo50572gw, Fin.sum_univ_four, h0]

theorem OMA.mo50572B (p : Policy (Fin 4)) (hp : (p 0 : ℝ) = 0) :
    ∀ n, hitWithin OMA.mo50572G p n 0 = 0 ∧ hitWithin OMA.mo50572G p n 2 = 0 := by
  intro n
  induction n with
  | zero => simp [hitWithin, OMA.mo50572gt]
  | succ n ih =>
    obtain ⟨h0, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · simp [hitWithin, OMA.mo50572gt, OMA.mo50572gs, OMA.mo50572gn, OMA.mo50572gw, hp, h2]
    · simp [hitWithin, OMA.mo50572gt, OMA.mo50572gs, OMA.mo50572gn, OMA.mo50572gw, Fin.sum_univ_four, h0]

noncomputable def OMA.mo50572q : Policy (Fin 4) := fun _ => ⟨1, by norm_num, le_refl _⟩
noncomputable def OMA.mo50572p : Policy (Fin 4) := fun _ => ⟨0, le_refl _, by norm_num⟩

theorem OMA.mo50572C : ∀ n x, hitWithin OMA.mo50572G OMA.mo50572q n x ≤ 1 := by
  intro n
  induction n with
  | zero => intro x; simp only [hitWithin]; split_ifs <;> norm_num
  | succ n ih =>
    intro x
    fin_cases x <;> simp [hitWithin, OMA.mo50572gt, OMA.mo50572gs, OMA.mo50572gn, OMA.mo50572gw, OMA.mo50572q, Fin.sum_univ_four, ih]

theorem OMA.mo50572zero (p : Policy (Fin 4)) (h : ∀ n, hitWithin OMA.mo50572G p n 0 = 0) :
    reach OMA.mo50572G p 0 = 0 := by
  simp [reach, h]

theorem OMA.solution : type_of% @OMA.S_mo_50572.main := by
  refine ⟨Fin 4, inferInstance, inferInstance, OMA.mo50572G, 0, ?_, OMA.mo50572p, OMA.mo50572q,
    ?_, ?_⟩
  · have e01 : (1 : Fin 4) ∈ OMA.mo50572G.edges 0 := by decide
    have e02 : (2 : Fin 4) ∈ OMA.mo50572G.edges 0 := by decide
    have e13 : (3 : Fin 4) ∈ OMA.mo50572G.edges 1 := by decide
    have e20 : (0 : Fin 4) ∈ OMA.mo50572G.edges 2 := by decide
    have tgt : OMA.mo50572G.target = 3 := rfl
    have r13 : Relation.ReflTransGen (fun a b => b ∈ OMA.mo50572G.edges a) (1 : Fin 4) 3 :=
      Relation.ReflTransGen.single e13
    have r03 : Relation.ReflTransGen (fun a b => b ∈ OMA.mo50572G.edges a) (0 : Fin 4) 3 :=
      Relation.ReflTransGen.head e01 r13
    intro x
    rw [tgt]
    fin_cases x
    · exact ⟨Relation.ReflTransGen.refl, r03⟩
    · exact ⟨Relation.ReflTransGen.single e01, r13⟩
    · exact ⟨Relation.ReflTransGen.single e02, Relation.ReflTransGen.head e20 r03⟩
    · exact ⟨r03, Relation.ReflTransGen.refl⟩
  · intro x hx p' hp'
    have hs : OMA.mo50572G.switches = {0, 1} := rfl
    rw [hs] at hx hp'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    have hp0 : reach OMA.mo50572G OMA.mo50572p 0 = 0 :=
      OMA.mo50572zero _ (fun n => (OMA.mo50572A _ rfl n).1)
    rw [hp0]
    rcases hx with rfl | rfl
    · have : p' 1 = OMA.mo50572p 1 := hp' 1 (by simp) (by decide)
      rw [OMA.mo50572zero _ (fun n => (OMA.mo50572A p' (by rw [this]; rfl) n).1)]
    · have : p' 0 = OMA.mo50572p 0 := hp' 0 (by simp) (by decide)
      rw [OMA.mo50572zero _ (fun n => (OMA.mo50572B p' (by rw [this]; rfl) n).1)]
  · rw [OMA.mo50572zero _ (fun n => (OMA.mo50572A _ rfl n).1)]
    have hb : BddAbove (Set.range fun n => hitWithin OMA.mo50572G OMA.mo50572q n 0) :=
      ⟨1, by rintro _ ⟨n, rfl⟩; exact OMA.mo50572C n 0⟩
    have h2 : hitWithin OMA.mo50572G OMA.mo50572q 2 0 = 1 := by
      simp [hitWithin, OMA.mo50572gt, OMA.mo50572gs, OMA.mo50572gn, OMA.mo50572gw, OMA.mo50572q]
    have := le_ciSup hb 2
    unfold reach
    linarith
