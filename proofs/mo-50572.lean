import OMAStatements.S_mo_50572

namespace OMA.X_mo_50572

open OMA.S_mo_50572

def edges (x : Fin 3) : Finset (Fin 3) :=
  if x = 0 then {0, 1} else if x = 1 then {0, 2} else {2}

def next (x : Fin 3) (b : Bool) : Fin 3 :=
  if b then (if x = 0 then 1 else 2) else 0

noncomputable def weight (x y : Fin 3) : ℝ :=
  if y ∈ edges x then (if x = 2 then 1 else 1 / 2) else 0

@[simp] lemma zero_ne_one : (0 : Fin 3) ≠ 1 := by decide

@[simp] lemma one_ne_zero : (1 : Fin 3) ≠ 0 := by decide

@[simp] lemma zero_ne_two : (0 : Fin 3) ≠ 2 := by decide

@[simp] lemma two_ne_zero : (2 : Fin 3) ≠ 0 := by decide

@[simp] lemma one_ne_two : (1 : Fin 3) ≠ 2 := by decide

@[simp] lemma two_ne_one : (2 : Fin 3) ≠ 1 := by decide

noncomputable def graph : SwitchGraph (Fin 3) where
  edges := edges
  weights := weight
  switches := {0, 1}
  next := next
  target := 2
  weights_nonneg := by
    intro x y
    unfold weight
    split_ifs <;> norm_num
  weights_zero := by
    intro x y hy
    simp [weight, hy]
  weights_sum := by
    intro x
    have hx : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    rcases hx with rfl | rfl | rfl <;> norm_num [weight, edges, Fin.sum_univ_three]
  target_edges := by decide
  target_not_switch := by decide
  switch_edges := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · decide
    · rw [Finset.mem_singleton] at hx
      subst x
      decide

@[simp] lemma graph_target : graph.target = 2 := rfl

@[simp] lemma graph_switches : graph.switches = {0, 1} := rfl

@[simp] lemma graph_next (x : Fin 3) (b : Bool) : graph.next x b = next x b := rfl

def allFalse : Policy (Fin 3) := fun _ => ⟨0, by norm_num⟩

def allTrue : Policy (Fin 3) := fun _ => ⟨1, by norm_num⟩

lemma zero_at_start (p : Policy (Fin 3)) (hp : (p 0 : ℝ) = 0) (n : ℕ) :
    hitWithin graph p n 0 = 0 := by
  induction n with
  | zero => norm_num [hitWithin]
  | succ n ih => norm_num [hitWithin, next, hp, ih]

lemma zero_at_switches (p : Policy (Fin 3)) (hp : (p 1 : ℝ) = 0) (n : ℕ) :
    hitWithin graph p n 0 = 0 ∧ hitWithin graph p n 1 = 0 := by
  induction n with
  | zero => norm_num [hitWithin]
  | succ n ih => norm_num [hitWithin, next, hp, ih.1, ih.2]

lemma target (p : Policy (Fin 3)) (n : ℕ) : hitWithin graph p n 2 = 1 := by
  cases n <;> simp [hitWithin]

lemma open_path (n : ℕ) : hitWithin graph allTrue (n + 2) 0 = 1 := by
  simp [hitWithin, next, allTrue, target]

lemma open_path_bound (n : ℕ) : hitWithin graph allTrue n 0 ≤ 1 := by
  rcases n with _ | _ | n
  · norm_num [hitWithin]
  · norm_num [hitWithin, next, allTrue]
  · exact (open_path n).le

lemma connected (x : Fin 3) :
    Relation.ReflTransGen (fun a b => b ∈ graph.edges a) 0 x ∧
      Relation.ReflTransGen (fun a b => b ∈ graph.edges a) x graph.target := by
  have h01 : Relation.ReflTransGen (fun a b => b ∈ graph.edges a) 0 1 :=
    Relation.ReflTransGen.single (by decide)
  have h12 : Relation.ReflTransGen (fun a b => b ∈ graph.edges a) 1 2 :=
    Relation.ReflTransGen.single (by decide)
  fin_cases x
  · exact ⟨.refl, h01.trans h12⟩
  · exact ⟨h01, h12⟩
  · exact ⟨h01.trans h12, .refl⟩

end OMA.X_mo_50572

open OMA.S_mo_50572 OMA.X_mo_50572

theorem OMA.solution : type_of% @OMA.S_mo_50572.main := by
  have hbase : reach graph allFalse 0 = 0 := by
    simp [reach, zero_at_start allFalse rfl]
  refine ⟨Fin 3, inferInstance, inferInstance, graph, 0, connected, allFalse, allTrue, ?_, ?_⟩
  · intro x _ p hp
    have hzero (n : ℕ) : hitWithin graph p n 0 = 0 := by
      by_cases hx₀ : x = 0
      · subst x
        have h := hp 1 (by decide) (by decide)
        exact (zero_at_switches p (congrArg Subtype.val h) n).1
      · have h := hp 0 (by decide) (Ne.symm hx₀)
        exact zero_at_start p (congrArg Subtype.val h) n
    rw [hbase]
    simp [reach, hzero]
  · rw [hbase]
    have hbd : BddAbove (Set.range (fun n => hitWithin graph allTrue n 0)) :=
      ⟨1, by rintro _ ⟨n, rfl⟩; exact open_path_bound n⟩
    have hq : (1 : ℝ) ≤ reach graph allTrue 0 := by
      simpa only [reach, show hitWithin graph allTrue 2 0 = 1 from open_path 0]
        using le_ciSup hbd 2
    exact (by norm_num : (0 : ℝ) < 1).trans_le hq
