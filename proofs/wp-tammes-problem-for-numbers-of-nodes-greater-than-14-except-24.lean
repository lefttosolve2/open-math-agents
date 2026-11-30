import OMAStatements.S_wp_tammes_problem_for_numbers_of_nodes_greater_than_14_except_24

open OMA.S_wp_tammes_problem_for_numbers_of_nodes_greater_than_14_except_24

namespace TammesWitness

noncomputable def q : ℝ := Real.sqrt 2 / 2

def sign (b : Bool) : ℝ := if b then 1 else -1

def axisPoint (i : Fin 3) (b : Bool) : Point :=
  (if i = 0 then sign b else 0,
   if i = 1 then sign b else 0,
   if i = 2 then sign b else 0)

noncomputable def edgePoint (i : Fin 3) (b c : Bool) : Point :=
  if i = 0 then (0, sign b * q, sign c * q)
  else if i = 1 then (sign b * q, 0, sign c * q)
  else (sign b * q, sign c * q, 0)

abbrev Index := (Fin 3 × Bool) ⊕ (Fin 3 × Bool × Bool)

noncomputable def witness : Index → Point
  | Sum.inl p => axisPoint p.1 p.2
  | Sum.inr p => edgePoint p.1 p.2.1 p.2.2

lemma q_pos : 0 < q := by
  unfold q
  exact div_pos ((Real.sqrt_pos).mpr (show (0:ℝ) < 2 by norm_num)) (show (0:ℝ) < 2 by norm_num)

lemma q_sq : q ^ 2 = 1 / 2 := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  unfold q
  nlinarith

lemma half_le_q : 1 / 2 ≤ q := by
  have hs : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (show (1:ℝ) ≤ 2 by norm_num)
  unfold q
  linarith

lemma q_mul_q : q * q = 1 / 2 := by
  calc q * q = q ^ 2 := by ring
    _ = 1 / 2 := q_sq

set_option maxHeartbeats 8000000 in
lemma witness_unit (x : Index) : dot (witness x) (witness x) = 1 := by
  have hsq := q_sq
  rcases x with (⟨i, u⟩ | ⟨i, u, v⟩)
  · fin_cases i <;> cases u <;>
      simp [witness, axisPoint, edgePoint, sign, dot, q_sq, q_mul_q]
    all_goals norm_num
  · fin_cases i <;> cases u <;> cases v <;>
      simp [witness, axisPoint, edgePoint, sign, dot, q_sq, q_mul_q]
    all_goals norm_num

set_option maxHeartbeats 8000000 in
lemma witness_injective : Function.Injective witness := by
  intro x y h
  have hq0 : q ≠ 0 := ne_of_gt q_pos
  have hq0r : 0 ≠ q := hq0.symm
  have h1 : (witness x).1 = (witness y).1 := congrArg Prod.fst h
  have h2 : (witness x).2.1 = (witness y).2.1 := congrArg (fun p : Point => p.2.1) h
  have h3 : (witness x).2.2 = (witness y).2.2 := congrArg (fun p : Point => p.2.2) h
  rcases x with (⟨i, u⟩ | ⟨i, u, v⟩) <;> rcases y with (⟨j, r⟩ | ⟨j, r, s⟩)
  · fin_cases i <;> fin_cases j <;> cases u <;> cases r <;>
      simp [witness, axisPoint, edgePoint, sign, hq0, hq0r, CharZero.eq_neg_self_iff, CharZero.neg_eq_self_iff] at h1 h2 h3 ⊢
  · fin_cases i <;> fin_cases j <;> cases u <;> cases r <;> cases s <;>
      simp [witness, axisPoint, edgePoint, sign, hq0, hq0r, CharZero.eq_neg_self_iff, CharZero.neg_eq_self_iff] at h1 h2 h3 ⊢
  · fin_cases i <;> fin_cases j <;> cases u <;> cases v <;> cases r <;>
      simp [witness, axisPoint, edgePoint, sign, hq0, hq0r, CharZero.eq_neg_self_iff, CharZero.neg_eq_self_iff] at h1 h2 h3 ⊢
  · fin_cases i <;> fin_cases j <;> cases u <;> cases v <;> cases r <;> cases s <;>
      simp [witness, axisPoint, edgePoint, sign, hq0, hq0r, CharZero.eq_neg_self_iff, CharZero.neg_eq_self_iff] at h1 h2 h3 ⊢

set_option maxHeartbeats 8000000 in
lemma witness_dot_le (x y : Index) (hxy : x ≠ y) :
    dot (witness x) (witness y) ≤ q := by
  have hsq := q_sq
  have hpos := q_pos
  have hhalf := half_le_q
  rcases x with (⟨i, u⟩ | ⟨i, u, v⟩) <;> rcases y with (⟨j, r⟩ | ⟨j, r, s⟩)
  · fin_cases i <;> fin_cases j <;> cases u <;> cases r <;>
      simp [witness, axisPoint, edgePoint, sign, dot, q_sq, q_mul_q] at hxy ⊢
    all_goals ring_nf
    all_goals try rw [q_sq]
    all_goals try rw [q_mul_q]
    all_goals linarith
  · fin_cases i <;> fin_cases j <;> cases u <;> cases r <;> cases s <;>
      simp [witness, axisPoint, edgePoint, sign, dot, q_sq, q_mul_q] at hxy ⊢
    all_goals ring_nf
    all_goals try rw [q_sq]
    all_goals try rw [q_mul_q]
    all_goals linarith
  · fin_cases i <;> fin_cases j <;> cases u <;> cases v <;> cases r <;>
      simp [witness, axisPoint, edgePoint, sign, dot, q_sq, q_mul_q] at hxy ⊢
    all_goals ring_nf
    all_goals try rw [q_sq]
    all_goals try rw [q_mul_q]
    all_goals linarith
  · fin_cases i <;> fin_cases j <;> cases u <;> cases v <;> cases r <;> cases s <;>
      simp [witness, axisPoint, edgePoint, sign, dot, q_sq, q_mul_q] at hxy ⊢
    all_goals ring_nf
    all_goals try rw [q_sq]
    all_goals try rw [q_mul_q]
    all_goals linarith

end TammesWitness

open TammesWitness

theorem OMA.solution : type_of% @OMA.S_wp_tammes_problem_for_numbers_of_nodes_greater_than_14_except_24.main := by
  classical
  refine ⟨Finset.univ.image witness, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective Finset.univ witness_injective, Finset.card_univ]
    change Fintype.card ((Fin 3 × Bool) ⊕ (Fin 3 × Bool × Bool)) = 18
    simp
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨x, -, rfl⟩
    exact witness_unit x
  · intro a ha b hb hab
    rcases Finset.mem_image.mp ha with ⟨x, -, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, -, rfl⟩
    have hxy : x ≠ y := by
      intro h
      exact hab (congrArg witness h)
    have hd := witness_dot_le x y hxy
    have hux := witness_unit x
    have huy := witness_unit y
    have hchord : chordSq (witness x) (witness y) =
        2 - 2 * dot (witness x) (witness y) := by
      have hexpand : chordSq (witness x) (witness y) =
          dot (witness x) (witness x) + dot (witness y) (witness y) -
            2 * dot (witness x) (witness y) := by
        unfold chordSq dot
        ring
      rw [hexpand, hux, huy]
      ring
    have h2q : 2 * q = Real.sqrt 2 := by
      change 2 * (Real.sqrt 2 / 2) = Real.sqrt 2
      ring
    rw [hchord]
    linarith

