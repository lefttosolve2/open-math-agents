import OMAStatements.S_mo_332441

/-!
# MathOverflow 332441: the answer is yes

For `n = 3`, `d = 3`, `k = 1` the line shifts and the plane shifts of the toroidal cube `[3]^3`
generate the same group (both are the alternating group on the 27 unit cubes).

* Every plane shift is the product of the three line shifts of its lines (`two_eq`).
* The commutator of two plane shifts whose planes meet in a line is a product of two line shifts;
  the commutator of two such commutators is a 3-cycle, and conjugating it by two plane shifts
  gives the line shift of a line through the origin (`base0`, `base1`, `base2`, checked on all 27
  unit cubes). Conjugating these by powers of plane shifts gives every line shift
  (`fam0`, `fam1`, `fam2`).
-/

open OMA.S_mo_332441

namespace OMA.P_mo_332441

abbrev Pt := Fin 3 → ZMod 3

theorem eq_of_coords {σ τ : Equiv.Perm Pt}
    (h : ∀ a b c : ZMod 3, σ ![a, b, c] = τ ![a, b, c]) : σ = τ := by
  ext x : 1
  have hx : x = ![x 0, x 1, x 2] := by
    funext i; fin_cases i <;> rfl
  rw [hx]; exact h _ _ _

theorem vec_eta (y : Pt) : y = ![y 0, y 1, y 2] := by
  funext i; fin_cases i <;> rfl

theorem shift_congr (S : Finset (Fin 3)) (i : Fin 3) (y y' : Pt)
    (h : ∀ j, j ∉ S → j ≠ i → y j = y' j) : shift S i y = shift S i y' := by
  have key : ∀ x, OnLayer S i y x ↔ OnLayer S i y' x := fun x =>
    forall_congr' fun j => imp_congr_right fun hj => imp_congr_right fun hji => by
      rw [h j hj hji]
  ext x : 1
  simp only [shift, Equiv.coe_fn_mk]
  by_cases hx : OnLayer S i y x
  · rw [if_pos hx, if_pos ((key x).1 hx)]
  · rw [if_neg hx, if_neg (fun h' => hx ((key x).2 h'))]

theorem mem2 (S : Finset (Fin 3)) (i : Fin 3) (y : Pt) (hi : i ∈ S) (hS : S.card = 2) :
    shift S i y ∈ G 3 3 2 := Subgroup.subset_closure ⟨S, i, hi, y, hS, rfl⟩

theorem mem1 (i : Fin 3) (y : Pt) : shift {i} i y ∈ G 3 3 1 :=
  Subgroup.subset_closure ⟨{i}, i, Finset.mem_singleton_self i, y, Finset.card_singleton i, rfl⟩

/-- A product of plane shifts lies in `G 3 3 2`. -/
theorem word_mem (l : List (Finset (Fin 3) × Fin 3 × Pt))
    (h : ∀ t ∈ l, t.2.1 ∈ t.1 ∧ t.1.card = 2) :
    (l.map fun t => shift t.1 t.2.1 t.2.2).prod ∈ G 3 3 2 := by
  apply Subgroup.list_prod_mem
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  exact mem2 _ _ _ (h t ht).1 (h t ht).2

/-- Words in plane shifts (a conjugate of a commutator of two commutators, written with
`g⁻¹ = g * g`) for the three line shifts through the origin. -/
def word0 : List (Finset (Fin 3) × Fin 3 × Pt) :=
  [({1, 2}, 1, ![2, 0, 0]),
    ({1, 2}, 1, ![2, 0, 0]),
    ({0, 2}, 0, ![0, 1, 0]),
    ({0, 2}, 0, ![0, 1, 0]),
    ({0, 1}, 0, ![0, 0, 0]),
    ({0, 2}, 2, ![0, 0, 0]),
    ({0, 1}, 0, ![0, 0, 0]),
    ({0, 1}, 0, ![0, 0, 0]),
    ({0, 2}, 2, ![0, 0, 0]),
    ({0, 2}, 2, ![0, 0, 0]),
    ({0, 1}, 1, ![0, 0, 0]),
    ({1, 2}, 2, ![0, 0, 0]),
    ({1, 2}, 2, ![0, 0, 0]),
    ({0, 1}, 1, ![0, 0, 0]),
    ({0, 1}, 1, ![0, 0, 0]),
    ({1, 2}, 2, ![0, 0, 0]),
    ({0, 2}, 2, ![0, 0, 0]),
    ({0, 1}, 0, ![0, 0, 0]),
    ({0, 2}, 2, ![0, 0, 0]),
    ({0, 2}, 2, ![0, 0, 0]),
    ({0, 1}, 0, ![0, 0, 0]),
    ({0, 1}, 0, ![0, 0, 0]),
    ({1, 2}, 2, ![0, 0, 0]),
    ({1, 2}, 2, ![0, 0, 0]),
    ({0, 1}, 1, ![0, 0, 0]),
    ({1, 2}, 2, ![0, 0, 0]),
    ({0, 1}, 1, ![0, 0, 0]),
    ({0, 1}, 1, ![0, 0, 0]),
    ({0, 2}, 0, ![0, 1, 0]),
    ({1, 2}, 1, ![2, 0, 0])]

def word1 : List (Finset (Fin 3) × Fin 3 × Pt) :=
  [({0, 2}, 0, ![0, 1, 0]),
    ({0, 2}, 0, ![0, 1, 0]),
    ({1, 2}, 1, ![1, 0, 0]),
    ({0, 1}, 0, ![0, 0, 0]),
    ({0, 2}, 2, ![0, 0, 0]),
    ({0, 1}, 0, ![0, 0, 0]),
    ({0, 1}, 0, ![0, 0, 0]),
    ({0, 2}, 2, ![0, 0, 0]),
    ({0, 2}, 2, ![0, 0, 0]),
    ({0, 1}, 1, ![0, 0, 2]),
    ({1, 2}, 2, ![0, 0, 0]),
    ({0, 1}, 1, ![0, 0, 2]),
    ({0, 1}, 1, ![0, 0, 2]),
    ({1, 2}, 2, ![0, 0, 0]),
    ({1, 2}, 2, ![0, 0, 0]),
    ({0, 2}, 2, ![0, 0, 0]),
    ({0, 1}, 0, ![0, 0, 0]),
    ({0, 2}, 2, ![0, 0, 0]),
    ({0, 2}, 2, ![0, 0, 0]),
    ({0, 1}, 0, ![0, 0, 0]),
    ({0, 1}, 0, ![0, 0, 0]),
    ({1, 2}, 2, ![0, 0, 0]),
    ({0, 1}, 1, ![0, 0, 2]),
    ({1, 2}, 2, ![0, 0, 0]),
    ({1, 2}, 2, ![0, 0, 0]),
    ({0, 1}, 1, ![0, 0, 2]),
    ({0, 1}, 1, ![0, 0, 2]),
    ({1, 2}, 1, ![1, 0, 0]),
    ({1, 2}, 1, ![1, 0, 0]),
    ({0, 2}, 0, ![0, 1, 0])]

def word2 : List (Finset (Fin 3) × Fin 3 × Pt) :=
  [({0, 1}, 1, ![0, 0, 1]),
    ({0, 2}, 2, ![0, 2, 0]),
    ({0, 1}, 0, ![0, 0, 0]),
    ({1, 2}, 1, ![0, 0, 0]),
    ({0, 1}, 0, ![0, 0, 0]),
    ({0, 1}, 0, ![0, 0, 0]),
    ({1, 2}, 1, ![0, 0, 0]),
    ({1, 2}, 1, ![0, 0, 0]),
    ({0, 2}, 0, ![0, 0, 0]),
    ({1, 2}, 2, ![2, 0, 0]),
    ({1, 2}, 2, ![2, 0, 0]),
    ({0, 2}, 0, ![0, 0, 0]),
    ({0, 2}, 0, ![0, 0, 0]),
    ({1, 2}, 2, ![2, 0, 0]),
    ({1, 2}, 1, ![0, 0, 0]),
    ({0, 1}, 0, ![0, 0, 0]),
    ({1, 2}, 1, ![0, 0, 0]),
    ({1, 2}, 1, ![0, 0, 0]),
    ({0, 1}, 0, ![0, 0, 0]),
    ({0, 1}, 0, ![0, 0, 0]),
    ({1, 2}, 2, ![2, 0, 0]),
    ({1, 2}, 2, ![2, 0, 0]),
    ({0, 2}, 0, ![0, 0, 0]),
    ({1, 2}, 2, ![2, 0, 0]),
    ({0, 2}, 0, ![0, 0, 0]),
    ({0, 2}, 0, ![0, 0, 0]),
    ({0, 2}, 2, ![0, 2, 0]),
    ({0, 2}, 2, ![0, 2, 0]),
    ({0, 1}, 1, ![0, 0, 1]),
    ({0, 1}, 1, ![0, 0, 1])]

theorem base0 : (shift {0} 0 ![0, 0, 0] : Equiv.Perm Pt) =
    (word0.map fun t => shift t.1 t.2.1 t.2.2).prod := by
  apply eq_of_coords
  decide +kernel

theorem base1 : (shift {1} 1 ![0, 0, 0] : Equiv.Perm Pt) =
    (word1.map fun t => shift t.1 t.2.1 t.2.2).prod := by
  apply eq_of_coords
  decide +kernel

theorem base2 : (shift {2} 2 ![0, 0, 0] : Equiv.Perm Pt) =
    (word2.map fun t => shift t.1 t.2.1 t.2.2).prod := by
  apply eq_of_coords
  decide +kernel

theorem mem_base0 : (shift {0} 0 ![0, 0, 0] : Equiv.Perm Pt) ∈ G 3 3 2 := by
  rw [base0]; exact word_mem _ (by decide +kernel)

theorem mem_base1 : (shift {1} 1 ![0, 0, 0] : Equiv.Perm Pt) ∈ G 3 3 2 := by
  rw [base1]; exact word_mem _ (by decide +kernel)

theorem mem_base2 : (shift {2} 2 ![0, 0, 0] : Equiv.Perm Pt) ∈ G 3 3 2 := by
  rw [base2]; exact word_mem _ (by decide +kernel)

/-- Conjugating the line shifts through the origin by powers of plane shifts gives every
line shift. -/
theorem fam0 : ∀ a b p q r : ZMod 3, (shift {0} 0 ![0, a, b] : Equiv.Perm Pt) ![p, q, r] =
    (((shift {0, 2} 2 ![0, a, 0]) ^ b.val * (shift {0, 1} 1 ![0, 0, 0]) ^ a.val *
      shift {0} 0 ![0, 0, 0] *
      ((shift {0, 2} 2 ![0, a, 0]) ^ b.val * (shift {0, 1} 1 ![0, 0, 0]) ^ a.val)⁻¹ :
        Equiv.Perm Pt)) ![p, q, r] := by
  decide +kernel

theorem fam1 : ∀ a b p q r : ZMod 3, (shift {1} 1 ![a, 0, b] : Equiv.Perm Pt) ![p, q, r] =
    (((shift {1, 2} 2 ![a, 0, 0]) ^ b.val * (shift {0, 1} 0 ![0, 0, 0]) ^ a.val *
      shift {1} 1 ![0, 0, 0] *
      ((shift {1, 2} 2 ![a, 0, 0]) ^ b.val * (shift {0, 1} 0 ![0, 0, 0]) ^ a.val)⁻¹ :
        Equiv.Perm Pt)) ![p, q, r] := by
  decide +kernel

theorem fam2 : ∀ a b p q r : ZMod 3, (shift {2} 2 ![a, b, 0] : Equiv.Perm Pt) ![p, q, r] =
    (((shift {1, 2} 1 ![a, 0, 0]) ^ b.val * (shift {0, 2} 0 ![0, 0, 0]) ^ a.val *
      shift {2} 2 ![0, 0, 0] *
      ((shift {1, 2} 1 ![a, 0, 0]) ^ b.val * (shift {0, 2} 0 ![0, 0, 0]) ^ a.val)⁻¹ :
        Equiv.Perm Pt)) ![p, q, r] := by
  decide +kernel

/-- A plane shift is the product of the three line shifts of its lines. -/
theorem two_eq : ∀ S : Finset (Fin 3), S.card = 2 → ∀ i ∈ S, ∀ y0 y1 y2 p q r : ZMod 3,
    (shift S i ![y0, y1, y2] : Equiv.Perm Pt) ![p, q, r] =
      (shift {i} i (fun l => if l ∈ S then 0 else ![y0, y1, y2] l) *
        shift {i} i (fun l => if l ∈ S then 1 else ![y0, y1, y2] l) *
        shift {i} i (fun l => if l ∈ S then 2 else ![y0, y1, y2] l)) ![p, q, r] := by
  decide +kernel

theorem one_mem2 (i : Fin 3) (y : Pt) : shift {i} i y ∈ G 3 3 2 := by
  fin_cases i
  · show shift {0} 0 y ∈ G 3 3 2
    have e1 : shift {0} 0 y = shift {0} 0 ![0, y 1, y 2] := by
      apply shift_congr
      intro j hj hji
      fin_cases j
      · exact absurd rfl hji
      · rfl
      · rfl
    rw [e1, eq_of_coords (fam0 (y 1) (y 2))]
    refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ mem_base0) (Subgroup.inv_mem _ ?_) <;>
      exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (mem2 _ _ _ (by decide) (by decide)) _)
        (Subgroup.pow_mem _ (mem2 _ _ _ (by decide) (by decide)) _)
  · show shift {1} 1 y ∈ G 3 3 2
    have e1 : shift {1} 1 y = shift {1} 1 ![y 0, 0, y 2] := by
      apply shift_congr
      intro j hj hji
      fin_cases j
      · rfl
      · exact absurd rfl hji
      · rfl
    rw [e1, eq_of_coords (fam1 (y 0) (y 2))]
    refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ mem_base1) (Subgroup.inv_mem _ ?_) <;>
      exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (mem2 _ _ _ (by decide) (by decide)) _)
        (Subgroup.pow_mem _ (mem2 _ _ _ (by decide) (by decide)) _)
  · show shift {2} 2 y ∈ G 3 3 2
    have e1 : shift {2} 2 y = shift {2} 2 ![y 0, y 1, 0] := by
      apply shift_congr
      intro j hj hji
      fin_cases j
      · rfl
      · rfl
      · exact absurd rfl hji
    rw [e1, eq_of_coords (fam2 (y 0) (y 1))]
    refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ mem_base2) (Subgroup.inv_mem _ ?_) <;>
      exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (mem2 _ _ _ (by decide) (by decide)) _)
        (Subgroup.pow_mem _ (mem2 _ _ _ (by decide) (by decide)) _)

theorem two_mem1 (S : Finset (Fin 3)) (hS : S.card = 2) (i : Fin 3) (hi : i ∈ S) (y : Pt) :
    shift S i y ∈ G 3 3 1 := by
  rw [vec_eta y, eq_of_coords (two_eq S hS i hi (y 0) (y 1) (y 2))]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (mem1 _ _) (mem1 _ _)) (mem1 _ _)

end OMA.P_mo_332441

open OMA.P_mo_332441 in
theorem OMA.solution : type_of% @OMA.S_mo_332441.main := by
  refine ⟨3, 3, 1, by norm_num, le_refl 1, by norm_num, ?_⟩
  show G 3 3 1 = G 3 3 2
  apply le_antisymm
  · refine (Subgroup.closure_le _).2 ?_
    rintro σ ⟨S, i, hi, y, hS, rfl⟩
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hS
    rw [Finset.mem_singleton] at hi
    subst hi
    exact one_mem2 i y
  · refine (Subgroup.closure_le _).2 ?_
    rintro σ ⟨S, i, hi, y, hS, rfl⟩
    exact two_mem1 S hS i hi y
