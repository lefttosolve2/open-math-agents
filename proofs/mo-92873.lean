import OMAStatements.S_mo_92873

open OMA.S_mo_92873
theorem OMA.solution : type_of% @OMA.S_mo_92873.main := by
  classical
  constructor
  · intro n m anchor u v k B
    constructor
    · rintro ⟨x,hx,hedge,hcost⟩
      let j := fun e => Nat.find (k.covers (x (v e) - x (u e)))
      refine ⟨j,hcost,fun i => x i,by simp [hx],?_⟩
      intro e
      constructor
      · dsimp only
        exact_mod_cast (show x (u e) + 1 ≤ x (v e) by have := hedge e; omega)
      · intro r hr
        have h := Nat.find_spec (k.covers (x (v e) - x (u e)))
        change (((x (v e) - x (u e) : ℤ) : ℝ) : WithTop ℝ) < k.cutoff (j e) at h
        rw [hr, WithTop.coe_lt_coe] at h
        have hi := Int.lt_ceil.mpr h
        dsimp only
        exact_mod_cast (show x (v e) ≤ x (u e) + (⌈r⌉ - 1) by omega)
    · rintro ⟨j,hB,y,hy,he⟩
      refine ⟨fun i => ⌊y i⌋,by simp [hy],?_,?_⟩
      · intro e
        have h := Int.floor_le_floor (he e).1
        rw [Int.floor_add_one] at h
        dsimp only
        omega
      · refine (Finset.sum_le_sum fun e _ => ?_).trans hB
        change Nat.find (k.covers (⌊y (v e)⌋ - ⌊y (u e)⌋)) + 1 ≤ j e + 1
        apply Nat.add_le_add_right
        apply Nat.find_min'
        cases h : k.cutoff (j e) using WithTop.recTopCoe with
        | top => exact WithTop.coe_lt_top _
        | coe r =>
          rw [WithTop.coe_lt_coe, ← Int.lt_ceil]
          have hh := Int.floor_le_floor ((he e).2 r h)
          rw [Int.floor_add_intCast] at hh
          omega
  · let x : Fin 7 → ℝ := fun i => if i.val ≤ 1 then 1 else if i.val = 2 then 5/2 else if i.val ≤ 4 then 4 else 11/2
    refine ⟨x,by norm_num [x],?_,by norm_num [x,Fin.val_natCast],?_,?_⟩
    · norm_num [exampleGaps,x,Fin.val_natCast]
    · intro hi
      obtain ⟨z,h⟩ := hi 2
      norm_num [x] at h
      have hlo : (2 : ℤ) < z := by exact_mod_cast (show (2 : ℝ) < z by linarith)
      have hhi : z < (3 : ℤ) := by exact_mod_cast (show (z : ℝ) < 3 by linarith)
      omega
    · intro y _ _
      have hlen (l : List ℝ) : l.length ≤ (l.map (fun g => if g < 10 then 1 else 2)).sum := by
        induction l with
        | nil => simp
        | cons a l ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          split_ifs <;> omega
      refine le_trans ?_ (hlen (exampleGaps y))
      norm_num [exampleGaps,x,Fin.val_natCast]
