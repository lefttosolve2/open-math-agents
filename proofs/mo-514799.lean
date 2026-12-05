import OMAStatements.S_mo_514799

namespace D8Dice
open OMA.S_mo_514799

lemma lower_mono (k : ℕ) : ∀ (a b : List ℕ) (p q : ℕ) (x y : ℤ),
    x ≤ y → lower y k a b p q → lower x k a b p q := by
  induction k with
  | zero =>
    intro a b p q x y hxy h
    exact hxy.trans h
  | succ k ih =>
    intro a b p q x y hxy h i hi
    obtain ⟨j,hj,hb⟩ := h i hi
    exact ⟨j,hj,ih (i::a) (j::b) (p-i) (q-j) x y hxy hb⟩

lemma upper_mono (k : ℕ) : ∀ (a b : List ℕ) (p q : ℕ) (x y : ℤ),
    x ≤ y → upper x k a b p q → upper y k a b p q := by
  induction k with
  | zero =>
    intro a b p q x y hxy h
    exact h.trans hxy
  | succ k ih =>
    intro a b p q x y hxy h
    obtain ⟨i,hi,hb⟩ := h
    refine ⟨i,hi,?_⟩
    intro j hj
    exact ih (i::a) (j::b) (p-i) (q-j) x y hxy (hb j hj)

lemma bounds (k : ℕ) : ∀ (a b : List ℕ) (p q : ℕ),
    lower (numerator k a b p q) k a b p q ∧ upper (numerator k a b p q) k a b p q := by
  induction k with
  | zero => intro a b p q;exact ⟨le_rfl,le_rfl⟩
  | succ k ih =>
    intro a b p q
    constructor
    · intro i hi
      obtain ⟨j,hj,hmax⟩ := Finset.exists_mem_eq_sup' (choices_nonempty k q)
        (fun j => numerator k (i::a) (j::b) (p-i) (q-j))
      have hv : numerator (k+1) a b p q ≤ numerator k (i::a) (j::b) (p-i) (q-j) := by
        calc
          numerator (k+1) a b p q ≤ (choices k q).sup' (choices_nonempty k q)
              (fun j => numerator k (i::a) (j::b) (p-i) (q-j)) := Finset.inf'_le _ hi
          _ = _ := hmax
      exact ⟨j,hj,lower_mono k _ _ _ _ _ _ hv (ih (i::a) (j::b) (p-i) (q-j)).1⟩
    · obtain ⟨i,hi,hmin⟩ := Finset.exists_mem_eq_inf' (choices_nonempty k p)
        (fun i => (choices k q).sup' (choices_nonempty k q)
          (fun j => numerator k (i::a) (j::b) (p-i) (q-j)))
      refine ⟨i,hi,?_⟩
      intro j hj
      have hv : numerator k (i::a) (j::b) (p-i) (q-j) ≤ numerator (k+1) a b p q := by
        calc
          numerator k (i::a) (j::b) (p-i) (q-j) ≤
              (choices k q).sup' (choices_nonempty k q)
                (fun j => numerator k (i::a) (j::b) (p-i) (q-j)) := Finset.le_sup' (fun j => numerator k (i::a) (j::b) (p-i) (q-j)) hj
          _ = _ := hmin.symm
      exact upper_mono k _ _ _ _ _ _ hv (ih (i::a) (j::b) (p-i) (q-j)).2

end D8Dice

namespace D8Dice
open OMA.S_mo_514799

set_option maxRecDepth 2048 in
lemma node_0_0 : numerator 3 [0] [0] 9 9=(0 : ℤ) := by decide +kernel

set_option maxRecDepth 2048 in
lemma node_0_1 : numerator 3 [0] [1] 9 8=(0 : ℤ) := by decide +kernel

set_option maxRecDepth 2048 in
lemma node_0_2 : numerator 3 [0] [2] 9 7=(0 : ℤ) := by decide +kernel

set_option maxRecDepth 2048 in
lemma node_0_3 : numerator 3 [0] [3] 9 6=(0 : ℤ) := by decide +kernel

set_option maxRecDepth 2048 in
lemma node_0_4 : numerator 3 [0] [4] 9 5=(1 : ℤ) := by decide +kernel

set_option maxRecDepth 2048 in
lemma node_0_5 : numerator 3 [0] [5] 9 4=(0 : ℤ) := by decide +kernel

set_option maxRecDepth 2048 in
lemma node_0_6 : numerator 3 [0] [6] 9 3=(-1 : ℤ) := by decide +kernel

set_option maxRecDepth 2048 in
lemma node_0_7 : numerator 3 [0] [7] 9 2=(-3 : ℤ) := by decide +kernel

set_option maxRecDepth 2048 in
lemma node_0_8 : numerator 3 [0] [8] 9 1=(-4 : ℤ) := by decide +kernel

set_option maxRecDepth 2048 in
lemma node_0_9 : numerator 3 [0] [9] 9 0=(-5 : ℤ) := by decide +kernel

set_option maxRecDepth 2048 in
lemma node_1_4 : numerator 3 [1] [4] 8 5=(1 : ℤ) := by decide +kernel

set_option maxRecDepth 2048 in
lemma node_2_4 : numerator 3 [2] [4] 7 5=(1 : ℤ) := by decide +kernel

set_option maxRecDepth 2048 in
lemma node_3_4 : numerator 3 [3] [4] 6 5=(1 : ℤ) := by decide +kernel

set_option maxRecDepth 2048 in
lemma node_4_4 : numerator 3 [4] [4] 5 5=(1 : ℤ) := by decide +kernel

set_option maxRecDepth 2048 in
lemma node_5_4 : numerator 3 [5] [4] 4 5=(1 : ℤ) := by decide +kernel

set_option maxRecDepth 2048 in
lemma node_6_4 : numerator 3 [6] [4] 3 5=(3 : ℤ) := by decide +kernel

set_option maxRecDepth 2048 in
lemma node_7_4 : numerator 3 [7] [4] 2 5=(4 : ℤ) := by decide +kernel

set_option maxRecDepth 2048 in
lemma node_8_4 : numerator 3 [8] [4] 1 5=(7 : ℤ) := by decide +kernel

set_option maxRecDepth 2048 in
lemma node_9_4 : numerator 3 [9] [4] 0 5=(8 : ℤ) := by decide +kernel

end D8Dice

namespace D8Dice
open OMA.S_mo_514799

lemma lower_le_upper (k : ℕ) : ∀ (a b : List ℕ) (p q : ℕ) (x y : ℤ),
    lower x k a b p q → upper y k a b p q → x ≤ y := by
  induction k with
  | zero => intro a b p q x y hx hy;exact hx.trans hy
  | succ k ih =>
    intro a b p q x y hx hy
    obtain ⟨i,hi,hy'⟩ := hy
    obtain ⟨j,hj,hx'⟩ := hx i hi
    exact ih (i::a) (j::b) (p-i) (q-j) x y hx' (hy' j hj)

lemma first_response (i : ℕ) (hi : i ∈ choices 3 9) :
    1 ≤ numerator 3 [i] [4] (9-i) 5 := by
  have hi' : i < 10 := by simpa [choices] using hi
  interval_cases i
  · rw [node_0_4]
  · rw [node_1_4]
  · rw [node_2_4]
  · rw [node_3_4]
  · rw [node_4_4]
  · rw [node_5_4]
  · rw [node_6_4]
    norm_num
  · rw [node_7_4]
    norm_num
  · rw [node_8_4]
    norm_num
  · rw [node_9_4]
    norm_num

lemma first_move (j : ℕ) (hj : j ∈ choices 3 9) :
    numerator 3 [0] [j] 9 (9-j) ≤ 1 := by
  have hj' : j < 10 := by simpa [choices] using hj
  interval_cases j
  · rw [node_0_0]
    norm_num
  · rw [node_0_1]
    norm_num
  · rw [node_0_2]
    norm_num
  · rw [node_0_3]
    norm_num
  · rw [node_0_4]
  · rw [node_0_5]
    norm_num
  · rw [node_0_6]
    norm_num
  · rw [node_0_7]
    norm_num
  · rw [node_0_8]
    norm_num
  · rw [node_0_9]
    norm_num

lemma guarantee_lower : lower 1 4 [] [] 9 9 := by
  intro i hi
  refine ⟨4,by norm_num [choices],?_⟩
  exact lower_mono 3 [i] [4] (9-i) 5 1 (numerator 3 [i] [4] (9-i) 5)
    (first_response i hi) (bounds 3 [i] [4] (9-i) 5).1

lemma guarantee_upper : upper 1 4 [] [] 9 9 := by
  refine ⟨0,by norm_num [choices],?_⟩
  intro j hj
  exact upper_mono 3 [0] [j] 9 (9-j) (numerator 3 [0] [j] 9 (9-j)) 1
    (first_move j hj) (bounds 3 [0] [j] 9 (9-j)).2

lemma value : numerator 4 [] [] 9 9=1 := by
  have hb := bounds 4 [] [] 9 9
  exact le_antisymm
    (lower_le_upper 4 [] [] 9 9 (numerator 4 [] [] 9 9) 1 hb.1 guarantee_upper)
    (lower_le_upper 4 [] [] 9 9 1 (numerator 4 [] [] 9 9) guarantee_lower hb.2)

lemma whole : (∀ n m : ℕ, 2 ≤ n → 2 ≤ m →
    lower (numerator n [] [] m m) n [] [] m m ∧
    upper (numerator n [] [] m m) n [] [] m m) ∧ numerator 4 [] [] 9 9=1 :=
  ⟨fun n m _ _ => bounds n [] [] m m,value⟩

end D8Dice

theorem OMA.solution : type_of% @OMA.S_mo_514799.main := D8Dice.whole
