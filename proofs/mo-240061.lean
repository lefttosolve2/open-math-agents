import OMAStatements.S_mo_240061

namespace OMA.P_mo_240061

open OMA.S_mo_240061

section MasseyInvariance

variable {k : Type} [Field k]

private lemma koszulSign_nil : koszulSign k [] = 1 := by
  simp [koszulSign]

private lemma koszulSign_cons (d : ℤ) (ds : List ℤ) :
    koszulSign k (d :: ds) = (-1 : k) ^ ((d - 1).natAbs % 2) * koszulSign k ds := by
  simp [koszulSign, pow_add]

private lemma koszulSign_single_even {d : ℤ} (h : (d - 1).natAbs % 2 = 0) :
    koszulSign k [d] = 1 := by
  simp [koszulSign, h]

private lemma koszulSign_single_odd {d : ℤ} (h : (d - 1).natAbs % 2 = 1) :
    koszulSign k [d] = -1 := by
  simp [koszulSign, h]

private lemma evalList_one {V W : Type} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
    (f : (n : ℕ) → MultilinearMap k (fun _ : Fin n => V) W) (a : V) :
    evalList f [a] = f 1 ![a] := by
  dsimp [evalList]
  congr 1
  funext i
  fin_cases i
  rfl

private lemma evalList_two {V W : Type} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
    (f : (n : ℕ) → MultilinearMap k (fun _ : Fin n => V) W) (a b : V) :
    evalList f [a, b] = f 2 ![a, b] := by
  dsimp [evalList]
  congr 1
  funext i
  fin_cases i <;> rfl

private lemma evalList_three {V W : Type} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
    (f : (n : ℕ) → MultilinearMap k (fun _ : Fin n => V) W) (a b c : V) :
    evalList f [a, b, c] = f 3 ![a, b, c] := by
  dsimp [evalList]
  congr 1
  funext i
  fin_cases i <;> rfl

private lemma evalList_one_hom {A B : GradedAInfData k} (g : AInfHomData k A B) (a : A.V) :
    letI := A.addCommGroup; letI := A.module
    letI := B.addCommGroup; letI := B.module
    evalList g [a] = g 1 ![a] := by
  let := A.addCommGroup; let := A.module
  let := B.addCommGroup; let := B.module
  dsimp [evalList]; congr 1; funext i; fin_cases i; rfl

private lemma evalList_two_hom {A B : GradedAInfData k} (g : AInfHomData k A B) (a b : A.V) :
    letI := A.addCommGroup; letI := A.module
    letI := B.addCommGroup; letI := B.module
    evalList g [a, b] = g 2 ![a, b] := by
  let := A.addCommGroup; let := A.module
  let := B.addCommGroup; let := B.module
  dsimp [evalList]; congr 1; funext i; fin_cases i <;> rfl

private lemma evalList_three_hom {A B : GradedAInfData k} (g : AInfHomData k A B)
    (a b c : A.V) :
    letI := A.addCommGroup; letI := A.module
    letI := B.addCommGroup; letI := B.module
    evalList g [a, b, c] = g 3 ![a, b, c] := by
  let := A.addCommGroup; let := A.module
  let := B.addCommGroup; let := B.module
  dsimp [evalList]; congr 1; funext i; fin_cases i <;> rfl

private lemma fun_const_eq_vec1 {V : Type} (a : V) : (fun _ : Fin 1 => a) = ![a] := by
  funext i
  fin_cases i
  rfl

private lemma b1_const {A : GradedAInfData k} (a : A.V) :
    letI := A.addCommGroup; letI := A.module
    A.b 1 (fun _ => a) = A.b 1 ![a] := by
  let := A.addCommGroup; let := A.module
  exact congrArg (A.b 1) (fun_const_eq_vec1 a)

private lemma g1_const {A B : GradedAInfData k} (g : AInfHomData k A B) (a : A.V) :
    letI := A.addCommGroup; letI := A.module
    letI := B.addCommGroup; letI := B.module
    g 1 (fun _ => a) = g 1 ![a] := by
  let := A.addCommGroup; let := A.module
  let := B.addCommGroup; let := B.module
  exact congrArg (g 1) (fun_const_eq_vec1 a)

private lemma stasheffAlg_one {A : GradedAInfData k} (hA : IsAInfAlg A)
    {d : ℤ} {a : A.V} (ha : a ∈ A.gr d) :
    letI := A.addCommGroup; letI := A.module
    A.b 1 ![A.b 1 ![a]] = 0 := by
  let := A.addCommGroup; let := A.module
  have h := hA.2.2.2 1 (by omega) ![d] ![a] (by intro i; fin_cases i; exact ha)
  simpa [stasheffAlgSum, List.ofFn_succ, List.ofFn_zero, koszulSign, evalList_one] using h

private lemma stasheffAlg_two {A : GradedAInfData k} (hA : IsAInfAlg A)
    {da db : ℤ} {a b : A.V} (ha : a ∈ A.gr da) (hb : b ∈ A.gr db) :
    letI := A.addCommGroup; letI := A.module
    A.b 2 ![A.b 1 ![a], b] + A.b 1 ![A.b 2 ![a, b]] +
      koszulSign k [da] • A.b 2 ![a, A.b 1 ![b]] = 0 := by
  let := A.addCommGroup; let := A.module
  have h := hA.2.2.2 2 (by omega) ![da, db] ![a, b]
    (by intro i; fin_cases i <;> assumption)
  simpa [stasheffAlgSum, List.ofFn_succ, List.ofFn_zero, List.range_succ,
    koszulSign_nil, evalList_one, evalList_two, add_assoc] using h

private lemma stasheffAlg_three {A : GradedAInfData k} (hA : IsAInfAlg A)
    {da db dc : ℤ} {a b c : A.V}
    (ha : a ∈ A.gr da) (hb : b ∈ A.gr db) (hc : c ∈ A.gr dc) :
    letI := A.addCommGroup; letI := A.module
    A.b 3 ![A.b 1 ![a], b, c] + A.b 2 ![A.b 2 ![a, b], c] + A.b 1 ![A.b 3 ![a, b, c]] +
      (koszulSign k [da] • A.b 3 ![a, A.b 1 ![b], c] +
        koszulSign k [da] • A.b 2 ![a, A.b 2 ![b, c]]) +
      koszulSign k [da, db] • A.b 3 ![a, b, A.b 1 ![c]] = 0 := by
  let := A.addCommGroup; let := A.module
  have h := hA.2.2.2 3 (by omega) ![da, db, dc] ![a, b, c]
    (by intro i; fin_cases i <;> assumption)
  simpa [stasheffAlgSum, List.ofFn_succ, List.ofFn_zero, List.range_succ,
    koszulSign_nil, evalList_one, evalList_two, evalList_three, add_assoc] using h

private lemma stasheffHom_one {A B : GradedAInfData k} {g : AInfHomData k A B}
    (hg : IsAInfHom g) {d : ℤ} {a : A.V} (ha : a ∈ A.gr d) :
    letI := A.addCommGroup; letI := A.module
    letI := B.addCommGroup; letI := B.module
    g 1 ![A.b 1 ![a]] = B.b 1 ![g 1 ![a]] := by
  let := A.addCommGroup; let := A.module
  let := B.addCommGroup; let := B.module
  have h := hg.2.2 1 (by omega) ![d] ![a] (by intro i; fin_cases i; exact ha)
  simpa [stasheffHomLHS, stasheffHomRHS, compositionsAux, splitBy,
    List.ofFn_succ, List.ofFn_zero, koszulSign, evalList_one, evalList_one_hom] using h

private lemma stasheffHom_two {A B : GradedAInfData k} {g : AInfHomData k A B}
    (hg : IsAInfHom g) {da db : ℤ} {a b : A.V} (ha : a ∈ A.gr da) (hb : b ∈ A.gr db) :
    letI := A.addCommGroup; letI := A.module
    letI := B.addCommGroup; letI := B.module
    g 2 ![A.b 1 ![a], b] + g 1 ![A.b 2 ![a, b]] +
      koszulSign k [da] • g 2 ![a, A.b 1 ![b]] =
      B.b 2 ![g 1 ![a], g 1 ![b]] + B.b 1 ![g 2 ![a, b]] := by
  let := A.addCommGroup; let := A.module
  let := B.addCommGroup; let := B.module
  have h := hg.2.2 2 (by omega) ![da, db] ![a, b]
    (by intro i; fin_cases i <;> assumption)
  simpa [stasheffHomLHS, stasheffHomRHS, compositionsAux, splitBy, List.range_succ,
    List.ofFn_succ, List.ofFn_zero, koszulSign_nil, evalList_one, evalList_two,
    evalList_one_hom, evalList_two_hom, add_assoc] using h

private lemma stasheffHom_three {A B : GradedAInfData k} {g : AInfHomData k A B}
    (hg : IsAInfHom g) {da db dc : ℤ} {a b c : A.V}
    (ha : a ∈ A.gr da) (hb : b ∈ A.gr db) (hc : c ∈ A.gr dc) :
    letI := A.addCommGroup; letI := A.module
    letI := B.addCommGroup; letI := B.module
    g 3 ![A.b 1 ![a], b, c] + g 2 ![A.b 2 ![a, b], c] + g 1 ![A.b 3 ![a, b, c]] +
      (koszulSign k [da] • g 3 ![a, A.b 1 ![b], c] +
        koszulSign k [da] • g 2 ![a, A.b 2 ![b, c]]) +
      koszulSign k [da, db] • g 3 ![a, b, A.b 1 ![c]] =
      B.b 3 ![g 1 ![a], g 1 ![b], g 1 ![c]] + B.b 2 ![g 1 ![a], g 2 ![b, c]] +
        B.b 2 ![g 2 ![a, b], g 1 ![c]] + B.b 1 ![g 3 ![a, b, c]] := by
  let := A.addCommGroup; let := A.module
  let := B.addCommGroup; let := B.module
  have h := hg.2.2 3 (by omega) ![da, db, dc] ![a, b, c]
    (by intro i; fin_cases i <;> assumption)
  simpa [stasheffHomLHS, stasheffHomRHS, compositionsAux, splitBy, List.range_succ,
    List.ofFn_succ, List.ofFn_zero, koszulSign_nil, evalList_one, evalList_two,
    evalList_three, evalList_one_hom, evalList_two_hom, evalList_three_hom, add_assoc] using h

private lemma b1_zero {A : GradedAInfData k} :
    letI := A.addCommGroup; letI := A.module
    A.b 1 ![0] = 0 := by
  let := A.addCommGroup; let := A.module
  simpa using (A.b 1).map_coord_zero (0 : Fin 1) (m := ![0]) rfl

private lemma b2_zero_left {A : GradedAInfData k} (y : A.V) :
    letI := A.addCommGroup; letI := A.module
    A.b 2 ![0, y] = 0 := by
  let := A.addCommGroup; let := A.module
  simpa using (A.b 2).map_coord_zero (0 : Fin 2) (m := ![0, y]) rfl

private lemma b2_zero_right {A : GradedAInfData k} (x : A.V) :
    letI := A.addCommGroup; letI := A.module
    A.b 2 ![x, 0] = 0 := by
  let := A.addCommGroup; let := A.module
  simpa using (A.b 2).map_coord_zero (1 : Fin 2) (m := ![x, 0]) rfl

private lemma b2_add_left {A : GradedAInfData k} (x₁ x₂ y : A.V) :
    letI := A.addCommGroup; letI := A.module
    A.b 2 ![x₁ + x₂, y] = A.b 2 ![x₁, y] + A.b 2 ![x₂, y] := by
  let := A.addCommGroup; let := A.module
  have h := (A.b 2).map_update_add ![0, y] 0 x₁ x₂
  have hu : ∀ z : A.V, Function.update ![0, y] 0 z = ![z, y] := fun z => by
    funext i; fin_cases i <;> rfl
  simpa [hu] using h

private lemma b2_add_right {A : GradedAInfData k} (x y₁ y₂ : A.V) :
    letI := A.addCommGroup; letI := A.module
    A.b 2 ![x, y₁ + y₂] = A.b 2 ![x, y₁] + A.b 2 ![x, y₂] := by
  let := A.addCommGroup; let := A.module
  have h := (A.b 2).map_update_add ![x, 0] 1 y₁ y₂
  have hu : ∀ z : A.V, Function.update ![x, 0] 1 z = ![x, z] := fun z => by
    funext i; fin_cases i <;> rfl
  simpa [hu] using h

private lemma b2_sub_left {A : GradedAInfData k} (x₁ x₂ y : A.V) :
    letI := A.addCommGroup; letI := A.module
    A.b 2 ![x₁ - x₂, y] = A.b 2 ![x₁, y] - A.b 2 ![x₂, y] := by
  let := A.addCommGroup; let := A.module
  have h := b2_add_left (A := A) (x₁ - x₂) x₂ y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma b2_sub_right {A : GradedAInfData k} (x y₁ y₂ : A.V) :
    letI := A.addCommGroup; letI := A.module
    A.b 2 ![x, y₁ - y₂] = A.b 2 ![x, y₁] - A.b 2 ![x, y₂] := by
  let := A.addCommGroup; let := A.module
  have h := b2_add_right (A := A) x (y₁ - y₂) y₂
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma b1_add {A : GradedAInfData k} (x y : A.V) :
    letI := A.addCommGroup; letI := A.module
    A.b 1 ![x + y] = A.b 1 ![x] + A.b 1 ![y] := by
  let := A.addCommGroup; let := A.module
  have h := (A.b 1).map_update_add ![0] 0 x y
  have hu : ∀ z : A.V, Function.update ![0] 0 z = ![z] := fun z => by
    funext i; fin_cases i; rfl
  simpa [hu] using h

private lemma b1_sub {A : GradedAInfData k} (x y : A.V) :
    letI := A.addCommGroup; letI := A.module
    A.b 1 ![x - y] = A.b 1 ![x] - A.b 1 ![y] := by
  let := A.addCommGroup; let := A.module
  have h := b1_add (A := A) (x - y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma b1_neg {A : GradedAInfData k} (x : A.V) :
    letI := A.addCommGroup; letI := A.module
    A.b 1 ![-x] = -A.b 1 ![x] := by
  let := A.addCommGroup; let := A.module
  have h := b1_sub (A := A) 0 x
  rw [zero_sub, b1_zero, zero_sub] at h
  exact h

private lemma b3_add_0 {A : GradedAInfData k} (a₁ a₂ b c : A.V) :
    letI := A.addCommGroup; letI := A.module
    A.b 3 ![a₁ + a₂, b, c] = A.b 3 ![a₁, b, c] + A.b 3 ![a₂, b, c] := by
  let := A.addCommGroup; let := A.module
  have h := (A.b 3).map_update_add ![0, b, c] 0 a₁ a₂
  have hu : ∀ z : A.V, Function.update ![0, b, c] 0 z = ![z, b, c] := fun z => by
    funext i; fin_cases i <;> rfl
  simpa [hu] using h

private lemma b3_add_1 {A : GradedAInfData k} (a b₁ b₂ c : A.V) :
    letI := A.addCommGroup; letI := A.module
    A.b 3 ![a, b₁ + b₂, c] = A.b 3 ![a, b₁, c] + A.b 3 ![a, b₂, c] := by
  let := A.addCommGroup; let := A.module
  have h := (A.b 3).map_update_add ![a, 0, c] 1 b₁ b₂
  have hu : ∀ z : A.V, Function.update ![a, 0, c] 1 z = ![a, z, c] := fun z => by
    funext i; fin_cases i <;> rfl
  simpa [hu] using h

private lemma b3_add_2 {A : GradedAInfData k} (a b c₁ c₂ : A.V) :
    letI := A.addCommGroup; letI := A.module
    A.b 3 ![a, b, c₁ + c₂] = A.b 3 ![a, b, c₁] + A.b 3 ![a, b, c₂] := by
  let := A.addCommGroup; let := A.module
  have h := (A.b 3).map_update_add ![a, b, 0] 2 c₁ c₂
  have hu : ∀ z : A.V, Function.update ![a, b, 0] 2 z = ![a, b, z] := fun z => by
    funext i; fin_cases i <;> rfl
  simpa [hu] using h

private lemma g1_add {A B : GradedAInfData k} (g : AInfHomData k A B) (x y : A.V) :
    letI := A.addCommGroup; letI := A.module
    letI := B.addCommGroup; letI := B.module
    g 1 ![x + y] = g 1 ![x] + g 1 ![y] := by
  let := A.addCommGroup; let := A.module
  let := B.addCommGroup; let := B.module
  have h := (g 1).map_update_add ![0] 0 x y
  have hu : ∀ z : A.V, Function.update ![0] 0 z = ![z] := fun z => by
    funext i; fin_cases i; rfl
  simpa [hu] using h

private lemma g1_sub {A B : GradedAInfData k} (g : AInfHomData k A B) (x y : A.V) :
    letI := A.addCommGroup; letI := A.module
    letI := B.addCommGroup; letI := B.module
    g 1 ![x - y] = g 1 ![x] - g 1 ![y] := by
  let := A.addCommGroup; let := A.module
  let := B.addCommGroup; let := B.module
  have h := g1_add g (x - y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma g2_zero_left {A B : GradedAInfData k} (g : AInfHomData k A B) (y : A.V) :
    letI := A.addCommGroup; letI := A.module
    letI := B.addCommGroup; letI := B.module
    g 2 ![0, y] = 0 := by
  let := A.addCommGroup; let := A.module
  let := B.addCommGroup; let := B.module
  simpa using (g 2).map_coord_zero (0 : Fin 2) (m := ![0, y]) rfl

private lemma g2_zero_right {A B : GradedAInfData k} (g : AInfHomData k A B) (x : A.V) :
    letI := A.addCommGroup; letI := A.module
    letI := B.addCommGroup; letI := B.module
    g 2 ![x, 0] = 0 := by
  let := A.addCommGroup; let := A.module
  let := B.addCommGroup; let := B.module
  simpa using (g 2).map_coord_zero (1 : Fin 2) (m := ![x, 0]) rfl

private lemma g3_zero_0 {A B : GradedAInfData k} (g : AInfHomData k A B) (b c : A.V) :
    letI := A.addCommGroup; letI := A.module
    letI := B.addCommGroup; letI := B.module
    g 3 ![0, b, c] = 0 := by
  let := A.addCommGroup; let := A.module
  let := B.addCommGroup; let := B.module
  simpa using (g 3).map_coord_zero (0 : Fin 3) (m := ![0, b, c]) rfl

private lemma g3_zero_1 {A B : GradedAInfData k} (g : AInfHomData k A B) (a c : A.V) :
    letI := A.addCommGroup; letI := A.module
    letI := B.addCommGroup; letI := B.module
    g 3 ![a, 0, c] = 0 := by
  let := A.addCommGroup; let := A.module
  let := B.addCommGroup; let := B.module
  simpa using (g 3).map_coord_zero (1 : Fin 3) (m := ![a, 0, c]) rfl

private lemma g3_zero_2 {A B : GradedAInfData k} (g : AInfHomData k A B) (a b : A.V) :
    letI := A.addCommGroup; letI := A.module
    letI := B.addCommGroup; letI := B.module
    g 3 ![a, b, 0] = 0 := by
  let := A.addCommGroup; let := A.module
  let := B.addCommGroup; let := B.module
  simpa using (g 3).map_coord_zero (2 : Fin 3) (m := ![a, b, 0]) rfl

private lemma b3_zero_0 {A : GradedAInfData k} (b c : A.V) :
    letI := A.addCommGroup; letI := A.module
    A.b 3 ![0, b, c] = 0 := by
  let := A.addCommGroup; let := A.module
  simpa using (A.b 3).map_coord_zero (0 : Fin 3) (m := ![0, b, c]) rfl

private lemma b3_zero_1 {A : GradedAInfData k} (a c : A.V) :
    letI := A.addCommGroup; letI := A.module
    A.b 3 ![a, 0, c] = 0 := by
  let := A.addCommGroup; let := A.module
  simpa using (A.b 3).map_coord_zero (1 : Fin 3) (m := ![a, 0, c]) rfl

private lemma b3_zero_2 {A : GradedAInfData k} (a b : A.V) :
    letI := A.addCommGroup; letI := A.module
    A.b 3 ![a, b, 0] = 0 := by
  let := A.addCommGroup; let := A.module
  simpa using (A.b 3).map_coord_zero (2 : Fin 3) (m := ![a, b, 0]) rfl

private lemma b_deg_1 {A : GradedAInfData k} (hA : IsAInfAlg A) {d : ℤ} {x : A.V}
    (hx : x ∈ A.gr d) :
    letI := A.addCommGroup; letI := A.module
    A.b 1 ![x] ∈ A.gr (d + 1) := by
  let := A.addCommGroup; let := A.module
  have h := hA.2.2.1 1 (by omega) ![d] ![x] (by intro i; fin_cases i; exact hx)
  convert h using 2
  simp
  omega

private lemma b_deg_2 {A : GradedAInfData k} (hA : IsAInfAlg A) {da db : ℤ} {a b : A.V}
    (ha : a ∈ A.gr da) (hb : b ∈ A.gr db) :
    letI := A.addCommGroup; letI := A.module
    A.b 2 ![a, b] ∈ A.gr (da + db) := by
  let := A.addCommGroup; let := A.module
  have h := hA.2.2.1 2 (by omega) ![da, db] ![a, b]
    (by intro i; fin_cases i <;> assumption)
  simpa [Fin.sum_univ_two] using h

private lemma b_deg_3 {A : GradedAInfData k} (hA : IsAInfAlg A) {da db dc : ℤ} {a b c : A.V}
    (ha : a ∈ A.gr da) (hb : b ∈ A.gr db) (hc : c ∈ A.gr dc) :
    letI := A.addCommGroup; letI := A.module
    A.b 3 ![a, b, c] ∈ A.gr (da + db + dc - 1) := by
  let := A.addCommGroup; let := A.module
  have h := hA.2.2.1 3 (by omega) ![da, db, dc] ![a, b, c]
    (by intro i; fin_cases i <;> assumption)
  convert h using 2
  simp [Fin.sum_univ_three]
  omega

private lemma g_deg_1 {A B : GradedAInfData k} {g : AInfHomData k A B} (hg : IsAInfHom g)
    {d : ℤ} {x : A.V} (hx : x ∈ A.gr d) :
    letI := A.addCommGroup; letI := A.module
    letI := B.addCommGroup; letI := B.module
    g 1 ![x] ∈ B.gr d := by
  let := A.addCommGroup; let := A.module
  let := B.addCommGroup; let := B.module
  have h := hg.2.1 1 (by omega) ![d] ![x] (by intro i; fin_cases i; exact hx)
  simpa [Fin.sum_univ_one] using h

private lemma g_deg_2 {A B : GradedAInfData k} {g : AInfHomData k A B} (hg : IsAInfHom g)
    {da db : ℤ} {a b : A.V} (ha : a ∈ A.gr da) (hb : b ∈ A.gr db) :
    letI := A.addCommGroup; letI := A.module
    letI := B.addCommGroup; letI := B.module
    g 2 ![a, b] ∈ B.gr (da + db - 1) := by
  let := A.addCommGroup; let := A.module
  let := B.addCommGroup; let := B.module
  have h := hg.2.1 2 (by omega) ![da, db] ![a, b]
    (by intro i; fin_cases i <;> assumption)
  convert h using 2
  simp [Fin.sum_univ_two]
  omega

private lemma g_deg_3 {A B : GradedAInfData k} {g : AInfHomData k A B} (hg : IsAInfHom g)
    {da db dc : ℤ} {a b c : A.V} (ha : a ∈ A.gr da) (hb : b ∈ A.gr db) (hc : c ∈ A.gr dc) :
    letI := A.addCommGroup; letI := A.module
    letI := B.addCommGroup; letI := B.module
    g 3 ![a, b, c] ∈ B.gr (da + db + dc - 2) := by
  let := A.addCommGroup; let := A.module
  let := B.addCommGroup; let := B.module
  have h := hg.2.1 3 (by omega) ![da, db, dc] ![a, b, c]
    (by intro i; fin_cases i <;> assumption)
  convert h using 2
  simp [Fin.sum_univ_three]
  omega

/-- Triple Massey vanishing predicate for degrees `(3, 1, 0)`. -/
def MasseyVanishesTriple (A : GradedAInfData k) (z y x : A.V) : Prop :=
  let := A.addCommGroup; let := A.module
  ∃ u ∈ A.gr 3, ∃ v ∈ A.gr 0,
    A.b 1 ![u] = A.b 2 ![z, y] ∧
    A.b 1 ![v] = A.b 2 ![y, x] ∧
    IsCoboundary A 3 (A.b 3 ![z, y, x] - A.b 2 ![u, x] - A.b 2 ![z, v])

def MasseyVanishes (A : GradedAInfData k) : Prop :=
  let := A.addCommGroup; let := A.module
  ∀ z y x : A.V,
    IsCocycle A 3 z → IsCocycle A 1 y → IsCocycle A 0 x →
    (∃ u ∈ A.gr 3, A.b 1 ![u] = A.b 2 ![z, y]) →
    (∃ v ∈ A.gr 0, A.b 1 ![v] = A.b 2 ![y, x]) →
    MasseyVanishesTriple A z y x

private lemma masseyVanishes_of_strictlyFormal {F : GradedAInfData k}
    (hF : IsStrictlyFormal F) : MasseyVanishes F := by
  let := F.addCommGroup; let := F.module
  intro z y x hz hy hx hu hv
  rcases hu with ⟨u, _, hu⟩
  rcases hv with ⟨v, _, hv⟩
  refine ⟨0, (F.gr 3).zero_mem, 0, (F.gr 0).zero_mem, ?_, ?_, ?_⟩
  · rw [← hu, hF.1]; rfl
  · rw [← hv, hF.1]; rfl
  · have h3 : F.b 3 ![z, y, x] = 0 := by rw [hF.2 3 (by omega)]; rfl
    rw [h3, b2_zero_left, b2_zero_right, sub_zero, sub_zero]
    exact ⟨(F.gr 3).zero_mem, 0, (F.gr (3 - 1)).zero_mem, by rw [hF.1]; rfl⟩

private lemma massey_cocycle {A : GradedAInfData k} (hA : IsAInfAlg A)
    {z y x u v : A.V}
    (hz : IsCocycle A 3 z) (hy : IsCocycle A 1 y) (hx : IsCocycle A 0 x)
    (hu_mem : u ∈ A.gr 3) (hv_mem : v ∈ A.gr 0)
    (hu : A.b 1 ![u] = A.b 2 ![z, y]) (hv : A.b 1 ![v] = A.b 2 ![y, x]) :
    letI := A.addCommGroup; letI := A.module
    IsCocycle A 3 (A.b 3 ![z, y, x] - A.b 2 ![u, x] - A.b 2 ![z, v]) := by
  let := A.addCommGroup; let := A.module
  have hz1 : A.b 1 ![z] = 0 := by simpa [fun_const_eq_vec1] using hz.2
  have hy1 : A.b 1 ![y] = 0 := by simpa [fun_const_eq_vec1] using hy.2
  have hx1 : A.b 1 ![x] = 0 := by simpa [fun_const_eq_vec1] using hx.2
  have hmem : A.b 3 ![z, y, x] - A.b 2 ![u, x] - A.b 2 ![z, v] ∈ A.gr 3 := by
    have h1 := b_deg_3 hA hz.1 hy.1 hx.1
    have h2 := b_deg_2 hA hu_mem hx.1
    have h3 := b_deg_2 hA hz.1 hv_mem
    have h1' : A.b 3 ![z, y, x] ∈ A.gr 3 := by simpa using h1
    have h2' : A.b 2 ![u, x] ∈ A.gr 3 := by simpa using h2
    have h3' : A.b 2 ![z, v] ∈ A.gr 3 := by simpa using h3
    exact (A.gr 3).sub_mem ((A.gr 3).sub_mem h1' h2') h3'
  refine ⟨hmem, ?_⟩
  rw [b1_const, b1_sub, b1_sub]
  have hs3 := stasheffAlg_three hA hz.1 hy.1 hx.1
  have hs2_ux := stasheffAlg_two hA hu_mem hx.1
  have hs2_zv := stasheffAlg_two hA hz.1 hv_mem
  have hk3 : koszulSign k [3] = 1 := koszulSign_single_even (by decide)
  have hk31 : koszulSign k [3, 1] = 1 := by simp [koszulSign]
  simp only [hz1, hy1, hx1, b3_zero_0, b3_zero_1, b3_zero_2, hk3, hk31,
    smul_zero, one_smul, zero_add, add_zero, ← hu, ← hv] at hs3
  rw [hx1, b2_zero_right, smul_zero, add_zero] at hs2_ux
  rw [hz1, b2_zero_left, zero_add, hk3, one_smul] at hs2_zv
  -- hs3: b2 (b1 u) x + b1 (b3 z y x) + b2 z (b1 v) = 0
  -- hs2_ux: b2 (b1 u) x + b1 (b2 u x) = 0
  -- hs2_zv: b1 (b2 z v) + b2 z (b1 v) = 0
  have heq1 : A.b 2 ![A.b 1 ![u], x] = -A.b 1 ![A.b 2 ![u, x]] := eq_neg_of_add_eq_zero_left hs2_ux
  have heq2 : A.b 2 ![z, A.b 1 ![v]] = -A.b 1 ![A.b 2 ![z, v]] := eq_neg_of_add_eq_zero_right hs2_zv
  rw [heq1, heq2] at hs3
  have hs3' : A.b 1 ![A.b 3 ![z, y, x]] - A.b 1 ![A.b 2 ![u, x]] - A.b 1 ![A.b 2 ![z, v]] = 0 := by
    calc A.b 1 ![A.b 3 ![z, y, x]] - A.b 1 ![A.b 2 ![u, x]] - A.b 1 ![A.b 2 ![z, v]]
        = -A.b 1 ![A.b 2 ![u, x]] + A.b 1 ![A.b 3 ![z, y, x]] + -A.b 1 ![A.b 2 ![z, v]] := by abel
      _ = 0 := hs3
  exact hs3'

private lemma massey_change_z {A : GradedAInfData k} (hA : IsAInfAlg A)
    {z y x r : A.V} (hz : IsCocycle A 3 z) (hy : IsCocycle A 1 y) (hx : IsCocycle A 0 x)
    (hr : r ∈ A.gr 2) (hM : MasseyVanishesTriple A z y x) :
    letI := A.addCommGroup; letI := A.module
    MasseyVanishesTriple A (z + A.b 1 ![r]) y x := by
  let := A.addCommGroup; let := A.module
  have hy1 : A.b 1 ![y] = 0 := by simpa [fun_const_eq_vec1] using hy.2
  have hx1 : A.b 1 ![x] = 0 := by simpa [fun_const_eq_vec1] using hx.2
  rcases hM with ⟨u, hu_mem, v, hv_mem, hu, hv, _, t, ht_mem, ht⟩
  have hbr : A.b 1 ![r] ∈ A.gr 3 := by simpa using b_deg_1 hA hr
  have hbry_mem : A.b 2 ![r, y] ∈ A.gr 3 := by simpa using b_deg_2 hA hr hy.1
  have hbrv_mem : A.b 2 ![r, v] ∈ A.gr 2 := by simpa using b_deg_2 hA hr hv_mem
  have hb3r_mem : A.b 3 ![r, y, x] ∈ A.gr 2 := by simpa using b_deg_3 hA hr hy.1 hx.1
  have hs2_ry := stasheffAlg_two hA hr hy.1
  rw [hy1, b2_zero_right, smul_zero, add_zero] at hs2_ry
  have h_ry : A.b 2 ![A.b 1 ![r], y] = -A.b 1 ![A.b 2 ![r, y]] := eq_neg_of_add_eq_zero_left hs2_ry
  have hs2_rv := stasheffAlg_two hA hr hv_mem
  have hk2 : koszulSign k [2] = -1 := koszulSign_single_odd (by decide)
  rw [hk2, neg_one_smul] at hs2_rv
  have hs3_ryx := stasheffAlg_three hA hr hy.1 hx.1
  have hk21 : koszulSign k [2, 1] = -1 := by simp [koszulSign]
  rw [hy1, hx1, b3_zero_1, b3_zero_2, hk2, hk21, neg_one_smul, neg_one_smul,
    neg_zero, zero_add, add_zero, ← hv] at hs3_ryx
  -- hs3_ryx: b3 (b1 r) y x + b2 (b2 r y) x + b1 (b3 r y x) + -b2 r (b1 v) = 0
  -- hs2_rv: b2 (b1 r) v + b1 (b2 r v) + -b2 r (b1 v) = 0
  have hdiff : A.b 3 ![A.b 1 ![r], y, x] + A.b 2 ![A.b 2 ![r, y], x] -
      A.b 2 ![A.b 1 ![r], v] = A.b 1 ![A.b 2 ![r, v] - A.b 3 ![r, y, x]] := by
    rw [b1_sub]
    have h1 : A.b 2 ![r, A.b 1 ![v]] = A.b 2 ![A.b 1 ![r], v] + A.b 1 ![A.b 2 ![r, v]] := by
      have := eq_neg_of_add_eq_zero_right hs2_rv
      exact neg_inj.mp this
    rw [h1] at hs3_ryx
    calc A.b 3 ![A.b 1 ![r], y, x] + A.b 2 ![A.b 2 ![r, y], x] - A.b 2 ![A.b 1 ![r], v]
        = (A.b 3 ![A.b 1 ![r], y, x] + A.b 2 ![A.b 2 ![r, y], x] + A.b 1 ![A.b 3 ![r, y, x]] +
            -(A.b 2 ![A.b 1 ![r], v] + A.b 1 ![A.b 2 ![r, v]])) +
          (A.b 1 ![A.b 2 ![r, v]] - A.b 1 ![A.b 3 ![r, y, x]]) := by abel
      _ = A.b 1 ![A.b 2 ![r, v]] - A.b 1 ![A.b 3 ![r, y, x]] := by rw [hs3_ryx, zero_add]
  refine ⟨u - A.b 2 ![r, y], (A.gr 3).sub_mem hu_mem hbry_mem, v, hv_mem, ?_, hv, ?_⟩
  · rw [b1_sub, hu, b2_add_left, h_ry, sub_eq_add_neg]
  · have hmem : A.b 3 ![z + A.b 1 ![r], y, x] - A.b 2 ![u - A.b 2 ![r, y], x] -
        A.b 2 ![z + A.b 1 ![r], v] ∈ A.gr 3 := by
      have hz' : z + A.b 1 ![r] ∈ A.gr 3 := (A.gr 3).add_mem hz.1 hbr
      exact (A.gr 3).sub_mem
        ((A.gr 3).sub_mem (by simpa using b_deg_3 hA hz' hy.1 hx.1)
          (by simpa using b_deg_2 hA ((A.gr 3).sub_mem hu_mem hbry_mem) hx.1))
        (by simpa using b_deg_2 hA hz' hv_mem)
    refine ⟨hmem, t + (A.b 2 ![r, v] - A.b 3 ![r, y, x]),
      (A.gr 2).add_mem ht_mem ((A.gr 2).sub_mem hbrv_mem hb3r_mem), ?_⟩
    rw [b1_const, b1_add, ← b1_const, ht, ← hdiff,
      b3_add_0, b2_sub_left, b2_add_left]
    abel

private lemma massey_change_y {A : GradedAInfData k} (hA : IsAInfAlg A)
    {z y x r : A.V} (hz : IsCocycle A 3 z) (hy : IsCocycle A 1 y) (hx : IsCocycle A 0 x)
    (hr : r ∈ A.gr 0) (hM : MasseyVanishesTriple A z y x) :
    letI := A.addCommGroup; letI := A.module
    MasseyVanishesTriple A z (y + A.b 1 ![r]) x := by
  let := A.addCommGroup; let := A.module
  have hz1 : A.b 1 ![z] = 0 := by simpa [fun_const_eq_vec1] using hz.2
  have hx1 : A.b 1 ![x] = 0 := by simpa [fun_const_eq_vec1] using hx.2
  rcases hM with ⟨u, hu_mem, v, hv_mem, hu, hv, _, t, ht_mem, ht⟩
  have hbr : A.b 1 ![r] ∈ A.gr 1 := by simpa using b_deg_1 hA hr
  have hzr_mem : A.b 2 ![z, r] ∈ A.gr 3 := by simpa using b_deg_2 hA hz.1 hr
  have hrx_mem : A.b 2 ![r, x] ∈ A.gr 0 := by simpa using b_deg_2 hA hr hx.1
  have hb3r_mem : A.b 3 ![z, r, x] ∈ A.gr 2 := by simpa using b_deg_3 hA hz.1 hr hx.1
  have hk3 : koszulSign k [3] = 1 := koszulSign_single_even (by decide)
  have hs2_zr := stasheffAlg_two hA hz.1 hr
  rw [hz1, b2_zero_left, zero_add, hk3, one_smul] at hs2_zr
  have h_zr : A.b 2 ![z, A.b 1 ![r]] = -A.b 1 ![A.b 2 ![z, r]] := eq_neg_of_add_eq_zero_right hs2_zr
  have hs2_rx := stasheffAlg_two hA hr hx.1
  rw [hx1, b2_zero_right, smul_zero, add_zero] at hs2_rx
  have h_rx : A.b 2 ![A.b 1 ![r], x] = -A.b 1 ![A.b 2 ![r, x]] := eq_neg_of_add_eq_zero_left hs2_rx
  have hs3_zrx := stasheffAlg_three hA hz.1 hr hx.1
  rw [hz1, hx1, b3_zero_0, b3_zero_2, hk3, one_smul, one_smul, smul_zero, zero_add,
    add_zero] at hs3_zrx
  have hdiff : A.b 3 ![z, A.b 1 ![r], x] + A.b 2 ![A.b 2 ![z, r], x] +
      A.b 2 ![z, A.b 2 ![r, x]] = A.b 1 ![-A.b 3 ![z, r, x]] := by
    rw [b1_neg]
    calc A.b 3 ![z, A.b 1 ![r], x] + A.b 2 ![A.b 2 ![z, r], x] + A.b 2 ![z, A.b 2 ![r, x]]
        = (A.b 2 ![A.b 2 ![z, r], x] + A.b 1 ![A.b 3 ![z, r, x]] +
            (A.b 3 ![z, A.b 1 ![r], x] + A.b 2 ![z, A.b 2 ![r, x]])) +
          -A.b 1 ![A.b 3 ![z, r, x]] := by abel
      _ = -A.b 1 ![A.b 3 ![z, r, x]] := by rw [hs3_zrx, zero_add]
  refine ⟨u - A.b 2 ![z, r], (A.gr 3).sub_mem hu_mem hzr_mem,
    v - A.b 2 ![r, x], (A.gr 0).sub_mem hv_mem hrx_mem, ?_, ?_, ?_⟩
  · rw [b1_sub, hu, b2_add_right, h_zr, sub_eq_add_neg]
  · rw [b1_sub, hv, b2_add_left, h_rx, sub_eq_add_neg]
  · have hmem : A.b 3 ![z, y + A.b 1 ![r], x] - A.b 2 ![u - A.b 2 ![z, r], x] -
        A.b 2 ![z, v - A.b 2 ![r, x]] ∈ A.gr 3 := by
      have hy' : y + A.b 1 ![r] ∈ A.gr 1 := (A.gr 1).add_mem hy.1 hbr
      exact (A.gr 3).sub_mem
        ((A.gr 3).sub_mem (by simpa using b_deg_3 hA hz.1 hy' hx.1)
          (by simpa using b_deg_2 hA ((A.gr 3).sub_mem hu_mem hzr_mem) hx.1))
        (by simpa using b_deg_2 hA hz.1 ((A.gr 0).sub_mem hv_mem hrx_mem))
    refine ⟨hmem, t - A.b 3 ![z, r, x], (A.gr 2).sub_mem ht_mem hb3r_mem, ?_⟩
    rw [b1_const, sub_eq_add_neg, b1_add, ← b1_const, ht, ← hdiff,
      b3_add_1, b2_sub_left, b2_sub_right]
    abel

private lemma massey_change_x {A : GradedAInfData k} (hA : IsAInfAlg A)
    {z y x r : A.V} (hz : IsCocycle A 3 z) (hy : IsCocycle A 1 y) (hx : IsCocycle A 0 x)
    (hr : r ∈ A.gr (-1)) (hM : MasseyVanishesTriple A z y x) :
    letI := A.addCommGroup; letI := A.module
    MasseyVanishesTriple A z y (x + A.b 1 ![r]) := by
  let := A.addCommGroup; let := A.module
  have hz1 : A.b 1 ![z] = 0 := by simpa [fun_const_eq_vec1] using hz.2
  have hy1 : A.b 1 ![y] = 0 := by simpa [fun_const_eq_vec1] using hy.2
  rcases hM with ⟨u, hu_mem, v, hv_mem, hu, hv, _, t, ht_mem, ht⟩
  have hbr : A.b 1 ![r] ∈ A.gr 0 := by simpa using b_deg_1 hA hr
  have hyr_mem : A.b 2 ![y, r] ∈ A.gr 0 := by simpa using b_deg_2 hA hy.1 hr
  have hur_mem : A.b 2 ![u, r] ∈ A.gr 2 := by simpa using b_deg_2 hA hu_mem hr
  have hb3r_mem : A.b 3 ![z, y, r] ∈ A.gr 2 := by simpa using b_deg_3 hA hz.1 hy.1 hr
  have hk1 : koszulSign k [1] = 1 := koszulSign_single_even (by decide)
  have hk3 : koszulSign k [3] = 1 := koszulSign_single_even (by decide)
  have hk31 : koszulSign k [3, 1] = 1 := by simp [koszulSign]
  have hs2_yr := stasheffAlg_two hA hy.1 hr
  rw [hy1, b2_zero_left, zero_add, hk1, one_smul] at hs2_yr
  have h_yr : A.b 2 ![y, A.b 1 ![r]] = -A.b 1 ![A.b 2 ![y, r]] := eq_neg_of_add_eq_zero_right hs2_yr
  have hs2_ur := stasheffAlg_two hA hu_mem hr
  rw [hk3, one_smul] at hs2_ur
  have hs3_zyr := stasheffAlg_three hA hz.1 hy.1 hr
  rw [hz1, hy1, b3_zero_0, b3_zero_1, hk3, hk31, smul_zero, one_smul, one_smul,
    zero_add, zero_add, ← hu] at hs3_zyr
  -- hs3_zyr: b2 (b1 u) r + b1 (b3 z y r) + b2 z (b2 y r) + b3 z y (b1 r) = 0
  -- hs2_ur: b2 (b1 u) r + b1 (b2 u r) + b2 u (b1 r) = 0
  have hdiff : A.b 3 ![z, y, A.b 1 ![r]] - A.b 2 ![u, A.b 1 ![r]] +
      A.b 2 ![z, A.b 2 ![y, r]] = A.b 1 ![A.b 2 ![u, r] - A.b 3 ![z, y, r]] := by
    rw [b1_sub]
    have h1 : A.b 2 ![A.b 1 ![u], r] = -(A.b 1 ![A.b 2 ![u, r]] + A.b 2 ![u, A.b 1 ![r]]) := by
      have := eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using hs2_ur)
      exact this
    rw [h1] at hs3_zyr
    calc A.b 3 ![z, y, A.b 1 ![r]] - A.b 2 ![u, A.b 1 ![r]] + A.b 2 ![z, A.b 2 ![y, r]]
        = (-(A.b 1 ![A.b 2 ![u, r]] + A.b 2 ![u, A.b 1 ![r]]) + A.b 1 ![A.b 3 ![z, y, r]] +
            A.b 2 ![z, A.b 2 ![y, r]] + A.b 3 ![z, y, A.b 1 ![r]]) +
          (A.b 1 ![A.b 2 ![u, r]] - A.b 1 ![A.b 3 ![z, y, r]]) := by abel
      _ = A.b 1 ![A.b 2 ![u, r]] - A.b 1 ![A.b 3 ![z, y, r]] := by rw [hs3_zyr, zero_add]
  refine ⟨u, hu_mem, v - A.b 2 ![y, r], (A.gr 0).sub_mem hv_mem hyr_mem, hu, ?_, ?_⟩
  · rw [b1_sub, hv, b2_add_right, h_yr, sub_eq_add_neg]
  · have hmem : A.b 3 ![z, y, x + A.b 1 ![r]] - A.b 2 ![u, x + A.b 1 ![r]] -
        A.b 2 ![z, v - A.b 2 ![y, r]] ∈ A.gr 3 := by
      have hx' : x + A.b 1 ![r] ∈ A.gr 0 := (A.gr 0).add_mem hx.1 hbr
      exact (A.gr 3).sub_mem
        ((A.gr 3).sub_mem (by simpa using b_deg_3 hA hz.1 hy.1 hx')
          (by simpa using b_deg_2 hA hu_mem hx'))
        (by simpa using b_deg_2 hA hz.1 ((A.gr 0).sub_mem hv_mem hyr_mem))
    refine ⟨hmem, t + (A.b 2 ![u, r] - A.b 3 ![z, y, r]),
      (A.gr 2).add_mem ht_mem ((A.gr 2).sub_mem hur_mem hb3r_mem), ?_⟩
    rw [b1_const, b1_add, ← b1_const, ht, ← hdiff,
      b3_add_2, b2_add_right, b2_sub_right]
    abel

private lemma massey_hom_identity {A B : GradedAInfData k} {g : AInfHomData k A B}
    (hg : IsAInfHom g) {z y x u v : A.V}
    (hz : IsCocycle A 3 z) (hy : IsCocycle A 1 y) (hx : IsCocycle A 0 x)
    (hu_mem : u ∈ A.gr 3) (hv_mem : v ∈ A.gr 0)
    (hu : A.b 1 ![u] = A.b 2 ![z, y]) (hv : A.b 1 ![v] = A.b 2 ![y, x]) :
    letI := A.addCommGroup; letI := A.module
    letI := B.addCommGroup; letI := B.module
    B.b 1 ![g 1 ![u] - g 2 ![z, y]] = B.b 2 ![g 1 ![z], g 1 ![y]] ∧
    B.b 1 ![g 1 ![v] - g 2 ![y, x]] = B.b 2 ![g 1 ![y], g 1 ![x]] ∧
    g 1 ![A.b 3 ![z, y, x] - A.b 2 ![u, x] - A.b 2 ![z, v]] -
      (B.b 3 ![g 1 ![z], g 1 ![y], g 1 ![x]] -
        B.b 2 ![g 1 ![u] - g 2 ![z, y], g 1 ![x]] -
        B.b 2 ![g 1 ![z], g 1 ![v] - g 2 ![y, x]]) =
      B.b 1 ![g 3 ![z, y, x] - g 2 ![u, x] - g 2 ![z, v]] := by
  let := A.addCommGroup; let := A.module
  let := B.addCommGroup; let := B.module
  have hz1 : A.b 1 ![z] = 0 := by simpa [fun_const_eq_vec1] using hz.2
  have hy1 : A.b 1 ![y] = 0 := by simpa [fun_const_eq_vec1] using hy.2
  have hx1 : A.b 1 ![x] = 0 := by simpa [fun_const_eq_vec1] using hx.2
  have hk3 : koszulSign k [3] = 1 := koszulSign_single_even (by decide)
  have hk31 : koszulSign k [3, 1] = 1 := by simp [koszulSign]
  have hh2_zy := stasheffHom_two hg hz.1 hy.1
  rw [hz1, hy1, g2_zero_left, g2_zero_right, smul_zero, zero_add, add_zero, ← hu,
    stasheffHom_one hg hu_mem] at hh2_zy
  have hh2_yx := stasheffHom_two hg hy.1 hx.1
  rw [hy1, hx1, g2_zero_left, g2_zero_right, smul_zero, zero_add, add_zero, ← hv,
    stasheffHom_one hg hv_mem] at hh2_yx
  have hu' : B.b 1 ![g 1 ![u] - g 2 ![z, y]] = B.b 2 ![g 1 ![z], g 1 ![y]] := by
    rw [b1_sub, hh2_zy]; abel
  have hv' : B.b 1 ![g 1 ![v] - g 2 ![y, x]] = B.b 2 ![g 1 ![y], g 1 ![x]] := by
    rw [b1_sub, hh2_yx]; abel
  refine ⟨hu', hv', ?_⟩
  have hh2_ux := stasheffHom_two hg hu_mem hx.1
  rw [hx1, g2_zero_right, smul_zero, add_zero, hu] at hh2_ux
  have hh2_zv := stasheffHom_two hg hz.1 hv_mem
  rw [hz1, g2_zero_left, zero_add, hk3, one_smul, hv] at hh2_zv
  have hh3 := stasheffHom_three hg hz.1 hy.1 hx.1
  simp only [hz1, hy1, hx1, g3_zero_0, g3_zero_1, g3_zero_2, hk3, hk31,
    smul_zero, one_smul, zero_add, add_zero] at hh3
  rw [g1_sub, g1_sub, b1_sub, b1_sub, b2_sub_left, b2_sub_right]
  have heq_ux : g 1 ![A.b 2 ![u, x]] =
      B.b 2 ![g 1 ![u], g 1 ![x]] + B.b 1 ![g 2 ![u, x]] - g 2 ![A.b 2 ![z, y], x] :=
    eq_sub_of_add_eq' hh2_ux
  have heq_zv : g 1 ![A.b 2 ![z, v]] =
      B.b 2 ![g 1 ![z], g 1 ![v]] + B.b 1 ![g 2 ![z, v]] - g 2 ![z, A.b 2 ![y, x]] :=
    eq_sub_of_add_eq hh2_zv
  have heq_3 : g 1 ![A.b 3 ![z, y, x]] =
      B.b 3 ![g 1 ![z], g 1 ![y], g 1 ![x]] + B.b 2 ![g 1 ![z], g 2 ![y, x]] +
        B.b 2 ![g 2 ![z, y], g 1 ![x]] + B.b 1 ![g 3 ![z, y, x]] -
        g 2 ![A.b 2 ![z, y], x] - g 2 ![z, A.b 2 ![y, x]] := by
    calc g 1 ![A.b 3 ![z, y, x]]
        = (g 2 ![A.b 2 ![z, y], x] + g 1 ![A.b 3 ![z, y, x]] + g 2 ![z, A.b 2 ![y, x]]) -
          g 2 ![A.b 2 ![z, y], x] - g 2 ![z, A.b 2 ![y, x]] := by abel
      _ = _ := by rw [hh3]
  rw [heq_3, heq_ux, heq_zv]
  abel

private lemma massey_transfer_backward {A B : GradedAInfData k} {g : AInfHomData k A B}
    (hA : IsAInfAlg A) (hB : IsAInfAlg B) (hg : IsAInfHom g) (hq : IsQuasiIso g)
    (hMB : MasseyVanishes B) : MasseyVanishes A := by
  let := A.addCommGroup; let := A.module
  let := B.addCommGroup; let := B.module
  intro z y x hz hy hx hu0 hv0
  rcases hu0 with ⟨u0, hu0_mem, hu0⟩
  rcases hv0 with ⟨v0, hv0_mem, hv0⟩
  have hz' : IsCocycle B 3 (g 1 ![z]) :=
    ⟨g_deg_1 hg hz.1, by
      rw [b1_const, ← stasheffHom_one hg hz.1, ← b1_const, hz.2, ← sub_self (0 : A.V),
        g1_sub]; simp⟩
  have hy' : IsCocycle B 1 (g 1 ![y]) :=
    ⟨g_deg_1 hg hy.1, by
      rw [b1_const, ← stasheffHom_one hg hy.1, ← b1_const, hy.2, ← sub_self (0 : A.V),
        g1_sub]; simp⟩
  have hx' : IsCocycle B 0 (g 1 ![x]) :=
    ⟨g_deg_1 hg hx.1, by
      rw [b1_const, ← stasheffHom_one hg hx.1, ← b1_const, hx.2, ← sub_self (0 : A.V),
        g1_sub]; simp⟩
  have hid0 := massey_hom_identity hg hz hy hx hu0_mem hv0_mem hu0 hv0
  have hu0'_mem : g 1 ![u0] - g 2 ![z, y] ∈ B.gr 3 :=
    (B.gr 3).sub_mem (g_deg_1 hg hu0_mem) (by simpa using g_deg_2 hg hz.1 hy.1)
  have hv0'_mem : g 1 ![v0] - g 2 ![y, x] ∈ B.gr 0 :=
    (B.gr 0).sub_mem (g_deg_1 hg hv0_mem) (by simpa using g_deg_2 hg hy.1 hx.1)
  rcases hMB (g 1 ![z]) (g 1 ![y]) (g 1 ![x]) hz' hy' hx'
      ⟨_, hu0'_mem, hid0.1⟩ ⟨_, hv0'_mem, hid0.2.1⟩ with
    ⟨uB, huB_mem, vB, hvB_mem, huB, hvB, _, tB, htB_mem, htB⟩
  -- uB - u0' is a 3-cocycle in B; vB - v0' is a 0-cocycle in B
  have hdu_coc : IsCocycle B 3 (uB - (g 1 ![u0] - g 2 ![z, y])) :=
    ⟨(B.gr 3).sub_mem huB_mem hu0'_mem, by
      rw [b1_const, b1_sub, huB, hid0.1, sub_self]⟩
  have hdv_coc : IsCocycle B 0 (vB - (g 1 ![v0] - g 2 ![y, x])) :=
    ⟨(B.gr 0).sub_mem hvB_mem hv0'_mem, by
      rw [b1_const, b1_sub, hvB, hid0.2.1, sub_self]⟩
  rcases hq.1 3 _ hdu_coc with ⟨cu, hcu_coc, _, ru, hru_mem, hru⟩
  rcases hq.1 0 _ hdv_coc with ⟨cv, hcv_coc, _, rv, hrv_mem, hrv⟩
  have hcu1 : A.b 1 ![cu] = 0 := by simpa [fun_const_eq_vec1] using hcu_coc.2
  have hcv1 : A.b 1 ![cv] = 0 := by simpa [fun_const_eq_vec1] using hcv_coc.2
  set u := u0 + cu
  set v := v0 + cv
  have hu_mem : u ∈ A.gr 3 := (A.gr 3).add_mem hu0_mem hcu_coc.1
  have hv_mem : v ∈ A.gr 0 := (A.gr 0).add_mem hv0_mem hcv_coc.1
  have hu : A.b 1 ![u] = A.b 2 ![z, y] := by rw [b1_add, hu0, hcu1, add_zero]
  have hv : A.b 1 ![v] = A.b 2 ![y, x] := by rw [b1_add, hv0, hcv1, add_zero]
  have hid := massey_hom_identity hg hz hy hx hu_mem hv_mem hu hv
  -- uB - (g1 u - g2 z y) = b1 ru and vB - (g1 v - g2 y x) = b1 rv
  have hru' : uB - (g 1 ![u] - g 2 ![z, y]) = B.b 1 ![ru] := by
    rw [← b1_const, hru, g1_const, g1_add]; abel
  have hrv' : vB - (g 1 ![v] - g 2 ![y, x]) = B.b 1 ![rv] := by
    rw [← b1_const, hrv, g1_const, g1_add]; abel
  have hx'1 : B.b 1 ![g 1 ![x]] = 0 := by simpa [fun_const_eq_vec1] using hx'.2
  have hz'1 : B.b 1 ![g 1 ![z]] = 0 := by simpa [fun_const_eq_vec1] using hz'.2
  have hk3 : koszulSign k [3] = 1 := koszulSign_single_even (by decide)
  have hs2_rux := stasheffAlg_two hB hru_mem hx'.1
  rw [hx'1, b2_zero_right, smul_zero, add_zero] at hs2_rux
  have h_rux : B.b 2 ![B.b 1 ![ru], g 1 ![x]] = -B.b 1 ![B.b 2 ![ru, g 1 ![x]]] :=
    eq_neg_of_add_eq_zero_left hs2_rux
  have hs2_zrv := stasheffAlg_two hB hz'.1 hrv_mem
  rw [hz'1, b2_zero_left, zero_add, hk3, one_smul] at hs2_zrv
  have h_zrv : B.b 2 ![g 1 ![z], B.b 1 ![rv]] = -B.b 1 ![B.b 2 ![g 1 ![z], rv]] :=
    eq_neg_of_add_eq_zero_right hs2_zrv
  set wA := A.b 3 ![z, y, x] - A.b 2 ![u, x] - A.b 2 ![z, v]
  have hwA_coc : IsCocycle A 3 wA := massey_cocycle hA hz hy hx hu_mem hv_mem hu hv
  have hgwA_cob : IsCoboundary B 3 (g 1 (fun _ => wA)) := by
    refine ⟨by rw [g1_const]; exact g_deg_1 hg hwA_coc.1,
      tB + (g 3 ![z, y, x] - g 2 ![u, x] - g 2 ![z, v]) -
        B.b 2 ![ru, g 1 ![x]] - B.b 2 ![g 1 ![z], rv], ?_, ?_⟩
    · have h1 : g 3 ![z, y, x] ∈ B.gr 2 := by simpa using g_deg_3 hg hz.1 hy.1 hx.1
      have h2 : g 2 ![u, x] ∈ B.gr 2 := by simpa using g_deg_2 hg hu_mem hx.1
      have h3 : g 2 ![z, v] ∈ B.gr 2 := by simpa using g_deg_2 hg hz.1 hv_mem
      have h4 : B.b 2 ![ru, g 1 ![x]] ∈ B.gr 2 := by simpa using b_deg_2 hB hru_mem hx'.1
      have h5 : B.b 2 ![g 1 ![z], rv] ∈ B.gr 2 := by simpa using b_deg_2 hB hz'.1 hrv_mem
      exact (B.gr 2).sub_mem ((B.gr 2).sub_mem
        ((B.gr 2).add_mem htB_mem ((B.gr 2).sub_mem ((B.gr 2).sub_mem h1 h2) h3)) h4) h5
    · rw [b1_const, g1_const, b1_sub, b1_sub, b1_add,
        ← b1_const, htB, ← hid.2.2]
      have huB_eq : uB = (g 1 ![u] - g 2 ![z, y]) + B.b 1 ![ru] := eq_add_of_sub_eq' hru'
      have hvB_eq : vB = (g 1 ![v] - g 2 ![y, x]) + B.b 1 ![rv] := eq_add_of_sub_eq' hrv'
      rw [huB_eq, hvB_eq, b2_add_left, b2_add_right, h_rux, h_zrv]
      abel
  exact ⟨u, hu_mem, v, hv_mem, hu, hv, hq.2 3 wA hwA_coc hgwA_cob⟩

private lemma massey_transfer_forward {A B : GradedAInfData k} {g : AInfHomData k A B}
    (hA : IsAInfAlg A) (hB : IsAInfAlg B) (hg : IsAInfHom g) (hq : IsQuasiIso g)
    (hMA : MasseyVanishes A) : MasseyVanishes B := by
  let := A.addCommGroup; let := A.module
  let := B.addCommGroup; let := B.module
  intro zB yB xB hzB hyB hxB huB hvB
  rcases hq.1 3 zB hzB with ⟨z, hz, _, rz, hrz_mem, hrz⟩
  rcases hq.1 1 yB hyB with ⟨y, hy, _, ry, hry_mem, hry⟩
  rcases hq.1 0 xB hxB with ⟨x, hx, _, rx, hrx_mem, hrx⟩
  have hzB_eq : zB = g 1 ![z] + B.b 1 ![rz] := by
    have := eq_add_of_sub_eq' (by simpa [fun_const_eq_vec1] using hrz.symm)
    exact this
  have hyB_eq : yB = g 1 ![y] + B.b 1 ![ry] := by
    have := eq_add_of_sub_eq' (by simpa [fun_const_eq_vec1] using hry.symm)
    exact this
  have hxB_eq : xB = g 1 ![x] + B.b 1 ![rx] := by
    have := eq_add_of_sub_eq' (by simpa [fun_const_eq_vec1] using hrx.symm)
    exact this
  have hz' : IsCocycle B 3 (g 1 ![z]) :=
    ⟨g_deg_1 hg hz.1, by
      rw [b1_const, ← stasheffHom_one hg hz.1, ← b1_const, hz.2, ← sub_self (0 : A.V),
        g1_sub]; simp⟩
  have hy' : IsCocycle B 1 (g 1 ![y]) :=
    ⟨g_deg_1 hg hy.1, by
      rw [b1_const, ← stasheffHom_one hg hy.1, ← b1_const, hy.2, ← sub_self (0 : A.V),
        g1_sub]; simp⟩
  have hx' : IsCocycle B 0 (g 1 ![x]) :=
    ⟨g_deg_1 hg hx.1, by
      rw [b1_const, ← stasheffHom_one hg hx.1, ← b1_const, hx.2, ← sub_self (0 : A.V),
        g1_sub]; simp⟩
  have hz'1 : B.b 1 ![g 1 ![z]] = 0 := by simpa [fun_const_eq_vec1] using hz'.2
  have hy'1 : B.b 1 ![g 1 ![y]] = 0 := by simpa [fun_const_eq_vec1] using hy'.2
  have hx'1 : B.b 1 ![g 1 ![x]] = 0 := by simpa [fun_const_eq_vec1] using hx'.2
  -- Show b2 z y and b2 y x are coboundaries in A
  have hb2zy_coc : IsCocycle A 4 (A.b 2 ![z, y]) := by
    refine ⟨by simpa using b_deg_2 hA hz.1 hy.1, ?_⟩
    rw [b1_const]
    have h := stasheffAlg_two hA hz.1 hy.1
    have hz1 : A.b 1 ![z] = 0 := by simpa [fun_const_eq_vec1] using hz.2
    have hy1 : A.b 1 ![y] = 0 := by simpa [fun_const_eq_vec1] using hy.2
    rw [hz1, hy1, b2_zero_left, b2_zero_right, smul_zero, zero_add, add_zero] at h
    exact h
  have hb2yx_coc : IsCocycle A 1 (A.b 2 ![y, x]) := by
    refine ⟨by simpa using b_deg_2 hA hy.1 hx.1, ?_⟩
    rw [b1_const]
    have h := stasheffAlg_two hA hy.1 hx.1
    have hy1 : A.b 1 ![y] = 0 := by simpa [fun_const_eq_vec1] using hy.2
    have hx1 : A.b 1 ![x] = 0 := by simpa [fun_const_eq_vec1] using hx.2
    rw [hy1, hx1, b2_zero_left, b2_zero_right, smul_zero, zero_add, add_zero] at h
    exact h
  have hzy_cob_B : IsCoboundary B 4 (g 1 (fun _ => A.b 2 ![z, y])) := by
    rcases huB with ⟨uB, huB_mem, huB_eq⟩
    have hs2 := stasheffHom_two hg hz.1 hy.1
    have hz1 : A.b 1 ![z] = 0 := by simpa [fun_const_eq_vec1] using hz.2
    have hy1 : A.b 1 ![y] = 0 := by simpa [fun_const_eq_vec1] using hy.2
    rw [hz1, hy1, g2_zero_left, g2_zero_right, smul_zero, zero_add, add_zero] at hs2
    -- Relate b2 (g1 z) (g1 y) to b2 zB yB = b1 uB
    have h_rzy := stasheffAlg_two hB hrz_mem hyB.1
    have hyB1 : B.b 1 ![yB] = 0 := by simpa [fun_const_eq_vec1] using hyB.2
    rw [hyB1, b2_zero_right, smul_zero, add_zero] at h_rzy
    have hk3 : koszulSign k [3] = 1 := koszulSign_single_even (by decide)
    have h_zry := stasheffAlg_two hB hz'.1 hry_mem
    rw [hz'1, b2_zero_left, zero_add, hk3, one_smul] at h_zry
    have h1 : B.b 2 ![B.b 1 ![rz], yB] = -B.b 1 ![B.b 2 ![rz, yB]] :=
      eq_neg_of_add_eq_zero_left h_rzy
    have h2 : B.b 2 ![g 1 ![z], B.b 1 ![ry]] = -B.b 1 ![B.b 2 ![g 1 ![z], ry]] :=
      eq_neg_of_add_eq_zero_right h_zry
    have hmem : g 1 (fun _ => A.b 2 ![z, y]) ∈ B.gr 4 := by
      rw [g1_const]; exact g_deg_1 hg hb2zy_coc.1
    refine ⟨hmem, uB + B.b 2 ![rz, yB] + B.b 2 ![g 1 ![z], ry] + g 2 ![z, y], ?_, ?_⟩
    · exact (B.gr 3).add_mem
        ((B.gr 3).add_mem
          ((B.gr 3).add_mem huB_mem (by simpa using b_deg_2 hB hrz_mem hyB.1))
          (by simpa using b_deg_2 hB hz'.1 hry_mem))
        (by simpa using g_deg_2 hg hz.1 hy.1)
    · rw [b1_const, g1_const, b1_add, b1_add, b1_add, huB_eq, hs2]
      have hsplit : B.b 2 ![zB, yB] =
          B.b 2 ![g 1 ![z], g 1 ![y]] + B.b 2 ![g 1 ![z], B.b 1 ![ry]] +
            B.b 2 ![B.b 1 ![rz], yB] := by
        conv_lhs => rw [hzB_eq]
        rw [b2_add_left]
        conv_lhs => arg 1; rw [hyB_eq]
        rw [b2_add_right]
      rw [hsplit, h1, h2]
      abel
  have hyx_cob_B : IsCoboundary B 1 (g 1 (fun _ => A.b 2 ![y, x])) := by
    rcases hvB with ⟨vB, hvB_mem, hvB_eq⟩
    have hs2 := stasheffHom_two hg hy.1 hx.1
    have hy1 : A.b 1 ![y] = 0 := by simpa [fun_const_eq_vec1] using hy.2
    have hx1 : A.b 1 ![x] = 0 := by simpa [fun_const_eq_vec1] using hx.2
    rw [hy1, hx1, g2_zero_left, g2_zero_right, smul_zero, zero_add, add_zero] at hs2
    have h_ryx := stasheffAlg_two hB hry_mem hxB.1
    have hxB1 : B.b 1 ![xB] = 0 := by simpa [fun_const_eq_vec1] using hxB.2
    rw [hxB1, b2_zero_right, smul_zero, add_zero] at h_ryx
    have hk1 : koszulSign k [1] = 1 := koszulSign_single_even (by decide)
    have h_yrx := stasheffAlg_two hB hy'.1 hrx_mem
    rw [hy'1, b2_zero_left, zero_add, hk1, one_smul] at h_yrx
    have h1 : B.b 2 ![B.b 1 ![ry], xB] = -B.b 1 ![B.b 2 ![ry, xB]] :=
      eq_neg_of_add_eq_zero_left h_ryx
    have h2 : B.b 2 ![g 1 ![y], B.b 1 ![rx]] = -B.b 1 ![B.b 2 ![g 1 ![y], rx]] :=
      eq_neg_of_add_eq_zero_right h_yrx
    have hmem : g 1 (fun _ => A.b 2 ![y, x]) ∈ B.gr 1 := by
      rw [g1_const]; exact g_deg_1 hg hb2yx_coc.1
    refine ⟨hmem, vB + B.b 2 ![ry, xB] + B.b 2 ![g 1 ![y], rx] + g 2 ![y, x], ?_, ?_⟩
    · exact (B.gr 0).add_mem
        ((B.gr 0).add_mem
          ((B.gr 0).add_mem hvB_mem (by simpa using b_deg_2 hB hry_mem hxB.1))
          (by simpa using b_deg_2 hB hy'.1 hrx_mem))
        (by simpa using g_deg_2 hg hy.1 hx.1)
    · rw [b1_const, g1_const, b1_add, b1_add, b1_add, hvB_eq, hs2]
      have hsplit : B.b 2 ![yB, xB] =
          B.b 2 ![g 1 ![y], g 1 ![x]] + B.b 2 ![g 1 ![y], B.b 1 ![rx]] +
            B.b 2 ![B.b 1 ![ry], xB] := by
        conv_lhs => rw [hyB_eq]
        rw [b2_add_left]
        conv_lhs => arg 1; rw [hxB_eq]
        rw [b2_add_right]
      rw [hsplit, h1, h2]
      abel
  rcases hq.2 4 _ hb2zy_coc hzy_cob_B with ⟨_, uA, huA_mem, huA⟩
  rcases hq.2 1 _ hb2yx_coc hyx_cob_B with ⟨_, vA, hvA_mem, hvA⟩
  rcases hMA z y x hz hy hx
      ⟨uA, by simpa using huA_mem, by simpa [fun_const_eq_vec1] using huA⟩
      ⟨vA, by simpa using hvA_mem, by simpa [fun_const_eq_vec1] using hvA⟩ with
    ⟨u, hu_mem, v, hv_mem, hu, hv, _, t, ht_mem, ht⟩
  have hid := massey_hom_identity hg hz hy hx hu_mem hv_mem hu hv
  have hM_g : MasseyVanishesTriple B (g 1 ![z]) (g 1 ![y]) (g 1 ![x]) := by
    have hu'_mem : g 1 ![u] - g 2 ![z, y] ∈ B.gr 3 :=
      (B.gr 3).sub_mem (g_deg_1 hg hu_mem) (by simpa using g_deg_2 hg hz.1 hy.1)
    have hv'_mem : g 1 ![v] - g 2 ![y, x] ∈ B.gr 0 :=
      (B.gr 0).sub_mem (g_deg_1 hg hv_mem) (by simpa using g_deg_2 hg hy.1 hx.1)
    refine ⟨g 1 ![u] - g 2 ![z, y], hu'_mem, g 1 ![v] - g 2 ![y, x], hv'_mem,
      hid.1, hid.2.1, ?_⟩
    have hmem : B.b 3 ![g 1 ![z], g 1 ![y], g 1 ![x]] -
        B.b 2 ![g 1 ![u] - g 2 ![z, y], g 1 ![x]] -
        B.b 2 ![g 1 ![z], g 1 ![v] - g 2 ![y, x]] ∈ B.gr 3 :=
      (B.gr 3).sub_mem
        ((B.gr 3).sub_mem (by simpa using b_deg_3 hB hz'.1 hy'.1 hx'.1)
          (by simpa using b_deg_2 hB hu'_mem hx'.1))
        (by simpa using b_deg_2 hB hz'.1 hv'_mem)
    refine ⟨hmem, g 1 ![t] - (g 3 ![z, y, x] - g 2 ![u, x] - g 2 ![z, v]), ?_, ?_⟩
    · have ht' : g 1 ![t] ∈ B.gr 2 := by simpa using g_deg_1 hg ht_mem
      have h1 : g 3 ![z, y, x] ∈ B.gr 2 := by simpa using g_deg_3 hg hz.1 hy.1 hx.1
      have h2 : g 2 ![u, x] ∈ B.gr 2 := by simpa using g_deg_2 hg hu_mem hx.1
      have h3 : g 2 ![z, v] ∈ B.gr 2 := by simpa using g_deg_2 hg hz.1 hv_mem
      exact (B.gr 2).sub_mem ht' ((B.gr 2).sub_mem ((B.gr 2).sub_mem h1 h2) h3)
    · rw [b1_const, b1_sub, ← stasheffHom_one hg ht_mem,
        ← b1_const, ht, ← hid.2.2]
      abel
  have hM1 := massey_change_z hB hz' hy' hx' (by simpa using hrz_mem) hM_g
  rw [← hzB_eq] at hM1
  have hM2 := massey_change_y hB hzB hy' hx' (by simpa using hry_mem) hM1
  rw [← hyB_eq] at hM2
  have hM3 := massey_change_x hB hzB hyB hx' (by simpa using hrx_mem) hM2
  rwa [← hxB_eq] at hM3

private lemma massey_invariant {A B : GradedAInfData k} (h : AInfEquiv A B) :
    MasseyVanishes A ↔ MasseyVanishes B := by
  induction h with
  | rel X Y hXY =>
    rcases hXY with ⟨hX, hY, g, hg, hq⟩
    exact ⟨massey_transfer_forward hX hY hg hq, massey_transfer_backward hX hY hg hq⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

lemma not_isFormalAInf_of_not_massey {H : GradedAInfData k}
    (hM : ¬ MasseyVanishes H) : ¬ IsFormalAInf H := by
  rintro ⟨F, _, hF, heq⟩
  exact hM ((massey_invariant heq).mpr (masseyVanishes_of_strictlyFormal hF))

end MasseyInvariance


section CounterexampleH8

/-- The 8 basis elements of `H8 = Ext^*_{Alg13}(M6, M6)`. -/
inductive HBasis : Type
  | e0 | e1 | e2 | e3 | al | be | ga | de
  deriving DecidableEq

/-- Cohomological degree of each basis element of `H8`. -/
private def hDeg : HBasis → ℤ
  | .e0 | .e1 | .e2 | .e3 | .al => 0
  | .be => 1
  | .ga | .de => 3

/-- Underlying vector space of `H8`. -/
private abbrev HVec : Type := HBasis → ℂ

/-- Degree-`d` homogeneous subspace of `H8`. -/
private def hGr (d : ℤ) : Submodule ℂ HVec where
  carrier := { x | ∀ b, hDeg b ≠ d → x b = 0 }
  add_mem' hx hy b hb := by simp [hx b hb, hy b hb]
  zero_mem' _ _ := rfl
  smul_mem' c _ hx b hb := by simp [hx b hb]

/-- Basis vector of `H8`. -/
private def basisH (q : HBasis) : HVec := fun b => if b = q then 1 else 0

/-- Shifted degree-2 multiplication on `H8`: `b_2(x, y) = (-1)^{|x|} m_2(x, y)`. -/
private def hB2Fun (x y : HVec) : HVec
  | .e0 => x .e0 * y .e0
  | .e1 => x .e1 * y .e1
  | .e2 => x .e2 * y .e2
  | .e3 => x .e3 * y .e3
  | .al => x .e1 * y .al + x .al * y .e0
  | .be => x .e2 * y .be - x .be * y .e1
  | .ga => x .e3 * y .ga - x .ga * y .e2
  | .de => x .e3 * y .de - x .de * y .e0

private def hB2Bilin : HVec →ₗ[ℂ] HVec →ₗ[ℂ] HVec where
  toFun x :=
    { toFun := hB2Fun x
      map_add' := fun y₁ y₂ => funext fun b => by cases b <;> dsimp [hB2Fun] <;> ring
      map_smul' := fun c y => funext fun b => by cases b <;> dsimp [hB2Fun] <;> ring }
  map_add' x₁ x₂ := LinearMap.ext fun y => funext fun b => by cases b <;> dsimp [hB2Fun] <;> ring
  map_smul' c x := LinearMap.ext fun y => funext fun b => by cases b <;> dsimp [hB2Fun] <;> ring

/-- Shifted degree-3 multiplication on `H8`: `b_3(ga, be, al) = -de`. -/
private def hB3Fun (x y z : HVec) : HVec
  | .de => -(x .ga * y .be * z .al)
  | _ => 0

private def hB3Mult : MultilinearMap ℂ (fun _ : Fin 3 => HVec) HVec where
  toFun v := hB3Fun (v 0) (v 1) (v 2)
  map_update_add' v i a₁ a₂ := funext fun b => by
    have h01 : (0 : Fin 3) ≠ 1 := Fin.ne_of_val_ne (by decide)
    have h02 : (0 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by decide)
    have h12 : (1 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by decide)
    cases b
    · change (0 : ℂ) = 0 + 0; ring
    · change (0 : ℂ) = 0 + 0; ring
    · change (0 : ℂ) = 0 + 0; ring
    · change (0 : ℂ) = 0 + 0; ring
    · change (0 : ℂ) = 0 + 0; ring
    · change (0 : ℂ) = 0 + 0; ring
    · change (0 : ℂ) = 0 + 0; ring
    · dsimp [hB3Fun]
      match i with
      | ⟨0, hlt⟩ =>
        have h0 : (⟨0, hlt⟩ : Fin 3) = 0 := rfl
        rw [h0, Function.update_self, Function.update_of_ne h01.symm,
          Function.update_of_ne h02.symm,
          Function.update_self, Function.update_of_ne h01.symm, Function.update_of_ne h02.symm,
          Function.update_self, Function.update_of_ne h01.symm, Function.update_of_ne h02.symm]
        change -((a₁ .ga + a₂ .ga) * v 1 .be * v 2 .al) =
          -(a₁ .ga * v 1 .be * v 2 .al) + -(a₂ .ga * v 1 .be * v 2 .al)
        ring
      | ⟨1, hlt⟩ =>
        have h1 : (⟨1, hlt⟩ : Fin 3) = 1 := rfl
        rw [h1, Function.update_of_ne h01, Function.update_self, Function.update_of_ne h12.symm,
          Function.update_of_ne h01, Function.update_self, Function.update_of_ne h12.symm,
          Function.update_of_ne h01, Function.update_self, Function.update_of_ne h12.symm]
        change -(v 0 .ga * (a₁ .be + a₂ .be) * v 2 .al) =
          -(v 0 .ga * a₁ .be * v 2 .al) + -(v 0 .ga * a₂ .be * v 2 .al)
        ring
      | ⟨2, hlt⟩ =>
        have h2 : (⟨2, hlt⟩ : Fin 3) = 2 := rfl
        rw [h2, Function.update_of_ne h02, Function.update_of_ne h12, Function.update_self,
          Function.update_of_ne h02, Function.update_of_ne h12, Function.update_self,
          Function.update_of_ne h02, Function.update_of_ne h12, Function.update_self]
        change -(v 0 .ga * v 1 .be * (a₁ .al + a₂ .al)) =
          -(v 0 .ga * v 1 .be * a₁ .al) + -(v 0 .ga * v 1 .be * a₂ .al)
        ring
  map_update_smul' v i c a := funext fun b => by
    have h01 : (0 : Fin 3) ≠ 1 := Fin.ne_of_val_ne (by decide)
    have h02 : (0 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by decide)
    have h12 : (1 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by decide)
    cases b
    · change (0 : ℂ) = c * 0; ring
    · change (0 : ℂ) = c * 0; ring
    · change (0 : ℂ) = c * 0; ring
    · change (0 : ℂ) = c * 0; ring
    · change (0 : ℂ) = c * 0; ring
    · change (0 : ℂ) = c * 0; ring
    · change (0 : ℂ) = c * 0; ring
    · dsimp [hB3Fun]
      match i with
      | ⟨0, hlt⟩ =>
        have h0 : (⟨0, hlt⟩ : Fin 3) = 0 := rfl
        rw [h0, Function.update_self, Function.update_of_ne h01.symm,
          Function.update_of_ne h02.symm,
          Function.update_self, Function.update_of_ne h01.symm, Function.update_of_ne h02.symm]
        change -((c * a .ga) * v 1 .be * v 2 .al) = c * -(a .ga * v 1 .be * v 2 .al)
        ring
      | ⟨1, hlt⟩ =>
        have h1 : (⟨1, hlt⟩ : Fin 3) = 1 := rfl
        rw [h1, Function.update_of_ne h01, Function.update_self, Function.update_of_ne h12.symm,
          Function.update_of_ne h01, Function.update_self, Function.update_of_ne h12.symm]
        change -(v 0 .ga * (c * a .be) * v 2 .al) = c * -(v 0 .ga * a .be * v 2 .al)
        ring
      | ⟨2, hlt⟩ =>
        have h2 : (⟨2, hlt⟩ : Fin 3) = 2 := rfl
        rw [h2, Function.update_of_ne h02, Function.update_of_ne h12, Function.update_self,
          Function.update_of_ne h02, Function.update_of_ne h12, Function.update_self]
        change -(v 0 .ga * v 1 .be * (c * a .al)) = c * -(v 0 .ga * v 1 .be * a .al)
        ring

/-- The minimal strictly unital `A_infty`-algebra `H8`. -/
noncomputable def H8 : GradedAInfData ℂ where
  V := HVec
  addCommGroup := inferInstance
  module := inferInstance
  gr := hGr
  b
    | 2 => bilinToMultilinear2 hB2Bilin
    | 3 => hB3Mult
    | _ => 0

private noncomputable instance : AddCommGroup H8.V := H8.addCommGroup
private noncomputable instance : Module ℂ H8.V := H8.module

private lemma h8_b2_apply (x y : H8.V) : H8.b 2 ![x, y] = hB2Fun x y := rfl
private lemma h8_b3_apply (x y z : H8.V) : H8.b 3 ![x, y, z] = hB3Fun x y z := rfl

private lemma h8_b_eq_zero {n : ℕ} (h2 : n ≠ 2) (h3 : n ≠ 3) : H8.b n = 0 := by
  match n with
  | 0 | 1 => rfl
  | 2 => exact absurd rfl h2
  | 3 => exact absurd rfl h3
  | _ + 4 => rfl

private lemma h8_coe_eval (f : DirectSum ℤ (fun i => H8.gr i)) (b : HBasis) :
    (DirectSum.coeAddMonoidHom H8.gr f) b = (f (hDeg b)).val b := by
  induction f using DirectSum.induction_on with
  | zero => rfl
  | of i x =>
    rw [DirectSum.coeAddMonoidHom_of]
    by_cases h : i = hDeg b
    · subst h; rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
      exact x.2 b (Ne.symm h)
  | add f g ihf ihg =>
    rw [map_add]
    change (DirectSum.coeAddMonoidHom H8.gr f) b + (DirectSum.coeAddMonoidHom H8.gr g) b =
      (f (hDeg b)).val b + (g (hDeg b)).val b
    rw [ihf, ihg]

private lemma h8_isInternal : DirectSum.IsInternal H8.gr := by
  constructor
  · intro f₁ f₂ hf
    apply DFinsupp.ext; intro d
    apply Subtype.ext; funext b
    by_cases hb : hDeg b = d
    · subst hb
      rw [← h8_coe_eval f₁ b, ← h8_coe_eval f₂ b, hf]
    · rw [(f₁ d).2 b hb, (f₂ d).2 b hb]
  · intro x
    let proj : ℤ → HVec := fun d b => if hDeg b = d then x b else 0
    have hproj : ∀ d, proj d ∈ H8.gr d := fun d b hb => if_neg hb
    refine ⟨DirectSum.of (fun i => H8.gr i) 0 ⟨proj 0, hproj 0⟩ +
      DirectSum.of (fun i => H8.gr i) 1 ⟨proj 1, hproj 1⟩ +
      DirectSum.of (fun i => H8.gr i) 3 ⟨proj 3, hproj 3⟩, ?_⟩
    funext b
    simp only [map_add, DirectSum.coeAddMonoidHom_of]
    change proj 0 b + proj 1 b + proj 3 b = x b
    cases b <;> simp [proj, hDeg]

private lemma koszul_mul_homog {d : ℤ} {x : HVec} (hx : x ∈ hGr d) (b : HBasis) :
    koszulSign ℂ [d] * x b = koszulSign ℂ [hDeg b] * x b := by
  by_cases h : hDeg b = d
  · rw [h]
  · rw [hx b h, mul_zero, mul_zero]

private lemma koszul2_mul_homog {d0 d1 : ℤ} {x0 x1 : HVec}
    (hx0 : x0 ∈ hGr d0) (hx1 : x1 ∈ hGr d1) (b0 b1 : HBasis) :
    koszulSign ℂ [d0, d1] * (x0 b0 * x1 b1) =
      koszulSign ℂ [hDeg b0, hDeg b1] * (x0 b0 * x1 b1) := by
  by_cases h0 : hDeg b0 = d0
  · by_cases h1 : hDeg b1 = d1
    · rw [h0, h1]
    · rw [hx1 b1 h1, mul_zero, mul_zero, mul_zero]
  · rw [hx0 b0 h0, zero_mul, mul_zero, mul_zero]

private lemma evalList_h8_zero_of_ne {xs : List H8.V} (h2 : xs.length ≠ 2) (h3 : xs.length ≠ 3) :
    evalList H8.b xs = 0 := by
  dsimp [evalList]
  rw [h8_b_eq_zero h2 h3]
  rfl

private lemma h8_mul_zero_of_deg {d0 d1 : ℤ} {x0 x1 : H8.V}
    (hx0 : x0 ∈ H8.gr d0) (hx1 : x1 ∈ H8.gr d1) (b0 b1 : HBasis)
    (h : hDeg b0 + hDeg b1 ≠ d0 + d1) :
    x0 b0 * x1 b1 = 0 := by
  by_cases h0 : hDeg b0 = d0
  · have h1 : hDeg b1 ≠ d1 := by omega
    rw [hx1 b1 h1, mul_zero]
  · rw [hx0 b0 h0, zero_mul]

private lemma h8_b_deg (n : ℕ) (hn : 1 ≤ n) (ds : Fin n → ℤ) (x : Fin n → H8.V)
    (hx : ∀ i, x i ∈ H8.gr (ds i)) :
    H8.b n x ∈ H8.gr ((∑ i, ds i) + 2 - (n : ℤ)) := by
  match n with
  | 0 => omega
  | 1 => exact (H8.gr _).zero_mem
  | 2 =>
    intro b hb
    have hsum : (∑ i : Fin 2, ds i) + 2 - ((2 : ℕ) : ℤ) = ds 0 + ds 1 := by
      simp [Fin.sum_univ_two]
    rw [hsum] at hb
    change hB2Fun (x 0) (x 1) b = 0
    cases b <;> dsimp [hB2Fun, hDeg] at hb ⊢
    · exact h8_mul_zero_of_deg (hx 0) (hx 1) .e0 .e0 (by dsimp [hDeg]; omega)
    · exact h8_mul_zero_of_deg (hx 0) (hx 1) .e1 .e1 (by dsimp [hDeg]; omega)
    · exact h8_mul_zero_of_deg (hx 0) (hx 1) .e2 .e2 (by dsimp [hDeg]; omega)
    · exact h8_mul_zero_of_deg (hx 0) (hx 1) .e3 .e3 (by dsimp [hDeg]; omega)
    · rw [h8_mul_zero_of_deg (hx 0) (hx 1) .e1 .al (by dsimp [hDeg]; omega),
        h8_mul_zero_of_deg (hx 0) (hx 1) .al .e0 (by dsimp [hDeg]; omega), add_zero]
    · rw [h8_mul_zero_of_deg (hx 0) (hx 1) .e2 .be (by dsimp [hDeg]; omega),
        h8_mul_zero_of_deg (hx 0) (hx 1) .be .e1 (by dsimp [hDeg]; omega), sub_zero]
    · rw [h8_mul_zero_of_deg (hx 0) (hx 1) .e3 .ga (by dsimp [hDeg]; omega),
        h8_mul_zero_of_deg (hx 0) (hx 1) .ga .e2 (by dsimp [hDeg]; omega), sub_zero]
    · rw [h8_mul_zero_of_deg (hx 0) (hx 1) .e3 .de (by dsimp [hDeg]; omega),
        h8_mul_zero_of_deg (hx 0) (hx 1) .de .e0 (by dsimp [hDeg]; omega), sub_zero]
  | 3 =>
    intro b hb
    have hsum : (∑ i : Fin 3, ds i) + 2 - ((3 : ℕ) : ℤ) = ds 0 + ds 1 + ds 2 - 1 := by
      simp [Fin.sum_univ_three]; omega
    rw [hsum] at hb
    change hB3Fun (x 0) (x 1) (x 2) b = 0
    cases b <;> dsimp [hB3Fun, hDeg] at hb ⊢
    by_cases h0 : ds 0 = 3
    · by_cases h1 : ds 1 = 1
      · have h2 : x 2 .al = 0 := hx 2 .al (by dsimp [hDeg]; omega)
        simp [h2]
      · have h1' : x 1 .be = 0 := hx 1 .be (by dsimp [hDeg]; omega)
        simp [h1']
    · have h0' : x 0 .ga = 0 := hx 0 .ga (by dsimp [hDeg]; omega)
      simp [h0']
  | _ + 4 => exact (H8.gr _).zero_mem

private lemma h8_stasheff_3 (ds : Fin 3 → ℤ) (x : Fin 3 → H8.V)
    (hx : ∀ i, x i ∈ H8.gr (ds i)) :
    stasheffAlgSum H8.b (List.ofFn ds) (List.ofFn x) = 0 := by
  have hb1 : ∀ a : H8.V, H8.b 1 ![a] = 0 := fun _ => rfl
  have hs : stasheffAlgSum H8.b (List.ofFn ds) (List.ofFn x) =
      H8.b 2 ![H8.b 2 ![x 0, x 1], x 2] +
        koszulSign ℂ [ds 0] • H8.b 2 ![x 0, H8.b 2 ![x 1, x 2]] := by
    simp [stasheffAlgSum, List.ofFn_succ, List.ofFn_zero, List.range_succ,
      koszulSign_nil, evalList_one, evalList_two, evalList_three, hb1,
      b3_zero_0, b3_zero_1, b3_zero_2]
  rw [hs]
  funext b
  change (hB2Fun (hB2Fun (x 0) (x 1)) (x 2)) b +
    koszulSign ℂ [ds 0] * (hB2Fun (x 0) (hB2Fun (x 1) (x 2))) b = 0
  have k0 := fun q => koszul_mul_homog (hx 0) q
  cases b <;> dsimp [hB2Fun]
  · calc x 0 .e0 * x 1 .e0 * x 2 .e0 + koszulSign ℂ [ds 0] * (x 0 .e0 * (x 1 .e0 * x 2 .e0))
        = x 0 .e0 * x 1 .e0 * x 2 .e0 + (koszulSign ℂ [ds 0] * x 0 .e0) * (x 1 .e0 * x 2 .e0) :=
          by ring
      _ = x 0 .e0 * x 1 .e0 * x 2 .e0 +
          (koszulSign ℂ [hDeg .e0] * x 0 .e0) * (x 1 .e0 * x 2 .e0) := by rw [k0 .e0]
      _ = 0 := by simp [hDeg, koszulSign]; ring
  · calc x 0 .e1 * x 1 .e1 * x 2 .e1 + koszulSign ℂ [ds 0] * (x 0 .e1 * (x 1 .e1 * x 2 .e1))
        = x 0 .e1 * x 1 .e1 * x 2 .e1 + (koszulSign ℂ [ds 0] * x 0 .e1) * (x 1 .e1 * x 2 .e1) :=
          by ring
      _ = x 0 .e1 * x 1 .e1 * x 2 .e1 +
          (koszulSign ℂ [hDeg .e1] * x 0 .e1) * (x 1 .e1 * x 2 .e1) := by rw [k0 .e1]
      _ = 0 := by simp [hDeg, koszulSign]; ring
  · calc x 0 .e2 * x 1 .e2 * x 2 .e2 + koszulSign ℂ [ds 0] * (x 0 .e2 * (x 1 .e2 * x 2 .e2))
        = x 0 .e2 * x 1 .e2 * x 2 .e2 + (koszulSign ℂ [ds 0] * x 0 .e2) * (x 1 .e2 * x 2 .e2) :=
          by ring
      _ = x 0 .e2 * x 1 .e2 * x 2 .e2 +
          (koszulSign ℂ [hDeg .e2] * x 0 .e2) * (x 1 .e2 * x 2 .e2) := by rw [k0 .e2]
      _ = 0 := by simp [hDeg, koszulSign]; ring
  · calc x 0 .e3 * x 1 .e3 * x 2 .e3 + koszulSign ℂ [ds 0] * (x 0 .e3 * (x 1 .e3 * x 2 .e3))
        = x 0 .e3 * x 1 .e3 * x 2 .e3 + (koszulSign ℂ [ds 0] * x 0 .e3) * (x 1 .e3 * x 2 .e3) :=
          by ring
      _ = x 0 .e3 * x 1 .e3 * x 2 .e3 +
          (koszulSign ℂ [hDeg .e3] * x 0 .e3) * (x 1 .e3 * x 2 .e3) := by rw [k0 .e3]
      _ = 0 := by simp [hDeg, koszulSign]; ring
  · calc (x 0 .e1 * x 1 .e1 * x 2 .al + (x 0 .e1 * x 1 .al + x 0 .al * x 1 .e0) * x 2 .e0) +
          koszulSign ℂ [ds 0] *
            (x 0 .e1 * (x 1 .e1 * x 2 .al + x 1 .al * x 2 .e0) + x 0 .al * (x 1 .e0 * x 2 .e0))
        = (x 0 .e1 * x 1 .e1 * x 2 .al + (x 0 .e1 * x 1 .al + x 0 .al * x 1 .e0) * x 2 .e0) +
          (koszulSign ℂ [ds 0] * x 0 .e1) * (x 1 .e1 * x 2 .al + x 1 .al * x 2 .e0) +
          (koszulSign ℂ [ds 0] * x 0 .al) * (x 1 .e0 * x 2 .e0) := by ring
      _ = (x 0 .e1 * x 1 .e1 * x 2 .al + (x 0 .e1 * x 1 .al + x 0 .al * x 1 .e0) * x 2 .e0) +
          (koszulSign ℂ [hDeg .e1] * x 0 .e1) * (x 1 .e1 * x 2 .al + x 1 .al * x 2 .e0) +
          (koszulSign ℂ [hDeg .al] * x 0 .al) * (x 1 .e0 * x 2 .e0) := by rw [k0 .e1, k0 .al]
      _ = 0 := by simp [hDeg, koszulSign]; ring
  · calc (x 0 .e2 * x 1 .e2 * x 2 .be - (x 0 .e2 * x 1 .be - x 0 .be * x 1 .e1) * x 2 .e1) +
          koszulSign ℂ [ds 0] *
            (x 0 .e2 * (x 1 .e2 * x 2 .be - x 1 .be * x 2 .e1) - x 0 .be * (x 1 .e1 * x 2 .e1))
        = (x 0 .e2 * x 1 .e2 * x 2 .be - (x 0 .e2 * x 1 .be - x 0 .be * x 1 .e1) * x 2 .e1) +
          (koszulSign ℂ [ds 0] * x 0 .e2) * (x 1 .e2 * x 2 .be - x 1 .be * x 2 .e1) -
          (koszulSign ℂ [ds 0] * x 0 .be) * (x 1 .e1 * x 2 .e1) := by ring
      _ = (x 0 .e2 * x 1 .e2 * x 2 .be - (x 0 .e2 * x 1 .be - x 0 .be * x 1 .e1) * x 2 .e1) +
          (koszulSign ℂ [hDeg .e2] * x 0 .e2) * (x 1 .e2 * x 2 .be - x 1 .be * x 2 .e1) -
          (koszulSign ℂ [hDeg .be] * x 0 .be) * (x 1 .e1 * x 2 .e1) := by rw [k0 .e2, k0 .be]
      _ = 0 := by simp [hDeg, koszulSign]; ring
  · calc (x 0 .e3 * x 1 .e3 * x 2 .ga - (x 0 .e3 * x 1 .ga - x 0 .ga * x 1 .e2) * x 2 .e2) +
          koszulSign ℂ [ds 0] *
            (x 0 .e3 * (x 1 .e3 * x 2 .ga - x 1 .ga * x 2 .e2) - x 0 .ga * (x 1 .e2 * x 2 .e2))
        = (x 0 .e3 * x 1 .e3 * x 2 .ga - (x 0 .e3 * x 1 .ga - x 0 .ga * x 1 .e2) * x 2 .e2) +
          (koszulSign ℂ [ds 0] * x 0 .e3) * (x 1 .e3 * x 2 .ga - x 1 .ga * x 2 .e2) -
          (koszulSign ℂ [ds 0] * x 0 .ga) * (x 1 .e2 * x 2 .e2) := by ring
      _ = (x 0 .e3 * x 1 .e3 * x 2 .ga - (x 0 .e3 * x 1 .ga - x 0 .ga * x 1 .e2) * x 2 .e2) +
          (koszulSign ℂ [hDeg .e3] * x 0 .e3) * (x 1 .e3 * x 2 .ga - x 1 .ga * x 2 .e2) -
          (koszulSign ℂ [hDeg .ga] * x 0 .ga) * (x 1 .e2 * x 2 .e2) := by rw [k0 .e3, k0 .ga]
      _ = 0 := by simp [hDeg, koszulSign]; ring
  · calc (x 0 .e3 * x 1 .e3 * x 2 .de - (x 0 .e3 * x 1 .de - x 0 .de * x 1 .e0) * x 2 .e0) +
          koszulSign ℂ [ds 0] *
            (x 0 .e3 * (x 1 .e3 * x 2 .de - x 1 .de * x 2 .e0) - x 0 .de * (x 1 .e0 * x 2 .e0))
        = (x 0 .e3 * x 1 .e3 * x 2 .de - (x 0 .e3 * x 1 .de - x 0 .de * x 1 .e0) * x 2 .e0) +
          (koszulSign ℂ [ds 0] * x 0 .e3) * (x 1 .e3 * x 2 .de - x 1 .de * x 2 .e0) -
          (koszulSign ℂ [ds 0] * x 0 .de) * (x 1 .e0 * x 2 .e0) := by ring
      _ = (x 0 .e3 * x 1 .e3 * x 2 .de - (x 0 .e3 * x 1 .de - x 0 .de * x 1 .e0) * x 2 .e0) +
          (koszulSign ℂ [hDeg .e3] * x 0 .e3) * (x 1 .e3 * x 2 .de - x 1 .de * x 2 .e0) -
          (koszulSign ℂ [hDeg .de] * x 0 .de) * (x 1 .e0 * x 2 .e0) := by rw [k0 .e3, k0 .de]
      _ = 0 := by simp [hDeg, koszulSign]; ring

private lemma h8_stasheff_4 (ds : Fin 4 → ℤ) (x : Fin 4 → H8.V)
    (hx : ∀ i, x i ∈ H8.gr (ds i)) :
    stasheffAlgSum H8.b (List.ofFn ds) (List.ofFn x) = 0 := by
  have hb1 : ∀ a : H8.V, evalList H8.b [a] = 0 := fun _ => rfl
  have hb4 : ∀ a b c d : H8.V, evalList H8.b [a, b, c, d] = 0 := fun _ _ _ _ => rfl
  have hs : stasheffAlgSum H8.b (List.ofFn ds) (List.ofFn x) =
      H8.b 3 ![H8.b 2 ![x 0, x 1], x 2, x 3] +
      H8.b 2 ![H8.b 3 ![x 0, x 1, x 2], x 3] +
      (koszulSign ℂ [ds 0] • H8.b 3 ![x 0, H8.b 2 ![x 1, x 2], x 3] +
        koszulSign ℂ [ds 0] • H8.b 2 ![x 0, H8.b 3 ![x 1, x 2, x 3]]) +
      koszulSign ℂ [ds 0, ds 1] • H8.b 3 ![x 0, x 1, H8.b 2 ![x 2, x 3]] := by
    simp [stasheffAlgSum, List.ofFn_succ, List.ofFn_zero, List.range_succ,
      koszulSign_nil, hb1, hb4, evalList_two, evalList_three, add_assoc]
  rw [hs]
  funext b
  change (hB3Fun (hB2Fun (x 0) (x 1)) (x 2) (x 3)) b +
    (hB2Fun (hB3Fun (x 0) (x 1) (x 2)) (x 3)) b +
    (koszulSign ℂ [ds 0] * (hB3Fun (x 0) (hB2Fun (x 1) (x 2)) (x 3)) b +
      koszulSign ℂ [ds 0] * (hB2Fun (x 0) (hB3Fun (x 1) (x 2) (x 3))) b) +
    koszulSign ℂ [ds 0, ds 1] * (hB3Fun (x 0) (x 1) (hB2Fun (x 2) (x 3))) b = 0
  cases b
  · dsimp [hB2Fun, hB3Fun]; ring
  · dsimp [hB2Fun, hB3Fun]; ring
  · dsimp [hB2Fun, hB3Fun]; ring
  · dsimp [hB2Fun, hB3Fun]; ring
  · dsimp [hB2Fun, hB3Fun]; ring
  · dsimp [hB2Fun, hB3Fun]; ring
  · dsimp [hB2Fun, hB3Fun]; ring
  · dsimp [hB2Fun, hB3Fun]
    have k0 := fun q => koszul_mul_homog (hx 0) q
    have k01 := fun q0 q1 => koszul2_mul_homog (hx 0) (hx 1) q0 q1
    calc -((x 0 .e3 * x 1 .ga - x 0 .ga * x 1 .e2) * x 2 .be * x 3 .al) +
          (0 * x 3 .de - -(x 0 .ga * x 1 .be * x 2 .al) * x 3 .e0) +
          (koszulSign ℂ [ds 0] * -(x 0 .ga * (x 1 .e2 * x 2 .be - x 1 .be * x 2 .e1) * x 3 .al) +
            koszulSign ℂ [ds 0] * (x 0 .e3 * -(x 1 .ga * x 2 .be * x 3 .al) - x 0 .de * 0)) +
          koszulSign ℂ [ds 0, ds 1] * -(x 0 .ga * x 1 .be * (x 2 .e1 * x 3 .al + x 2 .al * x 3 .e0))
        = -((x 0 .e3 * x 1 .ga - x 0 .ga * x 1 .e2) * x 2 .be * x 3 .al) +
          x 0 .ga * x 1 .be * x 2 .al * x 3 .e0 -
          (koszulSign ℂ [ds 0] * x 0 .ga) * ((x 1 .e2 * x 2 .be - x 1 .be * x 2 .e1) * x 3 .al) -
          (koszulSign ℂ [ds 0] * x 0 .e3) * (x 1 .ga * x 2 .be * x 3 .al) -
          (koszulSign ℂ [ds 0, ds 1] * (x 0 .ga * x 1 .be)) *
            (x 2 .e1 * x 3 .al + x 2 .al * x 3 .e0) := by ring
      _ = -((x 0 .e3 * x 1 .ga - x 0 .ga * x 1 .e2) * x 2 .be * x 3 .al) +
          x 0 .ga * x 1 .be * x 2 .al * x 3 .e0 -
          (koszulSign ℂ [hDeg .ga] * x 0 .ga) * ((x 1 .e2 * x 2 .be -
            x 1 .be * x 2 .e1) * x 3 .al) -
          (koszulSign ℂ [hDeg .e3] * x 0 .e3) * (x 1 .ga * x 2 .be * x 3 .al) -
          (koszulSign ℂ [hDeg .ga, hDeg .be] * (x 0 .ga * x 1 .be)) *
            (x 2 .e1 * x 3 .al + x 2 .al * x 3 .e0) := by rw [k0 .ga, k0 .e3, k01 .ga .be]
      _ = 0 := by simp [hDeg, koszulSign]; ring

private lemma evalList_h8_len3_vals (l : List H8.V) (hl : l.length = 3) :
    (evalList H8.b l) .ga = 0 ∧ (evalList H8.b l) .be = 0 ∧ (evalList H8.b l) .al = 0 := by
  match l, hl with
  | [a, b, c], _ => exact ⟨rfl, rfl, rfl⟩

private lemma evalList_h8_len3_zero (l : List H8.V) (hl : l.length = 3)
    (r : ℕ) (hr : r < l.length)
    (h0 : (l.get ⟨r, hr⟩) .ga = 0 ∧ (l.get ⟨r, hr⟩) .be = 0 ∧ (l.get ⟨r, hr⟩) .al = 0) :
    evalList H8.b l = 0 := by
  match l, hl with
  | [a, b, c], _ =>
    funext q
    change hB3Fun a b c q = 0
    cases q
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · dsimp [hB3Fun]
      have hr3 : r < 3 := by simpa using hr
      interval_cases r
      · dsimp [List.get] at h0; simp [h0.1]
      · dsimp [List.get] at h0; simp [h0.2.1]
      · dsimp [List.get] at h0; simp [h0.2.2]

private lemma h8_stasheff_ge5 (n : ℕ) (hn : 5 ≤ n) (ds : Fin n → ℤ) (x : Fin n → H8.V) :
    stasheffAlgSum H8.b (List.ofFn ds) (List.ofFn x) = 0 := by
  dsimp [stasheffAlgSum]
  apply List.sum_eq_zero
  intro v hv
  rcases List.mem_map.mp hv with ⟨r, hr, rfl⟩
  have hrl : r < n := by simpa [List.length_ofFn] using List.mem_range.mp hr
  apply List.sum_eq_zero
  intro w hw
  rcases List.mem_map.mp hw with ⟨s0, hs0, rfl⟩
  have hs0l : s0 < n - r := by simpa [List.length_ofFn] using List.mem_range.mp hs0
  set xs := List.ofFn x
  have hlen : xs.length = n := List.length_ofFn
  set inner := (xs.drop r).take (s0 + 1)
  have hinner_len : inner.length = s0 + 1 := by
    simp [inner, List.length_take, List.length_drop, hlen]; omega
  set outer := xs.take r ++ [evalList H8.b inner] ++ xs.drop (r + (s0 + 1))
  have houter_len : outer.length = n - s0 := by
    simp [outer, List.length_take, List.length_drop, hlen]; omega
  suffices h0 : evalList H8.b outer = 0 by rw [h0, smul_zero]
  by_cases hs : s0 + 1 = 2 ∨ s0 + 1 = 3
  · rcases hs with hs2 | hs3
    · apply evalList_h8_zero_of_ne <;> omega
    · by_cases hn5 : n = 5
      · have hr_lt : r < outer.length := by omega
        apply evalList_h8_len3_zero outer (by omega) r hr_lt
        have hget : outer.get ⟨r, hr_lt⟩ = evalList H8.b inner := by
          simp [outer, List.length_take, hlen, Nat.min_eq_left (by omega : r ≤ n)]
        rw [hget]
        exact evalList_h8_len3_vals inner (by omega)
      · apply evalList_h8_zero_of_ne <;> omega
  · have hinner0 : evalList H8.b inner = 0 := by
      apply evalList_h8_zero_of_ne <;> omega
    dsimp [evalList]
    have hr_lt : r < outer.length := by omega
    apply (H8.b outer.length).map_coord_zero ⟨r, hr_lt⟩
    simp [outer, hinner0, List.length_take, hlen, Nat.min_eq_left (by omega : r ≤ n)]

private lemma h8_isAInfAlg : IsAInfAlg H8 := by
  refine ⟨h8_isInternal, rfl, h8_b_deg, ?_⟩
  intro n hn ds x hx
  match n with
  | 0 => omega
  | 1 =>
    simp [stasheffAlgSum, List.ofFn_succ, List.ofFn_zero, evalList_one]; right; rfl
  | 2 =>
    have hb1 : ∀ a : H8.V, H8.b 1 ![a] = 0 := fun _ => rfl
    simp [stasheffAlgSum, List.ofFn_succ, List.ofFn_zero, List.range_succ,
      evalList_one, evalList_two, hb1, b2_zero_left, b2_zero_right]
  | 3 => exact h8_stasheff_3 ds x hx
  | 4 => exact h8_stasheff_4 ds x hx
  | n + 5 => exact h8_stasheff_ge5 (n + 5) (by omega) ds x

private lemma h8_isMinimal : IsMinimal H8 := rfl

private def hUnit : HVec
  | .e0 | .e1 | .e2 | .e3 => 1
  | _ => 0

private lemma h8_isStrictlyUnital : IsStrictlyUnital H8 := by
  refine ⟨hUnit, fun b hb => by cases b <;> simp_all [hDeg, hUnit], rfl, ?_, ?_⟩
  · intro d x hx
    constructor
    · funext b
      change hB2Fun hUnit x b = x b
      cases b <;> dsimp [hB2Fun, hUnit] <;> ring
    · funext b
      by_cases hb : hDeg b = d
      · subst hb
        change hB2Fun x hUnit b = intSign ℂ (hDeg b) * x b
        cases b <;> dsimp [hB2Fun, hUnit, intSign, hDeg] <;> ring
      · have hxb : x b = 0 := hx b hb
        change hB2Fun x hUnit b = intSign ℂ d * x b
        cases b <;> dsimp [hB2Fun, hUnit] <;> simp [hxb]
  · intro n hn x i hi
    match n with
    | 0 | 1 | 2 => omega
    | 3 =>
      funext b
      change hB3Fun (x 0) (x 1) (x 2) b = 0
      cases b
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · dsimp [hB3Fun]
        match i with
        | ⟨0, _⟩ => have h0 : x 0 = hUnit := hi; rw [h0]; simp [hUnit]
        | ⟨1, _⟩ => have h1 : x 1 = hUnit := hi; rw [h1]; simp [hUnit]
        | ⟨2, _⟩ => have h2 : x 2 = hUnit := hi; rw [h2]; simp [hUnit]
    | _ + 4 => rfl

private lemma h8_vanishesOn012 : VanishesOn012 H8 := by
  intro n hn ds x hx
  match n with
  | 0 | 1 | 2 => omega
  | 3 =>
    funext b
    change hB3Fun (x 0) (x 1) (x 2) b = 0
    cases b <;> dsimp [hB3Fun]
    have h0 : x 0 .ga = 0 := (hx 0).2.2 .ga (by dsimp [hDeg]; have := (hx 0).2.1; omega)
    simp [h0]
  | _ + 4 => rfl

private lemma h8_vanishesOnGe1 : VanishesOnGe1 H8 := by
  intro n hn ds x hx
  match n with
  | 0 | 1 | 2 => omega
  | 3 =>
    funext b
    change hB3Fun (x 0) (x 1) (x 2) b = 0
    cases b <;> dsimp [hB3Fun]
    have h2 : x 2 .al = 0 := (hx 2).2 .al (by dsimp [hDeg]; have := (hx 2).1; omega)
    simp [h2]
  | _ + 4 => rfl

private lemma h8_not_massey : ¬ MasseyVanishes H8 := by
  intro hM
  have hga : IsCocycle H8 3 (basisH .ga) :=
    ⟨fun b hb => by cases b <;> simp_all [hDeg, basisH], rfl⟩
  have hbe : IsCocycle H8 1 (basisH .be) :=
    ⟨fun b hb => by cases b <;> simp_all [hDeg, basisH], rfl⟩
  have hal : IsCocycle H8 0 (basisH .al) :=
    ⟨fun b hb => by cases b <;> simp_all [hDeg, basisH], rfl⟩
  have hu : ∃ u ∈ H8.gr 3, H8.b 1 ![u] = H8.b 2 ![basisH .ga, basisH .be] :=
    ⟨0, (H8.gr 3).zero_mem, funext fun b => by
      change (0 : ℂ) = hB2Fun (basisH .ga) (basisH .be) b
      cases b <;> dsimp [hB2Fun, basisH] <;> ring⟩
  have hv : ∃ v ∈ H8.gr 0, H8.b 1 ![v] = H8.b 2 ![basisH .be, basisH .al] :=
    ⟨0, (H8.gr 0).zero_mem, funext fun b => by
      change (0 : ℂ) = hB2Fun (basisH .be) (basisH .al) b
      cases b <;> dsimp [hB2Fun, basisH] <;> ring⟩
  rcases hM (basisH .ga) (basisH .be) (basisH .al) hga hbe hal hu hv with
    ⟨u, _, v, _, _, _, _, t, _, ht⟩
  have hde := congrArg (fun f : HVec => f .de) ht
  change (0 : ℂ) = (hB3Fun (basisH .ga) (basisH .be) (basisH .al) .de -
    hB2Fun u (basisH .al) .de) - hB2Fun (basisH .ga) v .de at hde
  dsimp [hB3Fun, hB2Fun, basisH] at hde
  norm_num at hde

private lemma h8_not_formal : ¬ IsFormalAInf H8 :=
  not_isFormalAInf_of_not_massey h8_not_massey

end CounterexampleH8

section CounterexampleAlg

/-- The 6 vertices of the quiver `v1 → v2 → u1 → u2 → v3` and `v2 → w`. -/
inductive Vertex : Type
  | v1 | v2 | u1 | u2 | v3 | w
  deriving DecidableEq

/-- The 13 nonzero basis paths of `Alg13 = ℂQ / ⟨ba, cb⟩`. -/
inductive BPath : Type
  | v1 | v2 | u1 | u2 | v3 | w
  | e | a | f | b | c
  | ae | fe
  deriving DecidableEq

private def bpathList : List BPath :=
  [.v1, .v2, .u1, .u2, .v3, .w, .e, .a, .f, .b, .c, .ae, .fe]

instance : Fintype BPath where
  elems := ⟨bpathList, by decide⟩
  complete x := by cases x <;> decide

private def pathSrc : BPath → Vertex
  | .v1 => .v1 | .v2 => .v2 | .u1 => .u1 | .u2 => .u2 | .v3 => .v3 | .w => .w
  | .e => .v1 | .a => .v2 | .f => .v2 | .b => .u1 | .c => .u2
  | .ae => .v1 | .fe => .v1

private def pathTgt : BPath → Vertex
  | .v1 => .v1 | .v2 => .v2 | .u1 => .u1 | .u2 => .u2 | .v3 => .v3 | .w => .w
  | .e => .v2 | .a => .u1 | .f => .w | .b => .u2 | .c => .v3
  | .ae => .u1 | .fe => .w

/-- The 13-dimensional monomial algebra `ℂQ / ⟨ba, cb⟩`. -/
structure Alg13 : Type where
  val : BPath → ℂ

private lemma alg13_ext {x y : Alg13} (h : ∀ p, x.val p = y.val p) : x = y := by
  cases x; cases y; congr; funext p; exact h p

private def algMul (x y : Alg13) : Alg13 :=
  ⟨fun
    | .v1 => x.val .v1 * y.val .v1
    | .v2 => x.val .v2 * y.val .v2
    | .u1 => x.val .u1 * y.val .u1
    | .u2 => x.val .u2 * y.val .u2
    | .v3 => x.val .v3 * y.val .v3
    | .w  => x.val .w  * y.val .w
    | .e  => x.val .v2 * y.val .e  + x.val .e  * y.val .v1
    | .a  => x.val .u1 * y.val .a  + x.val .a  * y.val .v2
    | .f  => x.val .w  * y.val .f  + x.val .f  * y.val .v2
    | .b  => x.val .u2 * y.val .b  + x.val .b  * y.val .u1
    | .c  => x.val .v3 * y.val .c  + x.val .c  * y.val .u2
    | .ae => x.val .u1 * y.val .ae + x.val .a  * y.val .e + x.val .ae * y.val .v1
    | .fe => x.val .w  * y.val .fe + x.val .f  * y.val .e + x.val .fe * y.val .v1⟩

private def algOne : Alg13 :=
  ⟨fun
    | .v1 | .v2 | .u1 | .u2 | .v3 | .w => 1
    | _ => 0⟩

instance : AddCommGroup Alg13 where
  add x y := ⟨fun p => x.val p + y.val p⟩
  zero := ⟨fun _ => 0⟩
  neg x := ⟨fun p => -x.val p⟩
  sub x y := ⟨fun p => x.val p - y.val p⟩
  nsmul n x := ⟨fun p => n • x.val p⟩
  zsmul z x := ⟨fun p => z • x.val p⟩
  add_assoc _ _ _ := alg13_ext fun _ => add_assoc _ _ _
  zero_add _ := alg13_ext fun _ => zero_add _
  add_zero _ := alg13_ext fun _ => add_zero _
  nsmul_zero _ := alg13_ext fun _ => zero_nsmul _
  nsmul_succ _ _ := alg13_ext fun _ => succ_nsmul _ _
  zsmul_zero' _ := alg13_ext fun _ => zero_zsmul _
  zsmul_succ' _ _ := alg13_ext fun _ => SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := alg13_ext fun _ => SubNegMonoid.zsmul_neg' _ _
  sub_eq_add_neg _ _ := alg13_ext fun _ => sub_eq_add_neg _ _
  neg_add_cancel _ := alg13_ext fun _ => neg_add_cancel _
  add_comm _ _ := alg13_ext fun _ => add_comm _ _

private lemma alg13_add_val (x y : Alg13) (p : BPath) : (x + y).val p = x.val p + y.val p := rfl
private lemma alg13_zero_val (p : BPath) : (0 : Alg13).val p = 0 := rfl

instance : Ring Alg13 where
  mul := algMul
  one := algOne
  mul_assoc x y z := alg13_ext fun p => by
    show (algMul (algMul x y) z).val p = (algMul x (algMul y z)).val p
    cases p <;> dsimp [algMul] <;> ring
  one_mul x := alg13_ext fun p => by
    show (algMul algOne x).val p = x.val p
    cases p <;> dsimp [algMul, algOne] <;> ring
  mul_one x := alg13_ext fun p => by
    show (algMul x algOne).val p = x.val p
    cases p <;> dsimp [algMul, algOne] <;> ring
  left_distrib x y z := alg13_ext fun p => by
    show (algMul x (y + z)).val p = (algMul x y).val p + (algMul x z).val p
    cases p <;> dsimp [algMul, alg13_add_val] <;> ring
  right_distrib x y z := alg13_ext fun p => by
    show (algMul (x + y) z).val p = (algMul x z).val p + (algMul y z).val p
    cases p <;> dsimp [algMul, alg13_add_val] <;> ring
  zero_mul x := alg13_ext fun p => by
    show (algMul 0 x).val p = 0
    cases p <;> dsimp [algMul, alg13_zero_val] <;> ring
  mul_zero x := alg13_ext fun p => by
    show (algMul x 0).val p = 0
    cases p <;> dsimp [algMul, alg13_zero_val] <;> ring

private lemma alg13_mul_val (x y : Alg13) (p : BPath) : (x * y).val p = (algMul x y).val p := rfl
private lemma alg13_one_val (p : BPath) : (1 : Alg13).val p = algOne.val p := rfl

instance : Module ℂ Alg13 where
  smul c x := ⟨fun p => c * x.val p⟩
  one_smul _ := alg13_ext fun _ => one_mul _
  mul_smul _ _ _ := alg13_ext fun _ => mul_assoc _ _ _
  smul_zero _ := alg13_ext fun _ => mul_zero _
  smul_add _ _ _ := alg13_ext fun _ => mul_add _ _ _
  add_smul _ _ _ := alg13_ext fun _ => add_mul _ _ _
  zero_smul _ := alg13_ext fun _ => zero_mul _

private lemma alg13_smul_val (c : ℂ) (x : Alg13) (p : BPath) : (c • x).val p = c * x.val p := rfl

instance : Algebra ℂ Alg13 where
  algebraMap :=
    { toFun := fun c => c • (1 : Alg13)
      map_one' := alg13_ext fun p => by
        simp only [alg13_smul_val, alg13_one_val]
        cases p <;> dsimp [algOne] <;> ring
      map_mul' := fun c₁ c₂ => alg13_ext fun p => by
        simp only [alg13_mul_val, alg13_smul_val, alg13_one_val]
        cases p <;> dsimp [algMul, alg13_smul_val, alg13_one_val, algOne] <;> ring
      map_zero' := alg13_ext fun p => by
        simp only [alg13_smul_val, alg13_one_val, alg13_zero_val]
        cases p <;> dsimp [algOne] <;> ring
      map_add' := fun c₁ c₂ => alg13_ext fun p => by
        simp only [alg13_add_val, alg13_smul_val, alg13_one_val]
        cases p <;> dsimp [algOne] <;> ring }
  commutes' c x := alg13_ext fun p => by
    change ((c • (1 : Alg13)) * x).val p = (x * (c • (1 : Alg13))).val p
    simp only [alg13_mul_val]
    cases p <;> dsimp [algMul, alg13_smul_val, alg13_one_val, algOne] <;> ring
  smul_def' c x := alg13_ext fun p => by
    change (c • x).val p = ((c • (1 : Alg13)) * x).val p
    simp only [alg13_mul_val, alg13_smul_val]
    cases p <;> dsimp [algMul, alg13_smul_val, alg13_one_val, algOne] <;> ring

private def alg13Equiv : Alg13 ≃ₗ[ℂ] (BPath → ℂ) where
  toFun := Alg13.val
  invFun := Alg13.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : FiniteDimensional ℂ Alg13 :=
  Module.Finite.equiv alg13Equiv.symm

/-- Basis path element of `Alg13`. -/
private def basisP (q : BPath) : Alg13 :=
  ⟨fun p => if p = q then 1 else 0⟩

private def vertexPath : Vertex → BPath
  | .v1 => .v1 | .v2 => .v2 | .u1 => .u1 | .u2 => .u2 | .v3 => .v3 | .w => .w

private def vertexIdem (v : Vertex) : Alg13 := basisP (vertexPath v)

private lemma vertexIdem_mul_self (v : Vertex) : vertexIdem v * vertexIdem v = vertexIdem v := by
  apply alg13_ext; intro p
  rw [alg13_mul_val]
  cases v <;> cases p <;> dsimp [vertexIdem, vertexPath, basisP, algMul] <;> ring

private lemma mul_vertexIdem_val (x : Alg13) (v : Vertex) (p : BPath) :
    (x * vertexIdem v).val p = if pathSrc p = v then x.val p else 0 := by
  rw [alg13_mul_val]
  cases v <;> cases p <;> dsimp [vertexIdem, vertexPath, basisP, pathSrc, algMul] <;> simp

private lemma vertexIdem_mul_val (v : Vertex) (x : Alg13) (p : BPath) :
    (vertexIdem v * x).val p = if pathTgt p = v then x.val p else 0 := by
  rw [alg13_mul_val]
  cases v <;> cases p <;> dsimp [vertexIdem, vertexPath, basisP, pathTgt, algMul] <;> simp

/-- Indecomposable left projective `Alg13`-module `P(v) = Alg13 * e_v`. -/
def PMod (v : Vertex) : Type := { x : Alg13 // x * vertexIdem v = x }

private lemma pmod_ext {v : Vertex} {x y : PMod v} (h : ∀ p, x.val.val p = y.val.val p) :
    x = y := Subtype.ext (alg13_ext h)

instance (v : Vertex) : AddCommGroup (PMod v) where
  add x y := ⟨x.val + y.val, by rw [add_mul, x.2, y.2]⟩
  zero := ⟨0, zero_mul _⟩
  neg x := ⟨-x.val, by rw [neg_mul, x.2]⟩
  sub x y := ⟨x.val - y.val, by rw [sub_mul, x.2, y.2]⟩
  nsmul n x := ⟨n • x.val, by rw [smul_mul_assoc, x.2]⟩
  zsmul z x := ⟨z • x.val, by rw [smul_mul_assoc, x.2]⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  nsmul_zero _ := Subtype.ext (zero_nsmul _)
  nsmul_succ _ _ := Subtype.ext (succ_nsmul _ _)
  zsmul_zero' _ := Subtype.ext (zero_zsmul _)
  zsmul_succ' _ _ := Subtype.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Subtype.ext (SubNegMonoid.zsmul_neg' _ _)
  sub_eq_add_neg _ _ := Subtype.ext (sub_eq_add_neg _ _)
  neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
  add_comm _ _ := Subtype.ext (add_comm _ _)

instance (v : Vertex) : Module Alg13 (PMod v) where
  smul a x := ⟨a * x.val, by rw [mul_assoc, x.2]⟩
  one_smul _ := Subtype.ext (one_mul _)
  mul_smul _ _ _ := Subtype.ext (mul_assoc _ _ _)
  smul_zero _ := Subtype.ext (mul_zero _)
  smul_add _ _ _ := Subtype.ext (mul_add _ _ _)
  add_smul _ _ _ := Subtype.ext (add_mul _ _ _)
  zero_smul _ := Subtype.ext (zero_mul _)

instance (v : Vertex) : Module.Projective Alg13 (PMod v) := by
  let i : PMod v →ₗ[Alg13] Alg13 :=
    { toFun := Subtype.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let r : Alg13 →ₗ[Alg13] PMod v :=
    { toFun := fun x => ⟨x * vertexIdem v, by rw [mul_assoc, vertexIdem_mul_self]⟩
      map_add' := fun x y => Subtype.ext (add_mul x y _)
      map_smul' := fun a x => Subtype.ext (mul_assoc a x _) }
  exact Module.Projective.of_split i r (LinearMap.ext fun x => Subtype.ext x.2)

private lemma pmod_val_eq_zero {v : Vertex} (x : PMod v) {p : BPath} (hp : pathSrc p ≠ v) :
    x.val.val p = 0 := by
  have h := congrArg (fun z : Alg13 => z.val p) x.2
  rw [mul_vertexIdem_val, if_neg hp] at h
  exact h.symm

/-- Canonical generator `e_v ∈ PMod v`. -/
private def pGen (v : Vertex) : PMod v := ⟨vertexIdem v, vertexIdem_mul_self v⟩

/-- Right-multiplication by a path `q` gives `PMod u →ₗ[Alg13] PMod v`. -/
private def rmulMap (q : BPath) (u v : Vertex) (_hu : pathTgt q = u) (hv : pathSrc q = v) :
    PMod u →ₗ[Alg13] PMod v where
  toFun x := ⟨x.val * basisP q, by
    rw [mul_assoc]
    congr 1
    subst hv
    apply alg13_ext; intro p
    rw [mul_vertexIdem_val]
    cases q <;> cases p <;> simp [basisP, pathSrc]⟩
  map_add' x y := Subtype.ext (add_mul x.val y.val _)
  map_smul' a x := Subtype.ext (mul_assoc a x.val _)

private lemma hom_pmod_apply {u v : Vertex} (f : PMod u →ₗ[Alg13] PMod v) (x : PMod u) :
    (f x).val = x.val * (f (pGen u)).val := by
  have hx : x = x.val • pGen u := Subtype.ext x.2.symm
  conv_lhs => rw [hx, f.map_smul]
  rfl

private lemma hom_pmod_gen_supp {u v : Vertex} (f : PMod u →ₗ[Alg13] PMod v) (q : BPath)
    (h : pathTgt q ≠ u ∨ pathSrc q ≠ v) :
    (f (pGen u)).val.val q = 0 := by
  rcases h with ht | hs
  · have h1 : pGen u = vertexIdem u • pGen u := Subtype.ext (vertexIdem_mul_self u).symm
    have h2 : f (pGen u) = vertexIdem u • f (pGen u) := by
      conv_lhs => rw [h1, f.map_smul]
    have h3 := congrArg (fun z : PMod v => z.val.val q) h2
    change (f (pGen u)).val.val q = (vertexIdem u * (f (pGen u)).val).val q at h3
    rw [vertexIdem_mul_val, if_neg ht] at h3
    exact h3
  · exact pmod_val_eq_zero (f (pGen u)) hs

/-- The 6-dimensional left `Alg13`-module `M6 = M_0 ⊕ S(v1) ⊕ S(v2) ⊕ S(v3)`. -/
structure M6 : Type where
  m00 : ℂ
  m01 : ℂ
  m02 : ℂ
  m1 : ℂ
  m2 : ℂ
  m3 : ℂ

private lemma m6_ext {x y : M6}
    (h00 : x.m00 = y.m00) (h01 : x.m01 = y.m01) (h02 : x.m02 = y.m02)
    (h1 : x.m1 = y.m1) (h2 : x.m2 = y.m2) (h3 : x.m3 = y.m3) : x = y := by
  cases x; cases y; congr

instance : AddCommGroup M6 where
  add x y := ⟨x.m00 + y.m00, x.m01 + y.m01, x.m02 + y.m02, x.m1 + y.m1, x.m2 + y.m2, x.m3 + y.m3⟩
  zero := ⟨0, 0, 0, 0, 0, 0⟩
  neg x := ⟨-x.m00, -x.m01, -x.m02, -x.m1, -x.m2, -x.m3⟩
  sub x y := ⟨x.m00 - y.m00, x.m01 - y.m01, x.m02 - y.m02, x.m1 - y.m1, x.m2 - y.m2, x.m3 - y.m3⟩
  nsmul n x := ⟨n • x.m00, n • x.m01, n • x.m02, n • x.m1, n • x.m2, n • x.m3⟩
  zsmul z x := ⟨z • x.m00, z • x.m01, z • x.m02, z • x.m1, z • x.m2, z • x.m3⟩
  add_assoc _ _ _ := m6_ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
    (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := m6_ext (zero_add _) (zero_add _) (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := m6_ext (add_zero _) (add_zero _) (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  nsmul_zero _ := m6_ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
    (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := m6_ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
    (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := m6_ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
    (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := m6_ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
    (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
    (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := m6_ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
    (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
    (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  sub_eq_add_neg _ _ := m6_ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
    (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  neg_add_cancel _ := m6_ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
    (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := m6_ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
    (add_comm _ _) (add_comm _ _) (add_comm _ _)

instance : Module ℂ M6 where
  smul c x := ⟨c * x.m00, c * x.m01, c * x.m02, c * x.m1, c * x.m2, c * x.m3⟩
  one_smul _ := m6_ext (one_mul _) (one_mul _) (one_mul _) (one_mul _) (one_mul _) (one_mul _)
  mul_smul _ _ _ := m6_ext (mul_assoc _ _ _) (mul_assoc _ _ _) (mul_assoc _ _ _)
    (mul_assoc _ _ _) (mul_assoc _ _ _) (mul_assoc _ _ _)
  smul_zero _ :=
    m6_ext (mul_zero _) (mul_zero _) (mul_zero _) (mul_zero _) (mul_zero _) (mul_zero _)
  smul_add _ _ _ := m6_ext (mul_add _ _ _) (mul_add _ _ _) (mul_add _ _ _)
    (mul_add _ _ _) (mul_add _ _ _) (mul_add _ _ _)
  add_smul _ _ _ := m6_ext (add_mul _ _ _) (add_mul _ _ _) (add_mul _ _ _)
    (add_mul _ _ _) (add_mul _ _ _) (add_mul _ _ _)
  zero_smul _ :=
    m6_ext (zero_mul _) (zero_mul _) (zero_mul _) (zero_mul _) (zero_mul _) (zero_mul _)

private def m6Smul (a : Alg13) (x : M6) : M6 :=
  ⟨a.val .v1 * x.m00,
   a.val .v2 * x.m01 + a.val .e * x.m00,
   a.val .w  * x.m02 + a.val .f * x.m01 + a.val .fe * x.m00,
   a.val .v1 * x.m1,
   a.val .v2 * x.m2,
   a.val .v3 * x.m3⟩

instance : Module Alg13 M6 where
  smul := m6Smul
  one_smul x := m6_ext
    (by change (1 : Alg13).val .v1 * x.m00 = x.m00; rw [alg13_one_val]; dsimp [algOne]; ring)
    (by change (1 : Alg13).val .v2 * x.m01 + (1 : Alg13).val .e * x.m00 = x.m01
        simp only [alg13_one_val]; dsimp [algOne]; ring)
    (by change (1 : Alg13).val .w * x.m02 + (1 : Alg13).val .f * x.m01 +
          (1 : Alg13).val .fe * x.m00 = x.m02
        simp only [alg13_one_val]; dsimp [algOne]; ring)
    (by change (1 : Alg13).val .v1 * x.m1 = x.m1; rw [alg13_one_val]; dsimp [algOne]; ring)
    (by change (1 : Alg13).val .v2 * x.m2 = x.m2; rw [alg13_one_val]; dsimp [algOne]; ring)
    (by change (1 : Alg13).val .v3 * x.m3 = x.m3; rw [alg13_one_val]; dsimp [algOne]; ring)
  mul_smul a b x := m6_ext
    (by change (a * b).val .v1 * x.m00 = a.val .v1 * (b.val .v1 * x.m00)
        rw [alg13_mul_val]; dsimp [algMul]; ring)
    (by change (a * b).val .v2 * x.m01 + (a * b).val .e * x.m00 =
          a.val .v2 * (b.val .v2 * x.m01 + b.val .e * x.m00) + a.val .e * (b.val .v1 * x.m00)
        simp only [alg13_mul_val]; dsimp [algMul]; ring)
    (by change (a * b).val .w * x.m02 + (a * b).val .f * x.m01 + (a * b).val .fe * x.m00 =
          a.val .w * (b.val .w * x.m02 + b.val .f * x.m01 + b.val .fe * x.m00) +
          a.val .f * (b.val .v2 * x.m01 + b.val .e * x.m00) + a.val .fe * (b.val .v1 * x.m00)
        simp only [alg13_mul_val]; dsimp [algMul]; ring)
    (by change (a * b).val .v1 * x.m1 = a.val .v1 * (b.val .v1 * x.m1)
        rw [alg13_mul_val]; dsimp [algMul]; ring)
    (by change (a * b).val .v2 * x.m2 = a.val .v2 * (b.val .v2 * x.m2)
        rw [alg13_mul_val]; dsimp [algMul]; ring)
    (by change (a * b).val .v3 * x.m3 = a.val .v3 * (b.val .v3 * x.m3)
        rw [alg13_mul_val]; dsimp [algMul]; ring)
  smul_zero a := m6_ext
    (by change a.val .v1 * 0 = 0; ring)
    (by change a.val .v2 * 0 + a.val .e * 0 = 0; ring)
    (by change a.val .w * 0 + a.val .f * 0 + a.val .fe * 0 = 0; ring)
    (by change a.val .v1 * 0 = 0; ring)
    (by change a.val .v2 * 0 = 0; ring)
    (by change a.val .v3 * 0 = 0; ring)
  smul_add a x y := m6_ext
    (by change a.val .v1 * (x.m00 + y.m00) = a.val .v1 * x.m00 + a.val .v1 * y.m00; ring)
    (by change a.val .v2 * (x.m01 + y.m01) + a.val .e * (x.m00 + y.m00) =
          (a.val .v2 * x.m01 + a.val .e * x.m00) + (a.val .v2 * y.m01 + a.val .e * y.m00); ring)
    (by change a.val .w * (x.m02 + y.m02) + a.val .f * (x.m01 + y.m01) +
          a.val .fe * (x.m00 + y.m00) =
          (a.val .w * x.m02 + a.val .f * x.m01 + a.val .fe * x.m00) +
          (a.val .w * y.m02 + a.val .f * y.m01 + a.val .fe * y.m00); ring)
    (by change a.val .v1 * (x.m1 + y.m1) = a.val .v1 * x.m1 + a.val .v1 * y.m1; ring)
    (by change a.val .v2 * (x.m2 + y.m2) = a.val .v2 * x.m2 + a.val .v2 * y.m2; ring)
    (by change a.val .v3 * (x.m3 + y.m3) = a.val .v3 * x.m3 + a.val .v3 * y.m3; ring)
  add_smul a b x := m6_ext
    (by change (a.val .v1 + b.val .v1) * x.m00 = a.val .v1 * x.m00 + b.val .v1 * x.m00; ring)
    (by change (a.val .v2 + b.val .v2) * x.m01 + (a.val .e + b.val .e) * x.m00 =
          (a.val .v2 * x.m01 + a.val .e * x.m00) + (b.val .v2 * x.m01 + b.val .e * x.m00); ring)
    (by change (a.val .w + b.val .w) * x.m02 + (a.val .f + b.val .f) * x.m01 +
          (a.val .fe + b.val .fe) * x.m00 =
          (a.val .w * x.m02 + a.val .f * x.m01 + a.val .fe * x.m00) +
          (b.val .w * x.m02 + b.val .f * x.m01 + b.val .fe * x.m00); ring)
    (by change (a.val .v1 + b.val .v1) * x.m1 = a.val .v1 * x.m1 + b.val .v1 * x.m1; ring)
    (by change (a.val .v2 + b.val .v2) * x.m2 = a.val .v2 * x.m2 + b.val .v2 * x.m2; ring)
    (by change (a.val .v3 + b.val .v3) * x.m3 = a.val .v3 * x.m3 + b.val .v3 * x.m3; ring)
  zero_smul x := m6_ext
    (by change (0 : ℂ) * x.m00 = 0; ring)
    (by change (0 : ℂ) * x.m01 + 0 * x.m00 = 0; ring)
    (by change (0 : ℂ) * x.m02 + 0 * x.m01 + 0 * x.m00 = 0; ring)
    (by change (0 : ℂ) * x.m1 = 0; ring)
    (by change (0 : ℂ) * x.m2 = 0; ring)
    (by change (0 : ℂ) * x.m3 = 0; ring)

instance : IsScalarTower ℂ Alg13 M6 where
  smul_assoc c a x := m6_ext
    (by change (c * a.val .v1) * x.m00 = c * (a.val .v1 * x.m00); ring)
    (by change (c * a.val .v2) * x.m01 + (c * a.val .e) * x.m00 =
          c * (a.val .v2 * x.m01 + a.val .e * x.m00); ring)
    (by change (c * a.val .w) * x.m02 + (c * a.val .f) * x.m01 + (c * a.val .fe) * x.m00 =
          c * (a.val .w * x.m02 + a.val .f * x.m01 + a.val .fe * x.m00); ring)
    (by change (c * a.val .v1) * x.m1 = c * (a.val .v1 * x.m1); ring)
    (by change (c * a.val .v2) * x.m2 = c * (a.val .v2 * x.m2); ring)
    (by change (c * a.val .v3) * x.m3 = c * (a.val .v3 * x.m3); ring)

private def m6Equiv : M6 ≃ₗ[ℂ] (Fin 6 → ℂ) where
  toFun x := ![x.m00, x.m01, x.m02, x.m1, x.m2, x.m3]
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4, v 5⟩
  left_inv x := by cases x; rfl
  right_inv v := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' c x := by funext i; fin_cases i <;> rfl

instance : FiniteDimensional ℂ M6 :=
  Module.Finite.equiv m6Equiv.symm

end CounterexampleAlg

section CounterexampleRes

private abbrev Obj0 : Type := PMod .v1 × PMod .v1 × PMod .v2 × PMod .v3
private abbrev Obj1 : Type := PMod .u1 × PMod .v2 × PMod .u1 × PMod .w
private abbrev Obj2 : Type := PMod .u2 × PMod .u2
private abbrev Obj3 : Type := PMod .v3 × PMod .v3

private def pObj : ℤ → Type
  | Int.ofNat 0 => Obj0
  | Int.negSucc 0 => Obj1
  | Int.negSucc 1 => Obj2
  | Int.negSucc 2 => Obj3
  | _ => PUnit

private instance pAddCommGroup : ∀ i : ℤ, AddCommGroup (pObj i)
  | Int.ofNat 0 => inferInstanceAs (AddCommGroup Obj0)
  | Int.negSucc 0 => inferInstanceAs (AddCommGroup Obj1)
  | Int.negSucc 1 => inferInstanceAs (AddCommGroup Obj2)
  | Int.negSucc 2 => inferInstanceAs (AddCommGroup Obj3)
  | Int.ofNat (_ + 1) => inferInstanceAs (AddCommGroup PUnit)
  | Int.negSucc (_ + 3) => inferInstanceAs (AddCommGroup PUnit)

private instance pModule : ∀ i : ℤ, Module Alg13 (pObj i)
  | Int.ofNat 0 => inferInstanceAs (Module Alg13 Obj0)
  | Int.negSucc 0 => inferInstanceAs (Module Alg13 Obj1)
  | Int.negSucc 1 => inferInstanceAs (Module Alg13 Obj2)
  | Int.negSucc 2 => inferInstanceAs (Module Alg13 Obj3)
  | Int.ofNat (_ + 1) => inferInstanceAs (Module Alg13 PUnit)
  | Int.negSucc (_ + 3) => inferInstanceAs (Module Alg13 PUnit)

private lemma punit_projective : Module.Projective Alg13 PUnit :=
  Module.Projective.of_split (0 : PUnit →ₗ[Alg13] Alg13) 0
    (LinearMap.ext fun _ => Subsingleton.elim _ _)

private instance pProjective : ∀ i : ℤ, Module.Projective Alg13 (pObj i)
  | Int.ofNat 0 => inferInstanceAs (Module.Projective Alg13 Obj0)
  | Int.negSucc 0 => inferInstanceAs (Module.Projective Alg13 Obj1)
  | Int.negSucc 1 => inferInstanceAs (Module.Projective Alg13 Obj2)
  | Int.negSucc 2 => inferInstanceAs (Module.Projective Alg13 Obj3)
  | Int.ofNat (_ + 1) => punit_projective
  | Int.negSucc (_ + 3) => punit_projective

private def rAE : PMod .u1 →ₗ[Alg13] PMod .v1 := rmulMap .ae .u1 .v1 rfl rfl
private def rE  : PMod .v2 →ₗ[Alg13] PMod .v1 := rmulMap .e  .v2 .v1 rfl rfl
private def rA  : PMod .u1 →ₗ[Alg13] PMod .v2 := rmulMap .a  .u1 .v2 rfl rfl
private def rF  : PMod .w  →ₗ[Alg13] PMod .v2 := rmulMap .f  .w  .v2 rfl rfl
private def rB  : PMod .u2 →ₗ[Alg13] PMod .u1 := rmulMap .b  .u2 .u1 rfl rfl
private def rC  : PMod .v3 →ₗ[Alg13] PMod .u2 := rmulMap .c  .v3 .u2 rfl rfl

private lemma rAE_val (x : PMod .u1) (p : BPath) :
    (rAE x).val.val p = (algMul x.val (basisP .ae)).val p := rfl
private lemma rE_val (x : PMod .v2) (p : BPath) :
    (rE x).val.val p = (algMul x.val (basisP .e)).val p := rfl
private lemma rA_val (x : PMod .u1) (p : BPath) :
    (rA x).val.val p = (algMul x.val (basisP .a)).val p := rfl
private lemma rF_val (x : PMod .w) (p : BPath) :
    (rF x).val.val p = (algMul x.val (basisP .f)).val p := rfl
private lemma rB_val (x : PMod .u2) (p : BPath) :
    (rB x).val.val p = (algMul x.val (basisP .b)).val p := rfl
private lemma rC_val (x : PMod .v3) (p : BPath) :
    (rC x).val.val p = (algMul x.val (basisP .c)).val p := rfl

private def dNeg1 : Obj1 →ₗ[Alg13] Obj0 where
  toFun x := (rAE x.1, rE x.2.1,
    rA x.2.2.1 + rF x.2.2.2, 0)
  map_add' x y := by
    refine Prod.ext (map_add _ _ _) (Prod.ext (map_add _ _ _) (Prod.ext ?_ (add_zero 0).symm))
    change rA (x.2.2.1 + y.2.2.1) +
        rF (x.2.2.2 + y.2.2.2) =
      (rA x.2.2.1 + rF x.2.2.2) +
      (rA y.2.2.1 + rF y.2.2.2)
    rw [map_add, map_add, add_add_add_comm]
  map_smul' a x := by
    refine Prod.ext (map_smul _ _ _) (Prod.ext (map_smul _ _ _) (Prod.ext ?_ (smul_zero a).symm))
    change rA (a • x.2.2.1) + rF (a • x.2.2.2) =
      a • (rA x.2.2.1 + rF x.2.2.2)
    rw [map_smul, map_smul, smul_add]

private def dNeg2 : Obj2 →ₗ[Alg13] Obj1 where
  toFun x := (rB x.1, 0, rB x.2, 0)
  map_add' _x _y :=
    Prod.ext (map_add _ _ _) (Prod.ext (add_zero 0).symm
      (Prod.ext (map_add _ _ _) (add_zero 0).symm))
  map_smul' a _x :=
    Prod.ext (map_smul _ _ _) (Prod.ext (smul_zero a).symm
      (Prod.ext (map_smul _ _ _) (smul_zero a).symm))

private def dNeg3 : Obj3 →ₗ[Alg13] Obj2 where
  toFun x := (rC x.1, rC x.2)
  map_add' _x _y := Prod.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' _a _x := Prod.ext (map_smul _ _ _) (map_smul _ _ _)

private def pDiff : ∀ (i j : ℤ), j - i = 1 → pObj i →ₗ[Alg13] pObj j
  | Int.negSucc 0, Int.ofNat 0, _ => dNeg1
  | Int.negSucc 1, Int.negSucc 0, _ => dNeg2
  | Int.negSucc 2, Int.negSucc 1, _ => dNeg3
  | _, _, _ => 0

private lemma pmod_add_val {v : Vertex} (x y : PMod v) (p : BPath) :
    (x + y).val.val p = x.val.val p + y.val.val p := rfl

private lemma pmod_zero_val {v : Vertex} (p : BPath) : (0 : PMod v).val.val p = 0 := rfl

private lemma pmod_smul_val {v : Vertex} (a : Alg13) (x : PMod v) (p : BPath) :
    (a • x).val.val p = (algMul a x.val).val p := rfl

private lemma rmulMap_val (q : BPath) (u v : Vertex) (hu : pathTgt q = u) (hv : pathSrc q = v)
    (x : PMod u) (p : BPath) :
    (rmulMap q u v hu hv x).val.val p = (algMul x.val (basisP q)).val p := rfl

private def pAug : Obj0 →ₗ[Alg13] M6 where
  toFun x :=
    ⟨x.1.val.val .v1, x.1.val.val .e, x.1.val.val .fe,
     x.2.1.val.val .v1, x.2.2.1.val.val .v2, x.2.2.2.val.val .v3⟩
  map_add' _ _ := rfl
  map_smul' _a _x := m6_ext rfl rfl rfl rfl rfl rfl

private def mkPMod (v : Vertex) (f : BPath → ℂ) (hf : ∀ p, pathSrc p ≠ v → f p = 0) : PMod v :=
  ⟨⟨f⟩, alg13_ext fun p => by
    rw [mul_vertexIdem_val]
    by_cases h : pathSrc p = v
    · simp [h]
    · simp [h, hf p h]⟩

private lemma pRes_d_comp_d (i j l : ℤ) (hij : j - i = 1) (hjl : l - j = 1) (x : pObj i) :
    pDiff j l hjl (pDiff i j hij x) = 0 := by
  cases i with
  | ofNat n =>
    have hj : j = Int.ofNat (n + 1) := by
      have : j - (n : ℤ) = 1 := hij
      change j = ((n + 1 : ℕ) : ℤ); omega
    have hl : l = Int.ofNat (n + 2) := by
      have : l - j = 1 := hjl
      rw [hj] at this
      change l = ((n + 2 : ℕ) : ℤ)
      have h1 : (Int.ofNat (n + 1) : ℤ) = ((n + 1 : ℕ) : ℤ) := rfl
      omega
    subst hj; subst hl
    exact PUnit.ext _ _
  | negSucc n =>
    match n with
    | 0 =>
      have hj : j = 0 := by change j - (-1 : ℤ) = 1 at hij; omega
      have hl : l = Int.ofNat 1 := by change l = (1 : ℤ); omega
      subst hj; subst hl
      exact PUnit.ext _ _
    | 1 =>
      have hj : j = -1 := by change j - (-2 : ℤ) = 1 at hij; omega
      have hl : l = 0 := by omega
      subst hj; subst hl
      change dNeg1 (dNeg2 x) = 0
      refine Prod.ext (pmod_ext fun p => ?_) (Prod.ext (pmod_ext fun p => ?_)
        (Prod.ext (pmod_ext fun p => ?_) rfl))
      · change (algMul (algMul x.1.val (basisP .b)) (basisP .ae)).val p = 0
        cases p <;> dsimp [algMul, basisP] <;> ring
      · change (algMul (0 : Alg13) (basisP .e)).val p = 0
        cases p <;> dsimp [algMul, basisP, alg13_zero_val] <;> ring
      · change (algMul (algMul x.2.val (basisP .b)) (basisP .a)).val p +
          (algMul (0 : Alg13) (basisP .f)).val p = 0
        cases p <;> dsimp [algMul, basisP, alg13_zero_val] <;> ring
    | 2 =>
      have hj : j = -2 := by change j - (-3 : ℤ) = 1 at hij; omega
      have hl : l = -1 := by omega
      subst hj; subst hl
      change dNeg2 (dNeg3 x) = 0
      refine Prod.ext (pmod_ext fun p => ?_) (Prod.ext rfl (Prod.ext (pmod_ext fun p => ?_) rfl))
      · change (algMul (algMul x.1.val (basisP .c)) (basisP .b)).val p = 0
        cases p <;> dsimp [algMul, basisP] <;> ring
      · change (algMul (algMul x.2.val (basisP .c)) (basisP .b)).val p = 0
        cases p <;> dsimp [algMul, basisP] <;> ring
    | n + 3 =>
      have : pDiff (Int.negSucc (n + 3)) j hij x = 0 := by
        cases j <;> rfl
      rw [this, map_zero]

private lemma pRes_aug_surj : Function.Surjective pAug := by
  intro m
  refine ⟨(mkPMod .v1 (fun | .v1 => m.m00 | .e => m.m01 | .fe => m.m02 | _ => 0)
      (fun p hp => by cases p <;> simp_all [pathSrc]),
    mkPMod .v1 (fun | .v1 => m.m1 | _ => 0) (fun p hp => by cases p <;> simp_all [pathSrc]),
    mkPMod .v2 (fun | .v2 => m.m2 | _ => 0) (fun p hp => by cases p <;> simp_all [pathSrc]),
    mkPMod .v3 (fun | .v3 => m.m3 | _ => 0) (fun p hp => by cases p <;> simp_all [pathSrc])), ?_⟩
  rfl

private lemma pRes_aug_comp_d (x : Obj1) : pAug (dNeg1 x) = 0 := by
  refine m6_ext ?_ ?_ ?_ ?_ ?_ ?_
  · change (algMul x.1.val (basisP .ae)).val .v1 = 0; dsimp [algMul, basisP]; ring
  · change (algMul x.1.val (basisP .ae)).val .e = 0; dsimp [algMul, basisP]; ring
  · change (algMul x.1.val (basisP .ae)).val .fe = 0; dsimp [algMul, basisP]; ring
  · change (algMul x.2.1.val (basisP .e)).val .v1 = 0; dsimp [algMul, basisP]; ring
  · change (algMul x.2.2.1.val (basisP .a)).val .v2 +
      (algMul x.2.2.2.val (basisP .f)).val .v2 = 0
    dsimp [algMul, basisP]; ring
  · rfl

private lemma pRes_exact_zero (x : Obj0) (hx : pAug x = 0) : ∃ y : Obj1, dNeg1 y = x := by
  have h00 : x.1.val.val .v1 = 0 := congrArg M6.m00 hx
  have h01 : x.1.val.val .e  = 0 := congrArg M6.m01 hx
  have h02 : x.1.val.val .fe = 0 := congrArg M6.m02 hx
  have h1  : x.2.1.val.val .v1 = 0 := congrArg M6.m1 hx
  have h2  : x.2.2.1.val.val .v2 = 0 := congrArg M6.m2 hx
  have h3  : x.2.2.2.val.val .v3 = 0 := congrArg M6.m3 hx
  let y0 : PMod .u1 := mkPMod .u1 (fun | .u1 => x.1.val.val .ae | _ => 0)
    (fun p hp => by cases p <;> simp_all [pathSrc])
  let y1 : PMod .v2 := mkPMod .v2
    (fun | .v2 => x.2.1.val.val .e | .a => x.2.1.val.val .ae | .f => x.2.1.val.val .fe | _ => 0)
    (fun p hp => by cases p <;> simp_all [pathSrc])
  let y2 : PMod .u1 := mkPMod .u1 (fun | .u1 => x.2.2.1.val.val .a | _ => 0)
    (fun p hp => by cases p <;> simp_all [pathSrc])
  let y3 : PMod .w := mkPMod .w (fun | .w => x.2.2.1.val.val .f | _ => 0)
    (fun p hp => by cases p <;> simp_all [pathSrc])
  refine ⟨(y0, y1, y2, y3), ?_⟩
  refine Prod.ext (pmod_ext fun p => ?_) (Prod.ext (pmod_ext fun p => ?_)
    (Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_)))
  · change (algMul y0.val (basisP .ae)).val p = x.1.val.val p
    cases p
    all_goals
      try (dsimp [algMul, y0, mkPMod, basisP]; simp [h00, h01, h02];
           exact (pmod_val_eq_zero x.1 (by decide)).symm)
    · dsimp [algMul, y0, mkPMod, basisP]; simp [h00]
    · dsimp [algMul, y0, mkPMod, basisP]; simp [h01]
    · dsimp [algMul, y0, mkPMod, basisP]; ring
    · dsimp [algMul, y0, mkPMod, basisP]; simp [h02]
  · change (algMul y1.val (basisP .e)).val p = x.2.1.val.val p
    cases p
    all_goals
      try (dsimp [algMul, y1, mkPMod, basisP]; simp;
           exact (pmod_val_eq_zero x.2.1 (by decide)).symm)
    · dsimp [algMul, y1, mkPMod, basisP]; simp [h1]
    · dsimp [algMul, y1, mkPMod, basisP]; ring
    · dsimp [algMul, y1, mkPMod, basisP]; ring
    · dsimp [algMul, y1, mkPMod, basisP]; ring
  · change (algMul y2.val (basisP .a)).val p + (algMul y3.val (basisP .f)).val p =
      x.2.2.1.val.val p
    cases p
    all_goals
      try (dsimp [algMul, y2, y3, mkPMod, basisP]; simp;
           exact (pmod_val_eq_zero x.2.2.1 (by decide)).symm)
    · dsimp [algMul, y2, y3, mkPMod, basisP]; simp [h2]
    · dsimp [algMul, y2, y3, mkPMod, basisP]; ring
    · dsimp [algMul, y2, y3, mkPMod, basisP]; ring
  · change (0 : ℂ) = x.2.2.2.val.val p
    cases p
    all_goals try exact (pmod_val_eq_zero x.2.2.2 (by decide)).symm
    exact h3.symm

private lemma pRes_exact_neg (i : ℤ) (hi : i < 0) (x : pObj i)
    (hx : pDiff i (i + 1) (add_sub_cancel_left i 1) x = 0) :
    ∃ y : pObj (i - 1), pDiff (i - 1) i (sub_sub_cancel i 1) y = x := by
  cases i with
  | ofNat n => exact absurd hi (not_lt.mpr (Int.natCast_nonneg n))
  | negSucc n =>
    match n with
    | 0 =>
      have hx' : dNeg1 x = 0 := hx
      have h0 : x.1.val.val .u1 = 0 := by
        have h := congrArg (fun z : Obj0 => z.1.val.val .ae) hx'
        change (algMul x.1.val (basisP .ae)).val .ae = 0 at h
        dsimp [algMul, basisP] at h; linear_combination h
      have h1a : x.2.1.val.val .v2 = 0 := by
        have h := congrArg (fun z : Obj0 => z.2.1.val.val .e) hx'
        change (algMul x.2.1.val (basisP .e)).val .e = 0 at h
        dsimp [algMul, basisP] at h; linear_combination h
      have h1b : x.2.1.val.val .a = 0 := by
        have h := congrArg (fun z : Obj0 => z.2.1.val.val .ae) hx'
        change (algMul x.2.1.val (basisP .e)).val .ae = 0 at h
        dsimp [algMul, basisP] at h; linear_combination h
      have h1c : x.2.1.val.val .f = 0 := by
        have h := congrArg (fun z : Obj0 => z.2.1.val.val .fe) hx'
        change (algMul x.2.1.val (basisP .e)).val .fe = 0 at h
        dsimp [algMul, basisP] at h; linear_combination h
      have h2a : x.2.2.1.val.val .u1 = 0 := by
        have h := congrArg (fun z : Obj0 => z.2.2.1.val.val .a) hx'
        change (algMul x.2.2.1.val (basisP .a)).val .a +
          (algMul x.2.2.2.val (basisP .f)).val .a = 0 at h
        dsimp [algMul, basisP] at h; linear_combination h
      have h2b : x.2.2.2.val.val .w = 0 := by
        have h := congrArg (fun z : Obj0 => z.2.2.1.val.val .f) hx'
        change (algMul x.2.2.1.val (basisP .a)).val .f +
          (algMul x.2.2.2.val (basisP .f)).val .f = 0 at h
        dsimp [algMul, basisP] at h; linear_combination h
      let y0 : PMod .u2 := mkPMod .u2 (fun | .u2 => x.1.val.val .b | _ => 0)
        (fun p hp => by cases p <;> simp_all [pathSrc])
      let y1 : PMod .u2 := mkPMod .u2 (fun | .u2 => x.2.2.1.val.val .b | _ => 0)
        (fun p hp => by cases p <;> simp_all [pathSrc])
      refine ⟨(y0, y1), ?_⟩
      change dNeg2 (y0, y1) = x
      refine Prod.ext (pmod_ext fun p => ?_) (Prod.ext (pmod_ext fun p => ?_)
        (Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_)))
      · change (algMul y0.val (basisP .b)).val p = x.1.val.val p
        cases p
        all_goals
          try (dsimp [algMul, y0, mkPMod, basisP]; simp;
               exact (pmod_val_eq_zero x.1 (by decide)).symm)
        · dsimp [algMul, y0, mkPMod, basisP]; simp [h0]
        · dsimp [algMul, y0, mkPMod, basisP]; ring
      · change (0 : ℂ) = x.2.1.val.val p
        cases p
        all_goals try exact (pmod_val_eq_zero x.2.1 (by decide)).symm
        · exact h1a.symm
        · exact h1b.symm
        · exact h1c.symm
      · change (algMul y1.val (basisP .b)).val p = x.2.2.1.val.val p
        cases p
        all_goals
          try (dsimp [algMul, y1, mkPMod, basisP]; simp;
               exact (pmod_val_eq_zero x.2.2.1 (by decide)).symm)
        · dsimp [algMul, y1, mkPMod, basisP]; simp [h2a]
        · dsimp [algMul, y1, mkPMod, basisP]; ring
      · change (0 : ℂ) = x.2.2.2.val.val p
        cases p
        all_goals try exact (pmod_val_eq_zero x.2.2.2 (by decide)).symm
        exact h2b.symm
    | 1 =>
      have hx' : dNeg2 x = 0 := hx
      have h0 : x.1.val.val .u2 = 0 := by
        have h := congrArg (fun z : Obj1 => z.1.val.val .b) hx'
        change (algMul x.1.val (basisP .b)).val .b = 0 at h
        dsimp [algMul, basisP] at h; linear_combination h
      have h1 : x.2.val.val .u2 = 0 := by
        have h := congrArg (fun z : Obj1 => z.2.2.1.val.val .b) hx'
        change (algMul x.2.val (basisP .b)).val .b = 0 at h
        dsimp [algMul, basisP] at h; linear_combination h
      let y0 : PMod .v3 := mkPMod .v3 (fun | .v3 => x.1.val.val .c | _ => 0)
        (fun p hp => by cases p <;> simp_all [pathSrc])
      let y1 : PMod .v3 := mkPMod .v3 (fun | .v3 => x.2.val.val .c | _ => 0)
        (fun p hp => by cases p <;> simp_all [pathSrc])
      refine ⟨(y0, y1), ?_⟩
      change dNeg3 (y0, y1) = x
      refine Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_)
      · change (algMul y0.val (basisP .c)).val p = x.1.val.val p
        cases p
        all_goals
          try (dsimp [algMul, y0, mkPMod, basisP]; simp;
               exact (pmod_val_eq_zero x.1 (by decide)).symm)
        · dsimp [algMul, y0, mkPMod, basisP]; simp [h0]
        · dsimp [algMul, y0, mkPMod, basisP]; ring
      · change (algMul y1.val (basisP .c)).val p = x.2.val.val p
        cases p
        all_goals
          try (dsimp [algMul, y1, mkPMod, basisP]; simp;
               exact (pmod_val_eq_zero x.2 (by decide)).symm)
        · dsimp [algMul, y1, mkPMod, basisP]; simp [h1]
        · dsimp [algMul, y1, mkPMod, basisP]; ring
    | 2 =>
      have hx' : dNeg3 x = 0 := hx
      have h0 : x.1.val.val .v3 = 0 := by
        have h := congrArg (fun z : Obj2 => z.1.val.val .c) hx'
        change (algMul x.1.val (basisP .c)).val .c = 0 at h
        dsimp [algMul, basisP] at h; linear_combination h
      have h1 : x.2.val.val .v3 = 0 := by
        have h := congrArg (fun z : Obj2 => z.2.val.val .c) hx'
        change (algMul x.2.val (basisP .c)).val .c = 0 at h
        dsimp [algMul, basisP] at h; linear_combination h
      refine ⟨PUnit.unit, ?_⟩
      refine Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_)
      · change (0 : ℂ) = x.1.val.val p
        cases p
        all_goals try exact (pmod_val_eq_zero x.1 (by decide)).symm
        exact h0.symm
      · change (0 : ℂ) = x.2.val.val p
        cases p
        all_goals try exact (pmod_val_eq_zero x.2 (by decide)).symm
        exact h1.symm
    | n + 3 =>
      exact ⟨PUnit.unit, PUnit.ext _ _⟩

/-- Minimal projective resolution `P` of `M6` over `Alg13`. -/
def pRes : ProjRes Alg13 M6 where
  obj := pObj
  addCommGroup := pAddCommGroup
  module := pModule
  projective := pProjective
  zero_pos i hi := by
    cases i with
    | ofNat n =>
      cases n with
      | zero => exact absurd hi (lt_irrefl 0)
      | succ m => exact inferInstanceAs (Subsingleton PUnit)
    | negSucc n => exact absurd hi (not_lt.mpr (le_of_lt (Int.negSucc_lt_zero n)))
  d := pDiff
  d_comp_d := pRes_d_comp_d
  aug := pAug
  aug_surj := pRes_aug_surj
  aug_comp_d := pRes_aug_comp_d
  exact_zero := pRes_exact_zero
  exact_neg := pRes_exact_neg

end CounterexampleRes

section CounterexampleHom

private instance (i : ℤ) : AddCommGroup (pRes.obj i) := pRes.addCommGroup i
private instance (i : ℤ) : Module Alg13 (pRes.obj i) := pRes.module i
private noncomputable instance : AddCommGroup (endDGAData ℂ pRes).V :=
  (endDGAData ℂ pRes).addCommGroup
private noncomputable instance : Module ℂ (endDGAData ℂ pRes).V :=
  (endDGAData ℂ pRes).module

private lemma linearMap_eq_of_punit_dom {M' : Type} [AddCommGroup M'] [Module Alg13 M']
    (f g : PUnit →ₗ[Alg13] M') : f = g :=
  LinearMap.ext fun x => by
    have hx : x = 0 := PUnit.ext x 0
    rw [hx, map_zero, map_zero]

/-- Canonical generators of `Obj0`, `Obj1`, `Obj2`, `Obj3`. -/
private def g0_0 : Obj0 := (pGen .v1, 0, 0, 0)
private def g0_1 : Obj0 := (0, pGen .v1, 0, 0)
private def g0_2 : Obj0 := (0, 0, pGen .v2, 0)
private def g0_3 : Obj0 := (0, 0, 0, pGen .v3)
private def g1_0 : Obj1 := (pGen .u1, 0, 0, 0)
private def g1_1 : Obj1 := (0, pGen .v2, 0, 0)
private def g1_2 : Obj1 := (0, 0, pGen .u1, 0)
private def g1_3 : Obj1 := (0, 0, 0, pGen .w)
private def g2_0 : Obj2 := (pGen .u2, 0)
private def g2_1 : Obj2 := (0, pGen .u2)
private def g3_0 : Obj3 := (pGen .v3, 0)
private def g3_1 : Obj3 := (0, pGen .v3)

private lemma obj0_decomp (x : Obj0) :
    x = x.1.val • g0_0 + x.2.1.val • g0_1 + x.2.2.1.val • g0_2 + x.2.2.2.val • g0_3 := by
  refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_)
    (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)))
  · change x.1.val = x.1.val * vertexIdem .v1 + x.2.1.val * 0 + x.2.2.1.val * 0 + x.2.2.2.val * 0
    rw [mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero, x.1.2]
  · change x.2.1.val = x.1.val * 0 + x.2.1.val * vertexIdem .v1 + x.2.2.1.val * 0 + x.2.2.2.val * 0
    rw [mul_zero, mul_zero, mul_zero, zero_add, add_zero, add_zero, x.2.1.2]
  · change x.2.2.1.val =
      x.1.val * 0 + x.2.1.val * 0 + x.2.2.1.val * vertexIdem .v2 + x.2.2.2.val * 0
    rw [mul_zero, mul_zero, mul_zero, zero_add, zero_add, add_zero, x.2.2.1.2]
  · change x.2.2.2.val =
      x.1.val * 0 + x.2.1.val * 0 + x.2.2.1.val * 0 + x.2.2.2.val * vertexIdem .v3
    rw [mul_zero, mul_zero, mul_zero, zero_add, zero_add, zero_add, x.2.2.2.2]

private lemma obj1_decomp (x : Obj1) :
    x = x.1.val • g1_0 + x.2.1.val • g1_1 + x.2.2.1.val • g1_2 + x.2.2.2.val • g1_3 := by
  refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_)
    (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)))
  · change x.1.val = x.1.val * vertexIdem .u1 + x.2.1.val * 0 + x.2.2.1.val * 0 + x.2.2.2.val * 0
    rw [mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero, x.1.2]
  · change x.2.1.val = x.1.val * 0 + x.2.1.val * vertexIdem .v2 + x.2.2.1.val * 0 + x.2.2.2.val * 0
    rw [mul_zero, mul_zero, mul_zero, zero_add, add_zero, add_zero, x.2.1.2]
  · change x.2.2.1.val =
      x.1.val * 0 + x.2.1.val * 0 + x.2.2.1.val * vertexIdem .u1 + x.2.2.2.val * 0
    rw [mul_zero, mul_zero, mul_zero, zero_add, zero_add, add_zero, x.2.2.1.2]
  · change x.2.2.2.val =
      x.1.val * 0 + x.2.1.val * 0 + x.2.2.1.val * 0 + x.2.2.2.val * vertexIdem .w
    rw [mul_zero, mul_zero, mul_zero, zero_add, zero_add, zero_add, x.2.2.2.2]

private lemma obj2_decomp (x : Obj2) :
    x = x.1.val • g2_0 + x.2.val • g2_1 := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change x.1.val = x.1.val * vertexIdem .u2 + x.2.val * 0
    rw [mul_zero, add_zero, x.1.2]
  · change x.2.val = x.1.val * 0 + x.2.val * vertexIdem .u2
    rw [mul_zero, zero_add, x.2.2]

private lemma obj3_decomp (x : Obj3) :
    x = x.1.val • g3_0 + x.2.val • g3_1 := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change x.1.val = x.1.val * vertexIdem .v3 + x.2.val * 0
    rw [mul_zero, add_zero, x.1.2]
  · change x.2.val = x.1.val * 0 + x.2.val * vertexIdem .v3
    rw [mul_zero, zero_add, x.2.2]

private lemma hom_obj0_ext {N : Type} [AddCommGroup N] [Module Alg13 N]
    {f g : Obj0 →ₗ[Alg13] N}
    (h0 : f g0_0 = g g0_0) (h1 : f g0_1 = g g0_1)
    (h2 : f g0_2 = g g0_2) (h3 : f g0_3 = g g0_3) : f = g := by
  apply LinearMap.ext; intro x
  conv_lhs => rw [obj0_decomp x]
  conv_rhs => rw [obj0_decomp x]
  simp only [map_add, map_smul, h0, h1, h2, h3]

private lemma hom_obj1_ext {N : Type} [AddCommGroup N] [Module Alg13 N]
    {f g : Obj1 →ₗ[Alg13] N}
    (h0 : f g1_0 = g g1_0) (h1 : f g1_1 = g g1_1)
    (h2 : f g1_2 = g g1_2) (h3 : f g1_3 = g g1_3) : f = g := by
  apply LinearMap.ext; intro x
  conv_lhs => rw [obj1_decomp x]
  conv_rhs => rw [obj1_decomp x]
  simp only [map_add, map_smul, h0, h1, h2, h3]

private lemma hom_obj2_ext {N : Type} [AddCommGroup N] [Module Alg13 N]
    {f g : Obj2 →ₗ[Alg13] N}
    (h0 : f g2_0 = g g2_0) (h1 : f g2_1 = g g2_1) : f = g := by
  apply LinearMap.ext; intro x
  conv_lhs => rw [obj2_decomp x]
  conv_rhs => rw [obj2_decomp x]
  simp only [map_add, map_smul, h0, h1]

private lemma hom_obj3_ext {N : Type} [AddCommGroup N] [Module Alg13 N]
    {f g : Obj3 →ₗ[Alg13] N}
    (h0 : f g3_0 = g g3_0) (h1 : f g3_1 = g g3_1) : f = g := by
  apply LinearMap.ext; intro x
  conv_lhs => rw [obj3_decomp x]
  conv_rhs => rw [obj3_decomp x]
  simp only [map_add, map_smul, h0, h1]

private lemma pmod_idem_supp {u v : Vertex} {z : PMod v}
    (hu : vertexIdem u • z = z) (q : BPath)
    (hq : pathTgt q ≠ u ∨ pathSrc q ≠ v) : z.val.val q = 0 := by
  rcases hq with ht | hs
  · have h := congrArg (fun w : PMod v => w.val.val q) hu
    change (vertexIdem u * z.val).val q = z.val.val q at h
    rw [vertexIdem_mul_val, if_neg ht] at h
    exact h.symm
  · exact pmod_val_eq_zero z hs

private lemma pmod_eq_zero_of_no_path {u v : Vertex} {z : PMod v}
    (hu : vertexIdem u • z = z) (h : ∀ q : BPath, pathTgt q ≠ u ∨ pathSrc q ≠ v) : z = 0 :=
  pmod_ext fun q => pmod_idem_supp hu q (h q)

private lemma pmod_eq_of_unique_path {u v : Vertex} (p : BPath) {z w : PMod v}
    (hz : vertexIdem u • z = z) (hw : vertexIdem u • w = w)
    (huniq : ∀ q : BPath, q ≠ p → pathTgt q ≠ u ∨ pathSrc q ≠ v)
    (hp : z.val.val p = w.val.val p) : z = w := by
  apply pmod_ext; intro q
  by_cases hqp : q = p
  · subst hqp; exact hp
  · rw [pmod_idem_supp hz q (huniq q hqp), pmod_idem_supp hw q (huniq q hqp)]

private lemma g0_0_idem : vertexIdem .v1 • g0_0 = g0_0 :=
  Prod.ext (Subtype.ext (vertexIdem_mul_self .v1))
    (Prod.ext (smul_zero _) (Prod.ext (smul_zero _) (smul_zero _)))
private lemma g0_1_idem : vertexIdem .v1 • g0_1 = g0_1 :=
  Prod.ext (smul_zero _) (Prod.ext (Subtype.ext (vertexIdem_mul_self .v1))
    (Prod.ext (smul_zero _) (smul_zero _)))
private lemma g0_2_idem : vertexIdem .v2 • g0_2 = g0_2 :=
  Prod.ext (smul_zero _) (Prod.ext (smul_zero _)
    (Prod.ext (Subtype.ext (vertexIdem_mul_self .v2)) (smul_zero _)))
private lemma g0_3_idem : vertexIdem .v3 • g0_3 = g0_3 :=
  Prod.ext (smul_zero _) (Prod.ext (smul_zero _)
    (Prod.ext (smul_zero _) (Subtype.ext (vertexIdem_mul_self .v3))))
private lemma g1_0_idem : vertexIdem .u1 • g1_0 = g1_0 :=
  Prod.ext (Subtype.ext (vertexIdem_mul_self .u1))
    (Prod.ext (smul_zero _) (Prod.ext (smul_zero _) (smul_zero _)))
private lemma g1_1_idem : vertexIdem .v2 • g1_1 = g1_1 :=
  Prod.ext (smul_zero _) (Prod.ext (Subtype.ext (vertexIdem_mul_self .v2))
    (Prod.ext (smul_zero _) (smul_zero _)))
private lemma g1_2_idem : vertexIdem .u1 • g1_2 = g1_2 :=
  Prod.ext (smul_zero _) (Prod.ext (smul_zero _)
    (Prod.ext (Subtype.ext (vertexIdem_mul_self .u1)) (smul_zero _)))
private lemma g1_3_idem : vertexIdem .w • g1_3 = g1_3 :=
  Prod.ext (smul_zero _) (Prod.ext (smul_zero _)
    (Prod.ext (smul_zero _) (Subtype.ext (vertexIdem_mul_self .w))))
private lemma g2_0_idem : vertexIdem .u2 • g2_0 = g2_0 :=
  Prod.ext (Subtype.ext (vertexIdem_mul_self .u2)) (smul_zero _)
private lemma g2_1_idem : vertexIdem .u2 • g2_1 = g2_1 :=
  Prod.ext (smul_zero _) (Subtype.ext (vertexIdem_mul_self .u2))
private lemma g3_0_idem : vertexIdem .v3 • g3_0 = g3_0 :=
  Prod.ext (Subtype.ext (vertexIdem_mul_self .v3)) (smul_zero _)
private lemma g3_1_idem : vertexIdem .v3 • g3_1 = g3_1 :=
  Prod.ext (smul_zero _) (Subtype.ext (vertexIdem_mul_self .v3))

/-- Helper: `vertexIdem u` fixes any linear image of a generator fixed by `vertexIdem u`. -/
private lemma idem_of_map {N M' : Type} [AddCommGroup N] [Module Alg13 N]
    [AddCommGroup M'] [Module Alg13 M'] {u : Vertex} {z : N}
    (hz : vertexIdem u • z = z) (f : N →ₗ[Alg13] M') :
    vertexIdem u • f z = f z := by
  rw [← f.map_smul, hz]

end CounterexampleHom

section EndDegMaps

private lemma endDeg_eq_zero_of_other (p : ℤ)
    (hp : p ≠ -3 ∧ p ≠ -2 ∧ p ≠ -1 ∧ p ≠ 0 ∧ p ≠ 1 ∧ p ≠ 3)
    (f : EndDeg pRes p) : f = 0 := by
  funext i j hij
  cases i with
  | ofNat ni =>
    match ni with
    | 0 =>
      cases j with
      | ofNat nj =>
        match nj with
        | 0 => exact absurd (by change (0 : ℤ) - 0 = p at hij; omega) hp.2.2.2.1
        | _ + 1 => exact LinearMap.ext fun _ => PUnit.ext _ _
      | negSucc nj =>
        match nj with
        | 0 => exact absurd (by change (-1 : ℤ) - 0 = p at hij; omega) hp.2.2.1
        | 1 => exact absurd (by change (-2 : ℤ) - 0 = p at hij; omega) hp.2.1
        | 2 => exact absurd (by change (-3 : ℤ) - 0 = p at hij; omega) hp.1
        | _ + 3 => exact LinearMap.ext fun _ => PUnit.ext _ _
    | _ + 1 =>
      exact linearMap_eq_of_punit_dom _ _
  | negSucc ni =>
    match ni with
    | 0 =>
      cases j with
      | ofNat nj =>
        match nj with
        | 0 => exact absurd (by change (0 : ℤ) - (-1) = p at hij; omega) hp.2.2.2.2.1
        | _ + 1 => exact LinearMap.ext fun _ => PUnit.ext _ _
      | negSucc nj =>
        match nj with
        | 0 => exact absurd (by change (-1 : ℤ) - (-1) = p at hij; omega) hp.2.2.2.1
        | 1 => exact absurd (by change (-2 : ℤ) - (-1) = p at hij; omega) hp.2.2.1
        | 2 => exact absurd (by change (-3 : ℤ) - (-1) = p at hij; omega) hp.2.1
        | _ + 3 => exact LinearMap.ext fun _ => PUnit.ext _ _
    | 1 =>
      cases j with
      | ofNat nj =>
        match nj with
        | 0 =>
          -- (-2, 0): Obj2 → Obj0, no paths!
          apply hom_obj2_ext
          · have hi := idem_of_map g2_0_idem (f (Int.negSucc 1) (Int.ofNat 0) hij)
            refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
            · exact pmod_eq_zero_of_no_path (congrArg Prod.fst hi) (fun q => by cases q <;> decide)
            · exact pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.1) hi)
                (fun q => by cases q <;> decide)
            · exact pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.2.1) hi)
                (fun q => by cases q <;> decide)
            · exact pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.2.2) hi)
                (fun q => by cases q <;> decide)
          · have hi := idem_of_map g2_1_idem (f (Int.negSucc 1) (Int.ofNat 0) hij)
            refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
            · exact pmod_eq_zero_of_no_path (congrArg Prod.fst hi) (fun q => by cases q <;> decide)
            · exact pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.1) hi)
                (fun q => by cases q <;> decide)
            · exact pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.2.1) hi)
                (fun q => by cases q <;> decide)
            · exact pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.2.2) hi)
                (fun q => by cases q <;> decide)
        | _ + 1 => exact LinearMap.ext fun _ => PUnit.ext _ _
      | negSucc nj =>
        match nj with
        | 0 => exact absurd (by change (-1 : ℤ) - (-2) = p at hij; omega) hp.2.2.2.2.1
        | 1 => exact absurd (by change (-2 : ℤ) - (-2) = p at hij; omega) hp.2.2.2.1
        | 2 => exact absurd (by change (-3 : ℤ) - (-2) = p at hij; omega) hp.2.2.1
        | _ + 3 => exact LinearMap.ext fun _ => PUnit.ext _ _
    | 2 =>
      cases j with
      | ofNat nj =>
        match nj with
        | 0 => exact absurd (by change (0 : ℤ) - (-3) = p at hij; omega) hp.2.2.2.2.2
        | _ + 1 => exact LinearMap.ext fun _ => PUnit.ext _ _
      | negSucc nj =>
        match nj with
        | 0 =>
          -- (-3, -1): Obj3 → Obj1, no paths!
          apply hom_obj3_ext
          · have hi := idem_of_map g3_0_idem (f (Int.negSucc 2) (Int.negSucc 0) hij)
            refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
            · exact pmod_eq_zero_of_no_path (congrArg Prod.fst hi) (fun q => by cases q <;> decide)
            · exact pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.1) hi)
                (fun q => by cases q <;> decide)
            · exact pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.2.1) hi)
                (fun q => by cases q <;> decide)
            · exact pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.2.2) hi)
                (fun q => by cases q <;> decide)
          · have hi := idem_of_map g3_1_idem (f (Int.negSucc 2) (Int.negSucc 0) hij)
            refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
            · exact pmod_eq_zero_of_no_path (congrArg Prod.fst hi) (fun q => by cases q <;> decide)
            · exact pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.1) hi)
                (fun q => by cases q <;> decide)
            · exact pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.2.1) hi)
                (fun q => by cases q <;> decide)
            · exact pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.2.2) hi)
                (fun q => by cases q <;> decide)
        | 1 => exact absurd (by change (-2 : ℤ) - (-3) = p at hij; omega) hp.2.2.2.2.1
        | 2 => exact absurd (by change (-3 : ℤ) - (-3) = p at hij; omega) hp.2.2.2.1
        | _ + 3 => exact LinearMap.ext fun _ => PUnit.ext _ _
    | _ + 3 =>
      exact linearMap_eq_of_punit_dom _ _

/-- The 9 distinguished homogeneous endomorphisms in `EndDeg pRes`. -/
private def projE0_0 : Obj0 →ₗ[Alg13] Obj0 where
  toFun x := (x.1, 0, 0, 0)
  map_add' _ _ := by simp [Prod.mk_add_mk]
  map_smul' _ _ := by simp [Prod.smul_mk]

private def projE0_1 : Obj1 →ₗ[Alg13] Obj1 where
  toFun x := (x.1, 0, 0, 0)
  map_add' _ _ := by simp [Prod.mk_add_mk]
  map_smul' _ _ := by simp [Prod.smul_mk]

private def projE0_2 : Obj2 →ₗ[Alg13] Obj2 where
  toFun x := (x.1, 0)
  map_add' _ _ := by simp [Prod.mk_add_mk]
  map_smul' _ _ := by simp [Prod.smul_mk]

private def projE0_3 : Obj3 →ₗ[Alg13] Obj3 where
  toFun x := (x.1, 0)
  map_add' _ _ := by simp [Prod.mk_add_mk]
  map_smul' _ _ := by simp [Prod.smul_mk]

private def mapE0 : EndDeg pRes 0
  | Int.ofNat 0, Int.ofNat 0, _ => projE0_0
  | Int.negSucc 0, Int.negSucc 0, _ => projE0_1
  | Int.negSucc 1, Int.negSucc 1, _ => projE0_2
  | Int.negSucc 2, Int.negSucc 2, _ => projE0_3
  | _, _, _ => 0

private def projE1_0 : Obj0 →ₗ[Alg13] Obj0 where
  toFun x := (0, x.2.1, 0, 0)
  map_add' _ _ := by simp [Prod.mk_add_mk]
  map_smul' _ _ := by simp [Prod.smul_mk]

private def projE1_1 : Obj1 →ₗ[Alg13] Obj1 where
  toFun x := (0, x.2.1, 0, 0)
  map_add' _ _ := by simp [Prod.mk_add_mk]
  map_smul' _ _ := by simp [Prod.smul_mk]

private def mapE1 : EndDeg pRes 0
  | Int.ofNat 0, Int.ofNat 0, _ => projE1_0
  | Int.negSucc 0, Int.negSucc 0, _ => projE1_1
  | _, _, _ => 0

private def projE2_0 : Obj0 →ₗ[Alg13] Obj0 where
  toFun x := (0, 0, x.2.2.1, 0)
  map_add' _ _ := by simp [Prod.mk_add_mk]
  map_smul' _ _ := by simp [Prod.smul_mk]

private def projE2_1 : Obj1 →ₗ[Alg13] Obj1 where
  toFun x := (0, 0, x.2.2.1, x.2.2.2)
  map_add' _ _ := Prod.ext (add_zero 0).symm (Prod.ext (add_zero 0).symm rfl)
  map_smul' a _ := Prod.ext (smul_zero a).symm (Prod.ext (smul_zero a).symm rfl)

private def projE2_2 : Obj2 →ₗ[Alg13] Obj2 where
  toFun x := (0, x.2)
  map_add' _ _ := by simp [Prod.mk_add_mk]
  map_smul' _ _ := by simp [Prod.smul_mk]

private def projE2_3 : Obj3 →ₗ[Alg13] Obj3 where
  toFun x := (0, x.2)
  map_add' _ _ := by simp [Prod.mk_add_mk]
  map_smul' _ _ := by simp [Prod.smul_mk]

private def mapE2 : EndDeg pRes 0
  | Int.ofNat 0, Int.ofNat 0, _ => projE2_0
  | Int.negSucc 0, Int.negSucc 0, _ => projE2_1
  | Int.negSucc 1, Int.negSucc 1, _ => projE2_2
  | Int.negSucc 2, Int.negSucc 2, _ => projE2_3
  | _, _, _ => 0

private def projE3_0 : Obj0 →ₗ[Alg13] Obj0 where
  toFun x := (0, 0, 0, x.2.2.2)
  map_add' _ _ := by simp [Prod.mk_add_mk]
  map_smul' _ _ := by simp [Prod.smul_mk]

private def mapE3 : EndDeg pRes 0
  | Int.ofNat 0, Int.ofNat 0, _ => projE3_0
  | _, _, _ => 0

private def projAl_0 : Obj0 →ₗ[Alg13] Obj0 where
  toFun x := (0, x.1, 0, 0)
  map_add' _ _ := by simp [Prod.mk_add_mk]
  map_smul' _ _ := by simp [Prod.smul_mk]

private def projAl_1 : Obj1 →ₗ[Alg13] Obj1 where
  toFun x := (0, rA x.1, 0, 0)
  map_add' _ _ := by simp [Prod.mk_add_mk, map_add]
  map_smul' _ _ := by simp [Prod.smul_mk, map_smul]

private def mapAl : EndDeg pRes 0
  | Int.ofNat 0, Int.ofNat 0, _ => projAl_0
  | Int.negSucc 0, Int.negSucc 0, _ => projAl_1
  | _, _, _ => 0

private def projBe : Obj1 →ₗ[Alg13] Obj0 where
  toFun x := (0, 0, x.2.1, 0)
  map_add' _ _ := by simp [Prod.mk_add_mk]
  map_smul' _ _ := by simp [Prod.smul_mk]

private def mapBe : EndDeg pRes 1
  | Int.negSucc 0, Int.ofNat 0, _ => projBe
  | _, _, _ => 0

private def projGa : Obj3 →ₗ[Alg13] Obj0 where
  toFun x := (0, 0, 0, x.2)
  map_add' _ _ := by simp [Prod.mk_add_mk]
  map_smul' _ _ := by simp [Prod.smul_mk]

private def mapGa : EndDeg pRes 3
  | Int.negSucc 2, Int.ofNat 0, _ => projGa
  | _, _, _ => 0

private def projDe : Obj3 →ₗ[Alg13] Obj0 where
  toFun x := (0, 0, 0, x.1)
  map_add' _ _ := by simp [Prod.mk_add_mk]
  map_smul' _ _ := by simp [Prod.smul_mk]

private def mapDe : EndDeg pRes 3
  | Int.negSucc 2, Int.ofNat 0, _ => projDe
  | _, _, _ => 0

private def projH_1 : Obj1 →ₗ[Alg13] Obj1 where
  toFun x := (0, 0, x.1, 0)
  map_add' _ _ := by simp [Prod.mk_add_mk]
  map_smul' _ _ := by simp [Prod.smul_mk]

private def projH_2 : Obj2 →ₗ[Alg13] Obj2 where
  toFun x := (0, x.1)
  map_add' _ _ := by simp [Prod.mk_add_mk]
  map_smul' _ _ := by simp [Prod.smul_mk]

private def projH_3 : Obj3 →ₗ[Alg13] Obj3 where
  toFun x := (0, x.1)
  map_add' _ _ := by simp [Prod.mk_add_mk]
  map_smul' _ _ := by simp [Prod.smul_mk]

private def mapH : EndDeg pRes 0
  | Int.negSucc 0, Int.negSucc 0, _ => projH_1
  | Int.negSucc 1, Int.negSucc 1, _ => projH_2
  | Int.negSucc 2, Int.negSucc 2, _ => projH_3
  | _, _, _ => 0

end EndDegMaps

section EndDegAlgebra

private lemma algMap_smul_pmod_val {v : Vertex} (c : ℂ) (x : PMod v) (p : BPath) :
    ((algebraMap ℂ Alg13 c) • x).val.val p = c * x.val.val p := by
  change (algMul (c • (1 : Alg13)) x.val).val p = c * x.val.val p
  cases p <;> dsimp [algMul, alg13_smul_val, alg13_one_val, algOne] <;> ring

private noncomputable def cSmulPMod (c : ℂ) {v : Vertex} : PMod v →ₗ[Alg13] PMod v :=
  smulLinear c LinearMap.id

private lemma cSmulPMod_val (c : ℂ) {v : Vertex} (x : PMod v) (p : BPath) :
    (cSmulPMod c x).val.val p = c * x.val.val p :=
  algMap_smul_pmod_val c x p

private lemma pmod_sub_val {v : Vertex} (x y : PMod v) (p : BPath) :
    (x - y).val.val p = x.val.val p - y.val.val p := rfl

private lemma pGen_v1 : (pGen .v1).val.val .v1 = 1 := rfl
private lemma pGen_v2 : (pGen .v2).val.val .v2 = 1 := rfl
private lemma pGen_v3 : (pGen .v3).val.val .v3 = 1 := rfl
private lemma pGen_u1 : (pGen .u1).val.val .u1 = 1 := rfl
private lemma pGen_u2 : (pGen .u2).val.val .u2 = 1 := rfl
private lemma pGen_w  : (pGen .w).val.val  .w  = 1 := rfl

/-- Typed component linear maps for `EndDeg pRes d` avoiding `pRes.obj` transparency issues. -/
private def lin00 (f : EndDeg pRes 0) : Obj0 →ₗ[Alg13] Obj0 :=
  f (Int.ofNat 0) (Int.ofNat 0) rfl
private def lin11 (f : EndDeg pRes 0) : Obj1 →ₗ[Alg13] Obj1 :=
  f (Int.negSucc 0) (Int.negSucc 0) rfl
private def lin22 (f : EndDeg pRes 0) : Obj2 →ₗ[Alg13] Obj2 :=
  f (Int.negSucc 1) (Int.negSucc 1) rfl
private def lin33 (f : EndDeg pRes 0) : Obj3 →ₗ[Alg13] Obj3 :=
  f (Int.negSucc 2) (Int.negSucc 2) rfl
private def lin10 (f : EndDeg pRes 1) : Obj1 →ₗ[Alg13] Obj0 :=
  f (Int.negSucc 0) (Int.ofNat 0) (by decide)
private def lin21 (f : EndDeg pRes 1) : Obj2 →ₗ[Alg13] Obj1 :=
  f (Int.negSucc 1) (Int.negSucc 0) (by decide)
private def lin32 (f : EndDeg pRes 1) : Obj3 →ₗ[Alg13] Obj2 :=
  f (Int.negSucc 2) (Int.negSucc 1) (by decide)
private def lin30 (f : EndDeg pRes 3) : Obj3 →ₗ[Alg13] Obj0 :=
  f (Int.negSucc 2) (Int.ofNat 0) (by decide)
private def lin01 (f : EndDeg pRes (-1)) : Obj0 →ₗ[Alg13] Obj1 :=
  f (Int.ofNat 0) (Int.negSucc 0) (by decide)
private def lin12 (f : EndDeg pRes (-1)) : Obj1 →ₗ[Alg13] Obj2 :=
  f (Int.negSucc 0) (Int.negSucc 1) (by decide)
private def lin23 (f : EndDeg pRes (-1)) : Obj2 →ₗ[Alg13] Obj3 :=
  f (Int.negSucc 1) (Int.negSucc 2) (by decide)
private def lin02 (f : EndDeg pRes (-2)) : Obj0 →ₗ[Alg13] Obj2 :=
  f (Int.ofNat 0) (Int.negSucc 1) (by decide)
private def lin13 (f : EndDeg pRes (-2)) : Obj1 →ₗ[Alg13] Obj3 :=
  f (Int.negSucc 0) (Int.negSucc 2) (by decide)
private def lin03 (f : EndDeg pRes (-3)) : Obj0 →ₗ[Alg13] Obj3 :=
  f (Int.ofNat 0) (Int.negSucc 2) (by decide)

private noncomputable def endDiff0 (f : EndDeg pRes 0) : EndDeg pRes 1 := endDiff ℂ 0 f
private noncomputable def endDiffNeg1 (r : EndDeg pRes (-1)) : EndDeg pRes 0 := endDiff ℂ (-1) r
private noncomputable def endDiffNeg3 (r : EndDeg pRes (-3)) : EndDeg pRes (-2) := endDiff ℂ (-3) r

private def endMul00 (g f : EndDeg pRes 0) : EndDeg pRes 0 := endMul g f
private def endMul01 (g : EndDeg pRes 0) (f : EndDeg pRes 1) : EndDeg pRes 1 := endMul g f
private def endMul10 (g : EndDeg pRes 1) (f : EndDeg pRes 0) : EndDeg pRes 1 := endMul g f
private def endMul03 (g : EndDeg pRes 0) (f : EndDeg pRes 3) : EndDeg pRes 3 := endMul g f
private def endMul30 (g : EndDeg pRes 3) (f : EndDeg pRes 0) : EndDeg pRes 3 := endMul g f

private lemma lin00_zero : lin00 0 = 0 := rfl
private lemma lin11_zero : lin11 0 = 0 := rfl
private lemma lin22_zero : lin22 0 = 0 := rfl
private lemma lin33_zero : lin33 0 = 0 := rfl
private lemma lin10_zero : lin10 0 = 0 := rfl
private lemma lin21_zero : lin21 0 = 0 := rfl
private lemma lin32_zero : lin32 0 = 0 := rfl
private lemma lin30_zero : lin30 0 = 0 := rfl
private lemma lin02_zero : lin02 0 = 0 := rfl

private lemma lin00_add (f g : EndDeg pRes 0) (v : Obj0) :
    lin00 (f + g) v = lin00 f v + lin00 g v := rfl
private lemma lin10_add (f g : EndDeg pRes 1) (v : Obj1) :
    lin10 (f + g) v = lin10 f v + lin10 g v := rfl
private lemma lin21_add (f g : EndDeg pRes 1) (v : Obj2) :
    lin21 (f + g) v = lin21 f v + lin21 g v := rfl
private lemma lin32_add (f g : EndDeg pRes 1) (v : Obj3) :
    lin32 (f + g) v = lin32 f v + lin32 g v := rfl
private lemma lin30_add (f g : EndDeg pRes 3) (v : Obj3) :
    lin30 (f + g) v = lin30 f v + lin30 g v := rfl

private lemma lin00_sub (f g : EndDeg pRes 0) (v : Obj0) :
    lin00 (f - g) v = lin00 f v - lin00 g v := rfl
private lemma lin11_sub (f g : EndDeg pRes 0) (v : Obj1) :
    lin11 (f - g) v = lin11 f v - lin11 g v := rfl
private lemma lin22_sub (f g : EndDeg pRes 0) (v : Obj2) :
    lin22 (f - g) v = lin22 f v - lin22 g v := rfl
private lemma lin33_sub (f g : EndDeg pRes 0) (v : Obj3) :
    lin33 (f - g) v = lin33 f v - lin33 g v := rfl
private lemma lin10_sub (f g : EndDeg pRes 1) (v : Obj1) :
    lin10 (f - g) v = lin10 f v - lin10 g v := rfl
private lemma lin21_sub (f g : EndDeg pRes 1) (v : Obj2) :
    lin21 (f - g) v = lin21 f v - lin21 g v := rfl
private lemma lin32_sub (f g : EndDeg pRes 1) (v : Obj3) :
    lin32 (f - g) v = lin32 f v - lin32 g v := rfl

private lemma lin00_csmul (c : ℂ) (f : EndDeg pRes 0) (v : Obj0) :
    lin00 (c • f) v = (algebraMap ℂ Alg13 c) • lin00 f v := rfl
private lemma lin11_csmul (c : ℂ) (f : EndDeg pRes 0) (v : Obj1) :
    lin11 (c • f) v = (algebraMap ℂ Alg13 c) • lin11 f v := rfl
private lemma lin22_csmul (c : ℂ) (f : EndDeg pRes 0) (v : Obj2) :
    lin22 (c • f) v = (algebraMap ℂ Alg13 c) • lin22 f v := rfl
private lemma lin33_csmul (c : ℂ) (f : EndDeg pRes 0) (v : Obj3) :
    lin33 (c • f) v = (algebraMap ℂ Alg13 c) • lin33 f v := rfl
private lemma lin10_csmul (c : ℂ) (f : EndDeg pRes 1) (v : Obj1) :
    lin10 (c • f) v = (algebraMap ℂ Alg13 c) • lin10 f v := rfl
private lemma lin21_csmul (c : ℂ) (f : EndDeg pRes 1) (v : Obj2) :
    lin21 (c • f) v = (algebraMap ℂ Alg13 c) • lin21 f v := rfl
private lemma lin32_csmul (c : ℂ) (f : EndDeg pRes 1) (v : Obj3) :
    lin32 (c • f) v = (algebraMap ℂ Alg13 c) • lin32 f v := rfl
private lemma lin30_csmul (c : ℂ) (f : EndDeg pRes 3) (v : Obj3) :
    lin30 (c • f) v = (algebraMap ℂ Alg13 c) • lin30 f v := rfl

private lemma lin00_endMul00 (g f : EndDeg pRes 0) (v : Obj0) :
    lin00 (endMul00 g f) v = lin00 g (lin00 f v) := rfl
private lemma lin11_endMul00 (g f : EndDeg pRes 0) (v : Obj1) :
    lin11 (endMul00 g f) v = lin11 g (lin11 f v) := rfl
private lemma lin22_endMul00 (g f : EndDeg pRes 0) (v : Obj2) :
    lin22 (endMul00 g f) v = lin22 g (lin22 f v) := rfl
private lemma lin33_endMul00 (g f : EndDeg pRes 0) (v : Obj3) :
    lin33 (endMul00 g f) v = lin33 g (lin33 f v) := rfl
private lemma lin10_endMul01 (g : EndDeg pRes 0) (f : EndDeg pRes 1) (v : Obj1) :
    lin10 (endMul01 g f) v = lin00 g (lin10 f v) := rfl
private lemma lin21_endMul01 (g : EndDeg pRes 0) (f : EndDeg pRes 1) (v : Obj2) :
    lin21 (endMul01 g f) v = lin11 g (lin21 f v) := rfl
private lemma lin32_endMul01 (g : EndDeg pRes 0) (f : EndDeg pRes 1) (v : Obj3) :
    lin32 (endMul01 g f) v = lin22 g (lin32 f v) := rfl
private lemma lin10_endMul10 (g : EndDeg pRes 1) (f : EndDeg pRes 0) (v : Obj1) :
    lin10 (endMul10 g f) v = lin10 g (lin11 f v) := rfl
private lemma lin21_endMul10 (g : EndDeg pRes 1) (f : EndDeg pRes 0) (v : Obj2) :
    lin21 (endMul10 g f) v = lin21 g (lin22 f v) := rfl
private lemma lin32_endMul10 (g : EndDeg pRes 1) (f : EndDeg pRes 0) (v : Obj3) :
    lin32 (endMul10 g f) v = lin32 g (lin33 f v) := rfl
private lemma lin30_endMul03 (g : EndDeg pRes 0) (f : EndDeg pRes 3) (v : Obj3) :
    lin30 (endMul03 g f) v = lin00 g (lin30 f v) := rfl
private lemma lin30_endMul30 (g : EndDeg pRes 3) (f : EndDeg pRes 0) (v : Obj3) :
    lin30 (endMul30 g f) v = lin30 g (lin33 f v) := rfl

private lemma lin00_mapH (v : Obj0) : lin00 mapH v = 0 := rfl
private lemma lin11_mapH (v : Obj1) : lin11 mapH v = (0, 0, v.1, 0) := rfl
private lemma lin22_mapH (v : Obj2) : lin22 mapH v = (0, v.1) := rfl
private lemma lin33_mapH (v : Obj3) : lin33 mapH v = (0, v.1) := rfl
private lemma lin30_mapDe (v : Obj3) : lin30 mapDe v = (0, 0, 0, v.1) := rfl

private lemma endDeg0_eq {f g : EndDeg pRes 0}
    (h0 : lin00 f = lin00 g) (h1 : lin11 f = lin11 g)
    (h2 : lin22 f = lin22 g) (h3 : lin33 f = lin33 g) : f = g := by
  funext i j hij
  have hji : j = i := by omega
  subst j
  cases i with
  | ofNat n =>
    match n with
    | 0 => exact h0
    | _ + 1 => exact LinearMap.ext fun _ => PUnit.ext _ _
  | negSucc n =>
    match n with
    | 0 => exact h1
    | 1 => exact h2
    | 2 => exact h3
    | _ + 3 => exact LinearMap.ext fun _ => PUnit.ext _ _

private lemma endDeg1_eq {f g : EndDeg pRes 1}
    (h1 : lin10 f = lin10 g) (h2 : lin21 f = lin21 g) (h3 : lin32 f = lin32 g) : f = g := by
  funext i j hij
  cases i with
  | ofNat n =>
    have hj : j = Int.ofNat (n + 1) := by
      have : j - (n : ℤ) = 1 := hij
      change j = ((n + 1 : ℕ) : ℤ); omega
    subst hj
    exact LinearMap.ext fun _ => PUnit.ext _ _
  | negSucc n =>
    match n with
    | 0 =>
      have hj : j = Int.ofNat 0 := by change j - (-1 : ℤ) = 1 at hij; change j = 0; omega
      subst hj; exact h1
    | 1 =>
      have hj : j = Int.negSucc 0 := by change j - (-2 : ℤ) = 1 at hij; change j = -1; omega
      subst hj; exact h2
    | 2 =>
      have hj : j = Int.negSucc 1 := by change j - (-3 : ℤ) = 1 at hij; change j = -2; omega
      subst hj; exact h3
    | _ + 3 => exact linearMap_eq_of_punit_dom _ _

private lemma endDeg3_eq {f g : EndDeg pRes 3} (h3 : lin30 f = lin30 g) : f = g := by
  funext i j hij
  cases i with
  | ofNat n =>
    have hj : j = Int.ofNat (n + 3) := by
      have : j - (n : ℤ) = 3 := hij
      change j = ((n + 3 : ℕ) : ℤ); omega
    subst hj
    exact LinearMap.ext fun _ => PUnit.ext _ _
  | negSucc n =>
    match n with
    | 0 =>
      have hj : j = Int.ofNat 2 := by
        change j - (-1 : ℤ) = 3 at hij; change j = (2 : ℤ); omega
      subst hj; exact LinearMap.ext fun _ => PUnit.ext _ _
    | 1 =>
      have hj : j = Int.ofNat 1 := by
        change j - (-2 : ℤ) = 3 at hij; change j = (1 : ℤ); omega
      subst hj; exact LinearMap.ext fun _ => PUnit.ext _ _
    | 2 =>
      have hj : j = Int.ofNat 0 := by change j - (-3 : ℤ) = 3 at hij; change j = 0; omega
      subst hj; exact h3
    | _ + 3 => exact linearMap_eq_of_punit_dom _ _

private lemma endDegNeg1_eq {f g : EndDeg pRes (-1)}
    (h0 : lin01 f = lin01 g) (h1 : lin12 f = lin12 g) (h2 : lin23 f = lin23 g) : f = g := by
  funext i j hij
  cases i with
  | ofNat n =>
    match n with
    | 0 =>
      have hj : j = Int.negSucc 0 := by change j - (0 : ℤ) = -1 at hij; change j = -1; omega
      subst hj; exact h0
    | _ + 1 => exact linearMap_eq_of_punit_dom _ _
  | negSucc n =>
    match n with
    | 0 =>
      have hj : j = Int.negSucc 1 := by change j - (-1 : ℤ) = -1 at hij; change j = -2; omega
      subst hj; exact h1
    | 1 =>
      have hj : j = Int.negSucc 2 := by change j - (-2 : ℤ) = -1 at hij; change j = -3; omega
      subst hj; exact h2
    | 2 =>
      have hj : j = Int.negSucc 3 := by
        change j - (-3 : ℤ) = -1 at hij; change j = (-4 : ℤ); omega
      subst hj; exact LinearMap.ext fun _ => PUnit.ext _ _
    | _ + 3 => exact linearMap_eq_of_punit_dom _ _

private lemma endDegNeg2_eq {f g : EndDeg pRes (-2)}
    (h0 : lin02 f = lin02 g) (h1 : lin13 f = lin13 g) : f = g := by
  funext i j hij
  cases i with
  | ofNat n =>
    match n with
    | 0 =>
      have hj : j = Int.negSucc 1 := by change j - (0 : ℤ) = -2 at hij; change j = -2; omega
      subst hj; exact h0
    | _ + 1 => exact linearMap_eq_of_punit_dom _ _
  | negSucc n =>
    match n with
    | 0 =>
      have hj : j = Int.negSucc 2 := by change j - (-1 : ℤ) = -2 at hij; change j = -3; omega
      subst hj; exact h1
    | 1 =>
      have hj : j = Int.negSucc 3 := by
        change j - (-2 : ℤ) = -2 at hij; change j = (-4 : ℤ); omega
      subst hj; exact LinearMap.ext fun _ => PUnit.ext _ _
    | 2 =>
      have hj : j = Int.negSucc 4 := by
        change j - (-3 : ℤ) = -2 at hij; change j = (-5 : ℤ); omega
      subst hj; exact LinearMap.ext fun _ => PUnit.ext _ _
    | _ + 3 => exact linearMap_eq_of_punit_dom _ _

private lemma endDegNeg3_eq {f g : EndDeg pRes (-3)} (h0 : lin03 f = lin03 g) : f = g := by
  funext i j hij
  cases i with
  | ofNat n =>
    match n with
    | 0 =>
      have hj : j = Int.negSucc 2 := by change j - (0 : ℤ) = -3 at hij; change j = -3; omega
      subst hj; exact h0
    | _ + 1 => exact linearMap_eq_of_punit_dom _ _
  | negSucc n =>
    match n with
    | 0 =>
      have hj : j = Int.negSucc 3 := by
        change j - (-1 : ℤ) = -3 at hij; change j = (-4 : ℤ); omega
      subst hj; exact LinearMap.ext fun _ => PUnit.ext _ _
    | 1 =>
      have hj : j = Int.negSucc 4 := by
        change j - (-2 : ℤ) = -3 at hij; change j = (-5 : ℤ); omega
      subst hj; exact LinearMap.ext fun _ => PUnit.ext _ _
    | 2 =>
      have hj : j = Int.negSucc 5 := by
        change j - (-3 : ℤ) = -3 at hij; change j = (-6 : ℤ); omega
      subst hj; exact LinearMap.ext fun _ => PUnit.ext _ _
    | _ + 3 => exact linearMap_eq_of_punit_dom _ _

private lemma smul_intSign_0 {M' : Type} [AddCommGroup M'] [Module Alg13 M'] (x : M') :
    (algebraMap ℂ Alg13 (intSign ℂ 0)) • x = x := by
  have : intSign ℂ 0 = 1 := by simp [intSign]
  rw [this, map_one, one_smul]

private lemma smul_intSign_neg1 {M' : Type} [AddCommGroup M'] [Module Alg13 M'] (x : M') :
    (algebraMap ℂ Alg13 (intSign ℂ (-1))) • x = -x := by
  have : intSign ℂ (-1) = -1 := by simp [intSign]
  rw [this, map_neg, map_one, neg_smul, one_smul]

private lemma smul_intSign_1 {M' : Type} [AddCommGroup M'] [Module Alg13 M'] (x : M') :
    (algebraMap ℂ Alg13 (intSign ℂ 1)) • x = -x := by
  have : intSign ℂ 1 = -1 := by simp [intSign]
  rw [this, map_neg, map_one, neg_smul, one_smul]

private lemma smul_intSign_3 {M' : Type} [AddCommGroup M'] [Module Alg13 M'] (x : M') :
    (algebraMap ℂ Alg13 (intSign ℂ 3)) • x = -x := by
  have : intSign ℂ 3 = -1 := by simp [intSign]
  rw [this, map_neg, map_one, neg_smul, one_smul]

private lemma lin10_endDiff0 (f : EndDeg pRes 0) (v : Obj1) :
    lin10 (endDiff0 f) v = dNeg1 (lin11 f v) - lin00 f (dNeg1 v) := by
  change dNeg1 (lin11 f v) - (algebraMap ℂ Alg13 (intSign ℂ 0)) • lin00 f (dNeg1 v) = _
  rw [smul_intSign_0]

private lemma lin21_endDiff0 (f : EndDeg pRes 0) (v : Obj2) :
    lin21 (endDiff0 f) v = dNeg2 (lin22 f v) - lin11 f (dNeg2 v) := by
  change dNeg2 (lin22 f v) - (algebraMap ℂ Alg13 (intSign ℂ 0)) • lin11 f (dNeg2 v) = _
  rw [smul_intSign_0]

private lemma lin32_endDiff0 (f : EndDeg pRes 0) (v : Obj3) :
    lin32 (endDiff0 f) v = dNeg3 (lin33 f v) - lin22 f (dNeg3 v) := by
  change dNeg3 (lin33 f v) - (algebraMap ℂ Alg13 (intSign ℂ 0)) • lin22 f (dNeg3 v) = _
  rw [smul_intSign_0]

private lemma lin00_endDiffNeg1 (r : EndDeg pRes (-1)) (v : Obj0) :
    lin00 (endDiffNeg1 r) v = dNeg1 (lin01 r v) := by
  let φ : PUnit →ₗ[Alg13] Obj0 := r (Int.ofNat 1) (Int.ofNat 0) (by decide)
  change dNeg1 (lin01 r v) - (algebraMap ℂ Alg13 (intSign ℂ (-1))) • φ 0 = _
  rw [map_zero, smul_zero, sub_zero]

private lemma lin11_endDiffNeg1 (r : EndDeg pRes (-1)) (v : Obj1) :
    lin11 (endDiffNeg1 r) v = dNeg2 (lin12 r v) + lin01 r (dNeg1 v) := by
  change dNeg2 (lin12 r v) - (algebraMap ℂ Alg13 (intSign ℂ (-1))) • lin01 r (dNeg1 v) = _
  rw [smul_intSign_neg1, sub_neg_eq_add]

private lemma lin22_endDiffNeg1 (r : EndDeg pRes (-1)) (v : Obj2) :
    lin22 (endDiffNeg1 r) v = dNeg3 (lin23 r v) + lin12 r (dNeg2 v) := by
  change dNeg3 (lin23 r v) - (algebraMap ℂ Alg13 (intSign ℂ (-1))) • lin12 r (dNeg2 v) = _
  rw [smul_intSign_neg1, sub_neg_eq_add]

private lemma lin33_endDiffNeg1 (r : EndDeg pRes (-1)) (v : Obj3) :
    lin33 (endDiffNeg1 r) v = lin23 r (dNeg3 v) := by
  change (0 : Obj3) - (algebraMap ℂ Alg13 (intSign ℂ (-1))) • lin23 r (dNeg3 v) = _
  rw [smul_intSign_neg1, zero_sub, neg_neg]

private lemma lin02_endDiffNeg3 (r : EndDeg pRes (-3)) (v : Obj0) :
    lin02 (endDiffNeg3 r) v = dNeg3 (lin03 r v) := by
  let φ : PUnit →ₗ[Alg13] Obj2 := r (Int.ofNat 1) (Int.negSucc 1) (by decide)
  change dNeg3 (lin03 r v) - (algebraMap ℂ Alg13 (intSign ℂ (-3))) • φ 0 = _
  rw [map_zero, smul_zero, sub_zero]

/-- Degree-0, degree-1, and degree-3 parts of `G 1`. -/
private noncomputable def g1Deg0 (x : HVec) : EndDeg pRes 0 :=
  x .e0 • mapE0 + x .e1 • mapE1 + x .e2 • mapE2 + x .e3 • mapE3 + x .al • mapAl

private noncomputable def g1Deg1 (x : HVec) : EndDeg pRes 1 :=
  x .be • mapBe

private noncomputable def g1Deg3 (x : HVec) : EndDeg pRes 3 :=
  x .ga • mapGa + x .de • mapDe

private lemma lin00_g1Deg0 (x : HVec) (v : Obj0) :
    lin00 (g1Deg0 x) v =
      (cSmulPMod (x .e0) v.1,
       cSmulPMod (x .e1) v.2.1 + cSmulPMod (x .al) v.1,
       cSmulPMod (x .e2) v.2.2.1,
       cSmulPMod (x .e3) v.2.2.2) := by
  refine Prod.ext (pmod_ext fun p => ?_) (Prod.ext (pmod_ext fun p => ?_)
    (Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_)))
  · change (cSmulPMod (x .e0) v.1 + cSmulPMod (x .e1) 0 + cSmulPMod (x .e2) 0 +
      cSmulPMod (x .e3) 0 + cSmulPMod (x .al) 0).val.val p = (cSmulPMod (x .e0) v.1).val.val p
    simp only [pmod_add_val, cSmulPMod_val, pmod_zero_val]; ring
  · change (cSmulPMod (x .e0) 0 + cSmulPMod (x .e1) v.2.1 + cSmulPMod (x .e2) 0 +
      cSmulPMod (x .e3) 0 + cSmulPMod (x .al) v.1).val.val p =
      (cSmulPMod (x .e1) v.2.1 + cSmulPMod (x .al) v.1).val.val p
    simp only [pmod_add_val, cSmulPMod_val, pmod_zero_val]; ring
  · change (cSmulPMod (x .e0) 0 + cSmulPMod (x .e1) 0 + cSmulPMod (x .e2) v.2.2.1 +
      cSmulPMod (x .e3) 0 + cSmulPMod (x .al) 0).val.val p = (cSmulPMod (x .e2) v.2.2.1).val.val p
    simp only [pmod_add_val, cSmulPMod_val, pmod_zero_val]; ring
  · change (cSmulPMod (x .e0) 0 + cSmulPMod (x .e1) 0 + cSmulPMod (x .e2) 0 +
      cSmulPMod (x .e3) v.2.2.2 + cSmulPMod (x .al) 0).val.val p =
      (cSmulPMod (x .e3) v.2.2.2).val.val p
    simp only [pmod_add_val, cSmulPMod_val, pmod_zero_val]; ring

private lemma lin11_g1Deg0 (x : HVec) (v : Obj1) :
    lin11 (g1Deg0 x) v =
      (cSmulPMod (x .e0) v.1,
       cSmulPMod (x .e1) v.2.1 + cSmulPMod (x .al) (rA v.1),
       cSmulPMod (x .e2) v.2.2.1,
       cSmulPMod (x .e2) v.2.2.2) := by
  refine Prod.ext (pmod_ext fun p => ?_) (Prod.ext (pmod_ext fun p => ?_)
    (Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_)))
  · change (cSmulPMod (x .e0) v.1 + cSmulPMod (x .e1) 0 + cSmulPMod (x .e2) 0 +
      cSmulPMod (x .e3) 0 + cSmulPMod (x .al) 0).val.val p = (cSmulPMod (x .e0) v.1).val.val p
    simp only [pmod_add_val, cSmulPMod_val, pmod_zero_val]; ring
  · change (cSmulPMod (x .e0) 0 + cSmulPMod (x .e1) v.2.1 + cSmulPMod (x .e2) 0 +
      cSmulPMod (x .e3) 0 + cSmulPMod (x .al) (rA v.1)).val.val p =
      (cSmulPMod (x .e1) v.2.1 + cSmulPMod (x .al) (rA v.1)).val.val p
    simp only [pmod_add_val, cSmulPMod_val, pmod_zero_val]; ring
  · change (cSmulPMod (x .e0) 0 + cSmulPMod (x .e1) 0 + cSmulPMod (x .e2) v.2.2.1 +
      cSmulPMod (x .e3) 0 + cSmulPMod (x .al) 0).val.val p = (cSmulPMod (x .e2) v.2.2.1).val.val p
    simp only [pmod_add_val, cSmulPMod_val, pmod_zero_val]; ring
  · change (cSmulPMod (x .e0) 0 + cSmulPMod (x .e1) 0 + cSmulPMod (x .e2) v.2.2.2 +
      cSmulPMod (x .e3) 0 + cSmulPMod (x .al) 0).val.val p = (cSmulPMod (x .e2) v.2.2.2).val.val p
    simp only [pmod_add_val, cSmulPMod_val, pmod_zero_val]; ring

private lemma lin22_g1Deg0 (x : HVec) (v : Obj2) :
    lin22 (g1Deg0 x) v = (cSmulPMod (x .e0) v.1, cSmulPMod (x .e2) v.2) := by
  refine Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_)
  · change (cSmulPMod (x .e0) v.1 + cSmulPMod (x .e1) 0 + cSmulPMod (x .e2) 0 +
      cSmulPMod (x .e3) 0 + cSmulPMod (x .al) 0).val.val p = (cSmulPMod (x .e0) v.1).val.val p
    simp only [pmod_add_val, cSmulPMod_val, pmod_zero_val]; ring
  · change (cSmulPMod (x .e0) 0 + cSmulPMod (x .e1) 0 + cSmulPMod (x .e2) v.2 +
      cSmulPMod (x .e3) 0 + cSmulPMod (x .al) 0).val.val p = (cSmulPMod (x .e2) v.2).val.val p
    simp only [pmod_add_val, cSmulPMod_val, pmod_zero_val]; ring

private lemma lin33_g1Deg0 (x : HVec) (v : Obj3) :
    lin33 (g1Deg0 x) v = (cSmulPMod (x .e0) v.1, cSmulPMod (x .e2) v.2) := by
  refine Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_)
  · change (cSmulPMod (x .e0) v.1 + cSmulPMod (x .e1) 0 + cSmulPMod (x .e2) 0 +
      cSmulPMod (x .e3) 0 + cSmulPMod (x .al) 0).val.val p = (cSmulPMod (x .e0) v.1).val.val p
    simp only [pmod_add_val, cSmulPMod_val, pmod_zero_val]; ring
  · change (cSmulPMod (x .e0) 0 + cSmulPMod (x .e1) 0 + cSmulPMod (x .e2) v.2 +
      cSmulPMod (x .e3) 0 + cSmulPMod (x .al) 0).val.val p = (cSmulPMod (x .e2) v.2).val.val p
    simp only [pmod_add_val, cSmulPMod_val, pmod_zero_val]; ring

private lemma lin10_g1Deg1 (x : HVec) (v : Obj1) :
    lin10 (g1Deg1 x) v = (0, 0, cSmulPMod (x .be) v.2.1, 0) := by
  refine Prod.ext (pmod_ext fun p => ?_) (Prod.ext (pmod_ext fun p => ?_)
    (Prod.ext rfl (pmod_ext fun p => ?_))) <;>
    (change (cSmulPMod (x .be) 0).val.val p = 0; simp only [cSmulPMod_val, pmod_zero_val]; ring)

private lemma lin21_g1Deg1 (x : HVec) (v : Obj2) : lin21 (g1Deg1 x) v = 0 := by
  refine Prod.ext (pmod_ext fun p => ?_) (Prod.ext (pmod_ext fun p => ?_)
    (Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_))) <;>
    (change (cSmulPMod (x .be) 0).val.val p = 0; simp only [cSmulPMod_val, pmod_zero_val]; ring)

private lemma lin32_g1Deg1 (x : HVec) (v : Obj3) : lin32 (g1Deg1 x) v = 0 := by
  refine Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_) <;>
    (change (cSmulPMod (x .be) 0).val.val p = 0; simp only [cSmulPMod_val, pmod_zero_val]; ring)

private lemma lin30_g1Deg3 (x : HVec) (v : Obj3) :
    lin30 (g1Deg3 x) v = (0, 0, 0, cSmulPMod (x .ga) v.2 + cSmulPMod (x .de) v.1) := by
  refine Prod.ext (pmod_ext fun p => ?_) (Prod.ext (pmod_ext fun p => ?_)
    (Prod.ext (pmod_ext fun p => ?_) rfl)) <;>
    (change (cSmulPMod (x .ga) 0 + cSmulPMod (x .de) 0).val.val p = 0;
     simp only [pmod_add_val, cSmulPMod_val, pmod_zero_val]; ring)

private lemma endDiff_g1Deg0 (x : HVec) : endDiff0 (g1Deg0 x) = 0 := by
  apply endDeg1_eq
  · apply LinearMap.ext; intro v
    rw [lin10_endDiff0, lin11_g1Deg0, lin00_g1Deg0, lin10_zero]
    refine Prod.ext (pmod_ext fun p => ?_) (Prod.ext (pmod_ext fun p => ?_)
      (Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_)))
    · change (rAE (cSmulPMod (x .e0) v.1)).val.val p -
        (cSmulPMod (x .e0) (rAE v.1)).val.val p = 0
      simp only [cSmulPMod_val, rAE_val]
      cases p <;> dsimp [algMul, basisP] <;> simp only [cSmulPMod_val] <;> ring
    · change (rE (cSmulPMod (x .e1) v.2.1 + cSmulPMod (x .al) (rA v.1))).val.val p -
        (cSmulPMod (x .e1) (rE v.2.1) + cSmulPMod (x .al) (rAE v.1)).val.val p = 0
      simp only [pmod_add_val, cSmulPMod_val, rE_val, rAE_val]
      cases p <;> dsimp [algMul, basisP] <;>
        simp only [pmod_add_val, cSmulPMod_val, rA_val] <;>
        dsimp [algMul, basisP] <;> ring
    · change (rA (cSmulPMod (x .e2) v.2.2.1) + rF (cSmulPMod (x .e2) v.2.2.2)).val.val p -
        (cSmulPMod (x .e2) (rA v.2.2.1 + rF v.2.2.2)).val.val p = 0
      simp only [pmod_add_val, cSmulPMod_val, rA_val, rF_val]
      cases p <;> dsimp [algMul, basisP] <;> simp only [cSmulPMod_val] <;> ring
    · change (0 : ℂ) - (cSmulPMod (x .e3) 0).val.val p = 0
      simp only [cSmulPMod_val, pmod_zero_val]; ring
  · apply LinearMap.ext; intro v
    rw [lin21_endDiff0, lin22_g1Deg0, lin11_g1Deg0, lin21_zero]
    refine Prod.ext (pmod_ext fun p => ?_) (Prod.ext (pmod_ext fun p => ?_)
      (Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_)))
    · change (rB (cSmulPMod (x .e0) v.1)).val.val p - (cSmulPMod (x .e0) (rB v.1)).val.val p = 0
      simp only [cSmulPMod_val, rB_val]
      cases p <;> dsimp [algMul, basisP] <;> simp only [cSmulPMod_val] <;> ring
    · change (0 : ℂ) - (cSmulPMod (x .e1) 0 + cSmulPMod (x .al) (rA (rB v.1))).val.val p = 0
      simp only [pmod_add_val, cSmulPMod_val, pmod_zero_val, rA_val]
      cases p <;> dsimp [algMul, basisP] <;> simp only [rB_val] <;> dsimp [algMul, basisP] <;> ring
    · change (rB (cSmulPMod (x .e2) v.2)).val.val p - (cSmulPMod (x .e2) (rB v.2)).val.val p = 0
      simp only [cSmulPMod_val, rB_val]
      cases p <;> dsimp [algMul, basisP] <;> simp only [cSmulPMod_val] <;> ring
    · change (0 : ℂ) - (cSmulPMod (x .e2) 0).val.val p = 0
      simp only [cSmulPMod_val, pmod_zero_val]; ring
  · apply LinearMap.ext; intro v
    rw [lin32_endDiff0, lin33_g1Deg0, lin22_g1Deg0, lin32_zero]
    refine Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_)
    · change (rC (cSmulPMod (x .e0) v.1)).val.val p - (cSmulPMod (x .e0) (rC v.1)).val.val p = 0
      simp only [cSmulPMod_val, rC_val]
      cases p <;> dsimp [algMul, basisP] <;> simp only [cSmulPMod_val] <;> ring
    · change (rC (cSmulPMod (x .e2) v.2)).val.val p - (cSmulPMod (x .e2) (rC v.2)).val.val p = 0
      simp only [cSmulPMod_val, rC_val]
      cases p <;> dsimp [algMul, basisP] <;> simp only [cSmulPMod_val] <;> ring

private lemma endDiff_g1Deg1 (x : HVec) : endDiff ℂ 1 (g1Deg1 x) = 0 :=
  endDeg_eq_zero_of_other 2 (by decide) _

private lemma endDiff_g1Deg3 (x : HVec) : endDiff ℂ 3 (g1Deg3 x) = 0 :=
  endDeg_eq_zero_of_other 4 (by decide) _

private lemma endMul_g1Deg0_g1Deg0 (x y : HVec) :
    intSign ℂ 0 • endMul00 (g1Deg0 x) (g1Deg0 y) = g1Deg0 (hB2Fun x y) := by
  apply endDeg0_eq
  · apply LinearMap.ext; intro v
    rw [lin00_csmul, lin00_endMul00, smul_intSign_0, lin00_g1Deg0, lin00_g1Deg0, lin00_g1Deg0]
    refine Prod.ext (pmod_ext fun p => ?_) (Prod.ext (pmod_ext fun p => ?_)
      (Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_))) <;>
      (simp only [pmod_add_val, cSmulPMod_val, hB2Fun]; ring)
  · apply LinearMap.ext; intro v
    rw [lin11_csmul, lin11_endMul00, smul_intSign_0, lin11_g1Deg0, lin11_g1Deg0, lin11_g1Deg0]
    refine Prod.ext (pmod_ext fun p => ?_) (Prod.ext (pmod_ext fun p => ?_)
      (Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_)))
    · simp only [cSmulPMod_val, hB2Fun]; ring
    · simp only [pmod_add_val, cSmulPMod_val, rA_val, hB2Fun]
      cases p <;> dsimp [algMul, basisP] <;> simp only [cSmulPMod_val] <;> ring
    · simp only [cSmulPMod_val, hB2Fun]; ring
    · simp only [cSmulPMod_val, hB2Fun]; ring
  · apply LinearMap.ext; intro v
    rw [lin22_csmul, lin22_endMul00, smul_intSign_0, lin22_g1Deg0, lin22_g1Deg0, lin22_g1Deg0]
    refine Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_) <;>
      (simp only [cSmulPMod_val, hB2Fun]; ring)
  · apply LinearMap.ext; intro v
    rw [lin33_csmul, lin33_endMul00, smul_intSign_0, lin33_g1Deg0, lin33_g1Deg0, lin33_g1Deg0]
    refine Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_) <;>
      (simp only [cSmulPMod_val, hB2Fun]; ring)

private lemma endMul_deg1_hom2 (x y : HVec) :
    intSign ℂ 0 • endMul01 (g1Deg0 x) (g1Deg1 y) +
    intSign ℂ 1 • endMul10 (g1Deg1 x) (g1Deg0 y) +
    endDiff0 ((x .be * y .al) • mapH) = g1Deg1 (hB2Fun x y) := by
  apply endDeg1_eq
  · apply LinearMap.ext; intro v
    rw [lin10_add, lin10_add, lin10_csmul, lin10_csmul, lin10_endMul01, lin10_endMul10,
      smul_intSign_0, smul_intSign_1, lin10_endDiff0, lin10_g1Deg1, lin00_g1Deg0,
      lin11_g1Deg0, lin10_g1Deg1, lin10_g1Deg1, lin00_csmul, lin00_mapH, smul_zero, sub_zero,
      lin11_csmul, lin11_mapH]
    refine Prod.ext (pmod_ext fun p => ?_) (Prod.ext (pmod_ext fun p => ?_)
      (Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_)))
    · simp only [dNeg1, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.fst_neg,
        Prod.smul_fst, smul_zero, map_zero, neg_zero, add_zero, pmod_zero_val]
    · simp only [dNeg1, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_add, Prod.fst_add,
        Prod.snd_neg, Prod.fst_neg, Prod.smul_snd, Prod.smul_fst, smul_zero, map_zero,
        neg_zero, add_zero, pmod_zero_val]
    · change (cSmulPMod (x .e2) (cSmulPMod (y .be) v.2.1)).val.val p +
        -(cSmulPMod (x .be) (cSmulPMod (y .e1) v.2.1 + cSmulPMod (y .al) (rA v.1))).val.val p +
        (rA ((algebraMap ℂ Alg13 (x .be * y .al)) • v.1) +
          rF ((algebraMap ℂ Alg13 (x .be * y .al)) • (0 : PMod .w))).val.val p =
        (cSmulPMod (hB2Fun x y .be) v.2.1).val.val p
      rw [smul_zero, map_zero, add_zero]
      simp only [pmod_add_val, cSmulPMod_val, rA_val, hB2Fun]
      cases p <;> dsimp [algMul, basisP] <;> simp only [algMap_smul_pmod_val] <;> ring
    · simp only [dNeg1, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_add, Prod.snd_neg,
        neg_zero, add_zero, pmod_zero_val, cSmulPMod_val]; ring
  · apply LinearMap.ext; intro v
    rw [lin21_add, lin21_add, lin21_csmul, lin21_csmul, lin21_endMul01, lin21_endMul10,
      lin21_g1Deg1, lin21_g1Deg1, lin21_g1Deg1, map_zero, smul_zero, smul_zero, zero_add, zero_add,
      lin21_endDiff0, lin22_csmul, lin22_mapH, lin11_csmul, lin11_mapH]
    refine Prod.ext (pmod_ext fun p => ?_) (Prod.ext (pmod_ext fun p => ?_)
      (Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_)))
    · simp only [dNeg2, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_sub, Prod.smul_fst,
        Prod.fst_zero, smul_zero, map_zero, sub_self, pmod_zero_val]
    · simp only [dNeg2, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_sub, Prod.fst_sub,
        Prod.smul_snd, Prod.smul_fst, Prod.snd_zero, Prod.fst_zero, smul_zero, sub_self,
        pmod_zero_val]
    · change (rB ((algebraMap ℂ Alg13 (x .be * y .al)) • v.1)).val.val p -
        ((algebraMap ℂ Alg13 (x .be * y .al)) • rB v.1).val.val p = 0
      simp only [algMap_smul_pmod_val, rB_val]
      cases p <;> dsimp [algMul, basisP] <;> simp only [algMap_smul_pmod_val] <;> ring
    · simp only [dNeg2, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_sub, Prod.smul_snd,
        Prod.snd_zero, smul_zero, sub_self, pmod_zero_val]
  · apply LinearMap.ext; intro v
    rw [lin32_add, lin32_add, lin32_csmul, lin32_csmul, lin32_endMul01, lin32_endMul10,
      lin32_g1Deg1, lin32_g1Deg1, lin32_g1Deg1, map_zero, smul_zero, smul_zero, zero_add, zero_add,
      lin32_endDiff0, lin33_csmul, lin33_mapH, lin22_csmul, lin22_mapH]
    refine Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_)
    · simp only [dNeg3, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_sub, Prod.smul_fst,
        Prod.fst_zero, smul_zero, map_zero, sub_self, pmod_zero_val]
    · change (rC ((algebraMap ℂ Alg13 (x .be * y .al)) • v.1)).val.val p -
        ((algebraMap ℂ Alg13 (x .be * y .al)) • rC v.1).val.val p = 0
      simp only [algMap_smul_pmod_val, rC_val]
      cases p <;> dsimp [algMul, basisP] <;> simp only [algMap_smul_pmod_val] <;> ring

private lemma endMul_deg3_hom2 (x y : HVec) :
    intSign ℂ 0 • endMul03 (g1Deg0 x) (g1Deg3 y) +
    intSign ℂ 3 • endMul30 (g1Deg3 x) (g1Deg0 y) = g1Deg3 (hB2Fun x y) := by
  apply endDeg3_eq
  apply LinearMap.ext; intro v
  rw [lin30_add, lin30_csmul, lin30_csmul, lin30_endMul03, lin30_endMul30,
    smul_intSign_0, smul_intSign_3, lin30_g1Deg3, lin00_g1Deg0, lin33_g1Deg0,
    lin30_g1Deg3, lin30_g1Deg3]
  refine Prod.ext (pmod_ext fun p => ?_) (Prod.ext (pmod_ext fun p => ?_)
    (Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_)))
  · change (cSmulPMod (x .e0) 0).val.val p + -(0 : PMod .v1).val.val p = 0
    simp only [cSmulPMod_val, pmod_zero_val]; ring
  · change (cSmulPMod (x .e1) 0 + cSmulPMod (x .al) 0).val.val p + -(0 : PMod .v1).val.val p = 0
    simp only [pmod_add_val, cSmulPMod_val, pmod_zero_val]; ring
  · change (cSmulPMod (x .e2) 0).val.val p + -(0 : PMod .v2).val.val p = 0
    simp only [cSmulPMod_val, pmod_zero_val]; ring
  · change (cSmulPMod (x .e3) (cSmulPMod (y .ga) v.2 + cSmulPMod (y .de) v.1)).val.val p +
      -(cSmulPMod (x .ga) (cSmulPMod (y .e2) v.2) +
        cSmulPMod (x .de) (cSmulPMod (y .e0) v.1)).val.val p =
      (cSmulPMod (hB2Fun x y .ga) v.2 + cSmulPMod (hB2Fun x y .de) v.1).val.val p
    simp only [pmod_add_val, cSmulPMod_val, hB2Fun]; ring

private lemma endMul_g1Deg0_mapH (x : HVec) :
    intSign ℂ 0 • endMul00 (g1Deg0 x) mapH = x .e2 • mapH := by
  apply endDeg0_eq
  · apply LinearMap.ext; intro v
    rw [lin00_csmul, lin00_endMul00, lin00_csmul, lin00_mapH, map_zero, smul_zero, smul_zero]
  · apply LinearMap.ext; intro v
    rw [lin11_csmul, lin11_endMul00, lin11_csmul, smul_intSign_0, lin11_mapH, lin11_g1Deg0]
    refine Prod.ext (pmod_ext fun p => ?_) (Prod.ext (pmod_ext fun p => ?_)
      (Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_))) <;>
      (simp only [Prod.smul_fst, Prod.smul_snd, map_zero, add_zero, smul_zero,
        pmod_zero_val, cSmulPMod_val, algMap_smul_pmod_val])
  · apply LinearMap.ext; intro v
    rw [lin22_csmul, lin22_endMul00, lin22_csmul, smul_intSign_0, lin22_mapH, lin22_g1Deg0]
    refine Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_) <;>
      (simp only [Prod.smul_fst, Prod.smul_snd, map_zero, smul_zero,
        pmod_zero_val, cSmulPMod_val, algMap_smul_pmod_val])
  · apply LinearMap.ext; intro v
    rw [lin33_csmul, lin33_endMul00, lin33_csmul, smul_intSign_0, lin33_mapH, lin33_g1Deg0]
    refine Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_) <;>
      (simp only [Prod.smul_fst, Prod.smul_snd, map_zero, smul_zero,
        pmod_zero_val, cSmulPMod_val, algMap_smul_pmod_val])

private lemma endMul_mapH_g1Deg0 (z : HVec) :
    intSign ℂ 0 • endMul00 mapH (g1Deg0 z) = z .e0 • mapH := by
  apply endDeg0_eq
  · apply LinearMap.ext; intro v
    rw [lin00_csmul, lin00_endMul00, lin00_csmul, lin00_mapH, lin00_mapH, smul_zero, smul_zero]
  · apply LinearMap.ext; intro v
    rw [lin11_csmul, lin11_endMul00, lin11_csmul, smul_intSign_0, lin11_mapH, lin11_g1Deg0,
      lin11_mapH]
    refine Prod.ext (pmod_ext fun p => ?_) (Prod.ext (pmod_ext fun p => ?_)
      (Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_))) <;>
      (simp only [Prod.smul_fst, Prod.smul_snd, smul_zero,
        pmod_zero_val, cSmulPMod_val, algMap_smul_pmod_val])
  · apply LinearMap.ext; intro v
    rw [lin22_csmul, lin22_endMul00, lin22_csmul, smul_intSign_0, lin22_mapH, lin22_g1Deg0,
      lin22_mapH]
    refine Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_) <;>
      (simp only [Prod.smul_fst, Prod.smul_snd, smul_zero,
        pmod_zero_val, cSmulPMod_val, algMap_smul_pmod_val])
  · apply LinearMap.ext; intro v
    rw [lin33_csmul, lin33_endMul00, lin33_csmul, smul_intSign_0, lin33_mapH, lin33_g1Deg0,
      lin33_mapH]
    refine Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_) <;>
      (simp only [Prod.smul_fst, Prod.smul_snd, smul_zero,
        pmod_zero_val, cSmulPMod_val, algMap_smul_pmod_val])

private lemma endMul_g1Deg1_mapH (x : HVec) : endMul10 (g1Deg1 x) mapH = 0 := by
  apply endDeg1_eq
  · apply LinearMap.ext; intro v
    rw [lin10_endMul10, lin11_mapH, lin10_g1Deg1, lin10_zero]
    simp only [map_zero]; rfl
  · apply LinearMap.ext; intro v
    rw [lin21_endMul10, lin21_g1Deg1, lin21_zero]; rfl
  · apply LinearMap.ext; intro v
    rw [lin32_endMul10, lin32_g1Deg1, lin32_zero]; rfl

private lemma endMul_mapH_g1Deg1 (z : HVec) : endMul01 mapH (g1Deg1 z) = 0 := by
  apply endDeg1_eq
  · apply LinearMap.ext; intro v
    rw [lin10_endMul01, lin00_mapH, lin10_zero]; rfl
  · apply LinearMap.ext; intro v
    rw [lin21_endMul01, lin21_g1Deg1, map_zero, lin21_zero]; rfl
  · apply LinearMap.ext; intro v
    rw [lin32_endMul01, lin32_g1Deg1, map_zero, lin32_zero]; rfl

private lemma endMul_g1Deg3_mapH (x : HVec) :
    intSign ℂ 3 • endMul30 (g1Deg3 x) mapH = (-x .ga) • mapDe := by
  apply endDeg3_eq
  apply LinearMap.ext; intro v
  rw [lin30_csmul, lin30_endMul30, lin30_csmul, smul_intSign_3, lin33_mapH, lin30_g1Deg3,
    lin30_mapDe]
  refine Prod.ext (pmod_ext fun p => ?_) (Prod.ext (pmod_ext fun p => ?_)
    (Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_)))
  · change -(0 : PMod .v1).val.val p = ((algebraMap ℂ Alg13 (-x .ga)) • (0 : PMod .v1)).val.val p
    simp only [pmod_zero_val, algMap_smul_pmod_val]; ring
  · change -(0 : PMod .v1).val.val p = ((algebraMap ℂ Alg13 (-x .ga)) • (0 : PMod .v1)).val.val p
    simp only [pmod_zero_val, algMap_smul_pmod_val]; ring
  · change -(0 : PMod .v2).val.val p = ((algebraMap ℂ Alg13 (-x .ga)) • (0 : PMod .v2)).val.val p
    simp only [pmod_zero_val, algMap_smul_pmod_val]; ring
  · change -(cSmulPMod (x .ga) v.1 + cSmulPMod (x .de) 0).val.val p =
      ((algebraMap ℂ Alg13 (-x .ga)) • v.1).val.val p
    simp only [pmod_add_val, cSmulPMod_val, pmod_zero_val, algMap_smul_pmod_val]; ring

private lemma endMul_mapH_g1Deg3 (z : HVec) : endMul03 mapH (g1Deg3 z) = 0 := by
  apply endDeg3_eq; apply LinearMap.ext; intro v
  rw [lin30_endMul03, lin00_mapH, lin30_zero]; rfl

private lemma endMul_mapH_mapH : endMul00 mapH mapH = 0 := by
  apply endDeg0_eq
  · apply LinearMap.ext; intro v; rw [lin00_endMul00, lin00_mapH, lin00_zero]; rfl
  · apply LinearMap.ext; intro v; rw [lin11_endMul00, lin11_mapH, lin11_mapH, lin11_zero]; rfl
  · apply LinearMap.ext; intro v; rw [lin22_endMul00, lin22_mapH, lin22_mapH, lin22_zero]; rfl
  · apply LinearMap.ext; intro v; rw [lin33_endMul00, lin33_mapH, lin33_mapH, lin33_zero]; rfl

end EndDegAlgebra

section AInfHomDef

/-- Clean typed wrappers bridging `H8.V` / `HVec` and `(endDGAData ℂ pRes).V` / `EndTotal ℂ pRes`.
  -/
private def hVal (x : H8.V) : HVec := x
private def mkH8 (x : HVec) : H8.V := x

private lemma hVal_mkH8 (x : HVec) : hVal (mkH8 x) = x := rfl
private lemma mkH8_hVal (x : H8.V) : mkH8 (hVal x) = x := rfl
private lemma hVal_add (x y : H8.V) (b : HBasis) : hVal (x + y) b = hVal x b + hVal y b := rfl
private lemma hVal_smul (c : ℂ) (x : H8.V) (b : HBasis) : hVal (c • x) b = c * hVal x b := rfl
private lemma hVal_zero (b : HBasis) : hVal 0 b = 0 := rfl

private noncomputable def endLof (d : ℤ) (f : EndDeg pRes d) : (endDGAData ℂ pRes).V :=
  DirectSum.lof ℂ ℤ (EndDeg pRes) d f

private noncomputable def endB1 : (endDGAData ℂ pRes).V →ₗ[ℂ] (endDGAData ℂ pRes).V :=
  endB1Map ℂ pRes

private noncomputable def endB2 :
    (endDGAData ℂ pRes).V →ₗ[ℂ] (endDGAData ℂ pRes).V →ₗ[ℂ] (endDGAData ℂ pRes).V :=
  endB2Map ℂ pRes

private lemma endLof_add (d : ℤ) (f g : EndDeg pRes d) :
    endLof d (f + g) = endLof d f + endLof d g :=
  (DirectSum.lof ℂ ℤ (EndDeg pRes) d).map_add f g

private lemma endLof_sub (d : ℤ) (f g : EndDeg pRes d) :
    endLof d (f - g) = endLof d f - endLof d g :=
  (DirectSum.lof ℂ ℤ (EndDeg pRes) d).map_sub f g

private lemma endLof_smul (d : ℤ) (c : ℂ) (f : EndDeg pRes d) :
    endLof d (c • f) = c • endLof d f :=
  (DirectSum.lof ℂ ℤ (EndDeg pRes) d).map_smul c f

private lemma endLof_zero (d : ℤ) : endLof d 0 = 0 :=
  (DirectSum.lof ℂ ℤ (EndDeg pRes) d).map_zero

private lemma endLof_injective (d : ℤ) {f g : EndDeg pRes d}
    (h : endLof d f = endLof d g) : f = g := by
  have h' := congrArg (fun z : EndTotal ℂ pRes => z d) h
  simpa [endLof, DirectSum.lof_eq_of] using h'

private lemma endLof_mem_gr (d : ℤ) (f : EndDeg pRes d) :
    endLof d f ∈ (endDGAData ℂ pRes).gr d := ⟨f, rfl⟩

private lemma endB1_endLof (p : ℤ) (f : EndDeg pRes p) :
    endB1 (endLof p f) = endLof (p + 1) (endDiff ℂ p f) := by
  change endB1Map ℂ pRes (DirectSum.lof ℂ ℤ (EndDeg pRes) p f) =
    DirectSum.lof ℂ ℤ (EndDeg pRes) (p + 1) (endDiff ℂ p f)
  exact DirectSum.toModule_lof ℂ p f

private lemma endB1_endLof_0 (f : EndDeg pRes 0) :
    endB1 (endLof 0 f) = endLof 1 (endDiff0 f) := endB1_endLof 0 f

private lemma endB1_endLof_neg1 (r : EndDeg pRes (-1)) :
    endB1 (endLof (-1) r) = endLof 0 (endDiffNeg1 r) := endB1_endLof (-1) r

private lemma endB1_endLof_neg3 (r : EndDeg pRes (-3)) :
    endB1 (endLof (-3) r) = endLof (-2) (endDiffNeg3 r) := endB1_endLof (-3) r

private lemma endDiff0_smul (c : ℂ) (f : EndDeg pRes 0) :
    endDiff0 (c • f) = c • endDiff0 f :=
  (endDiffLinear ℂ pRes 0).map_smul c f

private lemma endB2_endLof (q p : ℤ) (g : EndDeg pRes q) (f : EndDeg pRes p) :
    endB2 (endLof q g) (endLof p f) = endLof (q + p) (intSign ℂ q • endMul g f) := by
  change endB2Map ℂ pRes (DirectSum.lof ℂ ℤ (EndDeg pRes) q g)
    (DirectSum.lof ℂ ℤ (EndDeg pRes) p f) = _
  dsimp [endB2Map]
  rw [DirectSum.toModule_lof]
  dsimp [endB2Left]
  rw [DirectSum.toModule_lof]
  rfl

private lemma endB2_endLof_00 (g f : EndDeg pRes 0) :
    endB2 (endLof 0 g) (endLof 0 f) = endLof 0 (intSign ℂ 0 • endMul00 g f) :=
  endB2_endLof 0 0 g f

private lemma endB2_endLof_01 (g : EndDeg pRes 0) (f : EndDeg pRes 1) :
    endB2 (endLof 0 g) (endLof 1 f) = endLof 1 (intSign ℂ 0 • endMul01 g f) :=
  endB2_endLof 0 1 g f

private lemma endB2_endLof_10 (g : EndDeg pRes 1) (f : EndDeg pRes 0) :
    endB2 (endLof 1 g) (endLof 0 f) = endLof 1 (intSign ℂ 1 • endMul10 g f) :=
  endB2_endLof 1 0 g f

private lemma endB2_endLof_03 (g : EndDeg pRes 0) (f : EndDeg pRes 3) :
    endB2 (endLof 0 g) (endLof 3 f) = endLof 3 (intSign ℂ 0 • endMul03 g f) :=
  endB2_endLof 0 3 g f

private lemma endB2_endLof_30 (g : EndDeg pRes 3) (f : EndDeg pRes 0) :
    endB2 (endLof 3 g) (endLof 0 f) = endLof 3 (intSign ℂ 3 • endMul30 g f) :=
  endB2_endLof 3 0 g f

private lemma endB2_endLof_11 (g f : EndDeg pRes 1) :
    endB2 (endLof 1 g) (endLof 1 f) = 0 := by
  rw [endB2_endLof, endDeg_eq_zero_of_other 2 (by decide) (endMul g f), smul_zero, endLof_zero]

private lemma endB2_endLof_13 (g : EndDeg pRes 1) (f : EndDeg pRes 3) :
    endB2 (endLof 1 g) (endLof 3 f) = 0 := by
  rw [endB2_endLof, endDeg_eq_zero_of_other 4 (by decide) (endMul g f), smul_zero, endLof_zero]

private lemma endB2_endLof_31 (g : EndDeg pRes 3) (f : EndDeg pRes 1) :
    endB2 (endLof 3 g) (endLof 1 f) = 0 := by
  rw [endB2_endLof, endDeg_eq_zero_of_other 4 (by decide) (endMul g f), smul_zero, endLof_zero]

private lemma endB2_endLof_33 (g f : EndDeg pRes 3) :
    endB2 (endLof 3 g) (endLof 3 f) = 0 := by
  rw [endB2_endLof, endDeg_eq_zero_of_other 6 (by decide) (endMul g f), smul_zero, endLof_zero]

private noncomputable def g1Linear : H8.V →ₗ[ℂ] (endDGAData ℂ pRes).V where
  toFun x :=
    endLof 0 (g1Deg0 (hVal x)) + endLof 1 (g1Deg1 (hVal x)) + endLof 3 (g1Deg3 (hVal x))
  map_add' x y := by
    have h0 : g1Deg0 (hVal (x + y)) = g1Deg0 (hVal x) + g1Deg0 (hVal y) := by
      dsimp [g1Deg0]; simp only [hVal_add, add_smul]; abel
    have h1 : g1Deg1 (hVal (x + y)) = g1Deg1 (hVal x) + g1Deg1 (hVal y) := by
      dsimp [g1Deg1]; simp only [hVal_add, add_smul]
    have h3 : g1Deg3 (hVal (x + y)) = g1Deg3 (hVal x) + g1Deg3 (hVal y) := by
      dsimp [g1Deg3]; simp only [hVal_add, add_smul]; abel
    rw [h0, h1, h3, endLof_add, endLof_add, endLof_add]
    abel
  map_smul' c x := by
    have h0 : g1Deg0 (hVal (c • x)) = c • g1Deg0 (hVal x) := by
      dsimp [g1Deg0]; simp only [hVal_smul, smul_add, mul_smul]
    have h1 : g1Deg1 (hVal (c • x)) = c • g1Deg1 (hVal x) := by
      dsimp [g1Deg1]; simp only [hVal_smul, mul_smul]
    have h3 : g1Deg3 (hVal (c • x)) = c • g1Deg3 (hVal x) := by
      dsimp [g1Deg3]; simp only [hVal_smul, smul_add, mul_smul]
    rw [h0, h1, h3, endLof_smul, endLof_smul, endLof_smul, RingHom.id_apply, smul_add, smul_add]

private noncomputable def g2Bilin : H8.V →ₗ[ℂ] H8.V →ₗ[ℂ] (endDGAData ℂ pRes).V where
  toFun x :=
    { toFun := fun y => (hVal x .be * hVal y .al) • endLof 0 mapH
      map_add' := fun y₁ y₂ => by
        rw [hVal_add, mul_add, add_smul]
      map_smul' := fun c y => by
        rw [hVal_smul, RingHom.id_apply, ← mul_assoc, mul_comm (hVal x .be) c, mul_assoc,
          mul_smul] }
  map_add' x₁ x₂ := LinearMap.ext fun y => by
    change (hVal (x₁ + x₂) .be * hVal y .al) • endLof 0 mapH =
      (hVal x₁ .be * hVal y .al) • endLof 0 mapH + (hVal x₂ .be * hVal y .al) • endLof 0 mapH
    rw [hVal_add, add_mul, add_smul]
  map_smul' c x := LinearMap.ext fun y => by
    change (hVal (c • x) .be * hVal y .al) • endLof 0 mapH =
      c • ((hVal x .be * hVal y .al) • endLof 0 mapH)
    rw [hVal_smul, mul_assoc, mul_smul]

/-- The explicit `A_infty` quasi-isomorphism `G : H8 → endDGAData ℂ pRes`. -/
noncomputable def GMap : AInfHomData ℂ H8 (endDGAData ℂ pRes)
  | 1 => linToMultilinear1 g1Linear
  | 2 => bilinToMultilinear2 g2Bilin
  | _ => 0

private lemma gMap_1 (x : H8.V) : GMap 1 ![x] = g1Linear x := rfl
private lemma gMap_2 (x y : H8.V) :
    GMap 2 ![x, y] = (hVal x .be * hVal y .al) • endLof 0 mapH := rfl

private lemma gMap_zero_of_ge3 {n : ℕ} (hn : 3 ≤ n) : GMap n = 0 := by
  match n with
  | 0 | 1 | 2 => omega
  | _ + 3 => rfl

private lemma gMap_deg (n : ℕ) (hn : 1 ≤ n) (ds : Fin n → ℤ) (x : Fin n → H8.V)
    (hx : ∀ i, x i ∈ H8.gr (ds i)) :
    GMap n x ∈ (endDGAData ℂ pRes).gr ((∑ i, ds i) + 1 - (n : ℤ)) := by
  match n with
  | 0 => omega
  | 1 =>
    have hsum : (∑ i : Fin 1, ds i) + 1 - ((1 : ℕ) : ℤ) = ds 0 := by simp
    rw [hsum]
    have hx0 : ∀ b : HBasis, hDeg b ≠ ds 0 → hVal (x 0) b = 0 := hx 0
    change g1Linear (x 0) ∈ (endDGAData ℂ pRes).gr (ds 0)
    by_cases h0 : ds 0 = 0
    · rw [h0]
      have hbe : hVal (x 0) .be = 0 := hx0 .be (by dsimp [hDeg]; omega)
      have hga : hVal (x 0) .ga = 0 := hx0 .ga (by dsimp [hDeg]; omega)
      have hde : hVal (x 0) .de = 0 := hx0 .de (by dsimp [hDeg]; omega)
      have h1z : g1Deg1 (hVal (x 0)) = 0 := by dsimp [g1Deg1]; rw [hbe, zero_smul]
      have h3z : g1Deg3 (hVal (x 0)) = 0 := by dsimp [g1Deg3]; rw [hga, hde, zero_smul, zero_smul,
        add_zero]
      have hgl : g1Linear (x 0) = endLof 0 (g1Deg0 (hVal (x 0))) := by
        change endLof 0 _ + endLof 1 (g1Deg1 (hVal (x 0))) + endLof 3 (g1Deg3 (hVal (x 0))) = _
        rw [h1z, h3z, endLof_zero, endLof_zero, add_zero, add_zero]
      rw [hgl]; exact endLof_mem_gr 0 _
    · by_cases h1 : ds 0 = 1
      · rw [h1]
        have he0 : hVal (x 0) .e0 = 0 := hx0 .e0 (by dsimp [hDeg]; omega)
        have he1 : hVal (x 0) .e1 = 0 := hx0 .e1 (by dsimp [hDeg]; omega)
        have he2 : hVal (x 0) .e2 = 0 := hx0 .e2 (by dsimp [hDeg]; omega)
        have he3 : hVal (x 0) .e3 = 0 := hx0 .e3 (by dsimp [hDeg]; omega)
        have hal : hVal (x 0) .al = 0 := hx0 .al (by dsimp [hDeg]; omega)
        have hga : hVal (x 0) .ga = 0 := hx0 .ga (by dsimp [hDeg]; omega)
        have hde : hVal (x 0) .de = 0 := hx0 .de (by dsimp [hDeg]; omega)
        have h0z : g1Deg0 (hVal (x 0)) = 0 := by
          dsimp [g1Deg0]; simp [he0, he1, he2, he3, hal]
        have h3z : g1Deg3 (hVal (x 0)) = 0 := by
          dsimp [g1Deg3]; simp [hga, hde]
        have hgl : g1Linear (x 0) = endLof 1 (g1Deg1 (hVal (x 0))) := by
          change endLof 0 (g1Deg0 (hVal (x 0))) + endLof 1 _ + endLof 3 (g1Deg3 (hVal (x 0))) = _
          rw [h0z, h3z, endLof_zero, endLof_zero, zero_add, add_zero]
        rw [hgl]; exact endLof_mem_gr 1 _
      · by_cases h3 : ds 0 = 3
        · rw [h3]
          have he0 : hVal (x 0) .e0 = 0 := hx0 .e0 (by dsimp [hDeg]; omega)
          have he1 : hVal (x 0) .e1 = 0 := hx0 .e1 (by dsimp [hDeg]; omega)
          have he2 : hVal (x 0) .e2 = 0 := hx0 .e2 (by dsimp [hDeg]; omega)
          have he3 : hVal (x 0) .e3 = 0 := hx0 .e3 (by dsimp [hDeg]; omega)
          have hal : hVal (x 0) .al = 0 := hx0 .al (by dsimp [hDeg]; omega)
          have hbe : hVal (x 0) .be = 0 := hx0 .be (by dsimp [hDeg]; omega)
          have h0z : g1Deg0 (hVal (x 0)) = 0 := by
            dsimp [g1Deg0]; simp [he0, he1, he2, he3, hal]
          have h1z : g1Deg1 (hVal (x 0)) = 0 := by dsimp [g1Deg1]; rw [hbe, zero_smul]
          have hgl : g1Linear (x 0) = endLof 3 (g1Deg3 (hVal (x 0))) := by
            change endLof 0 (g1Deg0 (hVal (x 0))) + endLof 1 (g1Deg1 (hVal (x 0))) + endLof 3 _ = _
            rw [h0z, h1z, endLof_zero, endLof_zero, add_zero, zero_add]
          rw [hgl]; exact endLof_mem_gr 3 _
        · have hall : ∀ b : HBasis, hVal (x 0) b = 0 := fun b =>
            hx0 b (by cases b <;> dsimp [hDeg] <;> omega)
          have h0z : g1Deg0 (hVal (x 0)) = 0 := by dsimp [g1Deg0]; simp [hall]
          have h1z : g1Deg1 (hVal (x 0)) = 0 := by dsimp [g1Deg1]; simp [hall]
          have h3z : g1Deg3 (hVal (x 0)) = 0 := by dsimp [g1Deg3]; simp [hall]
          have hgl : g1Linear (x 0) = 0 := by
            change endLof 0 (g1Deg0 (hVal (x 0))) + endLof 1 (g1Deg1 (hVal (x 0))) +
              endLof 3 (g1Deg3 (hVal (x 0))) = 0
            rw [h0z, h1z, h3z, endLof_zero, endLof_zero, endLof_zero, add_zero, add_zero]
          rw [hgl]; exact ((endDGAData ℂ pRes).gr _).zero_mem
  | 2 =>
    have hsum : (∑ i : Fin 2, ds i) + 1 - ((2 : ℕ) : ℤ) = ds 0 + ds 1 - 1 := by
      simp [Fin.sum_univ_two]; omega
    rw [hsum]
    change (hVal (x 0) .be * hVal (x 1) .al) • endLof 0 mapH ∈
      (endDGAData ℂ pRes).gr (ds 0 + ds 1 - 1)
    by_cases h0 : ds 0 = 1
    · by_cases h1 : ds 1 = 0
      · have hd : ds 0 + ds 1 - 1 = 0 := by omega
        rw [hd, ← endLof_smul]
        exact endLof_mem_gr 0 _
      · have hal : hVal (x 1) .al = 0 := hx 1 .al (by dsimp [hDeg]; omega)
        rw [hal, mul_zero, zero_smul]
        exact ((endDGAData ℂ pRes).gr _).zero_mem
    · have hbe : hVal (x 0) .be = 0 := hx 0 .be (by dsimp [hDeg]; omega)
      rw [hbe, zero_mul, zero_smul]
      exact ((endDGAData ℂ pRes).gr _).zero_mem
  | _ + 3 => exact ((endDGAData ℂ pRes).gr _).zero_mem

private lemma compositionsAux_sum (n : ℕ) :
    ∀ cs ∈ compositionsAux n, cs.sum = n := by
  induction n with
  | zero =>
    intro cs hcs
    simp [compositionsAux] at hcs
    simp [hcs]
  | succ m ih =>
    intro cs hcs
    simp only [compositionsAux, List.mem_append, List.mem_map, List.mem_filterMap] at hcs
    rcases hcs with ⟨cs', hcs', rfl⟩ | ⟨cs', hcs', hfm⟩
    · simp [ih cs' hcs']; omega
    · cases cs' with
      | nil => simp at hfm
      | cons c rest =>
        simp only [Option.some.injEq] at hfm
        subst hfm
        have hs := ih (c :: rest) hcs'
        simp at hs ⊢
        omega

private lemma splitBy_spec {α : Type} :
    ∀ (cs : List ℕ) (xs : List α), cs.sum = xs.length →
      (splitBy cs xs).length = cs.length ∧
      ∀ c ∈ cs, ∃ ch ∈ splitBy cs xs, ch.length = c
  | [], _, _ => ⟨rfl, fun _ h => absurd h (List.not_mem_nil)⟩
  | c :: cs, xs, hsum => by
    have hcle : c ≤ xs.length := by simp at hsum; omega
    have hdrop : cs.sum = (xs.drop c).length := by
      simp [List.length_drop] at hsum ⊢; omega
    have ih := splitBy_spec cs (xs.drop c) hdrop
    refine ⟨by simp [splitBy, ih.1], fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha'
    · refine ⟨xs.take a, by simp [splitBy], by simp [List.length_take, Nat.min_eq_left hcle]⟩
    · rcases ih.2 a ha' with ⟨ch, hch, hchl⟩
      exact ⟨ch, by simp [splitBy, hch], hchl⟩

private lemma gMap_stasheff_1 (x : H8.V) : endB1 (g1Linear x) = 0 := by
  change endB1 (endLof 0 (g1Deg0 (hVal x)) + endLof 1 (g1Deg1 (hVal x)) +
    endLof 3 (g1Deg3 (hVal x))) = 0
  rw [map_add, map_add, endB1_endLof_0, endB1_endLof, endB1_endLof,
    endDiff_g1Deg0, endDiff_g1Deg1, endDiff_g1Deg3,
    endLof_zero, endLof_zero, endLof_zero, add_zero, add_zero]

private lemma gMap_stasheff_2 (x y : H8.V) :
    g1Linear (mkH8 (hB2Fun (hVal x) (hVal y))) =
      endB2 (g1Linear x) (g1Linear y) +
        endB1 ((hVal x .be * hVal y .al) • endLof 0 mapH) := by
  set vx := hVal x
  set vy := hVal y
  change endLof 0 (g1Deg0 (hB2Fun vx vy)) + endLof 1 (g1Deg1 (hB2Fun vx vy)) +
      endLof 3 (g1Deg3 (hB2Fun vx vy)) =
    endB2 (endLof 0 (g1Deg0 vx) + endLof 1 (g1Deg1 vx) + endLof 3 (g1Deg3 vx))
      (endLof 0 (g1Deg0 vy) + endLof 1 (g1Deg1 vy) + endLof 3 (g1Deg3 vy)) +
    endB1 ((vx .be * vy .al) • endLof 0 mapH)
  simp only [map_add, LinearMap.add_apply, map_smul, endB1_endLof_0,
    endB2_endLof_00, endB2_endLof_01, endB2_endLof_10, endB2_endLof_03, endB2_endLof_30,
    endB2_endLof_11, endB2_endLof_13, endB2_endLof_31, endB2_endLof_33, add_zero]
  rw [← endLof_smul, ← endDiff0_smul, endMul_g1Deg0_g1Deg0]
  have h1eq :
      endLof 1 (intSign ℂ 0 • endMul01 (g1Deg0 vx) (g1Deg1 vy)) +
      endLof 1 (intSign ℂ 1 • endMul10 (g1Deg1 vx) (g1Deg0 vy)) +
      endLof 1 (endDiff0 ((vx .be * vy .al) • mapH)) =
      endLof 1 (g1Deg1 (hB2Fun vx vy)) := by
    rw [← endLof_add, ← endLof_add, endMul_deg1_hom2]
  have h3eq :
      endLof 3 (intSign ℂ 0 • endMul03 (g1Deg0 vx) (g1Deg3 vy)) +
      endLof 3 (intSign ℂ 3 • endMul30 (g1Deg3 vx) (g1Deg0 vy)) =
      endLof 3 (g1Deg3 (hB2Fun vx vy)) := by
    rw [← endLof_add, endMul_deg3_hom2]
  rw [← h1eq, ← h3eq]
  abel

private lemma hVal_b2 (x y : H8.V) : hVal (H8.b 2 ![x, y]) = hB2Fun (hVal x) (hVal y) := rfl
private lemma hVal_b3 (x y z : H8.V) :
    hVal (H8.b 3 ![x, y, z]) = hB3Fun (hVal x) (hVal y) (hVal z) := rfl

private lemma gMap_stasheff_3 (ds : Fin 3 → ℤ) (x : Fin 3 → H8.V)
    (hx : ∀ i, x i ∈ H8.gr (ds i)) :
    GMap 2 ![H8.b 2 ![x 0, x 1], x 2] + GMap 1 ![H8.b 3 ![x 0, x 1, x 2]] +
      koszulSign ℂ [ds 0] • GMap 2 ![x 0, H8.b 2 ![x 1, x 2]] =
      endB2 (GMap 1 ![x 0]) (GMap 2 ![x 1, x 2]) +
      endB2 (GMap 2 ![x 0, x 1]) (GMap 1 ![x 2]) := by
  set x0 : HVec := hVal (x 0)
  set x1 : HVec := hVal (x 1)
  set x2 : HVec := hVal (x 2)
  have hb3_g1 : g1Linear (H8.b 3 ![x 0, x 1, x 2]) =
      endLof 3 (-(x0 .ga * x1 .be * x2 .al) • mapDe) := by
    change endLof 0 (g1Deg0 (hB3Fun x0 x1 x2)) + endLof 1 (g1Deg1 (hB3Fun x0 x1 x2)) +
      endLof 3 (g1Deg3 (hB3Fun x0 x1 x2)) = _
    have h0z : g1Deg0 (hB3Fun x0 x1 x2) = 0 := by dsimp [g1Deg0, hB3Fun]; simp
    have h1z : g1Deg1 (hB3Fun x0 x1 x2) = 0 := by dsimp [g1Deg1, hB3Fun]; simp
    have h3z : g1Deg3 (hB3Fun x0 x1 x2) = -(x0 .ga * x1 .be * x2 .al) • mapDe := by
      dsimp [g1Deg3, hB3Fun]; simp
    rw [h0z, h1z, h3z, endLof_zero, endLof_zero, add_zero, zero_add]
  have hrhs1 : endB2 (GMap 1 ![x 0]) (GMap 2 ![x 1, x 2]) =
      (x1 .be * x2 .al) • (endLof 0 (x0 .e2 • mapH) + endLof 3 ((-x0 .ga) • mapDe)) := by
    rw [gMap_1, gMap_2, map_smul]
    congr 1
    change endB2 (endLof 0 (g1Deg0 x0) + endLof 1 (g1Deg1 x0) + endLof 3 (g1Deg3 x0))
      (endLof 0 mapH) = _
    simp only [map_add, LinearMap.add_apply, endB2_endLof_00, endB2_endLof_10, endB2_endLof_30,
      endMul_g1Deg0_mapH, endMul_g1Deg1_mapH, endMul_g1Deg3_mapH, smul_zero, endLof_zero, add_zero]
  have hrhs2 : endB2 (GMap 2 ![x 0, x 1]) (GMap 1 ![x 2]) =
      (x0 .be * x1 .al) • endLof 0 (x2 .e0 • mapH) := by
    rw [gMap_2, gMap_1, map_smul, LinearMap.smul_apply]
    congr 1
    change endB2 (endLof 0 mapH)
      (endLof 0 (g1Deg0 x2) + endLof 1 (g1Deg1 x2) + endLof 3 (g1Deg3 x2)) = _
    simp only [map_add, endB2_endLof_00, endB2_endLof_01, endB2_endLof_03,
      endMul_mapH_g1Deg0, endMul_mapH_g1Deg1, endMul_mapH_g1Deg3, smul_zero, endLof_zero, add_zero]
  rw [hrhs1, hrhs2, gMap_2, gMap_2, gMap_1, hVal_b2, hVal_b2, hb3_g1]
  simp only [smul_add, endLof_smul, smul_smul]
  have k0be : koszulSign ℂ [ds 0] * x0 .be = x0 .be := by
    have := koszul_mul_homog (hx 0) .be
    simpa [hDeg, koszulSign, x0, hVal] using this
  have hcoef0 : (hB2Fun x0 x1 .be * x2 .al) +
      koszulSign ℂ [ds 0] * (x0 .be * hB2Fun x1 x2 .al) =
      (x1 .be * x2 .al) * x0 .e2 + (x0 .be * x1 .al) * x2 .e0 := by
    dsimp [hB2Fun]
    calc (x0 .e2 * x1 .be - x0 .be * x1 .e1) * x2 .al +
          koszulSign ℂ [ds 0] * (x0 .be * (x1 .e1 * x2 .al + x1 .al * x2 .e0))
        = (x0 .e2 * x1 .be - x0 .be * x1 .e1) * x2 .al +
          (koszulSign ℂ [ds 0] * x0 .be) * (x1 .e1 * x2 .al + x1 .al * x2 .e0) := by ring
      _ = (x0 .e2 * x1 .be - x0 .be * x1 .e1) * x2 .al +
          x0 .be * (x1 .e1 * x2 .al + x1 .al * x2 .e0) := by rw [k0be]
      _ = (x1 .be * x2 .al) * x0 .e2 + (x0 .be * x1 .al) * x2 .e0 := by ring
  have hcoef3 : -(x0 .ga * x1 .be * x2 .al) = (x1 .be * x2 .al) * (-x0 .ga) := by ring
  rw [hcoef3]
  calc (hB2Fun x0 x1 .be * x2 .al) • endLof 0 mapH +
        (x1 .be * x2 .al * -x0 .ga) • endLof 3 mapDe +
        (koszulSign ℂ [ds 0] * (x0 .be * hB2Fun x1 x2 .al)) • endLof 0 mapH
      = (hB2Fun x0 x1 .be * x2 .al + koszulSign ℂ [ds 0] * (x0 .be * hB2Fun x1 x2 .al)) •
          endLof 0 mapH +
        (x1 .be * x2 .al * -x0 .ga) • endLof 3 mapDe := by
        rw [add_smul]; abel
    _ = ((x1 .be * x2 .al) * x0 .e2 + (x0 .be * x1 .al) * x2 .e0) • endLof 0 mapH +
        (x1 .be * x2 .al * -x0 .ga) • endLof 3 mapDe := by rw [hcoef0]
    _ = ((x1 .be * x2 .al) * x0 .e2) • endLof 0 mapH +
        (x1 .be * x2 .al * -x0 .ga) • endLof 3 mapDe +
        ((x0 .be * x1 .al) * x2 .e0) • endLof 0 mapH := by
        rw [add_smul]; abel

private lemma endDGA_b_zero {n : ℕ} (h1 : n ≠ 1) (h2 : n ≠ 2) :
    (endDGAData ℂ pRes).b n = 0 := by
  match n with
  | 0 => rfl
  | 1 => exact absurd rfl h1
  | 2 => exact absurd rfl h2
  | _ + 3 => rfl

private lemma evalList_endDGA_zero {l : List (endDGAData ℂ pRes).V}
    (h1 : l.length ≠ 1) (h2 : l.length ≠ 2) :
    evalList (endDGAData ℂ pRes).b l = 0 := by
  dsimp [evalList]
  rw [endDGA_b_zero h1 h2]
  rfl

private lemma evalList_gMap_one (a : H8.V) : evalList GMap [a] = GMap 1 ![a] :=
  evalList_one_hom GMap a

private lemma evalList_gMap_two (a b : H8.V) : evalList GMap [a, b] = GMap 2 ![a, b] :=
  evalList_two_hom GMap a b

private lemma evalList_gMap_three (a b c : H8.V) : evalList GMap [a, b, c] = 0 := by
  rw [evalList_three_hom GMap a b c]; rfl

private lemma evalList_gMap_four (a b c d : H8.V) : evalList GMap [a, b, c, d] = 0 := rfl

private lemma evalList_endDGA_one (a : (endDGAData ℂ pRes).V) :
    evalList (endDGAData ℂ pRes).b [a] = endB1 a := rfl

private lemma evalList_endDGA_two (a b : (endDGAData ℂ pRes).V) :
    evalList (endDGAData ℂ pRes).b [a, b] = endB2 a b := rfl

private lemma evalList_endDGA_three (a b c : (endDGAData ℂ pRes).V) :
    evalList (endDGAData ℂ pRes).b [a, b, c] = 0 := rfl

private lemma evalList_endDGA_four (a b c d : (endDGAData ℂ pRes).V) :
    evalList (endDGAData ℂ pRes).b [a, b, c, d] = 0 := rfl

lemma gMap_isAInfHom : IsAInfHom GMap := by
  refine ⟨rfl, gMap_deg, ?_⟩
  intro n hn ds x hx
  match n with
  | 0 => omega
  | 1 =>
    have hb1 : H8.b 1 ![x 0] = 0 := rfl
    have hlhs : stasheffHomLHS H8.b GMap (List.ofFn ds) (List.ofFn x) = 0 := by
      simp [stasheffHomLHS, List.ofFn_succ, List.ofFn_zero, evalList_one, evalList_gMap_one,
        hb1, koszulSign_nil, gMap_1]
    have hrhs : stasheffHomRHS (endDGAData ℂ pRes).b GMap (List.ofFn x) =
        endB1 (g1Linear (x 0)) := by
      simp [stasheffHomRHS, compositionsAux, splitBy, List.ofFn_succ, List.ofFn_zero,
        evalList_gMap_one, evalList_endDGA_one, gMap_1]
    rw [hlhs, hrhs]
    exact (gMap_stasheff_1 (x 0)).symm
  | 2 =>
    have hb1 : ∀ a : H8.V, H8.b 1 ![a] = 0 := fun _ => rfl
    have hg2l : ∀ a : H8.V, GMap 2 ![0, a] = 0 := fun a => by
      rw [gMap_2, hVal_zero, zero_mul, zero_smul]
    have hg2r : ∀ a : H8.V, GMap 2 ![a, 0] = 0 := fun a => by
      rw [gMap_2, hVal_zero, mul_zero, zero_smul]
    have hlhs : stasheffHomLHS H8.b GMap (List.ofFn ds) (List.ofFn x) =
        g1Linear (mkH8 (hB2Fun (hVal (x 0)) (hVal (x 1)))) := by
      have h2eq : H8.b 2 ![x 0, x 1] = mkH8 (hB2Fun (hVal (x 0)) (hVal (x 1))) := rfl
      simp [stasheffHomLHS, List.range_succ, List.ofFn_succ, List.ofFn_zero,
        koszulSign_nil, evalList_one, evalList_two, evalList_gMap_one, evalList_gMap_two,
        hb1, hg2l, hg2r, gMap_1, h2eq]
    have hrhs : stasheffHomRHS (endDGAData ℂ pRes).b GMap (List.ofFn x) =
        endB2 (g1Linear (x 0)) (g1Linear (x 1)) +
          endB1 ((hVal (x 0) .be * hVal (x 1) .al) • endLof 0 mapH) := by
      simp [stasheffHomRHS, compositionsAux, splitBy, List.ofFn_succ, List.ofFn_zero,
        evalList_gMap_one, evalList_gMap_two, evalList_endDGA_one, evalList_endDGA_two,
        gMap_1, gMap_2]
    rw [hlhs, hrhs]
    exact gMap_stasheff_2 (x 0) (x 1)
  | 3 =>
    have hb1 : ∀ a : H8.V, H8.b 1 ![a] = 0 := fun _ => rfl
    have h1 : stasheffHomLHS H8.b GMap (List.ofFn ds) (List.ofFn x) =
        GMap 2 ![H8.b 2 ![x 0, x 1], x 2] + GMap 1 ![H8.b 3 ![x 0, x 1, x 2]] +
          koszulSign ℂ [ds 0] • GMap 2 ![x 0, H8.b 2 ![x 1, x 2]] := by
      simp [stasheffHomLHS, List.ofFn_succ, List.ofFn_zero, List.range_succ,
        koszulSign_nil, evalList_one, evalList_two, evalList_three,
        evalList_gMap_one, evalList_gMap_two, evalList_gMap_three, hb1, add_assoc]
    have h2 : stasheffHomRHS (endDGAData ℂ pRes).b GMap (List.ofFn x) =
        endB2 (GMap 1 ![x 0]) (GMap 2 ![x 1, x 2]) +
        endB2 (GMap 2 ![x 0, x 1]) (GMap 1 ![x 2]) := by
      simp [stasheffHomRHS, compositionsAux, splitBy, List.ofFn_succ, List.ofFn_zero,
        evalList_gMap_one, evalList_gMap_two, evalList_gMap_three,
        evalList_endDGA_one, evalList_endDGA_two, evalList_endDGA_three]
    rw [h1, h2]
    exact gMap_stasheff_3 ds x hx
  | 4 =>
    have hb1 : ∀ a : H8.V, evalList H8.b [a] = 0 := fun _ => rfl
    have hb4 : ∀ a b c d : H8.V, evalList H8.b [a, b, c, d] = 0 := fun _ _ _ _ => rfl
    have hlhs : stasheffHomLHS H8.b GMap (List.ofFn ds) (List.ofFn x) = 0 := by
      have hsub : stasheffHomLHS H8.b GMap (List.ofFn ds) (List.ofFn x) =
          GMap 2 ![H8.b 3 ![x 0, x 1, x 2], x 3] +
            koszulSign ℂ [ds 0] • GMap 2 ![x 0, H8.b 3 ![x 1, x 2, x 3]] := by
        simp [stasheffHomLHS, List.ofFn_succ, List.ofFn_zero, List.range_succ,
          koszulSign_nil, hb1, hb4, evalList_gMap_one, evalList_gMap_two, evalList_gMap_three,
          evalList_gMap_four, evalList_three, gMap_1, map_zero]
      rw [hsub, gMap_2, gMap_2, hVal_b3, hVal_b3]
      simp [hB3Fun]
    have hrhs : stasheffHomRHS (endDGAData ℂ pRes).b GMap (List.ofFn x) = 0 := by
      have hsub : stasheffHomRHS (endDGAData ℂ pRes).b GMap (List.ofFn x) =
          endB2 (GMap 2 ![x 0, x 1]) (GMap 2 ![x 2, x 3]) := by
        simp [stasheffHomRHS, compositionsAux, splitBy, List.ofFn_succ, List.ofFn_zero,
          evalList_gMap_one, evalList_gMap_two, evalList_gMap_three, evalList_gMap_four,
          evalList_endDGA_one, evalList_endDGA_two, evalList_endDGA_three, evalList_endDGA_four]
      rw [hsub, gMap_2, gMap_2, map_smul, map_smul, LinearMap.smul_apply, endB2_endLof_00,
        endMul_mapH_mapH, smul_zero, endLof_zero, smul_zero, smul_zero]
    rw [hlhs, hrhs]
  | m + 5 =>
    have hlhs : stasheffHomLHS H8.b GMap (List.ofFn ds) (List.ofFn x) = 0 := by
      dsimp [stasheffHomLHS]
      apply List.sum_eq_zero; intro v hv
      rcases List.mem_map.mp hv with ⟨r, hr, rfl⟩
      have hrl : r < m + 5 := by
        have h := List.mem_range.mp hr
        simp [List.length_ofFn] at h; omega
      apply List.sum_eq_zero; intro w hw
      rcases List.mem_map.mp hw with ⟨s0, hs0, rfl⟩
      have hs0l : s0 < m + 5 - r := by
        have h := List.mem_range.mp hs0
        simp [List.length_ofFn] at h; omega
      set xs := List.ofFn x
      have hlen : xs.length = m + 5 := List.length_ofFn
      set inner := (xs.drop r).take (s0 + 1)
      have hinner_len : inner.length = s0 + 1 := by
        simp [inner, List.length_take, List.length_drop, hlen]; omega
      set outer := xs.take r ++ [evalList H8.b inner] ++ xs.drop (r + (s0 + 1))
      have houter_len : outer.length = m + 5 - s0 := by
        simp [outer, List.length_take, List.length_drop, hlen]; omega
      suffices h0 : evalList GMap outer = 0 by rw [h0, smul_zero]
      by_cases hs : s0 + 1 ≤ 3
      · dsimp [evalList]
        rw [gMap_zero_of_ge3 (by omega : 3 ≤ outer.length)]; rfl
      · have hinner0 : evalList H8.b inner = 0 := by
          apply evalList_h8_zero_of_ne <;> omega
        dsimp [evalList]
        have hr_lt : r < outer.length := by omega
        apply (GMap outer.length).map_coord_zero ⟨r, hr_lt⟩
        simp [outer, hinner0, List.length_take, hlen, Nat.min_eq_left (by omega : r ≤ m + 5)]
    have hrhs : stasheffHomRHS (endDGAData ℂ pRes).b GMap (List.ofFn x) = 0 := by
      dsimp [stasheffHomRHS]
      apply List.sum_eq_zero; intro v hv
      rcases List.mem_map.mp hv with ⟨cs, hcs, rfl⟩
      set xs := List.ofFn x
      have hlen : xs.length = m + 5 := List.length_ofFn
      have hsum : cs.sum = xs.length := by
        rw [hlen]; exact compositionsAux_sum (m + 5) cs (by simpa [hlen] using hcs)
      rcases splitBy_spec cs xs hsum with ⟨hsp_len, hsp_mem⟩
      set chunks := (splitBy cs xs).map (evalList GMap)
      have hch_len : chunks.length = cs.length := by simp [chunks, hsp_len]
      by_cases hcl : cs.length = 1 ∨ cs.length = 2
      · have hex : ∃ c ∈ cs, 3 ≤ c := by
          rcases hcl with hc1 | hc2
          · match cs, hc1, hsum with
            | [c1], _, hs => exact ⟨c1, List.mem_cons_self, by simp at hs; omega⟩
          · match cs, hc2, hsum with
            | [c1, c2], _, hs =>
              simp at hs
              by_cases h1 : 3 ≤ c1
              · exact ⟨c1, List.mem_cons_self, h1⟩
              · exact ⟨c2, List.mem_cons_of_mem _ List.mem_cons_self, by omega⟩
        rcases hex with ⟨c, hc_mem, hc3⟩
        rcases hsp_mem c hc_mem with ⟨ch, hch_mem, hch_len'⟩
        have hch0 : evalList GMap ch = 0 := by
          dsimp [evalList]; rw [gMap_zero_of_ge3 (by omega)]; rfl
        have h0mem : (0 : (endDGAData ℂ pRes).V) ∈ chunks := hch0 ▸ List.mem_map_of_mem hch_mem
        rcases List.mem_iff_get.mp h0mem with ⟨idx, hidx⟩
        dsimp [evalList]
        exact ((endDGAData ℂ pRes).b chunks.length).map_coord_zero idx hidx
      · exact evalList_endDGA_zero (by rw [hch_len]; omega) (by rw [hch_len]; omega)
    rw [hlhs, hrhs]

end AInfHomDef

section QuasiIsoProof

private lemma dNeg1_g1_0 : dNeg1 g1_0 = basisP .ae • g0_0 := by
  refine Prod.ext (pmod_ext fun p => ?_) (Prod.ext (pmod_ext fun p => ?_)
    (Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_)))
  · change (rAE (pGen .u1)).val.val p = (basisP .ae • pGen .v1).val.val p
    rw [rAE_val, pmod_smul_val]
    cases p <;> dsimp [algMul, basisP, pGen, vertexIdem, vertexPath] <;> ring
  · change (rE 0).val.val p = (basisP .ae • (0 : PMod .v1)).val.val p
    rw [map_zero, smul_zero]
  · change (rA 0 + rF 0).val.val p = (basisP .ae • (0 : PMod .v2)).val.val p
    rw [map_zero, map_zero, add_zero, smul_zero]
  · change (0 : PMod .v3).val.val p = (basisP .ae • (0 : PMod .v3)).val.val p
    rw [smul_zero]

private lemma dNeg1_g1_1 : dNeg1 g1_1 = basisP .e • g0_1 := by
  refine Prod.ext (pmod_ext fun p => ?_) (Prod.ext (pmod_ext fun p => ?_)
    (Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_)))
  · change (rAE 0).val.val p = (basisP .e • (0 : PMod .v1)).val.val p
    rw [map_zero, smul_zero]
  · change (rE (pGen .v2)).val.val p = (basisP .e • pGen .v1).val.val p
    rw [rE_val, pmod_smul_val]
    cases p <;> dsimp [algMul, basisP, pGen, vertexIdem, vertexPath] <;> ring
  · change (rA 0 + rF 0).val.val p = (basisP .e • (0 : PMod .v2)).val.val p
    rw [map_zero, map_zero, add_zero, smul_zero]
  · change (0 : PMod .v3).val.val p = (basisP .e • (0 : PMod .v3)).val.val p
    rw [smul_zero]

private lemma dNeg1_g1_2 : dNeg1 g1_2 = basisP .a • g0_2 := by
  refine Prod.ext (pmod_ext fun p => ?_) (Prod.ext (pmod_ext fun p => ?_)
    (Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_)))
  · change (rAE 0).val.val p = (basisP .a • (0 : PMod .v1)).val.val p
    rw [map_zero, smul_zero]
  · change (rE 0).val.val p = (basisP .a • (0 : PMod .v1)).val.val p
    rw [map_zero, smul_zero]
  · change (rA (pGen .u1) + rF 0).val.val p = (basisP .a • pGen .v2).val.val p
    rw [map_zero, add_zero, rA_val, pmod_smul_val]
    cases p <;> dsimp [algMul, basisP, pGen, vertexIdem, vertexPath] <;> ring
  · change (0 : PMod .v3).val.val p = (basisP .a • (0 : PMod .v3)).val.val p
    rw [smul_zero]

private lemma dNeg1_g1_3 : dNeg1 g1_3 = basisP .f • g0_2 := by
  refine Prod.ext (pmod_ext fun p => ?_) (Prod.ext (pmod_ext fun p => ?_)
    (Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_)))
  · change (rAE 0).val.val p = (basisP .f • (0 : PMod .v1)).val.val p
    rw [map_zero, smul_zero]
  · change (rE 0).val.val p = (basisP .f • (0 : PMod .v1)).val.val p
    rw [map_zero, smul_zero]
  · change (rA 0 + rF (pGen .w)).val.val p = (basisP .f • pGen .v2).val.val p
    rw [map_zero, zero_add, rF_val, pmod_smul_val]
    cases p <;> dsimp [algMul, basisP, pGen, vertexIdem, vertexPath] <;> ring
  · change (0 : PMod .v3).val.val p = (basisP .f • (0 : PMod .v3)).val.val p
    rw [smul_zero]

private lemma dNeg2_g2_0 : dNeg2 g2_0 = basisP .b • g1_0 := by
  refine Prod.ext (pmod_ext fun p => ?_) (Prod.ext (pmod_ext fun p => ?_)
    (Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_)))
  · change (rB (pGen .u2)).val.val p = (basisP .b • pGen .u1).val.val p
    rw [rB_val, pmod_smul_val]
    cases p <;> dsimp [algMul, basisP, pGen, vertexIdem, vertexPath] <;> ring
  · change (0 : PMod .v2).val.val p = (basisP .b • (0 : PMod .v2)).val.val p
    rw [smul_zero]
  · change (rB 0).val.val p = (basisP .b • (0 : PMod .u1)).val.val p
    rw [map_zero, smul_zero]
  · change (0 : PMod .w).val.val p = (basisP .b • (0 : PMod .w)).val.val p
    rw [smul_zero]

private lemma dNeg2_g2_1 : dNeg2 g2_1 = basisP .b • g1_2 := by
  refine Prod.ext (pmod_ext fun p => ?_) (Prod.ext (pmod_ext fun p => ?_)
    (Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_)))
  · change (rB 0).val.val p = (basisP .b • (0 : PMod .u1)).val.val p
    rw [map_zero, smul_zero]
  · change (0 : PMod .v2).val.val p = (basisP .b • (0 : PMod .v2)).val.val p
    rw [smul_zero]
  · change (rB (pGen .u2)).val.val p = (basisP .b • pGen .u1).val.val p
    rw [rB_val, pmod_smul_val]
    cases p <;> dsimp [algMul, basisP, pGen, vertexIdem, vertexPath] <;> ring
  · change (0 : PMod .w).val.val p = (basisP .b • (0 : PMod .w)).val.val p
    rw [smul_zero]

private lemma dNeg3_g3_0 : dNeg3 g3_0 = basisP .c • g2_0 := by
  refine Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_)
  · change (rC (pGen .v3)).val.val p = (basisP .c • pGen .u2).val.val p
    rw [rC_val, pmod_smul_val]
    cases p <;> dsimp [algMul, basisP, pGen, vertexIdem, vertexPath] <;> ring
  · change (rC 0).val.val p = (basisP .c • (0 : PMod .u2)).val.val p
    rw [map_zero, smul_zero]

private lemma dNeg3_g3_1 : dNeg3 g3_1 = basisP .c • g2_1 := by
  refine Prod.ext (pmod_ext fun p => ?_) (pmod_ext fun p => ?_)
  · change (rC 0).val.val p = (basisP .c • (0 : PMod .u2)).val.val p
    rw [map_zero, smul_zero]
  · change (rC (pGen .v3)).val.val p = (basisP .c • pGen .u2).val.val p
    rw [rC_val, pmod_smul_val]
    cases p <;> dsimp [algMul, basisP, pGen, vertexIdem, vertexPath] <;> ring

private lemma endDiff_neg3_eq_zero (f : EndDeg pRes (-3)) (hf : endDiffNeg3 f = 0) :
    f = 0 := by
  have h3 : dNeg3 (lin03 f g0_3) = 0 := by
    rw [← lin02_endDiffNeg3, hf, lin02_zero]; rfl
  have hc0 : (lin03 f g0_3).1.val.val .v3 = 0 := by
    have h := congrArg (fun z : Obj2 => z.1.val.val .c) h3
    change (rC (lin03 f g0_3).1).val.val .c = 0 at h
    rw [rC_val] at h; dsimp [algMul, basisP] at h; linear_combination h
  have hc1 : (lin03 f g0_3).2.val.val .v3 = 0 := by
    have h := congrArg (fun z : Obj2 => z.2.val.val .c) h3
    change (rC (lin03 f g0_3).2).val.val .c = 0 at h
    rw [rC_val] at h; dsimp [algMul, basisP] at h; linear_combination h
  apply endDegNeg3_eq
  apply hom_obj0_ext
  · have hi := idem_of_map g0_0_idem (lin03 f)
    exact Prod.ext (pmod_eq_zero_of_no_path (congrArg Prod.fst hi) (fun q => by cases q <;> decide))
      (pmod_eq_zero_of_no_path (congrArg Prod.snd hi) (fun q => by cases q <;> decide))
  · have hi := idem_of_map g0_1_idem (lin03 f)
    exact Prod.ext (pmod_eq_zero_of_no_path (congrArg Prod.fst hi) (fun q => by cases q <;> decide))
      (pmod_eq_zero_of_no_path (congrArg Prod.snd hi) (fun q => by cases q <;> decide))
  · have hi := idem_of_map g0_2_idem (lin03 f)
    exact Prod.ext (pmod_eq_zero_of_no_path (congrArg Prod.fst hi) (fun q => by cases q <;> decide))
      (pmod_eq_zero_of_no_path (congrArg Prod.snd hi) (fun q => by cases q <;> decide))
  · have hi := idem_of_map g0_3_idem (lin03 f)
    exact Prod.ext
      (pmod_eq_of_unique_path .v3 (congrArg Prod.fst hi) (smul_zero _)
        (fun q hq => by cases q <;> first | exact absurd rfl hq | decide) hc0)
      (pmod_eq_of_unique_path .v3 (congrArg Prod.snd hi) (smul_zero _)
        (fun q hq => by cases q <;> first | exact absurd rfl hq | decide) hc1)

private noncomputable def mkNeg3Map (c0 c1 : ℂ) : Obj0 →ₗ[Alg13] Obj3 where
  toFun x := (cSmulPMod c0 x.2.2.2, cSmulPMod c1 x.2.2.2)
  map_add' _ _ := Prod.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' _ _ := Prod.ext (map_smul _ _ _) (map_smul _ _ _)

private noncomputable def mkNeg3End (c0 c1 : ℂ) : EndDeg pRes (-3)
  | Int.ofNat 0, Int.negSucc 2, _ => mkNeg3Map c0 c1
  | _, _, _ => 0

private lemma lin03_mkNeg3End (c0 c1 : ℂ) (v : Obj0) :
    lin03 (mkNeg3End c0 c1) v = (cSmulPMod c0 v.2.2.2, cSmulPMod c1 v.2.2.2) := rfl

private lemma endDiff_neg2_surj (f : EndDeg pRes (-2)) :
    ∃ r : EndDeg pRes (-3), endDiffNeg3 r = f := by
  let c0 : ℂ := (lin02 f g0_3).1.val.val .c
  let c1 : ℂ := (lin02 f g0_3).2.val.val .c
  refine ⟨mkNeg3End c0 c1, ?_⟩
  apply endDegNeg2_eq
  · apply hom_obj0_ext
    · have hl := idem_of_map g0_0_idem (lin02 (endDiffNeg3 (mkNeg3End c0 c1)))
      have hr := idem_of_map g0_0_idem (lin02 f)
      exact Prod.ext
        ((pmod_eq_zero_of_no_path (congrArg Prod.fst hl) (fun q => by cases q <;> decide)).trans
          (pmod_eq_zero_of_no_path (congrArg Prod.fst hr) (fun q => by cases q <;> decide)).symm)
        ((pmod_eq_zero_of_no_path (congrArg Prod.snd hl) (fun q => by cases q <;> decide)).trans
          (pmod_eq_zero_of_no_path (congrArg Prod.snd hr) (fun q => by cases q <;> decide)).symm)
    · have hl := idem_of_map g0_1_idem (lin02 (endDiffNeg3 (mkNeg3End c0 c1)))
      have hr := idem_of_map g0_1_idem (lin02 f)
      exact Prod.ext
        ((pmod_eq_zero_of_no_path (congrArg Prod.fst hl) (fun q => by cases q <;> decide)).trans
          (pmod_eq_zero_of_no_path (congrArg Prod.fst hr) (fun q => by cases q <;> decide)).symm)
        ((pmod_eq_zero_of_no_path (congrArg Prod.snd hl) (fun q => by cases q <;> decide)).trans
          (pmod_eq_zero_of_no_path (congrArg Prod.snd hr) (fun q => by cases q <;> decide)).symm)
    · have hl := idem_of_map g0_2_idem (lin02 (endDiffNeg3 (mkNeg3End c0 c1)))
      have hr := idem_of_map g0_2_idem (lin02 f)
      exact Prod.ext
        ((pmod_eq_zero_of_no_path (congrArg Prod.fst hl) (fun q => by cases q <;> decide)).trans
          (pmod_eq_zero_of_no_path (congrArg Prod.fst hr) (fun q => by cases q <;> decide)).symm)
        ((pmod_eq_zero_of_no_path (congrArg Prod.snd hl) (fun q => by cases q <;> decide)).trans
          (pmod_eq_zero_of_no_path (congrArg Prod.snd hr) (fun q => by cases q <;> decide)).symm)
    · have hl := idem_of_map g0_3_idem (lin02 (endDiffNeg3 (mkNeg3End c0 c1)))
      have hr := idem_of_map g0_3_idem (lin02 f)
      refine Prod.ext
        (pmod_eq_of_unique_path .c (congrArg Prod.fst hl) (congrArg Prod.fst hr)
          (fun q hq => by cases q <;> first | exact absurd rfl hq | decide) ?_)
        (pmod_eq_of_unique_path .c (congrArg Prod.snd hl) (congrArg Prod.snd hr)
          (fun q hq => by cases q <;> first | exact absurd rfl hq | decide) ?_)
      · rw [lin02_endDiffNeg3, lin03_mkNeg3End]
        change (rC (cSmulPMod c0 (pGen .v3))).val.val .c = c0
        rw [rC_val]; dsimp [algMul, basisP]; simp only [cSmulPMod_val, pGen_v3]; ring
      · rw [lin02_endDiffNeg3, lin03_mkNeg3End]
        change (rC (cSmulPMod c1 (pGen .v3))).val.val .c = c1
        rw [rC_val]; dsimp [algMul, basisP]; simp only [cSmulPMod_val, pGen_v3]; ring
  · apply hom_obj1_ext
    · have hl := idem_of_map g1_0_idem (lin13 (endDiffNeg3 (mkNeg3End c0 c1)))
      have hr := idem_of_map g1_0_idem (lin13 f)
      exact Prod.ext
        ((pmod_eq_zero_of_no_path (congrArg Prod.fst hl) (fun q => by cases q <;> decide)).trans
          (pmod_eq_zero_of_no_path (congrArg Prod.fst hr) (fun q => by cases q <;> decide)).symm)
        ((pmod_eq_zero_of_no_path (congrArg Prod.snd hl) (fun q => by cases q <;> decide)).trans
          (pmod_eq_zero_of_no_path (congrArg Prod.snd hr) (fun q => by cases q <;> decide)).symm)
    · have hl := idem_of_map g1_1_idem (lin13 (endDiffNeg3 (mkNeg3End c0 c1)))
      have hr := idem_of_map g1_1_idem (lin13 f)
      exact Prod.ext
        ((pmod_eq_zero_of_no_path (congrArg Prod.fst hl) (fun q => by cases q <;> decide)).trans
          (pmod_eq_zero_of_no_path (congrArg Prod.fst hr) (fun q => by cases q <;> decide)).symm)
        ((pmod_eq_zero_of_no_path (congrArg Prod.snd hl) (fun q => by cases q <;> decide)).trans
          (pmod_eq_zero_of_no_path (congrArg Prod.snd hr) (fun q => by cases q <;> decide)).symm)
    · have hl := idem_of_map g1_2_idem (lin13 (endDiffNeg3 (mkNeg3End c0 c1)))
      have hr := idem_of_map g1_2_idem (lin13 f)
      exact Prod.ext
        ((pmod_eq_zero_of_no_path (congrArg Prod.fst hl) (fun q => by cases q <;> decide)).trans
          (pmod_eq_zero_of_no_path (congrArg Prod.fst hr) (fun q => by cases q <;> decide)).symm)
        ((pmod_eq_zero_of_no_path (congrArg Prod.snd hl) (fun q => by cases q <;> decide)).trans
          (pmod_eq_zero_of_no_path (congrArg Prod.snd hr) (fun q => by cases q <;> decide)).symm)
    · have hl := idem_of_map g1_3_idem (lin13 (endDiffNeg3 (mkNeg3End c0 c1)))
      have hr := idem_of_map g1_3_idem (lin13 f)
      exact Prod.ext
        ((pmod_eq_zero_of_no_path (congrArg Prod.fst hl) (fun q => by cases q <;> decide)).trans
          (pmod_eq_zero_of_no_path (congrArg Prod.fst hr) (fun q => by cases q <;> decide)).symm)
        ((pmod_eq_zero_of_no_path (congrArg Prod.snd hl) (fun q => by cases q <;> decide)).trans
          (pmod_eq_zero_of_no_path (congrArg Prod.snd hr) (fun q => by cases q <;> decide)).symm)

private lemma endDiff_neg1_eq_zero (f : EndDeg pRes (-1)) (hf : endDiffNeg1 f = 0) :
    f = 0 := by
  have h2 : dNeg1 (lin01 f g0_2) = 0 := by
    rw [← lin00_endDiffNeg1, hf, lin00_zero]; rfl
  have hc : (lin01 f g0_2).2.1.val.val .v2 = 0 := by
    have h := congrArg (fun z : Obj0 => z.2.1.val.val .e) h2
    change (rE (lin01 f g0_2).2.1).val.val .e = 0 at h
    rw [rE_val] at h; dsimp [algMul, basisP] at h; linear_combination h
  apply endDegNeg1_eq
  · apply hom_obj0_ext
    · have hi := idem_of_map g0_0_idem (lin01 f)
      refine Prod.ext (pmod_eq_zero_of_no_path (congrArg Prod.fst hi) (fun q => by cases q <;>
        decide))
        (Prod.ext (pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.1) hi) (fun q =>
          by cases q <;> decide))
          (Prod.ext (pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.2.1) hi) (fun q =>
            by cases q <;> decide))
            (pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.2.2) hi) (fun q =>
              by cases q <;> decide))))
    · have hi := idem_of_map g0_1_idem (lin01 f)
      refine Prod.ext (pmod_eq_zero_of_no_path (congrArg Prod.fst hi) (fun q => by cases q <;>
        decide))
        (Prod.ext (pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.1) hi) (fun q =>
          by cases q <;> decide))
          (Prod.ext (pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.2.1) hi) (fun q =>
            by cases q <;> decide))
            (pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.2.2) hi) (fun q =>
              by cases q <;> decide))))
    · have hi := idem_of_map g0_2_idem (lin01 f)
      refine Prod.ext (pmod_eq_zero_of_no_path (congrArg Prod.fst hi) (fun q => by cases q <;>
        decide))
        (Prod.ext (pmod_eq_of_unique_path .v2 (congrArg (fun z : Obj1 => z.2.1) hi) (smul_zero _)
            (fun q hq => by cases q <;> first | exact absurd rfl hq | decide) hc)
          (Prod.ext (pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.2.1) hi) (fun q =>
            by cases q <;> decide))
            (pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.2.2) hi) (fun q =>
              by cases q <;> decide))))
    · have hi := idem_of_map g0_3_idem (lin01 f)
      refine Prod.ext (pmod_eq_zero_of_no_path (congrArg Prod.fst hi) (fun q => by cases q <;>
        decide))
        (Prod.ext (pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.1) hi) (fun q =>
          by cases q <;> decide))
          (Prod.ext (pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.2.1) hi) (fun q =>
            by cases q <;> decide))
            (pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.2.2) hi) (fun q =>
              by cases q <;> decide))))
  · apply hom_obj1_ext
    · have hi := idem_of_map g1_0_idem (lin12 f)
      exact Prod.ext (pmod_eq_zero_of_no_path (congrArg Prod.fst hi) (fun q => by cases q <;>
        decide))
        (pmod_eq_zero_of_no_path (congrArg Prod.snd hi) (fun q => by cases q <;> decide))
    · have hi := idem_of_map g1_1_idem (lin12 f)
      exact Prod.ext (pmod_eq_zero_of_no_path (congrArg Prod.fst hi) (fun q => by cases q <;>
        decide))
        (pmod_eq_zero_of_no_path (congrArg Prod.snd hi) (fun q => by cases q <;> decide))
    · have hi := idem_of_map g1_2_idem (lin12 f)
      exact Prod.ext (pmod_eq_zero_of_no_path (congrArg Prod.fst hi) (fun q => by cases q <;>
        decide))
        (pmod_eq_zero_of_no_path (congrArg Prod.snd hi) (fun q => by cases q <;> decide))
    · have hi := idem_of_map g1_3_idem (lin12 f)
      exact Prod.ext (pmod_eq_zero_of_no_path (congrArg Prod.fst hi) (fun q => by cases q <;>
        decide))
        (pmod_eq_zero_of_no_path (congrArg Prod.snd hi) (fun q => by cases q <;> decide))
  · apply hom_obj2_ext
    · have hi := idem_of_map g2_0_idem (lin23 f)
      exact Prod.ext (pmod_eq_zero_of_no_path (congrArg Prod.fst hi) (fun q => by cases q <;>
        decide))
        (pmod_eq_zero_of_no_path (congrArg Prod.snd hi) (fun q => by cases q <;> decide))
    · have hi := idem_of_map g2_1_idem (lin23 f)
      exact Prod.ext (pmod_eq_zero_of_no_path (congrArg Prod.fst hi) (fun q => by cases q <;>
        decide))
        (pmod_eq_zero_of_no_path (congrArg Prod.snd hi) (fun q => by cases q <;> decide))

private lemma endDiff_0_inj (x : H8.V) (hx : x ∈ H8.gr 0)
    (r : EndDeg pRes (-1)) (hr : endDiffNeg1 r = g1Deg0 (hVal x)) : x = 0 := by
  have hx' : ∀ b : HBasis, hDeg b ≠ 0 → hVal x b = 0 := hx
  have h00_app : ∀ v : Obj0, dNeg1 (lin01 r v) = lin00 (g1Deg0 (hVal x)) v := fun v => by
    rw [← lin00_endDiffNeg1, hr]
  have hr0 : lin01 r g0_0 = 0 := by
    have hi := idem_of_map g0_0_idem (lin01 r)
    refine Prod.ext (pmod_eq_zero_of_no_path (congrArg Prod.fst hi) (fun q => by cases q <;>
      decide))
      (Prod.ext (pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.1) hi) (fun q =>
        by cases q <;> decide))
        (Prod.ext (pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.2.1) hi) (fun q =>
          by cases q <;> decide))
          (pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.2.2) hi) (fun q =>
            by cases q <;> decide))))
  have hr1 : lin01 r g0_1 = 0 := by
    have hi := idem_of_map g0_1_idem (lin01 r)
    refine Prod.ext (pmod_eq_zero_of_no_path (congrArg Prod.fst hi) (fun q => by cases q <;>
      decide))
      (Prod.ext (pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.1) hi) (fun q =>
        by cases q <;> decide))
        (Prod.ext (pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.2.1) hi) (fun q =>
          by cases q <;> decide))
          (pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.2.2) hi) (fun q =>
            by cases q <;> decide))))
  have hr3 : lin01 r g0_3 = 0 := by
    have hi := idem_of_map g0_3_idem (lin01 r)
    refine Prod.ext (pmod_eq_zero_of_no_path (congrArg Prod.fst hi) (fun q => by cases q <;>
      decide))
      (Prod.ext (pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.1) hi) (fun q =>
        by cases q <;> decide))
        (Prod.ext (pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.2.1) hi) (fun q =>
          by cases q <;> decide))
          (pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.2.2) hi) (fun q =>
            by cases q <;> decide))))
  have hr2a : (lin01 r g0_2).2.2.1 = 0 :=
    pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.2.1) (idem_of_map g0_2_idem (lin01 r)))
      (fun q => by cases q <;> decide)
  have hr2b : (lin01 r g0_2).2.2.2 = 0 :=
    pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.2.2) (idem_of_map g0_2_idem (lin01 r)))
      (fun q => by cases q <;> decide)
  have hg0 := h00_app g0_0; rw [hr0, map_zero, lin00_g1Deg0] at hg0
  have hg1 := h00_app g0_1; rw [hr1, map_zero, lin00_g1Deg0] at hg1
  have hg2 := h00_app g0_2; rw [lin00_g1Deg0] at hg2
  have hg3 := h00_app g0_3; rw [hr3, map_zero, lin00_g1Deg0] at hg3
  have he0 : hVal x .e0 = 0 := by
    have h := congrArg (fun z : Obj0 => z.1.val.val .v1) hg0
    simp only [g0_0, Prod.fst_zero, pmod_zero_val, cSmulPMod_val, pGen_v1] at h
    linear_combination -h
  have hal : hVal x .al = 0 := by
    have h := congrArg (fun z : Obj0 => z.2.1.val.val .v1) hg0
    simp only [g0_0, Prod.snd_zero, Prod.fst_zero, pmod_add_val, pmod_zero_val, cSmulPMod_val,
      pGen_v1] at h
    linear_combination -h
  have he1 : hVal x .e1 = 0 := by
    have h := congrArg (fun z : Obj0 => z.2.1.val.val .v1) hg1
    simp only [g0_1, Prod.snd_zero, Prod.fst_zero, pmod_add_val, pmod_zero_val, cSmulPMod_val,
      pGen_v1] at h
    linear_combination -h
  have he2 : hVal x .e2 = 0 := by
    have h := congrArg (fun z : Obj0 => z.2.2.1.val.val .v2) hg2
    change (rA (lin01 r g0_2).2.2.1 + rF (lin01 r g0_2).2.2.2).val.val .v2 = _ at h
    rw [hr2a, hr2b, map_zero, map_zero, add_zero] at h
    simp only [g0_2, pmod_zero_val, cSmulPMod_val, pGen_v2] at h
    linear_combination -h
  have he3 : hVal x .e3 = 0 := by
    have h := congrArg (fun z : Obj0 => z.2.2.2.val.val .v3) hg3
    simp only [g0_3, Prod.snd_zero, pmod_zero_val, cSmulPMod_val, pGen_v3] at h
    linear_combination -h
  have hx0 : hVal x = 0 := by
    funext b
    cases b
    · exact he0
    · exact he1
    · exact he2
    · exact he3
    · exact hal
    · exact hx' .be (by decide)
    · exact hx' .ga (by decide)
    · exact hx' .de (by decide)
  rw [← mkH8_hVal x, hx0]; rfl

private noncomputable def mkNeg1Map (cr : ℂ) : Obj0 →ₗ[Alg13] Obj1 where
  toFun v := (0, cSmulPMod cr v.2.2.1, 0, 0)
  map_add' _ _ := Prod.ext (add_zero 0).symm
    (Prod.ext (map_add _ _ _) (Prod.ext (add_zero 0).symm (add_zero 0).symm))
  map_smul' a _ := Prod.ext (smul_zero a).symm
    (Prod.ext (map_smul _ _ _) (Prod.ext (smul_zero a).symm (smul_zero a).symm))

private noncomputable def mkNeg1End (cr : ℂ) : EndDeg pRes (-1)
  | Int.ofNat 0, Int.negSucc 0, _ => mkNeg1Map cr
  | _, _, _ => 0

private lemma lin01_mkNeg1 (cr : ℂ) (v : Obj0) :
    lin01 (mkNeg1End cr) v = (0, cSmulPMod cr v.2.2.1, 0, 0) := rfl
private lemma lin12_mkNeg1 (cr : ℂ) (v : Obj1) : lin12 (mkNeg1End cr) v = 0 := rfl
private lemma lin23_mkNeg1 (cr : ℂ) (v : Obj2) : lin23 (mkNeg1End cr) v = 0 := rfl

private lemma lin00_endDiff_mkNeg1 (cr : ℂ) (v : Obj0) :
    lin00 (endDiffNeg1 (mkNeg1End cr)) v = (0, rE (cSmulPMod cr v.2.2.1), 0, 0) := by
  rw [lin00_endDiffNeg1, lin01_mkNeg1]
  refine Prod.ext (map_zero _) (Prod.ext rfl (Prod.ext ?_ rfl))
  change rA 0 + rF 0 = 0
  rw [map_zero, map_zero, add_zero]

private lemma lin11_endDiff_mkNeg1 (cr : ℂ) (v : Obj1) :
    lin11 (endDiffNeg1 (mkNeg1End cr)) v = (0, cSmulPMod cr (rA v.2.2.1 + rF v.2.2.2), 0, 0) := by
  rw [lin11_endDiffNeg1, lin12_mkNeg1, map_zero, zero_add, lin01_mkNeg1]
  rfl

private lemma lin22_endDiff_mkNeg1 (cr : ℂ) (v : Obj2) :
    lin22 (endDiffNeg1 (mkNeg1End cr)) v = 0 := by
  rw [lin22_endDiffNeg1, lin23_mkNeg1, lin12_mkNeg1, map_zero, add_zero]

private lemma lin33_endDiff_mkNeg1 (cr : ℂ) (v : Obj3) :
    lin33 (endDiffNeg1 (mkNeg1End cr)) v = 0 := by
  rw [lin33_endDiffNeg1, lin23_mkNeg1]

private lemma endDiff_0_surj (f : EndDeg pRes 0) (hf : endDiff0 f = 0) :
    ∃ x : H8.V, IsCocycle H8 0 x ∧
      ∃ r : EndDeg pRes (-1), endDiffNeg1 r = f - g1Deg0 (hVal x) := by
  let f0 := lin00 f
  let f1 := lin11 f
  let f2 := lin22 f
  let f3 := lin33 f
  have h10 : ∀ v : Obj1, dNeg1 (f1 v) - f0 (dNeg1 v) = 0 := fun v => by
    rw [← lin10_endDiff0, hf, lin10_zero]; rfl
  have h21 : ∀ v : Obj2, dNeg2 (f2 v) - f1 (dNeg2 v) = 0 := fun v => by
    rw [← lin21_endDiff0, hf, lin21_zero]; rfl
  have h32 : ∀ v : Obj3, dNeg3 (f3 v) - f2 (dNeg3 v) = 0 := fun v => by
    rw [← lin32_endDiff0, hf, lin32_zero]; rfl
  have eq_32_00 : (f3 g3_0).1.val.val .v3 = (f2 g2_0).1.val.val .u2 := by
    have h := congrArg (fun z : Obj2 => z.1.val.val .c) (h32 g3_0)
    rw [dNeg3_g3_0, map_smul] at h
    change (rC (f3 g3_0).1).val.val .c - (basisP .c • (f2 g2_0).1).val.val .c = 0 at h
    rw [rC_val, pmod_smul_val] at h; dsimp [algMul, basisP] at h; linear_combination h
  have eq_32_01 : (f3 g3_0).2.val.val .v3 = (f2 g2_0).2.val.val .u2 := by
    have h := congrArg (fun z : Obj2 => z.2.val.val .c) (h32 g3_0)
    rw [dNeg3_g3_0, map_smul] at h
    change (rC (f3 g3_0).2).val.val .c - (basisP .c • (f2 g2_0).2).val.val .c = 0 at h
    rw [rC_val, pmod_smul_val] at h; dsimp [algMul, basisP] at h; linear_combination h
  have eq_32_10 : (f3 g3_1).1.val.val .v3 = (f2 g2_1).1.val.val .u2 := by
    have h := congrArg (fun z : Obj2 => z.1.val.val .c) (h32 g3_1)
    rw [dNeg3_g3_1, map_smul] at h
    change (rC (f3 g3_1).1).val.val .c - (basisP .c • (f2 g2_1).1).val.val .c = 0 at h
    rw [rC_val, pmod_smul_val] at h; dsimp [algMul, basisP] at h; linear_combination h
  have eq_32_11 : (f3 g3_1).2.val.val .v3 = (f2 g2_1).2.val.val .u2 := by
    have h := congrArg (fun z : Obj2 => z.2.val.val .c) (h32 g3_1)
    rw [dNeg3_g3_1, map_smul] at h
    change (rC (f3 g3_1).2).val.val .c - (basisP .c • (f2 g2_1).2).val.val .c = 0 at h
    rw [rC_val, pmod_smul_val] at h; dsimp [algMul, basisP] at h; linear_combination h
  have eq_21_00 : (f2 g2_0).1.val.val .u2 = (f1 g1_0).1.val.val .u1 := by
    have h := congrArg (fun z : Obj1 => z.1.val.val .b) (h21 g2_0)
    rw [dNeg2_g2_0, map_smul] at h
    change (rB (f2 g2_0).1).val.val .b - (basisP .b • (f1 g1_0).1).val.val .b = 0 at h
    rw [rB_val, pmod_smul_val] at h; dsimp [algMul, basisP] at h; linear_combination h
  have eq_21_02 : (f2 g2_0).2.val.val .u2 = (f1 g1_0).2.2.1.val.val .u1 := by
    have h := congrArg (fun z : Obj1 => z.2.2.1.val.val .b) (h21 g2_0)
    rw [dNeg2_g2_0, map_smul] at h
    change (rB (f2 g2_0).2).val.val .b - (basisP .b • (f1 g1_0).2.2.1).val.val .b = 0 at h
    rw [rB_val, pmod_smul_val] at h; dsimp [algMul, basisP] at h; linear_combination h
  have eq_21_10 : (f2 g2_1).1.val.val .u2 = (f1 g1_2).1.val.val .u1 := by
    have h := congrArg (fun z : Obj1 => z.1.val.val .b) (h21 g2_1)
    rw [dNeg2_g2_1, map_smul] at h
    change (rB (f2 g2_1).1).val.val .b - (basisP .b • (f1 g1_2).1).val.val .b = 0 at h
    rw [rB_val, pmod_smul_val] at h; dsimp [algMul, basisP] at h; linear_combination h
  have eq_21_12 : (f2 g2_1).2.val.val .u2 = (f1 g1_2).2.2.1.val.val .u1 := by
    have h := congrArg (fun z : Obj1 => z.2.2.1.val.val .b) (h21 g2_1)
    rw [dNeg2_g2_1, map_smul] at h
    change (rB (f2 g2_1).2).val.val .b - (basisP .b • (f1 g1_2).2.2.1).val.val .b = 0 at h
    rw [rB_val, pmod_smul_val] at h; dsimp [algMul, basisP] at h; linear_combination h
  have eq_10_00 : (f1 g1_0).1.val.val .u1 = (f0 g0_0).1.val.val .v1 := by
    have h := congrArg (fun z : Obj0 => z.1.val.val .ae) (h10 g1_0)
    rw [dNeg1_g1_0, map_smul] at h
    change (rAE (f1 g1_0).1).val.val .ae - (basisP .ae • (f0 g0_0).1).val.val .ae = 0 at h
    rw [rAE_val, pmod_smul_val] at h; dsimp [algMul, basisP] at h; linear_combination h
  have eq_10_01 : (f1 g1_0).2.1.val.val .a = (f0 g0_0).2.1.val.val .v1 := by
    have h := congrArg (fun z : Obj0 => z.2.1.val.val .ae) (h10 g1_0)
    rw [dNeg1_g1_0, map_smul] at h
    change (rE (f1 g1_0).2.1).val.val .ae - (basisP .ae • (f0 g0_0).2.1).val.val .ae = 0 at h
    rw [rE_val, pmod_smul_val] at h; dsimp [algMul, basisP] at h; linear_combination h
  have eq_10_02 : (f1 g1_0).2.2.1.val.val .u1 = 0 := by
    have h := congrArg (fun z : Obj0 => z.2.2.1.val.val .a) (h10 g1_0)
    have hz : (f0 g0_0).2.2.1 = 0 :=
      pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.2.1) (idem_of_map g0_0_idem f0))
        (fun q => by cases q <;> decide)
    rw [dNeg1_g1_0, map_smul] at h
    change (rA (f1 g1_0).2.2.1 + rF (f1 g1_0).2.2.2).val.val .a -
      (basisP .ae • (f0 g0_0).2.2.1).val.val .a = 0 at h
    rw [hz, smul_zero, pmod_add_val, rA_val, rF_val, pmod_zero_val] at h
    dsimp [algMul, basisP] at h; linear_combination h
  have eq_10_10 : (f0 g0_1).1.val.val .v1 = 0 := by
    have h := congrArg (fun z : Obj0 => z.1.val.val .e) (h10 g1_1)
    have hz : (f1 g1_1).1 = 0 :=
      pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.1) (idem_of_map g1_1_idem f1))
        (fun q => by cases q <;> decide)
    rw [dNeg1_g1_1, map_smul] at h
    change (rAE (f1 g1_1).1).val.val .e - (basisP .e • (f0 g0_1).1).val.val .e = 0 at h
    rw [hz, map_zero, pmod_zero_val, pmod_smul_val] at h
    dsimp [algMul, basisP] at h; linear_combination -h
  have eq_10_11 : (f1 g1_1).2.1.val.val .v2 = (f0 g0_1).2.1.val.val .v1 := by
    have h := congrArg (fun z : Obj0 => z.2.1.val.val .e) (h10 g1_1)
    rw [dNeg1_g1_1, map_smul] at h
    change (rE (f1 g1_1).2.1).val.val .e - (basisP .e • (f0 g0_1).2.1).val.val .e = 0 at h
    rw [rE_val, pmod_smul_val] at h; dsimp [algMul, basisP] at h; linear_combination h
  have eq_10_30 : (f0 g0_2).1.val.val .e = 0 := by
    have h := congrArg (fun z : Obj0 => z.1.val.val .fe) (h10 g1_3)
    have hz : (f1 g1_3).1 = 0 :=
      pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.1) (idem_of_map g1_3_idem f1))
        (fun q => by cases q <;> decide)
    rw [dNeg1_g1_3, map_smul] at h
    change (rAE (f1 g1_3).1).val.val .fe - (basisP .f • (f0 g0_2).1).val.val .fe = 0 at h
    rw [hz, map_zero, pmod_zero_val, pmod_smul_val] at h
    dsimp [algMul, basisP] at h; linear_combination -h
  have eq_10_20 : (f1 g1_2).1.val.val .u1 = (f0 g0_2).1.val.val .e := by
    have h := congrArg (fun z : Obj0 => z.1.val.val .ae) (h10 g1_2)
    rw [dNeg1_g1_2, map_smul] at h
    change (rAE (f1 g1_2).1).val.val .ae - (basisP .a • (f0 g0_2).1).val.val .ae = 0 at h
    rw [rAE_val, pmod_smul_val] at h; dsimp [algMul, basisP] at h; linear_combination h
  have eq_10_21 : (f1 g1_2).2.1.val.val .a = (f0 g0_2).2.1.val.val .e := by
    have h := congrArg (fun z : Obj0 => z.2.1.val.val .ae) (h10 g1_2)
    rw [dNeg1_g1_2, map_smul] at h
    change (rE (f1 g1_2).2.1).val.val .ae - (basisP .a • (f0 g0_2).2.1).val.val .ae = 0 at h
    rw [rE_val, pmod_smul_val] at h; dsimp [algMul, basisP] at h; linear_combination h
  have eq_10_22 : (f1 g1_2).2.2.1.val.val .u1 = (f0 g0_2).2.2.1.val.val .v2 := by
    have h := congrArg (fun z : Obj0 => z.2.2.1.val.val .a) (h10 g1_2)
    rw [dNeg1_g1_2, map_smul] at h
    change (rA (f1 g1_2).2.2.1 + rF (f1 g1_2).2.2.2).val.val .a -
      (basisP .a • (f0 g0_2).2.2.1).val.val .a = 0 at h
    rw [pmod_add_val, rA_val, rF_val, pmod_smul_val] at h
    dsimp [algMul, basisP] at h; linear_combination h
  have eq_10_31 : (f1 g1_3).2.1.val.val .f = (f0 g0_2).2.1.val.val .e := by
    have h := congrArg (fun z : Obj0 => z.2.1.val.val .fe) (h10 g1_3)
    rw [dNeg1_g1_3, map_smul] at h
    change (rE (f1 g1_3).2.1).val.val .fe - (basisP .f • (f0 g0_2).2.1).val.val .fe = 0 at h
    rw [rE_val, pmod_smul_val] at h; dsimp [algMul, basisP] at h; linear_combination h
  have eq_10_32 : (f1 g1_3).2.2.2.val.val .w = (f0 g0_2).2.2.1.val.val .v2 := by
    have h := congrArg (fun z : Obj0 => z.2.2.1.val.val .f) (h10 g1_3)
    rw [dNeg1_g1_3, map_smul] at h
    change (rA (f1 g1_3).2.2.1 + rF (f1 g1_3).2.2.2).val.val .f -
      (basisP .f • (f0 g0_2).2.2.1).val.val .f = 0 at h
    rw [pmod_add_val, rA_val, rF_val, pmod_smul_val] at h
    dsimp [algMul, basisP] at h; linear_combination h
  let xv : HVec := fun
    | .e0 => (f0 g0_0).1.val.val .v1
    | .e1 => (f0 g0_1).2.1.val.val .v1
    | .e2 => (f0 g0_2).2.2.1.val.val .v2
    | .e3 => (f0 g0_3).2.2.2.val.val .v3
    | .al => (f0 g0_0).2.1.val.val .v1
    | _ => 0
  let cr : ℂ := (f0 g0_2).2.1.val.val .e
  refine ⟨mkH8 xv, ⟨fun b hb => by change xv b = 0; cases b <;> first | rfl | exact absurd rfl hb,
    rfl⟩,
    mkNeg1End cr, ?_⟩
  rw [hVal_mkH8]
  apply endDeg0_eq
  · apply hom_obj0_ext
    · have hl := idem_of_map g0_0_idem (lin00 (endDiffNeg1 (mkNeg1End cr)))
      have hr' := idem_of_map g0_0_idem (lin00 (f - g1Deg0 xv))
      refine Prod.ext
        (pmod_eq_of_unique_path .v1 (congrArg Prod.fst hl) (congrArg Prod.fst hr')
          (fun q hq => by cases q <;> first | exact absurd rfl hq | decide) ?_)
        (Prod.ext
          (pmod_eq_of_unique_path .v1 (congrArg (fun z : Obj0 => z.2.1) hl)
            (congrArg (fun z : Obj0 => z.2.1) hr')
            (fun q hq => by cases q <;> first | exact absurd rfl hq | decide) ?_)
          (Prod.ext
            ((pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.2.1) hl) (fun q =>
              by cases q <;> decide)).trans
              (pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.2.1) hr') (fun q =>
                by cases q <;> decide)).symm)
            ((pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.2.2) hl) (fun q =>
              by cases q <;> decide)).trans
              (pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.2.2) hr') (fun q =>
                by cases q <;> decide)).symm)))
      · rw [lin00_endDiff_mkNeg1, lin00_sub, lin00_g1Deg0]
        change (0 : ℂ) = (f0 g0_0).1.val.val .v1 - (cSmulPMod (xv .e0) (pGen .v1)).val.val .v1
        rw [cSmulPMod_val, pGen_v1]; dsimp only [xv]; ring
      · rw [lin00_endDiff_mkNeg1, lin00_sub, lin00_g1Deg0]
        change (rE (cSmulPMod cr 0)).val.val .v1 =
          (f0 g0_0).2.1.val.val .v1 -
            (cSmulPMod (xv .e1) 0 + cSmulPMod (xv .al) (pGen .v1)).val.val .v1
        rw [map_zero, map_zero, pmod_add_val, cSmulPMod_val, cSmulPMod_val, pmod_zero_val,
          pGen_v1]; dsimp only [xv]; ring
    · have hl := idem_of_map g0_1_idem (lin00 (endDiffNeg1 (mkNeg1End cr)))
      have hr' := idem_of_map g0_1_idem (lin00 (f - g1Deg0 xv))
      refine Prod.ext
        (pmod_eq_of_unique_path .v1 (congrArg Prod.fst hl) (congrArg Prod.fst hr')
          (fun q hq => by cases q <;> first | exact absurd rfl hq | decide) ?_)
        (Prod.ext
          (pmod_eq_of_unique_path .v1 (congrArg (fun z : Obj0 => z.2.1) hl)
            (congrArg (fun z : Obj0 => z.2.1) hr')
            (fun q hq => by cases q <;> first | exact absurd rfl hq | decide) ?_)
          (Prod.ext
            ((pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.2.1) hl) (fun q =>
              by cases q <;> decide)).trans
              (pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.2.1) hr') (fun q =>
                by cases q <;> decide)).symm)
            ((pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.2.2) hl) (fun q =>
              by cases q <;> decide)).trans
              (pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.2.2) hr') (fun q =>
                by cases q <;> decide)).symm)))
      · rw [lin00_endDiff_mkNeg1, lin00_sub, lin00_g1Deg0]
        change (0 : ℂ) = (f0 g0_1).1.val.val .v1 - (cSmulPMod (xv .e0) 0).val.val .v1
        rw [eq_10_10, cSmulPMod_val, pmod_zero_val]; ring
      · rw [lin00_endDiff_mkNeg1, lin00_sub, lin00_g1Deg0]
        change (rE (cSmulPMod cr 0)).val.val .v1 =
          (f0 g0_1).2.1.val.val .v1 -
            (cSmulPMod (xv .e1) (pGen .v1) + cSmulPMod (xv .al) 0).val.val .v1
        rw [map_zero, map_zero, pmod_add_val, cSmulPMod_val, cSmulPMod_val, pmod_zero_val,
          pGen_v1]; dsimp only [xv]; ring
    · have hl := idem_of_map g0_2_idem (lin00 (endDiffNeg1 (mkNeg1End cr)))
      have hr' := idem_of_map g0_2_idem (lin00 (f - g1Deg0 xv))
      refine Prod.ext
        (pmod_eq_of_unique_path .e (congrArg Prod.fst hl) (congrArg Prod.fst hr')
          (fun q hq => by cases q <;> first | exact absurd rfl hq | decide) ?_)
        (Prod.ext
          (pmod_eq_of_unique_path .e (congrArg (fun z : Obj0 => z.2.1) hl)
            (congrArg (fun z : Obj0 => z.2.1) hr')
            (fun q hq => by cases q <;> first | exact absurd rfl hq | decide) ?_)
          (Prod.ext
            (pmod_eq_of_unique_path .v2 (congrArg (fun z : Obj0 => z.2.2.1) hl)
              (congrArg (fun z : Obj0 => z.2.2.1) hr')
              (fun q hq => by cases q <;> first | exact absurd rfl hq | decide) ?_)
            ((pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.2.2) hl) (fun q =>
              by cases q <;> decide)).trans
              (pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.2.2) hr') (fun q =>
                by cases q <;> decide)).symm)))
      · rw [lin00_endDiff_mkNeg1, lin00_sub, lin00_g1Deg0]
        change (0 : ℂ) = (f0 g0_2).1.val.val .e - (cSmulPMod (xv .e0) 0).val.val .e
        rw [eq_10_30, cSmulPMod_val, pmod_zero_val]; ring
      · rw [lin00_endDiff_mkNeg1, lin00_sub, lin00_g1Deg0]
        change (rE (cSmulPMod cr (pGen .v2))).val.val .e =
          (f0 g0_2).2.1.val.val .e - (cSmulPMod (xv .e1) 0 + cSmulPMod (xv .al) 0).val.val .e
        rw [rE_val, pmod_add_val, cSmulPMod_val, cSmulPMod_val, pmod_zero_val]
        dsimp [algMul, basisP]; rw [cSmulPMod_val, pGen_v2]; dsimp only [cr]; ring
      · rw [lin00_endDiff_mkNeg1, lin00_sub, lin00_g1Deg0]
        change (0 : ℂ) = (f0 g0_2).2.2.1.val.val .v2 - (cSmulPMod (xv .e2) (pGen .v2)).val.val .v2
        rw [cSmulPMod_val, pGen_v2]; dsimp only [xv]; ring
    · have hl := idem_of_map g0_3_idem (lin00 (endDiffNeg1 (mkNeg1End cr)))
      have hr' := idem_of_map g0_3_idem (lin00 (f - g1Deg0 xv))
      refine Prod.ext
        ((pmod_eq_zero_of_no_path (congrArg Prod.fst hl) (fun q => by cases q <;> decide)).trans
          (pmod_eq_zero_of_no_path (congrArg Prod.fst hr') (fun q => by cases q <;> decide)).symm)
        (Prod.ext
          ((pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.1) hl) (fun q =>
            by cases q <;> decide)).trans
            (pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.1) hr') (fun q =>
              by cases q <;> decide)).symm)
          (Prod.ext
            ((pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.2.1) hl) (fun q =>
              by cases q <;> decide)).trans
              (pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.2.1) hr') (fun q =>
                by cases q <;> decide)).symm)
            (pmod_eq_of_unique_path .v3 (congrArg (fun z : Obj0 => z.2.2.2) hl)
              (congrArg (fun z : Obj0 => z.2.2.2) hr')
              (fun q hq => by cases q <;> first | exact absurd rfl hq | decide) ?_)))
      rw [lin00_endDiff_mkNeg1, lin00_sub, lin00_g1Deg0]
      change (0 : ℂ) = (f0 g0_3).2.2.2.val.val .v3 - (cSmulPMod (xv .e3) (pGen .v3)).val.val .v3
      rw [cSmulPMod_val, pGen_v3]; dsimp only [xv]; ring
  · apply hom_obj1_ext
    · have hl := idem_of_map g1_0_idem (lin11 (endDiffNeg1 (mkNeg1End cr)))
      have hr' := idem_of_map g1_0_idem (lin11 (f - g1Deg0 xv))
      refine Prod.ext
        (pmod_eq_of_unique_path .u1 (congrArg Prod.fst hl) (congrArg Prod.fst hr')
          (fun q hq => by cases q <;> first | exact absurd rfl hq | decide) ?_)
        (Prod.ext
          (pmod_eq_of_unique_path .a (congrArg (fun z : Obj1 => z.2.1) hl)
            (congrArg (fun z : Obj1 => z.2.1) hr')
            (fun q hq => by cases q <;> first | exact absurd rfl hq | decide) ?_)
          (Prod.ext
            (pmod_eq_of_unique_path .u1 (congrArg (fun z : Obj1 => z.2.2.1) hl)
              (congrArg (fun z : Obj1 => z.2.2.1) hr')
              (fun q hq => by cases q <;> first | exact absurd rfl hq | decide) ?_)
            ((pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.2.2) hl) (fun q =>
              by cases q <;> decide)).trans
              (pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.2.2) hr') (fun q =>
                by cases q <;> decide)).symm)))
      · rw [lin11_endDiff_mkNeg1, lin11_sub, lin11_g1Deg0]
        change (0 : ℂ) = (f1 g1_0).1.val.val .u1 - (cSmulPMod (xv .e0) (pGen .u1)).val.val .u1
        rw [eq_10_00, cSmulPMod_val, pGen_u1]; dsimp only [xv]; ring
      · rw [lin11_endDiff_mkNeg1, lin11_sub, lin11_g1Deg0]
        change (cSmulPMod cr (rA 0 + rF 0)).val.val .a =
          (f1 g1_0).2.1.val.val .a -
            (cSmulPMod (xv .e1) 0 + cSmulPMod (xv .al) (rA (pGen .u1))).val.val .a
        rw [map_zero, map_zero, add_zero, map_zero, pmod_add_val, cSmulPMod_val, cSmulPMod_val,
          pmod_zero_val, rA_val, eq_10_01]
        dsimp [algMul, basisP]; rw [pGen_u1]; dsimp only [xv]; ring
      · rw [lin11_endDiff_mkNeg1, lin11_sub, lin11_g1Deg0]
        change (0 : ℂ) = (f1 g1_0).2.2.1.val.val .u1 - (cSmulPMod (xv .e2) 0).val.val .u1
        rw [eq_10_02, cSmulPMod_val, pmod_zero_val]; ring
    · have hl := idem_of_map g1_1_idem (lin11 (endDiffNeg1 (mkNeg1End cr)))
      have hr' := idem_of_map g1_1_idem (lin11 (f - g1Deg0 xv))
      refine Prod.ext
        ((pmod_eq_zero_of_no_path (congrArg Prod.fst hl) (fun q => by cases q <;> decide)).trans
          (pmod_eq_zero_of_no_path (congrArg Prod.fst hr') (fun q => by cases q <;> decide)).symm)
        (Prod.ext
          (pmod_eq_of_unique_path .v2 (congrArg (fun z : Obj1 => z.2.1) hl)
            (congrArg (fun z : Obj1 => z.2.1) hr')
            (fun q hq => by cases q <;> first | exact absurd rfl hq | decide) ?_)
          (Prod.ext
            ((pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.2.1) hl) (fun q =>
              by cases q <;> decide)).trans
              (pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.2.1) hr') (fun q =>
                by cases q <;> decide)).symm)
            ((pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.2.2) hl) (fun q =>
              by cases q <;> decide)).trans
              (pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.2.2) hr') (fun q =>
                by cases q <;> decide)).symm)))
      rw [lin11_endDiff_mkNeg1, lin11_sub, lin11_g1Deg0]
      change (cSmulPMod cr (rA 0 + rF 0)).val.val .v2 =
        (f1 g1_1).2.1.val.val .v2 -
          (cSmulPMod (xv .e1) (pGen .v2) + cSmulPMod (xv .al) (rA 0)).val.val .v2
      rw [map_zero, map_zero, add_zero, map_zero, pmod_add_val, cSmulPMod_val, cSmulPMod_val,
        pmod_zero_val, pGen_v2, eq_10_11]; dsimp only [xv]; ring
    · have hl := idem_of_map g1_2_idem (lin11 (endDiffNeg1 (mkNeg1End cr)))
      have hr' := idem_of_map g1_2_idem (lin11 (f - g1Deg0 xv))
      refine Prod.ext
        (pmod_eq_of_unique_path .u1 (congrArg Prod.fst hl) (congrArg Prod.fst hr')
          (fun q hq => by cases q <;> first | exact absurd rfl hq | decide) ?_)
        (Prod.ext
          (pmod_eq_of_unique_path .a (congrArg (fun z : Obj1 => z.2.1) hl)
            (congrArg (fun z : Obj1 => z.2.1) hr')
            (fun q hq => by cases q <;> first | exact absurd rfl hq | decide) ?_)
          (Prod.ext
            (pmod_eq_of_unique_path .u1 (congrArg (fun z : Obj1 => z.2.2.1) hl)
              (congrArg (fun z : Obj1 => z.2.2.1) hr')
              (fun q hq => by cases q <;> first | exact absurd rfl hq | decide) ?_)
            ((pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.2.2) hl) (fun q =>
              by cases q <;> decide)).trans
              (pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.2.2) hr') (fun q =>
                by cases q <;> decide)).symm)))
      · rw [lin11_endDiff_mkNeg1, lin11_sub, lin11_g1Deg0]
        change (0 : ℂ) = (f1 g1_2).1.val.val .u1 - (cSmulPMod (xv .e0) 0).val.val .u1
        rw [eq_10_20, eq_10_30, cSmulPMod_val, pmod_zero_val]; ring
      · rw [lin11_endDiff_mkNeg1, lin11_sub, lin11_g1Deg0]
        change (cSmulPMod cr (rA (pGen .u1) + rF 0)).val.val .a =
          (f1 g1_2).2.1.val.val .a - (cSmulPMod (xv .e1) 0 + cSmulPMod (xv .al) (rA 0)).val.val .a
        rw [map_zero, add_zero, map_zero, map_zero, map_zero, add_zero,
          cSmulPMod_val, pmod_zero_val, rA_val, eq_10_21]
        dsimp [algMul, basisP]; rw [pGen_u1]; dsimp only [cr]; ring
      · rw [lin11_endDiff_mkNeg1, lin11_sub, lin11_g1Deg0]
        change (0 : ℂ) = (f1 g1_2).2.2.1.val.val .u1 - (cSmulPMod (xv .e2) (pGen .u1)).val.val .u1
        rw [eq_10_22, cSmulPMod_val, pGen_u1]; dsimp only [xv]; ring
    · have hl := idem_of_map g1_3_idem (lin11 (endDiffNeg1 (mkNeg1End cr)))
      have hr' := idem_of_map g1_3_idem (lin11 (f - g1Deg0 xv))
      refine Prod.ext
        ((pmod_eq_zero_of_no_path (congrArg Prod.fst hl) (fun q => by cases q <;> decide)).trans
          (pmod_eq_zero_of_no_path (congrArg Prod.fst hr') (fun q => by cases q <;> decide)).symm)
        (Prod.ext
          (pmod_eq_of_unique_path .f (congrArg (fun z : Obj1 => z.2.1) hl)
            (congrArg (fun z : Obj1 => z.2.1) hr')
            (fun q hq => by cases q <;> first | exact absurd rfl hq | decide) ?_)
          (Prod.ext
            ((pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.2.1) hl) (fun q =>
              by cases q <;> decide)).trans
              (pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.2.1) hr') (fun q =>
                by cases q <;> decide)).symm)
            (pmod_eq_of_unique_path .w (congrArg (fun z : Obj1 => z.2.2.2) hl)
              (congrArg (fun z : Obj1 => z.2.2.2) hr')
              (fun q hq => by cases q <;> first | exact absurd rfl hq | decide) ?_)))
      · rw [lin11_endDiff_mkNeg1, lin11_sub, lin11_g1Deg0]
        change (cSmulPMod cr (rA 0 + rF (pGen .w))).val.val .f =
          (f1 g1_3).2.1.val.val .f - (cSmulPMod (xv .e1) 0 + cSmulPMod (xv .al) (rA 0)).val.val .f
        rw [map_zero, zero_add, pmod_add_val, cSmulPMod_val, cSmulPMod_val, cSmulPMod_val,
          pmod_zero_val, rF_val, eq_10_31]
        dsimp [algMul, basisP]; rw [pGen_w]; dsimp only [cr]; ring
      · rw [lin11_endDiff_mkNeg1, lin11_sub, lin11_g1Deg0]
        change (0 : ℂ) = (f1 g1_3).2.2.2.val.val .w - (cSmulPMod (xv .e2) (pGen .w)).val.val .w
        rw [eq_10_32, cSmulPMod_val, pGen_w]; dsimp only [xv]; ring
  · apply hom_obj2_ext
    · have hl := idem_of_map g2_0_idem (lin22 (endDiffNeg1 (mkNeg1End cr)))
      have hr' := idem_of_map g2_0_idem (lin22 (f - g1Deg0 xv))
      refine Prod.ext
        (pmod_eq_of_unique_path .u2 (congrArg Prod.fst hl) (congrArg Prod.fst hr')
          (fun q hq => by cases q <;> first | exact absurd rfl hq | decide) ?_)
        (pmod_eq_of_unique_path .u2 (congrArg Prod.snd hl) (congrArg Prod.snd hr')
          (fun q hq => by cases q <;> first | exact absurd rfl hq | decide) ?_)
      · rw [lin22_endDiff_mkNeg1, lin22_sub, lin22_g1Deg0]
        change (0 : ℂ) = (f2 g2_0).1.val.val .u2 - (cSmulPMod (xv .e0) (pGen .u2)).val.val .u2
        rw [eq_21_00, eq_10_00, cSmulPMod_val, pGen_u2]; dsimp only [xv]; ring
      · rw [lin22_endDiff_mkNeg1, lin22_sub, lin22_g1Deg0]
        change (0 : ℂ) = (f2 g2_0).2.val.val .u2 - (cSmulPMod (xv .e2) 0).val.val .u2
        rw [eq_21_02, eq_10_02, cSmulPMod_val, pmod_zero_val]; ring
    · have hl := idem_of_map g2_1_idem (lin22 (endDiffNeg1 (mkNeg1End cr)))
      have hr' := idem_of_map g2_1_idem (lin22 (f - g1Deg0 xv))
      refine Prod.ext
        (pmod_eq_of_unique_path .u2 (congrArg Prod.fst hl) (congrArg Prod.fst hr')
          (fun q hq => by cases q <;> first | exact absurd rfl hq | decide) ?_)
        (pmod_eq_of_unique_path .u2 (congrArg Prod.snd hl) (congrArg Prod.snd hr')
          (fun q hq => by cases q <;> first | exact absurd rfl hq | decide) ?_)
      · rw [lin22_endDiff_mkNeg1, lin22_sub, lin22_g1Deg0]
        change (0 : ℂ) = (f2 g2_1).1.val.val .u2 - (cSmulPMod (xv .e0) 0).val.val .u2
        rw [eq_21_10, eq_10_20, eq_10_30, cSmulPMod_val, pmod_zero_val]; ring
      · rw [lin22_endDiff_mkNeg1, lin22_sub, lin22_g1Deg0]
        change (0 : ℂ) = (f2 g2_1).2.val.val .u2 - (cSmulPMod (xv .e2) (pGen .u2)).val.val .u2
        rw [eq_21_12, eq_10_22, cSmulPMod_val, pGen_u2]; dsimp only [xv]; ring
  · apply hom_obj3_ext
    · have hl := idem_of_map g3_0_idem (lin33 (endDiffNeg1 (mkNeg1End cr)))
      have hr' := idem_of_map g3_0_idem (lin33 (f - g1Deg0 xv))
      refine Prod.ext
        (pmod_eq_of_unique_path .v3 (congrArg Prod.fst hl) (congrArg Prod.fst hr')
          (fun q hq => by cases q <;> first | exact absurd rfl hq | decide) ?_)
        (pmod_eq_of_unique_path .v3 (congrArg Prod.snd hl) (congrArg Prod.snd hr')
          (fun q hq => by cases q <;> first | exact absurd rfl hq | decide) ?_)
      · rw [lin33_endDiff_mkNeg1, lin33_sub, lin33_g1Deg0]
        change (0 : ℂ) = (f3 g3_0).1.val.val .v3 - (cSmulPMod (xv .e0) (pGen .v3)).val.val .v3
        rw [eq_32_00, eq_21_00, eq_10_00, cSmulPMod_val, pGen_v3]; dsimp only [xv]; ring
      · rw [lin33_endDiff_mkNeg1, lin33_sub, lin33_g1Deg0]
        change (0 : ℂ) = (f3 g3_0).2.val.val .v3 - (cSmulPMod (xv .e2) 0).val.val .v3
        rw [eq_32_01, eq_21_02, eq_10_02, cSmulPMod_val, pmod_zero_val]; ring
    · have hl := idem_of_map g3_1_idem (lin33 (endDiffNeg1 (mkNeg1End cr)))
      have hr' := idem_of_map g3_1_idem (lin33 (f - g1Deg0 xv))
      refine Prod.ext
        (pmod_eq_of_unique_path .v3 (congrArg Prod.fst hl) (congrArg Prod.fst hr')
          (fun q hq => by cases q <;> first | exact absurd rfl hq | decide) ?_)
        (pmod_eq_of_unique_path .v3 (congrArg Prod.snd hl) (congrArg Prod.snd hr')
          (fun q hq => by cases q <;> first | exact absurd rfl hq | decide) ?_)
      · rw [lin33_endDiff_mkNeg1, lin33_sub, lin33_g1Deg0]
        change (0 : ℂ) = (f3 g3_1).1.val.val .v3 - (cSmulPMod (xv .e0) 0).val.val .v3
        rw [eq_32_10, eq_21_10, eq_10_20, eq_10_30, cSmulPMod_val, pmod_zero_val]; ring
      · rw [lin33_endDiff_mkNeg1, lin33_sub, lin33_g1Deg0]
        change (0 : ℂ) = (f3 g3_1).2.val.val .v3 - (cSmulPMod (xv .e2) (pGen .v3)).val.val .v3
        rw [eq_32_11, eq_21_12, eq_10_22, cSmulPMod_val, pGen_v3]; dsimp only [xv]; ring

private lemma endDiff_1_inj (x : H8.V) (hx : x ∈ H8.gr 1)
    (r : EndDeg pRes 0) (hr : endDiff0 r = g1Deg1 (hVal x)) : x = 0 := by
  have hx' : ∀ b : HBasis, hDeg b ≠ 1 → hVal x b = 0 := hx
  have hbe : hVal x .be = 0 := by
    have h := congrArg (fun φ => (lin10 φ g1_1).2.2.1.val.val .v2) hr
    rw [lin10_endDiff0, lin10_g1Deg1, dNeg1_g1_1, map_smul] at h
    change (rA (lin11 r g1_1).2.2.1 + rF (lin11 r g1_1).2.2.2).val.val .v2 -
      (basisP .e • (lin00 r g0_1).2.2.1).val.val .v2 =
      (cSmulPMod (hVal x .be) (pGen .v2)).val.val .v2 at h
    rw [pmod_add_val, rA_val, rF_val, pmod_smul_val, cSmulPMod_val, pGen_v2] at h
    dsimp [algMul, basisP] at h
    linear_combination -h
  have hx0 : hVal x = 0 := by
    funext b
    cases b
    · exact hx' .e0 (by decide)
    · exact hx' .e1 (by decide)
    · exact hx' .e2 (by decide)
    · exact hx' .e3 (by decide)
    · exact hx' .al (by decide)
    · exact hbe
    · exact hx' .ga (by decide)
    · exact hx' .de (by decide)
  rw [← mkH8_hVal x, hx0]; rfl

private structure R0Params : Type where
  c0 : ℂ
  c1 : ℂ
  c2 : ℂ
  c3 : ℂ
  c4 : ℂ
  c5 : ℂ
  c6 : ℂ
  c7 : ℂ
  c8 : ℂ
  c9 : ℂ
  c10 : ℂ
  c11 : ℂ
  c12 : ℂ
  c13 : ℂ
  c14 : ℂ
  c15 : ℂ
  c16 : ℂ
  c19 : ℂ
  c21 : ℂ

private noncomputable def mkR0 (q : R0Params) : Obj0 →ₗ[Alg13] Obj0 where
  toFun v := (cSmulPMod q.c19 v.2.1 + cSmulPMod q.c21 (rE v.2.2.1), 0, 0, 0)
  map_add' _ _ := by
    refine Prod.ext ?_ (Prod.ext (add_zero 0).symm (Prod.ext (add_zero 0).symm (add_zero 0).symm))
    simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' a _ := by
    refine Prod.ext ?_ (Prod.ext (smul_zero a).symm (Prod.ext (smul_zero a).symm
      (smul_zero a).symm))
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply]

private noncomputable def mkR1 (q : R0Params) : Obj1 →ₗ[Alg13] Obj1 where
  toFun v :=
    (cSmulPMod q.c8 v.1 + cSmulPMod q.c12 v.2.2.1,
     cSmulPMod q.c9 (rA v.1) + cSmulPMod q.c11 v.2.1 +
       cSmulPMod q.c13 (rA v.2.2.1) + cSmulPMod q.c15 (rF v.2.2.2),
     cSmulPMod q.c10 v.1 + cSmulPMod q.c14 v.2.2.1,
     cSmulPMod q.c16 v.2.2.2)
  map_add' _ _ := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
    · simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
    · simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
    · simp only [Prod.snd_add, map_add]
  map_smul' _ _ := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply]

private noncomputable def mkR2 (q : R0Params) : Obj2 →ₗ[Alg13] Obj2 where
  toFun v := (cSmulPMod q.c4 v.1 + cSmulPMod q.c6 v.2, cSmulPMod q.c5 v.1 + cSmulPMod q.c7 v.2)
  map_add' _ _ := by
    refine Prod.ext ?_ ?_ <;> (simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
  map_smul' _ _ := by
    refine Prod.ext ?_ ?_ <;>
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply]

private noncomputable def mkR3 (q : R0Params) : Obj3 →ₗ[Alg13] Obj3 where
  toFun v := (cSmulPMod q.c0 v.1 + cSmulPMod q.c2 v.2, cSmulPMod q.c1 v.1 + cSmulPMod q.c3 v.2)
  map_add' _ _ := by
    refine Prod.ext ?_ ?_ <;> (simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
  map_smul' _ _ := by
    refine Prod.ext ?_ ?_ <;>
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply]

private noncomputable def mkEnd0 (q : R0Params) : EndDeg pRes 0
  | Int.ofNat 0, Int.ofNat 0, _ => mkR0 q
  | Int.negSucc 0, Int.negSucc 0, _ => mkR1 q
  | Int.negSucc 1, Int.negSucc 1, _ => mkR2 q
  | Int.negSucc 2, Int.negSucc 2, _ => mkR3 q
  | _, _, _ => 0

private lemma lin00_mkEnd0 (q : R0Params) : lin00 (mkEnd0 q) = mkR0 q := rfl
private lemma lin11_mkEnd0 (q : R0Params) : lin11 (mkEnd0 q) = mkR1 q := rfl
private lemma lin22_mkEnd0 (q : R0Params) : lin22 (mkEnd0 q) = mkR2 q := rfl
private lemma lin33_mkEnd0 (q : R0Params) : lin33 (mkEnd0 q) = mkR3 q := rfl

private lemma d_mkEnd0_10_0_0 (q : R0Params) :
    (lin10 (endDiff0 (mkEnd0 q)) g1_0).1.val.val .ae = q.c8 := by
  rw [lin10_endDiff0, lin11_mkEnd0, lin00_mkEnd0, dNeg1_g1_0, map_smul]
  change (rAE (cSmulPMod q.c8 (pGen .u1) + cSmulPMod q.c12 0)).val.val .ae -
    (basisP .ae • (cSmulPMod q.c19 0 + cSmulPMod q.c21 (rE 0))).val.val .ae = q.c8
  simp only [map_zero, add_zero, smul_zero, pmod_zero_val, rAE_val]
  dsimp [algMul, basisP]; simp only [cSmulPMod_val, pGen_u1]; ring

private lemma d_mkEnd0_10_0_1 (q : R0Params) :
    (lin10 (endDiff0 (mkEnd0 q)) g1_0).2.1.val.val .ae = q.c9 := by
  rw [lin10_endDiff0, lin11_mkEnd0, lin00_mkEnd0, dNeg1_g1_0, map_smul]
  change (rE (cSmulPMod q.c9 (rA (pGen .u1)) + cSmulPMod q.c11 0 +
      cSmulPMod q.c13 (rA 0) + cSmulPMod q.c15 (rF 0))).val.val .ae -
    (basisP .ae • (0 : PMod .v1)).val.val .ae = q.c9
  simp only [map_zero, add_zero, smul_zero, pmod_zero_val, rE_val]
  dsimp [algMul, basisP]; simp only [cSmulPMod_val, rA_val]
  dsimp [algMul, basisP]; simp only [pGen_u1]; ring

private lemma d_mkEnd0_10_0_2 (q : R0Params) :
    (lin10 (endDiff0 (mkEnd0 q)) g1_0).2.2.1.val.val .a = q.c10 := by
  rw [lin10_endDiff0, lin11_mkEnd0, lin00_mkEnd0, dNeg1_g1_0, map_smul]
  change (rA (cSmulPMod q.c10 (pGen .u1) + cSmulPMod q.c14 0) +
      rF (cSmulPMod q.c16 0)).val.val .a -
    (basisP .ae • (0 : PMod .v2)).val.val .a = q.c10
  simp only [map_zero, add_zero, smul_zero, pmod_zero_val, rA_val]
  dsimp [algMul, basisP]; simp only [cSmulPMod_val, pGen_u1]; ring

private lemma d_mkEnd0_10_1_0 (q : R0Params) :
    (lin10 (endDiff0 (mkEnd0 q)) g1_1).1.val.val .e = -q.c19 := by
  rw [lin10_endDiff0, lin11_mkEnd0, lin00_mkEnd0, dNeg1_g1_1, map_smul]
  change (rAE (cSmulPMod q.c8 0 + cSmulPMod q.c12 0)).val.val .e -
    (basisP .e • (cSmulPMod q.c19 (pGen .v1) + cSmulPMod q.c21 (rE 0))).val.val .e = -q.c19
  simp only [map_zero, add_zero, pmod_zero_val, pmod_smul_val]
  dsimp [algMul, basisP]; simp only [cSmulPMod_val, pGen_v1]; ring

private lemma d_mkEnd0_10_1_1 (q : R0Params) :
    (lin10 (endDiff0 (mkEnd0 q)) g1_1).2.1.val.val .e = q.c11 := by
  rw [lin10_endDiff0, lin11_mkEnd0, lin00_mkEnd0, dNeg1_g1_1, map_smul]
  change (rE (cSmulPMod q.c9 (rA 0) + cSmulPMod q.c11 (pGen .v2) +
      cSmulPMod q.c13 (rA 0) + cSmulPMod q.c15 (rF 0))).val.val .e -
    (basisP .e • (0 : PMod .v1)).val.val .e = q.c11
  simp only [map_zero, zero_add, add_zero, smul_zero, pmod_zero_val, rE_val]
  dsimp [algMul, basisP]; simp only [cSmulPMod_val, pGen_v2]; ring

private lemma d_mkEnd0_10_1_2 (q : R0Params) :
    (lin10 (endDiff0 (mkEnd0 q)) g1_1).2.2.1.val.val .v2 = 0 := by
  rw [lin10_endDiff0, lin11_mkEnd0, lin00_mkEnd0, dNeg1_g1_1, map_smul]
  change (rA (cSmulPMod q.c10 0 + cSmulPMod q.c14 0) +
      rF (cSmulPMod q.c16 0)).val.val .v2 -
    (basisP .e • (0 : PMod .v2)).val.val .v2 = 0
  simp only [map_zero, add_zero, smul_zero, pmod_zero_val, sub_self]

private lemma d_mkEnd0_10_2_0 (q : R0Params) :
    (lin10 (endDiff0 (mkEnd0 q)) g1_2).1.val.val .ae = q.c12 - q.c21 := by
  rw [lin10_endDiff0, lin11_mkEnd0, lin00_mkEnd0, dNeg1_g1_2, map_smul]
  change (rAE (cSmulPMod q.c8 0 + cSmulPMod q.c12 (pGen .u1))).val.val .ae -
    (basisP .a • (cSmulPMod q.c19 0 + cSmulPMod q.c21 (rE (pGen .v2)))).val.val .ae =
    q.c12 - q.c21
  simp only [map_zero, zero_add, rAE_val, pmod_smul_val]
  dsimp [algMul, basisP]; simp only [cSmulPMod_val, pGen_u1, rE_val]
  dsimp [algMul, basisP]; simp only [pGen_v2]; ring

private lemma d_mkEnd0_10_2_1 (q : R0Params) :
    (lin10 (endDiff0 (mkEnd0 q)) g1_2).2.1.val.val .ae = q.c13 := by
  rw [lin10_endDiff0, lin11_mkEnd0, lin00_mkEnd0, dNeg1_g1_2, map_smul]
  change (rE (cSmulPMod q.c9 (rA 0) + cSmulPMod q.c11 0 +
      cSmulPMod q.c13 (rA (pGen .u1)) + cSmulPMod q.c15 (rF 0))).val.val .ae -
    (basisP .a • (0 : PMod .v1)).val.val .ae = q.c13
  simp only [map_zero, zero_add, add_zero, smul_zero, pmod_zero_val, rE_val]
  dsimp [algMul, basisP]; simp only [cSmulPMod_val, rA_val]
  dsimp [algMul, basisP]; simp only [pGen_u1]; ring

private lemma d_mkEnd0_10_2_2 (q : R0Params) :
    (lin10 (endDiff0 (mkEnd0 q)) g1_2).2.2.1.val.val .a = q.c14 := by
  rw [lin10_endDiff0, lin11_mkEnd0, lin00_mkEnd0, dNeg1_g1_2, map_smul]
  change (rA (cSmulPMod q.c10 0 + cSmulPMod q.c14 (pGen .u1)) +
      rF (cSmulPMod q.c16 0)).val.val .a -
    (basisP .a • (0 : PMod .v2)).val.val .a = q.c14
  simp only [map_zero, zero_add, add_zero, smul_zero, pmod_zero_val, rA_val]
  dsimp [algMul, basisP]; simp only [cSmulPMod_val, pGen_u1]; ring

private lemma d_mkEnd0_10_3_0 (q : R0Params) :
    (lin10 (endDiff0 (mkEnd0 q)) g1_3).1.val.val .fe = -q.c21 := by
  rw [lin10_endDiff0, lin11_mkEnd0, lin00_mkEnd0, dNeg1_g1_3, map_smul]
  change (rAE (cSmulPMod q.c8 0 + cSmulPMod q.c12 0)).val.val .fe -
    (basisP .f • (cSmulPMod q.c19 0 + cSmulPMod q.c21 (rE (pGen .v2)))).val.val .fe = -q.c21
  simp only [map_zero, zero_add, add_zero, pmod_zero_val, pmod_smul_val]
  dsimp [algMul, basisP]; simp only [cSmulPMod_val, rE_val]
  dsimp [algMul, basisP]; simp only [pGen_v2]; ring

private lemma d_mkEnd0_10_3_1 (q : R0Params) :
    (lin10 (endDiff0 (mkEnd0 q)) g1_3).2.1.val.val .fe = q.c15 := by
  rw [lin10_endDiff0, lin11_mkEnd0, lin00_mkEnd0, dNeg1_g1_3, map_smul]
  change (rE (cSmulPMod q.c9 (rA 0) + cSmulPMod q.c11 0 +
      cSmulPMod q.c13 (rA 0) + cSmulPMod q.c15 (rF (pGen .w)))).val.val .fe -
    (basisP .f • (0 : PMod .v1)).val.val .fe = q.c15
  simp only [map_zero, zero_add, smul_zero, pmod_zero_val, rE_val]
  dsimp [algMul, basisP]; simp only [cSmulPMod_val, rF_val]
  dsimp [algMul, basisP]; simp only [pGen_w]; ring

private lemma d_mkEnd0_10_3_2 (q : R0Params) :
    (lin10 (endDiff0 (mkEnd0 q)) g1_3).2.2.1.val.val .f = q.c16 := by
  rw [lin10_endDiff0, lin11_mkEnd0, lin00_mkEnd0, dNeg1_g1_3, map_smul]
  change (rA (cSmulPMod q.c10 0 + cSmulPMod q.c14 0) +
      rF (cSmulPMod q.c16 (pGen .w))).val.val .f -
    (basisP .f • (0 : PMod .v2)).val.val .f = q.c16
  simp only [map_zero, zero_add, smul_zero, pmod_zero_val, rF_val]
  dsimp [algMul, basisP]; simp only [cSmulPMod_val, pGen_w]; ring

private lemma d_mkEnd0_21_0_0 (q : R0Params) :
    (lin21 (endDiff0 (mkEnd0 q)) g2_0).1.val.val .b = q.c4 - q.c8 := by
  rw [lin21_endDiff0, lin22_mkEnd0, lin11_mkEnd0, dNeg2_g2_0, map_smul]
  change (rB (cSmulPMod q.c4 (pGen .u2) + cSmulPMod q.c6 0)).val.val .b -
    (basisP .b • (cSmulPMod q.c8 (pGen .u1) + cSmulPMod q.c12 0)).val.val .b = q.c4 - q.c8
  simp only [map_zero, add_zero, rB_val, pmod_smul_val]
  dsimp [algMul, basisP]; simp only [cSmulPMod_val, pGen_u2, pGen_u1]; ring

private lemma d_mkEnd0_21_0_2 (q : R0Params) :
    (lin21 (endDiff0 (mkEnd0 q)) g2_0).2.2.1.val.val .b = q.c5 - q.c10 := by
  rw [lin21_endDiff0, lin22_mkEnd0, lin11_mkEnd0, dNeg2_g2_0, map_smul]
  change (rB (cSmulPMod q.c5 (pGen .u2) + cSmulPMod q.c7 0)).val.val .b -
    (basisP .b • (cSmulPMod q.c10 (pGen .u1) + cSmulPMod q.c14 0)).val.val .b = q.c5 - q.c10
  simp only [map_zero, add_zero, rB_val, pmod_smul_val]
  dsimp [algMul, basisP]; simp only [cSmulPMod_val, pGen_u2, pGen_u1]; ring

private lemma d_mkEnd0_21_1_0 (q : R0Params) :
    (lin21 (endDiff0 (mkEnd0 q)) g2_1).1.val.val .b = q.c6 - q.c12 := by
  rw [lin21_endDiff0, lin22_mkEnd0, lin11_mkEnd0, dNeg2_g2_1, map_smul]
  change (rB (cSmulPMod q.c4 0 + cSmulPMod q.c6 (pGen .u2))).val.val .b -
    (basisP .b • (cSmulPMod q.c8 0 + cSmulPMod q.c12 (pGen .u1))).val.val .b = q.c6 - q.c12
  simp only [map_zero, zero_add, rB_val, pmod_smul_val]
  dsimp [algMul, basisP]; simp only [cSmulPMod_val, pGen_u2, pGen_u1]; ring

private lemma d_mkEnd0_21_1_2 (q : R0Params) :
    (lin21 (endDiff0 (mkEnd0 q)) g2_1).2.2.1.val.val .b = q.c7 - q.c14 := by
  rw [lin21_endDiff0, lin22_mkEnd0, lin11_mkEnd0, dNeg2_g2_1, map_smul]
  change (rB (cSmulPMod q.c5 0 + cSmulPMod q.c7 (pGen .u2))).val.val .b -
    (basisP .b • (cSmulPMod q.c10 0 + cSmulPMod q.c14 (pGen .u1))).val.val .b = q.c7 - q.c14
  simp only [map_zero, zero_add, rB_val, pmod_smul_val]
  dsimp [algMul, basisP]; simp only [cSmulPMod_val, pGen_u2, pGen_u1]; ring

private lemma d_mkEnd0_32_0_0 (q : R0Params) :
    (lin32 (endDiff0 (mkEnd0 q)) g3_0).1.val.val .c = q.c0 - q.c4 := by
  rw [lin32_endDiff0, lin33_mkEnd0, lin22_mkEnd0, dNeg3_g3_0, map_smul]
  change (rC (cSmulPMod q.c0 (pGen .v3) + cSmulPMod q.c2 0)).val.val .c -
    (basisP .c • (cSmulPMod q.c4 (pGen .u2) + cSmulPMod q.c6 0)).val.val .c = q.c0 - q.c4
  simp only [map_zero, add_zero, rC_val, pmod_smul_val]
  dsimp [algMul, basisP]; simp only [cSmulPMod_val, pGen_v3, pGen_u2]; ring

private lemma d_mkEnd0_32_0_1 (q : R0Params) :
    (lin32 (endDiff0 (mkEnd0 q)) g3_0).2.val.val .c = q.c1 - q.c5 := by
  rw [lin32_endDiff0, lin33_mkEnd0, lin22_mkEnd0, dNeg3_g3_0, map_smul]
  change (rC (cSmulPMod q.c1 (pGen .v3) + cSmulPMod q.c3 0)).val.val .c -
    (basisP .c • (cSmulPMod q.c5 (pGen .u2) + cSmulPMod q.c7 0)).val.val .c = q.c1 - q.c5
  simp only [map_zero, add_zero, rC_val, pmod_smul_val]
  dsimp [algMul, basisP]; simp only [cSmulPMod_val, pGen_v3, pGen_u2]; ring

private lemma d_mkEnd0_32_1_0 (q : R0Params) :
    (lin32 (endDiff0 (mkEnd0 q)) g3_1).1.val.val .c = q.c2 - q.c6 := by
  rw [lin32_endDiff0, lin33_mkEnd0, lin22_mkEnd0, dNeg3_g3_1, map_smul]
  change (rC (cSmulPMod q.c0 0 + cSmulPMod q.c2 (pGen .v3))).val.val .c -
    (basisP .c • (cSmulPMod q.c4 0 + cSmulPMod q.c6 (pGen .u2))).val.val .c = q.c2 - q.c6
  simp only [map_zero, zero_add, rC_val, pmod_smul_val]
  dsimp [algMul, basisP]; simp only [cSmulPMod_val, pGen_v3, pGen_u2]; ring

private lemma d_mkEnd0_32_1_1 (q : R0Params) :
    (lin32 (endDiff0 (mkEnd0 q)) g3_1).2.val.val .c = q.c3 - q.c7 := by
  rw [lin32_endDiff0, lin33_mkEnd0, lin22_mkEnd0, dNeg3_g3_1, map_smul]
  change (rC (cSmulPMod q.c1 0 + cSmulPMod q.c3 (pGen .v3))).val.val .c -
    (basisP .c • (cSmulPMod q.c5 0 + cSmulPMod q.c7 (pGen .u2))).val.val .c = q.c3 - q.c7
  simp only [map_zero, zero_add, rC_val, pmod_smul_val]
  dsimp [algMul, basisP]; simp only [cSmulPMod_val, pGen_v3, pGen_u2]; ring

private lemma endDiff_1_surj (y : EndDeg pRes 1) :
    ∃ x : H8.V, IsCocycle H8 1 x ∧
      ∃ r : EndDeg pRes 0, endDiff0 r = y - g1Deg1 (hVal x) := by
  let y10 := lin10 y
  let y21 := lin21 y
  let y32 := lin32 y
  let Y0  := (y32 g3_0).1.val.val .c
  let Y1  := (y32 g3_0).2.val.val .c
  let Y2  := (y32 g3_1).1.val.val .c
  let Y3  := (y32 g3_1).2.val.val .c
  let Y4  := (y21 g2_0).1.val.val .b
  let Y5  := (y21 g2_0).2.2.1.val.val .b
  let Y6  := (y21 g2_1).1.val.val .b
  let Y7  := (y21 g2_1).2.2.1.val.val .b
  let Y8  := (y10 g1_0).1.val.val .ae
  let Y9  := (y10 g1_0).2.1.val.val .ae
  let Y10 := (y10 g1_0).2.2.1.val.val .a
  let Y11 := (y10 g1_1).1.val.val .e
  let Y12 := (y10 g1_1).2.1.val.val .e
  let Y13 := (y10 g1_1).2.2.1.val.val .v2
  let Y14 := (y10 g1_2).1.val.val .ae
  let Y15 := (y10 g1_2).2.1.val.val .ae
  let Y16 := (y10 g1_2).2.2.1.val.val .a
  let Y17 := (y10 g1_3).1.val.val .fe
  let Y18 := (y10 g1_3).2.1.val.val .fe
  let Y19 := (y10 g1_3).2.2.1.val.val .f
  let q : R0Params :=
    { c21 := -Y17
      c12 := Y14 - Y17
      c6  := Y6 + (Y14 - Y17)
      c2  := Y2 + (Y6 + (Y14 - Y17))
      c8  := Y8
      c4  := Y4 + Y8
      c0  := Y0 + (Y4 + Y8)
      c9  := Y9
      c10 := Y10
      c5  := Y5 + Y10
      c1  := Y1 + (Y5 + Y10)
      c19 := -Y11
      c11 := Y12
      c13 := Y15
      c14 := Y16
      c7  := Y7 + Y16
      c3  := Y3 + (Y7 + Y16)
      c15 := Y18
      c16 := Y19 }
  let xv : HVec := fun | .be => Y13 | _ => 0
  refine ⟨mkH8 xv, ⟨fun b hb => by change xv b = 0; cases b <;> first | rfl | exact absurd rfl hb,
    rfl⟩,
    mkEnd0 q, ?_⟩
  rw [hVal_mkH8]
  apply endDeg1_eq
  · apply hom_obj1_ext
    · have hl := idem_of_map g1_0_idem (lin10 (endDiff0 (mkEnd0 q)))
      have hr' := idem_of_map g1_0_idem (lin10 (y - g1Deg1 xv))
      refine Prod.ext
        (pmod_eq_of_unique_path .ae (congrArg Prod.fst hl) (congrArg Prod.fst hr')
          (fun p hp => by cases p <;> first | exact absurd rfl hp | decide) ?_)
        (Prod.ext
          (pmod_eq_of_unique_path .ae (congrArg (fun z : Obj0 => z.2.1) hl)
            (congrArg (fun z : Obj0 => z.2.1) hr')
            (fun p hp => by cases p <;> first | exact absurd rfl hp | decide) ?_)
          (Prod.ext
            (pmod_eq_of_unique_path .a (congrArg (fun z : Obj0 => z.2.2.1) hl)
              (congrArg (fun z : Obj0 => z.2.2.1) hr')
              (fun p hp => by cases p <;> first | exact absurd rfl hp | decide) ?_)
            ((pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.2.2) hl) (fun p =>
              by cases p <;> decide)).trans
              (pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.2.2) hr') (fun p =>
                by cases p <;> decide)).symm)))
      · rw [d_mkEnd0_10_0_0, lin10_sub, lin10_g1Deg1]
        simp only [Prod.fst_sub, pmod_sub_val, pmod_zero_val, q, Y8, y10]; ring
      · rw [d_mkEnd0_10_0_1, lin10_sub, lin10_g1Deg1]
        simp only [Prod.snd_sub, Prod.fst_sub, pmod_sub_val, pmod_zero_val, q, Y9, y10]; ring
      · rw [d_mkEnd0_10_0_2, lin10_sub, lin10_g1Deg1]
        change q.c10 = (y10 g1_0).2.2.1.val.val .a - (cSmulPMod (xv .be) 0).val.val .a
        rw [cSmulPMod_val, pmod_zero_val]; dsimp only [q, Y10]; ring
    · have hl := idem_of_map g1_1_idem (lin10 (endDiff0 (mkEnd0 q)))
      have hr' := idem_of_map g1_1_idem (lin10 (y - g1Deg1 xv))
      refine Prod.ext
        (pmod_eq_of_unique_path .e (congrArg Prod.fst hl) (congrArg Prod.fst hr')
          (fun p hp => by cases p <;> first | exact absurd rfl hp | decide) ?_)
        (Prod.ext
          (pmod_eq_of_unique_path .e (congrArg (fun z : Obj0 => z.2.1) hl)
            (congrArg (fun z : Obj0 => z.2.1) hr')
            (fun p hp => by cases p <;> first | exact absurd rfl hp | decide) ?_)
          (Prod.ext
            (pmod_eq_of_unique_path .v2 (congrArg (fun z : Obj0 => z.2.2.1) hl)
              (congrArg (fun z : Obj0 => z.2.2.1) hr')
              (fun p hp => by cases p <;> first | exact absurd rfl hp | decide) ?_)
            ((pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.2.2) hl) (fun p =>
              by cases p <;> decide)).trans
              (pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.2.2) hr') (fun p =>
                by cases p <;> decide)).symm)))
      · rw [d_mkEnd0_10_1_0, lin10_sub, lin10_g1Deg1]
        simp only [Prod.fst_sub, pmod_sub_val, pmod_zero_val, q, Y11, y10]; ring
      · rw [d_mkEnd0_10_1_1, lin10_sub, lin10_g1Deg1]
        simp only [Prod.snd_sub, Prod.fst_sub, pmod_sub_val, pmod_zero_val, q, Y12, y10]; ring
      · rw [d_mkEnd0_10_1_2, lin10_sub, lin10_g1Deg1]
        change (0 : ℂ) = (y10 g1_1).2.2.1.val.val .v2 - (cSmulPMod (xv .be) (pGen .v2)).val.val .v2
        rw [cSmulPMod_val, pGen_v2]; dsimp only [xv, Y13]; ring
    · have hl := idem_of_map g1_2_idem (lin10 (endDiff0 (mkEnd0 q)))
      have hr' := idem_of_map g1_2_idem (lin10 (y - g1Deg1 xv))
      refine Prod.ext
        (pmod_eq_of_unique_path .ae (congrArg Prod.fst hl) (congrArg Prod.fst hr')
          (fun p hp => by cases p <;> first | exact absurd rfl hp | decide) ?_)
        (Prod.ext
          (pmod_eq_of_unique_path .ae (congrArg (fun z : Obj0 => z.2.1) hl)
            (congrArg (fun z : Obj0 => z.2.1) hr')
            (fun p hp => by cases p <;> first | exact absurd rfl hp | decide) ?_)
          (Prod.ext
            (pmod_eq_of_unique_path .a (congrArg (fun z : Obj0 => z.2.2.1) hl)
              (congrArg (fun z : Obj0 => z.2.2.1) hr')
              (fun p hp => by cases p <;> first | exact absurd rfl hp | decide) ?_)
            ((pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.2.2) hl) (fun p =>
              by cases p <;> decide)).trans
              (pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.2.2) hr') (fun p =>
                by cases p <;> decide)).symm)))
      · rw [d_mkEnd0_10_2_0, lin10_sub, lin10_g1Deg1]
        simp only [Prod.fst_sub, pmod_sub_val, pmod_zero_val, q, Y14, Y17, y10]; ring
      · rw [d_mkEnd0_10_2_1, lin10_sub, lin10_g1Deg1]
        simp only [Prod.snd_sub, Prod.fst_sub, pmod_sub_val, pmod_zero_val, q, Y15, y10]; ring
      · rw [d_mkEnd0_10_2_2, lin10_sub, lin10_g1Deg1]
        change q.c14 = (y10 g1_2).2.2.1.val.val .a - (cSmulPMod (xv .be) 0).val.val .a
        rw [cSmulPMod_val, pmod_zero_val]; dsimp only [q, Y16]; ring
    · have hl := idem_of_map g1_3_idem (lin10 (endDiff0 (mkEnd0 q)))
      have hr' := idem_of_map g1_3_idem (lin10 (y - g1Deg1 xv))
      refine Prod.ext
        (pmod_eq_of_unique_path .fe (congrArg Prod.fst hl) (congrArg Prod.fst hr')
          (fun p hp => by cases p <;> first | exact absurd rfl hp | decide) ?_)
        (Prod.ext
          (pmod_eq_of_unique_path .fe (congrArg (fun z : Obj0 => z.2.1) hl)
            (congrArg (fun z : Obj0 => z.2.1) hr')
            (fun p hp => by cases p <;> first | exact absurd rfl hp | decide) ?_)
          (Prod.ext
            (pmod_eq_of_unique_path .f (congrArg (fun z : Obj0 => z.2.2.1) hl)
              (congrArg (fun z : Obj0 => z.2.2.1) hr')
              (fun p hp => by cases p <;> first | exact absurd rfl hp | decide) ?_)
            ((pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.2.2) hl) (fun p =>
              by cases p <;> decide)).trans
              (pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.2.2) hr') (fun p =>
                by cases p <;> decide)).symm)))
      · rw [d_mkEnd0_10_3_0, lin10_sub, lin10_g1Deg1]
        simp only [Prod.fst_sub, pmod_sub_val, pmod_zero_val, q, Y17, y10]; ring
      · rw [d_mkEnd0_10_3_1, lin10_sub, lin10_g1Deg1]
        simp only [Prod.snd_sub, Prod.fst_sub, pmod_sub_val, pmod_zero_val, q, Y18, y10]; ring
      · rw [d_mkEnd0_10_3_2, lin10_sub, lin10_g1Deg1]
        change q.c16 = (y10 g1_3).2.2.1.val.val .f - (cSmulPMod (xv .be) 0).val.val .f
        rw [cSmulPMod_val, pmod_zero_val]; dsimp only [q, Y19]; ring
  · apply hom_obj2_ext
    · have hl := idem_of_map g2_0_idem (lin21 (endDiff0 (mkEnd0 q)))
      have hr' := idem_of_map g2_0_idem (lin21 (y - g1Deg1 xv))
      refine Prod.ext
        (pmod_eq_of_unique_path .b (congrArg Prod.fst hl) (congrArg Prod.fst hr')
          (fun p hp => by cases p <;> first | exact absurd rfl hp | decide) ?_)
        (Prod.ext
          ((pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.1) hl) (fun p =>
            by cases p <;> decide)).trans
            (pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.1) hr') (fun p =>
              by cases p <;> decide)).symm)
          (Prod.ext
            (pmod_eq_of_unique_path .b (congrArg (fun z : Obj1 => z.2.2.1) hl)
              (congrArg (fun z : Obj1 => z.2.2.1) hr')
              (fun p hp => by cases p <;> first | exact absurd rfl hp | decide) ?_)
            ((pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.2.2) hl) (fun p =>
              by cases p <;> decide)).trans
              (pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.2.2) hr') (fun p =>
                by cases p <;> decide)).symm)))
      · rw [d_mkEnd0_21_0_0, lin21_sub, lin21_g1Deg1, sub_zero]
        simp only [q, Y4, Y8, y21]; ring
      · rw [d_mkEnd0_21_0_2, lin21_sub, lin21_g1Deg1, sub_zero]
        simp only [q, Y5, Y10, y21]; ring
    · have hl := idem_of_map g2_1_idem (lin21 (endDiff0 (mkEnd0 q)))
      have hr' := idem_of_map g2_1_idem (lin21 (y - g1Deg1 xv))
      refine Prod.ext
        (pmod_eq_of_unique_path .b (congrArg Prod.fst hl) (congrArg Prod.fst hr')
          (fun p hp => by cases p <;> first | exact absurd rfl hp | decide) ?_)
        (Prod.ext
          ((pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.1) hl) (fun p =>
            by cases p <;> decide)).trans
            (pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.1) hr') (fun p =>
              by cases p <;> decide)).symm)
          (Prod.ext
            (pmod_eq_of_unique_path .b (congrArg (fun z : Obj1 => z.2.2.1) hl)
              (congrArg (fun z : Obj1 => z.2.2.1) hr')
              (fun p hp => by cases p <;> first | exact absurd rfl hp | decide) ?_)
            ((pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.2.2) hl) (fun p =>
              by cases p <;> decide)).trans
              (pmod_eq_zero_of_no_path (congrArg (fun z : Obj1 => z.2.2.2) hr') (fun p =>
                by cases p <;> decide)).symm)))
      · rw [d_mkEnd0_21_1_0, lin21_sub, lin21_g1Deg1, sub_zero]
        simp only [q, Y6, Y14, Y17, y21]; ring
      · rw [d_mkEnd0_21_1_2, lin21_sub, lin21_g1Deg1, sub_zero]
        simp only [q, Y7, Y16, y21]; ring
  · apply hom_obj3_ext
    · have hl := idem_of_map g3_0_idem (lin32 (endDiff0 (mkEnd0 q)))
      have hr' := idem_of_map g3_0_idem (lin32 (y - g1Deg1 xv))
      refine Prod.ext
        (pmod_eq_of_unique_path .c (congrArg Prod.fst hl) (congrArg Prod.fst hr')
          (fun p hp => by cases p <;> first | exact absurd rfl hp | decide) ?_)
        (pmod_eq_of_unique_path .c (congrArg Prod.snd hl) (congrArg Prod.snd hr')
          (fun p hp => by cases p <;> first | exact absurd rfl hp | decide) ?_)
      · rw [d_mkEnd0_32_0_0, lin32_sub, lin32_g1Deg1, sub_zero]
        simp only [q, Y0, Y4, Y8, y32]; ring
      · rw [d_mkEnd0_32_0_1, lin32_sub, lin32_g1Deg1, sub_zero]
        simp only [q, Y1, Y5, Y10, y32]; ring
    · have hl := idem_of_map g3_1_idem (lin32 (endDiff0 (mkEnd0 q)))
      have hr' := idem_of_map g3_1_idem (lin32 (y - g1Deg1 xv))
      refine Prod.ext
        (pmod_eq_of_unique_path .c (congrArg Prod.fst hl) (congrArg Prod.fst hr')
          (fun p hp => by cases p <;> first | exact absurd rfl hp | decide) ?_)
        (pmod_eq_of_unique_path .c (congrArg Prod.snd hl) (congrArg Prod.snd hr')
          (fun p hp => by cases p <;> first | exact absurd rfl hp | decide) ?_)
      · rw [d_mkEnd0_32_1_0, lin32_sub, lin32_g1Deg1, sub_zero]
        simp only [q, Y2, Y6, Y14, Y17, y32]; ring
      · rw [d_mkEnd0_32_1_1, lin32_sub, lin32_g1Deg1, sub_zero]
        simp only [q, Y3, Y7, Y16, y32]; ring

private lemma endDiff_3_surj (f : EndDeg pRes 3) :
    ∃ x : H8.V, IsCocycle H8 3 x ∧ g1Deg3 (hVal x) = f := by
  let cde := (lin30 f g3_0).2.2.2.val.val .v3
  let cga := (lin30 f g3_1).2.2.2.val.val .v3
  let xv : HVec := fun | .ga => cga | .de => cde | _ => 0
  refine ⟨mkH8 xv, ⟨fun b hb => by change xv b = 0; cases b <;> first | rfl | exact absurd rfl hb,
    rfl⟩,
    ?_⟩
  rw [hVal_mkH8]
  apply endDeg3_eq
  apply hom_obj3_ext
  · have hl := idem_of_map g3_0_idem (lin30 (g1Deg3 xv))
    have hr := idem_of_map g3_0_idem (lin30 f)
    refine Prod.ext
      ((pmod_eq_zero_of_no_path (congrArg Prod.fst hl) (fun q => by cases q <;> decide)).trans
        (pmod_eq_zero_of_no_path (congrArg Prod.fst hr) (fun q => by cases q <;> decide)).symm)
      (Prod.ext
        ((pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.1) hl) (fun q =>
          by cases q <;> decide)).trans
          (pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.1) hr) (fun q =>
            by cases q <;> decide)).symm)
        (Prod.ext
          ((pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.2.1) hl) (fun q =>
            by cases q <;> decide)).trans
            (pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.2.1) hr) (fun q =>
              by cases q <;> decide)).symm)
          (pmod_eq_of_unique_path .v3 (congrArg (fun z : Obj0 => z.2.2.2) hl)
            (congrArg (fun z : Obj0 => z.2.2.2) hr)
            (fun q hq => by cases q <;> first | exact absurd rfl hq | decide) ?_)))
    rw [lin30_g1Deg3]
    change (cSmulPMod (xv .ga) 0 + cSmulPMod (xv .de) (pGen .v3)).val.val .v3 = cde
    rw [pmod_add_val, cSmulPMod_val, cSmulPMod_val, pmod_zero_val, pGen_v3]; dsimp only [xv]; ring
  · have hl := idem_of_map g3_1_idem (lin30 (g1Deg3 xv))
    have hr := idem_of_map g3_1_idem (lin30 f)
    refine Prod.ext
      ((pmod_eq_zero_of_no_path (congrArg Prod.fst hl) (fun q => by cases q <;> decide)).trans
        (pmod_eq_zero_of_no_path (congrArg Prod.fst hr) (fun q => by cases q <;> decide)).symm)
      (Prod.ext
        ((pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.1) hl) (fun q =>
          by cases q <;> decide)).trans
          (pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.1) hr) (fun q =>
            by cases q <;> decide)).symm)
        (Prod.ext
          ((pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.2.1) hl) (fun q =>
            by cases q <;> decide)).trans
            (pmod_eq_zero_of_no_path (congrArg (fun z : Obj0 => z.2.2.1) hr) (fun q =>
              by cases q <;> decide)).symm)
          (pmod_eq_of_unique_path .v3 (congrArg (fun z : Obj0 => z.2.2.2) hl)
            (congrArg (fun z : Obj0 => z.2.2.2) hr)
            (fun q hq => by cases q <;> first | exact absurd rfl hq | decide) ?_)))
    rw [lin30_g1Deg3]
    change (cSmulPMod (xv .ga) (pGen .v3) + cSmulPMod (xv .de) 0).val.val .v3 = cga
    rw [pmod_add_val, cSmulPMod_val, cSmulPMod_val, pmod_zero_val, pGen_v3]; dsimp only [xv]; ring

private lemma endDiff_3_inj (x : H8.V) (hx : x ∈ H8.gr 3) (h0 : g1Deg3 (hVal x) = 0) : x = 0 := by
  have hx' : ∀ b : HBasis, hDeg b ≠ 3 → hVal x b = 0 := hx
  have hde : hVal x .de = 0 := by
    have h := congrArg (fun φ => (lin30 φ g3_0).2.2.2.val.val .v3) h0
    rw [lin30_g1Deg3, lin30_zero] at h
    simp only [pmod_add_val, cSmulPMod_val, g3_0, LinearMap.zero_apply, Prod.snd_zero,
      pmod_zero_val, pGen_v3] at h
    linear_combination h
  have hga : hVal x .ga = 0 := by
    have h := congrArg (fun φ => (lin30 φ g3_1).2.2.2.val.val .v3) h0
    rw [lin30_g1Deg3, lin30_zero] at h
    simp only [pmod_add_val, cSmulPMod_val, g3_1, LinearMap.zero_apply, Prod.snd_zero,
      pmod_zero_val, pGen_v3] at h
    linear_combination h
  have hx0 : hVal x = 0 := by
    funext b
    cases b
    · exact hx' .e0 (by decide)
    · exact hx' .e1 (by decide)
    · exact hx' .e2 (by decide)
    · exact hx' .e3 (by decide)
    · exact hx' .al (by decide)
    · exact hx' .be (by decide)
    · exact hga
    · exact hde
  rw [← mkH8_hVal x, hx0]; rfl

private lemma gMap_1_of_deg0 {x : H8.V} (hx : x ∈ H8.gr 0) :
    GMap 1 (fun _ => x) = endLof 0 (g1Deg0 (hVal x)) := by
  have hx' : ∀ b : HBasis, hDeg b ≠ 0 → hVal x b = 0 := hx
  change endLof 0 (g1Deg0 (hVal x)) + endLof 1 (g1Deg1 (hVal x)) + endLof 3 (g1Deg3 (hVal x)) = _
  have h1z : g1Deg1 (hVal x) = 0 := by
    dsimp [g1Deg1]; rw [hx' .be (by decide), zero_smul]
  have h3z : g1Deg3 (hVal x) = 0 := by
    dsimp [g1Deg3]; rw [hx' .ga (by decide), hx' .de (by decide), zero_smul, zero_smul, add_zero]
  rw [h1z, h3z, endLof_zero, endLof_zero, add_zero, add_zero]

private lemma gMap_1_of_deg1 {x : H8.V} (hx : x ∈ H8.gr 1) :
    GMap 1 (fun _ => x) = endLof 1 (g1Deg1 (hVal x)) := by
  have hx' : ∀ b : HBasis, hDeg b ≠ 1 → hVal x b = 0 := hx
  change endLof 0 (g1Deg0 (hVal x)) + endLof 1 (g1Deg1 (hVal x)) + endLof 3 (g1Deg3 (hVal x)) = _
  have h0z : g1Deg0 (hVal x) = 0 := by
    dsimp [g1Deg0]
    simp [hx' .e0 (by decide), hx' .e1 (by decide), hx' .e2 (by decide),
      hx' .e3 (by decide), hx' .al (by decide)]
  have h3z : g1Deg3 (hVal x) = 0 := by
    dsimp [g1Deg3]; rw [hx' .ga (by decide), hx' .de (by decide), zero_smul, zero_smul, add_zero]
  rw [h0z, h3z, endLof_zero, endLof_zero, zero_add, add_zero]

private lemma gMap_1_of_deg3 {x : H8.V} (hx : x ∈ H8.gr 3) :
    GMap 1 (fun _ => x) = endLof 3 (g1Deg3 (hVal x)) := by
  have hx' : ∀ b : HBasis, hDeg b ≠ 3 → hVal x b = 0 := hx
  change endLof 0 (g1Deg0 (hVal x)) + endLof 1 (g1Deg1 (hVal x)) + endLof 3 (g1Deg3 (hVal x)) = _
  have h0z : g1Deg0 (hVal x) = 0 := by
    dsimp [g1Deg0]
    simp [hx' .e0 (by decide), hx' .e1 (by decide), hx' .e2 (by decide),
      hx' .e3 (by decide), hx' .al (by decide)]
  have h1z : g1Deg1 (hVal x) = 0 := by
    dsimp [g1Deg1]; rw [hx' .be (by decide), zero_smul]
  rw [h0z, h1z, endLof_zero, endLof_zero, add_zero, zero_add]

lemma gMap_isQuasiIso : IsQuasiIso GMap := by
  constructor
  · intro d y hy
    rcases hy.1 with ⟨f, rfl⟩
    have hdf : endDiff ℂ d f = 0 := by
      have h : endB1 (endLof d f) = 0 := hy.2
      rw [endB1_endLof] at h
      exact endLof_injective (d + 1) (h.trans (endLof_zero (d + 1)).symm)
    by_cases hd_n3 : d = -3
    · subst hd_n3
      have hf0 := endDiff_neg3_eq_zero f hdf
      subst hf0
      refine ⟨0, ⟨(H8.gr (-3)).zero_mem, rfl⟩, ?_⟩
      have hg0 : GMap 1 (fun _ => (0 : H8.V)) = 0 := map_zero g1Linear
      change IsCoboundary (endDGAData ℂ pRes) (-3) (endLof (-3) 0 - GMap 1 (fun _ => 0))
      rw [hg0, endLof_zero, sub_zero]
      exact ⟨((endDGAData ℂ pRes).gr (-3)).zero_mem, 0,
        ((endDGAData ℂ pRes).gr (-3 - 1)).zero_mem, map_zero endB1⟩
    · by_cases hd_n2 : d = -2
      · subst hd_n2
        rcases endDiff_neg2_surj f with ⟨r, hr⟩
        refine ⟨0, ⟨(H8.gr (-2)).zero_mem, rfl⟩, ?_⟩
        have hg0 : GMap 1 (fun _ => (0 : H8.V)) = 0 := map_zero g1Linear
        change IsCoboundary (endDGAData ℂ pRes) (-2) (endLof (-2) f - GMap 1 (fun _ => 0))
        rw [hg0, sub_zero]
        refine ⟨endLof_mem_gr (-2) f, endLof (-3) r, endLof_mem_gr (-3) r, ?_⟩
        change endB1 (endLof (-3) r) = endLof (-2) f
        rw [endB1_endLof_neg3, hr]
      · by_cases hd_n1 : d = -1
        · subst hd_n1
          have hf0 := endDiff_neg1_eq_zero f hdf
          subst hf0
          refine ⟨0, ⟨(H8.gr (-1)).zero_mem, rfl⟩, ?_⟩
          have hg0 : GMap 1 (fun _ => (0 : H8.V)) = 0 := map_zero g1Linear
          change IsCoboundary (endDGAData ℂ pRes) (-1) (endLof (-1) 0 - GMap 1 (fun _ => 0))
          rw [hg0, endLof_zero, sub_zero]
          exact ⟨((endDGAData ℂ pRes).gr (-1)).zero_mem, 0,
            ((endDGAData ℂ pRes).gr (-1 - 1)).zero_mem, map_zero endB1⟩
        · by_cases hd_0 : d = 0
          · subst hd_0
            rcases endDiff_0_surj f hdf with ⟨x, hx, r, hr⟩
            refine ⟨x, hx, ?_⟩
            change IsCoboundary (endDGAData ℂ pRes) 0 (endLof 0 f - GMap 1 (fun _ => x))
            rw [gMap_1_of_deg0 hx.1, ← endLof_sub]
            refine ⟨endLof_mem_gr 0 _, endLof (-1) r, endLof_mem_gr (-1) r, ?_⟩
            change endB1 (endLof (-1) r) = endLof 0 (f - g1Deg0 (hVal x))
            rw [endB1_endLof_neg1, hr]
          · by_cases hd_1 : d = 1
            · subst hd_1
              rcases endDiff_1_surj f with ⟨x, hx, r, hr⟩
              refine ⟨x, hx, ?_⟩
              change IsCoboundary (endDGAData ℂ pRes) 1 (endLof 1 f - GMap 1 (fun _ => x))
              rw [gMap_1_of_deg1 hx.1, ← endLof_sub]
              refine ⟨endLof_mem_gr 1 _, endLof 0 r, endLof_mem_gr 0 r, ?_⟩
              change endB1 (endLof 0 r) = endLof 1 (f - g1Deg1 (hVal x))
              rw [endB1_endLof_0, hr]
            · by_cases hd_3 : d = 3
              · subst hd_3
                rcases endDiff_3_surj f with ⟨x, hx, hgx⟩
                refine ⟨x, hx, ?_⟩
                change IsCoboundary (endDGAData ℂ pRes) 3 (endLof 3 f - GMap 1 (fun _ => x))
                rw [gMap_1_of_deg3 hx.1, hgx, sub_self]
                exact ⟨((endDGAData ℂ pRes).gr 3).zero_mem, 0,
                  ((endDGAData ℂ pRes).gr (3 - 1)).zero_mem, map_zero endB1⟩
              · have hf0 : f = 0 :=
                  endDeg_eq_zero_of_other d ⟨hd_n3, hd_n2, hd_n1, hd_0, hd_1, hd_3⟩ f
                subst hf0
                refine ⟨0, ⟨(H8.gr d).zero_mem, rfl⟩, ?_⟩
                have hg0 : GMap 1 (fun _ => (0 : H8.V)) = 0 := map_zero g1Linear
                change IsCoboundary (endDGAData ℂ pRes) d (endLof d 0 - GMap 1 (fun _ => 0))
                rw [hg0, endLof_zero, sub_zero]
                exact ⟨((endDGAData ℂ pRes).gr d).zero_mem, 0,
                  ((endDGAData ℂ pRes).gr (d - 1)).zero_mem, map_zero endB1⟩
  · intro d x hx hcob
    rcases hcob with ⟨_, y, ⟨r, rfl⟩, hy⟩
    suffices hx0 : x = 0 by
      subst hx0
      exact ⟨(H8.gr d).zero_mem, 0, (H8.gr (d - 1)).zero_mem, rfl⟩
    by_cases hd0 : d = 0
    · subst hd0
      let r' : EndDeg pRes (-1) := r
      have hy' : endB1 (endLof (-1) r') = GMap 1 (fun _ => x) := hy
      rw [gMap_1_of_deg0 hx.1, endB1_endLof_neg1] at hy'
      exact endDiff_0_inj x hx.1 r' (endLof_injective 0 hy')
    · by_cases hd1 : d = 1
      · subst hd1
        let r' : EndDeg pRes 0 := r
        have hy' : endB1 (endLof 0 r') = GMap 1 (fun _ => x) := hy
        rw [gMap_1_of_deg1 hx.1, endB1_endLof_0] at hy'
        exact endDiff_1_inj x hx.1 r' (endLof_injective 1 hy')
      · by_cases hd3 : d = 3
        · subst hd3
          let r' : EndDeg pRes 2 := r
          have hy' : endB1 (endLof 2 r') = GMap 1 (fun _ => x) := hy
          have hr0 : r' = 0 := endDeg_eq_zero_of_other 2 (by decide) r'
          rw [hr0, endLof_zero, map_zero, gMap_1_of_deg3 hx.1] at hy'
          exact endDiff_3_inj x hx.1 (endLof_injective 3 (hy'.symm.trans (endLof_zero 3).symm))
        · have hx0 : hVal x = 0 := by
            funext b
            exact hx.1 b (by cases b <;> dsimp [hDeg] <;> omega)
          rw [← mkH8_hVal x, hx0]; rfl

end QuasiIsoProof

end OMA.P_mo_240061

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_240061.main) := by
  intro hmain
  have hformal : OMA.S_mo_240061.IsFormalAInf OMA.P_mo_240061.H8 :=
    hmain ℂ OMA.P_mo_240061.Alg13 OMA.P_mo_240061.M6 OMA.P_mo_240061.pRes OMA.P_mo_240061.H8
      OMA.P_mo_240061.h8_isAInfAlg OMA.P_mo_240061.h8_isMinimal OMA.P_mo_240061.h8_isStrictlyUnital
      ⟨OMA.P_mo_240061.GMap, OMA.P_mo_240061.gMap_isAInfHom, OMA.P_mo_240061.gMap_isQuasiIso⟩
      OMA.P_mo_240061.h8_vanishesOn012 OMA.P_mo_240061.h8_vanishesOnGe1
  exact OMA.P_mo_240061.h8_not_formal hformal
