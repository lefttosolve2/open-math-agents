import OMAStatements.S_mo_390015

open OMA.S_mo_390015

namespace OMA.P_mo_390015

def level (v : Fin 20) : ℕ :=
  (![0, 3, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] : Fin 20 → ℕ) v

def source (a : Fin 24) : Fin 20 :=
  ![0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 7, 0, 8, 9, 2, 3, 3, 4, 4, 4, 5, 5, 5, 5] a

def target (a : Fin 24) : Fin 20 :=
  ![2, 1, 3, 1, 4, 1, 5, 1, 6, 7, 1, 8, 9, 1, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] a

theorem level_strict : ∀ a : Fin 24, level (source a) < level (target a) := by
  decide

theorem level_bound : ∀ v : Fin 20, level v ≤ 3 := by
  decide

abbrev fixedQuiver : FiniteQuiver := ⟨20, 24, source, target⟩

theorem bound_of_follows {u v : Fin 20} {word : List (Fin 24)}
    (h : follows fixedQuiver u word v) : word.length + level u ≤ level v := by
  induction word generalizing u with
  | nil =>
    change u = v at h
    simp [h]
  | cons a rest ih =>
    change u = source a ∧ follows fixedQuiver (target a) rest v at h
    obtain ⟨rfl, hrest⟩ := h
    have htail := ih hrest
    have hstep := level_strict a
    simp only [List.length_cons]
    omega

theorem length_bound {u v : Fin 20} {word : List (Fin 24)}
    (h : follows fixedQuiver u word v) : word.length ≤ 3 := by
  have hpath := bound_of_follows h
  have hv := level_bound v
  omega

def tails (t : ℚ) (p : fixedQuiver.Arrow × fixedQuiver.Arrow) :
    List (ℚ × List fixedQuiver.Arrow) :=
  if p.1 = 0 then [(1, [8, 9, 10])]
  else if p.1 = 2 then [(1, [11, 12, 13])]
  else if p.1 = 4 then [(1, [8, 9, 10]), (1, [11, 12, 13])]
  else [(1, [8, 9, 10]), (t, [11, 12, 13])]

def fixedRelations (t : ℚ) : Relations fixedQuiver where
  pairs := {(0, 1), (2, 3), (4, 5), (6, 7)}
  composable := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> rfl
  tails := tails t
  valid := by
    intro p hp x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · change x ∈ [(1, [8, 9, 10])] at hx
      have hx' := List.mem_singleton.mp hx
      subst x
      exact ⟨Nat.le_refl 3, rfl, rfl, rfl, rfl⟩
    · change x ∈ [(1, [11, 12, 13])] at hx
      have hx' := List.mem_singleton.mp hx
      subst x
      exact ⟨by decide, rfl, rfl, rfl, rfl⟩
    · change x ∈ [(1, [8, 9, 10]), (1, [11, 12, 13])] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨by decide, rfl, rfl, rfl, rfl⟩
      · have hx' := List.mem_singleton.mp hx
        subst x
        exact ⟨Nat.le_refl 3, rfl, rfl, rfl, rfl⟩
    · change x ∈ [(1, [8, 9, 10]), (t, [11, 12, 13])] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨by decide, rfl, rfl, rfl, rfl⟩
      · have hx' := List.mem_singleton.mp hx
        subst x
        exact ⟨Nat.le_refl 3, rfl, rfl, rfl, rfl⟩

theorem fixed_admissible (t : ℚ) : admissible fixedQuiver (fixedRelations t) := by
  refine ⟨4, by decide, ?_⟩
  intro u v word h₄ hvalid
  have h₃ := length_bound hvalid
  exact False.elim ((Nat.not_lt_of_ge h₄) (Nat.lt_succ_of_le h₃))

def project (Q : FiniteQuiver) (R : Relations Q) :
    Q.Presentation →ₐ[ℚ] BoundAlgebra Q R :=
  RingQuot.mkAlgHom ℚ (Defining Q R)

def evalVertex (Q : FiniteQuiver) (v : Q.Vertex) : Q.Presentation →ₐ[ℚ] ℚ :=
  FreeAlgebra.lift ℚ (Sum.elim (fun u => if u = v then 1 else 0) (fun _ => 0))

@[simp] theorem evalVertex_vertex (Q : FiniteQuiver) (u v : Q.Vertex) :
    evalVertex Q v (vertex Q u) = if u = v then 1 else 0 := by
  simp [evalVertex, vertex]

@[simp] theorem evalVertex_arrow (Q : FiniteQuiver) (a : Q.Arrow) (v : Q.Vertex) :
    evalVertex Q v (arrow Q a) = 0 := by
  simp [evalVertex, arrow]

theorem evalVertex_relation (Q : FiniteQuiver) (R : Relations Q) (v : Q.Vertex)
    {x y : Q.Presentation} (h : Defining Q R x y) :
    evalVertex Q v x = evalVertex Q v y := by
  cases h with
  | unit =>
    simp [map_sum, Finset.sum_ite_eq']
  | idem i j =>
    by_cases hij : i = j
    · subst j
      by_cases hi : i = v <;> simp [hi]
    · by_cases hi : i = v
      · subst i
        simp [hij, Ne.symm hij]
      · simp [hi, hij]
  | left i a =>
    by_cases hi : i = Q.source a <;> simp [hi]
  | right a i =>
    by_cases hi : i = Q.target a <;> simp [hi]
  | relation p hp =>
    have hsum : ∀ l : List (ℚ × List Q.Arrow),
        (∀ z ∈ l, 3 ≤ z.2.length) →
        evalVertex Q v (l.map fun z => z.1 • pathWord Q z.2).sum = 0 := by
      intro l hl
      induction l with
      | nil => simp
      | cons h l ih =>
        have hn := hl h (List.mem_cons_self ..)
        have ht := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
        obtain ⟨c, w⟩ := h
        cases w with
        | nil => simp at hn
        | cons a tail => simp [pathWord, ht]
    simpa using (hsum (R.tails p) fun z hz => (R.valid p hp z hz).1).symm

def character (Q : FiniteQuiver) (R : Relations Q) (v : Q.Vertex) :
    BoundAlgebra Q R →ₐ[ℚ] ℚ :=
  RingQuot.liftAlgHom ℚ ⟨evalVertex Q v, by
    intro x y h
    exact evalVertex_relation Q R v h⟩

@[simp] theorem character_project (Q : FiniteQuiver) (R : Relations Q) (v : Q.Vertex)
    (x : Q.Presentation) : character Q R v (project Q R x) = evalVertex Q v x := by
  simp [character, project]

section Paths

variable (Q : FiniteQuiver) (R : Relations Q)

def e (v : Q.Vertex) : BoundAlgebra Q R := project Q R (vertex Q v)

def a (b : Q.Arrow) : BoundAlgebra Q R := project Q R (arrow Q b)

@[simp] theorem sum_e : ∑ v, e Q R v = 1 := by
  have h := RingQuot.mkAlgHom_rel ℚ (Defining.unit (Q := Q) (R := R))
  simpa [project, e, map_sum] using h

theorem mul_e_e (i j : Q.Vertex) :
    e Q R i * e Q R j = if i = j then e Q R i else 0 := by
  have h := RingQuot.mkAlgHom_rel ℚ (Defining.idem (Q := Q) (R := R) i j)
  by_cases hij : i = j <;> simpa [project, e, hij] using h

theorem mul_e_a (v : Q.Vertex) (b : Q.Arrow) :
    e Q R v * a Q R b = if v = Q.source b then a Q R b else 0 := by
  have h := RingQuot.mkAlgHom_rel ℚ (Defining.left (Q := Q) (R := R) v b)
  by_cases hv : v = Q.source b <;> simpa [project, e, a, hv] using h

theorem mul_a_e (b : Q.Arrow) (v : Q.Vertex) :
    a Q R b * e Q R v = if v = Q.target b then a Q R b else 0 := by
  have h := RingQuot.mkAlgHom_rel ℚ (Defining.right (Q := Q) (R := R) b v)
  by_cases hv : v = Q.target b <;> simpa [project, e, a, hv] using h

def path (u : Q.Vertex) (word : List Q.Arrow) : BoundAlgebra Q R :=
  e Q R u * project Q R (pathWord Q word)

@[simp] theorem path_nil (u : Q.Vertex) : path Q R u [] = e Q R u := by
  simp [path, pathWord]

theorem path_cons {u : Q.Vertex} (b : Q.Arrow) (tail : List Q.Arrow)
    (hu : u = Q.source b) :
    path Q R u (b :: tail) = a Q R b * path Q R (Q.target b) tail := by
  rw [path, pathWord, map_mul, ← a, ← mul_assoc, mul_e_a, if_pos hu]
  rw [path, ← mul_assoc, mul_a_e, if_pos rfl]

theorem path_left {u : Q.Vertex} {word : List Q.Arrow}
    (i : Q.Vertex) :
    e Q R i * path Q R u word = if i = u then path Q R u word else 0 := by
  rw [path, ← mul_assoc, mul_e_e]
  split <;> simp_all

theorem path_right {u v : Q.Vertex} {word : List Q.Arrow}
    (h : follows Q u word v) (i : Q.Vertex) :
    path Q R u word * e Q R i = if v = i then path Q R u word else 0 := by
  induction word generalizing u with
  | nil =>
    change u = v at h
    simpa [h, path_nil] using mul_e_e Q R v i
  | cons b tail ih =>
    obtain ⟨hu, ht⟩ := h
    rw [path_cons Q R b tail hu, mul_assoc, ih ht]
    split <;> simp

theorem follows_append {u v w : Q.Vertex} {xs ys : List Q.Arrow}
    (hxs : follows Q u xs v) (hys : follows Q v ys w) :
    follows Q u (xs ++ ys) w := by
  induction xs generalizing u with
  | nil =>
    change u = v at hxs
    simpa [hxs] using hys
  | cons b tail ih =>
    exact ⟨hxs.1, ih hxs.2⟩

theorem path_mul_path {u v i j : Q.Vertex} {xs ys : List Q.Arrow}
    (hxs : follows Q u xs v) (hys : follows Q i ys j) :
    path Q R u xs * path Q R i ys =
      if v = i then path Q R u (xs ++ ys) else 0 := by
  induction xs generalizing u with
  | nil =>
    change u = v at hxs
    subst v
    rw [path_nil, List.nil_append, path_left Q R u]
    split
    · rename_i eq
      subst i
      rfl
    · rfl
  | cons b tail ih =>
    have hu := hxs.1
    rw [path_cons Q R b tail hu, mul_assoc, ih hxs.2]
    rw [List.cons_append, path_cons Q R b _ hu]
    split <;> simp

def words (n : ℕ) : Set (BoundAlgebra Q R) :=
  {x | ∃ (u v : Q.Vertex) (w : List Q.Arrow), follows Q u w v ∧
    n ≤ w.length ∧ x = path Q R u w}

abbrev wordSpan (n : ℕ) : Submodule ℚ (BoundAlgebra Q R) :=
  Submodule.span ℚ (words Q R n)

theorem mul_mem_wordSpan {m n : ℕ} {x y : BoundAlgebra Q R}
    (hx : x ∈ wordSpan Q R m) (hy : y ∈ wordSpan Q R n) :
    x * y ∈ wordSpan Q R (m + n) := by
  apply Submodule.span_induction₂
    (p := fun x y _ _ => x * y ∈ wordSpan Q R (m + n)) _ _ _ _ _ _ _ hx hy
  · rintro x y ⟨u, v, xs, hxs, hm, rfl⟩ ⟨i, j, ys, hys, hn, rfl⟩
    rw [path_mul_path Q R hxs hys]
    split
    · rename_i h
      subst i
      apply Submodule.subset_span
      exact ⟨u, j, xs ++ ys, follows_append Q hxs hys, by simp; omega, rfl⟩
    · exact Submodule.zero_mem _
  · intro y _
    simpa only [zero_mul] using (wordSpan Q R (m + n)).zero_mem
  · intro x _
    simpa only [mul_zero] using (wordSpan Q R (m + n)).zero_mem
  · intro x y z _ _ _ h₁ h₂
    simpa only [add_mul] using (wordSpan Q R (m + n)).add_mem h₁ h₂
  · intro x y z _ _ _ h₁ h₂
    simpa only [mul_add] using (wordSpan Q R (m + n)).add_mem h₁ h₂
  · intro c x y _ _ h
    simpa only [smul_mul_assoc] using (wordSpan Q R (m + n)).smul_mem c h
  · intro c x y _ _ h
    simpa only [mul_smul_comm] using (wordSpan Q R (m + n)).smul_mem c h

theorem path_single (b : Q.Arrow) : path Q R (Q.source b) [b] = a Q R b := by
  rw [path_cons Q R b [] rfl, path_nil, mul_a_e, if_pos rfl]

theorem mem_wordSpan_zero (x : BoundAlgebra Q R) : x ∈ wordSpan Q R 0 := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective ℚ (Defining Q R) x
  change project Q R y ∈ wordSpan Q R 0
  induction y using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, ← sum_e Q R]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro i _
    apply Submodule.subset_span
    exact ⟨i, i, [], rfl, Nat.zero_le _, (path_nil Q R i).symm⟩
  | grade1 y =>
    cases y with
    | inl i =>
      apply Submodule.subset_span
      exact ⟨i, i, [], rfl, Nat.zero_le _, (path_nil Q R i).symm⟩
    | inr b =>
      apply Submodule.subset_span
      exact ⟨Q.source b, Q.target b, [b], ⟨rfl, rfl⟩, Nat.zero_le _, (path_single Q R b).symm⟩
  | mul x y hx hy =>
    rw [map_mul]
    exact mul_mem_wordSpan Q R (m := 0) (n := 0) hx hy
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

def stripDiagonal : BoundAlgebra Q R →ₗ[ℚ] BoundAlgebra Q R :=
  LinearMap.id - ∑ v, (character Q R v).toLinearMap.smulRight (e Q R v)

theorem stripDiagonal_apply (x : BoundAlgebra Q R) :
    stripDiagonal Q R x = x - ∑ v, character Q R v x • e Q R v := by
  simp [stripDiagonal, LinearMap.sum_apply]

theorem stripDiagonal_mem (x : BoundAlgebra Q R) :
    stripDiagonal Q R x ∈ wordSpan Q R 1 := by
  apply Submodule.span_induction
    (p := fun x _ => stripDiagonal Q R x ∈ wordSpan Q R 1)
    _ _ _ _ (mem_wordSpan_zero Q R x)
  · rintro x ⟨i, j, word, hpath, _, rfl⟩
    cases word with
    | nil =>
      rw [path_nil, stripDiagonal_apply]
      simp [e, Finset.sum_ite_eq]
    | cons b tail =>
      have hzero (v : Q.Vertex) : character Q R v (path Q R i (b :: tail)) = 0 := by
        simp [path, pathWord]
      simp only [stripDiagonal_apply, hzero, zero_smul, Finset.sum_const_zero, sub_zero]
      exact Submodule.subset_span ⟨i, j, b :: tail, hpath, by simp, rfl⟩
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

theorem nilpotent_of_zero_characters {n : ℕ} {x : BoundAlgebra Q R}
    (hn : wordSpan Q R n = ⊥) (hx : ∀ v, character Q R v x = 0) :
    IsNilpotent x := by
  have hx' : x ∈ wordSpan Q R 1 := by
    simpa [stripDiagonal_apply, hx] using stripDiagonal_mem Q R x
  have hp (k : ℕ) : x ^ k ∈ wordSpan Q R k := by
    induction k with
    | zero => simpa using mem_wordSpan_zero Q R 1
    | succ k ih =>
      rw [pow_succ]
      exact mul_mem_wordSpan Q R (m := k) (n := 1) ih hx'
  refine ⟨n, ?_⟩
  have hmem := hp n
  rw [hn] at hmem
  simpa using hmem

theorem characterize_hom (hne : ∀ b, Q.source b ≠ Q.target b)
    (χ : BoundAlgebra Q R →ₐ[ℚ] ℚ) :
    ∃ v, χ = character Q R v := by
  have hidem (v : Q.Vertex) : χ (e Q R v) = 0 ∨ χ (e Q R v) = 1 := by
    have hm : χ (e Q R v) * χ (e Q R v) = χ (e Q R v) := by
      rw [← map_mul, mul_e_e, if_pos rfl]
    have hz : χ (e Q R v) * (χ (e Q R v) - 1) = 0 := by
      rw [mul_sub, mul_one, hm, sub_self]
    exact (mul_eq_zero.mp hz).imp_right sub_eq_zero.mp
  have horth (u v : Q.Vertex) (h : u ≠ v) :
      χ (e Q R u) * χ (e Q R v) = 0 := by
    rw [← map_mul, mul_e_e, if_neg h, map_zero]
  have hex : ∃ v, χ (e Q R v) = 1 := by
    by_contra! h
    have hz (v) : χ (e Q R v) = 0 := (hidem v).resolve_right (h v)
    have hone : (∑ v, χ (e Q R v)) = 1 := by
      rw [← map_sum, sum_e, map_one]
    norm_num [hz] at hone
  obtain ⟨v, hv⟩ := hex
  have heval (u : Q.Vertex) : χ (e Q R u) = if u = v then 1 else 0 := by
    split
    · rename_i he
      simpa [he] using hv
    · rename_i hne
      simpa [hv] using horth u v hne
  have hazero (b : Q.Arrow) : χ (a Q R b) = 0 := by
    have hl : χ (e Q R (Q.source b)) * χ (a Q R b) = χ (a Q R b) := by
      rw [← map_mul, mul_e_a, if_pos rfl]
    have hr : χ (a Q R b) * χ (e Q R (Q.target b)) = χ (a Q R b) := by
      rw [← map_mul, mul_a_e, if_pos rfl]
    by_contra h
    have hs : χ (e Q R (Q.source b)) = 1 := by
      apply mul_right_cancel₀ h
      simpa using hl
    have ht : χ (e Q R (Q.target b)) = 1 := by
      apply mul_left_cancel₀ h
      simpa using hr
    simpa [hs, ht] using horth (Q.source b) (Q.target b) (hne b)
  refine ⟨v, ?_⟩
  have heq : χ.comp (project Q R) = (character Q R v).comp (project Q R) := by
    apply FreeAlgebra.hom_ext
    funext g
    change χ (project Q R (FreeAlgebra.ι ℚ g)) =
      character Q R v (project Q R (FreeAlgebra.ι ℚ g))
    cases g with
    | inl i =>
      change χ (e Q R i) = character Q R v (project Q R (vertex Q i))
      simpa using heval i
    | inr b =>
      change χ (a Q R b) = character Q R v (project Q R (arrow Q b))
      simpa using hazero b
  apply DFunLike.ext
  intro y
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective ℚ (Defining Q R) y
  exact DFunLike.congr_fun heq x

end Paths

abbrev MatrixIndex := Fin 20 ⊕ Unit
abbrev Model := Matrix MatrixIndex MatrixIndex ℚ

def label : MatrixIndex → Fin 20 := Sum.elim id (fun _ => 0)

def vertexMatrix (v : Fin 20) : Model :=
  Matrix.diagonal fun i => if v = label i then 1 else 0

def axial (b : Fin 24) : ℚ := if b = 2 ∨ b = 11 then 0 else 1

def extra (t : ℚ) (b : Fin 24) : ℚ :=
  if source b = 0 then
    if b = 2 ∨ b = 4 ∨ b = 11 then 1 else if b = 6 then t else 0
  else 0

def arrowMatrix (t : ℚ) (b : Fin 24) : Model :=
  Matrix.single (Sum.inl (source b)) (Sum.inl (target b)) (axial b) +
  Matrix.single (Sum.inr ()) (Sum.inl (target b)) (extra t b)

theorem vertexMatrix_sum : (∑ v, vertexMatrix v) = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [vertexMatrix, Matrix.sum_apply, Finset.sum_ite_eq']
  · simp [vertexMatrix, Matrix.sum_apply, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

theorem vertexMatrix_mul (u v : Fin 20) :
    vertexMatrix u * vertexMatrix v = if u = v then vertexMatrix u else 0 := by
  rw [vertexMatrix, vertexMatrix, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases huv : u = v
    · subst v
      by_cases h : u = label i <;> simp [h]
    · by_cases hu : u = label i
      · subst u
        simp [huv, Ne.symm huv]
      · simp [huv, hu]
  · by_cases huv : u = v <;>
      simp [huv, Matrix.diagonal_apply_ne _ hij]

theorem vertexMatrix_arrowMatrix (t : ℚ) (u : Fin 20) (b : Fin 24) :
    vertexMatrix u * arrowMatrix t b =
      if u = source b then arrowMatrix t b else 0 := by
  ext i j
  rw [vertexMatrix, Matrix.diagonal_mul]
  by_cases hx : source b = 0
  · by_cases hu : u = source b <;>
      cases i <;> simp_all [arrowMatrix, label, Matrix.single, extra] <;> split_ifs <;> simp_all
    exact fun h _ => (hu h.symm).elim
  · by_cases hu : u = source b <;>
      cases i <;> simp_all [arrowMatrix, label, Matrix.single, extra] <;> split_ifs <;> simp_all
    exact fun h _ => (hu h.symm).elim

theorem arrowMatrix_vertexMatrix (t : ℚ) (b : Fin 24) (v : Fin 20) :
    arrowMatrix t b * vertexMatrix v =
      if v = target b then arrowMatrix t b else 0 := by
  ext i j
  rw [vertexMatrix, Matrix.mul_diagonal]
  by_cases hv : v = target b <;> cases j <;>
    simp_all [arrowMatrix, label, Matrix.single] <;> split_ifs <;> simp_all

def evalModel (t : ℚ) : fixedQuiver.Presentation →ₐ[ℚ] Model :=
  FreeAlgebra.lift ℚ (Sum.elim vertexMatrix (arrowMatrix t))

@[simp] theorem evalModel_vertex (t : ℚ) (u : Fin 20) :
    evalModel t (vertex fixedQuiver u) = vertexMatrix u := by
  simp [evalModel, vertex]

@[simp] theorem evalModel_arrow (t : ℚ) (b : Fin 24) :
    evalModel t (arrow fixedQuiver b) = arrowMatrix t b := by
  simp [evalModel, arrow]

theorem matrixSingleMul (i j k l : MatrixIndex) (a b : ℚ) :
    (Matrix.single i j a : Model) * Matrix.single k l b =
      if j = k then Matrix.single i l (a * b) else 0 := by
  split
  · rename_i h
    subst k
    exact Matrix.single_mul_single_same (c := a) (i := i) (j := j) (k := l) (d := b)
  · rename_i h
    apply Matrix.single_mul_single_of_ne
    exact h

theorem evalModel_rel (t : ℚ)
    {x y : fixedQuiver.Presentation}
    (h : Defining fixedQuiver (fixedRelations t) x y) :
    evalModel t x = evalModel t y := by
  cases h with
  | unit => simpa only [map_sum, map_one, evalModel_vertex] using vertexMatrix_sum
  | idem u v =>
    by_cases h : u = v <;>
      simpa [h] using vertexMatrix_mul u v
  | left v b =>
    by_cases h : v = source b <;>
      simpa [h] using vertexMatrix_arrowMatrix t v b
  | right b v =>
    by_cases h : v = target b <;>
      simpa [h] using arrowMatrix_vertexMatrix t b v
  | relation p hp =>
    change p ∈ ({(0, 1), (2, 3), (4, 5), (6, 7)} :
      Finset (Fin 24 × Fin 24)) at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) [pathWord, fixedRelations, tails, arrowMatrix,
        axial, extra, add_mul, mul_add, matrixSingleMul, Matrix.single_zero,
        Matrix.smul_single, smul_eq_mul] <;> rfl

def model (t : ℚ) : BoundAlgebra fixedQuiver (fixedRelations t) →ₐ[ℚ] Model :=
  RingQuot.liftAlgHom ℚ ⟨evalModel t, by
    intro x y h
    exact evalModel_rel t h⟩

@[simp] theorem model_project (t : ℚ) (x : fixedQuiver.Presentation) :
    model t (project fixedQuiver (fixedRelations t) x) = evalModel t x := by
  simp [model, project]

abbrev Family (t : ℚ) := BoundAlgebra fixedQuiver (fixedRelations t)

theorem no_arrow_to_zero : ∀ b : Fin 24, target b ≠ 0 := by decide

theorem axial_of_source_ne_zero (b : Fin 24) (h : source b ≠ 0) : axial b = 1 := by
  have hp : ¬(b = 2 ∨ b = 11) := by
    rintro (rfl | rfl) <;> exact h rfl
  simp [axial, hp]

theorem model_path_positive (t : ℚ) (u v : Fin 20) (b : Fin 24) (w : List (Fin 24))
    (h : follows fixedQuiver u (b :: w) v) :
    model t (path fixedQuiver (fixedRelations t) u (b :: w)) =
      Matrix.single (Sum.inl u) (Sum.inl v) (axial b) +
      Matrix.single (Sum.inr ()) (Sum.inl v) (extra t b) := by
  induction w generalizing u b with
  | nil =>
    obtain ⟨rfl, rfl⟩ := h
    rw [path_single]
    simp [a, arrowMatrix]
  | cons c w ih =>
    obtain ⟨rfl, ht⟩ := h
    have he : source c = target b := ht.1.symm
    have hn : source c ≠ 0 := by rw [he]; exact no_arrow_to_zero b
    have hc : extra t c = 0 := by simp [extra, hn]
    rw [path_cons fixedQuiver (fixedRelations t) b _ rfl, map_mul, ih _ _ ht]
    simp [a, axial_of_source_ne_zero c hn, hc, arrowMatrix, add_mul]

def cornerMap (t : ℚ) (u v : Fin 20) : Family t →ₗ[ℚ] Family t where
  toFun x := e fixedQuiver (fixedRelations t) u * x * e fixedQuiver (fixedRelations t) v
  map_add' x y := by simp [mul_add, add_mul]
  map_smul' c x := by simp [mul_smul_comm, smul_mul_assoc]

def corner (t : ℚ) (u v : Fin 20) : Submodule ℚ (Family t) :=
  LinearMap.range (cornerMap t u v)

theorem cornerMap_path (t : ℚ) (u v i j : Fin 20) (w : List (Fin 24))
    (h : follows fixedQuiver i w j) :
    cornerMap t u v (path fixedQuiver (fixedRelations t) i w) =
      if u = i ∧ v = j then path fixedQuiver (fixedRelations t) i w else 0 := by
  change (e fixedQuiver (fixedRelations t) u *
    path fixedQuiver (fixedRelations t) i w) * e fixedQuiver (fixedRelations t) v = _
  rw [path_left]
  by_cases hu : u = i
  · rw [if_pos hu, path_right _ _ h]
    simp [hu, eq_comm]
  · simp [hu]

abbrev PathCode :=
  Fin 20 ⊕ Fin 24 ⊕ (Fin 24 × Fin 24) ⊕ (Fin 24 × Fin 24 × Fin 24)

def pathStart : PathCode → Fin 20
  | .inl i => i
  | .inr (.inl a) => source a
  | .inr (.inr (.inl (a, _))) => source a
  | .inr (.inr (.inr (a, _, _))) => source a

def pathFinish : PathCode → Fin 20
  | .inl i => i
  | .inr (.inl a) => target a
  | .inr (.inr (.inl (_, b))) => target b
  | .inr (.inr (.inr (_, _, c))) => target c

def letters : PathCode → List (Fin 24)
  | .inl _ => []
  | .inr (.inl a) => [a]
  | .inr (.inr (.inl (a, b))) => [a, b]
  | .inr (.inr (.inr (a, b, c))) => [a, b, c]

def normalCode : PathCode → Bool
  | .inl _ | .inr (.inl _) => true
  | .inr (.inr (.inl (a, b))) =>
    decide (target a = source b ∧ (a, b) ∉ (fixedRelations 0).pairs)
  | .inr (.inr (.inr (a, b, c))) => decide (target a = source b ∧ target b = source c)

abbrev NormalPath := {p : PathCode // normalCode p = true}

def vector (t : ℚ) (p : NormalPath) : Family t :=
  path fixedQuiver (fixedRelations t) (pathStart p.1) (letters p.1)

theorem normal_valid (p : NormalPath) :
    follows fixedQuiver (pathStart p.1) (letters p.1) (pathFinish p.1) := by
  obtain ⟨i | a | ⟨a,b⟩ | ⟨a,b,c⟩, hp⟩ := p
  · rfl
  · exact ⟨rfl, rfl⟩
  · change decide (target a = source b ∧ (a, b) ∉ (fixedRelations 0).pairs) = true at hp
    have h := of_decide_eq_true hp
    exact ⟨rfl, h.1, rfl⟩
  · change decide (target a = source b ∧ target b = source c) = true at hp
    have h := of_decide_eq_true hp
    exact ⟨rfl, h.1, h.2, rfl⟩

def normalSpan (t : ℚ) : Submodule ℚ (Family t) :=
  Submodule.span ℚ (Set.range (vector t))

theorem path_eq_project_cons (Q : FiniteQuiver) (R : Relations Q)
    (b : Q.Arrow) (w : List Q.Arrow) :
    path Q R (Q.source b) (b :: w) = project Q R (pathWord Q (b :: w)) := by
  rw [path, pathWord, map_mul, ← a, ← mul_assoc, mul_e_a, if_pos rfl]

theorem triple_normal (t : ℚ) (u v : Fin 20) (a b c : Fin 24)
    (h : follows fixedQuiver u [a, b, c] v) :
    path fixedQuiver (fixedRelations t) u [a, b, c] ∈ normalSpan t := by
  obtain ⟨rfl, hab, hbc, rfl⟩ := h
  apply Submodule.subset_span
  refine ⟨⟨.inr (.inr (.inr (a, b, c))), ?_⟩, rfl⟩
  exact decide_eq_true ⟨hab, hbc⟩

theorem tail_normal (t : ℚ) (u v : Fin 20) (w : List (Fin 24))
    (h : follows fixedQuiver u w v) (hlen : 3 ≤ w.length) :
    project fixedQuiver (fixedRelations t) (pathWord fixedQuiver w) ∈ normalSpan t := by
  have hn := length_bound h
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  all_goals try simp at hlen
  · have hu : u = source a := h.1
    subst u
    rw [← path_eq_project_cons]
    exact triple_normal t _ _ a b c h
  · simp at hn; omega

theorem path_normal (t : ℚ) (u v : Fin 20) (w : List (Fin 24))
    (h : follows fixedQuiver u w v) :
    path fixedQuiver (fixedRelations t) u w ∈ normalSpan t := by
  have hn := length_bound h
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  · exact Submodule.subset_span ⟨⟨.inl u, rfl⟩, rfl⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact Submodule.subset_span ⟨⟨.inr (.inl a), rfl⟩, rfl⟩
  · obtain ⟨rfl, hab, rfl⟩ := h
    by_cases hp : (a, b) ∈ (fixedRelations t).pairs
    · rw [path_eq_project_cons]
      have heq := RingQuot.mkAlgHom_rel ℚ (Defining.relation (Q := fixedQuiver)
        (R := fixedRelations t) (a, b) hp)
      have heq' : project fixedQuiver (fixedRelations t) (pathWord fixedQuiver [a,b]) =
        project fixedQuiver (fixedRelations t)
          (((fixedRelations t).tails (a,b)).map fun z => z.1 • pathWord fixedQuiver z.2).sum := by
        simpa only [project, pathWord, mul_one] using heq
      rw [heq']
      have hsum (l : List (ℚ × List (Fin 24)))
          (hl : ∀ z ∈ l, 3 ≤ z.2.length ∧ follows fixedQuiver (source a) z.2 (target b)) :
          project fixedQuiver (fixedRelations t)
            (l.map fun z => z.1 • pathWord fixedQuiver z.2).sum ∈ normalSpan t := by
        induction l with
        | nil => simp
        | cons z rest ih =>
          obtain ⟨hlen, hpath⟩ := hl z (List.mem_cons_self ..)
          rw [List.map_cons, List.sum_cons, map_add, map_smul]
          apply Submodule.add_mem
          · exact Submodule.smul_mem _ _ (tail_normal t _ _ _ hpath hlen)
          · exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      exact hsum _ ((fixedRelations t).valid (a,b) hp)
    · apply Submodule.subset_span
      exact ⟨⟨.inr (.inr (.inl (a,b))), decide_eq_true ⟨hab, hp⟩⟩, rfl⟩
  · exact triple_normal t _ _ a b c h
  · simp at hn; omega

theorem normalSpan_eq_top (t : ℚ) : normalSpan t = ⊤ := by
  apply top_unique
  intro x _
  apply (Submodule.span_le.mpr ?_) (mem_wordSpan_zero fixedQuiver (fixedRelations t) x)
  rintro z ⟨u, v, w, h, _, rfl⟩
  exact path_normal t u v w h

def normalMatrix (t : ℚ) (p : PathCode) : Model :=
  match letters p with
  | [] => vertexMatrix (pathStart p)
  | b :: _ => Matrix.single (Sum.inl (pathStart p)) (Sum.inl (pathFinish p)) (axial b) +
    Matrix.single (Sum.inr ()) (Sum.inl (pathFinish p)) (extra t b)

def tangentMatrix (p : PathCode) : Model :=
  match letters p with
  | [] => 0
  | b :: _ => if b = 6 then Matrix.single (Sum.inr ()) (Sum.inl (pathFinish p)) 1 else 0

theorem model_vector (t : ℚ) (p : NormalPath) :
    model t (vector t p) = normalMatrix t p.1 := by
  have hp := normal_valid p
  cases hw : letters p.1 with
  | nil =>
    rw [vector, hw, path_nil fixedQuiver (fixedRelations t), e, model_project, evalModel_vertex]
    simp [normalMatrix, hw]
  | cons b tail =>
    simp only [hw] at hp
    simpa [vector, normalMatrix, hw] using model_path_positive t _ _ b tail hp

theorem normalMatrix_linear (t : ℚ) (p : PathCode) :
    normalMatrix t p = normalMatrix 0 p + t • tangentMatrix p := by
  unfold normalMatrix tangentMatrix
  cases hw : letters p with
  | nil => simp
  | cons b tail =>
    by_cases h : b = 6
    · subst b
      simp (disch := decide) [extra, Matrix.smul_single, smul_eq_mul, show source 6 = 0 from rfl]
    · simp [h, extra]

def pivotRow (p : PathCode) : MatrixIndex :=
  match letters p with
  | [] => .inl (pathStart p)
  | b :: _ => if b = 2 ∨ b = 11 then .inr () else .inl (pathStart p)

def pivotColumn (p : PathCode) : MatrixIndex := .inl (pathFinish p)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem pivot_data :
    ∀ p q : NormalPath,
      normalMatrix 0 p.1 (pivotRow q.1) (pivotColumn q.1) = (if p = q then 1 else 0) ∧
      tangentMatrix p.1 (pivotRow q.1) (pivotColumn q.1) = 0 := by
  decide +kernel

theorem model_pivot (t : ℚ) (p q : NormalPath) :
    model t (vector t p) (pivotRow q.1) (pivotColumn q.1) = if p = q then 1 else 0 := by
  rw [model_vector, normalMatrix_linear]
  change normalMatrix 0 p.1 (pivotRow q.1) (pivotColumn q.1) +
    t * tangentMatrix p.1 (pivotRow q.1) (pivotColumn q.1) = _
  rw [(pivot_data p q).1, (pivot_data p q).2, mul_zero, add_zero]

theorem vector_indep (t : ℚ) : LinearIndependent ℚ (vector t) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc q
  have h := congrArg (fun x => model t x (pivotRow q.1) (pivotColumn q.1)) hc
  simpa [map_sum, map_smul, Matrix.sum_apply, model_pivot, Finset.sum_ite_eq'] using h

noncomputable def familyBasis (t : ℚ) : Module.Basis NormalPath ℚ (Family t) :=
  Module.Basis.mk (vector_indep t) (normalSpan_eq_top t).ge

abbrev CornerIndex (u v : Fin 20) :=
  {p : NormalPath // pathStart p.1 = u ∧ pathFinish p.1 = v}

def cornerCount (u v : Fin 20) : ℕ := Fintype.card (CornerIndex u v)

theorem corner_eq_span (t : ℚ) (u v : Fin 20) :
    corner t u v = Submodule.span ℚ (Set.range fun p : CornerIndex u v => vector t p.1) := by
  let S := Submodule.span ℚ (Set.range fun p : CornerIndex u v => vector t p.1)
  apply le_antisymm
  · intro x hx
    obtain ⟨y, rfl⟩ := hx
    have hy : y ∈ normalSpan t := by rw [normalSpan_eq_top]; trivial
    apply Submodule.span_induction (p := fun y _ => cornerMap t u v y ∈ S) _ _ _ _ hy
    · rintro _ ⟨p, rfl⟩
      rw [vector, cornerMap_path t u v _ _ _ (normal_valid p)]
      split
      · rename_i h
        exact Submodule.subset_span ⟨⟨p, h.1.symm, h.2.symm⟩, rfl⟩
      · exact Submodule.zero_mem _
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [map_add]
      exact S.add_mem hx hy
    · intro c x _ hx
      rw [map_smul]
      exact S.smul_mem c hx
  · apply Submodule.span_le.mpr
    rintro _ ⟨p, rfl⟩
    refine ⟨vector t p.1, ?_⟩
    rw [vector, cornerMap_path t u v _ _ _ (normal_valid p.1)]
    simp [p.2.1, p.2.2, vector]

theorem corner_dimension (t : ℚ) (u v : Fin 20) :
    Module.finrank ℚ (corner t u v) = cornerCount u v := by
  rw [corner_eq_span]
  apply finrank_span_eq_card
  exact (vector_indep t).comp Subtype.val Subtype.val_injective

theorem corner_map_equiv (s t : ℚ) (σ : Equiv.Perm (Fin 20)) (F : Family s ≃ₐ[ℚ] Family t)
    (h : ∀ v, F (e fixedQuiver (fixedRelations s) v) = e fixedQuiver (fixedRelations t) (σ v))
    (u v : Fin 20) :
    (corner s u v).map F.toLinearMap = corner t (σ u) (σ v) := by
  have hmap x : F (cornerMap s u v x) = cornerMap t (σ u) (σ v) (F x) := by
    change F (e _ _ u * x * e _ _ v) = e _ _ (σ u) * F x * e _ _ (σ v)
    simp [h]
  ext x
  constructor
  · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
    exact ⟨F z, (hmap z).symm⟩
  · rintro ⟨z, rfl⟩
    refine ⟨cornerMap s u v (F.symm z), ⟨_, rfl⟩, ?_⟩
    change F (cornerMap s u v (F.symm z)) = _
    rw [hmap, F.apply_symm_apply]

def counts (u v : Fin 20) : ℕ :=
  (![
    ![1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1],
    ![0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]] : Fin 20 → Fin 20 → ℕ) u v

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem cornerCount_eq : ∀ u v : Fin 20, cornerCount u v = counts u v := by
  decide +kernel

def rowSize (i : Fin 20) : ℕ := ∑ j, counts i j

def mark (i : Fin 20) : ℕ := ∑ j, if j ≠ 1 ∧ rowSize j = 1 then counts i j else 0

theorem counts_two : ∀ u v : Fin 20, counts u v = 2 ↔ u = 0 ∧ v = 1 := by
  decide +kernel

theorem mark_unique :
    ∀ u v : Fin 20, 2 ≤ u.val → u.val ≤ 5 →
    counts u 1 = counts v 1 → mark u = mark v → u = v := by
  decide +kernel

theorem fixes_marked (σ : Equiv.Perm (Fin 20))
    (h : ∀ u v, counts (σ u) (σ v) = counts u v) :
    σ 0 = 0 ∧ σ 1 = 1 ∧ ∀ i : Fin 20, 2 ≤ i.val → i.val ≤ 5 → σ i = i := by
  have hpair := (counts_two (σ 0) (σ 1)).mp ((h 0 1).trans (by decide))
  refine ⟨hpair.1, hpair.2, fun i hi h'i => ?_⟩
  have hr (a : Fin 20) : rowSize (σ a) = rowSize a := by
    unfold rowSize
    exact (Fintype.sum_equiv σ _ _ (fun j => (h a j).symm)).symm
  have hm (a : Fin 20) : mark (σ a) = mark a := by
    unfold mark
    symm
    apply Fintype.sum_equiv σ
    intro j
    have hne : σ j ≠ 1 ↔ j ≠ 1 := by
      constructor
      · intro hj he
        exact hj (he ▸ hpair.2)
      · intro hj he
        exact hj (σ.injective (he.trans hpair.2.symm))
    simp [hne, hr, h]
  apply (mark_unique i (σ i) hi h'i ?_ (hm i).symm).symm
  simpa [hpair.2] using (h i 1).symm

def middle (i : Fin 4) : Fin 20 := ![2, 3, 4, 5] i
def incoming (i : Fin 4) : Fin 24 := ![0, 2, 4, 6] i
def outgoing (i : Fin 4) : Fin 24 := ![1, 3, 5, 7] i

def arrowCode (b : Fin 24) : NormalPath := ⟨.inr (.inl b), rfl⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem marked_path_data :
    ∀ (i : Fin 4) (p : NormalPath),
      ((pathStart p.1 = 0 ∧ pathFinish p.1 = middle i) ↔ p = arrowCode (incoming i)) ∧
      ((pathStart p.1 = middle i ∧ pathFinish p.1 = 1) ↔ p = arrowCode (outgoing i)) := by
  have h : ∀ (i : Fin 4) (p : NormalPath),
      (decide (pathStart p.1 = 0 ∧ pathFinish p.1 = middle i) =
        decide (p.1 = (arrowCode (incoming i)).1)) ∧
      (decide (pathStart p.1 = middle i ∧ pathFinish p.1 = 1) =
        decide (p.1 = (arrowCode (outgoing i)).1)) := by
    decide +kernel
  intro i p
  constructor
  · have h' := decide_eq_decide.mp ((h i p).1)
    exact h'.trans ⟨Subtype.ext, congrArg Subtype.val⟩
  · have h' := decide_eq_decide.mp ((h i p).2)
    exact h'.trans ⟨Subtype.ext, congrArg Subtype.val⟩

theorem vector_arrowCode (t : ℚ) (b : Fin 24) :
    vector t (arrowCode b) = a fixedQuiver (fixedRelations t) b :=
  path_single fixedQuiver (fixedRelations t) b

theorem marked_corner (t : ℚ) (i : Fin 4) :
    corner t 0 (middle i) = ℚ ∙ a fixedQuiver (fixedRelations t) (incoming i) ∧
    corner t (middle i) 1 = ℚ ∙ a fixedQuiver (fixedRelations t) (outgoing i) := by
  constructor
  · rw [corner_eq_span]
    congr 1
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      have hp := ((marked_path_data i p.1).1).mp p.2
      simp [hp, vector_arrowCode]
    · rintro rfl
      refine ⟨⟨arrowCode (incoming i), ((marked_path_data i _).1).mpr rfl⟩, ?_⟩
      exact vector_arrowCode t (incoming i)
  · rw [corner_eq_span]
    congr 1
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      have hp := ((marked_path_data i p.1).2).mp p.2
      simp [hp, vector_arrowCode]
    · rintro rfl
      refine ⟨⟨arrowCode (outgoing i), ((marked_path_data i _).2).mpr rfl⟩, ?_⟩
      exact vector_arrowCode t (outgoing i)

def pLong (t : ℚ) : Family t := path fixedQuiver (fixedRelations t) 0 [8, 9, 10]
def qLong (t : ℚ) : Family t := path fixedQuiver (fixedRelations t) 0 [11, 12, 13]

def shortProduct (t : ℚ) (i : Fin 4) : Family t :=
  a fixedQuiver (fixedRelations t) (incoming i) *
  a fixedQuiver (fixedRelations t) (outgoing i)

theorem short_relations (t : ℚ) :
    shortProduct t 0 = pLong t ∧
    shortProduct t 1 = qLong t ∧
    shortProduct t 2 = pLong t + qLong t ∧
    shortProduct t 3 = pLong t + t • qLong t := by
  unfold shortProduct pLong qLong
  have rel (i j : Fin 24) (h : (i,j) ∈ (fixedRelations t).pairs) :
      project fixedQuiver (fixedRelations t) (arrow fixedQuiver i * arrow fixedQuiver j) =
      project fixedQuiver (fixedRelations t)
        ((tails t (i,j)).map fun z => z.1 • pathWord fixedQuiver z.2).sum :=
    RingQuot.mkAlgHom_rel ℚ (Defining.relation (Q := fixedQuiver)
      (R := fixedRelations t) (i,j) h)
  have h₀ := rel 0 1 (by change (0,1) ∈ (fixedRelations 0).pairs; decide)
  have h₁ := rel 2 3 (by change (2,3) ∈ (fixedRelations 0).pairs; decide)
  have h₂ := rel 4 5 (by change (4,5) ∈ (fixedRelations 0).pairs; decide)
  have h₃ := rel 6 7 (by change (6,7) ∈ (fixedRelations 0).pairs; decide)
  have hp : path fixedQuiver (fixedRelations t) 0 [8,9,10] =
      project fixedQuiver (fixedRelations t) (pathWord fixedQuiver [8,9,10]) :=
    path_eq_project_cons _ _ 8 _
  have hq : path fixedQuiver (fixedRelations t) 0 [11,12,13] =
      project fixedQuiver (fixedRelations t) (pathWord fixedQuiver [11,12,13]) :=
    path_eq_project_cons _ _ 11 _
  rw [hp, hq]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp (disch := decide) [tails] at h₀ h₁ h₂ h₃
    simp only [incoming, outgoing, a]
    first | exact h₀ | exact h₁ | exact h₂ | exact h₃

theorem intertwining_unit {A ι : Type*} [Ring A] [Fintype ι] [DecidableEq ι] (e f : ι → A)
    (he : ∀ i j, e i * e j = if i = j then e i else 0)
    (hf : ∀ i j, f i * f j = if i = j then f i else 0)
    (hnil : IsNilpotent (1 - ∑ i, e i * f i)) :
    ∃ u : Aˣ, ∀ i, (u : A) * f i = e i * (u : A) := by
  classical
  have hu : IsUnit (∑ i, e i * f i) := by
    simpa only [sub_sub_cancel] using hnil.isUnit_one_sub
  obtain ⟨u, hu⟩ := hu
  refine ⟨u, fun i => ?_⟩
  rw [hu, Finset.sum_mul, Finset.mul_sum]
  have hleft : (∑ j, (e j * f j) * f i) = e i * f i := by
    rw [Finset.sum_eq_single i]
    · rw [mul_assoc, hf, if_pos rfl]
    · intro j _ h
      rw [mul_assoc, hf, if_neg h, mul_zero]
    · simp
  have hright : (∑ j, e i * (e j * f j)) = e i * f i := by
    rw [Finset.sum_eq_single i]
    · rw [← mul_assoc, he, if_pos rfl]
    · intro j _ h
      rw [← mul_assoc, he, if_neg (Ne.symm h), zero_mul]
    · simp
  exact hleft.trans hright.symm

def conjugation {A : Type*} [Ring A] [Algebra ℚ A] (u : Aˣ) :
    A ≃ₐ[ℚ] A where
  toFun x := (u : A) * x * ↑u⁻¹
  invFun x := (↑u⁻¹ : A) * x * ↑u
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  map_mul' x y := by simp [mul_assoc]
  map_add' x y := by simp [mul_add, add_mul]
  commutes' r := by rw [← Algebra.commutes r (u : A), mul_assoc]; simp

theorem aligned_equiv (Q : FiniteQuiver) (R S : Relations Q)
    (hne : ∀ b, Q.source b ≠ Q.target b)
    (hn : wordSpan Q S 4 = ⊥)
    (F : BoundAlgebra Q R ≃ₐ[ℚ] BoundAlgebra Q S) :
    ∃ (σ : Equiv.Perm Q.Vertex) (G : BoundAlgebra Q R ≃ₐ[ℚ] BoundAlgebra Q S),
      ∀ v, G (e Q R v) = e Q S (σ v) := by
  classical
  have hchar (i) := characterize_hom Q S hne ((character Q R i).comp F.symm.toAlgHom)
  choose σ hσ using hchar
  have hm (i) (x : BoundAlgebra Q R) : character Q S (σ i) (F x) = character Q R i x := by
    simpa using (DFunLike.congr_fun (hσ i) (F x)).symm
  have hσinj : Function.Injective σ := by
    intro i j hij
    by_contra hne'
    have hie := hm i (e Q R i)
    have hje := hm j (e Q R i)
    rw [hij] at hie
    simp [e, hne'] at hie hje
    exact zero_ne_one (hje.symm.trans hie)
  let P := Equiv.ofBijective σ ⟨hσinj, Finite.surjective_of_injective hσinj⟩
  have hh (v : Q.Vertex) :
      character Q S v (1 - ∑ i, e Q S (σ i) * F (e Q R i)) = 0 := by
    obtain ⟨j, rfl⟩ := P.surjective v
    change character Q S (σ j) _ = 0
    rw [map_sub, map_one, map_sum]
    have he (i : Q.Vertex) :
        character Q S (σ j) (e Q S (σ i) * F (e Q R i)) =
          if i = j then 1 else 0 := by
      rw [map_mul, hm j]
      by_cases h : i = j
      · subst i
        simp [e]
      · simp [e, h]
    simp [he, Finset.sum_ite_eq']
  have he₀ (i j : Q.Vertex) :
      e Q S (σ i) * e Q S (σ j) = if i = j then e Q S (σ i) else 0 := by
    rw [mul_e_e]
    simp [hσinj.eq_iff]
  have hf₀ (i j : Q.Vertex) :
      F (e Q R i) * F (e Q R j) = if i = j then F (e Q R i) else 0 := by
    rw [← map_mul, mul_e_e]
    split <;> simp
  obtain ⟨u, hu⟩ := intertwining_unit (e Q S ∘ σ) (F ∘ e Q R)
    he₀ hf₀ (nilpotent_of_zero_characters Q S hn hh)
  refine ⟨P, F.trans (conjugation u), ?_⟩
  intro i
  change (u : BoundAlgebra Q S) * F (e Q R i) * ↑u⁻¹ = e Q S (σ i)
  have hi := hu i
  dsimp only [Function.comp_apply] at hi
  rw [hi]
  simp [mul_assoc]

theorem fixed_wordSpan_four (t : ℚ) :
    wordSpan fixedQuiver (fixedRelations t) 4 = ⊥ := by
  apply le_antisymm _ bot_le
  apply Submodule.span_le.mpr
  rintro x ⟨u, v, w, h, h₄, -⟩
  have h₃ := length_bound h
  exact False.elim ((Nat.not_lt_of_ge h₄) (Nat.lt_succ_of_le h₃))

def longCoordinates (t : ℚ) : Family t →ₗ[ℚ] ℚ × ℚ where
  toFun x := (model t x (.inl 0) (.inl 1), model t x (.inr ()) (.inl 1))
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

@[simp] theorem coordinates_pLong (t : ℚ) : longCoordinates t (pLong t) = (1, 0) := by
  have h : follows fixedQuiver 0 [8, 9, 10] 1 := ⟨rfl, rfl, rfl, rfl⟩
  unfold longCoordinates pLong
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [model_path_positive t 0 1 8 [9,10] h]
  simp (disch := decide) [Matrix.single, axial, extra]

@[simp] theorem coordinates_qLong (t : ℚ) : longCoordinates t (qLong t) = (0, 1) := by
  have h : follows fixedQuiver 0 [11, 12, 13] 1 := ⟨rfl, rfl, rfl, rfl⟩
  unfold longCoordinates qLong
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [model_path_positive t 0 1 11 [12,13] h]
  simp (disch := decide) [Matrix.single, axial, extra, show source 11 = 0 from rfl]

theorem family_rigid {s t : ℚ} (F : Family s ≃ₐ[ℚ] Family t) : s = t := by
  have hne (b : Fin 24) : source b ≠ target b :=
    fun h => (Nat.ne_of_lt (level_strict b)) (congrArg level h)
  obtain ⟨σ, G, hG⟩ := aligned_equiv fixedQuiver (fixedRelations s) (fixedRelations t)
    hne (fixed_wordSpan_four t) F
  have hcount (u v : Fin 20) : counts (σ u) (σ v) = counts u v := by
    rw [← cornerCount_eq (σ u) (σ v), ← cornerCount_eq u v,
      ← corner_dimension t, ← corner_dimension s, ← corner_map_equiv s t σ G hG]
    exact LinearEquiv.finrank_map_eq G.toLinearEquiv _
  obtain ⟨hzero, hone, hmid⟩ := fixes_marked σ hcount
  have hmidd (i : Fin 4) : σ (middle i) = middle i := by
    have h : ∀ i : Fin 4, 2 ≤ (middle i).val ∧ (middle i).val ≤ 5 := by decide
    exact hmid _ (h i).1 (h i).2
  have hscale (i : Fin 4) :
      ∃ c : ℚ, G (shortProduct s i) = c • shortProduct t i := by
    let l (t : ℚ) := a fixedQuiver (fixedRelations t) (incoming i)
    let r (t : ℚ) := a fixedQuiver (fixedRelations t) (outgoing i)
    have hl : l s ∈ corner s 0 (middle i) := by
      rw [(marked_corner s i).1]
      exact Submodule.subset_span (Set.mem_singleton _)
    have hr : r s ∈ corner s (middle i) 1 := by
      rw [(marked_corner s i).2]
      exact Submodule.subset_span (Set.mem_singleton _)
    have hl' : G (l s) ∈ corner t 0 (middle i) := by
      rw [← hmidd i, ← hzero, ← corner_map_equiv s t σ G hG]
      exact ⟨l s, hl, rfl⟩
    have hr' : G (r s) ∈ corner t (middle i) 1 := by
      rw [← hmidd i, ← hone, ← corner_map_equiv s t σ G hG]
      exact ⟨r s, hr, rfl⟩
    rw [(marked_corner t i).1] at hl'
    rw [(marked_corner t i).2] at hr'
    obtain ⟨cl, hcl⟩ := Submodule.mem_span_singleton.mp hl'
    obtain ⟨cr, hcr⟩ := Submodule.mem_span_singleton.mp hr'
    refine ⟨cl * cr, ?_⟩
    change G (l s * r s) = (cl * cr) • (l t * r t)
    rw [map_mul, ← hcl, ← hcr]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm cr cl, l, r]
  choose c hc using hscale
  obtain ⟨hs0, hs1, hs2, hs3⟩ := short_relations s
  obtain ⟨ht0, ht1, ht2, ht3⟩ := short_relations t
  have h0 : G (pLong s) = c 0 • pLong t := by simpa [hs0, ht0] using hc 0
  have h1 : G (qLong s) = c 1 • qLong t := by simpa [hs1, ht1] using hc 1
  have h2 : c 0 • pLong t + c 1 • qLong t = c 2 • (pLong t + qLong t) := by
    simpa only [hs2, ht2, map_add, h0, h1] using hc 2
  have h3 : c 0 • pLong t + s • (c 1 • qLong t) = c 3 • (pLong t + t • qLong t) := by
    simpa only [hs3, ht3, map_add, map_smul, h0, h1] using hc 3
  have coords2 := congrArg (longCoordinates t) h2
  have coords3 := congrArg (longCoordinates t) h3
  simp [map_smul, smul_eq_mul] at coords2 coords3
  have hc0 : c 0 ≠ 0 := by
    intro hz
    have hzero' : G (pLong s) = G 0 := by simpa [hz] using h0
    have hh := congrArg (longCoordinates s) (G.injective hzero')
    norm_num at hh
  have hmul := coords3.2
  rw [coords2.2.trans coords2.1.symm, ← coords3.1, mul_comm s (c 0)] at hmul
  exact mul_left_cancel₀ hc0 hmul

theorem counterexample : type_of% @OMA.S_mo_390015.main := by
  refine ⟨fixedQuiver, Fintype.card NormalPath, fixedRelations, ?_, ?_⟩
  · intro t
    exact ⟨fixed_admissible t, Module.Finite.of_basis (familyBasis t),
      Module.finrank_eq_card_basis (familyBasis t)⟩
  · intro s t ⟨F⟩
    exact family_rigid F


end OMA.P_mo_390015

theorem OMA.solution : type_of% @OMA.S_mo_390015.main :=
  OMA.P_mo_390015.counterexample
