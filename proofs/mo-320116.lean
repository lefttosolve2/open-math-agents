import OMAStatements.S_mo_320116

open OMA.S_mo_320116

namespace OMA.P_mo_320116

universe u

def colRing (K : Type u) [Ring K] : NonUnitalSubring (Matrix (Fin 2) (Fin 2) K) where
  carrier := {a | ∀ i, a i 1 = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb i
    change a i 1 + b i 1 = 0
    rw [ha i, hb i, add_zero]
  neg_mem' := by
    intro a ha i
    change -a i 1 = 0
    rw [ha i, neg_zero]
  mul_mem' := by
    intro a b ha hb i
    change (a * b) i 1 = 0
    have hb' : ∀ j, b j 1 = 0 := hb
    simp [Matrix.mul_apply, hb']

abbrev C (K : Type u) [Ring K] := ↥(colRing K)

def e (K : Type u) [Ring K] : C K :=
  ⟨Matrix.single 0 0 1, by
    intro i
    exact Matrix.single_apply_of_col_ne 0 i (by decide) 1⟩

def q (K : Type u) [Ring K] : C K :=
  ⟨Matrix.single 1 0 1, by
    intro i
    exact Matrix.single_apply_of_col_ne 1 i (by decide) 1⟩

lemma right_id (K : Type u) [Ring K] (x : C K) : x * e K = x := by
  apply Subtype.ext
  ext i j
  have hx : ∀ i, x.val i 1 = 0 := x.property
  change (x.val * Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) K) i j = x.val i j
  fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply, hx]

lemma q_ann (K : Type u) [Ring K] (x : C K) : x * q K = 0 := by
  apply Subtype.ext
  ext i j
  have hx : ∀ i, x.val i 1 = 0 := x.property
  change (x.val * Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) K) i j = 0
  fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply, hx]

lemma q_ne (K : Type u) [Ring K] [Nontrivial K] : q K ≠ 0 := by
  intro h
  have hh := congrArg (fun a : C K => a.val 1 0) h
  change Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : K) 1 0 = 0 at hh
  simpa using hh

lemma tor (K : Type u) [Ring K] : TorOneVanishes (C K) := by
  apply top_unique
  intro x _
  apply AddSubgroup.subset_closure
  exact ⟨(x, e K), right_id K x⟩

lemma aug_entry {R : Type u} [NonUnitalRing R] {n : ℕ}
    (g : CongruenceGL R n) (i : Fin n) : (matrixOf g i i).fst = 1 := by
  have h := congrArg (fun v : (SquareMatrix ℤ n)ˣ => (v : SquareMatrix ℤ n) i i) g.property
  change (matrixOf g i i).fst = (1 : SquareMatrix ℤ n) i i at h
  simpa using h

lemma bs00 {A : Type u} [Zero A] (a b : SquareMatrix A 1) :
    blockSum a b 0 0 = a 0 0 := rfl

lemma bs10 {A : Type u} [Zero A] (a b : SquareMatrix A 1) :
    blockSum a b 1 0 = 0 := rfl

lemma bs01 {A : Type u} [Zero A] (a b : SquareMatrix A 1) :
    blockSum a b 0 1 = 0 := rfl

lemma impossible {R : Type u} [NonUnitalRing R]
    (r : R) (hr : r ≠ 0) (ha : ∀ x : R, x * r = 0)
    (s : BlockSumSymmetry R) : False := by
  let t : Unitization ℤ R := Unitization.inr r
  have ht : t * t = 0 := by
    change (Unitization.inr r : Unitization ℤ R) * Unitization.inr r = 0
    rw [← Unitization.inr_mul, ha, Unitization.inr_zero]
  let v : (Unitization ℤ R)ˣ :=
    ⟨1 + t, 1 - t, by rw [add_mul, mul_sub, mul_sub, ht]; simp,
     by rw [sub_mul, mul_add, mul_add, ht]; simp⟩
  let w : (SquareMatrix (Unitization ℤ R) 1)ˣ :=
    Units.map (Matrix.scalar (α := Unitization ℤ R) (Fin 1)).toMonoidHom v
  let g : CongruenceGL R 1 := ⟨w, by
    apply Units.ext
    ext i j
    fin_cases i
    fin_cases j
    change ((Matrix.scalar (Fin 1) (1 + t)) 0 0).fst = (1 : SquareMatrix ℤ 1) 0 0
    simp [Matrix.scalar_apply, t, Matrix.one_apply]⟩
  have hg : matrixOf g 0 0 = 1 + t := by
    change Matrix.scalar (Fin 1) (1 + t) 0 0 = _
    simp [Matrix.scalar_apply]
  have hb : matrixOf (1 : CongruenceGL R 1) 0 0 = 1 := Matrix.one_apply_eq 0
  let M : SquareMatrix (Unitization ℤ R) 2 := matrixOf (s.swap 1 1)
  have hm : (M 0 0).fst = 1 := aug_entry _ _
  have h := congrArg (fun a : SquareMatrix (Unitization ℤ R) 2 => a 0 0)
    (s.naturality 1 1 g 1)
  change (M * blockSum (matrixOf g) (matrixOf (1 : CongruenceGL R 1))) 0 0 =
    (blockSum (matrixOf (1 : CongruenceGL R 1)) (matrixOf g) * M) 0 0 at h
  change (∑ j : Fin 2, M 0 j * blockSum (matrixOf g) (matrixOf (1 : CongruenceGL R 1)) j 0) =
    (∑ j : Fin 2, blockSum (matrixOf (1 : CongruenceGL R 1)) (matrixOf g) 0 j * M j 0) at h
  simp only [Fin.sum_univ_two, bs00, bs10, bs01, hg, hb,
    mul_zero, zero_mul, one_mul, add_zero] at h
  rw [mul_add, mul_one] at h
  have hz : M 0 0 * t = 0 := by
    exact add_left_cancel (h.trans (add_zero (M 0 0)).symm)
  have hh := congrArg (fun a : Unitization ℤ R => a.snd) hz
  apply hr
  simpa [t, hm, ha] using hh

end OMA.P_mo_320116

open OMA.P_mo_320116

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_320116.main) := by
  rintro ⟨s, _⟩
  exact impossible (q (ULift ℤ)) (q_ne _) (q_ann _) (s _ (tor _))
