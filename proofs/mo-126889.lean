import OMAStatements.S_mo_126889

/-!
# Proof of Twisted Segre Geometry of `B(A₁ ⊗_k A₂)` (MO 126889)

Complete proof of `OMA.S_mo_126889.main` using only `OMAStatements.S_mo_126889`:
- Polymorphic finite-sum & matrix algebra over `Fin n` and `Fin m × Fin n`
- Kronecker product of `GLMat` and `PGLCocycle` with cohomology functoriality
- Twisted Galois actions on `ProjSpace` and `G`-equivariance of the Segre embedding
- Injectivity, determinantal rank-1 image characterization, linear span, and
  uniqueness of the ambient `PGL`-cocycle
- Compatibility with rank-`m`, rank-`n`, and rank-`mn` left ideals of matrix algebras
-/

namespace OMA.S_mo_126889

private def matVec (F : GaloisField) {I : Type} [FinIdx I] (A : Mat F I) (v : I → F.El) : I → F.El :=
  fun i => FinIdx.sum F (fun k => F.mul (A i k) (v k))

private def galActVec (F : GaloisField) {I : Type} (g : F.G) (v : I → F.El) : I → F.El :=
  fun i => F.act g (v i)

section FieldLemmas

variable (F : GaloisField)

private theorem add_zero (a : F.El) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem mul_one (a : F.El) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem add_cancel_left {a b c : F.El} (h : F.add a b = F.add a c) : b = c := by
  have h1 : F.add (F.neg a) (F.add a b) = F.add (F.neg a) (F.add a c) := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

private theorem mul_zero (a : F.El) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero := by
    rw [← F.left_distrib, F.zero_add, add_zero]
  exact add_cancel_left F h

private theorem zero_mul (a : F.El) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, mul_zero]

private theorem inv_mul_cancel {a : F.El} (ha : a ≠ F.zero) : F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel ha]

private theorem mul_ne_zero {a b : F.El} (ha : a ≠ F.zero) (hb : b ≠ F.zero) :
    F.mul a b ≠ F.zero := by
  intro h
  have h1 : F.mul (F.mul (F.mul a b) (F.inv b)) (F.inv a) = F.zero := by
    rw [h, zero_mul, zero_mul]
  rw [F.mul_assoc a b (F.inv b), F.mul_inv_cancel hb, mul_one, F.mul_inv_cancel ha] at h1
  exact F.zero_ne_one h1.symm

private theorem inv_ne_zero {a : F.El} (ha : a ≠ F.zero) : F.inv a ≠ F.zero := by
  intro h
  have h1 := F.mul_inv_cancel ha
  rw [h, mul_zero] at h1
  exact F.zero_ne_one h1

private theorem left_ne_zero_of_mul {a b : F.El} (h : F.mul a b ≠ F.zero) : a ≠ F.zero := by
  intro ha
  rw [ha, zero_mul] at h
  exact h rfl

private theorem right_ne_zero_of_mul {a b : F.El} (h : F.mul a b ≠ F.zero) : b ≠ F.zero := by
  intro hb
  rw [hb, mul_zero] at h
  exact h rfl

private theorem act_ne_zero (g : F.G) {a : F.El} (ha : a ≠ F.zero) : F.act g a ≠ F.zero := by
  intro h
  have h1 : F.act g F.one = F.act g (F.mul a (F.inv a)) := congrArg (F.act g) (F.mul_inv_cancel ha).symm
  rw [F.act_one_el, F.act_mul_el, h, zero_mul] at h1
  exact F.zero_ne_one h1.symm

end FieldLemmas

section FinSumLemmas

private theorem finSum_congr (F : GaloisField) :
    ∀ {n : Nat} {f g : Fin n → F.El}, (∀ i, f i = g i) → finSum F f = finSum F g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
    show F.add (finSum F (fun i => f i.castSucc)) (f (Fin.last _)) =
      F.add (finSum F (fun i => g i.castSucc)) (g (Fin.last _))
    rw [finSum_congr F (fun i => h i.castSucc), h (Fin.last _)]

private theorem finSum_zero (F : GaloisField) :
    ∀ (n : Nat), finSum F (fun _ : Fin n => F.zero) = F.zero
  | 0 => rfl
  | n + 1 => by
    show F.add (finSum F (fun _ : Fin n => F.zero)) F.zero = F.zero
    rw [finSum_zero F n, F.zero_add]

private theorem finSum_add (F : GaloisField) :
    ∀ {n : Nat} (f g : Fin n → F.El),
      finSum F (fun i => F.add (f i) (g i)) = F.add (finSum F f) (finSum F g)
  | 0, _, _ => (F.zero_add F.zero).symm
  | _ + 1, f, g => by
    show F.add (finSum F (fun i => F.add (f i.castSucc) (g i.castSucc)))
        (F.add (f (Fin.last _)) (g (Fin.last _))) =
      F.add (F.add (finSum F (fun i => f i.castSucc)) (f (Fin.last _)))
        (F.add (finSum F (fun i => g i.castSucc)) (g (Fin.last _)))
    rw [finSum_add F (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [F.add_assoc, F.add_assoc]
    apply congrArg (F.add _)
    rw [← F.add_assoc (finSum F (fun i => g i.castSucc)), F.add_comm (finSum F (fun i => g i.castSucc)),
      F.add_assoc]

private theorem finSum_mul_left (F : GaloisField) :
    ∀ {n : Nat} (c : F.El) (f : Fin n → F.El),
      finSum F (fun i => F.mul c (f i)) = F.mul c (finSum F f)
  | 0, c, _ => (mul_zero F c).symm
  | _ + 1, c, f => by
    show F.add (finSum F (fun i => F.mul c (f i.castSucc))) (F.mul c (f (Fin.last _))) =
      F.mul c (F.add (finSum F (fun i => f i.castSucc)) (f (Fin.last _)))
    rw [finSum_mul_left F c (fun i => f i.castSucc), ← F.left_distrib]

private theorem finSum_mul_right (F : GaloisField) {n : Nat} (f : Fin n → F.El) (c : F.El) :
    finSum F (fun i => F.mul (f i) c) = F.mul (finSum F f) c := by
  rw [F.mul_comm, ← finSum_mul_left F c f]
  exact finSum_congr F (fun i => F.mul_comm (f i) c)

private theorem finSum_comm (F : GaloisField) :
    ∀ {m n : Nat} (h : Fin m → Fin n → F.El),
      finSum F (fun i => finSum F (fun j => h i j)) =
      finSum F (fun j => finSum F (fun i => h i j))
  | 0, n, _ => by
    show F.zero = finSum F (fun _ : Fin n => F.zero)
    exact (finSum_zero F n).symm
  | _ + 1, _, h => by
    show F.add (finSum F (fun i => finSum F (fun j => h i.castSucc j)))
        (finSum F (fun j => h (Fin.last _) j)) =
      finSum F (fun j => F.add (finSum F (fun i => h i.castSucc j)) (h (Fin.last _) j))
    rw [finSum_comm F (fun i j => h i.castSucc j), ← finSum_add F]

private theorem finSum_act (F : GaloisField) (g : F.G) :
    ∀ {n : Nat} (f : Fin n → F.El),
      F.act g (finSum F f) = finSum F (fun i => F.act g (f i))
  | 0, _ => F.act_zero g
  | _ + 1, f => by
    show F.act g (F.add (finSum F (fun i => f i.castSucc)) (f (Fin.last _))) =
      F.add (finSum F (fun i => F.act g (f i.castSucc))) (F.act g (f (Fin.last _)))
    rw [F.act_add, finSum_act F g (fun i => f i.castSucc)]

private theorem finSum_ite_eq (F : GaloisField) :
    ∀ {n : Nat} (j : Fin n) (f : Fin n → F.El),
      finSum F (fun i => if i = j then f i else F.zero) = f j
  | 0, j, _ => j.elim0
  | n + 1, j, f => by
    refine Fin.lastCases ?_ ?_ j
    · show F.add (finSum F (fun i : Fin n => if i.castSucc = Fin.last n then f i.castSucc else F.zero))
          (if Fin.last n = Fin.last n then f (Fin.last n) else F.zero) = f (Fin.last n)
      have h0 : finSum F (fun i : Fin n => if i.castSucc = Fin.last n then f i.castSucc else F.zero) = F.zero := by
        refine (finSum_congr F fun i => ?_).trans (finSum_zero F n)
        have hne : i.castSucc ≠ Fin.last n := fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h)
        exact if_neg hne
      rw [h0, F.zero_add, if_pos rfl]
    · intro j'
      show F.add (finSum F (fun i : Fin n => if i.castSucc = j'.castSucc then f i.castSucc else F.zero))
          (if Fin.last n = j'.castSucc then f (Fin.last n) else F.zero) = f j'.castSucc
      have hlast : (if Fin.last n = j'.castSucc then f (Fin.last n) else F.zero) = F.zero :=
        if_neg (fun h => Nat.ne_of_lt j'.isLt (congrArg Fin.val h.symm))
      have hleft : finSum F (fun i : Fin n => if i.castSucc = j'.castSucc then f i.castSucc else F.zero) =
          finSum F (fun i : Fin n => if i = j' then f i.castSucc else F.zero) := by
        apply finSum_congr F
        intro i
        by_cases hij : i = j'
        · rw [if_pos (congrArg Fin.castSucc hij), if_pos hij]
        · have hne : i.castSucc ≠ j'.castSucc := fun h => hij (Fin.castSucc_inj.mp h)
          rw [if_neg hne, if_neg hij]
      rw [hlast, add_zero, hleft, finSum_ite_eq F j' (fun i => f i.castSucc)]

private theorem finSum_ite_eq' (F : GaloisField) {n : Nat} (j : Fin n) (f : Fin n → F.El) :
    finSum F (fun i => if j = i then f i else F.zero) = f j := by
  rw [← finSum_ite_eq F j f]
  apply finSum_congr F
  intro i
  by_cases h : i = j
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (fun h' => h h'.symm), if_neg h]

private theorem finSum_exists_ne_zero (F : GaloisField) {n : Nat} (f : Fin n → F.El)
    (h : finSum F f ≠ F.zero) : ∃ i : Fin n, f i ≠ F.zero := by
  apply Classical.byContradiction
  intro hno
  apply h
  rw [← finSum_zero F n]
  apply finSum_congr F
  intro i
  exact Classical.byContradiction fun hne => hno ⟨i, hne⟩

/-- Internal law class for `FinIdx` instances (`Fin n` and `Fin m × Fin n`). -/
private class FinIdxLaw (I : Type) [h : FinIdx I] where
  sum_congr : ∀ (F : GaloisField) {f g : I → F.El}, (∀ i, f i = g i) →
    FinIdx.sum F f = FinIdx.sum F g
  sum_zero : ∀ (F : GaloisField), FinIdx.sum F (fun _ : I => F.zero) = F.zero
  sum_mul_left : ∀ (F : GaloisField) (c : F.El) (f : I → F.El),
    FinIdx.sum F (fun i => F.mul c (f i)) = F.mul c (FinIdx.sum F f)
  sum_mul_right : ∀ (F : GaloisField) (f : I → F.El) (c : F.El),
    FinIdx.sum F (fun i => F.mul (f i) c) = F.mul (FinIdx.sum F f) c
  sum_comm : ∀ (F : GaloisField) (k : I → I → F.El),
    FinIdx.sum F (fun i => FinIdx.sum F (fun j => k i j)) =
    FinIdx.sum F (fun j => FinIdx.sum F (fun i => k i j))
  sum_act : ∀ (F : GaloisField) (g : F.G) (f : I → F.El),
    F.act g (FinIdx.sum F f) = FinIdx.sum F (fun i => F.act g (f i))
  sum_ite_eq : ∀ (F : GaloisField) (j : I) (f : I → F.El),
    letI := h.decEq
    FinIdx.sum F (fun i => if i = j then f i else F.zero) = f j
  sum_ite_eq' : ∀ (F : GaloisField) (j : I) (f : I → F.El),
    letI := h.decEq
    FinIdx.sum F (fun i => if j = i then f i else F.zero) = f j
  exists_ne_zero : ∀ (F : GaloisField) (f : I → F.El),
    FinIdx.sum F f ≠ F.zero → ∃ i : I, f i ≠ F.zero

private instance (n : Nat) : FinIdxLaw (Fin n) where
  sum_congr := fun F {_ _} h => finSum_congr F h
  sum_zero := fun F => finSum_zero F n
  sum_mul_left := fun F c f => finSum_mul_left F c f
  sum_mul_right := fun F f c => finSum_mul_right F f c
  sum_comm := fun F k => finSum_comm F k
  sum_act := fun F g f => finSum_act F g f
  sum_ite_eq := fun F j f => finSum_ite_eq F j f
  sum_ite_eq' := fun F j f => finSum_ite_eq' F j f
  exists_ne_zero := fun F f h => finSum_exists_ne_zero F f h

private instance (m n : Nat) : FinIdxLaw (Fin m × Fin n) where
  sum_congr := fun F {_ _} h =>
    finSum_congr F (fun i => finSum_congr F (fun j => h (i, j)))
  sum_zero := fun F => by
    show finSum F (fun _ : Fin m => finSum F (fun _ : Fin n => F.zero)) = F.zero
    rw [finSum_congr F (fun _ => finSum_zero F n), finSum_zero F m]
  sum_mul_left := fun F c f => by
    show finSum F (fun i => finSum F (fun j => F.mul c (f (i, j)))) =
      F.mul c (finSum F (fun i => finSum F (fun j => f (i, j))))
    rw [finSum_congr F (fun i => finSum_mul_left F c (fun j => f (i, j))), finSum_mul_left F]
  sum_mul_right := fun F f c => by
    show finSum F (fun i => finSum F (fun j => F.mul (f (i, j)) c)) =
      F.mul (finSum F (fun i => finSum F (fun j => f (i, j)))) c
    rw [finSum_congr F (fun i => finSum_mul_right F (fun j => f (i, j)) c), finSum_mul_right F]
  sum_comm := fun F k => by
    show finSum F (fun i1 => finSum F (fun j1 => finSum F (fun i2 => finSum F (fun j2 => k (i1, j1) (i2, j2))))) =
      finSum F (fun i2 => finSum F (fun j2 => finSum F (fun i1 => finSum F (fun j1 => k (i1, j1) (i2, j2)))))
    calc finSum F (fun i1 => finSum F (fun j1 => finSum F (fun i2 => finSum F (fun j2 => k (i1, j1) (i2, j2)))))
        = finSum F (fun i1 => finSum F (fun i2 => finSum F (fun j1 => finSum F (fun j2 => k (i1, j1) (i2, j2))))) :=
          finSum_congr F (fun i1 => finSum_comm F (fun j1 i2 => finSum F (fun j2 => k (i1, j1) (i2, j2))))
      _ = finSum F (fun i2 => finSum F (fun i1 => finSum F (fun j1 => finSum F (fun j2 => k (i1, j1) (i2, j2))))) :=
          finSum_comm F (fun i1 i2 => finSum F (fun j1 => finSum F (fun j2 => k (i1, j1) (i2, j2))))
      _ = finSum F (fun i2 => finSum F (fun i1 => finSum F (fun j2 => finSum F (fun j1 => k (i1, j1) (i2, j2))))) :=
          finSum_congr F (fun i2 => finSum_congr F (fun i1 => finSum_comm F (fun j1 j2 => k (i1, j1) (i2, j2))))
      _ = finSum F (fun i2 => finSum F (fun j2 => finSum F (fun i1 => finSum F (fun j1 => k (i1, j1) (i2, j2))))) :=
          finSum_congr F (fun i2 => finSum_comm F (fun i1 j2 => finSum F (fun j1 => k (i1, j1) (i2, j2))))
  sum_act := fun F g f => by
    show F.act g (finSum F (fun i => finSum F (fun j => f (i, j)))) =
      finSum F (fun i => finSum F (fun j => F.act g (f (i, j))))
    rw [finSum_act F g, finSum_congr F (fun i => finSum_act F g (fun j => f (i, j)))]
  sum_ite_eq := fun F p f => by
    show finSum F (fun i => finSum F (fun j => if (i, j) = p then f (i, j) else F.zero)) = f p
    have h1 : finSum F (fun i => finSum F (fun j => if (i, j) = p then f (i, j) else F.zero)) =
        finSum F (fun i => if i = p.1 then finSum F (fun j => if j = p.2 then f (i, j) else F.zero) else F.zero) := by
      apply finSum_congr F
      intro i
      by_cases hi : i = p.1
      · rw [if_pos hi]
        apply finSum_congr F
        intro j
        by_cases hj : j = p.2
        · have hp : (i, j) = p := Prod.ext hi hj
          rw [if_pos hp, if_pos hj]
        · have hnp : (i, j) ≠ p := fun h => hj (congrArg Prod.snd h)
          rw [if_neg hnp, if_neg hj]
      · rw [if_neg hi]
        refine (finSum_congr F fun j => ?_).trans (finSum_zero F n)
        have hnp : (i, j) ≠ p := fun h => hi (congrArg Prod.fst h)
        exact if_neg hnp
    rw [h1, finSum_ite_eq F p.1, finSum_ite_eq F p.2 (fun j => f (p.1, j))]
  sum_ite_eq' := fun F p f => by
    show finSum F (fun i => finSum F (fun j => if p = (i, j) then f (i, j) else F.zero)) = f p
    have h1 : finSum F (fun i => finSum F (fun j => if p = (i, j) then f (i, j) else F.zero)) =
        finSum F (fun i => finSum F (fun j => if (i, j) = p then f (i, j) else F.zero)) := by
      apply finSum_congr F
      intro i
      apply finSum_congr F
      intro j
      by_cases h : (i, j) = p
      · rw [if_pos h.symm, if_pos h]
      · rw [if_neg (fun h' => h h'.symm), if_neg h]
    rw [h1]
    have h2 : finSum F (fun i => finSum F (fun j => if (i, j) = p then f (i, j) else F.zero)) =
        finSum F (fun i => if i = p.1 then finSum F (fun j => if j = p.2 then f (i, j) else F.zero) else F.zero) := by
      apply finSum_congr F
      intro i
      by_cases hi : i = p.1
      · rw [if_pos hi]
        apply finSum_congr F
        intro j
        by_cases hj : j = p.2
        · rw [if_pos (Prod.ext hi hj), if_pos hj]
        · rw [if_neg (fun h => hj (congrArg Prod.snd h)), if_neg hj]
      · rw [if_neg hi]
        refine (finSum_congr F fun j => ?_).trans (finSum_zero F n)
        exact if_neg (fun h => hi (congrArg Prod.fst h))
    rw [h2, finSum_ite_eq F p.1, finSum_ite_eq F p.2 (fun j => f (p.1, j))]
  exists_ne_zero := fun F f h => by
    obtain ⟨i, hi⟩ := finSum_exists_ne_zero F (fun i => finSum F (fun j => f (i, j))) h
    obtain ⟨j, hj⟩ := finSum_exists_ne_zero F (fun j => f (i, j)) hi
    exact ⟨(i, j), hj⟩

end FinSumLemmas

section MatrixAlgebra

variable (F : GaloisField) {I : Type} [hI : FinIdx I] [FinIdxLaw I]

private theorem matMul_assoc (A B C : Mat F I) :
    matMul F (matMul F A B) C = matMul F A (matMul F B C) := by
  funext i j
  show FinIdx.sum F (fun k => F.mul (FinIdx.sum F (fun l => F.mul (A i l) (B l k))) (C k j)) =
    FinIdx.sum F (fun l => F.mul (A i l) (FinIdx.sum F (fun k => F.mul (B l k) (C k j))))
  calc FinIdx.sum F (fun k => F.mul (FinIdx.sum F (fun l => F.mul (A i l) (B l k))) (C k j))
      = FinIdx.sum F (fun k => FinIdx.sum F (fun l => F.mul (F.mul (A i l) (B l k)) (C k j))) :=
        FinIdxLaw.sum_congr F (fun k => (FinIdxLaw.sum_mul_right F (fun l => F.mul (A i l) (B l k)) (C k j)).symm)
    _ = FinIdx.sum F (fun l => FinIdx.sum F (fun k => F.mul (F.mul (A i l) (B l k)) (C k j))) :=
        FinIdxLaw.sum_comm F (fun k l => F.mul (F.mul (A i l) (B l k)) (C k j))
    _ = FinIdx.sum F (fun l => FinIdx.sum F (fun k => F.mul (A i l) (F.mul (B l k) (C k j)))) :=
        FinIdxLaw.sum_congr F (fun l => FinIdxLaw.sum_congr F (fun k => F.mul_assoc (A i l) (B l k) (C k j)))
    _ = FinIdx.sum F (fun l => F.mul (A i l) (FinIdx.sum F (fun k => F.mul (B l k) (C k j)))) :=
        FinIdxLaw.sum_congr F (fun l => FinIdxLaw.sum_mul_left F (A i l) (fun k => F.mul (B l k) (C k j)))

private theorem matMul_id_left (A : Mat F I) : matMul F (matId F I) A = A := by
  funext i j
  let _ := hI.decEq
  show FinIdx.sum F (fun k => F.mul (if i = k then F.one else F.zero) (A k j)) = A i j
  have h1 : FinIdx.sum F (fun k => F.mul (if i = k then F.one else F.zero) (A k j)) =
      FinIdx.sum F (fun k => if i = k then A k j else F.zero) := by
    apply FinIdxLaw.sum_congr F
    intro k
    by_cases h : i = k
    · rw [if_pos h, if_pos h, F.one_mul]
    · rw [if_neg h, if_neg h, zero_mul]
  rw [h1, FinIdxLaw.sum_ite_eq' F i (fun k => A k j)]

private theorem matMul_id_right (A : Mat F I) : matMul F A (matId F I) = A := by
  funext i j
  let _ := hI.decEq
  show FinIdx.sum F (fun k => F.mul (A i k) (if k = j then F.one else F.zero)) = A i j
  have h1 : FinIdx.sum F (fun k => F.mul (A i k) (if k = j then F.one else F.zero)) =
      FinIdx.sum F (fun k => if k = j then A i k else F.zero) := by
    apply FinIdxLaw.sum_congr F
    intro k
    by_cases h : k = j
    · rw [if_pos h, if_pos h, mul_one]
    · rw [if_neg h, if_neg h, mul_zero]
  rw [h1, FinIdxLaw.sum_ite_eq F j (fun k => A i k)]

private theorem matMul_smul_right (c : F.El) (A B : Mat F I) :
    matMul F A (smulMat F c B) = smulMat F c (matMul F A B) := by
  funext i j
  show FinIdx.sum F (fun k => F.mul (A i k) (F.mul c (B k j))) =
    F.mul c (FinIdx.sum F (fun k => F.mul (A i k) (B k j)))
  rw [← FinIdxLaw.sum_mul_left F c]
  apply FinIdxLaw.sum_congr F
  intro k
  rw [← F.mul_assoc, F.mul_comm (A i k) c, F.mul_assoc]

omit hI [FinIdxLaw I] in
private theorem smulMat_smulMat (c1 c2 : F.El) (A : Mat F I) :
    smulMat F c1 (smulMat F c2 A) = smulMat F (F.mul c1 c2) A := by
  funext i j
  exact (F.mul_assoc c1 c2 (A i j)).symm

omit hI [FinIdxLaw I] in
private theorem smulMat_one (A : Mat F I) : smulMat F F.one A = A := by
  funext i j
  exact F.one_mul (A i j)

private theorem matVec_matMul (A B : Mat F I) (v : I → F.El) :
    matVec F (matMul F A B) v = matVec F A (matVec F B v) := by
  funext i
  show FinIdx.sum F (fun k => F.mul (FinIdx.sum F (fun l => F.mul (A i l) (B l k))) (v k)) =
    FinIdx.sum F (fun l => F.mul (A i l) (FinIdx.sum F (fun k => F.mul (B l k) (v k))))
  calc FinIdx.sum F (fun k => F.mul (FinIdx.sum F (fun l => F.mul (A i l) (B l k))) (v k))
      = FinIdx.sum F (fun k => FinIdx.sum F (fun l => F.mul (F.mul (A i l) (B l k)) (v k))) :=
        FinIdxLaw.sum_congr F (fun k => (FinIdxLaw.sum_mul_right F (fun l => F.mul (A i l) (B l k)) (v k)).symm)
    _ = FinIdx.sum F (fun l => FinIdx.sum F (fun k => F.mul (F.mul (A i l) (B l k)) (v k))) :=
        FinIdxLaw.sum_comm F (fun k l => F.mul (F.mul (A i l) (B l k)) (v k))
    _ = FinIdx.sum F (fun l => FinIdx.sum F (fun k => F.mul (A i l) (F.mul (B l k) (v k)))) :=
        FinIdxLaw.sum_congr F (fun l => FinIdxLaw.sum_congr F (fun k => F.mul_assoc (A i l) (B l k) (v k)))
    _ = FinIdx.sum F (fun l => F.mul (A i l) (FinIdx.sum F (fun k => F.mul (B l k) (v k)))) :=
        FinIdxLaw.sum_congr F (fun l => FinIdxLaw.sum_mul_left F (A i l) (fun k => F.mul (B l k) (v k)))

private theorem matVec_id (v : I → F.El) : matVec F (matId F I) v = v := by
  funext i
  let _ := hI.decEq
  show FinIdx.sum F (fun k => F.mul (if i = k then F.one else F.zero) (v k)) = v i
  have h1 : FinIdx.sum F (fun k => F.mul (if i = k then F.one else F.zero) (v k)) =
      FinIdx.sum F (fun k => if i = k then v k else F.zero) := by
    apply FinIdxLaw.sum_congr F
    intro k
    by_cases h : i = k
    · rw [if_pos h, if_pos h, F.one_mul]
    · rw [if_neg h, if_neg h, zero_mul]
  rw [h1, FinIdxLaw.sum_ite_eq' F i v]

private theorem matVec_smulMat (c : F.El) (A : Mat F I) (v : I → F.El) (i : I) :
    matVec F (smulMat F c A) v i = F.mul c (matVec F A v i) := by
  show FinIdx.sum F (fun k => F.mul (F.mul c (A i k)) (v k)) =
    F.mul c (FinIdx.sum F (fun k => F.mul (A i k) (v k)))
  rw [← FinIdxLaw.sum_mul_left F c]
  exact FinIdxLaw.sum_congr F (fun k => F.mul_assoc c (A i k) (v k))

private theorem matVec_smulVec (A : Mat F I) (c : F.El) (v : I → F.El) (i : I) :
    matVec F A (fun k => F.mul c (v k)) i = F.mul c (matVec F A v i) := by
  show FinIdx.sum F (fun k => F.mul (A i k) (F.mul c (v k))) =
    F.mul c (FinIdx.sum F (fun k => F.mul (A i k) (v k)))
  rw [← FinIdxLaw.sum_mul_left F c]
  apply FinIdxLaw.sum_congr F
  intro k
  rw [← F.mul_assoc, F.mul_comm (A i k) c, F.mul_assoc]

private theorem galActVec_matVec (g : F.G) (A : Mat F I) (v : I → F.El) :
    galActVec F g (matVec F A v) = matVec F (galActMat F g A) (galActVec F g v) := by
  funext i
  show F.act g (FinIdx.sum F (fun k => F.mul (A i k) (v k))) =
    FinIdx.sum F (fun k => F.mul (F.act g (A i k)) (F.act g (v k)))
  rw [FinIdxLaw.sum_act F g]
  exact FinIdxLaw.sum_congr F (fun k => F.act_mul_el g (A i k) (v k))

omit hI [FinIdxLaw I] in
private theorem galActVec_one (v : I → F.El) : galActVec F F.gOne v = v := by
  funext i
  exact F.act_one (v i)

omit hI [FinIdxLaw I] in
private theorem galActVec_mul (g h : F.G) (v : I → F.El) :
    galActVec F (F.gMul g h) v = galActVec F g (galActVec F h v) := by
  funext i
  exact F.act_mul g h (v i)

omit hI [FinIdxLaw I] in
private theorem galActMat_one (A : Mat F I) : galActMat F F.gOne A = A := by
  funext i j
  exact F.act_one (A i j)

private theorem matVec_nonzero (A : GLMat F I) (v : NZVec F I) :
    ∃ j : I, matVec F A.mat v.val j ≠ F.zero := by
  obtain ⟨i, hi⟩ := v.nonzero
  have h1 : matVec F A.inv (matVec F A.mat v.val) i ≠ F.zero := by
    rw [← matVec_matMul F A.inv A.mat v.val, A.inv_mul, matVec_id F v.val]
    exact hi
  obtain ⟨j, hj⟩ := FinIdxLaw.exists_ne_zero F (fun k => F.mul (A.inv i k) (matVec F A.mat v.val k)) h1
  exact ⟨j, right_ne_zero_of_mul F hj⟩

omit hI [FinIdxLaw I] in
private theorem galActVec_nonzero (g : F.G) (v : NZVec F I) :
    ∃ i : I, galActVec F g v.val i ≠ F.zero := by
  obtain ⟨i, hi⟩ := v.nonzero
  exact ⟨i, act_ne_zero F g hi⟩

private theorem cocycle_one_is_scalar (c : PGLCocycle F I) :
    ∃ lam : F.El, lam ≠ F.zero ∧ (c.val F.gOne).mat = smulMat F lam (matId F I) := by
  obtain ⟨mu, hmu, hcoc⟩ := c.cocycle F.gOne F.gOne
  rw [F.gOne_mul, galActMat_one F] at hcoc
  have hmul : matMul F (c.val F.gOne).inv (c.val F.gOne).mat =
      matMul F (c.val F.gOne).inv (smulMat F mu (matMul F (c.val F.gOne).mat (c.val F.gOne).mat)) :=
    congrArg (matMul F (c.val F.gOne).inv) hcoc
  rw [(c.val F.gOne).inv_mul, matMul_smul_right F, ← matMul_assoc F,
    (c.val F.gOne).inv_mul, matMul_id_left F] at hmul
  refine ⟨F.inv mu, inv_ne_zero F hmu, ?_⟩
  have h2 := congrArg (smulMat F (F.inv mu)) hmul
  rw [smulMat_smulMat F, inv_mul_cancel F hmu, smulMat_one F] at h2
  exact h2.symm

end MatrixAlgebra

section ProjectiveSpace

variable (F : GaloisField) {I : Type}

private theorem projRel_refl (v : NZVec F I) : ProjRel F I v v :=
  ⟨F.one, Ne.symm F.zero_ne_one, fun i => (F.one_mul (v.val i)).symm⟩

private theorem projRel_symm {v w : NZVec F I} (h : ProjRel F I v w) : ProjRel F I w v := by
  obtain ⟨c, hc, hcw⟩ := h
  refine ⟨F.inv c, inv_ne_zero F hc, fun i => ?_⟩
  rw [hcw i, ← F.mul_assoc, inv_mul_cancel F hc, F.one_mul]

private theorem projRel_trans {u v w : NZVec F I}
    (h1 : ProjRel F I u v) (h2 : ProjRel F I v w) : ProjRel F I u w := by
  obtain ⟨c1, hc1, h1v⟩ := h1
  obtain ⟨c2, hc2, h2w⟩ := h2
  refine ⟨F.mul c2 c1, mul_ne_zero F hc2 hc1, fun i => ?_⟩
  rw [h2w i, h1v i, ← F.mul_assoc]

private theorem quot_projRel_exact {v w : NZVec F I}
    (h : Quot.mk (ProjRel F I) v = Quot.mk (ProjRel F I) w) : ProjRel F I v w := by
  let P : ProjSpace F I → Prop :=
    Quot.lift (fun u => ProjRel F I v u)
      (fun a b hab => propext ⟨fun hva => projRel_trans F hva hab,
        fun hvb => projRel_trans F hvb (projRel_symm F hab)⟩)
  have hv : P (Quot.mk (ProjRel F I) v) := projRel_refl F v
  rw [h] at hv
  exact hv

/-- Twisted Galois action of `g : F.G` on `ProjSpace F I` induced by a `PGLCocycle`. -/
private def twistedAct [FinIdx I] [FinIdxLaw I]
    (c : PGLCocycle F I) (g : F.G) : ProjSpace F I → ProjSpace F I :=
  Quot.lift
    (fun v => Quot.mk (ProjRel F I)
      ⟨matVec F (c.val g).mat (galActVec F g v.val),
       matVec_nonzero F (c.val g) ⟨galActVec F g v.val, galActVec_nonzero F g v⟩⟩)
    (fun v w hvw => by
      apply Quot.sound
      obtain ⟨lam, hlam, hlw⟩ := hvw
      refine ⟨F.act g lam, act_ne_zero F g hlam, fun i => ?_⟩
      have hgv : galActVec F g w.val = fun k => F.mul (F.act g lam) (galActVec F g v.val k) := by
        funext k
        show F.act g (w.val k) = F.mul (F.act g lam) (F.act g (v.val k))
        rw [hlw k, F.act_mul_el]
      show matVec F (c.val g).mat (galActVec F g w.val) i =
        F.mul (F.act g lam) (matVec F (c.val g).mat (galActVec F g v.val) i)
      rw [hgv]
      exact matVec_smulVec F (c.val g).mat (F.act g lam) (galActVec F g v.val) i)

private theorem twistedAct_one [FinIdx I] [FinIdxLaw I]
    (c : PGLCocycle F I) (x : ProjSpace F I) :
    twistedAct F c F.gOne x = x := by
  induction x using Quot.ind with
  | _ v =>
    apply Quot.sound
    obtain ⟨lam, hlam, h1⟩ := cocycle_one_is_scalar F c
    refine ⟨F.inv lam, inv_ne_zero F hlam, fun i => ?_⟩
    show v.val i = F.mul (F.inv lam) (matVec F (c.val F.gOne).mat (galActVec F F.gOne v.val) i)
    rw [h1, galActVec_one F, matVec_smulMat F, matVec_id F, ← F.mul_assoc,
      inv_mul_cancel F hlam, F.one_mul]

private theorem twistedAct_mul [FinIdx I] [FinIdxLaw I]
    (c : PGLCocycle F I) (g h : F.G) (x : ProjSpace F I) :
    twistedAct F c (F.gMul g h) x = twistedAct F c g (twistedAct F c h x) := by
  induction x using Quot.ind with
  | _ v =>
    apply Quot.sound
    obtain ⟨lam, hlam, hcoc⟩ := c.cocycle g h
    refine ⟨F.inv lam, inv_ne_zero F hlam, fun i => ?_⟩
    show matVec F (c.val g).mat (galActVec F g (matVec F (c.val h).mat (galActVec F h v.val))) i =
      F.mul (F.inv lam) (matVec F (c.val (F.gMul g h)).mat (galActVec F (F.gMul g h) v.val) i)
    rw [hcoc, galActVec_mul F g h v.val, matVec_smulMat F, ← F.mul_assoc,
      inv_mul_cancel F hlam, F.one_mul, matVec_matMul F, galActVec_matVec F]

end ProjectiveSpace

section KroneckerAndSegre

variable (F : GaloisField) {m n : Nat}

private theorem kronMat_mul (A1 A2 : Mat F (Fin m)) (B1 B2 : Mat F (Fin n)) :
    matMul F (kronMat F A1 B1) (kronMat F A2 B2) =
    kronMat F (matMul F A1 A2) (matMul F B1 B2) := by
  funext p q
  show finSum F (fun i => finSum F (fun j =>
      F.mul (F.mul (A1 p.1 i) (B1 p.2 j)) (F.mul (A2 i q.1) (B2 j q.2)))) =
    F.mul (finSum F (fun i => F.mul (A1 p.1 i) (A2 i q.1)))
          (finSum F (fun j => F.mul (B1 p.2 j) (B2 j q.2)))
  have hterm : ∀ i j,
      F.mul (F.mul (A1 p.1 i) (B1 p.2 j)) (F.mul (A2 i q.1) (B2 j q.2)) =
      F.mul (F.mul (A1 p.1 i) (A2 i q.1)) (F.mul (B1 p.2 j) (B2 j q.2)) := by
    intro i j
    rw [F.mul_assoc, ← F.mul_assoc (B1 p.2 j), F.mul_comm (B1 p.2 j) (A2 i q.1),
      F.mul_assoc (A2 i q.1), ← F.mul_assoc]
  rw [finSum_congr F (fun i => finSum_congr F (fun j => hterm i j))]
  rw [finSum_congr F (fun i => finSum_mul_left F (F.mul (A1 p.1 i) (A2 i q.1)) (fun j => F.mul (B1 p.2 j) (B2 j q.2)))]
  exact finSum_mul_right F (fun i => F.mul (A1 p.1 i) (A2 i q.1)) (finSum F (fun j => F.mul (B1 p.2 j) (B2 j q.2)))

private theorem kronMat_id :
    kronMat F (matId F (Fin m)) (matId F (Fin n)) = matId F (Fin m × Fin n) := by
  funext p q
  show F.mul (if p.1 = q.1 then F.one else F.zero) (if p.2 = q.2 then F.one else F.zero) =
    if p = q then F.one else F.zero
  by_cases h1 : p.1 = q.1
  · by_cases h2 : p.2 = q.2
    · rw [if_pos h1, if_pos h2, if_pos (Prod.ext h1 h2), F.one_mul]
    · rw [if_pos h1, if_neg h2, if_neg (fun hp => h2 (congrArg Prod.snd hp)), F.one_mul]
  · rw [if_neg h1, if_neg (fun hp => h1 (congrArg Prod.fst hp)), zero_mul]

private theorem kronMat_smul (c1 c2 : F.El) (A : Mat F (Fin m)) (B : Mat F (Fin n)) :
    kronMat F (smulMat F c1 A) (smulMat F c2 B) =
    smulMat F (F.mul c1 c2) (kronMat F A B) := by
  funext p q
  show F.mul (F.mul c1 (A p.1 q.1)) (F.mul c2 (B p.2 q.2)) =
    F.mul (F.mul c1 c2) (F.mul (A p.1 q.1) (B p.2 q.2))
  rw [F.mul_assoc, ← F.mul_assoc (A p.1 q.1), F.mul_comm (A p.1 q.1) c2,
    F.mul_assoc c2, ← F.mul_assoc]

private theorem kronMat_galAct (g : F.G) (A : Mat F (Fin m)) (B : Mat F (Fin n)) :
    galActMat F g (kronMat F A B) = kronMat F (galActMat F g A) (galActMat F g B) := by
  funext p q
  exact F.act_mul_el g (A p.1 q.1) (B p.2 q.2)

private theorem kronVec_matVec (A : Mat F (Fin m)) (B : Mat F (Fin n))
    (v : Fin m → F.El) (w : Fin n → F.El) :
    matVec F (kronMat F A B) (kronVec F v w) =
    kronVec F (matVec F A v) (matVec F B w) := by
  funext p
  show finSum F (fun i => finSum F (fun j =>
      F.mul (F.mul (A p.1 i) (B p.2 j)) (F.mul (v i) (w j)))) =
    F.mul (finSum F (fun i => F.mul (A p.1 i) (v i)))
          (finSum F (fun j => F.mul (B p.2 j) (w j)))
  have hterm : ∀ i j,
      F.mul (F.mul (A p.1 i) (B p.2 j)) (F.mul (v i) (w j)) =
      F.mul (F.mul (A p.1 i) (v i)) (F.mul (B p.2 j) (w j)) := by
    intro i j
    rw [F.mul_assoc, ← F.mul_assoc (B p.2 j), F.mul_comm (B p.2 j) (v i),
      F.mul_assoc (v i), ← F.mul_assoc]
  rw [finSum_congr F (fun i => finSum_congr F (fun j => hterm i j))]
  rw [finSum_congr F (fun i => finSum_mul_left F (F.mul (A p.1 i) (v i)) (fun j => F.mul (B p.2 j) (w j)))]
  exact finSum_mul_right F (fun i => F.mul (A p.1 i) (v i)) (finSum F (fun j => F.mul (B p.2 j) (w j)))

private theorem kronVec_galAct (g : F.G) (v : Fin m → F.El) (w : Fin n → F.El) :
    galActVec F g (kronVec F v w) = kronVec F (galActVec F g v) (galActVec F g w) := by
  funext p
  exact F.act_mul_el g (v p.1) (w p.2)

private theorem kronVec_nonzero (v : NZVec F (Fin m)) (w : NZVec F (Fin n)) :
    ∃ p : Fin m × Fin n, kronVec F v.val w.val p ≠ F.zero := by
  obtain ⟨i, hi⟩ := v.nonzero
  obtain ⟨j, hj⟩ := w.nonzero
  exact ⟨(i, j), mul_ne_zero F hi hj⟩

private def kronGL (A : GLMat F (Fin m)) (B : GLMat F (Fin n)) : GLMat F (Fin m × Fin n) where
  mat := kronMat F A.mat B.mat
  inv := kronMat F A.inv B.inv
  mul_inv := by rw [kronMat_mul F, A.mul_inv, B.mul_inv, kronMat_id F]
  inv_mul := by rw [kronMat_mul F, A.inv_mul, B.inv_mul, kronMat_id F]

private def kronCocycle (c1 : PGLCocycle F (Fin m)) (c2 : PGLCocycle F (Fin n)) :
    PGLCocycle F (Fin m × Fin n) where
  val := fun g => kronGL F (c1.val g) (c2.val g)
  cocycle := fun g h => by
    obtain ⟨l1, hl1, hc1⟩ := c1.cocycle g h
    obtain ⟨l2, hl2, hc2⟩ := c2.cocycle g h
    refine ⟨F.mul l1 l2, mul_ne_zero F hl1 hl2, ?_⟩
    show kronMat F (c1.val (F.gMul g h)).mat (c2.val (F.gMul g h)).mat =
      smulMat F (F.mul l1 l2) (matMul F (kronMat F (c1.val g).mat (c2.val g).mat)
        (galActMat F g (kronMat F (c1.val h).mat (c2.val h).mat)))
    rw [hc1, hc2, kronMat_smul F, kronMat_galAct F, kronMat_mul F]

private theorem kronCocycle_cohomologous
    (c1 c1' : PGLCocycle F (Fin m)) (c2 c2' : PGLCocycle F (Fin n))
    (h1 : Cohomologous F c1 c1') (h2 : Cohomologous F c2 c2') :
    Cohomologous F (kronCocycle F c1 c2) (kronCocycle F c1' c2') := by
  obtain ⟨P1, hP1⟩ := h1
  obtain ⟨P2, hP2⟩ := h2
  refine ⟨kronGL F P1 P2, fun g => ?_⟩
  obtain ⟨l1, hl1, hg1⟩ := hP1 g
  obtain ⟨l2, hl2, hg2⟩ := hP2 g
  refine ⟨F.mul l1 l2, mul_ne_zero F hl1 hl2, ?_⟩
  show kronMat F (c1'.val g).mat (c2'.val g).mat =
    smulMat F (F.mul l1 l2)
      (matMul F (matMul F (kronMat F P1.mat P2.mat) (kronMat F (c1.val g).mat (c2.val g).mat))
        (galActMat F g (kronMat F P1.inv P2.inv)))
  rw [hg1, hg2, kronMat_smul F, kronMat_galAct F, kronMat_mul F, kronMat_mul F]

/-- The Segre morphism `P(F^m) × P(F^n) → P(F^m ⊗ F^n)`. -/
private def segre :
    ProjSpace F (Fin m) → ProjSpace F (Fin n) → ProjSpace F (Fin m × Fin n) :=
  Quot.lift
    (fun v => Quot.lift
      (fun w => Quot.mk (ProjRel F (Fin m × Fin n))
        ⟨kronVec F v.val w.val, kronVec_nonzero F v w⟩)
      (fun w1 w2 hw => by
        apply Quot.sound
        obtain ⟨c, hc, hcw⟩ := hw
        refine ⟨c, hc, fun p => ?_⟩
        show F.mul (v.val p.1) (w2.val p.2) = F.mul c (F.mul (v.val p.1) (w1.val p.2))
        rw [hcw p.2, ← F.mul_assoc, F.mul_comm (v.val p.1) c, F.mul_assoc]))
    (fun v1 v2 hv => by
      funext y
      induction y using Quot.ind with
      | _ w =>
        apply Quot.sound
        obtain ⟨c, hc, hcv⟩ := hv
        refine ⟨c, hc, fun p => ?_⟩
        show F.mul (v2.val p.1) (w.val p.2) = F.mul c (F.mul (v1.val p.1) (w.val p.2))
        rw [hcv p.1, F.mul_assoc])

private theorem segre_equivariant
    (c1 : PGLCocycle F (Fin m)) (c2 : PGLCocycle F (Fin n)) (g : F.G)
    (x : ProjSpace F (Fin m)) (y : ProjSpace F (Fin n)) :
    segre F (twistedAct F c1 g x) (twistedAct F c2 g y) =
    twistedAct F (kronCocycle F c1 c2) g (segre F x y) := by
  induction x using Quot.ind with
  | _ v =>
  induction y using Quot.ind with
  | _ w =>
  apply Quot.sound
  refine ⟨F.one, Ne.symm F.zero_ne_one, fun p => ?_⟩
  show matVec F (kronMat F (c1.val g).mat (c2.val g).mat) (galActVec F g (kronVec F v.val w.val)) p =
    F.mul F.one (kronVec F (matVec F (c1.val g).mat (galActVec F g v.val))
      (matVec F (c2.val g).mat (galActVec F g w.val)) p)
  rw [F.one_mul, kronVec_galAct F, kronVec_matVec F]

private theorem segre_injective
    (x1 x2 : ProjSpace F (Fin m)) (y1 y2 : ProjSpace F (Fin n))
    (h : segre F x1 y1 = segre F x2 y2) : x1 = x2 ∧ y1 = y2 := by
  induction x1 using Quot.ind with
  | _ v1 =>
  induction x2 using Quot.ind with
  | _ v2 =>
  induction y1 using Quot.ind with
  | _ w1 =>
  induction y2 using Quot.ind with
  | _ w2 =>
  have heq := h
  obtain ⟨c, hc, hrel⟩ := quot_projRel_exact F heq
  obtain ⟨i1, hi1⟩ := v1.nonzero
  obtain ⟨j1, hj1⟩ := w1.nonzero
  have hprod : F.mul (v2.val i1) (w2.val j1) ≠ F.zero := by
    have h0 : F.mul (v2.val i1) (w2.val j1) = F.mul c (F.mul (v1.val i1) (w1.val j1)) := hrel (i1, j1)
    rw [h0]
    exact mul_ne_zero F hc (mul_ne_zero F hi1 hj1)
  have hv2 : v2.val i1 ≠ F.zero := left_ne_zero_of_mul F hprod
  have hw2 : w2.val j1 ≠ F.zero := right_ne_zero_of_mul F hprod
  constructor
  · apply Quot.sound
    refine ⟨F.mul (F.mul c (w1.val j1)) (F.inv (w2.val j1)),
      mul_ne_zero F (mul_ne_zero F hc hj1) (inv_ne_zero F hw2), fun i => ?_⟩
    have hij : F.mul (v2.val i) (w2.val j1) = F.mul c (F.mul (v1.val i) (w1.val j1)) := hrel (i, j1)
    have hmul := congrArg (fun t => F.mul t (F.inv (w2.val j1))) hij
    rw [F.mul_assoc (v2.val i), F.mul_inv_cancel hw2, mul_one] at hmul
    rw [hmul]
    calc F.mul (F.mul c (F.mul (v1.val i) (w1.val j1))) (F.inv (w2.val j1))
        = F.mul (F.mul (F.mul c (w1.val j1)) (v1.val i)) (F.inv (w2.val j1)) := by
          rw [F.mul_comm (v1.val i) (w1.val j1), ← F.mul_assoc c]
      _ = F.mul (F.mul c (w1.val j1)) (F.mul (v1.val i) (F.inv (w2.val j1))) :=
          F.mul_assoc _ _ _
      _ = F.mul (F.mul c (w1.val j1)) (F.mul (F.inv (w2.val j1)) (v1.val i)) := by
          rw [F.mul_comm (v1.val i)]
      _ = F.mul (F.mul (F.mul c (w1.val j1)) (F.inv (w2.val j1))) (v1.val i) :=
          (F.mul_assoc _ _ _).symm
  · apply Quot.sound
    refine ⟨F.mul (F.mul c (v1.val i1)) (F.inv (v2.val i1)),
      mul_ne_zero F (mul_ne_zero F hc hi1) (inv_ne_zero F hv2), fun j => ?_⟩
    have hij : F.mul (v2.val i1) (w2.val j) = F.mul c (F.mul (v1.val i1) (w1.val j)) := hrel (i1, j)
    have hmul := congrArg (fun t => F.mul (F.inv (v2.val i1)) t) hij
    rw [← F.mul_assoc (F.inv (v2.val i1)), inv_mul_cancel F hv2, F.one_mul] at hmul
    rw [hmul]
    calc F.mul (F.inv (v2.val i1)) (F.mul c (F.mul (v1.val i1) (w1.val j)))
        = F.mul (F.inv (v2.val i1)) (F.mul (F.mul c (v1.val i1)) (w1.val j)) := by
          rw [← F.mul_assoc c]
      _ = F.mul (F.mul (F.inv (v2.val i1)) (F.mul c (v1.val i1))) (w1.val j) :=
          (F.mul_assoc _ _ _).symm
      _ = F.mul (F.mul (F.mul c (v1.val i1)) (F.inv (v2.val i1))) (w1.val j) := by
          rw [F.mul_comm (F.inv (v2.val i1))]

private theorem segre_image_iff (p : ProjSpace F (Fin m × Fin n)) :
    (∃ x y, segre F x y = p) ↔ IsSegreLocus F p := by
  constructor
  · intro ⟨x, y, hxy⟩
    induction x using Quot.ind with
    | _ v =>
    induction y using Quot.ind with
    | _ w =>
    have hmk := hxy
    refine ⟨⟨kronVec F v.val w.val, kronVec_nonzero F v w⟩, hmk, fun i1 i2 j1 j2 => ?_⟩
    show F.mul (F.mul (v.val i1) (w.val j1)) (F.mul (v.val i2) (w.val j2)) =
      F.mul (F.mul (v.val i1) (w.val j2)) (F.mul (v.val i2) (w.val j1))
    rw [F.mul_assoc, ← F.mul_assoc (w.val j1), F.mul_comm (w.val j1) (v.val i2),
      F.mul_assoc (v.val i2), F.mul_comm (w.val j1) (w.val j2),
      ← F.mul_assoc (v.val i2), F.mul_comm (v.val i2) (w.val j2),
      F.mul_assoc (w.val j2), ← F.mul_assoc]
  · intro ⟨z, hzp, hminors⟩
    obtain ⟨⟨i0, j0⟩, hz0⟩ := z.nonzero
    let v : NZVec F (Fin m) := ⟨fun i => z.val (i, j0), ⟨i0, hz0⟩⟩
    let w : NZVec F (Fin n) := ⟨fun j => z.val (i0, j), ⟨j0, hz0⟩⟩
    refine ⟨Quot.mk (ProjRel F (Fin m)) v, Quot.mk (ProjRel F (Fin n)) w, ?_⟩
    rw [← hzp]
    apply Quot.sound
    refine ⟨F.inv (z.val (i0, j0)), inv_ne_zero F hz0, fun p => ?_⟩
    show z.val p = F.mul (F.inv (z.val (i0, j0))) (F.mul (z.val (p.1, j0)) (z.val (i0, p.2)))
    have hmin := hminors p.1 i0 j0 p.2
    rw [hmin, F.mul_comm (z.val (p.1, p.2)) (z.val (i0, j0)),
      ← F.mul_assoc, inv_mul_cancel F hz0, F.one_mul]

private def stdBasis {k : Nat} (i : Fin k) : Fin k → F.El :=
  fun a => if a = i then F.one else F.zero

private theorem stdBasis_nz {k : Nat} (i : Fin k) : ∃ a : Fin k, stdBasis F i a ≠ F.zero :=
  ⟨i, by show (if i = i then F.one else F.zero) ≠ F.zero; rw [if_pos rfl]; exact Ne.symm F.zero_ne_one⟩

private theorem stdBasis_galAct {k : Nat} (g : F.G) (i : Fin k) :
    galActVec F g (stdBasis F i) = stdBasis F i := by
  funext a
  show F.act g (if a = i then F.one else F.zero) = if a = i then F.one else F.zero
  by_cases h : a = i
  · rw [if_pos h, F.act_one_el]
  · rw [if_neg h, F.act_zero]

private theorem segre_linear_span (L : Fin m × Fin n → F.El)
    (hL : ∀ (v : Fin m → F.El) (w : Fin n → F.El),
      finSumProd F (fun p => F.mul (L p) (kronVec F v w p)) = F.zero) :
    ∀ p : Fin m × Fin n, L p = F.zero := by
  intro ⟨i, j⟩
  have h := hL (stdBasis F i) (stdBasis F j)
  have h1 : finSumProd F (fun p => F.mul (L p) (kronVec F (stdBasis F i) (stdBasis F j) p)) =
      L (i, j) := by
    have hcongr : FinIdx.sum F (fun p : Fin m × Fin n => F.mul (L p) (kronVec F (stdBasis F i) (stdBasis F j) p)) =
        FinIdx.sum F (fun p : Fin m × Fin n => if p = (i, j) then L p else F.zero) := by
      apply FinIdxLaw.sum_congr F
      intro p
      show F.mul (L p) (F.mul (if p.1 = i then F.one else F.zero) (if p.2 = j then F.one else F.zero)) =
        if p = (i, j) then L p else F.zero
      by_cases h1 : p.1 = i
      · by_cases h2 : p.2 = j
        · rw [if_pos h1, if_pos h2, if_pos (Prod.ext h1 h2), F.one_mul, mul_one]
        · rw [if_pos h1, if_neg h2, if_neg (fun hp => h2 (congrArg Prod.snd hp)), F.one_mul, mul_zero]
      · rw [if_neg h1, if_neg (fun hp => h1 (congrArg Prod.fst hp)), zero_mul, mul_zero]
    exact hcongr.trans (FinIdxLaw.sum_ite_eq F (i, j) L)
  rw [← h1]
  exact h

private theorem matVec_stdBasis_kron (T : Mat F (Fin m × Fin n)) (i : Fin m) (j : Fin n)
    (p : Fin m × Fin n) :
    matVec F T (kronVec F (stdBasis F i) (stdBasis F j)) p = T p (i, j) := by
  have h1 : matVec F T (kronVec F (stdBasis F i) (stdBasis F j)) p =
      FinIdx.sum F (fun q : Fin m × Fin n => if q = (i, j) then T p q else F.zero) := by
    apply FinIdxLaw.sum_congr F
    intro q
    show F.mul (T p q) (F.mul (if q.1 = i then F.one else F.zero) (if q.2 = j then F.one else F.zero)) =
      if q = (i, j) then T p q else F.zero
    by_cases h1 : q.1 = i
    · by_cases h2 : q.2 = j
      · rw [if_pos h1, if_pos h2, if_pos (Prod.ext h1 h2), F.one_mul, mul_one]
      · rw [if_pos h1, if_neg h2, if_neg (fun hp => h2 (congrArg Prod.snd hp)), F.one_mul, mul_zero]
    · rw [if_neg h1, if_neg (fun hp => h1 (congrArg Prod.fst hp)), zero_mul, mul_zero]
  rw [h1]
  exact FinIdxLaw.sum_ite_eq F (i, j) (fun q => T p q)

private def pairVec {k : Nat} (a b : Fin k) : Fin k → F.El :=
  fun x => if x = a then F.one else if x = b then F.one else F.zero

private theorem pairVec_nz {k : Nat} (a b : Fin k) : ∃ x : Fin k, pairVec F a b x ≠ F.zero :=
  ⟨a, by show (if a = a then F.one else if a = b then F.one else F.zero) ≠ F.zero
         rw [if_pos rfl]; exact Ne.symm F.zero_ne_one⟩

private theorem pairVec_galAct {k : Nat} (g : F.G) (a b : Fin k) :
    galActVec F g (pairVec F a b) = pairVec F a b := by
  funext x
  show F.act g (if x = a then F.one else if x = b then F.one else F.zero) =
    if x = a then F.one else if x = b then F.one else F.zero
  by_cases ha : x = a
  · rw [if_pos ha, F.act_one_el]
  · rw [if_neg ha]
    by_cases hb : x = b
    · rw [if_pos hb, F.act_one_el]
    · rw [if_neg hb, F.act_zero]

private theorem segre_unique_cocycle (hm : 0 < m) (hn : 0 < n)
    (c1 : PGLCocycle F (Fin m)) (c2 : PGLCocycle F (Fin n))
    (c : PGLCocycle F (Fin m × Fin n))
    (heq : ∀ g x y, segre F (twistedAct F c1 g x) (twistedAct F c2 g y) =
      twistedAct F c g (segre F x y)) :
    ∀ g, PGLRel F (c.val g) ((kronCocycle F c1 c2).val g) := by
  intro g
  let A := c.val g
  let B := (kronCocycle F c1 c2).val g
  let T : Mat F (Fin m × Fin n) := matMul F A.inv B.mat
  have hT_segre : ∀ (v : NZVec F (Fin m)) (w : NZVec F (Fin n)),
      galActVec F g v.val = v.val → galActVec F g w.val = w.val →
      ∃ lam : F.El, lam ≠ F.zero ∧
        ∀ p, matVec F T (kronVec F v.val w.val) p = F.mul lam (kronVec F v.val w.val p) := by
    intro v w hgv hgw
    have h1 : twistedAct F (kronCocycle F c1 c2) g
        (segre F (Quot.mk (ProjRel F (Fin m)) v) (Quot.mk (ProjRel F (Fin n)) w)) =
        twistedAct F c g
        (segre F (Quot.mk (ProjRel F (Fin m)) v) (Quot.mk (ProjRel F (Fin n)) w)) :=
      (segre_equivariant F c1 c2 g (Quot.mk (ProjRel F (Fin m)) v) (Quot.mk (ProjRel F (Fin n)) w)).symm.trans
        (heq g (Quot.mk (ProjRel F (Fin m)) v) (Quot.mk (ProjRel F (Fin n)) w))
    obtain ⟨lam, hlam, hrel⟩ := quot_projRel_exact F h1.symm
    have hgv_kron : galActVec F g (kronVec F v.val w.val) = kronVec F v.val w.val := by
      rw [kronVec_galAct F, hgv, hgw]
    refine ⟨lam, hlam, fun p => ?_⟩
    have hvec : matVec F B.mat (kronVec F v.val w.val) =
        fun q => F.mul lam (matVec F A.mat (kronVec F v.val w.val) q) := by
      funext q
      have hq : matVec F B.mat (galActVec F g (kronVec F v.val w.val)) q =
          F.mul lam (matVec F A.mat (galActVec F g (kronVec F v.val w.val)) q) := hrel q
      rw [hgv_kron] at hq
      exact hq
    show matVec F (matMul F A.inv B.mat) (kronVec F v.val w.val) p =
      F.mul lam (kronVec F v.val w.val p)
    rw [matVec_matMul F, hvec, matVec_smulVec F, ← matVec_matMul F, A.inv_mul, matVec_id F]
  have hT_diag : ∀ (i : Fin m) (j : Fin n),
      T (i, j) (i, j) ≠ F.zero ∧ ∀ p, p ≠ (i, j) → T p (i, j) = F.zero := by
    intro i j
    obtain ⟨lam, hlam, hrel⟩ := hT_segre
      ⟨stdBasis F i, stdBasis_nz F i⟩ ⟨stdBasis F j, stdBasis_nz F j⟩
      (stdBasis_galAct F g i) (stdBasis_galAct F g j)
    have hdiag : T (i, j) (i, j) = lam := by
      have h0 := hrel (i, j)
      rw [matVec_stdBasis_kron F] at h0
      show T (i, j) (i, j) = lam
      rw [h0]
      show F.mul lam (F.mul (if i = i then F.one else F.zero) (if j = j then F.one else F.zero)) = lam
      rw [if_pos rfl, if_pos rfl, F.one_mul, mul_one]
    refine ⟨hdiag.symm ▸ hlam, fun p hp => ?_⟩
    have h0 := hrel p
    rw [matVec_stdBasis_kron F] at h0
    rw [h0]
    show F.mul lam (F.mul (if p.1 = i then F.one else F.zero) (if p.2 = j then F.one else F.zero)) = F.zero
    by_cases h1 : p.1 = i
    · have h2 : p.2 ≠ j := fun h2 => hp (Prod.ext h1 h2)
      rw [if_pos h1, if_neg h2, F.one_mul, mul_zero]
    · rw [if_neg h1, zero_mul, mul_zero]
  have hT_matVec : ∀ (v : Fin m × Fin n → F.El) (p : Fin m × Fin n),
      matVec F T v p = F.mul (T p p) (v p) := by
    intro v p
    show FinIdx.sum F (fun q => F.mul (T p q) (v q)) = F.mul (T p p) (v p)
    have h1 : FinIdx.sum F (fun q => F.mul (T p q) (v q)) =
        FinIdx.sum F (fun q => if q = p then F.mul (T p q) (v q) else F.zero) := by
      apply FinIdxLaw.sum_congr F
      intro q
      by_cases hqp : q = p
      · rw [if_pos hqp]
      · rw [if_neg hqp, (hT_diag q.1 q.2).2 p (Ne.symm hqp), zero_mul]
    rw [h1, FinIdxLaw.sum_ite_eq F p (fun q => F.mul (T p q) (v q))]
  let i0 : Fin m := ⟨0, hm⟩
  let j0 : Fin n := ⟨0, hn⟩
  have hrow : ∀ (i : Fin m) (j : Fin n), T (i, j) (i, j) = T (i0, j) (i0, j) := by
    intro i j
    by_cases hi : i = i0
    · rw [hi]
    · obtain ⟨lam, _, hrel⟩ := hT_segre
        ⟨pairVec F i i0, pairVec_nz F i i0⟩ ⟨stdBasis F j, stdBasis_nz F j⟩
        (pairVec_galAct F g i i0) (stdBasis_galAct F g j)
      have h1 := hrel (i, j)
      have h2 := hrel (i0, j)
      rw [hT_matVec] at h1 h2
      have hv1 : kronVec F (pairVec F i i0) (stdBasis F j) (i, j) = F.one := by
        show F.mul (if i = i then F.one else if i = i0 then F.one else F.zero)
          (if j = j then F.one else F.zero) = F.one
        rw [if_pos rfl, if_pos rfl, F.one_mul]
      have hv2 : kronVec F (pairVec F i i0) (stdBasis F j) (i0, j) = F.one := by
        show F.mul (if i0 = i then F.one else if i0 = i0 then F.one else F.zero)
          (if j = j then F.one else F.zero) = F.one
        rw [if_neg (Ne.symm hi), if_pos rfl, if_pos rfl, F.one_mul]
      rw [hv1, mul_one, mul_one] at h1
      rw [hv2, mul_one, mul_one] at h2
      exact h1.trans h2.symm
  have hcol : ∀ (j : Fin n), T (i0, j) (i0, j) = T (i0, j0) (i0, j0) := by
    intro j
    by_cases hj : j = j0
    · rw [hj]
    · obtain ⟨lam, _, hrel⟩ := hT_segre
        ⟨stdBasis F i0, stdBasis_nz F i0⟩ ⟨pairVec F j j0, pairVec_nz F j j0⟩
        (stdBasis_galAct F g i0) (pairVec_galAct F g j j0)
      have h1 := hrel (i0, j)
      have h2 := hrel (i0, j0)
      rw [hT_matVec] at h1 h2
      have hv1 : kronVec F (stdBasis F i0) (pairVec F j j0) (i0, j) = F.one := by
        show F.mul (if i0 = i0 then F.one else F.zero)
          (if j = j then F.one else if j = j0 then F.one else F.zero) = F.one
        rw [if_pos rfl, if_pos rfl, F.one_mul]
      have hv2 : kronVec F (stdBasis F i0) (pairVec F j j0) (i0, j0) = F.one := by
        show F.mul (if i0 = i0 then F.one else F.zero)
          (if j0 = j then F.one else if j0 = j0 then F.one else F.zero) = F.one
        rw [if_pos rfl, if_neg (Ne.symm hj), if_pos rfl, F.one_mul]
      rw [hv1, mul_one, mul_one] at h1
      rw [hv2, mul_one, mul_one] at h2
      exact h1.trans h2.symm
  let lam := T (i0, j0) (i0, j0)
  have hlam : lam ≠ F.zero := (hT_diag i0 j0).1
  have hT_eq : T = smulMat F lam (matId F (Fin m × Fin n)) := by
    funext p q
    show T p q = F.mul lam (if p = q then F.one else F.zero)
    by_cases hpq : p = q
    · rw [hpq, if_pos rfl, mul_one]
      exact (hrow q.1 q.2).trans (hcol q.2)
    · rw [if_neg hpq, mul_zero]
      exact (hT_diag q.1 q.2).2 p hpq
  refine ⟨lam, hlam, ?_⟩
  have hB : matMul F A.mat T = B.mat := by
    show matMul F A.mat (matMul F A.inv B.mat) = B.mat
    rw [← matMul_assoc F, A.mul_inv, matMul_id_left F]
  rw [← hB, hT_eq, matMul_smul_right F, matMul_id_right F]

private theorem leftIdeal_kron
    (v : NZVec F (Fin m)) (w : NZVec F (Fin n))
    (X : Mat F (Fin m)) (Y : Mat F (Fin n))
    (hX : LeftIdealOfVec F v X) (hY : LeftIdealOfVec F w Y) :
    ∃ u : Fin m × Fin n → F.El,
      ∀ p q, kronMat F X Y p q = F.mul (u p) (kronVec F v.val w.val q) := by
  obtain ⟨u1, hu1⟩ := hX
  obtain ⟨u2, hu2⟩ := hY
  refine ⟨fun p => F.mul (u1 p.1) (u2 p.2), fun p q => ?_⟩
  show F.mul (X p.1 q.1) (Y p.2 q.2) = F.mul (F.mul (u1 p.1) (u2 p.2)) (F.mul (v.val q.1) (w.val q.2))
  rw [hu1 p.1 q.1, hu2 p.2 q.2, F.mul_assoc, ← F.mul_assoc (v.val q.1),
    F.mul_comm (v.val q.1) (u2 p.2), F.mul_assoc (u2 p.2), ← F.mul_assoc]

end KroneckerAndSegre

private theorem main_proof :
    ∀ (F : GaloisField) (m n : Nat), 0 < m → 0 < n →
      ∃ (kronCocycle : PGLCocycle F (Fin m) → PGLCocycle F (Fin n) → PGLCocycle F (Fin m × Fin n))
        (act1 : PGLCocycle F (Fin m) → F.G → ProjSpace F (Fin m) → ProjSpace F (Fin m))
        (act2 : PGLCocycle F (Fin n) → F.G → ProjSpace F (Fin n) → ProjSpace F (Fin n))
        (act12 : PGLCocycle F (Fin m × Fin n) → F.G →
          ProjSpace F (Fin m × Fin n) → ProjSpace F (Fin m × Fin n))
        (segre : ProjSpace F (Fin m) → ProjSpace F (Fin n) → ProjSpace F (Fin m × Fin n)),
        (∀ c1 c1' c2 c2',
          Cohomologous F c1 c1' → Cohomologous F c2 c2' →
          Cohomologous F (kronCocycle c1 c2) (kronCocycle c1' c2')) ∧
        (∀ c g h x,
          act1 c F.gOne x = x ∧ act1 c (F.gMul g h) x = act1 c g (act1 c h x)) ∧
        (∀ c g h y,
          act2 c F.gOne y = y ∧ act2 c (F.gMul g h) y = act2 c g (act2 c h y)) ∧
        (∀ c g h p,
          act12 c F.gOne p = p ∧ act12 c (F.gMul g h) p = act12 c g (act12 c h p)) ∧
        (∀ c1 c2 g x y,
          segre (act1 c1 g x) (act2 c2 g y) = act12 (kronCocycle c1 c2) g (segre x y)) ∧
        (∀ x1 y1 x2 y2, segre x1 y1 = segre x2 y2 → x1 = x2 ∧ y1 = y2) ∧
        (∀ p, (∃ x y, segre x y = p) ↔ IsSegreLocus F p) ∧
        (∀ L : Fin m × Fin n → F.El,
          (∀ (v : Fin m → F.El) (w : Fin n → F.El),
            finSumProd F (fun p => F.mul (L p) (kronVec F v w p)) = F.zero) →
          ∀ p, L p = F.zero) ∧
        (∀ c1 c2 (c : PGLCocycle F (Fin m × Fin n)),
          (∀ g x y, segre (act1 c1 g x) (act2 c2 g y) = act12 c g (segre x y)) →
          ∀ g, PGLRel F (c.val g) ((kronCocycle c1 c2).val g)) ∧
        (∀ (v : NZVec F (Fin m)) (w : NZVec F (Fin n))
           (X : Mat F (Fin m)) (Y : Mat F (Fin n)),
          LeftIdealOfVec F v X → LeftIdealOfVec F w Y →
          ∃ u : Fin m × Fin n → F.El,
            ∀ p q, kronMat F X Y p q = F.mul (u p) (kronVec F v.val w.val q)) :=
  fun F _ _ hm hn =>
    ⟨kronCocycle F, twistedAct F, twistedAct F, twistedAct F, segre F,
      kronCocycle_cohomologous F,
      fun c g h x => ⟨twistedAct_one F c x, twistedAct_mul F c g h x⟩,
      fun c g h y => ⟨twistedAct_one F c y, twistedAct_mul F c g h y⟩,
      fun c g h p => ⟨twistedAct_one F c p, twistedAct_mul F c g h p⟩,
      segre_equivariant F,
      fun x1 y1 x2 y2 h => segre_injective F x1 x2 y1 y2 h,
      segre_image_iff F,
      segre_linear_span F,
      segre_unique_cocycle F hm hn,
      leftIdeal_kron F⟩

end OMA.S_mo_126889

theorem OMA.solution : type_of% @OMA.S_mo_126889.main :=
  OMA.S_mo_126889.main_proof
