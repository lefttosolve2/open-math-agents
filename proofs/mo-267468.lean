import OMAStatements.S_mo_267468

namespace OMA.X_mo_267468

open OMA.S_mo_267468 Matrix Polynomial

abbrev A := ℚ[X]
abbrev B := Matrix (Fin 2) (Fin 2) A

noncomputable def twist (i : Fin 2) : A ≃ₐ[ℚ] A :=
  if i = 0 then AlgEquiv.refl else Polynomial.taylorEquiv 1

noncomputable def embedding : A →+* B :=
  (Matrix.diagonalRingHom _ _).comp
    { toFun := fun x i => twist i x
      map_one' := by funext i; exact map_one (twist i)
      map_zero' := by funext i; exact map_zero (twist i)
      map_add' := by intro a b; funext i; exact map_add (twist i) a b
      map_mul' := by intro a b; funext i; exact map_mul (twist i) a b }

lemma embedding_apply (a : A) :
    embedding a = Matrix.diagonal (fun i => twist i a) := rfl

lemma entry_zero (a : A) : embedding a 0 0 = a := by
  simp [embedding_apply, twist]

lemma embedding_injective : Function.Injective embedding := by
  intro a b h
  simpa only [entry_zero] using congrArg (fun M : B => M 0 0) h

noncomputable def S : Subring B := embedding.range

noncomputable def toS : A ≃+* S :=
  RingEquiv.ofBijective embedding.rangeRestrict
    ⟨fun _ _ h => embedding_injective (congrArg Subtype.val h),
      embedding.rangeRestrict_surjective⟩

lemma coe_toS (a : A) : ((toS a : S) : B) = embedding a := rfl

noncomputable def evalS : S →+* ℚ :=
  (Polynomial.evalRingHom 0).comp toS.symm.toRingHom

noncomputable def q : TwoSidedIdeal S := TwoSidedIdeal.ker evalS

lemma ker_prime {T K : Type*} [Ring T] [Ring K] [IsDomain K] (f : T →+* K) :
    IsPrimeTS (TwoSidedIdeal.ker f) := by
  refine ⟨?_, ?_⟩
  · intro h
    have h1 : (1 : T) ∈ TwoSidedIdeal.ker f := h ▸ TwoSidedIdeal.mem_top T
    simp [TwoSidedIdeal.mem_ker] at h1
  · intro a b h
    have hh := (TwoSidedIdeal.mem_ker f).mp (h 1)
    simpa [TwoSidedIdeal.mem_ker] using hh

lemma matrix_prime : IsPrimeTS (⊥ : TwoSidedIdeal B) := by
  refine ⟨bot_ne_top, ?_⟩
  intro a b h
  by_contra! hn
  obtain ⟨j, i, ha⟩ : ∃ j i, a j i ≠ 0 := by
    by_contra! han
    exact hn.1 ((TwoSidedIdeal.mem_bot B).mpr (Matrix.ext han))
  obtain ⟨k, l, hb⟩ : ∃ k l, b k l ≠ 0 := by
    by_contra! hbn
    exact hn.2 ((TwoSidedIdeal.mem_bot B).mpr (Matrix.ext hbn))
  have hz := (TwoSidedIdeal.mem_bot B).mp (h (Matrix.single i k 1))
  have hentry := congrArg (fun M : B => M j l) hz
  change (a * (Matrix.single i k 1 : B) * b : B) j l = 0 at hentry
  rw [Matrix.mul_apply, Finset.sum_eq_single k] at hentry
  · simp [ha, hb] at hentry
  · intro t _ htk
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ htk, zero_mul]
  · simp

def indices : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv

noncomputable def unit (i j : Fin 2) : B := Matrix.single i j 1

noncomputable def basis (k : Fin 4) : B := unit (indices.symm k).1 (indices.symm k).2

lemma expand (left : Bool) (c : Fin 4 → S) (i j : Fin 2) :
    (∑ k, if left then (c k : B) * basis k else basis k * (c k : B)) i j =
      twist (if left then i else j) (toS.symm (c (indices (i,j)))) := by
  have hcoe (k : Fin 4) : (c k : B) = embedding (toS.symm (c k)) := by
    rw [← coe_toS, RingEquiv.apply_symm_apply]
  rw [Matrix.sum_apply, Finset.sum_eq_single (indices (i,j))]
  · cases left <;>
      simp [basis, unit, hcoe, embedding_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  · intro k _ hk
    have hpair : indices.symm k ≠ (i,j) := by
      intro h
      apply hk
      rw [← h, Equiv.apply_symm_apply]
    have hsingle : unit (indices.symm k).1 (indices.symm k).2 i j = 0 :=
      Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hpair (Prod.ext h.1 h.2))
    cases left <;> simp [basis, hcoe, embedding_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, hsingle]
  · simp

lemma free (left : Bool) (M : B) :
    ∃! c : Fin 4 → S, M = ∑ k, if left then (c k : B) * basis k else basis k * (c k : B) := by
  let coeff (k : Fin 4) : S := toS ((twist (if left then (indices.symm k).1
    else (indices.symm k).2)).symm (M (indices.symm k).1 (indices.symm k).2))
  have entry (i j : Fin 2) :
      twist (if left then i else j) (toS.symm (coeff (indices (i,j)))) = M i j := by
    simp [coeff]
  refine ⟨coeff, Matrix.ext (fun i j => ((expand left coeff i j).trans (entry i j)).symm), ?_⟩
  intro c hc
  funext k
  obtain ⟨⟨i,j⟩, rfl⟩ := indices.surjective k
  apply toS.symm.injective
  apply (twist (if left then i else j)).injective
  rw [entry, ← expand left c i j, ← hc]

lemma freeLeft : FreeLeft S := ⟨4, basis, fun M => free true M⟩
lemma freeRight : FreeRight S := ⟨4, basis, fun M => free false M⟩

def transposeOpp : B ≃+* Bᵐᵒᵖ where
  toFun M := MulOpposite.op M.transpose
  invFun M := M.unop.transpose
  left_inv M := Matrix.transpose_transpose M
  right_inv M := by simp
  map_mul' M N := by simp [Matrix.transpose_mul]
  map_add' M N := by simp

def polyOpp : A ≃+* Aᵐᵒᵖ where
  toEquiv := MulOpposite.opEquiv
  map_mul' x y := by exact congrArg MulOpposite.op (mul_comm x y)
  map_add' _ _ := rfl

lemma noethB : IsNoetherianRing B := IsNoetherianRing.of_finite A B

noncomputable def scalar : AddSubgroup B := (algebraMap A B).range.toAddSubgroup

lemma scalar_comm (M N : B) (hM : M ∈ scalar) : M * N = N * M := by
  obtain ⟨a, rfl⟩ := hM
  exact Algebra.commutes a N

noncomputable def filtration (n : ℕ) : AddSubgroup B := if n = 0 then scalar else ⊤

lemma filtered : IsAlmostCommFiltration filtration := by
  refine ⟨?_, ?_, ?_, fun M => ⟨1, by simp [filtration]⟩, ?_⟩
  · intro i j hij
    by_cases hj : j = 0
    · have hi : i = 0 := by omega
      simp [hi, hj]
    · simp [filtration, hj]
  · exact show (1 : B) ∈ scalar from ⟨1, map_one _⟩
  · intro i j a b ha hb
    by_cases hij : i + j = 0
    · have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      have hai : a ∈ (algebraMap A B).range := by simpa [filtration, hi, scalar] using ha
      have hbj : b ∈ (algebraMap A B).range := by simpa [filtration, hj, scalar] using hb
      rw [filtration, if_pos hij]
      exact (algebraMap A B).range.mul_mem hai hbj
    · simp only [filtration, hij, if_false, AddSubgroup.mem_top]
  · intro i j a b ha hb
    by_cases hi : i = 0
    · rw [scalar_comm a b (by simpa [filtration, hi] using ha), sub_self]
      exact AddSubgroup.zero_mem _
    by_cases hj : j = 0
    · rw [scalar_comm b a (by simpa [filtration, hj] using hb), sub_self]
      exact AddSubgroup.zero_mem _
    have h₁ : i + j ≠ 0 := by omega
    have h₂ : i + j - 1 ≠ 0 := by omega
    simp only [h₁, h₂, filtration, if_false, AddSubgroup.mem_top]

lemma no_goingUp : ¬ GoingUp S := by
  intro h
  have hq := ker_prime evalS
  have hp : IsPrimeTS (⊥ : TwoSidedIdeal S) := by
    have hh := ker_prime toS.symm.toRingHom
    rw [(TwoSidedIdeal.ker_eq_bot toS.symm.toRingHom).mpr toS.symm.injective] at hh
    exact hh
  have hlie : LiesOver S (⊥ : TwoSidedIdeal B) ⊥ := by
    intro x
    rw [TwoSidedIdeal.mem_bot, TwoSidedIdeal.mem_bot]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  obtain ⟨Q, hQ, _, hcon⟩ := h ⊥ q hp hq bot_le ⊥ matrix_prime hlie
  let t : S := toS Polynomial.X
  have ht : t ∈ q := by
    simp [q, t, evalS, TwoSidedIdeal.mem_ker]
  have hQt : embedding Polynomial.X ∈ Q := by
    rw [← coe_toS]
    exact (hcon t).mpr ht
  have h0 (i : Fin 2) : Matrix.single i i (Polynomial.X : A) ∈ Q := by
    have hm := Q.mul_mem_right _ (unit 0 i) (Q.mul_mem_left (unit i 0) _ hQt)
    simpa [unit, entry_zero] using hm
  have h1 (i : Fin 2) : Matrix.single i i ((Polynomial.X : A) + 1) ∈ Q := by
    have hm := Q.mul_mem_right _ (unit 1 i) (Q.mul_mem_left (unit i 1) _ hQt)
    have he : twist 1 (Polynomial.X : A) = Polynomial.X + 1 := by
      change (if (1 : Fin 2) = 0 then AlgEquiv.refl else Polynomial.taylorEquiv 1)
        (Polynomial.X : A) = _
      rw [if_neg (by decide : (1 : Fin 2) ≠ 0)]
      change Polynomial.taylor (1 : ℚ) Polynomial.X = _
      simp [Polynomial.taylor_X]
    simpa [unit, embedding_apply, he] using hm
  have hunit (i : Fin 2) : unit i i ∈ Q := by
    have hm := Q.sub_mem (h1 i) (h0 i)
    change Matrix.single i i 1 ∈ Q
    change Matrix.singleAddMonoidHom i i (1 : A) ∈ Q
    rw [← add_sub_cancel_left (Polynomial.X : A) 1, map_sub]
    exact hm
  have hid : unit 0 0 + unit 1 1 = (1 : B) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unit, Matrix.single]
  exact hQ.1 ((TwoSidedIdeal.one_mem_iff Q).mp (hid ▸ Q.add_mem (hunit 0) (hunit 1)))

end OMA.X_mo_267468

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_267468.main) := by
  open OMA.X_mo_267468 in
  intro h
  let : IsNoetherianRing B := noethB
  let : IsNoetherianRing Aᵐᵒᵖ := isNoetherianRing_of_ringEquiv A polyOpp
  exact no_goingUp (h B S noethB (isNoetherianRing_of_ringEquiv B transposeOpp)
    (isNoetherianRing_of_ringEquiv A toS)
    (isNoetherianRing_of_ringEquiv Aᵐᵒᵖ toS.op) freeLeft freeRight ⟨filtration, filtered⟩)
