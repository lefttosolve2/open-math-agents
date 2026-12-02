import OMAStatements.S_mo_338730

/-!
# A rank bound for the successive second occurrences in a word

Source: https://mathoverflow.net/questions/338730/words-and-ranks (Problem 2).
Credit: @PEIWEIWU-AYS. Developed with Codex.

The antisymmetric part of the interval-count matrix is twice a difference of two order
matrices. Inverting their unitriangular translates turns this difference into the difference
of two directed path matrices. Few independent columns then imply few breaks between
consecutive second occurrences. A word is recovered from its endpoint masks and the values
at its breaks. We also give an explicit family of factorial size, which shows why the two
parameters in the estimate matter. Related signed-word estimates appear in section 7 of
Helfgott and Radziwiłł, Expansion, divisibility and parity (https://arxiv.org/abs/2103.06853).
-/


namespace OMA.S_mo_338730

private def fpos {n : ℕ} (m : ℕ) (i : Fin n) : ℕ :=
  if i.val < m then i.val else 2*i.val

private def spos {m n : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin n) : ℕ :=
  if h : i.val < m then m + (σ ⟨i.val,h⟩).val else 2*i.val+1

private theorem fpos_mono {m n : ℕ} : StrictMono (@fpos n m) := by
  intro i j hij
  change i.val < j.val at hij
  unfold fpos
  split_ifs <;> omega

private theorem spos_inj {m n : ℕ} (σ : Equiv.Perm (Fin m)) :
    Function.Injective (@spos m n σ) := by
  intro i j eq
  apply Fin.ext
  unfold spos at eq
  split_ifs at eq with hi hj hj
  · have : σ ⟨i.val, hi⟩ = σ ⟨j.val,hj⟩ := Fin.ext (by omega)
    exact congrArg (fun t : Fin m => t.val) (σ.injective this)
  · have := (σ ⟨i.val,hi⟩).isLt
    omega
  · have := (σ ⟨j.val,hj⟩).isLt
    omega
  · omega

private theorem sep {m n : ℕ} (σ : Equiv.Perm (Fin m)) (i j : Fin n) :
    fpos m i ≠ spos σ j := by
  unfold fpos spos
  split_ifs with hi hj hj
  · omega
  · omega
  · have := (σ ⟨j.val,hj⟩).isLt
    omega
  · omega

private theorem endpoints_lt {m n : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin n) :
    fpos m i < spos σ i := by
  unfold fpos spos
  split_ifs <;> omega

private theorem spos_lt {m n : ℕ} (hm : m ≤ n) (σ : Equiv.Perm (Fin m)) (i : Fin n) :
    spos σ i < 2*n := by
  unfold spos
  split_ifs with hi
  · have := (σ ⟨i.val,hi⟩).isLt
    omega
  · omega

def permWord {m n : ℕ} (hm : m ≤ n) (σ : Equiv.Perm (Fin m)) : Word n := by
  let f (i : Fin n) : Fin (2*n) := ⟨fpos m i, (endpoints_lt σ i).trans (spos_lt hm σ i)⟩
  let s (i : Fin n) : Fin (2*n) := ⟨spos σ i, spos_lt hm σ i⟩
  refine ⟨(f,s), fun _ _ h => fpos_mono h, endpoints_lt σ, ?_⟩
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp [two_mul]⟩
  intro x y eq
  cases x with
  | inl i =>
    cases y with
    | inl j => exact congrArg Sum.inl (fpos_mono.injective (congrArg Fin.val eq))
    | inr j => exact (sep σ i j (congrArg Fin.val eq)).elim
  | inr i =>
    cases y with
    | inl j => exact (sep σ j i (congrArg Fin.val eq.symm)).elim
    | inr j => exact congrArg Sum.inr (spos_inj σ (congrArg Fin.val eq))

private theorem matrix_formula {m n : ℕ} (hm : m ≤ n) (σ : Equiv.Perm (Fin m)) (i j : Fin n) :
    matrix (permWord hm σ) i j =
      (if fpos m i < fpos m j ∧ fpos m j < spos σ i then 1 else 0) +
      (if fpos m i < spos σ j ∧ spos σ j < spos σ i then 1 else 0) := by rfl

private theorem padded_row {m n : ℕ} (hm : m ≤ n) (σ : Equiv.Perm (Fin m)) (i j : Fin n)
    (hi : ¬ i.val < m) : matrix (permWord hm σ) i j = 0 := by
  rw [matrix_formula]
  have hleft : fpos m i = 2*i.val := if_neg hi
  have hright : spos σ i = 2*i.val+1 := dif_neg hi
  rw [hleft,hright]
  split_ifs <;> omega

private theorem padded_col {m n : ℕ} (hm : m ≤ n) (σ : Equiv.Perm (Fin m)) (i j : Fin n)
    (hj : ¬ j.val < m) : matrix (permWord hm σ) i j = 0 := by
  by_cases hi : i.val < m
  · rw [matrix_formula]
    have e : spos σ i < 2*m := by
      have := (σ ⟨i.val,hi⟩).isLt
      simp only [spos,dif_pos hi]
      omega
    have hleft : fpos m j = 2*j.val := if_neg hj
    have hright : spos σ j = 2*j.val+1 := dif_neg hj
    rw [hleft,hright]
    split_ifs <;> omega
  · exact padded_row hm σ _ _ hi

theorem permWord_small {m n : ℕ} (hm : m ≤ n) (σ : Equiv.Perm (Fin m)) :
    Small (permWord hm σ) m := by
  intro r I J hsep hdet
  have hi : ∀ a, (I a).val < m := by
    intro a
    by_contra bad
    apply hdet (Matrix.det_eq_zero_of_row_eq_zero a ?_)
    intro b
    exact padded_row hm σ _ _ bad
  have hj : ∀ b, (J b).val < m := by
    intro b
    by_contra bad
    apply hdet (Matrix.det_eq_zero_of_column_eq_zero b ?_)
    intro a
    exact padded_col hm σ _ _ bad
  let f : Fin r ⊕ Fin r → Fin m :=
    Sum.elim (fun a => ⟨(I a).val, hi a⟩) (fun b => ⟨(J b).val, hj b⟩)
  have hf : Function.Injective f := by
    intro x y h
    cases x with
    | inl a =>
      cases y with
      | inl b => exact congrArg Sum.inl (I.injective (Fin.ext (congrArg (fun t : Fin m => t.val) h)))
      | inr b => exact (hsep a b (Fin.ext (congrArg (fun t : Fin m => t.val) h))).elim
    | inr a =>
      cases y with
      | inl b => exact (hsep b a (Fin.ext (congrArg (fun t : Fin m => t.val) h.symm))).elim
      | inr b => exact congrArg Sum.inr (J.injective (Fin.ext (congrArg (fun t : Fin m => t.val) h)))
  simpa [two_mul] using Fintype.card_le_of_injective f hf

theorem permWord_injective {m n : ℕ} (hm : m ≤ n) :
    Function.Injective (permWord hm) := by
  intro σ τ eq
  apply Equiv.ext
  intro i
  let j : Fin n := ⟨i.val,lt_of_lt_of_le i.isLt hm⟩
  have hj : j.val < m := i.isLt
  have h := congrArg (fun w : Word n => (w.1.2 j).val) eq
  change spos σ j = spos τ j at h
  simp only [spos, dif_pos hj] at h
  apply Fin.ext
  exact Nat.add_left_cancel h

def wordFamily {m n : ℕ} (hm : m ≤ n) :
    Equiv.Perm (Fin m) ↪ {w : Word n // Small w m} where
  toFun σ := ⟨permWord hm σ, permWord_small hm σ⟩
  inj' _ _ e := permWord_injective hm (congrArg Subtype.val e)

theorem factorial_le_count {m n : ℕ} (hm : m ≤ n) :
    m.factorial ≤ Nat.card {w : Word n // Small w m} := by
  have h := Nat.card_le_card_of_injective (wordFamily hm) (wordFamily hm).injective
  simpa [Nat.card_perm, Fintype.card_perm] using h

end OMA.S_mo_338730


namespace OffDiagonal
open Matrix

variable {V K : Type*} [Fintype V] [Field K] {r : ℕ}

def border (A : Matrix V V K) (I J : Fin r → V) (u v : V) :
    Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) K :=
  fromBlocks (A.submatrix I J) (fun i _ => A (I i) v)
    (fun _ j => A u (J j)) (fun _ _ => A u v)

theorem completion_of_maximal_pivot
    (A : Matrix V V K) (I J : Fin r ↪ V)
    (hp : (A.submatrix I J).det ≠ 0)
    (hm : ∀ u v, u ∉ Set.range J → v ∉ Set.range I → u ≠ v →
      (border A I J u v).det = 0) :
    ∃ T : Matrix V V K, (∀ u v, u ≠ v → T u v = A u v) ∧ T.rank ≤ 3 * r := by
  classical
  let D := A.submatrix I J
  have hD : D.det ≠ 0 := hp
  letI : Invertible D :=
    ((Matrix.isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr hD)).invertible
  let P : Matrix V (Fin r) K := (A.submatrix id J) * ⅟D
  let Q : Matrix (Fin r) V K := A.submatrix I id
  let E := A - P * Q
  have he (u v) (hu : u ∉ Set.range J) (hv : v ∉ Set.range I) (hne : u ≠ v) :
      E u v = 0 := by
    let B : Matrix (Fin r) Unit K := fun i _ => A (I i) v
    let C : Matrix Unit (Fin r) K := fun _ j => A u (J j)
    let F : Matrix Unit Unit K := fun _ _ => A u v
    have h : D.det * (F - C * ⅟D * B).det = 0 :=
      (det_fromBlocks₁₁ D B C F).symm.trans (hm u v hu hv hne)
    have h' := (mul_eq_zero.mp h).resolve_left hD
    rw [Matrix.det_unique] at h'
    change A u v - ∑ k, (∑ l, A u (J l) * (⅟D) l k) * A (I k) v = 0
    exact h'
  let U : Matrix V (Fin r) K := fun u i => if J i = u then 1 else 0
  let Y : Matrix (Fin r) V K := fun i v => E (J i) v
  let W : Matrix V (Fin r) K := fun u i =>
    if u ∈ Set.range J then 0 else E u (I i)
  let Z : Matrix (Fin r) V K := fun i v => if I i = v then 1 else 0
  let L : Matrix V (Fin r ⊕ (Fin r ⊕ Fin r)) K :=
    fun u => Sum.elim (P u) (Sum.elim (U u) (W u))
  let R : Matrix (Fin r ⊕ (Fin r ⊕ Fin r)) V K :=
    Sum.elim Q (Sum.elim Y Z)
  refine ⟨L * R, ?_, ?_⟩
  · intro u v hne
    have hsum : (L * R) u v = (P * Q) u v + ((U * Y) u v + (W * Z) u v) := by
      simp only [Matrix.mul_apply, Fintype.sum_sum_type]
      rfl
    rw [hsum]
    have hsplit : (U * Y) u v + (W * Z) u v = E u v := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      by_cases hu : u ∈ Set.range J
      · obtain ⟨i, rfl⟩ := hu
        have hJ (j : Fin r) : (J j = J i) ↔ j = i := J.injective.eq_iff
        have hmj : J i ∈ Set.range J := ⟨i,rfl⟩
        simp only [U,W,Y,Z,hJ,hmj,if_true,zero_mul,Finset.sum_const_zero,add_zero,ite_mul,one_mul]
        simp
      · have hU (j : Fin r) : J j ≠ u := fun h => hu ⟨j,h⟩
        by_cases hv : v ∈ Set.range I
        · obtain ⟨i, rfl⟩ := hv
          have hI (j : Fin r) : I j = I i ↔ j = i := I.injective.eq_iff
          simp only [U, W, Y, Z, hU, hu, hI, if_false, zero_mul, Finset.sum_const_zero, zero_add, mul_ite, mul_one, mul_zero]
          simp
        · have hZ (j : Fin r) : I j ≠ v := fun h => hv ⟨j,h⟩
          simp only [U, W, Y, Z, hU, hZ, if_false, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, he u v hu hv hne]
    rw [hsplit]
    change (P * Q) u v + (A u v - (P * Q) u v) = _
    abel
  · refine (rank_mul_le_left L R).trans (L.rank_le_card_width.trans ?_)
    simp
    omega
end OffDiagonal

namespace OffDiagonal
open Matrix

variable {V K : Type*} [Fintype V] [Field K]

private theorem inj_rows {N : ℕ} (A : Matrix V V K) (I J : Fin N → V)
    (h : (A.submatrix I J).det ≠ 0) : Function.Injective I := by
  intro a b hab
  by_contra hn
  apply h (det_zero_of_row_eq hn ?_)
  funext z
  exact congrArg (fun x => A x (J z)) hab

private theorem inj_cols {N : ℕ} (A : Matrix V V K) (I J : Fin N → V)
    (h : (A.submatrix I J).det ≠ 0) : Function.Injective J := by
  intro a b hab
  by_contra hn
  apply h (det_zero_of_column_eq hn ?_)
  intro z
  exact congrArg (A (I z)) hab

/-- A diagonal completion, together with a disjoint nonsingular minor witnessing
at least one third of its rank. This includes the zero-minor case. -/
theorem exists_low_rank_completion (A : Matrix V V K) :
    ∃ r : ℕ, ∃ I J : Fin r ↪ V,
      (∀ i j, I i ≠ J j) ∧ (A.submatrix I J).det ≠ 0 ∧
      ∃ T : Matrix V V K, (∀ u v, u ≠ v → T u v = A u v) ∧ T.rank ≤ 3 * r := by
  classical
  let P (k : ℕ) : Prop := ∃ I J : Fin k → V,
    (∀ i j, I i ≠ J j) ∧ (A.submatrix I J).det ≠ 0
  have h0 : P 0 := ⟨Fin.elim0, Fin.elim0, fun i => i.elim0,
    by simp [Matrix.det_isEmpty]⟩
  let r := Nat.findGreatest P (Fintype.card V)
  obtain ⟨i, j, dis, nz⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le _) h0
  let I : Fin r ↪ V := ⟨i, inj_rows A i j nz⟩
  let J : Fin r ↪ V := ⟨j, inj_cols A i j nz⟩
  refine ⟨r, I, J, dis, nz, completion_of_maximal_pivot A I J nz ?_⟩
  intro u v hu hv huv
  by_contra hn
  let ix : Fin r ⊕ Unit → V := Sum.elim I (fun _ => u)
  let jx : Fin r ⊕ Unit → V := Sum.elim J (fun _ => v)
  have hborder : A.submatrix ix jx = border A I J u v := by
    ext a b
    cases a <;> cases b <;> rfl
  let e : Fin (r + 1) ≃ Fin r ⊕ Unit :=
    (Fintype.equivFinOfCardEq (show Fintype.card (Fin r ⊕ Unit) = r + 1 by simp)).symm
  have hn' : (A.submatrix (ix ∘ e) (jx ∘ e)).det ≠ 0 := by
    change ((A.submatrix ix jx).submatrix e e).det ≠ 0
    simpa only [det_submatrix_equiv_self, hborder] using hn
  have hp : P (r+1) := by
    refine ⟨ix ∘ e, jx ∘ e, ?_, hn'⟩
    intro a b
    change ix (e a) ≠ jx (e b)
    generalize e a = a' ; generalize e b = b'
    cases a' with
    | inl a =>
      cases b' with
      | inl b => exact dis a b
      | inr b => exact fun h => hv ⟨a,h⟩
    | inr a =>
      cases b' with
      | inl b => exact fun h => hu ⟨b,h.symm⟩
      | inr b => exact huv
  have hb : r+1 ≤ Fintype.card V := by
    simpa using Fintype.card_le_of_injective (ix ∘ e)
      (inj_rows A (ix ∘ e) (jx ∘ e) hn')
  have : r+1 ≤ r := Nat.le_findGreatest hb hp
  omega

end OffDiagonal


namespace OMA.S_mo_338730
open Matrix

/-- Strict order, and the edges joining consecutive positions. -/
def orderMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := fun i j => if i < j then 1 else 0
def pathMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := fun i j => if i.val+1 = j.val then 1 else 0

private theorem triangle_entry {n : ℕ} (i j : Fin n) :
    ((1 : Matrix (Fin n) (Fin n) ℚ) + orderMatrix n) i j = if i ≤ j then 1 else 0 := by
  simp only [Matrix.add_apply, Matrix.one_apply, orderMatrix]
  split_ifs <;> simp_all <;> omega

theorem path_times_triangle (n : ℕ) :
    pathMatrix n * (1 + orderMatrix n) = orderMatrix n := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [triangle_entry, pathMatrix, orderMatrix]
  by_cases hij : i < j
  · rw [if_pos hij]
    let k : Fin n := ⟨i.val+1, by have := j.isLt; change i.val < j.val at hij; omega⟩
    rw [Finset.sum_eq_single k]
    · have hk : i.val+1 = k.val := rfl
      have hkj : k ≤ j := hij
      simp [hk,hkj]
    · intro a _ h
      have hn : i.val+1 ≠ a.val := fun eq => h (Fin.ext eq.symm)
      simp [hn]
    · simp
  · rw [if_neg hij]
    apply Finset.sum_eq_zero
    intro k _
    by_cases he : i.val+1 = k.val
    · have hnot : ¬ k ≤ j := by change ¬ k.val ≤ j.val; change ¬ i.val < j.val at hij; omega
      simp [hnot]
    · simp [he]

theorem path_inverse (n : ℕ) :
    (1-pathMatrix n) * (1+orderMatrix n) = 1 := by
  rw [sub_mul,one_mul,path_times_triangle,add_sub_cancel_right]

/-- Passing from the difference between the two linear orders to the difference
between their directed paths preserves rank. -/
theorem rank_order_diff_eq_rank_path_diff {n : ℕ} (e : Equiv.Perm (Fin n)) :
    (orderMatrix n - (orderMatrix n).submatrix e e).rank =
    (pathMatrix n - (pathMatrix n).submatrix e e).rank := by
  let T := (1 : Matrix (Fin n) (Fin n) ℚ) + orderMatrix n
  let S := (1 : Matrix (Fin n) (Fin n) ℚ) - pathMatrix n
  let T' := T.submatrix e e
  let S' := S.submatrix e e
  have hST : S*T=1 := path_inverse n
  have hTS : T*S=1 := mul_eq_one_comm.mp hST
  have hS'T' : S'*T'=1 := by
    simpa only [S',T',Matrix.submatrix_mul_equiv,Matrix.submatrix_one_equiv] using
      congrArg (fun A : Matrix (Fin n) (Fin n) ℚ => A.submatrix e e) hST
  have hT'S' : T'*S'=1 := mul_eq_one_comm.mp hS'T'
  have hTdiff : orderMatrix n - (orderMatrix n).submatrix e e = T-T' := by
    ext i j
    simp [T',T,Matrix.one_apply]
  have hSdiff : pathMatrix n - (pathMatrix n).submatrix e e = S'-S := by
    ext i j
    simp [S',S,Matrix.one_apply]
  rw [hTdiff,hSdiff]
  have ha : S*(T-T')*S' = S'-S := by
    rw [mul_sub,sub_mul,hST,one_mul,Matrix.mul_assoc,hT'S',mul_one]
  have hb : T*(S'-S)*T' = T-T' := by
    rw [mul_sub,sub_mul,hTS,one_mul,Matrix.mul_assoc,hS'T',mul_one]
  apply le_antisymm
  · rw [← hb]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · rw [← ha]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- A row of the difference of two directed paths has at most two entries. -/
theorem path_rows_sparse {n : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin n) :
    (Finset.univ.filter fun j => (pathMatrix n - (pathMatrix n).submatrix e e) i j ≠ 0).card ≤ 2 := by
  classical
  let P := Finset.univ.filter fun j : Fin n => i.val+1 = j.val
  let Q := Finset.univ.filter fun j : Fin n => (e i).val+1 = (e j).val
  have hp : P.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact Fin.ext ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
  have hq : Q.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact e.injective (Fin.ext ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2))
  have hs : (Finset.univ.filter fun j => (pathMatrix n - (pathMatrix n).submatrix e e) i j ≠ 0) ⊆ P ∪ Q := by
    intro j hj
    have hh := (Finset.mem_filter.mp hj).2
    simp only [Finset.mem_union, P, Q, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra! hn
    simpa [pathMatrix, hn.1,hn.2] using hh
  have := (Finset.card_le_card hs).trans (Finset.card_union_le P Q)
  omega

end OMA.S_mo_338730


namespace WordSparse

open scoped Classical

/-- A spanning subfamily of columns meets every nonzero row. -/
theorem nonzero_rows_le_rank_mul {K ι κ : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [Fintype κ] (A : Matrix ι κ K) (d : ℕ)
    (hcol : ∀ j, (Finset.univ.filter fun i => A i j ≠ 0).card ≤ d) :
    (Finset.univ.filter fun i => ∃ j, A i j ≠ 0).card ≤ A.rank * d := by
  classical
  obtain ⟨β, e, he, hspan, hli⟩ := exists_linearIndependent' K A.col
  let : Finite β := Finite.of_injective e he
  let : Fintype β := Fintype.ofFinite β
  have hcard : A.rank = Fintype.card β := by
    rw [Matrix.rank_eq_finrank_span_cols, ← hspan]
    exact finrank_span_eq_card hli
  let supports (b : β) : Finset ι := Finset.univ.filter fun i => A i (e b) ≠ 0
  have hcover : (Finset.univ.filter fun i => ∃ j, A i j ≠ 0) ⊆
      Finset.univ.biUnion supports := by
    intro i hi
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2
    by_contra hn
    have hz : ∀ b : β, A i (e b) = 0 := by
      intro b
      by_contra hb
      exact hn (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩)
    let read : (ι → K) →ₗ[K] K := LinearMap.proj i
    have hle : Submodule.span K (Set.range (A.col ∘ e)) ≤ LinearMap.ker read := by
      apply Submodule.span_le.mpr
      rintro _ ⟨b, rfl⟩
      exact hz b
    rw [hspan] at hle
    exact hj (hle (Submodule.subset_span (Set.mem_range_self j)))
  calc
    _ ≤ (Finset.univ.biUnion supports).card := Finset.card_le_card hcover
    _ ≤ Finset.univ.card * d := Finset.card_biUnion_le_card_mul _ _ d (fun b _ => hcol (e b))
    _ = A.rank * d := by rw [hcard, Finset.card_univ]

end WordSparse


namespace OMA.S_mo_338730
open Matrix

def endDifference {n : ℕ} (p : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => (if i < j then 1 else 0) - (if p i < p j then 1 else 0)

private theorem first_ne_last {n : ℕ} (w : Word n) (i j : Fin n) :
    w.1.1 i ≠ w.1.2 j := by
  intro h
  have eq := w.2.2.2.injective (a₁ := Sum.inl i) (a₂ := Sum.inr j) h
  cases eq

private theorem second_inj {n : ℕ} (w : Word n) : Function.Injective w.1.2 := by
  intro i j eq
  have h := w.2.2.2.injective (a₁ := Sum.inr i) (a₂ := Sum.inr j) eq
  exact Sum.inr.inj h

private theorem compare_lt {n : ℕ} (w : Word n) (p : Equiv.Perm (Fin n))
    (hp : ∀ i j, p i < p j ↔ w.1.2 i < w.1.2 j) {i j : Fin n} (hij : i < j) :
    (matrix w i j : ℚ) - (matrix w j i : ℚ) = 2 * endDifference p i j := by
  have hf := w.2.1 hij
  have hi := w.2.2.1 i
  have hj := w.2.2.1 j
  have hn := (second_inj w).ne hij.ne
  have hc := first_ne_last w j i
  have hfs := hf.trans hj
  simp only [matrix, endDifference, if_pos hij, hp i j]
  rcases lt_or_gt_of_ne hn with h | h
  · rcases lt_or_gt_of_ne hc with c | c
    · simp [hf, h, c, hfs, hf.not_gt, h.not_gt]
    · simp [hf, h, c.not_gt, hfs, hf.not_gt, h.not_gt]
  · have c := hj.trans h
    simp [hf, h, c, hfs, hf.not_gt, h.not_gt]

theorem matrix_comparison {n : ℕ} (w : Word n) (p : Equiv.Perm (Fin n))
    (hp : ∀ i j, p i < p j ↔ w.1.2 i < w.1.2 j) (i j : Fin n) :
    (matrix w i j : ℚ) - (matrix w j i : ℚ) = 2 * endDifference p i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact compare_lt w p hp hij
  · simp [endDifference]
  · have h := compare_lt w p hp hji
    have hn := p.injective.ne hji.ne
    rcases lt_or_gt_of_ne hn with hz | hz
    · simp [endDifference, hji, hji.not_gt, hz, hz.not_gt] at h ⊢
      linarith
    · simp [endDifference, hji, hji.not_gt, hz, hz.not_gt] at h ⊢
      linarith

private theorem rank_bound_of_skew {V : Type*} [Fintype V]
    (B T : Matrix V V ℚ)
    (h : ∀ i j, T i j - T j i = 2 * B i j) : B.rank ≤ 2*T.rank := by
  classical
  let U := Submodule.span ℚ (Set.range T.col)
  let W := Submodule.span ℚ (Set.range T.transpose.col)
  have le : Submodule.span ℚ (Set.range B.col) ≤ U ⊔ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have a : T.col j ∈ U ⊔ W := (show U ≤ U ⊔ W from le_sup_left) (show T.col j ∈ U from Submodule.subset_span ⟨j,rfl⟩)
    have b : T.transpose.col j ∈ U ⊔ W := (show W ≤ U ⊔ W from le_sup_right) (show T.transpose.col j ∈ W from Submodule.subset_span ⟨j,rfl⟩)
    have e : B.col j = (1/2 : ℚ) • (T.col j - T.transpose.col j) := by
      funext i
      change B i j = (1/2) * (T i j - T j i)
      rw [h i j]
      ring
    rw [e]
    exact (U ⊔ W).smul_mem _ ((U ⊔ W).sub_mem a b)
  calc
    B.rank = Module.finrank ℚ (Submodule.span ℚ (Set.range B.col)) := B.rank_eq_finrank_span_cols
    _ ≤ Module.finrank ℚ (U ⊔ W : Submodule ℚ (V → ℚ)) := Submodule.finrank_mono le
    _ ≤ Module.finrank ℚ U + Module.finrank ℚ W := Submodule.finrank_add_le_finrank_add_finrank _ _
    _ = 2 * T.rank := by
      dsimp only [U,W]
      rw [← T.rank_eq_finrank_span_cols, ← T.transpose.rank_eq_finrank_span_cols, rank_transpose, two_mul]

/-- For a word whose disjoint nonsingular minors have twice their size at most m,
the rational skew comparison of first and last order has rank at most 3m. -/
theorem small_endDifference_rank {n : ℕ} (w : Word n) (m : ℕ) (hw : Small w m)
    (p : Equiv.Perm (Fin n)) (hp : ∀ i j, p i < p j ↔ w.1.2 i < w.1.2 j) :
    (endDifference p).rank ≤ 3*m := by
  classical
  let f := Int.castRingHom ℚ
  let A := matrix w
  obtain ⟨r,I,J,hdis,hnz,T,hT,hr⟩ := OffDiagonal.exists_low_rank_completion (A.map f)
  have hz : (A.submatrix I J).det ≠ 0 := by
    intro hz
    apply hnz
    exact (f.map_det (A.submatrix I J)).symm.trans (by rw [hz, map_zero])
  have h := hw r I J hdis hz
  have hm (i j : Fin n) : T i j - T j i = 2 * endDifference p i j := by
    rcases eq_or_ne i j with rfl | hne
    · simp [endDifference]
    · rw [hT i j hne, hT j i hne.symm]
      exact matrix_comparison w p hp i j
  have hb := rank_bound_of_skew (endDifference p) T hm
  omega
theorem small_orderDiff_rank {n : ℕ} (w : Word n) (m : ℕ) (hw : Small w m)
    (p : Equiv.Perm (Fin n)) (hp : ∀ i j, p i < p j ↔ w.1.2 i < w.1.2 j) :
    (orderMatrix n - (orderMatrix n).submatrix p p).rank ≤ 3*m :=
  small_endDifference_rank w m hw p hp
end OMA.S_mo_338730


namespace OMA.S_mo_338730

noncomputable def endRank {n : ℕ} (w : Word n) : Equiv.Perm (Fin n) := (Tuple.sort w.1.2).symm

private theorem endpoint_sorted {n : ℕ} (w : Word n) : StrictMono (w.1.2 ∘ (endRank w).symm) := by
  have inj : Function.Injective w.1.2 := by
    intro a b h
    exact Sum.inr.inj (w.2.2.2.1 (show Sum.elim w.1.1 w.1.2 (.inr a) = _ from h))
  exact (Tuple.monotone_sort _).strictMono_of_injective (inj.comp (Tuple.sort _).injective)

theorem endRank_lt_iff {n : ℕ} (w : Word n) (i j : Fin n) :
    endRank w i < endRank w j ↔ w.1.2 i < w.1.2 j := by
  simpa [Function.comp_def] using ((endpoint_sorted w).lt_iff_lt (a := endRank w i) (b := endRank w j)).symm

/-- A permutation may be recovered by giving its value only at starts of consecutive runs. -/
noncomputable def breaks {n : ℕ} (e : Equiv.Perm (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun j => j.val = 0 ∨ ∃ i : Fin n, i.val+1=j.val ∧ (e i).val+1≠(e j).val)

noncomputable def patchCode {n : ℕ} (b : ℕ) (e : Equiv.Perm (Fin n))
    (t : Fin b) : Option (Fin n × Fin n) :=
  if h : t.val < (breaks e).card then
    let j := ((breaks e).orderIsoOfFin rfl) ⟨t.val,h⟩
    some (j.val, e j.val)
  else none

private theorem patchCode_some {n b : ℕ} {e : Equiv.Perm (Fin n)} {j z : Fin n}
    (hcard : (breaks e).card ≤ b) :
    (∃ t, patchCode b e t = some (j,z)) ↔ j ∈ breaks e ∧ e j = z := by
  constructor
  · rintro ⟨t,ht⟩
    unfold patchCode at ht
    split at ht
    · rename_i h
      have hp := Option.some.inj ht
      have hfst := congrArg Prod.fst hp
      have hsnd := congrArg Prod.snd hp
      let u := (breaks e).orderIsoOfFin rfl ⟨t.val,h⟩
      change u.val = j at hfst
      change e u.val = z at hsnd
      exact ⟨hfst ▸ u.property, hfst ▸ hsnd⟩
    · contradiction
  · rintro ⟨hj,rfl⟩
    let e' := (breaks e).orderIsoOfFin rfl
    let i := e'.symm ⟨j,hj⟩
    refine ⟨⟨i.val,lt_of_lt_of_le i.isLt hcard⟩,?_⟩
    unfold patchCode
    rw [dif_pos i.isLt]
    have hu : e' i = ⟨j,hj⟩ := e'.apply_symm_apply _
    change some ((e' i).val,e (e' i).val) = _
    rw [hu]

private theorem patchCode_injective_on {n b : ℕ} {e f : Equiv.Perm (Fin n)}
    (he : (breaks e).card ≤ b) (hf : (breaks f).card ≤ b)
    (hc : patchCode b e = patchCode b f) : e = f := by
  classical
  have same (j : Fin n) (hj : j ∈ breaks e) : e j = f j := by
    obtain ⟨t,ht⟩ := (patchCode_some he).2 ⟨hj,rfl⟩
    rw [hc] at ht
    exact ((patchCode_some hf).1 ⟨t,ht⟩).2.symm
  have same' (j : Fin n) (hj : j ∈ breaks f) : e j = f j := by
    obtain ⟨t,ht⟩ := (patchCode_some hf).2 ⟨hj,rfl⟩
    rw [←hc] at ht
    exact ((patchCode_some he).1 ⟨t,ht⟩).2
  apply Equiv.ext
  intro j
  obtain ⟨v,hv⟩ := j
  induction v with
  | zero => exact same _ (by simp [breaks])
  | succ v ih =>
    let i : Fin n := ⟨v, by omega⟩
    let j : Fin n := ⟨v+1,hv⟩
    by_cases hj : j ∈ breaks e
    · exact same j hj
    by_cases hj' : j ∈ breaks f
    · exact same' j hj'
    have nx (g : Equiv.Perm (Fin n)) (h : j ∉ breaks g) : (g i).val + 1 = (g j).val := by
      by_contra hne
      exact h (by simp only [breaks, Finset.mem_filter, Finset.mem_univ, true_and]; exact Or.inr ⟨i,rfl,hne⟩)
    have hi : e i = f i := ih i.isLt
    exact Fin.ext (by have a := nx e hj; have b' := nx f hj'; rw [hi] at a; change (e j).val = (f j).val; omega)

private theorem recover {n : ℕ} (w v : Word n) (h₁ : Set.range w.1.1 = Set.range v.1.1)
    (h₂ : Set.range w.1.2 = Set.range v.1.2) (he : endRank w = endRank v) : w = v := by
  have first := (w.2.1.range_inj v.2.1).1 h₁
  have hsorted : Set.range (w.1.2 ∘ (endRank w).symm) = Set.range (v.1.2 ∘ (endRank v).symm) := by
    simpa [Set.range_comp] using h₂
  have second := ((endpoint_sorted w).range_inj (endpoint_sorted v)).1 hsorted
  apply Subtype.ext
  apply Prod.ext first
  funext i
  have hi := congrFun second (endRank w i)
  simpa [Function.comp_def, he] using hi

/-- Two endpoint masks and a bounded table of exceptions suffice to encode the word. -/
theorem count_of_few_breaks {n b m : ℕ} (h : ∀ w : Word n, Small w m → (breaks (endRank w)).card ≤ b) :
    Nat.card {w : Word n // Small w m} ≤ (2^(2*n))^2 * (n*n+1)^b := by
  classical
  let code (w : {w : Word n // Small w m}) := (Set.range w.val.1.1, Set.range w.val.1.2, patchCode b (endRank w.val))
  have inj : Function.Injective code := by
    intro w v eq
    have e₁ := congrArg Prod.fst eq
    have e₂ := congrArg (fun p => p.2.1) eq
    have e₃ := congrArg (fun p => p.2.2) eq
    exact Subtype.ext (recover w.val v.val e₁ e₂ (patchCode_injective_on (h _ w.property) (h _ v.property) e₃))
  have hc := Nat.card_le_card_of_injective code inj
  simpa [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fun, pow_two, Nat.mul_assoc] using hc

end OMA.S_mo_338730


namespace OMA.S_mo_338730
open scoped Classical

section

private theorem filter_eq_explicit {α : Type} (s : Finset α) (P Q : α → Prop)
    (dP : DecidablePred P) (dQ : DecidablePred Q) (h : P=Q) :
    @Finset.filter _ P dP s = @Finset.filter _ Q dQ s := by
  subst Q
  have : dP = dQ := Subsingleton.elim _ _
  rw [this]

theorem badColumns_card {n : ℕ} (e : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun j => ∃ i,
      (pathMatrix n - (pathMatrix n).submatrix e e) i j ≠ 0).card ≤
      (pathMatrix n - (pathMatrix n).submatrix e e).rank * 2 := by
  let A := pathMatrix n - (pathMatrix n).submatrix e e
  have h := WordSparse.nonzero_rows_le_rank_mul A.transpose 2 (path_rows_sparse e)
  rw [Matrix.rank_transpose] at h
  convert h using 1
  apply congrArg Finset.card
  apply filter_eq_explicit
  rfl

theorem predecessor_breaks_card {n : ℕ} (e : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun j : Fin n => j.val=0 ∨
      ∃ i : Fin n, i.val + 1 = j.val ∧ (e i).val+1 ≠ (e j).val).card ≤
      (pathMatrix n - (pathMatrix n).submatrix e e).rank * 2 + 1 := by
  let A := pathMatrix n - (pathMatrix n).submatrix e e
  let B := Finset.univ.filter fun j => ∃ i, A i j ≠ 0
  let Z := Finset.univ.filter fun j : Fin n => j.val=0
  have hz : Z.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact Fin.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have hs : (Finset.univ.filter fun j : Fin n => j.val=0 ∨
      ∃ i : Fin n, i.val+1=j.val ∧ (e i).val+1 ≠ (e j).val) ⊆ B ∪ Z := by
    intro j hj
    rcases (Finset.mem_filter.mp hj).2 with h | ⟨i,h1,h2⟩
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    · refine Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,?_⟩))
      simp [A,pathMatrix,h1,h2]
  have hB : B.card ≤ A.rank*2 := badColumns_card e
  exact ((Finset.card_le_card hs).trans (Finset.card_union_le B Z)).trans (Nat.add_le_add hB hz)

theorem small_endRank_breaks {n r : ℕ} (w : Word n) (hw : Small w (2*r)) :
    (breaks (endRank w)).card ≤ 12*r+1 := by
  have h := small_orderDiff_rank w (2*r) hw (endRank w) (endRank_lt_iff w)
  rw [rank_order_diff_eq_rank_path_diff] at h
  have hb := predecessor_breaks_card (endRank w)
  have hcard : (breaks (endRank w)).card ≤
      (pathMatrix n - (pathMatrix n).submatrix (endRank w) (endRank w)).rank * 2 + 1 := by
    convert hb using 1
    congr 1
  omega

end

end OMA.S_mo_338730


namespace OMA.S_mo_338730

theorem simplify_estimate (n r : ℕ) :
    (2 ^ (2*n))^2 * (n*n+1)^(12*r+1) ≤ 64^n * (n+1)^(24*r) := by
  have hn : n*n+1 ≤ (n+1)^2 := by nlinarith
  have hn' : n+1 ≤ 2^n := n.lt_two_pow_self
  have rest : (n+1)^2 ≤ (2^n)^2 := Nat.pow_le_pow_left hn' 2
  have powers : ((n+1)^2)^(12*r) = (n+1)^(24*r) := by
    rw [← pow_mul, show 2*(12*r) = 24*r by omega]
  calc
    _ ≤ (2 ^ (2*n))^2 * ((n+1)^2)^(12*r+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)
    _ = ((2^(2*n))^2 * (n+1)^2) * (n+1)^(24*r) := by
      rw [pow_succ ((n+1)^2) (12*r), powers]
      ac_rfl
    _ ≤ ((2^(2*n))^2 * (2^n)^2) * (n+1)^(24*r) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ rest)
    _ = _ := by
      have H : 64^n = (2^(2*n))^2 * (2^n)^2 := by
        rw [show (64:ℕ) = 2^6 by decide]
        simp only [← pow_mul, ← pow_add]
        congr 1
        omega
      rw [H]

end OMA.S_mo_338730


namespace OMA.S_mo_338730

/-- At arbitrarily large lengths, even a fixed arbitrarily small positive fraction of the
alphabet leaves room for a superexponential family of permutations. -/
theorem factorial_beats_exponential (q C N : ℕ) (hq : 0 < q) :
    ∃ m n : ℕ, N < n ∧ 0 < m ∧ q * m = n ∧ m ≤ n ∧ C ^ n < m.factorial := by
  let b := C ^ (q * 2) + N + 1
  have hb : 0 < b := by dsimp [b]; omega
  have hbC : C ^ (q * 2) < b + 1 := by dsimp [b]; omega
  have hN : N < b := by dsimp [b]; omega
  have hm : b + b ≤ q * (b + b) := Nat.le_mul_of_pos_left _ hq
  refine ⟨b + b, q * (b + b), by omega, by omega, rfl, hm, ?_⟩
  calc
    C ^ (q * (b + b)) = (C ^ (q * 2)) ^ b := by rw [← pow_mul]; congr 1; ring
    _ < (b + 1) ^ b := Nat.pow_lt_pow_left hbC (by omega)
    _ ≤ b.factorial * (b + 1) ^ b := Nat.le_mul_of_pos_left _ (Nat.factorial_pos b)
    _ ≤ (b + b).factorial := Nat.factorial_mul_pow_le_factorial

end OMA.S_mo_338730


namespace OMA.S_mo_338730

/-- A quantitative reading of the upper estimate and the explicit numerical constants. -/
theorem count_explicit (n r : ℕ) : wordCount n r ≤ 64^n * (n+1)^(24*r) := by
  exact (count_of_few_breaks (m:=2*r) (b:=12*r+1) (fun w hw => small_endRank_breaks w hw)).trans (simplify_estimate n r)

/-- A positive fixed fraction of allowed rank defeats every fixed exponential bound. -/
theorem no_uniform_exponential (q C N : ℕ) (hq : 0 < q) :
    ∃ n m : ℕ, N < n ∧ 0 < m ∧ q*m=n ∧ C^n < Nat.card {w : Word n // Small w m} := by
  obtain ⟨m,n,hn,hm,hq',hmn,hfact⟩ := factorial_beats_exponential q C N hq
  exact ⟨n,m,hn,hm,hq',hfact.trans_le (factorial_le_count hmn)⟩

end OMA.S_mo_338730

theorem OMA.solution : type_of% @OMA.S_mo_338730.main := by
  exact ⟨64, 24, by decide, by decide, fun n r =>
    ⟨OMA.S_mo_338730.count_explicit n r, fun h => OMA.S_mo_338730.factorial_le_count h⟩⟩
