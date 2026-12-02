import OMAStatements.S_mo_391316

open OMA.S_mo_391316

namespace Column
open Matrix Polynomial Finset
open scoped Matrix

noncomputable def spike {n : ℕ} (a : ℝ) (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1+(a-1) • vecMulVec v v

noncomputable def energy {n : ℕ} (v : Fin n → ℝ) (S : Finset (Fin n)) : ℝ := ∑ i ∈ S, v i^2

theorem gram_spike {n : ℕ} (a : ℝ) (v : Fin n → ℝ) (hv : v ⬝ᵥ v = 1) :
    OMA.S_mo_391316.gram (spike a v)=1+(a^2-1) • vecMulVec v v := by
  unfold OMA.S_mo_391316.gram spike
  simp only [transpose_add,transpose_one,transpose_smul,transpose_vecMulVec,
    add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,
    vecMulVec_mul_vecMulVec,hv,one_smul]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem sampled {n : ℕ} (a : ℝ) (v : Fin n → ℝ) (hv : v ⬝ᵥ v = 1) (S : Finset (Fin n)) :
    OMA.S_mo_391316.gram (columns (spike a v) S) = 1+(a^2-1) • vecMulVec (fun i : S => v i) (fun i : S => v i) := by
  ext i j
  have f := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B i j) (gram_spike a v hv)
  simpa [OMA.S_mo_391316.gram,columns,mul_apply,Matrix.one_apply,vecMulVec_apply] using f

theorem shifted {I : Type*} [Fintype I] [DecidableEq I] (t : ℝ) (v : I → ℝ)
    (hI : 0 < Fintype.card I) :
    (1+t • vecMulVec v v).charpoly =
      (X-1)^(Fintype.card I-1)*(X-C (1+t*(v ⬝ᵥ v))) := by
  have repr : (1+t • vecMulVec v v) = vecMulVec (t • v) v - scalar I (-1:ℝ) := by
    rw [map_neg,map_one,sub_neg_eq_add,smul_vecMulVec,add_comm]
  rw [repr,charpoly_sub_scalar,charpoly_vecMulVec]
  simp only [sub_comp,pow_comp,X_comp,smul_eq_C_mul,mul_comp,C_comp,C_neg,C_1,
    smul_dotProduct,smul_eq_mul,map_add,map_mul]
  have hpow : ∀ z : ℝ[X], z^(Fintype.card I)=z^(Fintype.card I-1)*z := by
    intro z
    calc
      _ = z^(Fintype.card I-1+1) := by congr 1; omega
      _ = _ := pow_succ _ _
  rw [hpow]
  ring

theorem dot_on {n : ℕ} (v : Fin n → ℝ) (S : Finset (Fin n)) :
    (fun i : S => v i) ⬝ᵥ (fun i : S => v i) = energy v S := by
  exact (S.sum_coe_sort (fun i => v i * v i)).trans (by simp [energy,pow_two])

theorem sampled_poly {n : ℕ} (a : ℝ) (v : Fin n → ℝ) (hv : v ⬝ᵥ v=1)
    (S : Finset (Fin n)) (hs : 0<S.card) :
    (OMA.S_mo_391316.gram (columns (spike a v) S)).charpoly =
      (X-1)^(S.card-1) * (X-C (1+(a^2-1)*energy v S)) := by
  rw [sampled a v hv,shifted _ _ (by simpa using hs),dot_on,Fintype.card_coe]

theorem cond_from_poly {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℝ) (q : ℝ) (h : 1≤q) (d : ℕ) (hd : 0<d)
    (poly : (OMA.S_mo_391316.gram A).charpoly=(X-1)^d*(X-C q)) : hasConditionSq A q := by
  have roots (z : ℝ) : z ∈ spectrum ℝ (OMA.S_mo_391316.gram A) ↔ z=1 ∨ z=q := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly,Polynomial.IsRoot,poly]
    simp [sub_eq_zero,hd.ne']
  refine ⟨1,q,by norm_num,⟨(roots 1).mpr (Or.inl rfl),?_⟩,⟨(roots q).mpr (Or.inr rfl),?_⟩,by ring⟩
  · intro z hz; rcases (roots z).mp hz with rfl | rfl <;> linarith
  · intro z hz; rcases (roots z).mp hz with rfl | rfl <;> linarith

theorem spectral_law {n : ℕ} (a : ℝ) (ha : 1≤a) (v : Fin n → ℝ) (hv : v ⬝ᵥ v=1)
    (S : Finset (Fin n)) (hs : 2≤S.card) :
    hasConditionSq (columns (spike a v) S) (1+(a^2-1)*energy v S) := by
  apply cond_from_poly _ _ _ (S.card-1) (by omega) (sampled_poly a v hv _ (by omega))
  have e : 0 ≤ energy v S := by unfold energy; positivity
  have t : 0 ≤ a^2-1 := by nlinarith
  linarith [mul_nonneg t e]

theorem realize {n : ℕ} (hn : 0<n) (a : ℝ) (ha : 1≤a) (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i=1) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      (OMA.S_mo_391316.gram A).charpoly=(X-1)^(n-1)*(X-C (a^2)) ∧
      ∀ S : Finset (Fin n), 2 ≤ S.card →
        hasConditionSq (columns A S) (1+(a^2-1)*∑ i ∈ S,p i) := by
  let v := fun i => Real.sqrt (p i)
  have sq (i) : v i * v i = p i := Real.mul_self_sqrt (hp i)
  have norm : v ⬝ᵥ v=1 := by simpa [dotProduct,sq] using total
  refine ⟨spike a v,?_,?_⟩
  · rw [gram_spike _ _ norm,shifted _ _ (by simpa using hn),norm]
    simp
  · intro S h
    simpa [energy,pow_two,sq] using spectral_law a ha v norm S h

noncomputable def minor {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) :=
  (B.submatrix (Subtype.val : S → Fin n) Subtype.val).det

theorem minor_sum {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n))
    (j : ℕ) :
    (∑ t ∈ (univ : Finset S).powersetCard j,
      ((B.submatrix (Subtype.val : S → Fin n) Subtype.val).submatrix
        (Subtype.val : t → S) Subtype.val).det) = ∑ T ∈ S.powersetCard j, minor B T := by
  let e : S ↪ Fin n := Function.Embedding.subtype _
  have he : (univ : Finset S).map e = S := by ext i; simp [e]
  conv_rhs => arg 1; rw [←he,powersetCard_map]
  rw [sum_map]
  apply sum_congr rfl
  intro t _
  exact det_submatrix_equiv_self (t.equivMap e)
    (B.submatrix (Subtype.val : t.map e → Fin n) Subtype.val)

theorem count_minors {n : ℕ} (f : Finset (Fin n) → ℝ) (k j : ℕ) (hj : j≤k) :
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard k, ∑ T ∈ S.powersetCard j, f T) =
    ((n-j).choose (k-j):ℝ) * ∑ T ∈ (univ : Finset (Fin n)).powersetCard j, f T := by
  let U := (univ : Finset (Fin n))
  have sub (S : Finset (Fin n)) : S.powersetCard j = (U.powersetCard j).filter (· ⊆ S) := by
    ext T
    simp [U,and_comm]
  conv_lhs => enter [2,S]; rw [sub S,Finset.sum_filter]
  rw [sum_comm,Finset.mul_sum]
  apply sum_congr rfl
  intro T hT
  have tj := (mem_powersetCard.mp hT).2
  have count := card_filter_powersetCard_subset T U k (subset_univ _) (by omega)
  rw [← sum_filter]
  change (∑ _ ∈ (U.powersetCard k).filter (T ⊆ ·), f T) = _
  rw [sum_const,count,tj,nsmul_eq_mul]
  simp [U]

theorem average_coeff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j k : ℕ) (hj : j≤k) (hk : k≤n) :
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard k, (OMA.S_mo_391316.gram (columns A S)).charpoly.coeff (k-j)) =
    ((n-j).choose (k-j):ℝ) * (OMA.S_mo_391316.gram A).charpoly.coeff (n-j) := by
  have sub (S : Finset (Fin n)) : OMA.S_mo_391316.gram (columns A S) =
      (OMA.S_mo_391316.gram A).submatrix (Subtype.val : S → Fin n) Subtype.val := rfl
  have part (S : Finset (Fin n)) (hS : S ∈ univ.powersetCard k) :
      (OMA.S_mo_391316.gram (columns A S)).charpoly.coeff (k-j) =
      (-1:ℝ)^j * ∑ t ∈ S.powersetCard j, minor (OMA.S_mo_391316.gram A) t := by
    have hc : Fintype.card S = k := (Fintype.card_coe _).trans (mem_powersetCard.mp hS).2
    rw [sub,← hc,Matrix.charpoly_coeff_eq_sum_minors _ j (by omega),minor_sum]
  rw [sum_congr rfl part,← mul_sum,count_minors _ _ _ hj]
  have full := Matrix.charpoly_coeff_eq_sum_minors (OMA.S_mo_391316.gram A) j (by simpa using hj.trans hk)
  simp only [Fintype.card_fin] at full
  rw [full]
  unfold minor
  ring

theorem contrasting {n k : ℕ} (hkn : k≤n) (hk : 2≤k) (a : ℝ) (ha : 1≤a) (i : Fin n) :
    ∃ A B : Matrix (Fin n) (Fin n) ℝ, (OMA.S_mo_391316.gram A).charpoly=(OMA.S_mo_391316.gram B).charpoly ∧
      (∀ S : Finset (Fin n), S.card=k →
        hasConditionSq (columns A S) (if i∈S then a^2 else 1) ∧
        hasConditionSq (columns B S) (1+(a^2-1)*(k/n:ℝ))) ∧
      ((univ.powersetCard k).filter (fun S : Finset (Fin n) => i∈S)).card =
        (n-1).choose (k-1) ∧ ((univ : Finset (Fin n)).powersetCard k).card=n.choose k := by
  have hn : 0<n := by omega
  have nr : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  obtain ⟨A,hA,lawA⟩ := realize hn a ha (fun j => if i=j then 1 else 0)
    (fun _ => by split_ifs <;> norm_num) (by simp)
  obtain ⟨B,hB,lawB⟩ := realize hn a ha (fun _ => 1/(n:ℝ))
    (fun _ => by positivity) (by simp [nr])
  refine ⟨A,B,hA.trans hB.symm,?_,?_,by simp [card_powersetCard]⟩
  · intro S h
    have left := lawA S (by omega)
    have right := lawB S (by omega)
    constructor
    · by_cases mem : i∈S <;> simpa [mem] using left
    · simpa [h,div_eq_mul_inv] using right
  · simpa using card_filter_powersetCard_subset ({i}:Finset (Fin n)) univ k
      (subset_univ _) (by simp; omega)

end Column

open Column

theorem OMA.solution : type_of% @OMA.S_mo_391316.main :=
  ⟨fun _ => average_coeff,fun _ => realize,fun _ _ => contrasting⟩
