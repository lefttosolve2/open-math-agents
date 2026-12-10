import OMAStatements.S_mo_403025


section

namespace OMA.S_mo_403025
open Matrix Finset

private lemma qn (c q : ℂ) (n : ℕ) :
    (1-q) * (∑ k ∈ range n, (c-k)*q^k) =
      c+1-(c+1-n)*q^n - ∑ k ∈ range n, q^k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,mul_add,ih,pow_succ,Nat.cast_succ]
    ring

private lemma qH (c : ℂ) (n : ℕ) :
    2 * (∑ k ∈ range n, (c-k)) = n*(2*c-n+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,mul_add,ih,Nat.cast_succ]; ring

lemma qq {n : ℕ} (hn : 0 < n) {q : ℂ} (hq : q ^ n = 1) :
    (∑ k : Fin n, (((n:ℂ)-1)/2-k.val) * q^k.val) / n = (1-q)⁻¹ := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (((n:ℂ)-1)/2-k) * q^k)]
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  by_cases he : q = 1
  · subst q
    simp only [one_pow,mul_one,sub_self,_root_.inv_zero,div_eq_zero_iff]
    left
    linear_combination (qH (((n:ℂ)-1)/2) n)/2
  · have hg : ∑ k ∈ range n, q^k = 0 := by rw [geom_sum_eq he,hq]; simp
    have h := qn (((n:ℂ)-1)/2) q n
    rw [hq,hg,mul_one,sub_zero] at h
    let S := ∑ k ∈ range n, (((n:ℂ)-1)/2-k)*q^k
    have H : (1-q)*S = n := by dsimp only [S]; linear_combination h
    change S / (n:ℂ) = (1-q)⁻¹
    field_simp [hnC,sub_ne_zero.mpr (Ne.symm he)]
    linear_combination H

noncomputable def node {n : ℕ} (ζ : ℂ) (i : Fin n) : ℂ := ζ^i.val

noncomputable def qi {n : ℕ} (ζ : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (1-node ζ i / node ζ j)⁻¹

noncomputable def qs {n : ℕ} (ζ : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i k => node ζ i ^ k.val

noncomputable def q6 {n : ℕ} (ζ : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun k j => (node ζ j ^ k.val)⁻¹ / n

noncomputable def q2 (n : ℕ) (k : Fin n) : ℂ := ((n:ℂ)-1)/2-k.val

private theorem qA {n : ℕ} {ζ : ℂ} (h : IsPrimitiveRoot ζ n) (i : Fin n) :
    node ζ i ^ n = 1 := by rw [node,← pow_mul,mul_comm i.val n,pow_mul,h.pow_eq_one,one_pow]

theorem qh {n : ℕ} (hn : 0 < n) {ζ : ℂ} (h : IsPrimitiveRoot ζ n) :
    qs (n := n) ζ * q6 ζ = 1 := by
  classical
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  ext i j
  have hj : node ζ j ≠ 0 := pow_ne_zero _ (h.ne_zero hn.ne')
  have hroot : (node ζ i / node ζ j)^n = 1 := by simp [div_pow,qA h]
  rw [Matrix.mul_apply]
  simp only [qs,q6,Matrix.of_apply,mul_div_assoc',← div_eq_mul_inv, ← div_pow]
  by_cases hij : i=j
  · subst j
    simp [hj,hnC]
  · have hq : node ζ i / node ζ j ≠ 1 := fun he =>
      hij (Fin.ext (h.pow_inj i.isLt j.isLt ((div_eq_one_iff_eq hj).mp he)))
    simp only [Matrix.one_apply,hij,if_false]
    rw [← Finset.sum_div,Fin.sum_univ_eq_sum_range,geom_sum_eq hq,hroot]
    simp

theorem q8 {n : ℕ} (hn : 0 < n) {ζ : ℂ} (h : IsPrimitiveRoot ζ n) :
    qi (n := n) ζ = qs ζ * diagonal (q2 n) * q6 ζ := by
  classical
  ext i j
  have hr : (node ζ i / node ζ j)^n = 1 := by simp [div_pow,qA h]
  rw [Matrix.mul_apply]
  simp only [qi,Matrix.of_apply,Matrix.mul_diagonal,qs,q6,q2]
  rw [← qq hn hr, Finset.sum_div]
  apply sum_congr rfl
  intro k _
  rw [div_pow]
  ring

end OMA.S_mo_403025
end

section

namespace OMA.S_mo_403025
open Finset Matrix

theorem qj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V D W : Matrix ι ι ℂ) (h : V*W=1) :
    adjugate (V*D*W) = V * adjugate D * W := by
  have h' := _root_.mul_eq_one_comm.mp h
  have rule (A B : Matrix ι ι ℂ) (hAB : A*B=1) : adjugate A = A.det • B := by
    calc
      adjugate A = adjugate A * (A*B) := by rw [hAB,mul_one]
      _ = A.det • B := by rw [← Matrix.mul_assoc,adjugate_mul,Matrix.smul_mul,one_mul]
  rw [adjugate_mul_distrib,adjugate_mul_distrib,rule V W h,rule W V h',Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,← det_mul,h',det_one,one_smul,Matrix.mul_assoc]

theorem qI {n : ℕ} (hn : 0 < n) (ζ : ℂ) (h : IsPrimitiveRoot ζ n) :
    (qi (n := n) ζ).det = ∏ k, q2 n k := by
  rw [q8 hn h,det_mul,det_mul,mul_right_comm,← det_mul,
    qh hn h,det_one,one_mul,det_diagonal]

theorem qv {r : ℕ} (ζ : ℂ) (h : IsPrimitiveRoot ζ (r+1)) :
    ((qi (n := r+1) ζ).submatrix Fin.succ Fin.succ).det =
      (∑ k : Fin (r+1), ∏ j ∈ univ.erase k, q2 (r+1) j) / (r+1 : ℕ) := by
  have hminor := adjugate_fin_succ_eq_det_submatrix (qi (n := r+1) ζ) 0 0
  simp only [Fin.val_zero, Nat.zero_add, pow_zero, one_mul,Fin.succAbove_zero] at hminor
  rw [← hminor, q8 (by omega) h,qj _ _ _ (qh (by omega) h),
    adjugate_diagonal,Matrix.mul_apply,Finset.sum_div]
  apply sum_congr rfl
  intro j _
  simp [mul_diagonal,qs,q6,node,div_eq_mul_inv]

theorem qB {m : ℕ} (ζ : ℂ) (h : IsPrimitiveRoot ζ (2*m+1))
    (mid : Fin (2*m+1)) (hm : mid.val=m) :
    ((qi (n := 2*m+1) ζ).submatrix Fin.succ Fin.succ).det =
      (∏ j ∈ univ.erase mid, q2 (2*m+1) j) / (2*m+1 : ℕ) := by
  rw [qv ζ h]
  congr 1
  apply Fintype.sum_eq_single mid
  intro j hne
  have hz : q2 (2*m+1) mid = 0 := by simp [q2,hm]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hne,Finset.mem_univ _⟩) hz

end OMA.S_mo_403025
end

section

namespace OMA.S_mo_403025
open Finset

private lemma qF (m : ℕ) :
    ∏ i ∈ range m, (2*(i:ℂ)+1) = (Nat.doubleFactorial (2*m-1):ℂ) := by
  cases m with
  | zero => norm_num
  | succ k =>
    rw [show 2*(k+1)-1=2*k+1 by omega,Nat.doubleFactorial_eq_prod_odd]
    push_cast
    rw [prod_range_succ']
    simp

private lemma qC (m : ℕ) :
    ∏ i ∈ range m, ((i:ℂ)+1/2) = (Nat.doubleFactorial (2*m-1):ℂ)/2^m := by
  have hterm (i : ℕ) : (i:ℂ)+1/2=(2*(i:ℂ)+1)/2 := by ring
  simp_rw [hterm]
  rw [prod_div_distrib,qF]
  simp

theorem qk (m : ℕ) :
    (∏ j : Fin (2*m), ((((2*m:ℕ):ℂ)-1)/2-(j.val:ℂ))) =
      (-1:ℂ)^m*(Nat.doubleFactorial (2*m-1):ℂ)^2/2^(2*m) := by
  rw [Fin.prod_univ_eq_prod_range (fun j : ℕ => (((2*m:ℕ):ℂ)-1)/2-(j:ℂ)),show 2*m=m+m by omega,prod_range_add]
  have hl : (∏ j ∈ range m, ((((m+m:ℕ):ℂ)-1)/2-(j:ℂ))) =
      ∏ j ∈ range m, ((j:ℂ)+1/2) := by
    rw [← prod_range_reflect (fun i : ℕ => (i:ℂ)+1/2) m]
    apply prod_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [Nat.cast_sub (by omega : j ≤ m-1),Nat.cast_sub (by omega : 1 ≤ m)]
    push_cast; ring
  have hr : (∏ j ∈ range m, ((((m+m:ℕ):ℂ)-1)/2-((m+j:ℕ):ℂ))) =
      (-1:ℂ)^m * ∏ j ∈ range m, ((j:ℂ)+1/2) := by
    calc
      _ = ∏ j ∈ range m, (-1:ℂ)*((j:ℂ)+1/2) := by
        apply prod_congr rfl
        intro j hj; push_cast; ring
      _ = _ := by rw [prod_mul_distrib,prod_const,card_range]
  rw [hl,hr,qC]
  rw [pow_add]
  ring

private lemma qu (m : ℕ) :
    ∏ j ∈ range m, ((j:ℂ)+1) = (m.factorial:ℂ) := by
  induction m with
  | zero => simp
  | succ m ih => rw [prod_range_succ,ih,Nat.factorial_succ]; push_cast; ring

theorem qo (m : ℕ) :
    (∏ j : Fin (2*m+1), if j.val=m then 1 else (m:ℂ)-(j.val:ℂ)) =
      (-1:ℂ)^m*(m.factorial:ℂ)^2 := by
  rw [Fin.prod_univ_eq_prod_range (fun j : ℕ => if j=m then 1 else (m:ℂ)-(j:ℂ)),
    show 2*m+1=m+(m+1) by omega,prod_range_add,prod_range_succ']
  have hl : (∏ j ∈ range m, if j=m then 1 else (m:ℂ)-(j:ℂ)) =
      ∏ j ∈ range m, ((j:ℂ)+1) := by
    rw [← prod_range_reflect (fun i : ℕ => (i:ℂ)+1) m]
    apply prod_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [if_neg (by omega),Nat.cast_sub (by omega : j ≤ m-1),Nat.cast_sub (by omega : 1 ≤ m)]
    push_cast; ring
  have hr : (∏ j ∈ range m, if m+(j+1)=m then 1 else (m:ℂ)-((m+(j+1):ℕ):ℂ)) =
      (-1:ℂ)^m * ∏ j ∈ range m, ((j:ℂ)+1) := by
    calc
      _ = ∏ j ∈ range m, (-1:ℂ)*((j:ℂ)+1) := by
        apply prod_congr rfl
        intro j hj; simp
      _ = _ := by rw [prod_mul_distrib,prod_const,card_range]
  rw [hl,hr,qu]
  simp
  ring

theorem qf (m : ℕ) :
    (∏ j ∈ (univ : Finset (Fin (2*m+1))).erase ⟨m,by omega⟩, ((m:ℂ)-(j.val:ℂ))) =
      (-1:ℂ)^m*(m.factorial:ℂ)^2 := by
  rw [← qo m]
  have he : (univ : Finset (Fin (2*m+1))).erase ⟨m,by omega⟩ = univ.filter (fun j => j.val≠m) := by
    ext j
    simp [Fin.ext_iff]
  rw [he,prod_filter]
  simp

end OMA.S_mo_403025
end

section

namespace OMA.S_mo_403025
open Matrix Finset

noncomputable def q0 (m : ℕ) (ζ : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => (1 - ζ^((i.val:ℤ)-(j.val:ℤ)))⁻¹

private lemma qb (m : ℕ) (ζ : ℂ) (signed : Bool) :
    derangementSum m ζ signed = ∑ σ : Equiv.Perm (Fin m),
      (if signed then (((Equiv.Perm.sign σ : ℤˣ):ℤ):ℂ) else 1) *
        ∏ i, q0 m ζ i (σ i) := by
  classical
  rw [derangementSum, sum_filter]
  apply sum_congr rfl
  intro σ hσ
  by_cases h : ∀ i, σ i ≠ i
  · rw [if_pos h]
    rfl
  · rw [if_neg h]
    push Not at h
    obtain ⟨i,hi⟩ := h
    have hz : q0 m ζ i (σ i) = 0 := by simp [hi,q0]
    rw [prod_eq_zero (mem_univ i) hz, mul_zero]

theorem q4 (m : ℕ) (ζ : ℂ) :
    derangementSum m ζ true = (q0 m ζ).det := by
  rw [qb, ← Matrix.det_transpose, Matrix.det_apply']
  rfl

theorem qc (m : ℕ) (ζ : ℂ) :
    derangementSum m ζ false = (q0 m ζ).permanent := by
  rw [qb, ← Matrix.permanent_transpose, Matrix.permanent]
  simp

theorem q1 (m : ℕ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    q0 m ζ = Matrix.of (fun i j : Fin m => (1-ζ^i.val/ζ^j.val)⁻¹) := by
  ext i j
  simp [q0,zpow_sub₀ hζ,div_eq_mul_inv]

noncomputable def qa {m : ℕ} (x : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => (x j - x i)⁻¹

theorem q5 (m : ℕ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    q0 m ζ = qa (fun i : Fin m => ζ^i.val) *
      diagonal (fun j : Fin m => ζ^j.val) := by
  classical
  rw [q1 m hζ]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.of_apply, one_sub_div (pow_ne_zero _ hζ)]
  simp [qa, div_eq_mul_inv, mul_comm]

theorem q7 (m : ℕ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    q0 m ζ =
      Matrix.of (fun i j : Fin m => ζ^j.val * (ζ^j.val - ζ^i.val)⁻¹) := by
  classical
  rw [q5 m hζ]
  ext i j
  simp [qa, Matrix.mul_diagonal, mul_comm]

theorem ql {m n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (hm : m ≤ n) :
    Function.Injective (fun i : Fin m => ζ^i.val) := by
  intro i j h
  exact Fin.ext (hζ.pow_inj (i.isLt.trans_le hm) (j.isLt.trans_le hm) h)

theorem q9 (m : ℕ) (ζ : ℂ) :
    (q0 (m+1) ζ).submatrix Fin.succ Fin.succ = q0 m ζ := by
  ext i j
  simp [q0,Matrix.submatrix]

theorem qx {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (x : Fin m → ℂ) : (A * diagonal x).permanent = A.permanent * ∏ j, x j := by
  classical
  simp only [Matrix.permanent, Matrix.mul_diagonal, prod_mul_distrib, sum_mul]

end OMA.S_mo_403025
end

section

namespace OMA.S_mo_403025.Cauchy
open Finset Equiv
open scoped BigOperators

private noncomputable def edge {n : ℕ} (x d : Fin n → ℂ) (a : ℂ) (i j : Fin n) : ℂ :=
  if i = j then d i else a / (x j - x i)

private noncomputable def term {n : ℕ} (x d : Fin n → ℂ) (a : ℂ) (σ : Perm (Fin n)) : ℂ :=
  ∏ i, edge x d a i (σ i)

private noncomputable def qe {n : ℕ} (x d : Fin n → ℂ) (a : ℂ) (σ : Perm (Fin n))
    (k : Fin n) : ℂ := ∏ i ∈ univ.erase k, edge x d a i (σ i)

private lemma qJ {n : ℕ} (x d : Fin n → ℂ) (a : ℂ) (σ : Perm (Fin n)) (k : Fin n) :
    term x d a σ = edge x d a k (σ k) * qe x d a σ k := by
  exact (mul_prod_erase _ _ (mem_univ k)).symm

private lemma qw {n : ℕ} (x d : Fin n → ℂ) (a : ℂ) (σ : Perm (Fin n))
    (k : Fin n) (t : ℂ) :
    term x (Function.update d k t) a σ =
      (if k = σ k then t else a / (x (σ k) - x k)) * qe x d a σ k := by
  rw [qJ _ _ _ _ k]
  congr 1
  · simp [edge]
  · apply prod_congr rfl
    intro i hi
    simp [edge, ne_of_mem_erase hi]

private lemma qK {n : ℕ} (x d : Fin (n+1) → ℂ) (a : ℂ) (σ : Perm (Fin n)) :
    term x d a (Perm.decomposeFin.symm (0, σ)) =
      d 0 * term (x ∘ Fin.succ) (d ∘ Fin.succ) a σ := by
  simp [term, Fin.prod_univ_succ, edge]

private lemma qD {n : ℕ} (x d : Fin (n+1) → ℂ) (a : ℂ) (σ : Perm (Fin n))
    (k : Fin n) :
    term x d a (Perm.decomposeFin.symm ((σ k).succ, σ)) =
      a / (x (σ k).succ - x 0) * (a / (x 0 - x k.succ)) *
        qe (x ∘ Fin.succ) (d ∘ Fin.succ) a σ k := by
  rw [term, Fin.prod_univ_succ, ← mul_prod_erase _ _ (mem_univ k)]
  rw [mul_assoc (a / _) (a / _) (qe _ _ _ _ _)]
  apply congrArg₂ (· * ·)
  · simp [edge, Ne.symm (Fin.succ_ne_zero (σ k))]
  · apply congrArg₂ (· * ·)
    · simp [edge]
    · apply prod_congr rfl
      intro i hi
      have h : σ i ≠ σ k := σ.injective.ne (ne_of_mem_erase hi)
      simp [edge, Equiv.swap_apply_def, h]

private noncomputable def pole {n : ℕ} (x : Fin (n+1) → ℂ) (k : Fin n) : ℂ :=
  (x k.succ - x 0)⁻¹

private noncomputable def pair {n : ℕ} (x : Fin (n+1) → ℂ) (k : Fin n) : ℂ :=
  (x k.succ - x 0)⁻¹ * (x 0 - x k.succ)⁻¹

private lemma qr {n : ℕ} (x d : Fin (n+1) → ℂ) (hx : Function.Injective x)
    (a : ℂ) (σ : Perm (Fin n)) (k : Fin n) :
    let y := x ∘ Fin.succ
    let e := d ∘ Fin.succ
    term x d a (Perm.decomposeFin.symm ((σ k).succ, σ)) =
      a * term y e a σ * (pole x (σ k) - pole x k) +
      a^2 * pair x k * (term y (Function.update e k 1) a σ -
        term y (Function.update e k 0) a σ) := by
  dsimp only
  rw [qD, qJ _ _ _ _ k, qw, qw]
  by_cases hk : k = σ k
  · rw [← hk]
    simp only [ite_true, sub_self, mul_zero, zero_add, one_mul, zero_mul, sub_zero]
    simp only [pair, div_eq_mul_inv]
    ring
  · simp only [edge, if_neg hk, sub_self, mul_zero, add_zero, Function.comp_apply]
    have h1 : x (σ k).succ - x 0 ≠ 0 := sub_ne_zero.mpr (hx.ne (Fin.succ_ne_zero _))
    have h2 : x k.succ - x 0 ≠ 0 := sub_ne_zero.mpr (hx.ne (Fin.succ_ne_zero _))
    have h3 : x 0 - x k.succ ≠ 0 := sub_ne_zero.mpr (hx.ne (Fin.succ_ne_zero _).symm)
    have h4 : x (σ k).succ - x k.succ ≠ 0 := sub_ne_zero.mpr
      (hx.ne ((Fin.succ_injective _).ne (Ne.symm hk)))
    dsimp only [pole]
    field_simp
    ring

private noncomputable def q3 {n : ℕ} (s : Bool) (σ : Perm (Fin n)) : ℂ :=
  if s then ((Perm.sign σ : ℤ) : ℂ) else 1

private def qp (s : Bool) : ℂ := if s then -1 else 1

private noncomputable def score {n : ℕ} (s : Bool) (x d : Fin n → ℂ) (a : ℂ) : ℂ :=
  ∑ σ : Perm (Fin n), q3 s σ * term x d a σ

private lemma fibre {n : ℕ} (s : Bool) (x d : Fin (n+1) → ℂ) (hx : Function.Injective x)
    (a : ℂ) (σ : Perm (Fin n)) :
    let y := x ∘ Fin.succ
    let e := d ∘ Fin.succ
    (∑ p : Fin (n+1), q3 s (Perm.decomposeFin.symm (p, σ)) *
      term x d a (Perm.decomposeFin.symm (p, σ))) =
      d 0 * (q3 s σ * term y e a σ) +
      (qp s * a^2) * ∑ k, pair x k *
        (q3 s σ * term y (Function.update e k 1) a σ -
          q3 s σ * term y (Function.update e k 0) a σ) := by
  dsimp only
  rw [Fin.sum_univ_succ, qK]
  have h0 : q3 s (Perm.decomposeFin.symm (0, σ)) = q3 s σ := by cases s <;> simp [q3]
  have hs (k : Fin n) : q3 s (Perm.decomposeFin.symm (k.succ, σ)) =
      qp s * q3 s σ := by cases s <;> simp [q3, qp]
  rw [h0, mul_left_comm (q3 s σ), ← Equiv.sum_comp σ]
  simp_rw [hs, qr x d hx a σ]
  congr 1
  let y := x ∘ Fin.succ
  let e := d ∘ Fin.succ
  have hz : ∑ k, (pole x (σ k) - pole x k) = 0 := by
    rw [sum_sub_distrib, Equiv.sum_comp σ, sub_self]
  calc
    _ = ((qp s * q3 s σ) * (a * term y e a σ)) *
          (∑ k, (pole x (σ k) - pole x k)) +
        (qp s * a^2) * ∑ k, pair x k *
          (q3 s σ * term y (Function.update e k 1) a σ -
            q3 s σ * term y (Function.update e k 0) a σ) := by
              simp only [mul_sum, ← sum_add_distrib]
              apply sum_congr rfl
              intro k _
              dsimp only [y, e]
              ring
    _ = _ := by rw [hz, mul_zero, zero_add]

private lemma qy {n : ℕ} (s : Bool) (x d : Fin (n+1) → ℂ)
    (hx : Function.Injective x) (a : ℂ) :
    let y := x ∘ Fin.succ
    let e := d ∘ Fin.succ
    score s x d a = d 0 * score s y e a +
      (qp s * a^2) * ∑ k, pair x k *
        (score s y (Function.update e k 1) a - score s y (Function.update e k 0) a) := by
  dsimp only
  unfold score
  rw [← Perm.decomposeFin.symm.sum_comp]
  rw [Fintype.sum_prod_type, sum_comm]
  simp_rw [fibre s x d hx a]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm]
  congr 2
  apply sum_congr rfl
  intro k _
  rw [← mul_sum, sum_sub_distrib]

private lemma qz {n : ℕ} (x d : Fin n → ℂ) (hx : Function.Injective x) :
    score false x d 1 = score true x d Complex.I := by
  induction n with
  | zero => simp [score, term, q3]
  | succ n ih =>
    rw [qy false x d hx, qy true x d hx]
    simp only [qp, Bool.false_eq_true, ↓reduceIte, one_pow, Complex.I_sq, mul_one, neg_mul,
      one_mul, neg_neg]
    have hy := hx.comp (Fin.succ_injective n)
    simp_rw [ih _ _ hy]

theorem qg {n : ℕ} (x : Fin n → ℂ) (hx : Function.Injective x) :
    let B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => (x j - x i)⁻¹
    B.permanent = Complex.I ^ n * B.det := by
  let B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => (x j - x i)⁻¹
  change B.permanent = Complex.I ^ n * B.det
  have hentry (a : ℂ) (i j : Fin n) :
      edge x (fun _ => 0) a i j = a * B i j := by
    by_cases h : i = j <;> simp [edge, h, B, div_eq_mul_inv]
  calc
    B.permanent = B.transpose.permanent := (Matrix.permanent_transpose B).symm
    _ = score false x (fun _ => 0) 1 := by
      simp [Matrix.permanent, score, term, q3, hentry]
    _ = score true x (fun _ => 0) Complex.I := qz _ _ hx
    _ = (Complex.I • B.transpose).det := by
      simp [Matrix.det_apply', score, term, q3, hentry]
    _ = Complex.I ^ n * B.det := by simp

theorem qt {n : ℕ} (hn : Even n) (x c : Fin n → ℂ) (hx : Function.Injective x) :
    let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => c j * (x j - x i)⁻¹
    A.permanent = (-1 : ℂ)^(n/2) * A.det := by
  let B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => (x j - x i)⁻¹
  change (Matrix.of fun i j => c j * B i j).permanent =
    (-1 : ℂ)^(n/2) * (Matrix.of fun i j => c j * B i j).det
  have hp : (Matrix.of fun i j => c j * B i j).permanent = (∏ j, c j) * B.permanent := by
    simp [Matrix.permanent, prod_mul_distrib, mul_sum]
  have hI : Complex.I^n = (-1 : ℂ)^(n/2) := by
    obtain ⟨m, hm⟩ := hn
    have h : n = 2*m := by omega
    rw [h, pow_mul, Complex.I_sq]
    simp
  rw [hp, Matrix.det_mul_row, qg x hx, hI]
  ring

end OMA.S_mo_403025.Cauchy
end

namespace OMA.S_mo_403025
open Matrix Finset

private theorem qE (m : ℕ) (hm : 0 < 2*m) (ζ : ℂ) (hz : IsPrimitiveRoot ζ (2*m)) :
    derangementSum (2*m) ζ true =
      (-1:ℂ)^m * (Nat.doubleFactorial (2*m-1):ℂ)^2 / 2^(2*m) := by
  rw [q4]
  have he : q0 (2*m) ζ = qi ζ := q1 _ (hz.ne_zero hm.ne')
  rw [he,qI hm ζ hz]
  exact qk m

private theorem qG (m : ℕ) (ζ : ℂ) (hz : IsPrimitiveRoot ζ (2*m+1)) :
    derangementSum (2*m) ζ true = (-1:ℂ)^m * (m.factorial:ℂ)^2 / (2*m+1:ℕ) := by
  rw [q4,← q9]
  have he : q0 (2*m+1) ζ = qi ζ :=
    q1 _ (hz.ne_zero (by omega))
  rw [he,qB ζ hz ⟨m,by omega⟩ rfl]
  have E (j : Fin (2*m+1)) : q2 (2*m+1) j = (m:ℂ)-j.val := by simp [q2]
  simp only [E,qf]

private theorem qd {m n : ℕ} (hm : Even m) (hle : m ≤ n) (hn : n ≠ 0)
    (ζ : ℂ) (hz : IsPrimitiveRoot ζ n) :
    derangementSum m ζ false = (-1:ℂ)^(m/2)*derangementSum m ζ true := by
  rw [q4,qc,q7 m (hz.ne_zero hn)]
  exact Cauchy.qt hm _ _ (ql hz hle)

private theorem qm (m : ℕ) : (-1:ℂ)^m * (-1)^m = 1 := by
  rw [← mul_pow]
  simp

end OMA.S_mo_403025

open OMA.S_mo_403025 in
theorem OMA.solution : type_of% @OMA.S_mo_403025.main := by
  intro n ζ hn hz
  constructor
  · intro he
    obtain ⟨m,hm⟩ := he
    have en : n = 2*m := by omega
    clear hm
    subst n
    have hd : 2*m/2 = m := by omega
    rw [hd]
    have h := qE m (by omega) ζ hz
    refine ⟨?_,h⟩
    rw [qd (by exact ⟨m,by omega⟩) le_rfl (by omega) ζ hz,hd,h]
    linear_combination (Nat.doubleFactorial (2*m-1):ℂ)^2 / 2^(2*m) * qm m
  · intro ho
    obtain ⟨m,hm⟩ := ho
    have en : n = 2*m+1 := by omega
    clear hm
    subst n
    have hd : (2*m+1-1)/2=m := by omega
    rw [hd, Nat.add_sub_cancel]
    have h := qG m ζ hz
    refine ⟨?_,h⟩
    rw [qd (by exact ⟨m,by omega⟩) (by omega) (by omega) ζ hz,
      show 2*m/2=m by omega,h]
    linear_combination (m.factorial:ℂ)^2 / (2*m+1:ℕ) * qm m
