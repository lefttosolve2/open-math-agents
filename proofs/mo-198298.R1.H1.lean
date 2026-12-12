import OMAReductions.R_mo_198298_R1

/-!
# Binomial elements of a free group algebra

The mathematical result is Bergman's Proposition 10 in
https://arxiv.org/abs/1905.12704. For the existing OMA reduction by
@UlteriorAI, we construct an integer function counting insertion of a given
nonidentity word, via polynomial two-by-two unipotent matrices. A linear
functional separates 1 from every sum of two-sided multiples of the binomial.
-/

/-! The linear-functional part of Bergman's binomial criterion. -/
namespace BergmanBinomial
open MonoidAlgebra
variable {K G : Type} [Field K] [Group G]

noncomputable def evaluate (weight : G → K) : MonoidAlgebra K G →+ K :=
  (Finsupp.liftAddHom fun g => AddMonoidHom.mulRight (weight g)).comp
    MonoidAlgebra.coeffAddEquiv.toAddMonoidHom

omit [Group G] in
private theorem eval_single (v : G → K) (g : G) (a : K) :
    evaluate v (single g a) = a * v g := by simp [evaluate]

theorem sandwich (v : G → K) (g h : G) (A B : K)
    (orth : ∀ p q : G, A * v (p*g*q) + B * v (p*h*q) = 0)
    (y z : MonoidAlgebra K G) :
    evaluate v (y * (single g A + single h B) * z) = 0 := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y₁ y₂ h₁ h₂ => simp only [add_mul,map_add,h₁,h₂,add_zero]
  | single p u =>
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add z₁ z₂ h₁ h₂ => rw [mul_add _ z₁ z₂,map_add,h₁,h₂,add_zero]
    | single q w =>
      simp only [mul_add,add_mul,single_mul_single,map_add,eval_single]
      linear_combination u*w*(orth p q)

/-- It is enough to count insertion of each nonidentity group element, even in the
middle of a product. No homomorphism condition is imposed on the count. -/
def Insertion (G : Type) [Group G] : Prop := ∀ g : G, g ≠ 1 →
  ∃ f : G → ℤ, ∀ a b : G, f (a*g*b) = f (a*b)+1

theorem binomial (step : Insertion G) (x : MonoidAlgebra K G)
    (hs : x.coeff.support.card=2) (n : ℕ) (y z : Fin n → MonoidAlgebra K G) :
    ∑ i, y i*x*z i ≠ 1 := by
  classical
  obtain ⟨g,h,ne,s⟩ := Finset.card_eq_two.mp hs
  have ha : x.coeff g ≠ 0 := Finsupp.mem_support_iff.mp (s ▸ (by simp))
  have hb : x.coeff h ≠ 0 := Finsupp.mem_support_iff.mp (s ▸ (by simp))
  have split : x = single g (x.coeff g) + single h (x.coeff h) := by
    ext j
    by_cases jg : j=g
    · subst j
      simp [ne]
    by_cases jh : j=h
    · subst j
      simp [ne.symm]
    have hz : x.coeff j=0 := Finsupp.notMem_support_iff.mp (by simp [s,jg,jh])
    simp [MonoidAlgebra.coeff_single,Ne.symm jg,Ne.symm jh,hz]
  obtain ⟨f,hf⟩ := step (g⁻¹*h) (by simpa [inv_mul_eq_one] using ne)
  let c : K := -(x.coeff g)/(x.coeff h)
  have hc : c≠0 := div_ne_zero (neg_ne_zero.mpr ha) hb
  let v (j : G) : K := c ^ (f j-f 1)
  have shift (p q : G) : v (p*h*q) = v (p*g*q)*c := by
    have hh := hf (p*g) q
    rw [show p*g*(g⁻¹*h)*q=p*h*q by group] at hh
    simp only [v,hh,show f (p*g*q)+1-f 1=f (p*g*q)-f 1+1 by omega,zpow_add₀ hc,zpow_one]
  have orth (p q : G) : x.coeff g*v (p*g*q)+x.coeff h*v (p*h*q)=0 := by
    rw [shift]; dsimp [c]; field_simp; ring
  intro eqn
  have result := congrArg (evaluate v) eqn
  rw [map_sum,show (1:MonoidAlgebra K G)=single 1 1 from rfl,eval_single] at result
  have left (i : Fin n) : evaluate v (y i*x*z i) = 0 := by
    conv_lhs => rw [split]
    exact sandwich v g h _ _ orth _ _
  simp only [left,Finset.sum_const_zero,one_mul,v,sub_self,zpow_zero] at result
  exact zero_ne_one result

end BergmanBinomial

/-! A separating unipotent polynomial representation for each free group.
The factor with label s is I + t n [s, -s²; 1, -s].
The leading term of a reduced syllable word is nonzero. -/
namespace BergmanMagnus
open Polynomial Monoid
abbrev R (α : Type) := MvPolynomial (Option α) ℤ
abbrev M (α : Type) := Matrix (Fin 2) (Fin 2) (R α)
abbrev P (α : Type) := Polynomial (M α)
abbrev CGroup (α : Type) := CoprodI (fun _ : α => Multiplicative ℤ)
variable {α : Type}

private noncomputable def block (s : R α) (n : ℤ) : M α :=
  !![(n:R α)*s, -(n:R α)*s*s; (n:R α), -(n:R α)*s]

private theorem block_add (s : R α) (m n : ℤ) :
    block s (m+n)=block s m+block s n := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [block] <;> ring

private theorem block_zero (s : R α) : block s 0=0 := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [block]

private theorem block_mul (s : R α) (m n : ℤ) : block s m*block s n=0 := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [block,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

private noncomputable def shear (i : α) (n : ℤ) : P α :=
  1+monomial 1 (block (MvPolynomial.X (some i)) n)

private theorem shear_zero (i : α) : shear i 0=1 := by simp [shear,block_zero]

private theorem shear_add (i : α) (m n : ℤ) : shear i (m+n)=shear i m*shear i n := by
  simp only [shear,block_add,map_add,add_mul,mul_add,one_mul,mul_one,
    monomial_mul_monomial,block_mul,map_zero,add_zero]
  abel

private noncomputable def summand (i : α) : Multiplicative ℤ →* (P α)ˣ where
  toFun n := ⟨shear i n.toAdd,shear i (-n.toAdd),by rw [←shear_add];simp [shear_zero],
    by rw [←shear_add];simp [shear_zero]⟩
  map_one' := Units.ext (shear_zero i)
  map_mul' m n := Units.ext (shear_add i m.toAdd n.toAdd)

private noncomputable def rho : CGroup α →* (P α)ˣ := CoprodI.lift summand

private noncomputable def inc : FreeGroup α →* CGroup α :=
  FreeGroup.lift fun i => CoprodI.of (i:=i) (Multiplicative.ofAdd (1:ℤ))

private noncomputable def back : CGroup α →* FreeGroup α :=
  CoprodI.lift fun i => zpowersHom _ (FreeGroup.of i)

private theorem retract (g : FreeGroup α) : back (inc g)=g := by
  have p : (back (α:=α)).comp inc=MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro a
    simp [back,inc,zpowersHom]
  exact DFunLike.congr_fun p g

private noncomputable def coordinate (A : M α) (i : Fin 2) : R α :=
  A i 0*MvPolynomial.X none+A i 1

private theorem coordinate_block (i : α) (n : ℤ) (A : M α) :
    coordinate (block (MvPolynomial.X (some i)) n*A) 1 =
      (n:R α)*(coordinate A 0-MvPolynomial.X (some i)*coordinate A 1) ∧
    coordinate (block (MvPolynomial.X (some i)) n*A) 0 =
      MvPolynomial.X (some i)*coordinate (block (MvPolynomial.X (some i)) n*A) 1 := by
  constructor <;> simp [coordinate,block,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

private theorem word_top (w : CoprodI.Word (fun _ : α => Multiplicative ℤ)) :
    let p : P α := rho w.prod
    let n := w.toList.length
    p.natDegree≤n ∧ coordinate (p.coeff n) 1≠0 ∧
      coordinate (p.coeff n) 0=MvPolynomial.X w.fstIdx*coordinate (p.coeff n) 1 := by
  classical
  induction w using CoprodI.Word.consRecOn with
  | empty =>
    simp only [CoprodI.Word.prod_empty,map_one,Units.val_one]; change (1:P α).natDegree≤0 ∧ coordinate ((1:P α).coeff 0) 1≠0 ∧ coordinate ((1:P α).coeff 0) 0=MvPolynomial.X none*coordinate ((1:P α).coeff 0) 1
    simp [coordinate]
  | cons i m w hhead hm ih =>
    let B : P α := rho w.prod
    let d := w.toList.length
    change B.natDegree≤d ∧ coordinate (B.coeff d) 1≠0 ∧ _ at ih
    obtain ⟨deg,nz,lc⟩ := ih
    change coordinate (B.coeff d) 0=MvPolynomial.X w.fstIdx * coordinate (B.coeff d) 1 at lc
    have hd : (shear i m.toAdd).natDegree≤1 := by
      apply (natDegree_add_le ..).trans
      exact max_le (by simp) (natDegree_monomial_le ..)
    have hc : (shear i m.toAdd).coeff 1=block (MvPolynomial.X (some i)) m.toAdd := by simp [shear,Polynomial.coeff_one]
    have hm0 : m.toAdd≠0 := by exact hm
    have hdiff : (MvPolynomial.X w.fstIdx:R α) ≠ MvPolynomial.X (some i) :=
      fun e => hhead (MvPolynomial.X_injective e)
    have hbase : coordinate (B.coeff d) 0 - MvPolynomial.X (some i)*coordinate (B.coeff d) 1 ≠ 0 := by
      rw [lc,←sub_mul]
      exact mul_ne_zero (sub_ne_zero.mpr hdiff) nz
    rw [CoprodI.Word.prod_cons,map_mul,CoprodI.Word.fstIdx_cons]
    change (shear i m.toAdd * B).natDegree ≤ d+1 ∧
        coordinate ((shear i m.toAdd * B).coeff (d+1)) 1 ≠ 0 ∧
        coordinate ((shear i m.toAdd * B).coeff (d+1)) 0=
        MvPolynomial.X (some i)*coordinate ((shear i m.toAdd * B).coeff (d+1)) 1
    have e := coeff_mul_add_eq_of_natDegree_le hd deg
    rw [Nat.add_comm 1 d,hc] at e
    rw [e]
    obtain ⟨hv,hh⟩ := coordinate_block i m.toAdd (B.coeff d)
    refine ⟨(natDegree_mul_le ..).trans (by omega),?_,hh⟩
    rw [hv]
    exact mul_ne_zero (by exact_mod_cast hm0) hbase


private noncomputable def image (g : FreeGroup α) : P α := rho (inc g)

private theorem image_mul (g h : FreeGroup α) : image (g*h)=image g*image h := by
  simp [image]

private theorem word_const (w : CoprodI.Word (fun _ : α => Multiplicative ℤ)) :
    ((rho w.prod : (P α)ˣ) : P α).coeff 0=1 := by
  induction w using CoprodI.Word.consRecOn with
  | empty => simp
  | cons i m w h1 h2 ih =>
    rw [CoprodI.Word.prod_cons,map_mul]
    change (shear i m.toAdd * _).coeff 0=1
    rw [mul_coeff_zero,ih,mul_one]
    simp [shear]

private theorem image_const (g : FreeGroup α) : (image g).coeff 0=1 := by
  classical
  let w := CoprodI.Word.equiv (inc g)
  have eqp : w.prod=inc g := CoprodI.Word.equiv.symm_apply_apply _
  simpa only [image,eqp] using word_const w

private theorem image_ne (g : FreeGroup α) (hg : g≠1) : image g≠1 := by
  classical
  let w := CoprodI.Word.equiv (inc g)
  have eqp : w.prod=inc g := CoprodI.Word.equiv.symm_apply_apply _
  have npos : w.toList.length≠0 := by
    intro h
    have empty : w=CoprodI.Word.empty := by
      apply CoprodI.Word.ext
      simpa using h
    rw [empty,CoprodI.Word.prod_empty] at eqp
    apply hg
    rw [←retract g,←eqp,map_one]
  intro hid
  obtain ⟨_,h,_⟩ := word_top w
  rw [eqp] at h
  change coordinate ((image g).coeff w.toList.length) 1≠0 at h
  apply h
  simp [hid,Polynomial.coeff_one,npos,coordinate]

private theorem low_right {A : Type*} [Ring A] (p q : Polynomial A) (d : ℕ)
    (hz : ∀ i<d, q.coeff i=0) : (p*q).coeff d=p.coeff 0*q.coeff d := by
  rw [coeff_mul,Finset.sum_eq_single (0,d)]
  · intro b hb diff
    have hb' : b.1+b.2=d := by simpa using hb
    have small : b.2 < d := by
      by_contra! a
      apply diff
      exact Prod.ext (by omega) (by omega)
    rw [hz b.2 small,mul_zero]
  · simp

private theorem low_left {A : Type*} [Ring A] (p q : Polynomial A) (d : ℕ)
    (hz : ∀ i<d, p.coeff i=0) : (p*q).coeff d=p.coeff d*q.coeff 0 := by
  rw [coeff_mul,Finset.sum_eq_single (d,0)]
  · intro b hb diff
    have hb' : b.1+b.2=d := by simpa using hb
    have small : b.1 < d := by
      by_contra! a
      apply diff
      exact Prod.ext (by omega) (by omega)
    rw [hz b.1 small,zero_mul]
  · simp

set_option maxHeartbeats 1200000 in
theorem insertion (g : FreeGroup α) (hg : g≠1) :
    ∃ f : FreeGroup α → ℤ, ∀ a b, f (a*g*b)=f (a*b)+1 := by
  classical
  let q := image g-1
  have nz : ∃ i, q.coeff i≠0 := by
    by_contra! h
    have zero : q=0 := Polynomial.ext (by simpa using h)
    exact image_ne g hg (sub_eq_zero.mp zero)
  let d := Nat.find nz
  have hd : q.coeff d≠0 := Nat.find_spec nz
  have hz (i : ℕ) (small : i<d) : q.coeff i=0 := not_ne_iff.mp (Nat.find_min nz small)
  obtain ⟨i,j,hij⟩ : ∃ i j, q.coeff d i j≠0 := by
    by_contra! h
    exact hd (Matrix.ext h)
  obtain ⟨k,hk⟩ : ∃ k, MvPolynomial.coeff k (q.coeff d i j)≠0 := by
    by_contra! h
    apply hij
    ext m
    simp [h]
  let delta := MvPolynomial.coeff k (q.coeff d i j)
  let v (a : FreeGroup α) := MvPolynomial.coeff k ((image a).coeff d i j)
  refine ⟨fun a => v a/delta, fun a b => ?_⟩
  have vanish (l : ℕ) (hlt : l<d) : (image a*q).coeff l=0 := by
    rw [low_right _ _ l (fun s hs => hz s (by omega)),hz l hlt,mul_zero]
  have prod : (image (a*g*b)-image (a*b)).coeff d=q.coeff d := by
    simp only [image_mul]
    rw [show image a*image g*image b-image a*image b = (image a*q)*image b by
      rw [show q=image g-1 from rfl,mul_sub,mul_one,sub_mul]]
    rw [low_left _ _ d vanish,low_right _ _ d hz,image_const,image_const,mul_one,one_mul]
  have e := congrArg (fun m : M α => MvPolynomial.coeff k (m i j)) prod
  change v (a*g*b)/delta = v (a*b)/delta+1
  have step : v (a*g*b)-v (a*b)=delta := by
    simpa [v,delta] using e
  rw [show v (a*g*b)=1*delta+v (a*b) by omega,Int.mul_add_ediv_right _ _ hk,add_comm]
end BergmanMagnus

/-- The all-field binomial theorem specialized to the exact finite-field step. -/
theorem OMA.solution : OMA.R_mo_198298_R1.H1 := by
  intro K _ _ α x hx n y z
  exact BergmanBinomial.binomial BergmanMagnus.insertion x hx n y z
