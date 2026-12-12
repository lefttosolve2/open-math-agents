import OMAReductions.R_oeis_a073227_R1

/-!
For the linked tower x = exp 1, y = exp x, the theorem translated_block gives
an unconditional lower bound on the absolute value of P(x, y, exp y).
It applies to every translate of a 3-by-5 exponent box in the first two
coordinates, with arbitrary third exponents and a common nonzero coefficient
magnitude. The monomial magnitudes in each such box at least double in
lexicographic order, so the largest term dominates.

For the parent's rank-three transcendence step, two obstructions remain:
rational logarithms in the integer exponent span, and cancellation among
three or more terms with a pair of magnitudes less than a factor of two apart.
-/

open Finset MvPolynomial

namespace OMA.R_oeis_a073227_R1_H2_R1

private theorem below_max {α : Type*} (S : Finset α) (f : α → ℝ) (m B : ℝ)
    (hm : m ≤ B) (hlo : ∀ i ∈ S, m ≤ |f i|) (hub : ∀ i ∈ S, 2*|f i| ≤ B)
    (hgap : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → |f i| ≤ |f j| → 2*|f i| ≤ |f j|) :
    (∑ i ∈ S, |f i|) ≤ B-m := by
  classical
  induction S using Finset.induction_on_max_value (fun i => |f i|) generalizing B with
  | empty => simp;linarith
  | insert a S ha hmax ih =>
    have hsub : S ⊆ insert a S := subset_insert ..
    have htail := ih |f a| (hlo a (mem_insert_self ..)) (fun i hi => hlo i (hsub hi))
      (fun i hi => hgap i (hsub hi) a (mem_insert_self ..) (ne_of_mem_of_not_mem hi ha) (hmax i hi))
      (fun i hi j hj => hgap i (hsub hi) j (hsub hj))
    rw [sum_insert ha]
    linarith [hub a (mem_insert_self ..)]

/-- If every absolute term has size at least m and consecutive distinct terms
grow by a factor of at least two, every nonempty signed sum has size at least m. -/
theorem separated_sum {α : Type*} (S : Finset α) (f : α → ℝ) {m : ℝ} (hne : S.Nonempty)
    (hlo : ∀ i ∈ S, m ≤ |f i|)
    (hgap : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → |f i| ≤ |f j| → 2*|f i| ≤ |f j|) :
    m ≤ |∑ i ∈ S, f i| := by
  classical
  obtain ⟨a,ha,hmax⟩ := S.exists_max_image (fun i => |f i|) hne
  have ht := below_max (S.erase a) f m |f a| (hlo a ha)
    (fun i hi => hlo i (mem_of_mem_erase hi))
    (fun i hi => hgap i (mem_of_mem_erase hi) a ha (ne_of_mem_erase hi) (hmax i (mem_of_mem_erase hi)))
    (fun i hi j hj => hgap i (mem_of_mem_erase hi) j (mem_of_mem_erase hj))
  have hremove := Finset.add_sum_erase S f ha
  have hd : (∑ i ∈ S,f i) - (∑ i ∈ S.erase a,f i) = f a := by linarith
  have htriangle : |f a| ≤ |∑ i ∈ S,f i| + |∑ i ∈ S.erase a,f i| := by
    rw [←hd]
    simpa using abs_sub (∑ i ∈ S,f i) (∑ i ∈ S.erase a,f i)
  linarith [Finset.abs_sum_le_sum_abs f (S.erase a)]

private theorem evaluate (x y : ℝ) (hx : Real.exp 1=x) (hy : Real.exp x=y)
    (P : MvPolynomial (Fin 3) ℚ) :
    aeval ![x,y,Real.exp y] P =
      ∑ d ∈ P.support,((P.coeff d : ℚ) : ℝ)*Real.exp (∑ i, (d i : ℝ)* ![(1:ℝ),x,y] i) := by
  rw [aeval_def,eval₂_eq']
  apply sum_congr rfl
  intro d _
  rw [Real.exp_sum]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [Real.exp_nat_mul]
  fin_cases i <;> simp [hx,hy]

private theorem tower_bounds (x y : ℝ) (hx : Real.exp 1=x) (hy : Real.exp x=y) :
    27/10 < x ∧ x < 11/4 ∧ 14 < y ∧ Real.log 2 < 7/10 := by
  have hxL : 27/10 < x := by linarith [Real.exp_one_gt_d9]
  have hxU : x < 11/4 := by linarith [Real.exp_one_lt_d9]
  have ep (n : ℕ) : Real.exp (n:ℝ) = x^n := by
    simpa [hx] using Real.exp_nat_mul 1 n
  have h8 : (14:ℝ)^3 < x^8 := lt_of_lt_of_le (by norm_num : (14:ℝ)^3 < (27/10:ℝ)^8)
    (pow_le_pow_left₀ (by norm_num) hxL.le 8)
  have hxy : Real.exp 8 < Real.exp (3*x) := Real.exp_lt_exp.mpr (by linarith)
  rw [show Real.exp 8=x^8 from ep 8,
    show Real.exp (3*x)=y^3 by simpa [hy] using Real.exp_nat_mul x 3] at hxy
  have hyL : 14 < y := by
    by_contra! h
    have hypos : 0 ≤ y := hy ▸ (Real.exp_pos _).le
    exact (h8.trans hxy).not_ge (pow_le_pow_left₀ hypos h 3)
  have h7 : (2:ℝ)^10 < x^7 := lt_of_lt_of_le (by norm_num : (2:ℝ)^10 < (27/10:ℝ)^7)
    (pow_le_pow_left₀ (by norm_num) hxL.le 7)
  have e10 : Real.exp (10*Real.log 2)=(2:ℝ)^10 := by
    simpa [Real.exp_log (by norm_num : (0:ℝ)<2)] using Real.exp_nat_mul (Real.log 2) 10
  rw [←e10, ←ep 7,Real.exp_lt_exp] at h7
  exact ⟨hxL,hxU,hyL,by norm_num at h7 ⊢;linarith⟩

private theorem exponent_gap (x y : ℝ) (hx : Real.exp 1=x) (hy : Real.exp x=y)
    (a b : Fin 3 →₀ ℕ) (h0 : a 0 ≤ b 0+2) (h1 : a 1 ≤ b 1+4)
    (hlex : a 2 < b 2 ∨ a 2=b 2 ∧ (a 1 < b 1 ∨ a 1=b 1 ∧ a 0 < b 0)) :
    Real.log 2 + (∑ i, (a i:ℝ)* ![(1:ℝ),x,y] i) ≤ ∑ i, (b i:ℝ)* ![(1:ℝ),x,y] i := by
  obtain ⟨hxL,hxU,hyL,hlog⟩ := tower_bounds x y hx hy
  simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    mul_one]
  change Real.log 2 + ((a 0:ℝ) + (a 1:ℝ)*x + (a 2:ℝ)*y) ≤
    (b 0:ℝ) + (b 1:ℝ)*x + (b 2:ℝ)*y
  have h0' : (a 0:ℝ) ≤ b 0+2 := by exact_mod_cast h0
  rcases hlex with h | ⟨hk,h | ⟨hj,h⟩⟩
  · have hh : (a 2:ℝ)+1 ≤ b 2 := by exact_mod_cast h
    have hh' : (a 1:ℝ) ≤ b 1+4 := by exact_mod_cast h1
    nlinarith [mul_le_mul_of_nonneg_right hh (by linarith : 0≤y),
      mul_le_mul_of_nonneg_right hh' (by linarith : 0≤x)]
  · rw [hk]
    have hh : (a 1:ℝ)+1 ≤ b 1 := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right hh (by linarith : 0≤x)]
  · rw [hk,hj]
    have hh : (a 0:ℝ)+1 ≤ b 0 := by exact_mod_cast h
    linarith

/-- Uniform lower bound on every translate of the 3-by-5 exponent box, with no
restriction on the third exponent. Nonzero coefficients have a common magnitude A. -/
theorem translated_block (x y : ℝ) (hx : Real.exp 1=x) (hy : Real.exp x=y)
    (P : MvPolynomial (Fin 3) ℚ) (hp : P ≠ 0) {A : ℝ} (hA : 0 < A)
    (hcoeff : ∀ d ∈ P.support, |((P.coeff d : ℚ) : ℝ)|=A)
    (hwidth : ∀ d ∈ P.support, ∀ e ∈ P.support, d 0 ≤ e 0+2 ∧ d 1 ≤ e 1+4) :
    A ≤ |aeval ![x,y,Real.exp y] P| := by
  classical
  let E (d : Fin 3 →₀ ℕ) := ∑ i, (d i:ℝ)* ![(1:ℝ),x,y] i
  let w (d : Fin 3 →₀ ℕ) := ((P.coeff d : ℚ) : ℝ)*Real.exp (E d)
  have hw (d) (hd : d ∈ P.support) : |w d| = A*Real.exp (E d) := by
    dsimp [w];rw [abs_mul,hcoeff _ hd,abs_of_pos (Real.exp_pos _)]
  have hxpos : 0<x := hx ▸ Real.exp_pos _
  have hypos : 0<y := hy ▸ Real.exp_pos _
  rw [evaluate x y hx hy]
  change A ≤ |∑ d ∈ P.support,w d|
  apply separated_sum _ _ (by simpa using hp)
  · intro d hd
    rw [hw d hd]
    apply le_mul_of_one_le_right hA.le
    apply Real.one_le_exp_iff.mpr
    dsimp [E]
    rw [Fin.sum_univ_three]
    simp;positivity
  · intro d hd e he hde hle
    have lift (a b : Fin 3 →₀ ℕ) (ha : a ∈ P.support) (hb : b ∈ P.support)
        (h : a 2 < b 2 ∨ a 2=b 2 ∧ (a 1 < b 1 ∨ a 1=b 1 ∧ a 0 < b 0)) :
        2*|w a| ≤ |w b| := by
      have hgap := exponent_gap x y hx hy a b (hwidth a ha b hb).1 (hwidth a ha b hb).2 h
      have hmul := Real.exp_le_exp.mpr hgap
      change Real.exp (Real.log 2+E a) ≤ Real.exp (E b) at hmul
      rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)] at hmul
      rw [hw a ha,hw b hb]
      linarith only [mul_le_mul_of_nonneg_left hmul hA.le]
    have hlex : d 2 < e 2 ∨ d 2=e 2 ∧ (d 1 < e 1 ∨ d 1=e 1 ∧ d 0 < e 0) ∨
        e 2 < d 2 ∨ e 2=d 2 ∧ (e 1 < d 1 ∨ e 1=d 1 ∧ e 0 < d 0) := by
      have neq : ¬ (d 0=e 0 ∧ d 1=e 1 ∧ d 2=e 2) := by
        rintro ⟨h0,h1,h2⟩
        apply hde
        ext i
        fin_cases i <;> assumption
      omega
    rcases hlex with h | h | h | h
    · exact lift d e hd he (Or.inl h)
    · exact lift d e hd he (Or.inr h)
    all_goals
      have back : 2*|w e| ≤ |w d| := by first | exact lift e d he hd (Or.inl h) | exact lift e d he hd (Or.inr h)
      have pos : 0 < |w e| := by rw [hw e he];exact mul_pos hA (Real.exp_pos _)
      linarith

/-- The logarithm of a positive nonunit rational is outside the integral span of
the three exponents, conditional on their rational linear independence. -/
def H1 : Prop :=
  ∀ x y : ℝ, Real.exp 1 = x → Real.exp x = y → LinearIndependent ℚ ![(1:ℝ),x,y] →
    ∀ (r : ℚ), 0 < r → r ≠ 1 → ∀ a : Fin 3 → ℤ,
      Real.log (r:ℝ) ≠ ∑ i, (a i:ℝ) * ![(1:ℝ),x,y] i

/-- Multiterm relations with distinct term magnitudes and a pair separated by
strictly less than a factor of two, outside the boxes covered by translated_block. -/
def H2 : Prop :=
  ∀ x y : ℝ, Real.exp 1 = x → Real.exp x = y → LinearIndependent ℚ ![(1:ℝ),x,y] →
    ∀ P : MvPolynomial (Fin 3) ℚ,
      let w := fun d : Fin 3 →₀ ℕ =>
        ((P.coeff d : ℚ) : ℝ)*Real.exp (∑ i, (d i : ℝ) * ![(1:ℝ),x,y] i)
      3 ≤ P.support.card → Set.InjOn (fun d => |w d|) (P.support : Set _) →
      (∃ d ∈ P.support, ∃ e ∈ P.support, |w d| < |w e| ∧ |w e| < 2*|w d|) →
      (¬ ((∃ A : ℝ, 0 < A ∧ ∀ d ∈ P.support, |((P.coeff d : ℚ) : ℝ)| = A) ∧
        (∀ d ∈ P.support, ∀ e ∈ P.support, d 0 ≤ e 0 + 2 ∧ d 1 ≤ e 1 + 4))) →
      (∑ d ∈ P.support, w d) ≠ 0

theorem unique_sizes (hlog : H1) (x y : ℝ) (hx : Real.exp 1=x) (hy : Real.exp x=y)
    (hli : LinearIndependent ℚ ![(1:ℝ),x,y]) (P : MvPolynomial (Fin 3) ℚ) :
    let w := fun d : Fin 3 →₀ ℕ => ((P.coeff d : ℚ) : ℝ)*Real.exp (∑ i, (d i:ℝ)* ![(1:ℝ),x,y] i)
    Set.InjOn (fun d => |w d|) (P.support : Set _) := by
  intro w a ha b hb he
  let v := ![(1:ℝ),x,y]
  let E (d : Fin 3 →₀ ℕ) := ∑ i, (d i:ℝ)*v i
  let g (i : Fin 3) : ℤ := (b i:ℤ) - (a i:ℤ)
  let r : ℚ := |P.coeff a|/|P.coeff b|
  have hpa := mem_support_iff.mp ha
  have hpb := mem_support_iff.mp hb
  have hr : 0<r := div_pos (abs_pos.mpr hpa) (abs_pos.mpr hpb)
  have hpr : ((P.coeff b : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hpb
  change |((P.coeff a : ℚ) : ℝ)*Real.exp (E a)| = |((P.coeff b : ℚ) : ℝ)*Real.exp (E b)| at he
  rw [abs_mul,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)] at he
  have eh : E b-E a = ∑ i,(g i:ℝ)*v i := by simp [E,g,sub_mul,Finset.sum_sub_distrib]
  have eq : (r:ℝ) = Real.exp (E b-E a) := by
    dsimp [r]
    push_cast
    rw [Real.exp_sub,div_eq_div_iff (abs_pos.mpr hpr).ne' (Real.exp_pos _).ne']
    linarith only [he]
  have hl : Real.log (r:ℝ) = ∑ i,(g i:ℝ)*v i := by rw [eq,Real.log_exp,eh]
  have hr1 : r=1 := by
    by_contra h
    exact hlog x y hx hy hli r hr h g hl
  rw [hr1] at hl
  simp only [Rat.cast_one,Real.log_one] at hl
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff] at hli
  have hz := hli g (by simpa [zsmul_eq_mul,v] using hl.symm)
  ext i
  have := hz i
  dsimp [g] at this
  omega

theorem main : H1 → H2 → OMA.R_oeis_a073227_R1.H2 := by
  intro hlog htail x y hx hy hli
  rw [algebraicIndependent_iff]
  intro P hval
  by_contra hp
  let w := fun d : Fin 3 →₀ ℕ => ((P.coeff d : ℚ) : ℝ)*Real.exp (∑ i, (d i:ℝ)* ![(1:ℝ),x,y] i)
  have hsum : (∑ d ∈ P.support,w d)=0 := (evaluate x y hx hy P).symm.trans hval
  have hinj := unique_sizes hlog x y hx hy hli P
  change Set.InjOn (fun d => |w d|) (P.support : Set _) at hinj
  have hne : P.support.Nonempty := by simpa using hp
  have hw (d) (hd : d ∈ P.support) : 0 < |w d| := by
    apply abs_pos.mpr
    apply mul_ne_zero _ (Real.exp_pos _).ne'
    exact_mod_cast mem_support_iff.mp hd
  obtain ⟨a,ha,hmin⟩ := P.support.exists_min_image (fun d => |w d|) hne
  have close : ∃ d ∈ P.support, ∃ e ∈ P.support, |w d| < |w e| ∧ |w e| < 2*|w d| := by
    by_contra! hn
    have h := separated_sum P.support w hne (fun _ hi => hmin _ hi) (by
      intro d hd e he hde hle
      exact hn d hd e he (lt_of_le_of_ne hle (fun h => hde (hinj hd he h))))
    rw [hsum,abs_zero] at h
    exact (hw a ha).not_ge h
  have hcard : 3 ≤ P.support.card := by
    obtain ⟨d,hd,e,he,hlt,_⟩ := close
    have hde : d ≠ e := fun h => hlt.ne (congrArg (fun t => |w t|) h)
    have sub : ({d,e} : Finset _) ⊆ P.support := by simp [hd,he,insert_subset_iff]
    by_contra! h
    have eq := Finset.eq_of_subset_of_card_le sub (by simp [hde];omega)
    rw [←eq] at hsum
    simp [hde] at hsum
    have heq : w d = -w e := by linarith
    exact hlt.ne (by rw [heq,abs_neg])
  apply htail x y hx hy hli P hcard hinj close _ hsum
  rintro ⟨⟨A, hA, hcoeff⟩, hwidth⟩
  have bound := translated_block x y hx hy P hp hA hcoeff hwidth
  rw [hval, abs_zero] at bound
  exact hA.not_ge bound

end OMA.R_oeis_a073227_R1_H2_R1
