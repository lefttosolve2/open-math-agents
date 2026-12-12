import OMAStatements.S_mo_255531
import Mathlib.Algebra.BigOperators.Field
open Real Finset
open scoped Classical
namespace OMA.S_mo_255531
noncomputable section
variable {m : ℕ}

private lemma large_dot {x y : Vec m} (hx : dot x x = (m:ℝ)^2)
    (hy : dot y y = (m:ℝ)^2) {t : ℝ} (h : Bad t x y) : t ≤ |dot x y| := by
  obtain ⟨a,b,hab,he⟩ := h
  have hq : ∑ i, (a*x i + b*y i)^2 =
      a^2 * dot x x + b^2 * dot y y + (2*a*b) * dot x y := by
    simp only [dot, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [hq,hx,hy] at he
  apply le_of_mul_le_mul_right _ hab
  have h1 : -(2*a*b * dot x y) ≤ (a^2+b^2)*|dot x y| := by
    refine le_trans (neg_le_abs _) ?_
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (a+b)], by nlinarith [sq_nonneg (a-b)]⟩
  linarith

variable {Ω : Type} [Fintype Ω]

private lemma conditional_bound (hm : 0 < (m : ℝ)) (L : Law m Ω) (t : ℝ) (i : Ω) :
    (∑ j, L.w j * (if Bad t (L.X i) (L.X j) then 1 else 0)) ≤
      2 * (exp (1/2)+1) * exp (-t/m) := by
  let u : Vec m := fun k => L.X i k / m
  have hu : dot u u = 1 := by
    simp only [dot,u,div_mul_div_comm, ← Finset.sum_div]
    rw [div_eq_iff (by positivity : (m:ℝ)*m ≠ 0), one_mul, ← sq (m:ℝ)]
    exact L.fixed i
  have hn : dot (-u) (-u) = 1 := by simpa [dot] using hu
  calc
    _ ≤ ∑ j, (L.w j * exp (dot u (L.X j)) + L.w j * exp (dot (-u) (L.X j))) *
        exp (-t/m) := by
      refine sum_le_sum fun j _ => ?_
      rw [← mul_add, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (L.nonneg _)
      split_ifs with h
      · have e : dot u (L.X j) = dot (L.X i) (L.X j) / m := by
          simp [dot,u,div_mul_eq_mul_div,Finset.sum_div]
        have e' : dot (-u) (L.X j) = -dot u (L.X j) := by simp [dot]
        rw [e',e,add_mul,← Real.exp_add,← Real.exp_add]
        rcases le_abs.mp (large_dot (L.fixed i) (L.fixed j) h) with r|r
        · refine le_add_of_le_of_nonneg (Real.one_le_exp_iff.mpr ?_) (exp_pos _).le
          rw [← add_div]
          exact div_nonneg (by linarith) hm.le
        · refine le_add_of_nonneg_of_le (exp_pos _).le (Real.one_le_exp_iff.mpr ?_)
          rw [← neg_div, ← add_div]
          exact div_nonneg (by linarith) hm.le
      · positivity
    _ ≤ _ := by
      rw [← sum_mul, sum_add_distrib]
      exact mul_le_mul_of_nonneg_right (by linarith [L.mgf u hu, L.mgf (-u) hn]) (exp_pos _).le

private lemma upper (hm : 2 ≤ m) (L : Law m Ω) (t : ℝ) :
    risk L t ≤ 2 * (exp (1/2)+1) * exp (-t/m) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  exact (sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (conditional_bound hp L t i) (L.nonneg i)).trans
      (by rw [← sum_mul,L.total,one_mul])

private abbrev Signs (m : ℕ) := Fin (m*m) → Bool
private abbrev Axis (m : ℕ) := Fin (m*m) × Bool
private def sgn (a : Bool) : ℝ := if a then 1 else -1
private lemma sqsg (a : Bool) : sgn a * sgn a = 1 := by cases a <;> simp [sgn]
private def cube (s : Signs m) : Vec m := fun i => sgn (s i)
private def spike (a : Axis m) : Vec m :=
  fun i => if a.1 = i then sgn a.2 * m else 0

private def flipBit (i : Fin (m*m)) (s : Signs m) : Signs m :=
  fun j => if i = j then !(s j) else s j

private lemma flip_zero (i : Fin (m*m)) (f : Signs m → ℝ)
    (h : ∀ s, f (flipBit i s) = -f s) : ∑ s, f s = 0 := by
  have hinv : Function.Involutive (flipBit i) := by
    intro s
    ext j
    by_cases hij : i = j <;> simp [flipBit,hij]
  have he := Equiv.sum_comp hinv.toPerm f
  change ∑ s, f (flipBit i s) = ∑ s, f s at he
  simp only [h,sum_neg_distrib] at he
  linarith

private lemma cube_mgf (u : Vec m) (hu : dot u u = 1) :
    (∑ s : Signs m, exp (dot u (cube s))) ≤ 2^(m*m) * exp (1/2) := by
  have he : (∑ s : Signs m, exp (dot u (cube s))) =
      ∏ i, ∑ b : Bool, exp (u i * sgn b) := by
    rw [Fintype.prod_sum]
    simp only [dot,cube,Real.exp_sum]
  rw [he]
  calc
    _ ≤ ∏ i, 2 * exp (u i ^ 2/2) := by
      refine prod_le_prod (fun i _ => sum_nonneg fun b _ => (exp_pos _).le) ?_
      intro i _
      rw [Fintype.sum_bool]
      have hc := Real.cosh_le_exp_half_sq (u i)
      rw [Real.cosh_eq] at hc
      simp only [sgn, if_true, Bool.false_eq_true, if_false, mul_one, mul_neg]
      linarith
    _ = _ := by
      rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← Real.exp_sum,
        ← Finset.sum_div]
      simp only [sq]
      rw [show ∑ i, u i*u i = 1 from hu]


private lemma cube_center (i : Fin (m*m)) : ∑ s : Signs m, cube s i = 0 := by
  apply flip_zero i
  intro s
  cases h : s i <;> simp [flipBit,cube,sgn,h]

private lemma cube_iso (i j : Fin (m*m)) :
    ∑ s : Signs m, cube s i * cube s j = if i=j then (2:ℝ)^(m*m) else 0 := by
  split_ifs with h
  · subst j
    simp [cube,sqsg]
  · apply flip_zero i
    intro s
    cases hi : s i <;> cases hj : s j <;> simp [flipBit,cube,sgn,h,hi,hj]

private lemma spike_center (i : Fin (m*m)) :
    ∑ a : Axis m, spike a i = 0 := by
  rw [Fintype.sum_prod_type]
  apply sum_eq_zero
  intro j _
  by_cases h : j = i <;> simp [spike,sgn,h]

private lemma spike_iso (i j : Fin (m*m)) :
    ∑ a : Axis m, spike a i * spike a j = if i=j then 2*(m:ℝ)^2 else 0 := by
  rw [Fintype.sum_prod_type, sum_eq_single i]
  · by_cases h : i = j <;> simp [spike,sgn,h]
    ring
  · intro k _ h
    simp [spike,h]
  · simp

private lemma spike_mgf (u : Vec m) (hu : dot u u = 1) :
    (∑ a : Axis m, exp (dot u (spike a))) ≤ 2*(m:ℝ)^2 * exp m := by
  calc
    _ ≤ ∑ _a : Axis m, exp m := by
      apply sum_le_sum
      rintro ⟨i,b⟩ _
      apply exp_le_exp.mpr
      have hi : u i * u i ≤ 1 := by
        rw [← hu]
        exact single_le_sum (f := fun j => u j * u j)
          (fun j _ => mul_self_nonneg _) (mem_univ _)
      have ha : u i * sgn b ≤ 1 := by
        cases b <;> simp [sgn] <;> nlinarith [sq_nonneg (u i - 1),sq_nonneg (u i + 1)]
      simp only [dot,spike,mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true]
      rw [← mul_assoc]
      exact mul_le_of_le_one_left (Nat.cast_nonneg m) ha
    _ = _ := by simp [Axis,Fintype.card_prod]; ring

private abbrev Space (m : ℕ) := Signs m ⊕ Axis m
private def W (m : ℕ) : Space m → ℝ
  | .inl _ => (1 - exp (-m : ℝ)) / 2^(m*m)
  | .inr _ => exp (-m : ℝ) / (2*(m:ℝ)^2)
private def col (m : ℕ) : Space m → Vec m := Sum.elim cube spike

private lemma split_avg (f : Vec m → ℝ) :
    (∑ a, W m a * f (col m a)) =
    (1-exp (-m : ℝ))/2^(m*m) * ∑ s : Signs m, f (cube s) +
    exp (-m : ℝ)/(2*(m:ℝ)^2) * ∑ a : Axis m, f (spike a) := by
  rw [Fintype.sum_sum_type, mul_sum, mul_sum]
  rfl

private lemma build (hm : 2 ≤ m) : ∃ L : Law m (Space m), L.w = W m := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hq : 0 ≤ 1-exp (-m : ℝ) := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (by linarith))
  refine ⟨⟨W m,col m,?_,?_,?_,?_,?_,?_⟩, rfl⟩
  · rintro (s|a) <;> simp only [W] <;> positivity
  · have h := split_avg (m := m) fun _ => 1
    simp [Signs, Axis, Fintype.card_prod] at h
    rw [Fintype.sum_sum_type, h]
    field_simp
    ring
  · rintro (s|⟨i,b⟩)
    · simp [dot,col,cube,sqsg,sq]
    · rw [show col m (.inr (i,b)) = spike (i,b) from rfl]
      unfold dot
      rw [sum_eq_single i]
      · cases b <;> simp [spike,sgn,sq]
      · intro j _ h
        simp [spike,Ne.symm h]
      · simp
  · intro i
    rw [split_avg (fun x => x i),cube_center,spike_center]
    ring
  · intro i j
    rw [split_avg (fun x => x i * x j),cube_iso,spike_iso]
    split_ifs
    · field_simp
      ring
    · ring
  · intro u hu
    rw [split_avg (fun x => exp (dot u x))]
    refine (add_le_add (mul_le_mul_of_nonneg_left (cube_mgf u hu) (by positivity))
      (mul_le_mul_of_nonneg_left (spike_mgf u hu) (by positivity))).trans ?_
    rw [← mul_assoc, div_mul_cancel₀ _ (by positivity), ← mul_assoc,
        div_mul_cancel₀ _ (by positivity), ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [(Real.exp_pos (-(m:ℝ))), Real.exp_pos (1/2)]


private lemma atom_lower (hm : 2 ≤ m) :
    exp (-8*(m:ℝ)) ≤ (exp (-(m:ℝ)) / (2*(m:ℝ)^2))^2 := by
  have hp : (2:ℝ) ≤ m := by exact_mod_cast hm
  have he : (m:ℝ) ≤ exp m := by linarith [Real.add_one_le_exp m]
  have hd : 2*(m:ℝ)^2 ≤ exp (3*m) := by
    rw [show (3:ℝ)*m = (m:ℝ)+m+m by ring,Real.exp_add,Real.exp_add]
    rw [mul_comm (exp _ * exp _) (exp _), sq]
    exact mul_le_mul (hp.trans he) (mul_self_le_mul_self (by positivity) he)
      (by positivity) (exp_pos _).le
  have hp' : 0 < (m:ℝ) := by linarith
  have H : exp (-4*(m:ℝ)) ≤ exp (-(m:ℝ)) / (2*(m:ℝ)^2) := by
    rw [le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left hd (exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact le_of_eq (congrArg exp (by ring))
  rw [show -8*(m:ℝ) = -4*m + -4*m by ring, Real.exp_add, ← sq]
  exact pow_le_pow_left₀ (exp_pos _).le H 2

private lemma lower (hm : 2 ≤ m) : ∃ (Ω : Type) (_ : Fintype Ω) (L : Law m Ω),
    exp (-8*(m:ℝ)) ≤ risk L ((m:ℝ)^2) := by
  obtain ⟨L, hw⟩ := build hm
  refine ⟨Space m, inferInstance,L,?_⟩
  have h : 0 < m := by omega
  let a : Space m := .inr (⟨0,Nat.mul_pos h h⟩, true)
  have hb : Bad ((m:ℝ)^2) (L.X a) (L.X a) := by
    refine ⟨1,-1,by norm_num,?_⟩
    simp
  have hn (i j : Space m) : 0 ≤ L.w j *
      (if Bad ((m:ℝ)^2) (L.X i) (L.X j) then (1:ℝ) else 0) := by
    split_ifs <;> simp [L.nonneg]
  unfold risk
  refine le_trans ?_ (single_le_sum (fun i _ =>
    mul_nonneg (L.nonneg i) (sum_nonneg fun j _ => hn i j)) (mem_univ a))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (single_le_sum (fun j _ => hn a j) (mem_univ a)) (L.nonneg a))
  rw [if_pos hb, mul_one, ← sq, hw]
  exact atom_lower hm

end
end OMA.S_mo_255531

open OMA.S_mo_255531
theorem OMA.solution : type_of% @OMA.S_mo_255531.main := by
  refine ⟨fun _ hm _ _ L t => upper hm L t, fun _ hm => lower hm, ?_⟩
  intro C c hC hc N
  obtain ⟨m,hm⟩ := exists_nat_gt (max (max 2 (N:ℝ)) ((8+C)/c))
  obtain ⟨h₂, hN⟩ := max_lt_iff.mp (max_lt_iff.mp hm).1
  have hm2 : 2 ≤ m := by exact_mod_cast h₂.le
  obtain ⟨Ω, inst, L, hl⟩ := lower hm2
  refine ⟨m,hm2,by exact_mod_cast hN.le,Ω,inst,L,lt_of_lt_of_le ?_ hl⟩
  have hc' := (div_lt_iff₀ hc).mp (max_lt_iff.mp hm).2
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (show C ≤ exp C by linarith [Real.add_one_le_exp C]) (exp_pos _).le)
  rw [← Real.exp_add,Real.exp_lt_exp]
  nlinarith [mul_lt_mul_of_pos_right hc' (show (0:ℝ) < m by linarith),
    mul_lt_mul_of_pos_left h₂ hC]

