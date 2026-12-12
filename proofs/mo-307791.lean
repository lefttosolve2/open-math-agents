import OMAStatements.S_mo_307791

-- Cole Dexter (@cole-dexter) and GPT-6 via Codex

open OMA.S_mo_307791 UpperHalfPlane ModularForm ModularGroup

namespace OMA.S_mo_307791.LevelNine

variable {F : Type*} [Field F]

private lemma quad_root (A : Quartic F) (u : Cubic F) (z : F)
    (ha : A.eval z = 0) (hu : u.eval z = 0) : (quad A u).eval z = 0 := by
  simp only [Quartic.eval, Cubic.eval, Quad.eval, quad] at *
  linear_combination u.d^2 * ha - (u.d*z + (u.d*A.d-u.c)) * hu

private lemma lin_root (u : Cubic F) (q : Quad F) (z : F)
    (hu : u.eval z = 0) (hq : q.eval z = 0) : (lin u q).1 + (lin u q).2*z = 0 := by
  simp only [Cubic.eval, Quad.eval, lin] at *
  linear_combination q.c^2 * hu - (u.d*q.c*z + (q.c*u.c-u.d*q.b)) * hq

private lemma recover_eq (A B : Quartic F) (z : F) (ha : A.eval z = 0) (hb : B.eval z = 0)
    (hn : (coeff A B).2 ≠ 0) : recover A B = z := by
  have hu : (diff A B).eval z = 0 := by
    simp only [Cubic.eval, Quartic.eval, diff] at *
    linear_combination ha - hb
  have hl : (coeff A B).1 + (coeff A B).2*z = 0 :=
    lin_root _ _ _ hu (quad_root A _ _ ha hu)
  apply (div_eq_iff hn).mpr
  rw [mul_comm]
  exact (neg_eq_of_add_eq_zero_right hl)

private lemma symm_phi (x y : F) : (phi x).eval y = (phi y).eval x := by
  simp only [phi, Quartic.eval]
  ring

set_option maxHeartbeats 800000 in
private lemma phi_zero (z : F) (hz : z ≠ 0) : (phi (J z)).eval (K z) = 0 := by
  simp only [phi, Quartic.eval, J, K]
  field_simp
  ring

private lemma first_zero (z : F) (hz : z ≠ 0) : (first (J z)).eval z = 0 := by
  simp only [first, Quartic.eval, J]
  field_simp
  ring

private lemma second_zero (z : F) (hz : z ≠ 0) : (second (K z)).eval z = 0 := by
  simp only [second, Quartic.eval, K]
  field_simp
  ring

private lemma middle (t : F) (ht : t ≠ 0) (hd : D t ≠ 0) : J (L t) = K (H t) := by
  unfold J L K H
  field_simp
  unfold D
  ring

private lemma cube (t : F) (ht : t ≠ 0) (hd : D t ≠ 0) :
    ((t+9)*(H t+3)/t)^3 = K (H t) := by
  unfold K H
  field_simp
  unfold D
  ring

theorem formula (t : F) (hr : Regular t) :
    answer (J (H t)) (K (L t)) = (t+9)*(H t+3)/t ∧
    answer (J (H t)) (K (L t)) ^ 3 = K (H t) ∧ K (H t) = J (L t) := by
  obtain ⟨ht, hd, h₀, h₁, h₂, h₃⟩ := hr
  have hh : H t ≠ 0 := div_ne_zero (pow_ne_zero 3 ht) hd
  have hl : L t ≠ 0 := mul_ne_zero ht hd
  have hm := middle t ht hd
  have p := phi_zero (L t) hl
  rw [hm, symm_phi] at p
  have f := first_zero (L t) hl
  rw [hm] at f
  have r₀ := recover_eq _ _ _ (phi_zero _ hh) p h₀
  have r₁ := recover_eq _ _ _ (first_zero _ hh) (second_zero _ hh) h₁
  have r₂ := recover_eq _ _ _ f (second_zero _ hl) h₂
  have r₃ : recover (fourth (H t) (L t)) (other (H t) (L t)) = t := by
    apply recover_eq _ _ t _ _ h₃
    · simp only [fourth, Quartic.eval, H, L]
      field_simp
      ring
    · simp only [other, Quartic.eval, H, L]
      field_simp
      unfold D
      ring
  simp only [answer, r₀, r₁, r₂, r₃, cube t ht hd, hm, and_self]

set_option maxHeartbeats 800000 in
theorem regular_example [CharZero F] : Regular (-3 : F) := by
  norm_num [Regular, H, L, D, J, K, phi, first, second, fourth, other, coeff, diff, quad, lin]


open Filter Polynomial

/-- Rational in the coordinate and regular at one sample point. -/
private def Fraction (f : F → F) : Prop :=
  ∃ p q : Polynomial F, ∀ᶠ t in (cofinite ⊔ pure (-3 : F)),
    q.eval t ≠ 0 ∧ f t = p.eval t / q.eval t

private lemma Fraction.id : Fraction (fun x : F => x) := by
  refine ⟨X, 1, Eventually.of_forall ?_⟩
  simp

private lemma Fraction.const (a : F) : Fraction (fun _ : F => a) := by
  refine ⟨C a, 1, Eventually.of_forall ?_⟩
  simp

variable {f g : F → F}

private lemma Fraction.add (hf : Fraction f) (hg : Fraction g) :
    Fraction (fun x => f x + g x) := by
  obtain ⟨p,q,h⟩ := hf
  obtain ⟨r,s,k⟩ := hg
  refine ⟨p*s + r*q, q*s, ?_⟩
  filter_upwards [h,k] with x hx kx
  simp only [hx.2, kx.2, eval_mul, eval_add]
  refine ⟨mul_ne_zero hx.1 kx.1, ?_⟩
  have hq := hx.1
  have hs := kx.1
  field_simp

private lemma Fraction.mul (hf : Fraction f) (hg : Fraction g) :
    Fraction (fun x => f x * g x) := by
  obtain ⟨p,q,h⟩ := hf
  obtain ⟨r,s,k⟩ := hg
  refine ⟨p*r, q*s, ?_⟩
  filter_upwards [h,k] with x hx kx
  simp only [hx.2, kx.2, eval_mul]
  exact ⟨mul_ne_zero hx.1 kx.1, div_mul_div_comm ..⟩

private lemma Fraction.neg (hf : Fraction f) : Fraction (fun x => -f x) := by
  obtain ⟨p,q,h⟩ := hf
  refine ⟨-p, q, ?_⟩
  filter_upwards [h] with x hx
  exact ⟨hx.1, by rw [hx.2, eval_neg, neg_div]⟩

private lemma Fraction.sub (hf : Fraction f) (hg : Fraction g) :
    Fraction (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

private lemma Fraction.pow (n : ℕ) (hf : Fraction f) : Fraction (fun x => f x ^ n) := by
  obtain ⟨p,q,h⟩ := hf
  refine ⟨p^n, q^n, ?_⟩
  filter_upwards [h] with x hx
  simp only [hx.2, eval_pow]
  exact ⟨pow_ne_zero _ hx.1, div_pow ..⟩

private lemma Fraction.ne (hf : Fraction f) (hn : f (-3) ≠ 0) :
    ∀ᶠ x in (cofinite ⊔ pure (-3 : F)), f x ≠ 0 := by
  obtain ⟨p,q,h⟩ := hf
  have hp : p ≠ 0 := by
    intro hz
    have hh := eventually_pure.mp (eventually_sup.mp h).2
    exact hn (by rw [hh.2, hz, eval_zero, zero_div])
  have hp' : ∀ᶠ x in cofinite, p.eval x ≠ 0 := by
    rw [eventually_cofinite]
    simpa only [not_not, IsRoot] using finite_setOfPred_isRoot hp
  refine eventually_sup.mpr ⟨?_, eventually_pure.mpr hn⟩
  filter_upwards [(eventually_sup.mp h).1, hp'] with x hx hpx
  rw [hx.2]
  exact div_ne_zero hpx hx.1

private lemma Fraction.div (hf : Fraction f) (hg : Fraction g) (hn : g (-3) ≠ 0) :
    Fraction (fun x => f x / g x) := by
  have ee := hg.ne hn
  obtain ⟨p,q,h⟩ := hf
  obtain ⟨r,s,k⟩ := hg
  refine ⟨p*s, q*r, ?_⟩
  filter_upwards [h,k,ee] with x hx kx hne
  have hr : r.eval x ≠ 0 := fun hz => hne (by rw [kx.2, hz, zero_div])
  simp only [hx.2, kx.2, eval_mul]
  exact ⟨mul_ne_zero hx.1 hr, by rw [div_eq_mul_inv (_ / _) (_ / _), inv_div, div_mul_div_comm]⟩

private def Four (A : F → Quartic F) : Prop :=
  Fraction (fun x => (A x).a) ∧ Fraction (fun x => (A x).b) ∧
  Fraction (fun x => (A x).c) ∧ Fraction (fun x => (A x).d)

private lemma four_coeff {A B : F → Quartic F} (ha : Four A) (hb : Four B) :
    Fraction (fun x => (coeff (A x) (B x)).2) := by
  obtain ⟨ha, hb₁, hc, hd⟩ := ha
  obtain ⟨pa, pb, pc, pd⟩ := hb
  have u₀ := ha.sub pa
  have u₁ := hb₁.sub pb
  have u₂ := hc.sub pc
  have u₃ := hd.sub pd
  have v := (u₃.mul hd).sub u₂
  have w := u₃.pow 2
  have q₀ := (w.mul ha).sub (v.mul u₀)
  have q₁ := ((w.mul hb₁).sub (u₃.mul u₀)).sub (v.mul u₁)
  have q₂ := ((w.mul hc).sub (u₃.mul u₁)).sub (v.mul u₂)
  exact (((q₂.pow 2).mul u₁).sub ((u₃.mul q₂).mul q₀)).sub
    (((q₂.mul u₂).sub (u₃.mul q₁)).mul q₁)

private lemma four_phi (hf : Fraction f) : Four (fun x => phi (f x)) := by
  simp only [Four, phi]
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    repeat' first | exact hf | apply Fraction.const | apply Fraction.add | apply Fraction.sub |
      apply Fraction.mul | apply Fraction.neg | apply Fraction.pow

private lemma four_first (hf : Fraction f) : Four (fun x => first (f x)) :=
  ⟨Fraction.const _, Fraction.const _, Fraction.const _, (Fraction.const _).sub hf⟩

private lemma four_second (hf : Fraction f) : Four (fun x => second (f x)) :=
  ⟨Fraction.const _, (Fraction.const _).sub hf, Fraction.const _, Fraction.const _⟩

theorem regular_cofinite [CharZero F] : ∀ᶠ t : F in cofinite, Regular t := by
  obtain ⟨ht, hd, a, b, c, d⟩ := regular_example (F := F)
  have i := Fraction.id (F := F)
  have r : Fraction (D : F → F) :=
    ((i.pow 2).add ((Fraction.const 9).mul i)).add (Fraction.const 27)
  have h : Fraction (H : F → F) := (i.pow 3).div r hd
  have k : Fraction (L : F → F) := i.mul r
  have h₀ : H (-3 : F) ≠ 0 := div_ne_zero (pow_ne_zero _ ht) hd
  have k₀ : L (-3 : F) ≠ 0 := mul_ne_zero ht hd
  have j : Fraction (fun t : F => J (H t)) :=
    ((h.add (Fraction.const 27)).mul ((h.add (Fraction.const 243)).pow 3)).div
      (h.pow 3) (pow_ne_zero _ h₀)
  have m : Fraction (fun t : F => K (H t)) :=
    ((h.add (Fraction.const 27)).mul ((h.add (Fraction.const 3)).pow 3)).div h h₀
  have y : Fraction (fun t : F => K (L t)) :=
    ((k.add (Fraction.const 27)).mul ((k.add (Fraction.const 3)).pow 3)).div k k₀
  have n₀ := (four_coeff (four_phi j) (four_phi y)).ne a
  have n₁ := (four_coeff (four_first j) (four_second m)).ne b
  have n₂ := (four_coeff (four_first m) (four_second y)).ne c
  have p : Four (fun t : F => fourth (H t) (L t)) :=
    ⟨(h.mul k).neg, Fraction.const _, Fraction.const _, Fraction.const _⟩
  have q : Four (fun t : F => other (H t) (L t)) :=
    ⟨(h.mul k).neg.sub k, Fraction.const _, Fraction.const _, Fraction.const _⟩
  have n₃ := (four_coeff p q).ne d
  exact (eventually_sup.mp ((i.ne ht).and ((r.ne hd).and (n₀.and (n₁.and (n₂.and n₃)))))).1

end OMA.S_mo_307791.LevelNine

open SlashInvariantForm CongruenceSubgroup MatrixGroups

private lemma j_T (z : ℍ) (n : ℕ) :
    j (T ^ (n : ℤ) • z) = j z := by
  let A := T ^ (n : ℤ)
  have hA : Matrix.SpecialLinearGroup.mapGL ℝ A ∈ 𝒮ℒ := ⟨A, rfl⟩
  have hd : denom (Matrix.SpecialLinearGroup.mapGL ℝ A) z = 1 := by
    change (((A 1 0 : ℤ) : ℝ) : ℂ) * (z : ℂ) + (((A 1 1 : ℤ) : ℝ) : ℂ) = 1
    unfold A
    rw [ModularGroup.coe_T_zpow]
    norm_num
  have e4 := slash_action_eqn'' E₄ hA z
  have hD := slash_action_eqn'' CuspForm.discriminant hA z
  rw [hd, one_zpow, one_mul] at e4 hD
  exact congrArg₂ (fun x y : ℂ => x ^ 3 / y) e4 hD

private lemma j32_T (z : ℍ) (n : ℕ) :
    j (mul32 (T ^ (n : ℤ) • z)) = j (mul32 z) := by
  have e : mul32 (T ^ (n : ℤ) • z) = T ^ ((↑(32*n : ℕ)) : ℤ) • mul32 z := by
    rw [UpperHalfPlane.ext_iff, modular_T_zpow_smul, modular_T_zpow_smul, coe_vadd]
    simp only [mul32, UpperHalfPlane.coe_mk, coe_vadd]
    push_cast
    ring
  rw [e, j_T]

private lemma eta_shift (z : ℂ) (n : ℕ) :
    eta ((n : ℂ) + z) = Complex.exp (2 * Real.pi * Complex.I * n / 24) * eta z := by
  have he : Function.Periodic.qParam 1 ((n : ℂ) + z) = Function.Periodic.qParam 1 z := by
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one]
    rw [show 2 * Real.pi * Complex.I * ((n : ℂ) + z) =
      2 * Real.pi * Complex.I * z + n * (2 * Real.pi * Complex.I) by ring]
    exact Complex.exp_periodic.nat_mul n _
  rw [eta, eta]
  simp only [eta_q, he]
  rw [← mul_assoc]
  congr 1
  simp only [Function.Periodic.qParam, Complex.ofReal_ofNat, ← Complex.exp_add]
  congr 1
  ring

private noncomputable def root : ℂ := Complex.exp (2 * Real.pi * Complex.I / 6)

private lemma root_prim : IsPrimitiveRoot root 6 := by
  simpa [root] using Complex.isPrimitiveRoot_exp 6 (by decide)

private lemma weber_ne (z : ℍ) : weber z ≠ 0 := by
  apply div_ne_zero <;> apply eta_ne_zero
  · change 0 < (4 * (z : ℂ)).im
    simpa using z.im_pos
  · change 0 < (8 * (z : ℂ)).im
    simpa using z.im_pos

private lemma weber_T (z : ℍ) (n : ℕ) :
    weber (T ^ (n : ℤ) • z) = root⁻¹ ^ n * weber z := by
  rw [weber, weber, modular_T_zpow_smul, coe_vadd]
  push_cast
  rw [show (4 : ℂ) * (n + (z : ℂ)) = ((↑(4*n : ℕ)) : ℂ) + 4 * (z : ℂ) by push_cast; ring,
    show (8 : ℂ) * (n + (z : ℂ)) = ((↑(8*n : ℕ)) : ℂ) + 8 * (z : ℂ) by push_cast; ring,
    eta_shift, eta_shift, mul_div_mul_comm]
  congr 1
  rw [← Complex.exp_sub, root, ← Complex.exp_neg, ← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring


theorem translated_roots (z : ℍ) (p : Polynomial ℂ) (hp : p ≠ 0)
    (h : ∀ τ : ℍ, j τ = j z → j (mul32 τ) = j (mul32 z) → p.eval (weber τ) = 0) :
    6 ≤ p.natDegree := by
  classical
  let S := (Finset.range 6).image (fun n => root⁻¹ ^ n * weber z)
  have hS : S.card = 6 := (Finset.card_image_of_injOn
    (root_prim.inv.injOn_pow_mul (weber_ne z))).trans (Finset.card_range _)
  rw [← hS]
  apply Polynomial.card_le_degree_of_subset_roots
  intro w hw
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp (show w ∈ S from hw)
  rw [Polynomial.mem_roots hp, Polynomial.IsRoot.def, ← weber_T]
  exact h _ (j_T z n) (j32_T z n)

theorem pow_obstruction (z : ℍ) (k : ℕ)
    (h : ∀ τ : ℍ, j τ = j z → j (mul32 τ) = j (mul32 z) → weber τ ^ k = weber z ^ k) :
    6 ∣ k := by
  have he := h _ (j_T z 1) (j32_T z 1)
  rw [weber_T, pow_one, mul_pow] at he
  apply (root_prim.inv.pow_eq_one_iff_dvd k).mp
  exact mul_right_cancel₀ (pow_ne_zero k (weber_ne z)) (he.trans (one_mul _).symm)

private lemma atPair_eq (P : MvPolynomial (Fin 2) ℂ) (τ z : ℍ) (h : j τ = j z)
    (h' : j (mul32 τ) = j (mul32 z)) : atPair P τ = atPair P z := by
  simp only [atPair, h, h']

private lemma six (k : ℕ) (h : hasExpression (fun z => weber z ^ k)) : 6 ∣ k := by
  obtain ⟨P,Q,⟨z,hz⟩,hval⟩ := h
  apply pow_obstruction z k
  intro τ h₁ h₂
  have eqQ := atPair_eq Q τ z h₁ h₂
  have ht := hval τ (by rwa [eqQ])
  rw [atPair_eq P τ z h₁ h₂, eqQ] at ht
  exact ht.trans (hval z hz).symm

open Filter Topology LevelNine

private lemma normalized : Tendsto (fun w : ℂ => w * gamma9 (1/w)) (𝓝[≠] 0) (𝓝 1) := by
  let f := fun w : ℂ => (1+9*w)*(1/(1+9*w+27*w^2)+3*w)
  have h : ContinuousAt f 0 := by
    unfold f
    fun_prop (disch := norm_num)
  have h1 : f 0 = 1 := by simp [f]
  apply (show Tendsto f (𝓝[≠] 0) (𝓝 1) from h1 ▸ h.continuousWithinAt).congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw' : w ≠ 0 := hw
  have he : H (1/w) = 1 / (w * (1+9*w+27*w^2)) := by
    unfold H D
    rw [show (1/w)^2 + 9*(1/w)+27 = (1+9*w+27*w^2)/w^2 by field_simp]
    rw [div_div_eq_mul_div, div_mul_eq_div_div]
    congr 1
    field_simp
  unfold gamma9 f
  rw [he, div_mul_eq_div_div]
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_307791.main := by
  refine ⟨regular_cofinite, formula, normalized, ?_, six, translated_roots⟩
  intro h
  exact (by decide : ¬ 6 ∣ 1) (six 1 (by simpa only [pow_one] using h))
