import OMAStatements.S_mo_324080

/-!
# Isometries of a twisted conformal three-torus

Source: https://mathoverflow.net/questions/324080
Credit: @treybeathard-jpg

The proof first establishes rigidity for a conformal lift by averaging its Jacobian
and measuring the image of the shortest vertical lattice generator. The full group
then follows from independence of the six Fourier characters, the twisted lattice
condition, and continuity of the quotient action.
-/

namespace OMA.S_mo_324080
open Complex

private noncomputable def phase (t : ℝ) : ℂ :=
  Complex.exp ((2 * (Real.pi : ℂ) * t) * Complex.I)

private lemma phase_add (t u : ℝ) : phase (t + u) = phase t * phase u := by
  simp only [phase, Complex.ofReal_add, mul_add, add_mul, Complex.exp_add]

private lemma phase_ne_zero (t : ℝ) : phase t ≠ 0 := Complex.exp_ne_zero _

private lemma phase_int {t : ℝ} : phase t = 1 ↔ ∃ n : ℤ, t = n := by
  rw [phase, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h := congrArg Complex.im hn
    simp at h
    nlinarith [Real.pi_pos]
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [hn, Complex.ofReal_intCast]
    ring

private lemma phase_half : phase (1 / 2) = -1 := by
  rw [phase, show (2 * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) * I) =
    (Real.pi : ℂ) * I by push_cast; ring, Complex.exp_pi_mul_I]

private noncomputable def char {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V →ₗ[ℝ] ℝ) : Multiplicative V →* ℂ where
  toFun x := phase (f x.toAdd)
  map_one' := by simp [phase]
  map_mul' x y := by simp [phase_add]

private lemma char_inj {V : Type*} [AddCommGroup V] [Module ℝ V] :
    Function.Injective (char (V := V)) := by
  intro f g h
  apply LinearMap.ext
  intro x
  by_contra hne
  let y := (1 / (2 * (f x - g x))) • x
  have hy : f y = g y + 1 / 2 := by
    dsimp [y]
    rw [f.map_smul, g.map_smul]
    simp only [smul_eq_mul]
    field_simp
    ring
  have he := DFunLike.congr_fun h (Multiplicative.ofAdd y)
  change phase (f y) = phase (g y) at he
  rw [hy, phase_add, phase_half, mul_neg_one] at he
  exact phase_ne_zero (g y) (by linear_combination -he / 2)

private lemma chars_independent {V : Type*} [AddCommGroup V] [Module ℝ V] :
    LinearIndependent ℂ (fun (f : V →ₗ[ℝ] ℝ) (x : V) => phase (f x)) := by
  have h := (linearIndependent_monoidHom (Multiplicative V) ℂ).comp char char_inj
  exact h

private lemma coeff_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} [Fintype ι] {f g : ι → V →ₗ[ℝ] ℝ} (c d : ι → ℂ)
    (h : ∀ x : V, ∑ i, c i * phase (f i x) = ∑ i, d i * phase (g i x)) :
    (∑ i, Finsupp.single (f i) (c i)) = (∑ i, Finsupp.single (g i) (d i)) := by
  apply (linearIndependent_iff_injective_finsuppLinearCombination.mp
    (chars_independent (V := V)))
  ext x
  simpa only [map_sum, Finsupp.linearCombination_single, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] using h x

end OMA.S_mo_324080

namespace OMA.S_mo_324080

private lemma coeff_match {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} [Fintype ι] {f g : ι → V →ₗ[ℝ] ℝ} (hf : Function.Injective f)
    (hg : Function.Injective g) (c d : ι → ℂ) (hc : ∀ i, c i ≠ 0)
    (h : ∀ x : V, ∑ i, c i * phase (f i x) = ∑ i, d i * phase (g i x)) (i : ι) :
    ∃ j, f i = g j ∧ c i = d j := by
  classical
  have he := congrArg (fun l : (V →ₗ[ℝ] ℝ) →₀ ℂ => l (f i)) (coeff_eq c d h)
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply] at he
  have hl : (∑ k, if f k = f i then c k else 0) = c i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [show f k ≠ f i from fun h => hk (hf h)]
    · simp
  rw [hl] at he
  have hj : ∃ j, f i = g j := by
    by_contra! hno
    have hz : (∑ j, if g j = f i then d j else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      simp [Ne.symm (hno j)]
    rw [hz] at he
    exact hc i he
  obtain ⟨j, hj⟩ := hj
  refine ⟨j, hj, ?_⟩
  rw [Finset.sum_eq_single j] at he
  · simpa [hj] using he
  · intro k _ hk
    simp [hj, show g k ≠ g j from fun h => hk (hg h)]
  · simp

private lemma phase_sub_neg (t : ℝ) :
    phase t - phase (-t) = 2 * Complex.I * (Real.sin (2 * Real.pi * t) : ℂ) := by
  rw [phase, phase]
  push_cast
  rw [mul_neg, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring

private noncomputable def swave (i : Bool × Fin 3) : E →ₗ[ℝ] ℝ :=
  if i.1 then wave i.2 else -wave i.2

private def coeffSign (b : Bool) : ℂ := if b then 1 else -1

private lemma swave_inj : Function.Injective swave := by
  intro i j h
  rcases i with ⟨b,i⟩
  rcases j with ⟨c,j⟩
  have h0 := DFunLike.congr_fun h (EuclideanSpace.single 0 (1 : ℝ))
  have h1 := DFunLike.congr_fun h (EuclideanSpace.single 1 (1 : ℝ))
  cases b <;> cases c <;> fin_cases i <;> fin_cases j
  all_goals norm_num [swave, wave, PiLp.single_apply, Matrix.cons_val_two] at h0
  all_goals norm_num [swave, wave, PiLp.single_apply, Matrix.cons_val_two] at h1
  all_goals rfl

private lemma spectral_match (A : E ≃ₗ[ℝ] E) (v : E)
    (h : ∀ x, potential (A x + v) = potential x) (i : Fin 3) :
    ∃ j : Bool × Fin 3, (wave i).comp A.toLinearMap = swave j ∧
      phase (wave i v) = coeffSign j.1 := by
  let f : Bool × Fin 3 → E →ₗ[ℝ] ℝ := fun j => (swave j).comp A.toLinearMap
  let c : Bool × Fin 3 → ℂ := fun j => coeffSign j.1 * phase (swave j v)
  let d : Bool × Fin 3 → ℂ := fun j => coeffSign j.1
  have hf : Function.Injective f := by
    intro a b hab
    apply swave_inj
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := A.surjective x
    exact DFunLike.congr_fun hab y
  have hc : ∀ j, c j ≠ 0 := by
    intro j
    apply mul_ne_zero _ (phase_ne_zero _)
    cases j.1 <;> simp [coeffSign]
  have combine (x : E) : (∑ j : Bool × Fin 3, coeffSign j.1 * phase (swave j x)) =
      (2 * Complex.I) * (potential x : ℂ) := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    simp only [swave, coeffSign, Bool.false_eq_true, if_false, if_true, one_mul, neg_mul,
      LinearMap.neg_apply, ← sub_eq_add_neg]
    rw [potential, Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => phase_sub_neg _
  have hx (x : E) : ∑ j, c j * phase (f j x) = ∑ j, d j * phase (swave j x) := by
    calc
      _ = ∑ j : Bool × Fin 3, coeffSign j.1 * phase (swave j (A x + v)) := by
        apply Finset.sum_congr rfl
        intro j _
        simp [c, f, phase_add, mul_comm, mul_assoc]
      _ = _ := by rw [combine, h x]; exact (combine x).symm
  obtain ⟨j, hj, hjc⟩ := coeff_match hf swave_inj c d hc hx (true,i)
  exact ⟨j, by simpa [f, swave] using hj, by simpa [c, d, coeffSign, swave] using hjc⟩

end OMA.S_mo_324080

namespace OMA.S_mo_324080

private lemma char_wave_sum (x : E) : ∑ i, wave i x = 0 := by
  simp [Fin.sum_univ_three, wave]

private lemma wave_ne_neg (i j : Fin 3) : wave i ≠ -wave j := by
  intro h
  have he : swave (true,i) = swave (false,j) := by simpa [swave] using h
  have ht : true = false := congrArg Prod.fst (swave_inj he)
  contradiction

private lemma wave_inj : Function.Injective wave := by
  intro i j hij
  have he : swave (true,i) = swave (true,j) := by simpa [swave] using hij
  exact congrArg Prod.snd (swave_inj he)

private lemma spectral_positive (A : E ≃ₗ[ℝ] E) (v : E)
    (h : ∀ x, potential (A x + v) = potential x) :
    ∃ σ : Equiv.Perm (Fin 3), (∀ i x, wave i (A x) = wave (σ.symm i) x) ∧
      ∀ i, ∃ n : ℤ, wave i v = n := by
  classical
  choose j hj hphase using spectral_match A v h
  have hji : Function.Injective (fun i => (j i).2) := by
    intro a b hab
    have ht : (j a).2 = (j b).2 := hab
    have ha := hj a
    have hb := hj b
    simp only [swave] at ha hb
    rw [ht] at ha
    by_cases hSign : (j a).1 = (j b).1
    · rw [hSign, ← hb] at ha
      exact wave_inj (LinearMap.ext fun x => by
        obtain ⟨y, rfl⟩ := A.surjective x
        exact DFunLike.congr_fun ha y)
    · exfalso
      apply wave_ne_neg a b
      apply LinearMap.ext
      intro x
      obtain ⟨y, rfl⟩ := A.surjective x
      have ha' := DFunLike.congr_fun ha y
      have hb' := DFunLike.congr_fun hb y
      change wave a (A y) = (if (j a).1 then wave (j b).2 else -wave (j b).2) y at ha'
      change wave b (A y) = (if (j b).1 then wave (j b).2 else -wave (j b).2) y at hb'
      cases hsa : (j a).1 <;> cases hsb : (j b).1
      all_goals simp [hsa, hsb] at ha' hb' hSign
      all_goals change wave a (A y) = -wave b (A y)
      all_goals linarith
  let τ := Equiv.ofBijective (fun i => (j i).2) (Finite.injective_iff_bijective.mp hji)
  let b : Fin 3 → Bool := fun k => (j (τ.symm k)).1
  have hrew (k : Fin 3) (x : E) :
      (if b k then wave k x else -wave k x) = wave (τ.symm k) (A x) := by
    have ht : (j (τ.symm k)).2 = k := τ.apply_symm_apply k
    simpa [swave, b, ht, apply_ite (fun f : E →ₗ[ℝ] ℝ => f x)] using
      (DFunLike.congr_fun (hj (τ.symm k)) x).symm
  have hsum (x : E) : (∑ k, if b k then wave k x else -wave k x) = 0 := by
    simp_rw [hrew]
    rw [Equiv.sum_comp τ.symm fun i => wave i (A x), char_wave_sum]
  have hb01 : b 0 = b 1 := by
    have ht := hsum (EuclideanSpace.single 0 (1 : ℝ))
    cases h0 : b 0 <;> cases h1 : b 1
    all_goals norm_num [Fin.sum_univ_three, wave, PiLp.single_apply, Matrix.cons_val_two, h0, h1] at ht
    all_goals rfl
  have hb12 : b 1 = b 2 := by
    have ht := hsum (EuclideanSpace.single 1 (1 : ℝ))
    cases h0 : b 1 <;> cases h1 : b 2
    all_goals norm_num [Fin.sum_univ_three, wave, PiLp.single_apply, Matrix.cons_val_two, h0, h1] at ht
    all_goals rfl
  have heq (i : Fin 3) : b i = b 0 := by
    fin_cases i
    · rfl
    · exact hb01.symm
    · exact (hb01.trans hb12).symm
  have heq' (i : Fin 3) : (j i).1 = b 0 := by
    have he := heq (τ i)
    simpa [b] using he
  have htrue : b 0 = true := by
    cases hb0 : b 0
    · exfalso
      have hn (i : Fin 3) : phase (wave i v) = -1 := by
        simpa only [heq' i, hb0, coeffSign, Bool.false_eq_true, if_false] using hphase i
      have hh := char_wave_sum v
      rw [Fin.sum_univ_three] at hh
      have hh' := congrArg phase hh
      rw [phase_add, phase_add, hn, hn, hn] at hh'
      norm_num [phase] at hh'
    · rfl
  refine ⟨τ.symm, ?_, fun i => phase_int.mp ?_⟩
  · intro i x
    have hi := DFunLike.congr_fun (hj i) x
    change wave i (A x) = wave (j i).2 x
    simpa [swave, heq' i, htrue] using hi
  · simpa [heq' i, htrue, coeffSign] using hphase i

end OMA.S_mo_324080
namespace OMA.S_mo_324080

private lemma wave_zero (x : E) : wave 0 x = x 0 := rfl
private lemma wave_one (x : E) : wave 1 x = x 1 - x 0 := rfl
private lemma wave_two (x : E) : wave 2 x = -x 1 := rfl

private lemma wave_sum (x : E) : ∑ i, wave i x = 0 := by
  rw [Fin.sum_univ_three, wave_zero, wave_one, wave_two]
  ring

private lemma height_eq (x : E) : height x = x 2 + (x 0 + x 1) / 3 := by
  change x 2 + (1 / 3 : ℝ) * (x 0 + x 1) = _
  ring

@[simp] private lemma pack_zero (a b c : ℝ) : pack a b c 0 = a := rfl
@[simp] private lemma pack_one (a b c : ℝ) : pack a b c 1 = b := rfl
@[simp] private lemma pack_two (a b c : ℝ) : pack a b c 2 = c := rfl

private lemma pack_add (a b c d e f : ℝ) :
    pack a b c + pack d e f = pack (a+d) (b+e) (c+f) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

private lemma wave_model (σ : Equiv.Perm (Fin 3)) (t : ℝ) (x : E) (i : Fin 3) :
    wave i (model σ t x) = wave (σ.symm i) x := by
  have h := wave_sum x
  have h' := Equiv.sum_comp σ.symm (fun j => wave j x)
  rw [h, Fin.sum_univ_three] at h'
  fin_cases i
  · rfl
  · change -wave (σ.symm 2) x - wave (σ.symm 0) x = wave (σ.symm 1) x
    linarith
  · change -(-wave (σ.symm 2) x) = wave (σ.symm 2) x
    exact neg_neg _

private lemma height_model (σ : Equiv.Perm (Fin 3)) (t : ℝ) (x : E) :
    height (model σ t x) = (spin σ : ℝ) * height x + t := by
  rw [height_eq]
  simp [model]

private lemma wave_height_ext {x y : E} (hw : ∀ i, wave i x = wave i y)
    (hh : height x = height y) : x = y := by
  have h0 : x 0 = y 0 := hw 0
  have h1 : x 1 = y 1 := neg_injective (hw 2)
  rw [height_eq, height_eq, h0, h1] at hh
  have h2 := add_right_cancel hh
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma spin_ne (σ : Equiv.Perm (Fin 3)) : spin σ = 1 ∨ spin σ = -1 := by
  rcases Int.units_eq_one_or σ.sign with h | h <;> simp [spin, h]

private lemma spin_mul (σ τ : Equiv.Perm (Fin 3)) : spin (σ * τ) = spin σ * spin τ := by
  simp [spin]

private lemma spin_one : spin (1 : Equiv.Perm (Fin 3)) = 1 := by simp [spin]

private lemma model_comp (σ τ : Equiv.Perm (Fin 3)) (t u : ℝ) (x : E) :
    model σ t (model τ u x) = model (σ * τ) (t + spin σ * u) x := by
  apply wave_height_ext
  · intro i
    rw [wave_model, wave_model, wave_model]
    rfl
  · simp only [height_model, spin_mul, Int.cast_mul]
    ring

private lemma model_id (x : E) : model (1 : Equiv.Perm (Fin 3)) 0 x = x := by
  apply wave_height_ext
  · intro i
    rw [wave_model]
    rfl
  · simp [height_model, spin_one]

private def zwave (q : Fin 3 → ℤ) : Fin 3 → ℤ := ![q 0, q 1-q 0, -q 1]

private lemma wave_deck (i : Fin 3) (q : Fin 3 → ℤ) : wave i (deck q) = zwave q i := by
  fin_cases i <;> simp [wave_zero, wave_one, wave_two, deck, zwave]

private lemma twist_a (σ : Equiv.Perm (Fin 3)) :
    3 ∣ (zwave ![1,0,0] (σ.symm 0) - zwave ![1,0,0] (σ.symm 2)) - spin σ := by
  have h : ∀ p : Equiv.Perm (Fin 3),
      3 ∣ (zwave ![1,0,0] (p.symm 0) - zwave ![1,0,0] (p.symm 2)) - spin p := by decide
  exact h σ

private lemma twist_b (σ : Equiv.Perm (Fin 3)) :
    3 ∣ (zwave ![0,1,0] (σ.symm 0) - zwave ![0,1,0] (σ.symm 2)) - spin σ := by
  have h : ∀ p : Equiv.Perm (Fin 3),
      3 ∣ (zwave ![0,1,0] (p.symm 0) - zwave ![0,1,0] (p.symm 2)) - spin p := by decide
  exact h σ

private lemma twist (σ : Equiv.Perm (Fin 3)) (q : Fin 3 → ℤ) :
    3 ∣ (zwave q (σ.symm 0) - zwave q (σ.symm 2)) - spin σ * (q 0 + q 1) := by
  have hz (i : Fin 3) :
      zwave q i = q 0 * zwave ![1,0,0] i + q 1 * zwave ![0,1,0] i := by
    fin_cases i
    all_goals simp [zwave]
    all_goals ring
  obtain ⟨m,hm⟩ := twist_a σ
  obtain ⟨n,hn⟩ := twist_b σ
  refine ⟨q 0 * m + q 1 * n, ?_⟩
  simp only [hz]
  linear_combination q 0 * hm + q 1 * hn

end OMA.S_mo_324080

namespace OMA.S_mo_324080

private lemma height_deck (q : Fin 3 → ℤ) :
    height (deck q) = (q 2 : ℝ) + ((q 0 : ℝ) + q 1) / 3 := by
  rw [height_eq]
  rfl

private lemma model_deck (σ : Equiv.Perm (Fin 3)) (q : Fin 3 → ℤ) :
    model σ 0 (deck q) ∈ lattice := by
  obtain ⟨m, hm⟩ := twist σ q
  refine ⟨![zwave q (σ.symm 0), -zwave q (σ.symm 2), spin σ * q 2 - m], ?_⟩
  apply PiLp.ext
  intro i
  fin_cases i
  · change (zwave q (σ.symm 0) : ℝ) = wave (σ.symm 0) (deck q)
    rw [wave_deck]
  · change ((-zwave q (σ.symm 2) : ℤ) : ℝ) = -wave (σ.symm 2) (deck q)
    rw [wave_deck, Int.cast_neg]
  · have hh := congrArg Int.cast (β := ℝ) hm
    push_cast at hh
    change ((spin σ * q 2 - m : ℤ) : ℝ) =
      (spin σ : ℝ) * height (deck q) + 0 -
        (wave (σ.symm 0) (deck q) - wave (σ.symm 2) (deck q)) / 3
    rw [height_deck, wave_deck, wave_deck]
    push_cast
    linarith

private lemma model_zero_add (σ : Equiv.Perm (Fin 3)) (x y : E) :
    model σ 0 (x+y) = model σ 0 x + model σ 0 y := by
  apply wave_height_ext
  · intro i
    simp [wave_model]
  · simp [height_model, mul_add]

private lemma model_zero_smul (σ : Equiv.Perm (Fin 3)) (r : ℝ) (x : E) :
    model σ 0 (r • x) = r • model σ 0 x := by
  apply wave_height_ext
  · intro i
    simp [wave_model]
  · simp [height_model, mul_left_comm]

private noncomputable def modelLin (σ : Equiv.Perm (Fin 3)) : E ≃ₗ[ℝ] E where
  toFun := model σ 0
  invFun := model σ⁻¹ 0
  map_add' := model_zero_add σ
  map_smul' := model_zero_smul σ
  left_inv x := by rw [model_comp, inv_mul_cancel]; simpa using model_id x
  right_inv x := by rw [model_comp, mul_inv_cancel]; simpa using model_id x

private lemma model_lattice (σ : Equiv.Perm (Fin 3)) (x : E) :
    x ∈ lattice ↔ model σ 0 x ∈ lattice := by
  constructor
  · rintro ⟨q, rfl⟩
    exact model_deck σ q
  · rintro ⟨q, hq⟩
    have h := model_deck σ⁻¹ q
    rwa [hq, show model σ⁻¹ 0 (model σ 0 x) = x from (modelLin σ).symm_apply_apply x] at h

private lemma model_shift (σ : Equiv.Perm (Fin 3)) (t : ℝ) (x : E) :
    model σ t x = model σ 0 x + pack 0 0 t := by
  rw [model, model, pack_add]
  congr 1 <;> ring

private lemma height_sq_sign (A : E ≃ₗ[ℝ] E)
    (hh : ∀ x, (height (A x)) ^ 2 = (height x) ^ 2) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ x, height (A x) = s * height x := by
  let e := pack 0 0 1
  have he : height e = 1 := by rw [height_eq]; norm_num [e]
  let s := height (A e)
  have hss : s ^ 2 = 1 := by simpa [s, he] using hh e
  have hs : s = 1 ∨ s = -1 := by
    have ht : (s-1)*(s+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp ht with h | h <;> [left; right] <;> linarith
  refine ⟨s, hs, fun x => ?_⟩
  have hx := hh x
  have hxe := hh (x+e)
  simp only [map_add, he, ← show s = height (A e) from rfl] at hxe
  rcases hs with h | h <;> rw [h] at hxe ⊢ <;> nlinarith

private lemma sign_from_lattice (A : E ≃ₗ[ℝ] E) (σ : Equiv.Perm (Fin 3)) {s : ℝ}
    (hs : s = 1 ∨ s = -1)
    (ha : ∀ x ∈ lattice, A x ∈ lattice)
    (hw : ∀ i x, wave i (A x) = wave (σ.symm i) x)
    (hh : ∀ x, height (A x) = s * height x) : s = spin σ := by
  let q : Fin 3 → ℤ := ![1,0,0]
  obtain ⟨k, hk⟩ := ha (deck q) ⟨q, rfl⟩
  obtain ⟨m, hm⟩ := twist_a σ
  have hq : height (deck q) = 1 / 3 := by rw [height_deck]; norm_num [q, Matrix.cons_val_two]
  have h0 := hw 0 (deck q)
  have h2 := hw 2 (deck q)
  rw [← hk, wave_deck, wave_deck] at h0 h2
  change (k 0 : ℝ) = (zwave q (σ.symm 0) : ℝ) at h0
  have h2' : -(k 1 : ℝ) = (zwave q (σ.symm 2) : ℝ) := by exact_mod_cast h2
  have ht := hh (deck q)
  rw [← hk, height_deck, hq] at ht
  have ht' := congrArg (fun n : ℤ => (n : ℝ)) hm
  push_cast at ht'
  have hz : s - (spin σ : ℝ) = 3 * ((k 2 : ℝ) + m) := by
    change (zwave ![1,0,0] (σ.symm 0) : ℝ) - (zwave ![1,0,0] (σ.symm 2) : ℝ) -
      (spin σ : ℝ) = 3 * m at ht'
    dsimp [q] at h0 h2'
    linarith
  rcases hs with h | h <;> rcases spin_ne σ with h' | h'
  · simp [h,h']
  · rw [h,h'] at hz
    norm_num at hz
    have hn : (2 : ℤ) = 3 * (k 2 + m) := by exact_mod_cast hz
    omega
  · rw [h,h'] at hz
    norm_num at hz
    have hn : (-2 : ℤ) = 3 * (k 2 + m) := by exact_mod_cast hz
    omega
  · simp [h,h']

end OMA.S_mo_324080

namespace OMA.S_mo_324080

private noncomputable def flatB : E ≃L[ℝ] E :=
  (show E ≃ₗ[ℝ] E from
    { toFun := fun x => pack (Real.sqrt 2 * (x 0 - x 1/2)) (Real.sqrt (3/2) * x 1) (height x)
      invFun := fun y =>
        let b := y 1 / Real.sqrt (3/2)
        let a := y 0 / Real.sqrt 2 + b / 2
        pack a b (y 2 - (a+b)/3)
      map_add' := by
        intro x y
        apply PiLp.ext
        intro i
        fin_cases i
        · change Real.sqrt 2 * ((x 0+y 0) - (x 1+y 1)/2) =
            Real.sqrt 2 * (x 0-x 1/2) + Real.sqrt 2 * (y 0-y 1/2)
          ring
        · change Real.sqrt (3/2) * (x 1+y 1) = _
          change Real.sqrt (3/2) * (x 1+y 1) = Real.sqrt (3/2) * x 1 + Real.sqrt (3/2) * y 1
          ring
        · exact height.map_add x y
      map_smul' := by
        intro c x
        apply PiLp.ext
        intro i
        fin_cases i
        · change Real.sqrt 2 * (c*x 0 - c*x 1/2) = c * (Real.sqrt 2 * (x 0-x 1/2))
          ring
        · change Real.sqrt (3/2) * (c*x 1) = c * (Real.sqrt (3/2) * x 1)
          ring
        · exact height.map_smul c x
      left_inv := by
        intro x
        have hp : Real.sqrt 2 ≠ 0 := by positivity
        have hq : Real.sqrt (3/2 : ℝ) ≠ 0 := by positivity
        apply PiLp.ext
        intro i
        dsimp
        simp only [mul_div_cancel_left₀ _ hp, mul_div_cancel_left₀ _ hq]
        fin_cases i
        · change x 0 - x 1 / 2 + x 1 / 2 = x 0
          ring
        · rfl
        · change height x - (x 0 - x 1 / 2 + x 1 / 2 + x 1) / 3 = x 2
          rw [height_eq]
          ring
      right_inv := by
        intro y
        have hp : Real.sqrt 2 ≠ 0 := by positivity
        have hq : Real.sqrt (3/2 : ℝ) ≠ 0 := by positivity
        apply PiLp.ext
        intro i
        fin_cases i
        · dsimp
          simp only [add_sub_cancel_right, mul_div_cancel₀ _ hp]
        · dsimp
          simp only [mul_div_cancel₀ _ hq]
        · change height (pack (y 0 / Real.sqrt 2 + (y 1 / Real.sqrt (3/2))/2)
              (y 1 / Real.sqrt (3/2)) _) = y 2
          rw [height_eq, pack_zero, pack_one, pack_two]
          ring }).toContinuousLinearEquiv

private lemma flatB_spec : FlatCoordinates flatB := by
  intro x
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three,
    wave_zero, wave_one, wave_two]
  change (Real.sqrt 2 * (x 0 - x 1/2)) ^ 2 + (Real.sqrt (3/2) * x 1) ^ 2 +
    height x ^ 2 = x 0 ^ 2 + (x 1 - x 0) ^ 2 + (-x 1) ^ 2 + height x ^ 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/2)]
  ring

private lemma has_short_deck (B : E ≃L[ℝ] E) (hB : FlatCoordinates B)
    (k : Fin 3 → ℤ) (hk : k ≠ 0) : 1 ≤ ‖B (deck k)‖ := by
  have hz := hB (deck k)
  rw [Fin.sum_univ_three, wave_zero, wave_one, wave_two, height_deck] at hz
  change ‖B (deck k)‖ ^ 2 = (k 0 : ℝ) ^ 2 +
    ((k 1 : ℝ) - (k 0 : ℝ)) ^ 2 + (-(k 1 : ℝ)) ^ 2 +
      ((k 2 : ℝ) + ((k 0 : ℝ) + (k 1 : ℝ))/3) ^ 2 at hz
  have hInt (q : ℤ) (hq : q ≠ 0) : 1 ≤ (q : ℝ) ^ 2 := by
    have hq' : q ≤ -1 ∨ 1 ≤ q := by omega
    rcases hq' with hq' | hq'
    · have hh : (q : ℝ) ≤ -1 := by exact_mod_cast hq'
      nlinarith
    · have hh : (1 : ℝ) ≤ q := by exact_mod_cast hq'
      nlinarith
  have hs : 1 ≤ ‖B (deck k)‖ ^ 2 := by
    by_cases h0 : k 0 = 0
    · by_cases h1 : k 1 = 0
      · have h2 : k 2 ≠ 0 := by
          intro h2
          apply hk
          funext i
          fin_cases i <;> assumption
        simp [h0,h1] at hz
        rw [hz]
        exact hInt (k 2) h2
      · nlinarith [hInt (k 1) h1]
    · nlinarith [hInt (k 0) h0]
  nlinarith [norm_nonneg (B (deck k))]

private lemma short_deck_eq (B : E ≃L[ℝ] E) (hB : FlatCoordinates B) :
    ‖B (deck (Pi.single 2 1))‖ = 1 := by
  have hz := hB (deck (Pi.single 2 1))
  rw [Fin.sum_univ_three, wave_zero, wave_one, wave_two, height_deck] at hz
  change ‖B (deck (Pi.single 2 1))‖ ^ 2 = (((Pi.single 2 1 : Fin 3 → ℤ) 0 : ℤ) : ℝ)^2 +
    (((Pi.single 2 1 : Fin 3 → ℤ) 1 : ℤ) - ((Pi.single 2 1 : Fin 3 → ℤ) 0 : ℤ) : ℝ) ^ 2 +
      (-(((Pi.single 2 1 : Fin 3 → ℤ) 1 : ℤ) : ℝ))^2 +
      (((Pi.single 2 1 : Fin 3 → ℤ) 2 : ℤ) + (((Pi.single 2 1 : Fin 3 → ℤ) 0 : ℤ) +
        ((Pi.single 2 1 : Fin 3 → ℤ) 1 : ℤ))/3 : ℝ)^2 at hz
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  norm_num [Pi.single_apply, h02, h12] at hz
  rcases hz with h | h
  · exact h
  · linarith [norm_nonneg (B (deck (Pi.single 2 1)))]

private lemma model_norm (B : E ≃L[ℝ] E) (hB : FlatCoordinates B)
    (σ : Equiv.Perm (Fin 3)) (x : E) : ‖B (model σ 0 x)‖ = ‖B x‖ := by
  have hs : ((spin σ : ℤ) : ℝ) ^ 2 = 1 := by rcases spin_ne σ with h | h <;> norm_num [h]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [hB, hB]
  simp_rw [wave_model, Equiv.sum_comp σ.symm (fun i => (wave i x)^2), height_model, add_zero,
    mul_pow, hs, one_mul]

private lemma affine_shape (B : E ≃L[ℝ] E) (hB : FlatCoordinates B)
    (A : E ≃L[ℝ] E) (v : E) (ha : ∀ x ∈ lattice, A x ∈ lattice) (hiso : ∀ x, ‖B (A x)‖ = ‖B x‖)
    (h : ∀ x, potential (A x + v) = potential x) :
    ∃ (σ : Equiv.Perm (Fin 3)) (t : ℝ) (k : Fin 3 → ℤ),
      ∀ x, A x + v = model σ t x + deck k := by
  obtain ⟨σ, hw, hv⟩ := spectral_positive A.toLinearEquiv v h
  have hh (x : E) : (height (A x)) ^ 2 = (height x) ^ 2 := by
    have he := congrArg (fun u : ℝ => u ^ 2) (hiso x)
    rw [hB, hB] at he
    have hwa (i : Fin 3) : wave i (A x) = wave (σ.symm i) x := hw i x
    simp_rw [hwa, Equiv.sum_comp σ.symm fun i => (wave i x)^2] at he
    exact add_left_cancel he
  obtain ⟨s, hs, hh⟩ := height_sq_sign A.toLinearEquiv hh
  rw [sign_from_lattice A.toLinearEquiv σ hs ha hw hh] at hh
  have he (x : E) : A x = model σ 0 x := by
    apply wave_height_ext
    · intro i
      rw [wave_model]
      exact hw i x
    · rw [height_model, add_zero]
      exact hh x
  obtain ⟨a,ha⟩ := hv 0
  obtain ⟨b,hb⟩ := hv 2
  have hva : v 0 = a := ha
  have hvb : v 1 = -(b : ℝ) := by rw [wave_two] at hb; linarith
  have hshift : v = pack 0 0 (v 2) + deck ![a,-b,0] := by
    apply PiLp.ext
    intro i
    fin_cases i
    · simpa [pack, deck] using hva
    · simpa [pack, deck] using hvb
    · change v 2 = v 2 + ((![a,-b,0] 2 : ℤ) : ℝ)
      simp [Matrix.cons_val_two]
  refine ⟨σ, v 2, ![a,-b,0], fun x => ?_⟩
  rw [he x, show model σ (v 2) x = _ from model_shift σ (v 2) x, add_assoc]
  exact congrArg (model σ 0 x + ·) hshift

end OMA.S_mo_324080
namespace OMA.S_mo_324080
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

def deckGroup : AddSubgroup E where
  carrier := lattice
  zero_mem' := ⟨0, by ext i; simp [deck]⟩
  add_mem' := by
    rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
    exact ⟨m + n, by ext i; simp [deck]⟩
  neg_mem' := by
    rintro _ ⟨m, rfl⟩
    exact ⟨-m, by ext i; simp [deck]⟩

instance deck_countable : Countable deckGroup :=
  (Set.countable_range deck).to_subtype

lemma cube_pi : cube = (fun x : E => x.ofLp) ⁻¹'
    (Set.pi Set.univ (fun _ : Fin 3 => Set.Ico (0:ℝ) 1)) := by
  ext x
  simp [cube, Set.mem_pi]

lemma cube_measurable : MeasurableSet cube := by
  rw [cube_pi]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage
    (PiLp.volume_preserving_ofLp (Fin 3)).measurable

lemma cube_volume : volume cube = 1 := by
  rw [cube_pi, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Ico]

lemma cube_frontier : volume (frontier cube) = 0 := by
  apply Convex.addHaar_frontier
  intro x hx y hy a b ha hb hab i
  exact convex_Ico (0:ℝ) 1 (hx i) (hy i) ha hb hab

/-- Every orbit has a unique translate in the half-open cube. -/
lemma deck_repr (x : E) :
    ∃! g : deckGroup, x + (g : E) ∈ cube := by
  let k : Fin 3 → ℤ := fun i => -⌊x i⌋
  have hg : deck k ∈ deckGroup := ⟨k, rfl⟩
  refine ⟨⟨deck k, hg⟩, ?_, ?_⟩
  · intro i
    change x i + ((-⌊x i⌋ : ℤ) : ℝ) ∈ Ico (0 : ℝ) 1
    rw [Int.cast_neg, ← sub_eq_add_neg]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  · rintro ⟨g, hg'⟩ h
    obtain ⟨n, rfl⟩ := (show g ∈ Set.range deck from hg')
    have hnk : n = k := by
      funext i
      have h' : x i + (n i : ℝ) ∈ Ico (0:ℝ) 1 := h i
      have hfl : ⌊x i⌋ = -n i := by
        rw [Int.floor_eq_iff, Int.cast_neg]
        exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
      simp [k, hfl]
    exact Subtype.ext (congrArg deck hnk)

lemma cube_fundamental : IsAddFundamentalDomain deckGroup cube volume := by
  apply IsAddFundamentalDomain.mk' cube_measurable.nullMeasurableSet
  intro x
  change ∃! g : deckGroup, (g : E) + x ∈ cube
  simpa only [add_comm x] using deck_repr x

/-- An equivariant lift carries a fundamental domain to a fundamental domain. -/
lemma image_fundamental (F : E ≃ E) (A : E ≃L[ℝ] E)
    (hA : ∀ k : E, k ∈ lattice ↔ A k ∈ lattice)
    (hFi : ContDiff ℝ 1 F.symm)
    (hP : ∀ x : E, ∀ k : Fin 3 → ℤ, F (x + deck k) = F x + A (deck k)) :
    IsAddFundamentalDomain deckGroup (F '' cube) volume := by
  have hmeas : MeasurableSet (F '' cube) := by
    rw [F.image_eq_preimage_symm]
    exact cube_measurable.preimage hFi.continuous.measurable
  have he : ∀ x : E, ∀ k : deckGroup, F (x + k.val) = F x + A k.val := by
    rintro x ⟨k, hk⟩
    obtain ⟨v, rfl⟩ := (show k ∈ Set.range deck from hk)
    exact hP x v
  apply IsAddFundamentalDomain.mk' hmeas.nullMeasurableSet
  intro y
  obtain ⟨x, rfl⟩ := F.surjective y
  obtain ⟨u, hu, hu'⟩ := deck_repr x
  have ha : A u.val ∈ deckGroup := (hA _).mp u.property
  refine ⟨⟨A u.val, ha⟩, ?_, ?_⟩
  · change A u.val + F x ∈ F '' cube
    exact ⟨_, hu, (he x u).trans (add_comm _ _)⟩
  · intro g hg
    have hg' : A.symm g.val ∈ deckGroup := by
      apply (hA _).mpr
      rw [A.apply_symm_apply]
      exact g.property
    let v : deckGroup := ⟨A.symm g.val, hg'⟩
    have av : A v.val = g.val := A.apply_symm_apply _
    have hv : x + v.val ∈ cube := by
      obtain ⟨z, hz, h⟩ := hg
      have heq : F (x + v.val) = F z := by
        rw [he x v, av, h, add_comm]
        rfl
      exact (F.injective heq).symm ▸ hz
    apply Subtype.ext
    exact av.symm.trans (congrArg (fun k : deckGroup => A k.val) (hu' v hv))

theorem jacobian_mean (F : E ≃ E) (A : E ≃L[ℝ] E)
    (hA : ∀ k : E, k ∈ lattice ↔ A k ∈ lattice)
    (hF : ContDiff ℝ 1 F) (hFi : ContDiff ℝ 1 F.symm)
    (hP : ∀ x : E, ∀ k : Fin 3 → ℤ, F (x + deck k) = F x + A (deck k)) :
    (∫ x in cube, |(fderiv ℝ F x).det|) = 1 := by
  have hv : volume (F '' cube) = 1 :=
    ((image_fundamental F A hA hFi hP).measure_eq cube_fundamental).trans cube_volume
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume cube_measurable
    (f := F) (f' := fderiv ℝ F)
    (fun x _ => ((hF.differentiable one_ne_zero) x).hasFDerivAt.hasFDerivWithinAt)
    F.injective.injOn (fun _ => (1 : ℝ))
  simpa [Measure.real, hv] using h.symm

end
end OMA.S_mo_324080

namespace OMA.S_mo_324080

theorem normdet_conformal (B : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
    (D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) {s : ℝ} (hs : 0 < s)
    (h : ∀ v, ‖B (D v)‖ = s * ‖B v‖) : |D.det| = s ^ 3 := by
  let M := B.toLinearEquiv.toLinearMap.comp (D.toLinearMap.comp B.symm.toLinearEquiv.toLinearMap)
  let Q : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toLinearMap := s⁻¹ • M
      norm_map' := fun v => by
        change ‖s⁻¹ • B (D (B.symm v))‖ = ‖v‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), h, B.apply_symm_apply,
          ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul] }
  have hM : M = s • Q.toLinearMap := by
    simp [Q, smul_smul, mul_inv_cancel₀ hs.ne']
  have hc : M.det = D.toLinearMap.det := by
    let A := B.toLinearEquiv.toLinearMap
    let Ai := B.symm.toLinearEquiv.toLinearMap
    have hInv : (A.comp Ai).det = 1 := by
      have hi : A.comp Ai = LinearMap.id := by
        apply LinearMap.ext
        intro x
        exact B.apply_symm_apply x
      simp [hi]
    rw [LinearMap.det_comp] at hInv
    change (A.comp (D.toLinearMap.comp Ai)).det = D.toLinearMap.det
    rw [LinearMap.det_comp, LinearMap.det_comp, mul_left_comm, hInv, mul_one]
  have hr : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  change |D.toLinearMap.det| = s ^ 3
  rw [← hc, hM, ← LinearMap.normDet_eq_abs_det, LinearMap.normDet_smul,
    Q.normDet_eq_one, mul_one, hr, Real.norm_eq_abs, abs_of_pos hs]

end OMA.S_mo_324080

namespace OMA.S_mo_324080
open MeasureTheory Set

open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal NNReal

private abbrev C2 := Fin 2 → ℝ

private def rigidBox2 : Set C2 := Set.pi univ (fun _ : Fin 2 => Ico (0 : ℝ) 1)

private def rigidE2 : E := deck (Pi.single (2 : Fin 3) 1)

private def rigidSlice (y : C2) (t : ℝ) : E :=
  WithLp.toLp 2 ((2 : Fin 3).insertNth t y)

private theorem rigidSlice_eq (y : C2) (t : ℝ) :
    rigidSlice y t = rigidSlice y 0 + t • rigidE2 := by
  have h : ∀ i, (rigidSlice y t) i = (rigidSlice y 0 + t • rigidE2) i := by
    rw [(2 : Fin 3).forall_iff_succAbove]
    constructor
    · simp [rigidSlice, rigidE2, deck]
    · intro j
      simp [rigidSlice, rigidE2, deck]
  ext i
  exact h i

private theorem rigid_cube_integrable (g : E → ℝ) (hg : Continuous g) :
    IntegrableOn g cube := by
  let c : Set (Fin 3 → ℝ) := Set.pi univ (fun _ : Fin 3 => Icc (0 : ℝ) 1)
  have hc : IsCompact c := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hcf : IsCompact ((WithLp.toLp 2) '' c) :=
    hc.image ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous)
  apply (hg.continuousOn.integrableOn_compact (μ := volume) hcf).mono_set
  intro x hx
  refine ⟨x.ofLp, ?_, rfl⟩
  intro i _
  exact ⟨(hx i).1, (hx i).2.le⟩

private theorem rigid_cube_Fubini (g : E → ℝ) (hg : IntegrableOn g cube) :
    (∫ x in cube, g x) = ∫ y in rigidBox2, ∫ t in Ioc 0 1, g (rigidSlice y t) := by
  let e : C2 × ℝ ≃ᵐ E :=
    (MeasurableEquiv.prodComm : (C2 × ℝ) ≃ᵐ (ℝ × C2)).trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3)).symm.trans
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))
  have hswap : MeasurePreserving (MeasurableEquiv.prodComm : (C2 × ℝ) ≃ᵐ (ℝ × C2)) := by
    change MeasurePreserving Prod.swap (volume : Measure (C2 × ℝ)) (volume : Measure (ℝ × C2))
    simpa only [Measure.volume_eq_prod] using
      (Measure.measurePreserving_swap (μ := (volume : Measure C2)) (ν := (volume : Measure ℝ)))
  have hevol : MeasurePreserving e :=
    hswap.trans (((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3)).symm _).trans
        (PiLp.volume_preserving_toLp (Fin 3)))
  have he (p : C2 × ℝ) : e p = rigidSlice p.1 p.2 := rfl
  have hebox : e ⁻¹' cube = rigidBox2 ×ˢ Ico (0 : ℝ) 1 := by
    ext p
    rw [mem_preimage, he]
    change (∀ i, (rigidSlice p.1 p.2) i ∈ Ico (0 : ℝ) 1) ↔ _
    rw [(2 : Fin 3).forall_iff_succAbove]
    simp [rigidSlice, rigidBox2, and_comm]
  have hg' : IntegrableOn (fun p => g (e p)) (rigidBox2 ×ˢ Ico (0 : ℝ) 1)
      ((volume : Measure C2).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod, ← hebox]
    change IntegrableOn (g ∘ e) (e ⁻¹' cube)
    exact (hevol.integrableOn_comp_preimage e.measurableEmbedding).2 hg
  rw [← hevol.setIntegral_preimage_emb e.measurableEmbedding, hebox, Measure.volume_eq_prod,
    setIntegral_prod _ hg']
  refine setIntegral_congr_fun (MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ico) ?_
  intro y _
  simp only [he]
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]

private theorem rigid_slice_lower (B : E ≃L[ℝ] E) (F : E → E) (A : E ≃L[ℝ] E)
    (hF : ContDiff ℝ 1 F) (hP : ∀ x : E, ∀ k : Fin 3 → ℤ, F (x + deck k) = F x + A (deck k))
    (s : E → ℝ) (hC : ∀ x v, ‖B (fderiv ℝ F x v)‖ = s x * ‖B v‖)
    (he₂ : ‖B rigidE2‖ = 1) (hA₂ : 1 ≤ ‖B (A rigidE2)‖) (y : C2) :
    1 ≤ ∫ t in Ioc 0 1, s (rigidSlice y t) := by
  let u (t : ℝ) := B (F (rigidSlice y t))
  let du (t : ℝ) := B (fderiv ℝ F (rigidSlice y t) rigidE2)
  have hfun : rigidSlice y = (fun t => rigidSlice y 0 + t • rigidE2) := funext (rigidSlice_eq y)
  have hu (t : ℝ) : HasDerivAt u (du t) t := by
    have hlin : HasDerivAt (rigidSlice y) rigidE2 t := by
      rw [hfun]
      simpa only [id, one_smul] using
        (((hasDerivAt_id t).smul_const rigidE2).const_add (rigidSlice y 0))
    have hfd := (hF.differentiable (by norm_num) (rigidSlice y t)).hasFDerivAt
    exact B.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hfd.comp_hasDerivAt t hlin)
  have hdu : Continuous du := by
    have hslice : Continuous (rigidSlice y) := by
      rw [hfun]
      fun_prop
    exact B.continuous.comp (((hF.continuous_fderiv (by norm_num)).comp hslice).clm_apply continuous_const)
  have he : u 1 - u 0 = B (A rigidE2) := by
    dsimp [u]
    rw [rigidSlice_eq y 1, one_smul]
    change B (F (rigidSlice y 0 + deck (Pi.single (2 : Fin 3) 1))) - B (F (rigidSlice y 0)) = _
    rw [hP, map_add, add_sub_cancel_left]
    rfl
  calc
    1 ≤ ‖B (A rigidE2)‖ := hA₂
    _ = ‖∫ t in (0:ℝ)..1, du t‖ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hu t)
        (hdu.intervalIntegrable 0 1), he]
    _ ≤ ∫ t in Ioc 0 1, ‖du t‖ := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact norm_integral_le_integral_norm _
    _ = ∫ t in Ioc 0 1, s (rigidSlice y t) := by
      congr 1
      funext t
      exact (hC _ _).trans (by rw [he₂, mul_one])

private theorem rigid_cube_closure : cube ⊆ closure (interior cube) := by
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have hc : Convex ℝ cube := by
    intro x hx y hy a b ha hb hab i
    exact convex_Ico (0 : ℝ) 1 (hx i) (hy i) ha hb hab
  let U : Set E := (fun x : E => x.ofLp) ⁻¹'
    Set.pi univ (fun _ : Fin 3 => Ioo (0 : ℝ) 1)
  have ho : IsOpen U := (isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)).preimage L.continuous
  have hs : U ⊆ cube := fun _ hx i =>
    Ioo_subset_Ico_self (hx i (mem_univ _))
  have hi : (interior cube).Nonempty := by
    refine ⟨WithLp.toLp 2 (fun _ : Fin 3 => (1 / 2 : ℝ)), interior_maximal hs ho ?_⟩
    intro i _
    exact ⟨by norm_num, by norm_num⟩
  rw [hc.closure_interior_eq_closure_of_nonempty_interior hi]
  exact subset_closure

private theorem rigid_translate_cube (x : E) : ∃ y ∈ cube, ∃ k : Fin 3 → ℤ, x = y + deck k := by
  let k : Fin 3 → ℤ := fun i => ⌊x i⌋
  refine ⟨x - deck k, ?_, k, (sub_add_cancel _ _).symm⟩
  intro i
  change x i - (⌊x i⌋ : ℝ) ∈ Ico (0 : ℝ) 1
  exact ⟨sub_nonneg.mpr (Int.floor_le _), Int.fract_lt_one _⟩

theorem conformal_rigid_scale (B : E ≃L[ℝ] E) (F : E → E) (A : E ≃L[ℝ] E)
    (hA : ∀ k : E, k ∈ lattice ↔ A k ∈ lattice) (hF : ContDiff ℝ 1 F)
    (hP : ∀ x : E, ∀ k : Fin 3 → ℤ, F (x + deck k) = F x + A (deck k))
    (s : E → ℝ) (hs : ∀ x, 0 < s x)
    (hC : ∀ x v, ‖B (fderiv ℝ F x v)‖ = s x * ‖B v‖)
    (hJac : (∫ x in cube, s x ^ 3) = 1)
    (hshort : ∀ k : Fin 3 → ℤ, k ≠ 0 → 1 ≤ ‖B (deck k)‖)
    (he₂ : ‖B (deck (Pi.single (2 : Fin 3) 1))‖ = 1)
    (hvol : volume cube = 1) : ∀ x, s x = 1 := by
  have hsrep (x : E) : s x = ‖B (fderiv ℝ F x rigidE2)‖ := by
    simpa only [rigidE2, he₂, mul_one] using (hC x rigidE2).symm
  have hsc : Continuous s := by
    rw [funext hsrep]
    exact (B.continuous.comp ((hF.continuous_fderiv (by norm_num)).clm_apply continuous_const)).norm
  have hsper (x : E) (k : Fin 3 → ℤ) : s (x + deck k) = s x := by
    have hfd (y : E) := (hF.differentiable (by norm_num) y).hasFDerivAt
    have hder := (hfd (x + deck k)).comp x ((hasFDerivAt_id x).add_const (deck k))
    have hder' := (hfd x).add_const (A (deck k))
    have heq : (fun y => F (y + deck k)) = (fun y => F y + A (deck k)) :=
      funext fun y => hP y k
    have hd : fderiv ℝ F (x + deck k) = fderiv ℝ F x := by
      have hd₁ := hder.fderiv
      have hd₂ := hder'.fderiv
      rw [show (F ∘ (fun y => id y + deck k)) = (fun y => F y + A (deck k)) from heq,
        hd₂, ContinuousLinearMap.comp_id] at hd₁
      exact hd₁.symm
    rw [hsrep (x + deck k), hsrep x, hd]
  have hr : rigidE2 ∈ lattice := ⟨Pi.single (2 : Fin 3) 1, rfl⟩
  have hA₂ : 1 ≤ ‖B (A rigidE2)‖ := by
    obtain ⟨k, hk⟩ := (hA _).1 hr
    rw [← hk]
    apply hshort
    intro hzero
    have he0 : deck k = 0 := by subst k; ext i; simp [deck]
    have hE0 : rigidE2 = 0 :=
      A.injective (by rw [← hk, he0, map_zero])
    have he := he₂
    change ‖B rigidE2‖ = 1 at he
    simp [hE0] at he
  have hlower (y : C2) : 1 ≤ ∫ t in Ioc 0 1, s (rigidSlice y t) :=
    rigid_slice_lower B F A hF hP s hC he₂ hA₂ y
  have hi := rigid_cube_integrable s hsc
  have hboxv : volume rigidBox2 = 1 := by
    change volume (Set.pi univ (fun _ : Fin 2 => Ico (0 : ℝ) 1)) = 1
    rw [Real.volume_pi_Ico]
    simp
  have hI : 1 ≤ ∫ x in cube, s x := by
    rw [rigid_cube_Fubini s hi]
    conv_lhs => rw [← show (∫ _ : C2 in rigidBox2, (1 : ℝ)) = 1 by
      simp [measureReal_def, hboxv]]
    have hInt : IntegrableOn (fun y : C2 => ∫ t in Ioc 0 1, s (rigidSlice y t)) rigidBox2 := by
      have hc : IsCompact (Set.pi univ (fun _ : Fin 2 => Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) :=
        (isCompact_univ_pi (fun _ => isCompact_Icc)).prod isCompact_Icc
      have hg : Continuous (fun p : C2 × ℝ => s (rigidSlice p.1 p.2)) := by
        apply hsc.comp
        unfold rigidSlice
        fun_prop
      have hprod := (hg.continuousOn.integrableOn_compact (μ := volume) hc).mono_set
        (show (rigidBox2 ×ˢ Ioc 0 1) ⊆ _ from
          prod_mono (fun _ hx i hi' => Ico_subset_Icc_self (hx i hi')) Ioc_subset_Icc_self)
      have hprod' : Integrable (fun p : C2 × ℝ => s (rigidSlice p.1 p.2))
          (((volume : Measure C2).restrict rigidBox2).prod ((volume : Measure ℝ).restrict (Ioc 0 1))) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact hprod
      exact hprod'.integral_prod_left
    refine integral_mono_ae ?_ hInt (Eventually.of_forall hlower)
    exact integrableOn_const (by simp [hboxv])
  let g (x : E) := (s x - 1) ^ 2 * (s x + 2)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hgi := rigid_cube_integrable g hg
  have hgn (x : E) : 0 ≤ g x := by dsimp [g]; exact mul_nonneg (sq_nonneg _) (by linarith [hs x])
  have hi3 := rigid_cube_integrable (fun x => s x ^ 3) (hsc.pow 3)
  have ht : IntegrableOn (fun _ : E => (2 : ℝ)) cube := integrableOn_const (by simp [hvol])
  have hformula : (∫ x in cube, g x) = 1 - 3 * (∫ x in cube, s x) + 2 := by
    have he : g = fun x => (s x ^ 3 - 3 * s x) + 2 := by
      funext x
      dsimp [g]
      ring
    rw [he]
    change (∫ x in cube, (((fun x => s x ^ 3) - fun x => 3 * s x) x) + 2) = _
    rw [integral_add (hi3.sub (hi.const_mul 3)) ht]
    simp only [Pi.sub_apply]
    rw [integral_sub hi3 (hi.const_mul 3), integral_const_mul, hJac]
    simp [measureReal_def, hvol]
  have hz : (∫ x in cube, g x) = 0 :=
    le_antisymm (by linarith) (integral_nonneg hgn)
  have hae := (integral_eq_zero_iff_of_nonneg hgn hgi).1 hz
  have hzero : EqOn g (fun _ => 0) cube :=
    Measure.eqOn_of_ae_eq hae hg.continuousOn continuousOn_const rigid_cube_closure
  intro x
  obtain ⟨y, hy, k, hx⟩ := rigid_translate_cube x
  rw [hx, hsper]
  have hyz : g y = 0 := hzero hy
  have hpos : 0 < s y + 2 := by linarith [hs y]
  have hsq : (s y - 1) ^ 2 = 0 := (mul_eq_zero.mp hyz).resolve_right hpos.ne'
  nlinarith

private theorem rigid_conj_isometry (B : E ≃L[ℝ] E) (F : E ≃ E)
    (hF : ContDiff ℝ 1 F) (hFi : ContDiff ℝ 1 F.symm)
    (h : ∀ x v, ‖B (fderiv ℝ F x v)‖ = ‖B v‖) :
    Isometry (fun x : E => B (F (B.symm x))) := by
  let G : E ≃ E := (B.symm.toLinearEquiv.toEquiv.trans F).trans B.toLinearEquiv.toEquiv
  have hG : Differentiable ℝ G := by
    exact B.differentiable.comp ((hF.differentiable (by norm_num)).comp B.symm.differentiable)
  have hGi : Differentiable ℝ G.symm := by
    exact B.differentiable.comp ((hFi.differentiable (by norm_num)).comp B.symm.differentiable)
  have hnorm (x v : E) : ‖fderiv ℝ G x v‖ = ‖v‖ := by
    have hfd := (hF.differentiable (by norm_num) (B.symm x)).hasFDerivAt
    have hder : HasFDerivAt G
        (B.toContinuousLinearMap.comp ((fderiv ℝ F (B.symm x)).comp B.symm.toContinuousLinearMap)) x :=
      B.toContinuousLinearMap.hasFDerivAt.comp x
        (hfd.comp x B.symm.toContinuousLinearMap.hasFDerivAt)
    rw [hder.fderiv]
    change ‖B (fderiv ℝ F (B.symm x) (B.symm v))‖ = ‖v‖
    rw [h, B.apply_symm_apply]
  have hnormi (x v : E) : ‖fderiv ℝ G.symm x v‖ = ‖v‖ := by
    have hpair := ((hG (G.symm x)).hasFDerivAt.comp x (hGi x).hasFDerivAt).fderiv
    have hid : (G ∘ G.symm) = (id : E → E) := funext G.apply_symm_apply
    rw [hid, fderiv_id] at hpair
    rw [← hnorm (G.symm x) (fderiv ℝ G.symm x v)]
    have he := congrArg (fun D : E →L[ℝ] E => D v) hpair
    exact congrArg norm he.symm
  have hL (q : E → E) (hd : Differentiable ℝ q)
      (hq : ∀ x v, ‖fderiv ℝ q x v‖ = ‖v‖) : LipschitzWith 1 q := by
    apply lipschitzWith_of_nnnorm_fderiv_le hd
    intro x
    change ‖fderiv ℝ q x‖ ≤ (1 : ℝ)
    exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun v => by rw [hq, one_mul])
  have hg := hL G hG hnorm
  have hgi := hL G.symm hGi hnormi
  change Isometry G
  refine Isometry.of_dist_eq fun x y => le_antisymm ?_ ?_
  · simpa using hg.dist_le_mul x y
  · simpa using hgi.dist_le_mul (G x) (G y)

private theorem rigid_linear_agree (L A : E →ₗ[ℝ] E)
    (h : ∀ k : Fin 3 → ℤ, L (deck k) = A (deck k)) : L = A := by
  apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
  intro i
  have he : (EuclideanSpace.basisFun (Fin 3) ℝ) i = deck (Pi.single i 1) := by
    ext j
    by_cases e : j = i
    · subst j
      simp [deck, EuclideanSpace.basisFun_apply]
    · simp [deck, EuclideanSpace.basisFun_apply, e]
  change L ((EuclideanSpace.basisFun (Fin 3) ℝ) i) = A ((EuclideanSpace.basisFun (Fin 3) ℝ) i)
  rw [he]
  exact h _

theorem conformal_rigid (B : E ≃L[ℝ] E) (F : E ≃ E) (A : E ≃L[ℝ] E)
    (hA : ∀ k : E, k ∈ lattice ↔ A k ∈ lattice)
    (hF : ContDiff ℝ 1 F) (hFi : ContDiff ℝ 1 F.symm)
    (hP : ∀ x : E, ∀ k : Fin 3 → ℤ, F (x + deck k) = F x + A (deck k))
    (s : E → ℝ) (hs : ∀ x, 0 < s x)
    (hC : ∀ x v, ‖B (fderiv ℝ F x v)‖ = s x * ‖B v‖)
    (hJac : (∫ x in cube, s x ^ 3) = 1)
    (hshort : ∀ k : Fin 3 → ℤ, k ≠ 0 → 1 ≤ ‖B (deck k)‖)
    (he₂ : ‖B (deck (Pi.single (2 : Fin 3) 1))‖ = 1)
    (hvol : volume cube = 1) :
    (∀ x, F x = A x + F 0) ∧ (∀ x, ‖B (A x)‖ = ‖B x‖) := by
  have hs1 := conformal_rigid_scale B F A hA hF hP s hs hC hJac hshort he₂ hvol
  have h (x v : E) : ‖B (fderiv ℝ F x v)‖ = ‖B v‖ := by
    rw [hC, hs1, one_mul]
  let G : E ≃ᵢ E :=
    { toEquiv := (B.symm.toLinearEquiv.toEquiv.trans F).trans B.toLinearEquiv.toEquiv
      isometry_toFun := rigid_conj_isometry B F hF hFi h }
  let L := G.toRealLinearIsometryEquiv
  let M := B.symm.toLinearEquiv.toLinearMap.comp
    (L.toLinearEquiv.toLinearMap.comp B.toLinearEquiv.toLinearMap)
  have hL (x : E) : L (B x) = B (F x) - B (F 0) := by
    rw [IsometryEquiv.toRealLinearIsometryEquiv_apply]
    change B (F (B.symm (B x))) - B (F (B.symm 0)) = _
    rw [B.symm_apply_apply, map_zero]
  have hM (x : E) : B (M x) = L (B x) := by
    exact B.apply_symm_apply _
  have hF' (x : E) : F x = M x + F 0 := by
    apply B.injective
    rw [map_add, hM, hL, sub_add_cancel]
  have hMA : M = A.toLinearEquiv.toLinearMap := by
    apply rigid_linear_agree
    intro k
    have h₁ := hP 0 k
    rw [zero_add, hF' (deck k)] at h₁
    exact add_right_cancel (h₁.trans (add_comm _ _))
  constructor
  · intro x
    rw [hF' x, hMA]
    rfl
  · intro x
    change ‖B (A.toLinearEquiv.toLinearMap x)‖ = ‖B x‖
    rw [← hMA, hM, L.norm_map]

end OMA.S_mo_324080
namespace OMA.S_mo_324080

private lemma potential_period (x : E) (k : Fin 3 → ℤ) :
    potential (x + deck k) = potential x := by
  apply Finset.sum_congr rfl
  intro i _
  rw [map_add, wave_deck]
  convert Real.sin_add_int_mul_two_pi (2 * Real.pi * wave i x) (zwave k i) using 2
  ring

private lemma potential_model (σ : Equiv.Perm (Fin 3)) (t : ℝ) (x : E) :
    potential (model σ t x) = potential x := by
  simp_rw [potential, wave_model]
  exact Equiv.sum_comp σ.symm (fun i => Real.sin (2 * Real.pi * wave i x))

private lemma lift_classify (B : E ≃L[ℝ] E) (hB : FlatCoordinates B) (F : E ≃ E) :
    PreservesMetric B F ↔ ∃ (σ : Equiv.Perm (Fin 3)) (t : ℝ) (k : Fin 3 → ℤ),
      ∀ x, F x = model σ t x + deck k := by
  constructor
  · rintro ⟨hF, hFi, ⟨A,hA,hP⟩, hG⟩
    let s := fun x => Real.exp (potential x) / Real.exp (potential (F x))
    have hs (x : E) : 0 < s x := div_pos (Real.exp_pos _) (Real.exp_pos _)
    have hC (x v : E) : ‖B (fderiv ℝ F x v)‖ = s x * ‖B v‖ := by
      apply (mul_left_cancel₀ (Real.exp_ne_zero (potential (F x))))
      rw [hG x v]
      dsimp [s]
      field_simp
    have hdet (x : E) : |(fderiv ℝ F x).det| = s x ^ 3 :=
      normdet_conformal B _ (hs x) (hC x)
    have hj : (∫ x in cube, s x ^ 3) = 1 := by
      simp_rw [← hdet]
      exact jacobian_mean F A hA hF hFi hP
    obtain ⟨ha, hi⟩ := conformal_rigid B F A hA hF hFi hP s hs hC hj
      (has_short_deck B hB) (short_deck_eq B hB) cube_volume
    have hpot (x : E) : potential (A x + F 0) = potential x := by
      have hfe : (F : E → E) = fun y => A y + F 0 := funext ha
      have hDf : fderiv ℝ F x = A.toContinuousLinearMap := by
        rw [hfe]
        exact (A.toContinuousLinearMap.hasFDerivAt.add_const _).fderiv
      let v := pack 0 0 1
      have hv : v ≠ 0 := by
        intro h
        have ht := congrArg (fun y : E => y 2) h
        norm_num [v] at ht
      have hBv : ‖B v‖ ≠ 0 := by simp [hv]
      have hg := hG x v
      rw [hDf] at hg
      change Real.exp (potential (F x)) * ‖B (A v)‖ = _ at hg
      rw [hi, ha x] at hg
      exact Real.exp_injective (mul_right_cancel₀ hBv hg)
    obtain ⟨σ,t,k,h⟩ := affine_shape B hB A (F 0) (fun x hx => (hA x).mp hx) hi hpot
    exact ⟨σ,t,k,fun x => (ha x).trans (h x)⟩
  · rintro ⟨σ,t,k,h⟩
    let A := (modelLin σ).toContinuousLinearEquiv
    let v := pack 0 0 t + deck k
    have ha (x : E) : F x = A x + v := by
      rw [h, model_shift, add_assoc]
      rfl
    have hF : (F : E → E) = fun x => A x + v := funext ha
    have hFi : (F.symm : E → E) = fun x => A.symm (x-v) := by
      funext x
      apply A.injective
      rw [A.apply_symm_apply]
      have he : F (F.symm x) = x := F.apply_symm_apply x
      rw [ha] at he
      exact eq_sub_of_add_eq he
    refine ⟨?_, ?_, ⟨A, model_lattice σ, ?_⟩, ?_⟩
    · rw [hF]
      exact A.contDiff.add contDiff_const
    · rw [hFi]
      exact A.symm.contDiff.comp (contDiff_id.sub contDiff_const)
    · intro x j
      simp only [ha, map_add]
      exact add_right_comm _ _ _
    · intro x w
      have hDf : fderiv ℝ F x = A.toContinuousLinearMap := by
        rw [hF]
        exact (A.toContinuousLinearMap.hasFDerivAt.add_const _).fderiv
      rw [hDf, h x, potential_period, potential_model]
      change Real.exp (potential x) * ‖B (model σ 0 w)‖ = _
      rw [model_norm B hB]

private noncomputable def modelEquiv (σ : Equiv.Perm (Fin 3)) (t : ℝ) : E ≃ E where
  toFun := model σ t
  invFun := fun x => (modelLin σ).symm (x - pack 0 0 t)
  left_inv x := by
    rw [model_shift]
    change (modelLin σ).symm ((modelLin σ) x + pack 0 0 t - pack 0 0 t) = x
    rw [add_sub_cancel_right]
    exact (modelLin σ).symm_apply_apply x
  right_inv x := by
    rw [model_shift]
    change (modelLin σ) ((modelLin σ).symm (x - pack 0 0 t)) + pack 0 0 t = x
    rw [LinearEquiv.apply_symm_apply, sub_add_cancel]

end OMA.S_mo_324080

namespace OMA.S_mo_324080

theorem proj_eq_iff {x y : E} : proj x = proj y ↔ x - y ∈ lattice := by
  constructor
  · intro he
    have hi : ∀ i, ∃ n : ℤ, (n : ℝ) = x i - y i := by
      intro i
      have h := congrFun he i
      change (x i : AddCircle (1:ℝ)) = (y i : AddCircle (1:ℝ)) at h
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
      simpa only [zsmul_eq_mul, mul_one] using h
    choose k hk using hi
    exact ⟨k, PiLp.ext fun i => hk i⟩
  · rintro ⟨k, hk⟩
    funext i
    change (x i : AddCircle (1:ℝ)) = (y i : AddCircle (1:ℝ))
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact ⟨k i, by rw [zsmul_eq_mul, mul_one]; exact congrArg (fun z : E => z i) hk⟩

theorem proj_surjective : Function.Surjective proj := by
  intro y
  have h : ∀ i, ∃ z : ℝ, (z : AddCircle (1:ℝ)) = y i :=
    fun i => QuotientAddGroup.mk_surjective (y i)
  choose x hx using h
  exact ⟨WithLp.toLp 2 x, funext hx⟩

theorem proj_quotient : Topology.IsQuotientMap proj := by
  have hc : Continuous proj := continuous_pi fun i =>
    (AddCircle.continuous_mk' (1:ℝ)).comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i)
  have ho : IsOpenMap proj := by
    let f := fun (_ : Fin 3) (x : ℝ) => (x : AddCircle (1:ℝ))
    have h : IsOpenMap (Pi.map f) := IsOpenMap.piMap (f := f)
      (fun _ => QuotientAddGroup.isOpenMap_coe)
      (Filter.Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)
    exact h.comp (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).isOpenMap
  exact ho.isQuotientMap hc proj_surjective

private noncomputable def linearPart (σ : Equiv.Perm (Fin 3)) (z : Torus) : Torus :=
  proj (model σ 0 (Function.surjInv proj_surjective z))

private lemma linearPart_proj (σ : Equiv.Perm (Fin 3)) (x : E) :
    linearPart σ (proj x) = proj (model σ 0 x) := by
  let y := Function.surjInv proj_surjective (proj x)
  have hy : proj y = proj x := Function.rightInverse_surjInv proj_surjective (proj x)
  apply proj_eq_iff.mpr
  change modelLin σ y - modelLin σ x ∈ lattice
  rw [← map_sub]
  exact (model_lattice σ _).mp (proj_eq_iff.mp hy)

private lemma continuous_linearPart (σ : Equiv.Perm (Fin 3)) : Continuous (linearPart σ) := by
  rw [proj_quotient.continuous_iff, show linearPart σ ∘ proj = proj ∘ (modelLin σ) from
    funext (linearPart_proj σ)]
  exact proj_quotient.continuous.comp (modelLin σ).toLinearMap.continuous_of_finiteDimensional

private noncomputable def vertical (t : AddCircle (1:ℝ)) : Torus :=
  ![0,0,t]

private lemma continuous_vertical : Continuous vertical := by
  apply continuous_pi
  intro i
  fin_cases i <;> first | exact continuous_const | exact continuous_id

private noncomputable def torusAction (σ : Equiv.Perm (Fin 3)) :
    C(AddCircle (1:ℝ), C(Torus, Torus)) :=
  ContinuousMap.curry ⟨fun z => linearPart σ z.2 + vertical z.1,
    ((continuous_linearPart σ).comp continuous_snd).add (continuous_vertical.comp continuous_fst)⟩

private lemma torusAction_proj (σ : Equiv.Perm (Fin 3)) (t : ℝ) (x : E) :
    torusAction σ (t : AddCircle (1:ℝ)) (proj x) = proj (model σ t x) := by
  change linearPart σ (proj x) + vertical _ = _
  rw [linearPart_proj, model_shift σ t x]
  have h : proj (pack 0 0 t) = vertical (t : AddCircle (1:ℝ)) := by
    funext i
    fin_cases i <;> rfl
  rw [← h]
  funext i
  exact (AddCircle.coe_add (1:ℝ) (model σ 0 x i) (pack 0 0 t i)).symm

private lemma no_real_line_in_lattice {v : E} (hv : ∀ a : ℝ, a • v ∈ lattice) : v = 0 := by
  ext i
  change v i = 0
  by_contra hi
  obtain ⟨k, hk⟩ := hv ((1/2) / v i)
  have ha : ((k i : ℤ) : ℝ) = (1/2) / v i * v i := congrArg (fun z : E => z i) hk
  rw [div_mul_cancel₀ _ hi] at ha
  have h1 : (0:ℤ) < k i := by exact_mod_cast (by linarith : (0 : ℝ) < (k i : ℝ))
  have h2 : k i < (1:ℤ) := by exact_mod_cast (by linarith : (k i : ℝ) < 1)
  omega

private lemma action_inj (σ τ : Equiv.Perm (Fin 3)) (t u : AddCircle (1:ℝ))
    (he : torusAction σ t = torusAction τ u) : t = u ∧ σ = τ := by
  have h : ∀ z, linearPart σ z + vertical t = linearPart τ z + vertical u :=
    fun z => congrArg (fun f : C(Torus, Torus) => f z) he
  have h0 : ∀ a, linearPart a (proj 0) = 0 := by
    intro a
    rw [linearPart_proj]
    change proj (modelLin a 0) = 0
    rw [map_zero]
    rfl
  have hv := h (proj 0)
  rw [h0, h0, zero_add, zero_add] at hv
  refine ⟨congrFun hv 2, ?_⟩
  have hx : ∀ x, model σ 0 x = model τ 0 x := by
    intro x
    apply sub_eq_zero.mp
    apply no_real_line_in_lattice
    intro a
    have h' := h (proj (a • x))
    rw [hv, linearPart_proj, linearPart_proj] at h'
    rw [smul_sub, ← model_zero_smul, ← model_zero_smul]
    exact proj_eq_iff.mp (add_right_cancel h')
  have hw : Function.Injective wave := by
    intro i j hij
    have hz := congrArg (fun l : E →ₗ[ℝ] ℝ => l (pack 1 3 0)) hij
    fin_cases i <;> fin_cases j <;> norm_num [wave, pack, Matrix.cons_val_two] at hz <;> rfl
  have heq : σ.symm = τ.symm := by
    apply Equiv.ext; intro i
    apply hw
    apply LinearMap.ext
    intro x
    rw [← wave_model σ 0 x, ← wave_model τ 0 x, hx]
  exact congrArg (fun p : Equiv.Perm (Fin 3) => p.symm) heq

theorem model_homeo [TopologicalSpace (Equiv.Perm (Fin 3))]
    [DiscreteTopology (Equiv.Perm (Fin 3))] :
    ∃ ψ : (AddCircle (1:ℝ) × Equiv.Perm (Fin 3)) ≃ₜ
        {f : C(Torus, Torus) // ∃ σ t, ∀ x, f (proj x) = proj (model σ t x)},
      ∀ (σ : Equiv.Perm (Fin 3)) (t : ℝ) (x : E),
        (ψ ((t : AddCircle (1:ℝ)), σ)).1 (proj x) = proj (model σ t x) := by
  let p := fun f : C(Torus, Torus) => ∃ σ t, ∀ x, f (proj x) = proj (model σ t x)
  have hp : ∀ z : AddCircle (1:ℝ) × Equiv.Perm (Fin 3), p (torusAction z.2 z.1) := by
    rintro ⟨t, σ⟩
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective t
    exact ⟨σ, u, torusAction_proj σ u⟩
  let g : AddCircle (1:ℝ) × Equiv.Perm (Fin 3) → Subtype p :=
    fun z => ⟨torusAction z.2 z.1, hp z⟩
  have hin : Function.Injective g := by
    rintro ⟨t, σ⟩ ⟨u, τ⟩ h
    obtain ⟨rfl, rfl⟩ := action_inj σ τ t u (congrArg Subtype.val h)
    rfl
  have hout : Function.Surjective g := by
    rintro ⟨f, σ, t, hf⟩
    refine ⟨((t : AddCircle (1:ℝ)), σ), Subtype.ext ?_⟩
    apply ContinuousMap.ext
    intro z
    obtain ⟨x, rfl⟩ := proj_surjective z
    exact (torusAction_proj σ t x).trans (hf x).symm
  let e := Equiv.ofBijective g ⟨hin, hout⟩
  have hc : Continuous e := by
    apply continuous_prod_of_discrete_right.mpr
    intro σ
    exact (torusAction σ).continuous.subtype_mk (fun t => hp (t, σ))
  exact ⟨hc.homeoOfEquivCompactToT2, torusAction_proj⟩

end OMA.S_mo_324080

namespace OMA.S_mo_324080


/-- In a direct product H × S₃ the centralizer of every sixth power contains the
entire symmetric group factor. A single abelian centralizer rules that out. -/
theorem no_product_of_sixth {G : Type*} [Group G] (u : G)
    (h : ∀ g k : G, Commute g (u ^ 6) → Commute k (u ^ 6) → Commute g k)
    (H : Type*) [Group H] : ¬ Nonempty (G ≃* H × Equiv.Perm (Fin 3)) := by
  rintro ⟨e⟩
  let P := Equiv.Perm (Fin 3)
  have hexp : (e u).2 ^ 6 = 1 := by
    have he : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Fintype.card_perm, Fintype.card_fin]; decide
    rw [← he, pow_card_eq_one]
  let f : P → G := fun σ => e.symm (1, σ)
  have hf : ∀ σ : P, Commute (f σ) (u ^ 6) := by
    intro σ
    apply e.injective
    rw [map_mul, map_mul, show e (f σ) = (1, σ) from e.apply_symm_apply _]
    apply Prod.ext
    · simp
    · simp [hexp]
  let a := Equiv.swap (0 : Fin 3) 1
  let b := Equiv.swap (1 : Fin 3) 2
  have hc := h (f a) (f b) (hf a) (hf b)
  have eq := congrArg e hc.eq
  simp [f] at eq
  have ha : (a * b) 0 ≠ (b * a) 0 := by decide
  exact ha (congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) eq)

private theorem even_commute (a b : Equiv.Perm (Fin 3))
    (ha : spin a = 1) (hb : spin b = 1) : a * b = b * a := by
  have hc : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [Nat.card_eq_fintype_card, card_alternatingGroup, Fintype.card_fin]
    decide
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ := isCyclic_of_prime_card hc
  let _ : CommGroup (alternatingGroup (Fin 3)) := IsCyclic.commGroup
  let u : alternatingGroup (Fin 3) :=
    ⟨a, Equiv.Perm.mem_alternatingGroup.mpr (Units.ext ha)⟩
  let v : alternatingGroup (Fin 3) :=
    ⟨b, Equiv.Perm.mem_alternatingGroup.mpr (Units.ext hb)⟩
  exact congrArg Subtype.val (mul_comm u v)

private lemma quarter_ne_neg :
    (((1 / 4 : ℝ) : AddCircle (1:ℝ))) ≠ -((1 / 4 : ℝ) : AddCircle (1:ℝ)) := by
  intro he
  have hz := eq_neg_iff_add_eq_zero.mp he
  rw [← AddCircle.coe_add, AddCircle.coe_eq_zero_iff] at hz
  obtain ⟨n, hn⟩ := hz
  rw [zsmul_eq_mul, mul_one] at hn
  have h1 : (0:ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < (n : ℝ))
  have h2 : n < (1:ℤ) := by exact_mod_cast (by linarith : (n : ℝ) < 1)
  omega

theorem no_direct {G : Type*} [Group G] (φ : G ≃ AddCircle (1:ℝ) × Equiv.Perm (Fin 3))
    (hmul : ∀ g h, φ (g*h) = ((φ g).1 + spin (φ g).2 • (φ h).1, (φ g).2 * (φ h).2))
    (H : Type*) [Group H] : ¬ Nonempty (G ≃* H × Equiv.Perm (Fin 3)) := by
  let u := φ.symm (((1 / 24 : ℝ) : AddCircle (1:ℝ)), 1)
  have hu : φ u = (((1 / 24 : ℝ) : AddCircle (1:ℝ)), 1) := φ.apply_symm_apply _
  have hs1 : spin 1 = 1 := by simp [spin]
  have hv : φ (u ^ 6) = (((1 / 4 : ℝ) : AddCircle (1:ℝ)), 1) := by
    rw [show u ^ 6 = u * u * u * u * u * u by simp [pow_succ]]
    simp only [hmul, hu, hs1, one_smul, one_mul, ← AddCircle.coe_add]
    norm_num
  have he : ∀ g : G, Commute g (u ^ 6) → spin (φ g).2 = 1 := by
    intro g hg
    have hx := congrArg (fun z => (φ z).1) hg.eq
    rcases Int.units_eq_one_or (φ g).2.sign with h|h
    · simp [spin, h]
    · have hs : spin (φ g).2 = -1 := by simp [spin, h]
      simp only [hmul, hv, hs, hs1, neg_smul, one_smul] at hx
      rw [add_comm _ (φ g).1] at hx
      exact (quarter_ne_neg (add_left_cancel hx).symm).elim
  apply no_product_of_sixth u _ H
  intro g k hg hk
  have hg' := he g hg
  have hk' := he k hk
  apply φ.injective
  rw [hmul, hmul, hg', hk', one_smul, one_smul, add_comm, even_commute _ _ hg' hk']

end OMA.S_mo_324080
namespace OMA.S_mo_324080
local instance : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥

private lemma iso_eq_model (B : E ≃L[ℝ] E) (hB : FlatCoordinates B) :
    {f : C(Torus,Torus) | ∃ σ t, ∀ x, f (proj x) = proj (model σ t x)} =
    {f : C(Torus,Torus) |
      ∃ F : E ≃ E, PreservesMetric B F ∧ ∀ x, f (proj x) = proj (F x)} := by
  ext f
  constructor
  · rintro ⟨σ,t,h⟩
    refine ⟨modelEquiv σ t, (lift_classify B hB _).2 ⟨σ,t,0,fun x => ?_⟩, h⟩
    have hk : deck 0 = 0 := by ext i; simp [deck]
    change model σ t x = model σ t x + deck 0
    rw [hk, add_zero]
  · rintro ⟨F,hF,h⟩
    obtain ⟨σ,t,k,hk⟩ := (lift_classify B hB F).1 hF
    refine ⟨σ,t,fun x => ?_⟩
    rw [h, hk x]
    exact proj_eq_iff.mpr (by rw [add_sub_cancel_left]; exact ⟨k,rfl⟩)

end OMA.S_mo_324080

open OMA.S_mo_324080

local instance : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥

theorem OMA.solution : type_of% @OMA.S_mo_324080.main := by
  let : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  obtain ⟨ψ, hψ⟩ := model_homeo
  let p := ψ.trans (Homeomorph.setCongr (iso_eq_model flatB flatB_spec))
  have hp (σ : Equiv.Perm (Fin 3)) (t : ℝ) (x : E) :
      (p ((t : AddCircle (1 : ℝ)), σ)).1 (proj x) = proj (model σ t x) := hψ σ t x
  have hm (a b : AddCircle (1 : ℝ) × Equiv.Perm (Fin 3)) (x : Torus) :
      (p (a.1 + spin a.2 • b.1, a.2 * b.2)).1 x = (p a).1 ((p b).1 x) := by
    rcases a with ⟨t,σ⟩
    rcases b with ⟨u,τ⟩
    obtain ⟨v,rfl⟩ := QuotientAddGroup.mk_surjective t
    obtain ⟨w,rfl⟩ := QuotientAddGroup.mk_surjective u
    obtain ⟨x,rfl⟩ := proj_surjective x
    change (p ((v : AddCircle (1 : ℝ)) + spin σ • (w : AddCircle (1 : ℝ)), σ * τ)).1 (proj x) =
      (p ((v : AddCircle (1 : ℝ)), σ)).1 ((p ((w : AddCircle (1 : ℝ)), τ)).1 (proj x))
    rw [← AddCircle.coe_zsmul, ← AddCircle.coe_add, hp, hp, hp, model_comp]
    simp only [zsmul_eq_mul]
  refine ⟨flatB, flatB_spec, p, hp, hm, fun H _ => ?_⟩
  rintro ⟨e,he⟩
  let φ := e.trans p.toEquiv.symm
  have hmul (a b : H × Equiv.Perm (Fin 3)) :
      φ (a*b) = ((φ a).1 + spin (φ a).2 • (φ b).1, (φ a).2 * (φ b).2) := by
    have ha (z : H × Equiv.Perm (Fin 3)) : p (φ z) = e z := p.apply_symm_apply _
    apply p.injective
    rw [ha]
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    rw [hm, ha, ha, he]
  exact (no_direct φ hmul H) ⟨MulEquiv.refl _⟩
