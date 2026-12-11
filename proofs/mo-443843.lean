import OMAStatements.S_mo_443843

open LieAlgebra
open LieAlgebra.SpecialLinear

private abbrev S := ↥(sl (Fin 2) ℂ)
private abbrev G := S × S

private def mat (a b c : ℂ) : S :=
  ⟨!![a, b; c, -a], by
    change Matrix.trace !![a, b; c, -a] = 0
    simp [Matrix.trace, Fin.sum_univ_two]⟩

private lemma mat_eta (x : S) : mat (x.val 0 0) (x.val 0 1) (x.val 1 0) = x := by
  have hx := x.property
  change Matrix.trace x.val = 0 at hx
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at hx
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · rfl
  · change -x.val 0 0 = x.val 1 1
    linear_combination -hx

private lemma mat_zero : mat 0 0 0 = 0 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat]

private lemma mat_smul (t a b c : ℂ) :
    t • mat a b c = mat (t * a) (t * b) (t * c) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, mul_neg]

private lemma mat_lie (a b c d e f : ℂ) :
    ⁅mat a b c, mat d e f⁆ = mat (b*f-e*c) (2*(a*e-d*b)) (2*(c*d-f*a)) := by
  apply Subtype.ext
  rw [sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat] <;> ring

private def e : S := mat 0 1 0
private def f : S := mat 0 0 1
private def h : S := mat 1 0 0

private lemma e_ne : e ≠ 0 := by
  intro he
  have he' := congrArg (fun x : S => x.val 0 1) he
  change (1 : ℂ) = 0 at he'
  exact one_ne_zero he'

private lemma lie_ef : ⁅e, f⁆ = h := by
  simp [e, f, h, mat_lie]

private lemma lie_he : ⁅h, e⁆ = (2 : ℂ) • e := by
  simp [h, e, mat_lie, mat_smul]

private lemma lie_hf : ⁅h, f⁆ = (-2 : ℂ) • f := by
  rw [h, f, mat_lie, mat_smul]
  norm_num

private lemma lie_e_mat (a b c : ℂ) : ⁅e, mat a b c⁆ = mat c (-2*a) 0 := by
  simp [e, mat_lie, neg_mul]

private lemma lie_mat_e (a b c : ℂ) : ⁅mat a b c, e⁆ = mat (-c) (2*a) 0 := by
  simp [e, mat_lie]

private lemma lie_e_mat_twice (a b c : ℂ) :
    ⁅e, ⁅e, mat a b c⁆⁆ = (-2*c) • e := by
  rw [lie_e_mat, lie_e_mat]
  rw [e, mat_smul]
  simp

private lemma smul_mem_of_ne {I : LieIdeal ℂ S} {x : S} {t : ℂ}
    (ht : t ≠ 0) (hx : t • x ∈ I) : x ∈ I := by
  simpa [smul_smul, inv_mul_cancel₀ ht] using I.smul_mem t⁻¹ hx

-- If the radical contains e, the whole sl₂ triple survives every derived step.
private lemma radical_e_not_mem : e ∉ radical ℂ S := by
  let I := radical ℂ S
  intro he
  change e ∈ I at he
  have hh : h ∈ I := by
    rw [← lie_ef]
    rw [← lie_skew]
    exact I.neg_mem (I.lie_mem he)
  have hf : f ∈ I := by
    apply smul_mem_of_ne (t := -2) (by norm_num)
    rw [← lie_hf]
    rw [← lie_skew]
    exact I.neg_mem (I.lie_mem hh)
  have all (k : ℕ) :
      let D := derivedSeriesOfIdeal ℂ S k I
      e ∈ D ∧ f ∈ D ∧ h ∈ D := by
    induction k with
    | zero => exact ⟨he, hf, hh⟩
    | succ k ih =>
      obtain ⟨hek, hfk, hhk⟩ := ih
      dsimp only
      rw [derivedSeriesOfIdeal_succ]
      refine ⟨?_, ?_, ?_⟩
      · apply smul_mem_of_ne (t := 2) (by norm_num)
        rw [← lie_he]
        exact LieSubmodule.lie_mem_lie hhk hek
      · apply smul_mem_of_ne (t := -2) (by norm_num)
        rw [← lie_hf]
        exact LieSubmodule.lie_mem_lie hhk hfk
      · rw [← lie_ef]
        exact LieSubmodule.lie_mem_lie hek hfk
  obtain ⟨k, hk⟩ := IsSolvable.solvable ℂ I
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hk
  have hek := (all k).1
  change e ∈ derivedSeriesOfIdeal ℂ S k I at hek
  rw [hk] at hek
  exact e_ne (by simpa using hek)

private lemma radical_s : radical ℂ S = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  rw [← mat_eta x] at hx ⊢
  generalize x.val 0 0 = a at *
  generalize x.val 0 1 = b at *
  generalize x.val 1 0 = c at *
  let I := radical ℂ S
  have hc : c = 0 := by
    by_contra hc
    apply radical_e_not_mem
    apply smul_mem_of_ne (t := -2*c) (mul_ne_zero (by norm_num) hc)
    rw [← lie_e_mat_twice a b c]
    exact I.lie_mem (I.lie_mem hx)
  subst c
  have ha : a = 0 := by
    by_contra ha
    apply radical_e_not_mem
    apply smul_mem_of_ne (t := -2*a) (mul_ne_zero (by norm_num) ha)
    have hb : ⁅e, mat a b 0⁆ ∈ I := I.lie_mem hx
    rw [lie_e_mat] at hb
    rw [e, mat_smul]
    simpa only [mul_zero, mul_one] using hb
  subst a
  have hb : b = 0 := by
    by_contra hb
    apply radical_e_not_mem
    apply smul_mem_of_ne hb
    rw [e, mat_smul]
    simpa only [mul_zero, mul_one] using hx
  subst b
  simp [mat_zero]

private lemma radical_proj (φ : G →ₗ⁅ℂ⁆ S) (hs : Function.Surjective φ)
    {x : G} (hx : x ∈ radical ℂ G) : φ x = 0 := by
  let I := radical ℂ G
  let J := I.map φ
  let ψ : I →ₗ⁅ℂ⁆ J :=
    { toLinearMap := (φ.toLinearMap.comp I.incl.toLinearMap).codRestrict J.toSubmodule
        (fun y => LieIdeal.mem_map y.property)
      map_lie' := fun {x y} => Subtype.ext (φ.map_lie x.val y.val) }
  have hsψ : Function.Surjective ψ := by
    intro y
    obtain ⟨z, hz⟩ := LieIdeal.mem_map_of_surjective hs y.property
    exact ⟨z, Subtype.ext hz⟩
  have hJ := (LieIdeal.solvable_iff_le_radical ℂ S J).mp (hsψ.lieAlgebra_isSolvable)
  have hx' := hJ (LieIdeal.mem_map (f := φ) hx)
  rwa [radical_s, LieSubmodule.mem_bot] at hx'

private lemma radical_g : radical ℂ G = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  apply (LieSubmodule.mem_bot x).mpr
  exact Prod.ext (radical_proj _ LieHom.fst_surjective hx)
    (radical_proj _ LieHom.snd_surjective hx)

private lemma upper_bracket (b d : ℂ) : ⁅mat 0 b 0, mat 0 d 0⁆ = 0 := by
  simp [mat_lie, mat_zero]

private def Upper (x : S) : Prop := x.val 0 0 = 0 ∧ x.val 1 0 = 0

private lemma upper_repr {x : S} (hx : Upper x) : mat 0 (x.val 0 1) 0 = x := by
  simpa only [hx.1, hx.2] using mat_eta x

private lemma upper_zero : Upper 0 := ⟨rfl, rfl⟩

private lemma upper_e : Upper e := ⟨rfl, rfl⟩

private lemma upper_add {x y : S} (hx : Upper x) (hy : Upper y) : Upper (x + y) := by
  show x.val 0 0 + y.val 0 0 = 0 ∧ x.val 1 0 + y.val 1 0 = 0
  simp [hx.1, hx.2, hy.1, hy.2]

private lemma upper_smul (t : ℂ) {x : S} (hx : Upper x) : Upper (t • x) := by
  show t * x.val 0 0 = 0 ∧ t * x.val 1 0 = 0
  simp [hx.1, hx.2]

private lemma upper_lie {x y : S} (hx : Upper x) (hy : Upper y) : ⁅x, y⁆ = 0 :=
  (upper_repr hx) ▸ (upper_repr hy) ▸ upper_bracket _ _

private def n : LieSubalgebra ℂ G where
  carrier := {x | Upper x.1 ∧ Upper x.2}
  add_mem' hx hy := ⟨upper_add hx.1 hy.1, upper_add hx.2 hy.2⟩
  zero_mem' := ⟨upper_zero, upper_zero⟩
  smul_mem' t _ hx := ⟨upper_smul t hx.1, upper_smul t hx.2⟩
  lie_mem' hx hy := by
    change Upper ⁅_, _⁆ ∧ Upper ⁅_, _⁆
    rw [upper_lie hx.1 hy.1, upper_lie hx.2 hy.2]
    exact ⟨upper_zero, upper_zero⟩

private def E₁ : n := ⟨(e, 0), upper_e, upper_zero⟩
private def E₂ : n := ⟨(0, e), upper_zero, upper_e⟩

private lemma ad_map_pow (φ : G →ₗ⁅ℂ⁆ S) (x y : G) (k : ℕ) :
    φ (((ad ℂ G x)^k) y) = ((ad ℂ S (φ x))^k) (φ y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply, LieHom.map_lie, ih]

private lemma ad_nil_proj (φ : G →ₗ⁅ℂ⁆ S) (hs : Function.Surjective φ) (x : G)
    (hx : IsNilpotent (ad ℂ G x)) : IsNilpotent (ad ℂ S (φ x)) := by
  obtain ⟨k, hk⟩ := hx
  refine ⟨k, LinearMap.ext fun z => ?_⟩
  obtain ⟨y, rfl⟩ := hs z
  rw [← ad_map_pow, hk, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

private lemma ad_cube {x : S} (hx : Upper x) (y : S) :
    ((ad ℂ S x)^3) y = 0 := by
  rw [← upper_repr hx, ← mat_eta y]
  simp only [pow_succ, pow_zero, one_mul, Module.End.mul_apply, LieAlgebra.ad_apply, mat_lie]
  simp [mat_zero]

private lemma n_unipotent : OMA.S_mo_443843.Unipotent n := by
  intro x
  refine ⟨3, LinearMap.ext fun y => Prod.ext ?_ ?_⟩
  · change LieHom.fst ℂ S S (((ad ℂ G x.val)^3) y) = 0
    rw [ad_map_pow]
    exact ad_cube x.property.1 _
  · change LieHom.snd ℂ S S (((ad ℂ G x.val)^3) y) = 0
    rw [ad_map_pow]
    exact ad_cube x.property.2 _

-- Adjoint nilpotence rules out a nonzero eigenvalue on the raising vector.
private lemma coeff_zero (x : S) (hx : IsNilpotent (ad ℂ S x)) (t : ℂ)
    (ht : ⁅x, e⁆ = t • e) : t = 0 := by
  have hp (k : ℕ) : ((ad ℂ S x)^k) e = t^k • e := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [pow_succ', Module.End.mul_apply, ih, map_smul, LieAlgebra.ad_apply, ht, smul_smul]
      rw [mul_comm (t^k) t]
  obtain ⟨k, hk⟩ := hx
  have hz := hp k
  rw [hk, LinearMap.zero_apply, eq_comm, smul_eq_zero] at hz
  exact eq_zero_of_pow_eq_zero (hz.resolve_right e_ne)

private lemma upper_of_ad (x : S) (hx : IsNilpotent (ad ℂ S x))
    (hy : IsNilpotent (ad ℂ S ⁅e, x⁆)) : Upper x := by
  rw [← mat_eta x] at hx hy ⊢
  generalize x.val 0 0 = a at *
  generalize x.val 0 1 = b at *
  generalize x.val 1 0 = c at *
  have hc : c = 0 := by
    have hz := coeff_zero _ hy (2*c) (by
      rw [lie_e_mat, lie_mat_e]
      simp [e, mat_smul])
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
  subst c
  have ha : a = 0 := by
    have hz := coeff_zero _ hx (2*a) (by rw [lie_mat_e]; simp [e, mat_smul])
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
  exact ⟨ha, rfl⟩

private lemma max_upper_proj {k : LieSubalgebra ℂ G}
    (hk : OMA.S_mo_443843.Unipotent k) (φ : G →ₗ⁅ℂ⁆ S)
    (hs : Function.Surjective φ) {z x : G} (hz : z ∈ k) (he : φ z = e) (hx : x ∈ k) :
    Upper (φ x) := by
  apply upper_of_ad _ (ad_nil_proj φ hs _ (hk ⟨x, hx⟩))
  rw [← he, ← LieHom.map_lie]
  exact ad_nil_proj φ hs _ (hk ⟨⁅z,x⁆, k.lie_mem hz hx⟩)

private lemma maximal_n : Maximal OMA.S_mo_443843.Unipotent n := by
  refine ⟨n_unipotent, ?_⟩
  intro k hk hnk x hx
  exact ⟨max_upper_proj hk _ LieHom.fst_surjective (hnk E₁.property) rfl hx,
    max_upper_proj hk _ LieHom.snd_surjective (hnk E₂.property) rfl hx⟩

open scoped OMA.S_mo_443843

private abbrev N := ℂ × ℂ

private def J : Module.End ℂ N := (LinearMap.inl ℂ ℂ ℂ).comp (LinearMap.snd ℂ ℂ ℂ)

private lemma J_sq : J * J = 0 := by
  exact LinearMap.ext fun _ => rfl

private lemma J_ne : J ≠ 0 := by
  intro hJ
  have hz := congrArg Prod.fst (LinearMap.congr_fun hJ (0, 1))
  exact one_ne_zero (show (1 : ℂ) = 0 from hz)

private def weight : n →ₗ[ℂ] ℂ where
  toFun x := x.val.1.val 0 1 + x.val.2.val 0 1
  map_add' x y := by
    change (x.val.1.val 0 1 + y.val.1.val 0 1) + (x.val.2.val 0 1 + y.val.2.val 0 1) =
      (x.val.1.val 0 1 + x.val.2.val 0 1) + (y.val.1.val 0 1 + y.val.2.val 0 1)
    abel
  map_smul' t x := by
    change t * x.val.1.val 0 1 + t * x.val.2.val 0 1 = t * (x.val.1.val 0 1 + x.val.2.val 0 1)
    ring

private def rep : n →ₗ⁅ℂ⁆ Module.End ℂ N where
  toLinearMap := weight.smulRight J
  map_lie' {x y} := by
    have hn : ⁅x,y⁆ = 0 := by
      apply Subtype.ext
      exact Prod.ext (upper_lie x.property.1 y.property.1) (upper_lie x.property.2 y.property.2)
    change weight ⁅x,y⁆ • J = ⁅(weight x) • J, (weight y) • J⁆
    rw [hn, map_zero, zero_smul]
    rw [Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm,
      mul_comm (weight x) (weight y), sub_self]

private lemma rep_nil (x : n) : IsNilpotent (rep x) := by
  refine ⟨2, ?_⟩
  change ((weight x) • J)^2 = 0
  rw [pow_two, smul_mul_smul_comm, J_sq, smul_zero]

private lemma rep_E₁ : rep E₁ = J := by
  change ((1 : ℂ) + 0) • J = J
  simp

private lemma rep_E₂ : rep E₂ = J := by
  change ((0 : ℂ) + 1) • J = J
  simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443843.main) := by
  intro hmain
  obtain ⟨M, _, _, _, σ, j, p, hpj, hmaps⟩ :=
    hmain G radical_g n maximal_n N rep rep_nil
  let compress (T : Module.End ℂ M) : Module.End ℂ N := p.comp (T.comp j)
  have comm (x : n) (T : Module.End ℂ M) :
      compress ⁅σ (x : G), T⁆ = ⁅rep x, compress T⁆ := by
    apply LinearMap.ext
    intro v
    have hj (w : N) := LinearMap.congr_fun (hmaps x).1 w
    have hp (w : M) := LinearMap.congr_fun (hmaps x).2 w
    simp only [LinearMap.comp_apply] at hj hp
    simp only [compress, Ring.lie_def, LinearMap.comp_apply, LinearMap.sub_apply,
      Module.End.mul_apply, map_sub, hj, hp]
  let F : G := (f, 0)
  let H : G := (h, 0)
  have h₂ : ⁅(E₂ : G), F⁆ = 0 := by
    change (⁅(0 : S), f⁆, ⁅e, (0 : S)⁆) = 0
    simp
  have h₁ : ⁅(E₁ : G), F⁆ = H := by
    change (⁅e, f⁆, ⁅(0 : S), (0 : S)⁆) = (h, 0)
    simp [lie_ef]
  have hh : ⁅(E₁ : G), H⁆ = (-2 : ℂ) • (E₁ : G) := by
    have heh : ⁅e, h⁆ = (-2 : ℂ) • e := by
      rw [e, h, mat_lie, mat_smul]
      norm_num
    change (⁅e, h⁆, ⁅(0 : S), (0 : S)⁆) = ((-2 : ℂ) • e, (-2 : ℂ) • (0 : S))
    simp [heh]
  -- The two raising operators agree on the summand, so these compressions agree.
  have cH : compress (σ H) = 0 := by
    calc
      compress (σ H) = ⁅J, compress (σ F)⁆ := by
        simpa only [← LieHom.map_lie, h₁, rep_E₁] using comm E₁ (σ F)
      _ = 0 := by
        simpa only [← LieHom.map_lie, h₂, map_zero, rep_E₂, compress, LinearMap.comp_zero,
          LinearMap.zero_comp] using (comm E₂ (σ F)).symm
  have cE : compress (σ (E₁ : G)) = J := by
    apply LinearMap.ext
    intro v
    have hj := LinearMap.congr_fun (hmaps E₁).1 v
    have hpj' := LinearMap.congr_fun hpj (rep E₁ v)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hj hpj'
    change p (σ (E₁ : G) (j v)) = J v
    rw [hj, hpj', rep_E₁]
  have hz : (-2 : ℂ) • J = 0 := by
    have heq (t : ℂ) (T : Module.End ℂ M) : compress (t • T) = t • compress T := by
      apply LinearMap.ext
      intro v
      simp [compress]
    simpa only [← LieHom.map_lie, hh, map_smul, heq, cE, cH, lie_zero] using comm E₁ (σ H)
  exact J_ne ((smul_eq_zero.mp hz).resolve_left (by norm_num))

