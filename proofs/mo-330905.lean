import OMAStatements.S_mo_330905

/-!
The integral of a split rational function is determined by the polynomial
remainder at its inside factors. For the first integration, the coefficient
ring allows split denominators in the second contour variable. For the second
integration, it allows denominators that are nonvanishing throughout the
parameter disk.
-/

open Complex Metric Set Polynomial
open OMA.S_mo_330905

namespace OMA.Mo330905
noncomputable section

private def R : ℝ := 99 / 100
private def K : ℂ := 2 * (Real.pi : ℂ) * I
private theorem R_pos : 0 < R := by norm_num [R]
private theorem R_lt : R < 1 := by norm_num [R]

private def inner {A : Type*} [CommRing A] (p : List A) : A[X] :=
  (p.map fun t => X - C t).prod

private def outer {A : Type*} [CommRing A] (c : List A) : A[X] :=
  (c.map fun t => 1 - C t * X).prod

private theorem eval_inner {A : Type*} [CommRing A] (p : List A)
    (φ : A →+* ℂ) (z : ℂ) :
    eval₂ φ z (inner p) = (p.map fun t => z - φ t).prod := by
  induction p with
  | nil => simp [inner]
  | cons a p ih => simpa [inner] using congrArg (fun w => (z - φ a) * w) ih

private theorem eval_outer {A : Type*} [CommRing A] (c : List A)
    (φ : A →+* ℂ) (z : ℂ) :
    eval₂ φ z (outer c) = (c.map fun t => 1 - φ t * z).prod := by
  induction c with
  | nil => simp [outer]
  | cons a c ih => simpa [outer] using congrArg (fun w => (1 - φ a * z) * w) ih

private theorem inner_ne (p : List ℂ) {z : ℂ} {r : ℝ}
    (hp : ∀ t ∈ p, ‖t‖ < r) (hz : r ≤ ‖z‖) : (inner p).eval z ≠ 0 := by
  change eval₂ (RingHom.id ℂ) z (inner p) ≠ 0
  rw [eval_inner]
  apply List.prod_ne_zero
  intro ht
  obtain ⟨w, hw, he⟩ := List.mem_map.mp ht
  exact ((hp w hw).trans_le hz).ne
    (congrArg norm (sub_eq_zero.mp he).symm)

private theorem moment_integrable (p : List ℂ) (hp : ∀ t ∈ p, ‖t‖ < R)
    (a : ℂ) (k : ℕ) :
    CircleIntegrable (fun z => a * (z ^ k / (inner p).eval z)) 0 R :=
  (continuousOn_const.mul ((continuous_id.pow k).continuousOn.div
    (inner p).continuous.continuousOn fun _ hz =>
      inner_ne p hp (mem_sphere_zero_iff_norm.mp hz).ge)).circleIntegrable R_pos.le

/-- A proper fraction whose denominator degree exceeds its numerator degree by at
least two has zero integral around a circle containing all its poles. -/
private theorem low_moment (p : List ℂ) (hp : ∀ t ∈ p, ‖t‖ < R)
    (k : ℕ) (hk : k + 1 < p.length) :
    (∮ z in C(0, R), z ^ k / (inner p).eval z) = 0 := by
  let f (z : ℂ) := z ^ k / (inner p).eval z
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  by_contra! h
  let T : ℝ := max 1 (2 * Real.pi * 2 ^ (k + 1) / ‖∮ z in C(0, R), f z‖ + 1)
  have hT : 1 ≤ T := le_max_left _ _
  have hT0 : 0 < T := by linarith
  have hR : R ≤ 2 * T := by linarith [R_lt]
  have hd (z : ℂ) (hz : R ≤ ‖z‖) : DifferentiableAt ℂ f z :=
    (differentiableAt_id.pow k).div (inner p).differentiableAt (inner_ne p hp hz)
  have hi : (∮ z in C(0, 2 * T), f z) = ∮ z in C(0, R), f z :=
    circleIntegral_eq_of_differentiable_on_annulus_off_countable R_pos hR countable_empty
      (fun z hz => (hd z (by simpa using hz.2)).continuousAt.continuousWithinAt)
      (fun z hz => hd z (by have := hz.1.2; simp only [mem_closedBall, dist_zero_right, not_le] at this; exact this.le))
  change 0 < ‖∮ z in C(0, R), f z‖ at h
  have hb : ‖∮ z in C(0, 2 * T), f z‖ ≤ 2 * Real.pi * (2 * T) * ((2 * T) ^ k / T ^ p.length) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const (by positivity) fun z hz => ?_
    have hz' : ‖z‖ = 2 * T := mem_sphere_zero_iff_norm.mp hz
    have hprod : T ^ p.length ≤ ‖(inner p).eval z‖ := by
      change T ^ p.length ≤ ‖eval₂ (RingHom.id ℂ) z (inner p)‖
      rw [eval_inner]
      have ht (w : ℂ) (hw : w ∈ p) : T ≤ ‖z - w‖ := by
        have := norm_sub_norm_le z w
        rw [hz'] at this
        linarith [hp w hw, R_lt]
      have aux (l : List ℂ) (hl : ∀ w ∈ l, T ≤ ‖z - w‖) :
          T ^ l.length ≤ ‖(l.map fun w => z - w).prod‖ := by
        induction l with
        | nil => simp
        | cons w l ih =>
          simp only [List.length_cons, List.map_cons, List.prod_cons, norm_mul, pow_succ]
          rw [mul_comm (T ^ l.length) T]
          exact mul_le_mul (hl w (by simp))
            (ih (fun u hu => hl u (by simp [hu]))) (by positivity) (norm_nonneg _)
      exact aux p ht
    change ‖z ^ k / (inner p).eval z‖ ≤ _
    rw [norm_div, norm_pow, hz']
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hprod
  have hb' : ‖∮ z in C(0, R), f z‖ ≤ (2 * Real.pi * 2 ^ (k + 1)) / T := by
    rw [hi] at hb
    refine hb.trans ?_
    calc
      _ ≤ 2 * Real.pi * (2 * T) * ((2 * T) ^ k / T ^ (k + 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ hT (show k + 2 ≤ p.length by omega))
      _ = _ := by
        rw [mul_pow, pow_succ _ (k + 1), pow_succ T k, pow_succ (2 : ℝ) k]
        field_simp
  have hs : 2 * Real.pi * 2 ^ (k + 1) / ‖∮ z in C(0, R), f z‖ + 1 ≤ T :=
    le_max_right _ _
  have := (le_div_iff₀ hT0).mp hb'
  have := (div_lt_iff₀ h).mp (show 2 * Real.pi * 2 ^ (k + 1) / ‖∮ z in C(0, R), f z‖ < T by linarith)
  nlinarith

private theorem high_moment (k : ℕ) (p : List ℂ) (hp : ∀ t ∈ p, ‖t‖ < R)
    (hk : p.length = k + 1) :
    (∮ z in C(0, R), z ^ k / (inner p).eval z) = K := by
  induction k generalizing p with
  | zero =>
    obtain ⟨w, t, rfl⟩ := List.exists_cons_of_ne_nil (l := p) (by intro h; simp [h] at hk)
    have ht : t = [] := List.length_eq_zero_iff.mp (by simpa using hk)
    subst t
    have hw : w ∈ ball 0 R := by simpa using hp w (by simp)
    simpa [inner, one_div, K] using circleIntegral.integral_sub_inv_of_mem_ball hw
  | succ k ih =>
    obtain ⟨w, t, rfl⟩ := List.exists_cons_of_ne_nil (l := p) (by intro h; simp [h] at hk)
    have ht : ∀ u ∈ t, ‖u‖ < R := fun u hu => hp u (by simp [hu])
    have hn : t.length = k + 1 := by simpa using hk
    calc
      _ = ∮ z in C(0, R), z ^ k / (inner t).eval z +
          w * (z ^ k / (inner (w :: t)).eval z) := by
        refine circleIntegral.integral_congr R_pos.le fun z hz => ?_
        have hzr : R ≤ ‖z‖ := (mem_sphere_zero_iff_norm.mp hz).ge
        have hzw : z - w ≠ 0 := sub_ne_zero.mpr fun h =>
          ((hp w (by simp)).trans_le hzr).ne (congrArg norm h.symm)
        have hD := inner_ne t ht hzr
        have he : (inner (w :: t)).eval z = (z - w) * (inner t).eval z := by simp [inner]
        rw [he, pow_succ]
        field_simp
        ring
      _ = K := by
        rw [circleIntegral.integral_add (by simpa only [one_mul] using moment_integrable t ht 1 k)
              (moment_integrable (w :: t) hp w k),
            circleIntegral.integral_const_mul, ih t ht hn, low_moment (w :: t) hp k (by omega)]
        simp

private theorem outer_ne {A : Type*} [CommRing A] (c : List A) (φ : A →+* ℂ)
    {z : ℂ} (hc : ∀ t ∈ c, ‖φ t‖ * R < 1) (hz : ‖z‖ ≤ R) :
    eval₂ φ z (outer c) ≠ 0 := by
  rw [eval_outer]
  apply List.prod_ne_zero
  intro h
  obtain ⟨w, hw, he⟩ := List.mem_map.mp h
  have hn := congrArg norm (sub_eq_zero.mp he)
  rw [norm_one, norm_mul] at hn
  have := mul_le_mul_of_nonneg_left hz (norm_nonneg (φ w))
  linarith [hc w hw]

private theorem inner_map {A : Type*} [CommRing A] (p : List A) (φ : A →+* ℂ) :
    (inner p).map φ = inner (p.map φ) := by
  induction p with
  | nil => simp [inner]
  | cons a p ih =>
    change ((X - C a) * inner p).map φ = (X - C (φ a)) * inner (p.map φ)
    rw [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, ih]

private theorem inner_monic {A : Type*} [CommRing A] (p : List A) :
    (inner p).Monic := by
  induction p with
  | nil => simp [inner]
  | cons a p ih => exact (monic_X_sub_C a).mul ih

private theorem inner_degree {A : Type*} [CommRing A] [Nontrivial A] (p : List A) :
    (inner p).natDegree = p.length := by
  induction p with
  | nil => simp [inner]
  | cons a p ih =>
    change ((X - C a) * inner p).natDegree = p.length + 1
    rw [(monic_X_sub_C a).natDegree_mul (inner_monic p), natDegree_X_sub_C, ih, Nat.add_comm]

/-- Every inner linear factor is coprime to every outer linear factor. -/
private theorem split_coprime {A : Type*} [CommRing A] (p c : List A)
    (h : ∀ u ∈ p, ∀ v ∈ c, IsUnit (1 - v * u)) :
    IsCoprime (inner p) (outer c) := by
  have oneFactor (u : A) (hu : u ∈ p) : IsCoprime (X - C u) (outer c) := by
    induction c with
    | nil => simp [outer, isCoprime_one_right]
    | cons v c ih =>
      apply IsCoprime.mul_right _ (ih (fun a ha b hb => h a ha b (by simp [hb])))
      obtain ⟨e, he⟩ := h u hu v (by simp)
      refine ⟨C (↑e⁻¹ * v), C (↑e⁻¹), ?_⟩
      have hh : (↑e⁻¹ : A) * (1 - v * u) = 1 := by rw [← he]; simp
      calc
        _ = C ((↑e⁻¹ : A) * (1 - v * u)) := by simp only [map_mul, map_sub, map_one]; ring
        _ = 1 := by rw [hh, map_one]
  induction p with
  | nil => simp [inner, isCoprime_one_left]
  | cons u p ih =>
    exact (oneFactor u (by simp)).mul_left
      (ih (fun a ha b hb => h a (by simp [ha]) b hb)
        (fun a ha => oneFactor a (by simp [ha])))

private theorem inner_integral {A : Type*} [CommRing A] (P : A[X]) (p : List A)
    (φ : A →+* ℂ) (hp : ∀ u ∈ p, ‖φ u‖ < R)
    (hd : P.natDegree < p.length) :
    (∮ z in C(0, R), eval₂ φ z P / eval₂ φ z (inner p)) =
      K * φ (P.coeff (p.length - 1)) := by
  let l := p.map φ
  have hlen : l.length = p.length := List.length_map _
  have hroot (t : ℂ) (ht : t ∈ l) : ‖t‖ < R := by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    exact hp a ha
  have hden (z : ℂ) : eval₂ φ z (inner p) = (inner l).eval z := by
    rw [← eval_map, inner_map]
  have hi (i : ℕ) : CircleIntegrable
      (fun z => φ (P.coeff i) * (z ^ i / (inner l).eval z)) 0 R :=
    moment_integrable l hroot (φ (P.coeff i)) i
  have hlpos : 0 < p.length := Nat.zero_lt_of_lt hd
  calc
    _ = ∮ z in C(0, R), ∑ i ∈ Finset.range p.length,
          φ (P.coeff i) * (z ^ i / (inner l).eval z) := by
      apply circleIntegral.integral_congr R_pos.le
      intro z _
      dsimp
      rw [eval₂_eq_sum_range' φ hd, hden, Finset.sum_div]
      simp only [mul_div_assoc]
    _ = _ := by
      rw [circleIntegral.integral_fun_sum (fun i _ => hi i)]
      simp only [circleIntegral.integral_const_mul]
      rw [Finset.sum_eq_single (p.length - 1)]
      · rw [high_moment _ l hroot (by omega), mul_comm]
      · intro i hi hne
        have := Finset.mem_range.mp hi
        rw [low_moment l hroot i (by omega), mul_zero]
      · intro h
        exact (h (Finset.mem_range.mpr (by omega))).elim

/-- The contour integral of a split fraction is a coefficient of a polynomial
remainder, so it commutes with specialization of the coefficient ring. -/
private theorem integrate_split {D A : Type*} [CommRing A] [Nontrivial A]
    (φ : D → A →+* ℂ) (N : A[X]) (p c : List A) (hn : p ≠ [])
    (hp : ∀ d, ∀ u ∈ p, ‖φ d u‖ < R)
    (hc : ∀ d, ∀ v ∈ c, ‖φ d v‖ * R < 1)
    (hu : ∀ u ∈ p, ∀ v ∈ c, IsUnit (1 - v * u)) :
    ∃ a : A, ∀ d, (∮ z in C(0, R), eval₂ (φ d) z N /
      (eval₂ (φ d) z (inner p) * eval₂ (φ d) z (outer c))) = K * φ d a := by
  obtain ⟨U, V, hBezout⟩ := split_coprime p c hu
  let P := (N * V) %ₘ inner p
  let G := (N * V) /ₘ inner p
  have hdiv : P + inner p * G = N * V := modByMonic_add_div _ _
  have hdeg : P.natDegree < p.length := by
    rw [← inner_degree]
    apply natDegree_modByMonic_lt _ (inner_monic p)
    intro he
    have := inner_degree p
    rw [he, natDegree_one] at this
    exact hn (List.length_eq_zero_iff.mp this.symm)
  refine ⟨P.coeff (p.length - 1), fun d => ?_⟩
  let F (z : ℂ) := eval₂ (φ d) z P / eval₂ (φ d) z (inner p)
  let H (z : ℂ) := eval₂ (φ d) z G + eval₂ (φ d) z (N * U) / eval₂ (φ d) z (outer c)
  have he (z : ℂ) (hz : z ∈ sphere 0 R) : eval₂ (φ d) z (inner p) ≠ 0 := by
    rw [← eval_map, inner_map]
    apply inner_ne (p.map (φ d)) _ (mem_sphere_zero_iff_norm.mp hz).ge
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact hp d v hv
  have hH : DifferentiableOn ℂ H (closedBall 0 R) := by
    simp only [H, eval₂_eq_eval_map]
    refine (G.map (φ d)).differentiable.differentiableOn.add
      (((N * U).map (φ d)).differentiable.differentiableOn.div
        ((outer c).map (φ d)).differentiable.differentiableOn fun z hz => ?_)
    rw [eval_map]
    exact outer_ne c (φ d) (hc d) (by simpa using hz)
  have hiF : CircleIntegrable F 0 R := by
    simp only [F, eval₂_eq_eval_map]
    exact ((P.map (φ d)).continuous.continuousOn.div
      ((inner p).map (φ d)).continuous.continuousOn fun z hz => by simpa [eval_map] using he z hz).circleIntegrable R_pos.le
  have hiH : CircleIntegrable H 0 R :=
    (hH.continuousOn.mono sphere_subset_closedBall).circleIntegrable R_pos.le
  have hH0 : (∮ z in C(0, R), H z) = 0 :=
    (hH.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero R_pos.le
  calc
    _ = ∮ z in C(0, R), F z + H z := by
      refine circleIntegral.integral_congr R_pos.le fun z hz => ?_
      have ho := outer_ne c (φ d) (hc d) (mem_sphere_zero_iff_norm.mp hz).le
      have hid : N = P * outer c + inner p * (G * outer c + N * U) := by
        linear_combination -N * hBezout - outer c * hdiv
      have hev := congrArg (eval₂RingHom (φ d) z) hid
      change eval₂ (φ d) z N = eval₂ (φ d) z (P * outer c + inner p * (G * outer c + N * U)) at hev
      dsimp [F, H]
      simp only [eval₂_add, eval₂_mul] at hev ⊢
      field_simp [he z hz, ho]
      linear_combination hev
    _ = _ := by
      rw [circleIntegral.integral_add hiF hiH, hH0, add_zero]
      exact inner_integral P p (φ d) (hp d) hdeg

private abbrev Disk := {x : ℂ // ‖x‖ < 1 / 10}
private abbrev Contour := sphere (0 : ℂ) R

private def scalarDenoms : Submonoid ℂ[X] where
  carrier := {Q | ∀ d : Disk, Q.eval d.val ≠ 0}
  one_mem' := by simp
  mul_mem' {p q} hp hq := fun d => by
    rw [eval_mul]
    exact mul_ne_zero (hp d) (hq d)

private def A := Localization scalarDenoms

private instance : CommRing A := inferInstanceAs (CommRing (Localization scalarDenoms))
private instance : Algebra ℂ[X] A := inferInstanceAs (Algebra ℂ[X] (Localization scalarDenoms))
private instance : IsLocalization scalarDenoms A :=
  inferInstanceAs (IsLocalization scalarDenoms (Localization scalarDenoms))

private def scalarEval (d : Disk) : A →+* ℂ :=
  IsLocalization.lift (M := scalarDenoms) (g := evalRingHom d.val) fun q =>
    (show q.val.eval d.val ≠ 0 from q.prop d).isUnit

@[simp] private theorem scalarEval_map (d : Disk) (q : ℂ[X]) :
    scalarEval d (algebraMap ℂ[X] A q) = q.eval d.val :=
  IsLocalization.lift_eq _ q

private theorem scalar_unit (a : A) (ha : ∀ d, scalarEval d a ≠ 0) : IsUnit a := by
  obtain ⟨⟨n, s⟩, h⟩ := IsLocalization.surj scalarDenoms a
  change a * algebraMap ℂ[X] A s.val = algebraMap ℂ[X] A n at h
  have hn : n ∈ scalarDenoms := fun d => by
    have he := congrArg (scalarEval d) h
    simp only [map_mul, scalarEval_map] at he
    rw [← he]
    exact mul_ne_zero (ha d) (s.prop d)
  exact isUnit_of_mul_isUnit_left (h.symm ▸ IsLocalization.map_units A ⟨n, hn⟩)

private theorem inner_append {S : Type*} [CommRing S] (p q : List S) :
    inner (p ++ q) = inner p * inner q := by
  simp only [inner, List.map_append, List.prod_append]

private theorem outer_append {S : Type*} [CommRing S] (p q : List S) :
    outer (p ++ q) = outer p * outer q := by
  simp only [outer, List.map_append, List.prod_append]

private def circleDenoms : Submonoid A[X] where
  carrier := {Q | ∃ p c : List A, (∀ d, ∀ u ∈ p, ‖scalarEval d u‖ < R) ∧
    (∀ d, ∀ v ∈ c, ‖scalarEval d v‖ * R < 1) ∧ Q = inner p * outer c}
  one_mem' := ⟨[], [], by simp, by simp, by simp [inner, outer]⟩
  mul_mem' := by
    rintro Q₁ Q₂ ⟨p₁, c₁, hp₁, hc₁, rfl⟩ ⟨p₂, c₂, hp₂, hc₂, rfl⟩
    refine ⟨p₁ ++ p₂, c₁ ++ c₂, ?_, ?_, ?_⟩
    · simpa only [List.mem_append, or_imp, forall_and] using And.intro hp₁ hp₂
    · simpa only [List.mem_append, or_imp, forall_and] using And.intro hc₁ hc₂
    · rw [inner_append, outer_append, mul_mul_mul_comm]

private def B := @Localization (A[X]) inferInstance circleDenoms

private instance : CommRing B :=
  inferInstanceAs (CommRing (@Localization (A[X]) inferInstance circleDenoms))
private instance : Algebra A[X] B :=
  inferInstanceAs (Algebra A[X] (@Localization (A[X]) inferInstance circleDenoms))
private instance : IsLocalization (R := A[X]) circleDenoms B :=
  inferInstanceAs (IsLocalization (R := A[X]) circleDenoms
    (@Localization (A[X]) inferInstance circleDenoms))

private theorem circle_den_ne (d : Disk) (b : Contour) (q : ↥circleDenoms) :
    eval₂ (scalarEval d) b.val q.val ≠ 0 := by
  obtain ⟨p, c, hp, hc, hq⟩ := q.prop
  have hb := mem_sphere_zero_iff_norm.mp b.prop
  rw [hq, eval₂_mul]
  apply mul_ne_zero _ (outer_ne c (scalarEval d) (hc d) hb.le)
  rw [← eval_map, inner_map]
  apply inner_ne _ _ hb.ge
  intro u hu
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
  exact hp d v hv

private def circleEval (db : Disk × Contour) : B →+* ℂ :=
  IsLocalization.lift (R := A[X]) (S := B) (M := circleDenoms) (g := eval₂RingHom (scalarEval db.1) db.2.val)
    fun q => by
      change IsUnit (eval₂ (scalarEval db.1) db.2.val q.val)
      exact (circle_den_ne db.1 db.2 q).isUnit

@[simp] private theorem circleEval_map (db : Disk × Contour) (q : A[X]) :
    circleEval db (algebraMap A[X] B q) = eval₂ (scalarEval db.1) db.2.val q :=
  IsLocalization.lift_eq (R := A[X]) (S := B) (M := circleDenoms) _ q

private def liftScalar : A →+* B := (algebraMap (A[X]) B).comp (Polynomial.C : A →+* A[X])
private def parameter : A := algebraMap ℂ[X] A X
private def variableB : B := algebraMap (A[X]) B (X : A[X])

@[simp] private theorem scalarEval_parameter (d : Disk) :
    scalarEval d parameter = d.val := by simp [parameter]

@[simp] private theorem circleEval_lift (db : Disk × Contour) (u : A) :
    circleEval db (liftScalar u) = scalarEval db.1 u := by simp [liftScalar]

@[simp] private theorem circleEval_variable (db : Disk × Contour) :
    circleEval db variableB = db.2.val := by simp [variableB]

private theorem circle_inner_unit (u : A) (hu : ∀ d, ‖scalarEval d u‖ < R) :
    IsUnit (variableB - liftScalar u) := by
  have hm : X - C u ∈ circleDenoms :=
    ⟨[u], [], fun d v hv => by simpa [List.mem_singleton.mp hv] using hu d,
      by simp, by simp [inner, outer]⟩
  simpa [variableB, liftScalar] using IsLocalization.map_units (R := A[X]) (M := circleDenoms) B ⟨X - C u, hm⟩

private theorem circle_outer_unit (u : A) (hu : ∀ d, ‖scalarEval d u‖ * R < 1) :
    IsUnit (1 - liftScalar u * variableB) := by
  have hm : 1 - C u * X ∈ circleDenoms :=
    ⟨[], [u], by simp, fun d v hv => by simpa [List.mem_singleton.mp hv] using hu d,
      by simp [inner, outer]⟩
  simpa [variableB, liftScalar] using IsLocalization.map_units (R := A[X]) (M := circleDenoms) B ⟨1 - C u * X, hm⟩

private theorem parameter_small (d : Disk) : ‖scalarEval d parameter‖ < 1 / 10 := by
  simpa using d.prop

private theorem parameter_sq_small (d : Disk) : ‖scalarEval d (parameter ^ 2)‖ < 1 / 10 := by
  rw [map_pow, norm_pow]
  nlinarith [parameter_small d, norm_nonneg (scalarEval d parameter),
    sq_nonneg (‖scalarEval d parameter‖ - 1 / 10)]

private theorem norm_sub_one_ne {v : ℂ} (hv : ‖v‖ < 1) : 1 - v ≠ 0 := by
  intro h
  have he := sub_eq_zero.mp h
  rw [← he, norm_one] at hv
  exact (lt_irrefl _ hv)

private theorem norm_mul_small {y z : ℂ} (hy : ‖y‖ < 1 / 10) (hz : ‖z‖ ≤ 1) :
    ‖y * z‖ < 1 / 10 := by
  rw [norm_mul]
  exact ((mul_le_mul_of_nonneg_left hz (norm_nonneg y)).trans_eq (mul_one _)).trans_lt hy

private theorem outer_bound {v : ℂ} (h : ‖v‖ < R) : ‖v‖ * R < 1 := by
  exact ((mul_le_mul_of_nonneg_left R_lt.le (norm_nonneg v)).trans_eq
    (mul_one _)).trans_lt (h.trans R_lt)

private theorem inner_value (d : Disk) (b : Contour) :
    ∃ a : B, ∀ e : Disk × Contour,
      (∮ z in C(0, R), integrand z e.2.val e.1.val) = K * circleEval e a := by
  let : Nontrivial B := (circleEval (d, b)).domain_nontrivial
  have hb (e : Contour) : ‖e.val‖ = R := mem_sphere_zero_iff_norm.mp e.prop
  have hb0 (e : Contour) : e.val ≠ 0 := by
    intro he
    have := hb e
    rw [he, norm_zero] at this
    exact R_pos.ne' this.symm
  have hx (e : Disk) : ‖scalarEval e parameter‖ < R :=
    (parameter_small e).trans (by norm_num [R])
  have hx2 (e : Disk) : ‖scalarEval e (parameter ^ 2)‖ < R :=
    (parameter_sq_small e).trans (by norm_num [R])
  have hVar : IsUnit variableB := by simpa using circle_inner_unit 0 (by simp [R_pos])
  let bi : B := ↑hVar.unit⁻¹
  have hbi : variableB * bi = 1 := Units.mul_inv hVar.unit
  have evalBi (e : Disk × Contour) : circleEval e bi = e.2.val⁻¹ := by
    have h := congrArg (circleEval e) hbi
    simp only [map_mul, map_one, circleEval_variable] at h
    exact (mul_eq_one_iff_eq_inv₀ (hb0 e.2)).1 (by simpa [mul_comm] using h)
  let u := liftScalar parameter
  let l : List B := [u * variableB, u * bi, u, u]
  have hNorm (e : Disk × Contour) (v : B) (hv : v ∈ l) : ‖circleEval e v‖ < R := by
    simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · simp only [map_mul, circleEval_lift, circleEval_variable, norm_mul, hb, u]
      nlinarith [parameter_small e.1, R_pos, R_lt]
    · simp only [map_mul, circleEval_lift, evalBi, norm_mul, norm_inv, hb, u]
      rw [← div_eq_mul_inv, div_lt_iff₀ R_pos]
      exact (parameter_small e.1).trans (by norm_num [R])
    all_goals simpa [u] using hx e.1
  have h₁ : IsUnit (1 - u * variableB) := circle_outer_unit parameter fun e => outer_bound (hx e)
  have h₂ : IsUnit (1 + u * variableB) := by
    simpa [u, sub_neg_eq_add] using circle_outer_unit (-parameter) (fun e => by
      simpa using outer_bound (hx e))
  have h₃ : IsUnit (variableB - u) := circle_inner_unit parameter hx
  have h₄ : IsUnit (variableB + u) := by
    simpa [u, sub_neg_eq_add] using circle_inner_unit (-parameter) (fun e => by simpa using hx e)
  have h₅ : IsUnit (1 - u * u) := by
    have h := scalar_unit (1 - parameter * parameter) fun e => by
      simp only [map_sub, map_mul, map_one]
      exact norm_sub_one_ne ((norm_mul_small (parameter_small e) (by linarith [parameter_small e])).trans (by norm_num))
    simpa [u] using h.map liftScalar
  have h₆ : IsUnit (1 - u * u * variableB) := by
    simpa [u, pow_two] using circle_outer_unit (parameter ^ 2) (fun e => outer_bound (hx2 e))
  have h₇ : IsUnit (variableB - u * u) := by
    simpa [u, pow_two] using circle_inner_unit (parameter ^ 2) hx2
  have hBB : IsUnit (1 - (u * variableB) * (u * variableB)) := by
    convert h₁.mul h₂ using 1
    ring
  have hBI : IsUnit (1 - (u * variableB) * (u * bi)) := by
    convert h₅ using 1
    linear_combination -(u ^ 2) * hbi
  have hII : IsUnit (1 - (u * bi) * (u * bi)) := by
    convert (h₃.mul h₄).mul ((Units.isUnit hVar.unit⁻¹).pow 2) using 1
    change 1 - (u * bi) * (u * bi) = (variableB - u) * (variableB + u) * bi ^ 2
    calc
      _ = (variableB * bi) ^ 2 - (u * bi) ^ 2 := by rw [hbi]; ring
      _ = _ := by ring
  have hBU : IsUnit (1 - (u * variableB) * u) := by
    convert h₆ using 1
    ring
  have hIU : IsUnit (1 - (u * bi) * u) := by
    convert h₇.mul (Units.isUnit hVar.unit⁻¹) using 1
    change 1 - (u * bi) * u = (variableB - u * u) * bi
    linear_combination -hbi
  have hUnits (v w : B) (hv : v ∈ l) (hw : w ∈ l) : IsUnit (1 - w * v) := by
    simp only [l, List.mem_cons, List.not_mem_nil, or_false, or_self] at hv hw
    rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
    all_goals first | exact hBB | exact hBI | exact hII | exact hBU | exact hIU | exact h₅ |
      simpa only [mul_comm] using hBI | simpa only [mul_comm] using hBU | simpa only [mul_comm] using hIU
  let g : B := (1 - variableB) * variableB * (↑h₁.unit⁻¹ : B) ^ 2 * (↑h₃.unit⁻¹ : B) ^ 2
  let N : B[X] := C g * (X ^ 3 * (1 - X))
  obtain ⟨a, ha⟩ := integrate_split circleEval N l l (by simp [l]) hNorm
    (fun e v hv => outer_bound (hNorm e v hv)) (fun v hv w hw => hUnits v w hv hw)
  refine ⟨a, fun e => ?_⟩
  rw [← ha e]
  refine circleIntegral.integral_congr R_pos.le fun z hz => ?_
  have hz0 : z ≠ 0 := hb0 ⟨z, hz⟩
  have evalInv (v : B) (h : IsUnit v) :
      circleEval e (↑h.unit⁻¹ : B) = (circleEval e v)⁻¹ := by
    have hh := congrArg (circleEval e) (Units.inv_mul h.unit)
    simp only [map_mul, map_one, IsUnit.unit_spec] at hh
    exact (mul_eq_one_iff_eq_inv₀ ((h.map (circleEval e)).ne_zero)).1 hh
  simp only [N, g, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, eval₂_sub, eval₂_one,
    eval_inner, eval_outer, l, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, map_mul, map_sub, map_one, map_pow, evalInv, circleEval_variable, circleEval_lift,
    scalarEval_parameter, evalBi, u]
  set x : ℂ := e.1.val
  set w : ℂ := e.2.val
  have normInv (y : ℂ) (hy : y ≠ 0) : y⁻¹ * y = 1 := inv_mul_cancel₀ hy
  have hlin (y v : ℂ) (hy : y ≠ 0) : 1 - y⁻¹ * v = (y - v) * y⁻¹ := by
    linear_combination -(normInv y hy)
  have hnum (y : ℂ) (hy : y ≠ 0) : y⁻¹ - 1 = (1 - y) * y⁻¹ := by
    linear_combination normInv y hy
  have hz₁ : 1 - z⁻¹ * w * x = (z - x * w) * z⁻¹ := by
    simpa only [mul_left_comm, mul_assoc, mul_comm] using hlin z (x * w) hz0
  have hz₂ : 1 - z⁻¹ * w⁻¹ * x = (z - x * w⁻¹) * z⁻¹ := by
    simpa only [mul_left_comm, mul_assoc, mul_comm] using hlin z (x * w⁻¹) hz0
  unfold integrand
  rw [hnum z hz0, hnum w (hb0 e.2), hz₁, hz₂, hlin z x hz0, hlin w x (hb0 e.2)]
  simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow, inv_inv, mul_pow]
  have H (v : ℂ) : v = (z⁻¹ * z) * (w⁻¹ * w) * v := by
    rw [normInv z hz0, normInv w (hb0 e.2), one_mul, one_mul]
  symm
  calc
    _ = (z⁻¹ * z) * (w⁻¹ * w) * _ := H _
    _ = _ := by ring_nf

private theorem scalar_exists (v : A) :
    ∃ P Q : ℂ[X], ∀ x : Disk, Q.eval x.val ≠ 0 ∧
      scalarEval x v = P.eval x.val / Q.eval x.val := by
  obtain ⟨⟨P, Q⟩, h⟩ := IsLocalization.surj scalarDenoms v
  refine ⟨P, Q.val, fun x => ⟨Q.prop x, ?_⟩⟩
  have he := congrArg (scalarEval x) h
  simp only [map_mul, scalarEval_map] at he
  exact eq_div_of_mul_eq (Q.prop x) he

private theorem double_value : ∃ v : A, ∀ x : Disk,
    doubleIntegral x.val = K * (K * scalarEval x v) := by
  let d : Disk := ⟨0, by norm_num⟩
  let b : Contour := ⟨(R : ℂ), by simp [Contour, abs_of_pos R_pos]⟩
  let : Nontrivial A := (scalarEval d).domain_nontrivial
  obtain ⟨v, hv⟩ := inner_value d b
  obtain ⟨⟨N, Q⟩, hN⟩ := IsLocalization.surj (R := A[X]) circleDenoms v
  obtain ⟨p, c, hp, hc, hQ⟩ := Q.prop
  have he (x : Disk) (z : Contour) : circleEval (x, z) v =
      eval₂ (scalarEval x) z.val N /
        (eval₂ (scalarEval x) z.val (inner p) * eval₂ (scalarEval x) z.val (outer c)) := by
    have hh := congrArg (circleEval (x, z)) hN
    simp only [map_mul, circleEval_map] at hh
    have hd := circle_den_ne x z Q
    rw [hQ, eval₂_mul] at hh hd
    exact eq_div_of_mul_eq hd hh
  have hchange (x : Disk) : doubleIntegral x.val =
      K * ∮ z in C(0, R), eval₂ (scalarEval x) z N /
        (eval₂ (scalarEval x) z (inner p) * eval₂ (scalarEval x) z (outer c)) := by
    rw [← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr R_pos.le fun z hz => ?_
    exact (hv (x, ⟨z, hz⟩)).trans (congrArg (K * ·) (he x ⟨z, hz⟩))
  by_cases hn : p = []
  · subst p
    refine ⟨0, fun x => ?_⟩
    rw [hchange]
    simp only [inner, List.map_nil, List.prod_nil, eval₂_one, one_mul, map_zero, mul_zero]
    have hd : DifferentiableOn ℂ (fun z => eval₂ (scalarEval x) z N /
        eval₂ (scalarEval x) z (outer c)) (closedBall 0 R) := by
      simp only [eval₂_eq_eval_map]
      refine (N.map (scalarEval x)).differentiable.differentiableOn.div
        ((outer c).map (scalarEval x)).differentiable.differentiableOn fun z hz => ?_
      rw [eval_map]
      exact outer_ne c (scalarEval x) (hc x) (by simpa using hz)
    rw [(hd.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero R_pos.le, mul_zero]
  · have hu (u : A) (hu' : u ∈ p) (w : A) (hw : w ∈ c) : IsUnit (1 - w * u) := by
      apply scalar_unit
      intro x
      simp only [map_sub, map_mul, map_one]
      apply norm_sub_one_ne
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hp x u hu').le (norm_nonneg _)).trans_lt (hc x w hw)
    obtain ⟨a, ha⟩ := integrate_split scalarEval N p c hn hp hc hu
    exact ⟨a, fun x => (hchange x).trans (congrArg (K * ·) (ha x))⟩

end
end OMA.Mo330905

open OMA.Mo330905 in
theorem OMA.solution : type_of% @OMA.S_mo_330905.main := by
  obtain ⟨v, hv⟩ := double_value
  obtain ⟨P, Q, h⟩ := scalar_exists v
  refine ⟨C (K * K) * P, Q, fun x hx => ?_⟩
  obtain ⟨hQ, hP⟩ := h ⟨x, hx⟩
  refine ⟨hQ, ?_⟩
  rw [hv ⟨x, hx⟩, hP, eval_mul, eval_C, ← mul_assoc, mul_div_assoc]
