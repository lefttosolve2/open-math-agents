import OMAStatements.S_mo_142275
open OMA.S_mo_142275

namespace SegreProof

variable {K A B : Type} [Field K]

lemma exists_nonzero_coord (x : A → K) (hx : x ≠ 0) : ∃ i, x i ≠ 0 := by
  classical
  by_contra! h
  apply hx
  funext i
  exact h i

def products (x : A → K) (y : B → K) : A × B → K :=
  fun p => x p.1 * y p.2

lemma products_ne_zero (x : A → K) (y : B → K) (hx : x ≠ 0) (hy : y ≠ 0) :
    products x y ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_nonzero_coord x hx
  obtain ⟨j, hj⟩ := exists_nonzero_coord y hy
  intro h
  exact mul_ne_zero hi hj (congrFun h (i, j))

def mapSecond (x : {x : A → K // x ≠ 0}) : Proj K B → Proj K (A × B) :=
  Projectivization.lift
    (fun y => Projectivization.mk K (products x.val y.val)
      (products_ne_zero x.val y.val x.property y.property)) (by
    intro y z t h
    apply (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr
    have ht : t ≠ 0 := by
      intro hz
      apply y.property
      simpa [hz] using h
    refine ⟨Units.mk0 t ht, ?_⟩
    funext p
    have hp := congrFun h p.2
    change y.val p.2 = t * z.val p.2 at hp
    change t * (x.val p.1 * z.val p.2) = x.val p.1 * y.val p.2
    rw [hp]
    ring)

def mapFirst : Proj K A → Proj K B → Proj K (A × B) :=
  Projectivization.lift mapSecond (by
    intro x z t h
    funext p
    refine Projectivization.ind ?_ p
    intro y hy
    change Projectivization.mk K (products x.val y) _ =
      Projectivization.mk K (products z.val y) _
    apply (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr
    have ht : t ≠ 0 := by
      intro hz
      apply x.property
      simpa [hz] using h
    refine ⟨Units.mk0 t ht, ?_⟩
    funext i
    have hi := congrFun h i.1
    change x.val i.1 = t * z.val i.1 at hi
    change t * (z.val i.1 * y i.2) = x.val i.1 * y i.2
    rw [hi]
    ring)

def segre (p : Proj K A × Proj K B) : Proj K (A × B) :=
  mapFirst p.1 p.2

lemma segre_injective : Function.Injective (segre (K := K) (A := A) (B := B)) := by
  rintro ⟨p, q⟩ ⟨p', q'⟩
  refine Projectivization.ind ?_ p
  intro x hx
  refine Projectivization.ind ?_ q
  intro y hy
  refine Projectivization.ind ?_ p'
  intro x' hx'
  refine Projectivization.ind ?_ q'
  intro y' hy' h
  change Projectivization.mk K (products x y) _ =
    Projectivization.mk K (products x' y') _ at h
  obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp h
  have he (a : A) (b : B) : x a * y b = t * (x' a * y' b) :=
    (congrFun ht (a, b)).symm
  obtain ⟨i, hi⟩ := exists_nonzero_coord x hx
  obtain ⟨j, hj⟩ := exists_nonzero_coord y hy
  have hxy : (t : K) * (x' i * y' j) ≠ 0 := by
    rw [← he i j]
    exact mul_ne_zero hi hj
  have ht' : (t : K) ≠ 0 := (mul_ne_zero_iff.mp hxy).1
  have hx'' : x' i ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hxy).2).1
  have hy'' : y' j ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hxy).2).2
  apply Prod.ext
  · apply (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr
    refine ⟨Units.mk0 ((t * y' j) / y j) (div_ne_zero (mul_ne_zero ht' hy'') hj), ?_⟩
    funext a
    change (t * y' j / y j) * x' a = x a
    calc
      (t * y' j / y j) * x' a = (t * (x' a * y' j)) / y j := by
        simp only [div_eq_mul_inv]
        ring
      _ = (x a * y j) / y j := by rw [he a j]
      _ = x a := mul_div_cancel_right₀ _ hj
  · apply (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr
    refine ⟨Units.mk0 ((t * x' i) / x i) (div_ne_zero (mul_ne_zero ht' hx'') hi), ?_⟩
    funext b
    change (t * x' i / x i) * y' b = y b
    calc
      (t * x' i / x i) * y' b = (t * (x' i * y' b)) / x i := by
        simp only [div_eq_mul_inv]
        ring
      _ = (x i * y b) / x i := by rw [he i b]
      _ = y b := by rw [mul_comm, mul_div_cancel_right₀ _ hi]

noncomputable def extendCoord (i : A) (u : Aff K A i) (a : A) : K := by
  classical
  exact if h : a ≠ i then u ⟨a, h⟩ else 1

noncomputable def param (i : A) (j : B) (u : Aff K A i × Aff K B j) :
    Aff K (A × B) (i, j) :=
  fun k => extendCoord i u.1 k.val.1 * extendCoord j u.2 k.val.2

def retract (i : A) (j : B) (w : Aff K (A × B) (i, j)) :
    Aff K A i × Aff K B j :=
  (fun a => w ⟨(a.val, j), fun h => a.property (congrArg Prod.fst h)⟩,
   fun b => w ⟨(i, b.val), fun h => b.property (congrArg Prod.snd h)⟩)

lemma retract_param (i : A) (j : B) :
    Function.LeftInverse (retract (K := K) i j) (param i j) := by
  intro u
  apply Prod.ext
  · funext a
    simp [retract, param, extendCoord, a.property]
  · funext b
    simp [retract, param, extendCoord, b.property]

lemma extendCoord_div (i a : A) (x : A → K) (hi : x i ≠ 0) :
    extendCoord i (fun k => x k.val / x i) a = x a / x i := by
  classical
  by_cases h : a ≠ i
  · simp [extendCoord, h]
  · have e : a = i := not_ne_iff.mp h
    subst a
    simp [extendCoord, hi]

lemma charts (i : A) (j : B) (p : Proj K A × Proj K B) :
    (chartDomain (i, j) (segre p) ↔ chartDomain i p.1 ∧ chartDomain j p.2) ∧
    (chartDomain i p.1 → chartDomain j p.2 →
      coord (i, j) (segre p) = param i j (coord i p.1, coord j p.2)) := by
  rcases p with ⟨p, q⟩
  refine Projectivization.ind ?_ p
  intro x hx
  refine Projectivization.ind ?_ q
  intro y hy
  constructor
  · change x i * y j ≠ 0 ↔ x i ≠ 0 ∧ y j ≠ 0
    exact mul_ne_zero_iff
  · intro hi hj
    change x i ≠ 0 at hi
    change y j ≠ 0 at hj
    funext k
    change x k.val.1 * y k.val.2 / (x i * y j) =
      extendCoord i (fun a => x a.val / x i) k.val.1 *
        extendCoord j (fun b => y b.val / y j) k.val.2
    rw [extendCoord_div _ _ _ hi, extendCoord_div _ _ _ hj]
    exact (div_mul_div_comm _ _ _ _).symm

end SegreProof

namespace SegreProof

variable {K A B : Type} [NontriviallyNormedField K] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B]

lemma param_smooth (i : A) (j : B) : ContDiff K ⊤ (param (K := K) i j) := by
  apply contDiff_pi.mpr
  intro k
  change ContDiff K ⊤ (fun u : Aff K A i × Aff K B j =>
    extendCoord i u.1 k.val.1 * extendCoord j u.2 k.val.2)
  apply ContDiff.mul
  · by_cases h : k.val.1 ≠ i
    · simp only [extendCoord, dif_pos h]
      fun_prop
    · simpa only [extendCoord, dif_neg h] using
        (contDiff_const : ContDiff K ⊤ (fun _ : Aff K A i × Aff K B j => (1 : K)))
  · by_cases h : k.val.2 ≠ j
    · simp only [extendCoord, dif_pos h]
      fun_prop
    · simpa only [extendCoord, dif_neg h] using
        (contDiff_const : ContDiff K ⊤ (fun _ : Aff K A i × Aff K B j => (1 : K)))

lemma retract_smooth (i : A) (j : B) : ContDiff K ⊤ (retract (K := K) i j) := by
  apply ContDiff.prodMk
  · apply contDiff_pi.mpr
    intro a
    exact contDiff_apply K K
      (⟨(a.val, j), fun h => a.property (congrArg Prod.fst h)⟩ : {p : A × B // p ≠ (i, j)})
  · apply contDiff_pi.mpr
    intro b
    exact contDiff_apply K K
      (⟨(i, b.val), fun h => b.property (congrArg Prod.snd h)⟩ : {p : A × B // p ≠ (i, j)})

lemma bound (n m : ℕ) : HasSegreBound K n m := by
  refine ⟨segre, segre_injective, ?_⟩
  intro i j
  exact ⟨param i j, retract i j, param_smooth i j, retract_smooth i j,
    retract_param i j, charts i j⟩

end SegreProof

theorem OMA.solution : type_of% @OMA.S_mo_142275.main := by
  intro n m
  exact ⟨SegreProof.bound n m, SegreProof.bound n m⟩
