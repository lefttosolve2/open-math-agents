import OMAStatements.S_mo_485088

-- Credit: @Qianfanshuihe
-- MO 485088. Finite edge counters give a marked quotient at each level.

namespace OMA.S_mo_485088

/-- The second component of a walk is translated by a vector depending only
on its starting vertex and its word. -/
theorem walk_translation {d : ℕ} {Q : Type} [Group Q] (n : ℕ)
    (f : FreeGroup (Fin d) →* Q) (x : FreeGroup (Fin d)) (q : Q) :
    ∃ u : Q × Fin d → ZMod n, ∀ v : Q × Fin d → ZMod n,
      walk n f x (q, v) = (f x * q, v + u) := by
  classical
  induction x using FreeGroup.induction_on generalizing q with
  | C1 => exact ⟨0, fun v => by simp⟩
  | of i =>
    refine ⟨Pi.single (q, i) 1, fun v => ?_⟩
    rw [walk, FreeGroup.lift_apply_of]
    rfl
  | inv_of i ih =>
    obtain ⟨u, hu⟩ := ih ((f (FreeGroup.of i))⁻¹ * q)
    refine ⟨-u, fun v => ?_⟩
    rw [map_inv, map_inv]
    apply (walk n f (FreeGroup.of i)).injective
    rw [hu]
    simp
  | mul x y ihx ihy =>
    obtain ⟨b, hb⟩ := ihy q
    obtain ⟨a, ha⟩ := ihx (f y * q)
    refine ⟨b + a, fun v => ?_⟩
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, hb, ha, mul_assoc, add_assoc]

/-- Words closing up in the base group act by commuting translations in every fiber. -/
theorem loops_commute {d : ℕ} {Q : Type} [Group Q] (n : ℕ)
    (f : FreeGroup (Fin d) →* Q) (x y : FreeGroup (Fin d))
    (hx : f x = 1) (hy : f y = 1) : Commute (walk n f x) (walk n f y) := by
  change walk n f x * walk n f y = walk n f y * walk n f x
  apply Equiv.ext
  rintro ⟨q, v⟩
  obtain ⟨a, ha⟩ := walk_translation n f x q
  obtain ⟨b, hb⟩ := walk_translation n f y q
  simp only [hx, one_mul] at ha
  simp only [hy, one_mul] at hb
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hb, ha, ha, hb, add_right_comm]

end OMA.S_mo_485088

namespace OMA.S_mo_485088

private theorem schreier_step {I A : Type} [Fintype I] [DecidableEq I] [CommGroup A]
    {n : ℕ} [NeZero n] (e : I → A) (he : ∀ i, e i ^ n = 1)
    (v : I → ZMod n) (j : I) :
    (∏ i, e i ^ ((v + Pi.single j 1 : I → ZMod n) i).val) = e j * ∏ i, e i ^ (v i).val := by
  have h : ∀ i, e i ^ ((v + Pi.single j 1 : I → ZMod n) i).val =
      (if i = j then e i else 1) * e i ^ (v i).val := by
    intro i
    by_cases hij : i = j
    · subst i
      simp only [Pi.add_apply, Pi.single_eq_same, if_true, ZMod.val_add,
        ← pow_eq_pow_mod _ (he j), pow_add, ZMod.val_one_eq_one_mod, pow_one]
      exact mul_comm _ _
    · simp [hij]
  simp_rw [h]
  rw [Finset.prod_mul_distrib]
  simp

private theorem schreier_equivariant {d : ℕ} {T W : Type} [Group T]
    (ρ : FreeGroup (Fin d) →* Equiv.Perm W) (θ : FreeGroup (Fin d) →* T) (D : W → T)
    (h : ∀ i p, D (ρ (FreeGroup.of i) p) = θ (FreeGroup.of i) * D p) :
    ∀ x p, D (ρ x p) = θ x * D p := by
  intro x
  induction x using FreeGroup.induction_on with
  | C1 => simp
  | of i => exact h i
  | inv_of i ih =>
    intro p
    rw [map_inv, map_inv, eq_inv_mul_iff_mul_eq, ← ih]
    simp
  | mul x y hx hy =>
    intro p
    rw [map_mul, Equiv.Perm.mul_apply, hx, hy, map_mul, mul_assoc]

/-- The edge counters retain every quotient in which the kernel over Q is abelian
and has exponent dividing n. -/
theorem path_kernel {d : ℕ} {Q T : Type} [Group Q] [Group T]
    (n : ℕ) [NeZero n] [Finite Q] (f : FreeGroup (Fin d) →* Q) (hf : Function.Surjective f)
    (θ : FreeGroup (Fin d) →* T) (ht : ∀ y : T, y ^ n = 1)
    (hk : ∀ x y, f x = 1 → f y = 1 → Commute (θ x) (θ y)) :
    (walk n f).ker ≤ θ.ker := by
  classical
  let _ := Fintype.ofFinite Q
  choose s hs using hf
  let A : Subgroup T := f.ker.map θ
  let _ : CommGroup A := { (inferInstance : Group A) with
    mul_comm := by
      rintro ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩
      exact Subtype.ext (hk x y hx hy).eq }
  let label (b : Q × Fin d) := (s (f (FreeGroup.of b.2) * b.1))⁻¹ *
      FreeGroup.of b.2 * s b.1
  have label_mem (b : Q × Fin d) : label b ∈ f.ker := by
    rw [MonoidHom.mem_ker]
    simp [label, hs, mul_assoc]
  let e (b : Q × Fin d) : A := ⟨θ (label b), label b, label_mem b, rfl⟩
  have he (b : Q × Fin d) : e b ^ n = 1 := by
    exact Subtype.ext (ht (e b))
  let acc (v : Q × Fin d → ZMod n) : A := ∏ b, e b ^ (v b).val
  let D (p : State d n Q) := θ (s p.1) * (acc p.2 : T)
  have hD (i : Fin d) (p : State d n Q) :
      D (walk n f (FreeGroup.of i) p) = θ (FreeGroup.of i) * D p := by
    rw [walk, FreeGroup.lift_apply_of]
    change θ (s (f (FreeGroup.of i) * p.1)) * (acc (p.2 + Pi.single (p.1, i) 1) : T) =
      θ (FreeGroup.of i) * (θ (s p.1) * (acc p.2 : T))
    have hstep : acc (p.2 + Pi.single (p.1, i) 1) = e (p.1, i) * acc p.2 :=
      schreier_step e he p.2 (p.1, i)
    rw [hstep, Subgroup.coe_mul]
    change θ (s (f (FreeGroup.of i) * p.1)) * (θ (label (p.1, i)) * _) = _
    simp [label, mul_assoc]
  intro x hx
  rw [MonoidHom.mem_ker] at hx ⊢
  have h := schreier_equivariant (walk n f) θ D hD x (1, 0)
  rw [hx, Equiv.Perm.one_apply] at h
  exact mul_right_cancel (h.symm.trans (one_mul _).symm)

end OMA.S_mo_485088

namespace OMA.S_mo_485088

/-- The power subgroup commutes with passage to a homomorphic image.
The given description of the kernel therefore identifies the target with
the quotient of the image by its power subgroup. -/
theorem range_order {F P T : Type} [Group F] [Group P] [Group T] [Finite P]
    (n : ℕ) (r : F →* P) (θ : F →* T) (hs : Function.Surjective θ)
    (h : θ.ker = r.ker ⊔ powers n F) :
    (∃ e : T ≃* (r.range ⧸ powers n r.range),
      ∀ x : F, e (θ x) = QuotientGroup.mk' _ (r.rangeRestrict x)) ∧
    Nat.card T = Nat.card r.range / Nat.card (powers n r.range) := by
  have himage : (powers n F).map r.rangeRestrict = powers n r.range := by
    unfold powers
    rw [Subgroup.map_normalClosure _ _ r.rangeRestrict_surjective]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨r.rangeRestrict x, (map_pow r.rangeRestrict x n).symm⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ := r.rangeRestrict_surjective z
      exact ⟨x ^ n, ⟨x, rfl⟩, map_pow r.rangeRestrict x n⟩
  let q := (QuotientGroup.mk' (powers n r.range)).comp r.rangeRestrict
  have hq : Function.Surjective q :=
    (QuotientGroup.mk'_surjective _).comp r.rangeRestrict_surjective
  have hk : θ.ker = q.ker := by
    unfold q
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk', ← himage, Subgroup.comap_map_eq,
      MonoidHom.ker_rangeRestrict, sup_comm, h]
  let u := QuotientGroup.quotientKerEquivOfSurjective θ hs
  let e := u.symm.trans ((QuotientGroup.quotientMulEquivOfEq hk).trans
    (QuotientGroup.quotientKerEquivOfSurjective q hq))
  refine ⟨⟨e, ?_⟩, ?_⟩
  · intro x
    have hu : u.symm (θ x) = QuotientGroup.mk' θ.ker x := u.symm_apply_eq.mpr rfl
    unfold e
    rw [MulEquiv.trans_apply, hu]
    rfl
  · rw [Nat.card_congr e.toEquiv,
      Subgroup.card_eq_card_quotient_mul_card_subgroup (powers n r.range),
      Nat.mul_div_cancel _ Nat.card_pos]

end OMA.S_mo_485088

namespace OMA.S_mo_485088

open scoped commutatorElement

private theorem mark_surj (d n m : ℕ) : Function.Surjective (mark d n m) :=
  (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)

private theorem mark_kernel (d n m : ℕ) :
    (mark d n m).ker = derivedSeries (FreeGroup (Fin d)) m ⊔ powers n (FreeGroup (Fin d)) := by
  let b := QuotientGroup.mk' (powers n (FreeGroup (Fin d)))
  have hi : (derivedSeries (FreeGroup (Fin d)) m).map b = derivedSeries (Burn d n) m :=
    map_derivedSeries_eq (QuotientGroup.mk'_surjective _) m
  unfold mark
  rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk', ← hi]
  change Subgroup.comap b _ = _
  rw [Subgroup.comap_map_eq, show b.ker = _ from QuotientGroup.ker_mk' _]

private theorem mark_exponent (d n m : ℕ) (y : Level d n m) : y ^ n = 1 := by
  obtain ⟨w, rfl⟩ := mark_surj d n m y
  rw [← map_pow, ← MonoidHom.mem_ker, mark_kernel]
  exact (le_sup_right : powers n (FreeGroup (Fin d)) ≤
    derivedSeries (FreeGroup (Fin d)) m ⊔ powers n (FreeGroup (Fin d)))
    (Subgroup.subset_normalClosure ⟨w, rfl⟩)

/-- The transition from m to m+1 has abelian kernel. -/
private theorem mark_commute (d n m : ℕ) (x y : FreeGroup (Fin d))
    (hx : mark d n m x = 1) (hy : mark d n m y = 1) :
    Commute (mark d n (m+1) x) (mark d n (m+1) y) := by
  let b := QuotientGroup.mk' (powers n (FreeGroup (Fin d)))
  have hx' : b x ∈ derivedSeries (Burn d n) m := (QuotientGroup.eq_one_iff _).mp hx
  have hy' : b y ∈ derivedSeries (Burn d n) m := (QuotientGroup.eq_one_iff _).mp hy
  have h : ⁅b x, b y⁆ ∈ derivedSeries (Burn d n) (m+1) :=
    Subgroup.commutator_mem_commutator hx' hy'
  let t := QuotientGroup.mk' (derivedSeries (Burn d n) (m+1))
  have ht : t ⁅b x, b y⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr h
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at ht
  exact ht

/-- Factoring out nth powers removes exactly the remaining relations. -/
private theorem walk_kernel (d n m : ℕ) [NeZero n] [Finite (Level d n m)] :
    (mark d n (m+1)).ker = (walk n (mark d n m)).ker ⊔ powers n (FreeGroup (Fin d)) := by
  refine le_antisymm ?_ (sup_le
    (path_kernel n _ (mark_surj d n m) _ (mark_exponent d n (m+1)) (mark_commute d n m)) ?_)
  · rw [mark_kernel, derivedSeries_succ]
    refine sup_le_sup ?_ le_rfl
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    have hle : derivedSeries (FreeGroup (Fin d)) m ≤ (mark d n m).ker := by
      rw [mark_kernel]
      exact le_sup_left
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact (loops_commute n (mark d n m) x y (hle hx) (hle hy)).eq
  · rw [mark_kernel]
    exact le_sup_right

end OMA.S_mo_485088

open OMA.S_mo_485088

theorem OMA.solution : type_of% @OMA.S_mo_485088.main := by
  intro d n hn
  let _ : NeZero n := ⟨hn.ne'⟩
  have base : Subsingleton (Level d n 0) := by
    change Subsingleton (Burn d n ⧸ (⊤ : Subgroup (Burn d n)))
    exact QuotientGroup.subsingleton_quotient_top
  have step (m : ℕ) [Finite (Level d n m)] :=
    range_order n (walk n (mark d n m)) (mark d n (m+1)) (mark_surj d n (m+1))
      (walk_kernel d n m)
  have fin (m : ℕ) : Finite (Level d n m) := by
    induction m with
    | zero => infer_instance
    | succ m ih =>
      let _ := ih
      obtain ⟨e, _⟩ := (step m).1
      exact Finite.of_injective e e.injective
  refine ⟨Nat.card_eq_one_iff_unique.mpr ⟨base, inferInstance⟩, fun m => ?_⟩
  let _ := fin m
  exact ⟨fin m, (step m).2, (step m).1⟩
