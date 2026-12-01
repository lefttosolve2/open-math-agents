import OMAStatements.S_mo_211323

/-!
The base expansion and bounded carry argument follows Bogart, Goodrick, and Woods,
*Parametric Presburger arithmetic: logic, combinatorics, and quasi-polynomial behavior*,
Discrete Analysis (2017), §4.3.
-/

namespace OMA.Mo211323

open Polynomial Finset

private def intLinear {ι : Type} [Fintype ι] (a : ι → ℤ) : (ι → ℕ) →+ ℤ where
  toFun x := ∑ i, a i * (x i : ℤ)
  map_zero' := by simp
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]

private theorem semi_and {ι : Type} {P Q : (ι → ℕ) → Prop}
    (hP : IsSemilinearSet {x | P x}) (hQ : IsSemilinearSet {x | Q x}) :
    IsSemilinearSet {x | P x ∧ Q x} := hP.inter hQ

private theorem semi_or {ι : Type} {P Q : (ι → ℕ) → Prop}
    (hP : IsSemilinearSet {x | P x}) (hQ : IsSemilinearSet {x | Q x}) :
    IsSemilinearSet {x | P x ∨ Q x} := hP.union hQ

private theorem semi_all {ι α : Type} [Fintype ι] [Finite α] (P : α → (ι → ℕ) → Prop)
    (h : ∀ a, IsSemilinearSet {x | P a x}) : IsSemilinearSet {x | ∀ a, P a x} := by
  convert IsSemilinearSet.iInter h using 1
  ext x
  simp

private theorem semi_exists {ι α : Type} [Finite α] (P : α → (ι → ℕ) → Prop)
    (h : ∀ a, IsSemilinearSet {x | P a x}) : IsSemilinearSet {x | ∃ a, P a x} := by
  convert IsSemilinearSet.iUnion h using 1
  ext x
  simp

private theorem semi_reindex {ι κ : Type} [Fintype ι] (j : κ → ι)
    {P : (κ → ℕ) → Prop} (h : IsSemilinearSet {x | P x}) :
    IsSemilinearSet {x | P (x ∘ j)} := h.preimage (LinearMap.funLeft ℕ ℕ j)

private def coord {ι : Type} (i : ι) : (ι → ℕ) →+ ℤ where
  toFun x := x i
  map_zero' := by simp
  map_add' x y := by simp

@[simp] private theorem coord_apply {ι : Type} (i : ι) (x : ι → ℕ) :
    coord i x = (x i : ℤ) := rfl

private theorem semi_le {ι : Type} [Fintype ι] (f : (ι → ℕ) →+ ℤ) (c : ℤ) :
    IsSemilinearSet {x | f x ≤ c} := by
  let left : ((ι ⊕ Unit) → ℕ) →+ ℤ := f.comp (LinearMap.funLeft ℕ ℕ Sum.inl).toAddMonoidHom
  let right : ((ι ⊕ Unit) → ℕ) →+ ℤ := coord (Sum.inr ())
  have h := isSemilinearSet_setOfPred_eq (0 : ℤ) c (left + right) (0 : ((ι ⊕ Unit) → ℕ) →+ ℤ)
  have h' := IsSemilinearSet.proj' (p := fun x y => f x + (y () : ℤ) = c)
    (by simpa [left, right, LinearMap.funLeft, Function.comp_def] using h)
  convert h' using 1
  ext x
  change f x ≤ c ↔ ∃ y : Unit → ℕ, f x + (y () : ℤ) = c
  constructor
  · intro hx
    refine ⟨fun _ => (c - f x).toNat, ?_⟩
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr hx)]
    ring
  · rintro ⟨y, hy⟩
    omega

private def small {ι : Type} (o : ι) (x : ι → ℕ) : Prop :=
  1 < x o ∧ ∀ i, i ≠ o → x i < x o

private theorem semi_small {ι : Type} [Fintype ι] (o : ι) :
    IsSemilinearSet {x | small o x} := by
  apply semi_and
  · convert semi_le (-coord o) (-2) using 1
    ext x
    simp only [Set.mem_ofPred_eq, AddMonoidHom.neg_apply, coord_apply]
    omega
  · apply semi_all (fun i x => i ≠ o → x i < x o)
    intro i
    by_cases h : i = o
    · simp [h, IsSemilinearSet.univ]
    · convert semi_le (coord i - coord o) (-1) using 1
      ext x
      simp only [Set.mem_ofPred_eq, AddMonoidHom.sub_apply, coord_apply, imp_iff_right h]
      omega

private def form {ι : Type} [Fintype ι] (o : ι) (b : ℤ[X]) (a : ι → ℤ[X])
    (x : ι → ℕ) : ℤ := b.eval (x o : ℤ) + ∑ i, (a i).eval (x o : ℤ) * (x i : ℤ)

private theorem eval_divX_split (p : ℤ[X]) (t : ℤ) :
    p.eval t = p.coeff 0 + t * p.divX.eval t := by
  have h := congrArg (eval t) (divX_mul_X_add p)
  simpa [add_comm, mul_comm] using h.symm

private theorem coeff_bound {ι : Type} [Fintype ι] (o : ι) (b : ℤ) (a : ι → ℤ)
    {x : ι → ℕ} (hx : small o x) :
    |b + intLinear a x| ≤ (|b| + ∑ i, |a i|) * (x o : ℤ) := by
  have hxo : (1 : ℤ) ≤ x o := by have := hx.1; omega
  have hxi (i : ι) : (x i : ℤ) ≤ x o := by
    by_cases hi : i = o
    · simp [hi]
    · exact_mod_cast (hx.2 i hi).le
  calc
    |b + intLinear a x| ≤ |b| + |intLinear a x| := abs_add_le _ _
    _ ≤ |b| * (x o : ℤ) + ∑ i, |a i| * (x o : ℤ) := by
      apply add_le_add
      · simpa using mul_le_mul_of_nonneg_left hxo (abs_nonneg b)
      · change |∑ i, a i * (x i : ℤ)| ≤ _
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hxi i) (abs_nonneg _)
    _ = _ := by rw [add_mul, Finset.sum_mul]

private theorem carry {u c r B : ℤ} (hu : 0 < u) (hB : |c| ≤ B * u) :
    c + u * r ≤ 0 ↔ ∃ q : Set.Icc (-B) B,
      ((q : ℤ) - 1) * u < c ∧ c ≤ (q : ℤ) * u ∧ r + q ≤ 0 := by
  have step (q : ℤ) (hq₁ : (q - 1) * u < c) (hq₂ : c ≤ q * u) :
      c + u * r ≤ 0 ↔ r + q ≤ 0 := by
    constructor
    · intro h
      by_contra! h'
      have hm := mul_le_mul_of_nonneg_right (show 0 ≤ r + q - 1 by omega) hu.le
      nlinarith only [h, hq₁, hm]
    · intro h
      have hm := mul_nonpos_of_nonpos_of_nonneg h hu.le
      nlinarith only [hm, hq₂]
  constructor
  · intro h
    let q := -((-c) / u)
    have he := Int.ediv_mul_add_emod (-c) u
    have hl := Int.emod_nonneg (-c) hu.ne'
    have hr := Int.emod_lt_of_pos (-c) hu
    have hq₁ : (q - 1) * u < c := by dsimp [q]; nlinarith only [he, hr]
    have hq₂ : c ≤ q * u := by dsimp [q]; nlinarith only [he, hl]
    obtain ⟨hlo, hhi⟩ := abs_le.mp hB
    have hqBounds : q ∈ Set.Icc (-B) B := by
      constructor
      · by_contra! hn
        have hh := mul_lt_mul_of_pos_right hn hu
        nlinarith only [hlo, hh, hq₂]
      · by_contra! hn
        have hh := mul_le_mul_of_nonneg_right (show B ≤ q - 1 by omega) hu.le
        nlinarith only [hhi, hh, hq₁]
    exact ⟨⟨q, hqBounds⟩, hq₁, hq₂, (step q hq₁ hq₂).mp h⟩
  · rintro ⟨q, hq₁, hq₂, hq⟩
    exact (step q hq₁ hq₂).mpr hq

private theorem form_split {ι : Type} [Fintype ι] (o : ι) (b : ℤ[X]) (a : ι → ℤ[X])
    (x : ι → ℕ) :
    form o b a x = b.coeff 0 + intLinear (fun i => (a i).coeff 0) x +
      (x o : ℤ) * form o b.divX (fun i => (a i).divX) x := by
  unfold form
  rw [eval_divX_split b (x o)]
  simp only [show ∀ i, (a i).eval (x o : ℤ) = (a i).coeff 0 + (x o : ℤ) * (a i).divX.eval (x o : ℤ)
    from fun i => eval_divX_split (a i) (x o), add_mul, Finset.sum_add_distrib]
  have he : (∑ i, (x o : ℤ) * (a i).divX.eval (x o : ℤ) * (x i : ℤ)) =
      (x o : ℤ) * ∑ i, (a i).divX.eval (x o : ℤ) * (x i : ℤ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  rw [he]
  change _ = b.coeff 0 + (∑ i, (a i).coeff 0 * (x i : ℤ)) + _
  ring

/-- With digits bounded by the base, a polynomial inequality reduces to finitely many
ordinary linear inequalities by eliminating the low-order coefficients in turn. -/
private theorem semi_form_le {ι : Type} [Fintype ι] (o : ι) (D : ℕ) (b : ℤ[X])
    (a : ι → ℤ[X]) (hb : b.natDegree ≤ D) (ha : ∀ i, (a i).natDegree ≤ D) :
    IsSemilinearSet {x | small o x ∧ form o b a x ≤ 0} := by
  classical
  induction D generalizing b a with
  | zero =>
    apply semi_and (semi_small o)
    have hb' : b = C (b.coeff 0) := eq_C_of_natDegree_le_zero hb
    have ha' (i : ι) : a i = C ((a i).coeff 0) := eq_C_of_natDegree_le_zero (ha i)
    convert semi_le (intLinear (fun i => (a i).coeff 0)) (-b.coeff 0) using 1
    ext x
    have e₁ : b.eval (x o : ℤ) = b.coeff 0 := by conv_lhs => rw [hb', eval_C]
    have e₂ (i : ι) : (a i).eval (x o : ℤ) = (a i).coeff 0 := by conv_lhs => rw [ha' i, eval_C]
    change form o b a x ≤ 0 ↔ _
    simp only [form, e₁, e₂, Set.mem_ofPred_eq]
    change b.coeff 0 + intLinear (fun i => (a i).coeff 0) x ≤ 0 ↔ _
    omega
  | succ D ih =>
    let L := intLinear (fun i => (a i).coeff 0)
    let B := |b.coeff 0| + ∑ i, |(a i).coeff 0|
    let : Fintype (Set.Icc (-B) B) := Set.Finite.fintype (Set.finite_Icc _ _)
    let P (q : Set.Icc (-B) B) (x : ι → ℕ) :=
      ((q : ℤ) - 1) * (x o : ℤ) < b.coeff 0 + L x ∧
      b.coeff 0 + L x ≤ (q : ℤ) * (x o : ℤ) ∧
      (small o x ∧ form o (b.divX + C (q : ℤ)) (fun i => (a i).divX) x ≤ 0)
    have hs : IsSemilinearSet {x | ∃ q, P q x} := by
      apply semi_exists P
      intro q
      apply semi_and
      · convert semi_le (((q : ℤ) - 1) • coord o - L) (b.coeff 0 - 1) using 1
        ext x
        change ((q : ℤ) - 1) * (x o : ℤ) < b.coeff 0 + L x ↔ _
        simp only [Set.mem_ofPred_eq, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply,
          coord_apply, zsmul_eq_mul, Int.cast_id]
        omega
      · apply semi_and
        · convert semi_le (L - (q : ℤ) • coord o) (-b.coeff 0) using 1
          ext x
          change b.coeff 0 + L x ≤ (q : ℤ) * (x o : ℤ) ↔ _
          simp only [Set.mem_ofPred_eq, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply,
            coord_apply, zsmul_eq_mul, Int.cast_id]
          omega
        · apply ih
          · refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
            rw [natDegree_divX_eq_natDegree_tsub_one]
            omega
          · intro i
            rw [natDegree_divX_eq_natDegree_tsub_one]
            have := ha i
            omega
    convert hs using 1
    ext x
    simp only [P, Set.mem_ofPred_eq]
    have hshift (q : ℤ) : form o (b.divX + C q) (fun i => (a i).divX) x =
        form o b.divX (fun i => (a i).divX) x + q := by
      simp only [form, eval_add, eval_C]
      ring
    simp only [hshift]
    constructor
    · rintro ⟨hx, h⟩
      rw [form_split] at h
      have hu : (0 : ℤ) < x o := by have := hx.1; omega
      obtain ⟨q, hq₁, hq₂, hq₃⟩ := (carry hu (coeff_bound o (b.coeff 0) _ hx)).mp h
      exact ⟨q, hq₁, hq₂, hx, hq₃⟩
    · rintro ⟨q, hq₁, hq₂, hx, hq₃⟩
      refine ⟨hx, ?_⟩
      rw [form_split]
      have hu : (0 : ℤ) < x o := by have := hx.1; omega
      exact (carry hu (coeff_bound o (b.coeff 0) _ hx)).mpr ⟨q, hq₁, hq₂, hq₃⟩

private def ParamLinear {ι : Type} [Fintype ι] (o : ι) (F : (ι → ℕ) → ℤ) : Prop :=
  ∃ (b : ℤ[X]) (a : ι → ℤ[X]), ∀ x, F x = form o b a x

private theorem param_const {ι : Type} [Fintype ι] (o : ι) (b : ℤ[X]) :
    ParamLinear o (fun x => b.eval (x o : ℤ)) :=
  ⟨b, 0, fun x => by simp [form]⟩

private theorem param_coord {ι : Type} [Fintype ι] (o i : ι) (p : ℤ[X]) :
    ParamLinear o (fun x => p.eval (x o : ℤ) * (x i : ℤ)) := by
  classical
  refine ⟨0, fun j => if j = i then p else 0, fun x => ?_⟩
  simp only [form, eval_zero, zero_add]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private theorem ParamLinear.add {ι : Type} [Fintype ι] {o : ι} {F G : (ι → ℕ) → ℤ}
    (hF : ParamLinear o F) (hG : ParamLinear o G) : ParamLinear o (fun x => F x + G x) := by
  rcases hF with ⟨b, a, h⟩
  rcases hG with ⟨c, d, g⟩
  refine ⟨b + c, fun i => a i + d i, fun x => ?_⟩
  simp only [h, g, form, eval_add, add_mul, Finset.sum_add_distrib]
  ring

private theorem ParamLinear.sub {ι : Type} [Fintype ι] {o : ι} {F G : (ι → ℕ) → ℤ}
    (hF : ParamLinear o F) (hG : ParamLinear o G) : ParamLinear o (fun x => F x - G x) := by
  rcases hF with ⟨b, a, h⟩
  rcases hG with ⟨c, d, g⟩
  refine ⟨b - c, fun i => a i - d i, fun x => ?_⟩
  simp only [h, g, form, eval_sub, sub_mul, Finset.sum_sub_distrib]
  ring

private theorem param_sum {ι α : Type} [Fintype ι] {o : ι} {F : α → (ι → ℕ) → ℤ}
    (s : Finset α) (hF : ∀ i, ParamLinear o (F i)) :
    ParamLinear o (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using param_const o 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (hF i).add ih

private theorem semi_param_le {ι : Type} [Fintype ι] {o : ι} {F G : (ι → ℕ) → ℤ}
    (hF : ParamLinear o F) (hG : ParamLinear o G) :
    IsSemilinearSet {x | small o x ∧ F x ≤ G x} := by
  obtain ⟨b, a, he⟩ := hF.sub hG
  let D := max b.natDegree (Finset.univ.sup fun i => (a i).natDegree)
  have hD₁ : b.natDegree ≤ D := le_max_left _ _
  have hD₂ (i : ι) : (a i).natDegree ≤ D :=
    (Finset.le_sup (f := fun i => (a i).natDegree) (Finset.mem_univ i)).trans (le_max_right _ _)
  convert semi_form_le o D b a hD₁ hD₂ using 1
  ext x
  simp only [Set.mem_ofPred_eq, ← he, sub_nonpos]

private def decode (t : ℕ) {k : ℕ} (d : Fin k → ℕ) : ℕ := ∑ i, d i * t ^ (i : ℕ)

private theorem decode_ofFn (t : ℕ) {k : ℕ} (d : Fin k → ℕ) :
    decode t d = Nat.ofDigits t (List.ofFn d) := by
  induction k with
  | zero => simp [decode]
  | succ k ih =>
    rw [List.ofFn_succ, Nat.ofDigits_cons, ← ih]
    simp only [decode, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
      pow_succ, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring

private theorem digits_repr {t k v : ℕ} (ht : 1 < t) (hv : v < t ^ k) :
    ∃ d : Fin k → ℕ, (∀ i, d i < t) ∧ decode t d = v := by
  obtain ⟨l, ⟨hl, hd⟩, hv'⟩ := (Nat.bijOn_ofDigits ht k).surjOn (show v < t ^ k from hv)
  let d : Fin k → ℕ := fun i => l.get (Fin.cast hl.symm i)
  have he : List.ofFn d = l := by
    apply List.ext_get (by simpa using hl.symm)
    intro i hi hj
    simp [d]
  refine ⟨d, ?_, by rwa [decode_ofFn, he]⟩
  intro i
  apply hd
  rw [← he]
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

private theorem digits_injective {t k : ℕ} (ht : 1 < t) {d e : Fin k → ℕ}
    (hd : ∀ i, d i < t) (he : ∀ i, e i < t) (h : decode t d = decode t e) : d = e := by
  apply List.ofFn_injective
  apply (Nat.bijOn_ofDigits ht k).injOn
  · simpa [List.mem_ofFn, forall_exists_index] using hd
  · simpa [List.mem_ofFn, forall_exists_index] using he
  · simpa only [decode_ofFn] using h

private theorem param_decode {ι : Type} [Fintype ι] {k : ℕ} (o : ι) (j : Fin k → ι)
    (p : ℤ[X]) : ParamLinear o (fun x => p.eval (x o : ℤ) *
      (decode (x o) (fun i => x (j i)) : ℤ)) := by
  have h := param_sum Finset.univ (fun i => param_coord o (j i) (p * X ^ (i : ℕ)))
  convert h using 1
  funext x
  simp only [decode, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, eval_mul, eval_pow, eval_X,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem param_digits {ι : Type} [Fintype ι] {k : ℕ} (o : ι) (j : Fin k → ι) :
    ParamLinear o (fun x => (decode (x o) (fun i => x (j i)) : ℤ)) := by
  simpa only [eval_one, one_mul] using param_decode o j 1

private theorem decode_lt {t k : ℕ} (ht : 1 < t) {d : Fin k → ℕ} (hd : ∀ i, d i < t) :
    decode t d < t ^ k := by
  rw [decode_ofFn]
  exact (Nat.bijOn_ofDigits ht k).mapsTo (by simpa [List.mem_ofFn, forall_exists_index] using hd)

private theorem small_sum {ι κ : Type} (o : ι) (x : ι → ℕ) (y : κ → ℕ) :
    small (Sum.inl o) (Sum.elim x y) ↔ small o x ∧ ∀ i, y i < x o := by
  constructor
  · intro h
    refine ⟨⟨h.1, fun i hi => h.2 (.inl i) (by simpa using hi)⟩,
      fun i => h.2 (.inr i) (by simp)⟩
  · rintro ⟨hx, hy⟩
    refine ⟨hx.1, ?_⟩
    rintro (i | i) hi
    · exact hx.2 i (by simpa using hi)
    · exact hy i

private def withDigits {k : ℕ} (t : ℕ) (d : Fin k → ℕ) : Option (Fin k) → ℕ :=
  fun i => i.elim t d

private def valueOf {k : ℕ} (x : Option (Fin k) → ℕ) : ℕ :=
  decode (x none) (x ∘ some)

section Program

variable {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ[X]) (b : Fin m → ℤ[X])
  (P Q : Fin n → ℤ[X])

private def feasible (t : ℕ) (u : Fin n → ℕ) (v : ℕ) : Prop :=
  (∀ i, (u i : ℤ) ≤ (P i).eval (t : ℤ)) ∧
  (∀ j, ∑ i, (A j i).eval (t : ℤ) * (u i : ℤ) ≤ (b j).eval (t : ℤ)) ∧
  (v : ℤ) = ∑ i, (Q i).eval (t : ℤ) * (u i : ℤ)

private def candidate (x : Option (Fin k) → ℕ) : Prop :=
  small none x ∧ (valueOf x = 0 ∨ ∃ u : Fin n → ℕ,
    (∀ i, u i < x none ^ k) ∧ feasible A b P Q (x none) u (valueOf x))

private theorem semi_candidate :
    IsSemilinearSet {x : Option (Fin k) → ℕ | candidate A b P Q x} := by
  let ι := Option (Fin k) ⊕ (Fin n × Fin k)
  let o : ι := Sum.inl none
  let val (z : ι → ℕ) (i : Fin n) : ℕ := decode (z o) (fun j => z (.inr (i, j)))
  let out (z : ι → ℕ) : ℕ := decode (z o) (fun j => z (.inl (some j)))
  let obj (z : ι → ℕ) : ℤ := ∑ i, (Q i).eval (z o : ℤ) * (val z i : ℤ)
  have hB (i : Fin n) : IsSemilinearSet {z : ι → ℕ |
      small o z ∧ (val z i : ℤ) ≤ (P i).eval (z o : ℤ)} :=
    semi_param_le (param_digits o (fun j : Fin k => Sum.inr (i, j))) (param_const o (P i))
  have hA (j : Fin m) : IsSemilinearSet {z : ι → ℕ | small o z ∧
      ∑ i, (A j i).eval (z o : ℤ) * (val z i : ℤ) ≤ (b j).eval (z o : ℤ)} :=
    semi_param_le (param_sum Finset.univ (fun i =>
      param_decode o (fun h : Fin k => Sum.inr (i, h)) (A j i))) (param_const o (b j))
  have hOut : ParamLinear o (fun z => (out z : ℤ)) :=
    param_digits o (fun j : Fin k => Sum.inl (some j))
  have hObj : ParamLinear o obj := param_sum Finset.univ
    (fun i => param_decode o (fun j : Fin k => Sum.inr (i, j)) (Q i))
  have hF : IsSemilinearSet {z : ι → ℕ | small o z ∧
      feasible A b P Q (z o) (val z) (out z)} := by
    convert semi_and (semi_small o) (semi_and (semi_all _ hB) (semi_and (semi_all _ hA)
      (semi_and (semi_param_le hOut hObj) (semi_param_le hObj hOut)))) using 1
    ext z
    constructor
    · rintro ⟨hs, hp, ha, he⟩
      exact ⟨hs, fun i => ⟨hs, hp i⟩, fun j => ⟨hs, ha j⟩, ⟨hs, he.le⟩, ⟨hs, he.ge⟩⟩
    · rintro ⟨hs, hp, ha, hle, hge⟩
      exact ⟨hs, fun i => (hp i).2, fun j => (ha j).2, le_antisymm hle.2 hge.2⟩
  have hZ : IsSemilinearSet {x : Option (Fin k) → ℕ | small none x ∧ valueOf x = 0} := by
    convert semi_param_le (param_digits none some) (param_const none 0) using 1
    ext x
    simp [valueOf, Function.comp_def]
  convert semi_or hZ (IsSemilinearSet.proj hF) using 1
  ext x
  constructor
  · rintro ⟨hs, hz | ⟨u, hbound, hf⟩⟩
    · exact Or.inl ⟨hs, hz⟩
    · choose d hd he using fun i => digits_repr hs.1 (hbound i)
      let y : Fin n × Fin k → ℕ := fun ij => d ij.1 ij.2
      have hu : val (Sum.elim x y) = u := funext he
      refine Or.inr ⟨y, (small_sum none x y).mpr ⟨hs, fun ij => hd ij.1 ij.2⟩, ?_⟩
      change feasible A b P Q (x none) (val (Sum.elim x y)) (valueOf x)
      rwa [hu]
  · rintro (⟨hs, hz⟩ | ⟨y, hs, hf⟩)
    · exact ⟨hs, Or.inl hz⟩
    · obtain ⟨hx, hy⟩ := (small_sum none x y).mp hs
      refine ⟨hx, Or.inr ⟨val (Sum.elim x y), ?_, hf⟩⟩
      intro i
      exact decode_lt hx.1 (fun j => hy (i, j))

private def optimal (x : Option (Fin k) → ℕ) : Prop :=
  candidate A b P Q x ∧ ¬ ∃ d : Fin k → ℕ,
    candidate A b P Q (withDigits (x none) d) ∧ valueOf x < decode (x none) d

private theorem semi_optimal : IsSemilinearSet {x : Option (Fin k) → ℕ | optimal A b P Q x} := by
  let ι := Option (Fin k) ⊕ Fin k
  let o : ι := Sum.inl none
  let l (z : ι → ℕ) : ℕ := decode (z o) (fun j => z (.inl (some j)))
  let r (z : ι → ℕ) : ℕ := decode (z o) (fun j => z (.inr j))
  let j : Option (Fin k) → ι := fun i => i.elim o Sum.inr
  have hC : IsSemilinearSet {z : ι → ℕ | candidate A b P Q (z ∘ j)} :=
    semi_reindex j (semi_candidate A b P Q)
  have hL : ParamLinear o (fun z => (l z : ℤ) + 1) := by
    simpa only [eval_one] using (param_digits o (fun i : Fin k => Sum.inl (some i))).add
      (param_const o 1)
  have hR : ParamLinear o (fun z => (r z : ℤ)) := param_digits o Sum.inr
  have hlt : IsSemilinearSet {z : ι → ℕ | small o z ∧ l z < r z} := by
    convert semi_param_le hL hR using 1
    ext z
    simp only [Set.mem_ofPred_eq]
    exact and_congr_right fun _ => by omega
  have hE := IsSemilinearSet.proj (semi_and hlt hC)
  convert (semi_candidate A b P Q).sdiff hE using 1
  ext x
  change (candidate A b P Q x ∧ ¬ ∃ d, candidate A b P Q (withDigits (x none) d) ∧
    valueOf x < decode (x none) d) ↔ (candidate A b P Q x ∧ ¬ ∃ d : Fin k → ℕ,
    (small o (Sum.elim x d) ∧ valueOf x < decode (x none) d) ∧
    candidate A b P Q ((Sum.elim x d) ∘ j))
  have he (d : Fin k → ℕ) : (Sum.elim x d) ∘ j = withDigits (x none) d := by
    funext i
    cases i <;> rfl
  simp only [he]
  constructor
  · rintro ⟨hx, hn⟩
    exact ⟨hx, fun ⟨d, hl, hr⟩ => hn ⟨d, hr, hl.2⟩⟩
  · rintro ⟨hx, hn⟩
    refine ⟨hx, fun ⟨d, hc, hl⟩ => hn ⟨d, ⟨?_, hl⟩, hc⟩⟩
    apply (small_sum none x d).mpr
    exact ⟨hx.1, fun i => hc.1.2 (some i) (by simp)⟩

private theorem optimal_unique {x y : Option (Fin k) → ℕ}
    (hx : optimal A b P Q x) (hy : optimal A b P Q y) (ht : x none = y none) : x = y := by
  have hw (z : Option (Fin k) → ℕ) : withDigits (z none) (z ∘ some) = z := by
    funext i
    cases i <;> rfl
  have hle : valueOf x ≤ valueOf y := by
    by_contra! h
    apply hy.2
    refine ⟨x ∘ some, ?_, ?_⟩
    · rw [← ht, hw]
      exact hx.1
    · rwa [← ht]
  have hge : valueOf y ≤ valueOf x := by
    by_contra! h
    apply hx.2
    refine ⟨y ∘ some, ?_, ?_⟩
    · rw [ht, hw]
      exact hy.1
    · rwa [ht]
  have hd : x ∘ some = y ∘ some := by
    apply digits_injective (t := x none) (d := x ∘ some) (e := y ∘ some)
      hx.1.1.1 (fun i => hx.1.1.2 (some i) (by simp))
    · rw [ht]
      exact fun i => hy.1.1.2 (some i) (by simp)
    · simpa only [valueOf, ← ht] using le_antisymm hle hge
  funext i
  cases i with
  | none => exact ht
  | some i => exact congrFun hd i

end Program

open scoped Pointwise in
/-- A semilinear graph over the parameter is eventually affine on each residue class.
In each component that meets the tail, a period vector with positive parameter coordinate gives
an affine ray. -/
private theorem semi_affine {ι : Type} (o : ι) (G : Set (ι → ℕ)) (hG : IsSemilinearSet G)
    (huniq : ∀ x ∈ G, ∀ y ∈ G, x o = y o → x = y) (T : ℕ)
    (htotal : ∀ t ≥ T, ∃ x ∈ G, x o = t) :
    ∃ (p : ℕ) (_ : 0 < p) (L : ℕ) (R : ℕ → ι → ℝ[X]),
    ∀ x ∈ G, L ≤ x o → ∀ i, (x i : ℝ) = (R (x o % p) i).eval (x o : ℝ) := by
  classical
  obtain ⟨parts, hparts, hUnion⟩ := isSemilinearSet_iff.mp hG
  choose base gens hgens using fun s : ↥parts => isLinearSet_iff.mp (hparts s s.property)
  have hex (s : ↥parts) : ∃ v : ι → ℕ,
      v ∈ AddSubmonoid.closure (gens s : Set (ι → ℕ)) ∧
      (∀ w ∈ AddSubmonoid.closure (gens s : Set (ι → ℕ)), 0 < w o → 0 < v o) := by
    by_cases h : ∃ v ∈ AddSubmonoid.closure (gens s : Set (ι → ℕ)), 0 < v o
    · obtain ⟨v, hv, hp⟩ := h
      exact ⟨v, hv, fun _ _ _ => hp⟩
    · exact ⟨0, zero_mem _, fun w hw hp => (h ⟨w, hw, hp⟩).elim⟩
  choose v hv hpos using hex
  let p := ∏ s : ↥parts, max (v s o) 1
  have hp : 0 < p := Finset.prod_pos fun _ _ => zero_lt_one.trans_le (le_max_right _ _)
  let N := max T (Finset.univ.sup (fun s : ↥parts => base s o))
  have hbase (s : ↥parts) : base s o ≤ N :=
    (Finset.le_sup (f := fun s : ↥parts => base s o) (Finset.mem_univ s)).trans (le_max_right _ _)
  let t₀ (r : ℕ) := p * (N + 1) + r
  have ht₀ (r : ℕ) : N < t₀ r := by
    have h := Nat.le_mul_of_pos_left (N + 1) hp
    dsimp [t₀]
    omega
  have hT (r : ℕ) : T ≤ t₀ r := (le_max_left _ _).trans (ht₀ r).le
  choose z hz hz₀ using fun r : ℕ => htotal (t₀ r) (hT r)
  have hm (r : ℕ) : ∃ s : ↥parts, z r ∈ (s : Set (ι → ℕ)) := by
    have h := hz r
    rw [hUnion] at h
    obtain ⟨s, hs, hzs⟩ := Set.mem_sUnion.mp h
    exact ⟨⟨s, hs⟩, hzs⟩
  choose s hs using hm
  have hrep (r : ℕ) : ∃ w ∈ AddSubmonoid.closure (gens (s r) : Set (ι → ℕ)),
      base (s r) + w = z r := by
    have hh := hs r
    rw [hgens] at hh
    obtain ⟨w, hw, hw'⟩ := Set.mem_vadd_set.mp hh
    exact ⟨w, hw, hw'⟩
  choose u hu he using hrep
  have hvp (r : ℕ) : 0 < v (s r) o := by
    apply hpos (s r) (u r) (hu r)
    have hf : base (s r) o + u r o = t₀ r := (congrFun (he r) o).trans (hz₀ r)
    have := hbase (s r)
    have := ht₀ r
    omega
  refine ⟨p, hp, p * (N + 1) + p,
    fun r i => C (z r i : ℝ) + (X - C (t₀ r : ℝ)) * C ((v (s r) i : ℝ) / (v (s r) o : ℝ)), ?_⟩
  intro x hx hlarge i
  let r := x o % p
  have hr : r < p := Nat.mod_lt _ hp
  have hle : t₀ r ≤ x o := by dsimp [t₀]; omega
  have hmod : t₀ r ≡ x o [MOD p] := by
    change (p * (N + 1) + r) % p = x o % p
    simp [r, Nat.add_mod]
  have hdiv : v (s r) o ∣ x o - t₀ r := by
    have hh := Finset.dvd_prod_of_mem (fun s : ↥parts => max (v s o) 1) (Finset.mem_univ (s r))
    rw [max_eq_left (hvp r)] at hh
    exact hh.trans ((Nat.modEq_iff_dvd' hle).mp hmod)
  obtain ⟨q, hq⟩ := hdiv
  have hx₀ : x o = t₀ r + q * v (s r) o := by rw [mul_comm q]; omega
  let y := z r + q • v (s r)
  have hy : y ∈ G := by
    rw [hUnion]
    refine Set.mem_sUnion.mpr ⟨s r, (s r).property, ?_⟩
    rw [hgens (s r)]
    apply Set.mem_vadd_set.mpr
    refine ⟨u r + q • v (s r), add_mem (hu r) (nsmul_mem (hv (s r)) q), ?_⟩
    rw [vadd_eq_add, ← add_assoc, he]
  have hy₀ : y o = x o := by
    change z r o + q * v (s r) o = x o
    rw [hz₀, ← hx₀]
  have hxi : x i = z r i + q * v (s r) i := by
    rw [huniq x hx y hy hy₀.symm]
    rfl
  have hreal₀ : (x o : ℝ) = (t₀ r : ℝ) + (q : ℝ) * (v (s r) o : ℝ) := by exact_mod_cast hx₀
  have hreali : (x i : ℝ) = (z r i : ℝ) + (q : ℝ) * (v (s r) i : ℝ) := by exact_mod_cast hxi
  have hne : (v (s r) o : ℝ) ≠ 0 := by exact_mod_cast (hvp r).ne'
  change (x i : ℝ) = (C (z r i : ℝ) + (X - C (t₀ r : ℝ)) *
    C ((v (s r) i : ℝ) / (v (s r) o : ℝ))).eval (x o : ℝ)
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C]
  rw [hreali, hreal₀]
  field_simp
  ring

open Filter

private theorem eventually_poly_lt_pow (p : ℤ[X]) {k : ℕ} (hk : p.natDegree < k) :
    ∀ᶠ t : ℕ in atTop, p.eval (t : ℤ) < (t : ℤ) ^ k := by
  let q := p.map (Int.castRingHom ℝ)
  have hdeg : q.degree < (X ^ k : ℝ[X]).degree := by
    rw [degree_X_pow, degree_map_eq_of_injective (Int.cast_injective (α := ℝ))]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hk)
  have hlim := (div_tendsto_atTop_zero_of_degree_lt q (X ^ k) hdeg).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hbound : ∀ᶠ t : ℕ in atTop, q.eval (t : ℝ) / (t : ℝ) ^ k < 1 := by
    simpa only [Function.comp_apply, eval_X_pow] using
      hlim.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hbound, eventually_gt_atTop (0 : ℕ)] with t ht ht0
  have hreal : q.eval (t : ℝ) < (t : ℝ) ^ k := by
    simpa only [one_mul] using (div_lt_iff₀ (pow_pos (Nat.cast_pos.mpr ht0) k)).mp ht
  rw [show q.eval (t : ℝ) = ((p.eval (t : ℤ) : ℤ) : ℝ) from
    eval_natCast_map (Int.castRingHom ℝ) p t] at hreal
  exact_mod_cast hreal

private theorem eventually_poly_nonneg (p : ℤ[X]) (hp : 0 < p.leadingCoeff) :
    ∀ᶠ t : ℕ in atTop, 0 ≤ p.eval (t : ℤ) := by
  let q := p.map (Int.castRingHom ℝ)
  have hlead : 0 < q.leadingCoeff := by
    rw [leadingCoeff_map_of_injective (Int.cast_injective (α := ℝ))]
    change (0 : ℝ) < (p.leadingCoeff : ℝ)
    exact_mod_cast hp
  have hq : q ≠ 0 := by
    intro h
    simp [h] at hlead
  obtain ⟨B, hB⟩ := q.roots.toFinset.finite_toSet.bddAbove
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop B] with t ht
  have hreal : 0 < q.eval (t : ℝ) :=
    zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg (fun y hy =>
      (hB (Multiset.mem_toFinset.mpr ((mem_roots hq).mpr hy))).trans_lt ht) hlead.le
  rw [show q.eval (t : ℝ) = ((p.eval (t : ℤ) : ℤ) : ℝ) from
    eval_natCast_map (Int.castRingHom ℝ) p t] at hreal
  exact_mod_cast hreal.le

section Value

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ[X]) (b : Fin m → ℤ[X])
  (P Q : Fin n → ℤ[X])

private theorem program_bounds (hQ : ∀ i, 0 < (Q i).leadingCoeff) :
    ∃ k T : ℕ, ∀ t ≥ T, 1 < t ∧ (∀ i, 0 ≤ (Q i).eval (t : ℤ)) ∧
      (∀ i, (P i).eval (t : ℤ) < (t : ℤ) ^ k) ∧
      ∑ i, (Q i).eval (t : ℤ) * (P i).eval (t : ℤ) < (t : ℤ) ^ k := by
  let U : ℤ[X] := ∑ i, Q i * P i
  let D := max U.natDegree (Finset.univ.sup fun i => (P i).natDegree)
  have hP (i : Fin n) : (P i).natDegree ≤ D :=
    (Finset.le_sup (f := fun i => (P i).natDegree) (Finset.mem_univ i)).trans (le_max_right _ _)
  have hU : U.natDegree ≤ D := le_max_left _ _
  refine ⟨D + 1, ?_⟩
  apply eventually_atTop.mp
  filter_upwards [eventually_gt_atTop (1 : ℕ),
    eventually_all.mpr (fun i => eventually_poly_nonneg (Q i) (hQ i)),
    eventually_all.mpr (fun i => eventually_poly_lt_pow (P i) (Nat.lt_succ_of_le (hP i))),
    eventually_poly_lt_pow U (Nat.lt_succ_of_le hU)] with t ht hq hp hu
  exact ⟨ht, hq, hp, by simpa only [U, eval_finsetSum, eval_mul] using hu⟩

/-- The maximal digit vector represents the supremum of the integer objective values.
The zero option gives the same value as the empty supremum. -/
private theorem optimal_at {k t : ℕ} (ht : 1 < t) (hQ : ∀ i, 0 ≤ (Q i).eval (t : ℤ))
    (hP : ∀ i, (P i).eval (t : ℤ) < (t : ℤ) ^ k)
    (hB : ∑ i, (Q i).eval (t : ℤ) * (P i).eval (t : ℤ) < (t : ℤ) ^ k) :
    ∃ x : Option (Fin k) → ℕ, optimal A b P Q x ∧ x none = t ∧
      (valueOf x : ℤ) = OMA.S_mo_211323.f A b P Q (t : ℤ) := by
  let S : Set ℤ := {z | ∃ u : Fin n → ℤ,
    (∀ i, 0 ≤ u i ∧ u i ≤ (P i).eval (t : ℤ)) ∧
    (∀ j, ∑ i, (A j i).eval (t : ℤ) * u i ≤ (b j).eval (t : ℤ)) ∧
    z = ∑ i, (Q i).eval (t : ℤ) * u i}
  let g := sSup S
  have hS (z : ℤ) (hz : z ∈ S) : 0 ≤ z ∧ z < (t : ℤ) ^ k := by
    obtain ⟨u, hu, _, rfl⟩ := hz
    exact ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hQ i) (hu i).1),
      (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu i).2 (hQ i)).trans_lt hB⟩
  have hmax : 0 ≤ g ∧ g < (t : ℤ) ^ k ∧ (g = 0 ∨ g ∈ S) ∧ ∀ z ∈ S, z ≤ g := by
    by_cases h : S.Nonempty
    · have hbd : BddAbove S := ⟨(t : ℤ) ^ k, fun _ hz => (hS _ hz).2.le⟩
      have hg : g ∈ S := Int.csSup_mem h hbd
      exact ⟨(hS g hg).1, (hS g hg).2, Or.inr hg, fun z hz => le_csSup hbd hz⟩
    · have hg : g = 0 := by
        change sSup S = 0
        rw [Set.not_nonempty_iff_eq_empty.mp h, Int.csSup_empty]
      have ht' : (0 : ℤ) < t := by omega
      exact ⟨hg.ge, hg ▸ pow_pos ht' k, Or.inl hg, fun z hz => (h ⟨z, hz⟩).elim⟩
  have hgNat : (g.toNat : ℤ) = g := Int.toNat_of_nonneg hmax.1
  have hgBound : g.toNat < t ^ k := by
    exact_mod_cast hgNat ▸ hmax.2.1
  obtain ⟨d, hd, he⟩ := digits_repr ht hgBound
  let x := withDigits t d
  have hx₀ : x none = t := rfl
  have hgx : (valueOf x : ℤ) = g := by
    change (decode t d : ℤ) = g
    rwa [he]
  have hc : candidate A b P Q x := by
    refine ⟨⟨ht, ?_⟩, ?_⟩
    · rintro (_ | i) hi
      · exact (hi rfl).elim
      · exact hd i
    · rcases hmax.2.2.1 with hzero | hg
      · left
        omega
      · obtain ⟨u, hu, hA, hg⟩ := hg
        let w : Fin n → ℕ := fun i => (u i).toNat
        have hw (i : Fin n) : (w i : ℤ) = u i := Int.toNat_of_nonneg (hu i).1
        refine Or.inr ⟨w, ?_, ?_⟩
        · intro i
          change w i < t ^ k
          exact_mod_cast (hw i).symm ▸ (hu i).2.trans_lt (hP i)
        · refine ⟨fun i => ?_, fun j => ?_, ?_⟩
          · simpa only [hw, hx₀] using (hu i).2
          · simpa only [hw, hx₀] using hA j
          · rw [hgx]
            simpa only [hw, hx₀] using hg
  refine ⟨x, ⟨hc, ?_⟩, rfl, hgx⟩
  rintro ⟨e, hce, hlt⟩
  have hlt' : g < (decode t e : ℤ) := by
    rw [← hgx]
    exact_mod_cast hlt
  apply (not_lt_of_ge ?_) hlt'
  rcases hce.2 with hzero | ⟨u, _, hu⟩
  · change decode t e = 0 at hzero
    simpa only [hzero, Nat.cast_zero] using hmax.1
  · apply hmax.2.2.2
    exact ⟨fun i => (u i : ℤ), fun i => ⟨Int.natCast_nonneg _, hu.1 i⟩, hu.2.1, hu.2.2⟩

private theorem eventual_value (hQ : ∀ i, 0 < (Q i).leadingCoeff) :
    OMA.S_mo_211323.EventuallyQuasiPolynomial (OMA.S_mo_211323.f A b P Q) := by
  obtain ⟨k, T, hT⟩ := program_bounds P Q hQ
  have hAt (t : ℕ) (ht : T ≤ t) :=
    optimal_at A b P Q (k := k) (hT t ht).1 (hT t ht).2.1 (hT t ht).2.2.1 (hT t ht).2.2.2
  obtain ⟨p, hp, L, R, hR⟩ := semi_affine (none : Option (Fin k)) _ (semi_optimal A b P Q)
    (fun _ hx _ hy he => optimal_unique A b P Q hx hy he) T (fun t ht => by
      obtain ⟨x, hx, hxt, _⟩ := hAt t ht
      exact ⟨x, hx, hxt⟩)
  refine ⟨p, hp, (max T L : ℕ), fun r => ∑ i : Fin k, R r (some i) * X ^ (i : ℕ), ?_⟩
  intro t ht ht0
  let q := t.toNat
  have hq : (q : ℤ) = t := Int.toNat_of_nonneg ht0.le
  have hqR : (q : ℝ) = (t : ℝ) := by exact_mod_cast hq
  have hqT : T ≤ q := by omega
  have hqL : L ≤ q := by omega
  have hres : (t % (p : ℤ)).toNat = q % p := by
    rw [← hq]
    simpa only [Int.toNat_natCast] using congrArg Int.toNat (Int.natCast_emod q p).symm
  obtain ⟨x, hx, hxt, hval⟩ := hAt q hqT
  have hxL : L ≤ x none := hxt.symm ▸ hqL
  have hcoord (i : Fin k) : (x (some i) : ℝ) = (R (q % p) (some i)).eval (q : ℝ) := by
    simpa only [hxt] using hR x hx hxL (some i)
  have hval' : (OMA.S_mo_211323.f A b P Q t : ℝ) = (valueOf x : ℝ) := by
    rw [← hq, ← hval, Int.cast_natCast]
  rw [hval', hres, ← hqR]
  simp only [eval_finsetSum, eval_mul, eval_X_pow, valueOf, decode, Nat.cast_sum,
    Nat.cast_mul, Nat.cast_pow, Function.comp_apply, hxt]
  exact Finset.sum_congr rfl fun i _ => by rw [hcoord i]

end Value

end OMA.Mo211323

theorem OMA.solution : type_of% @OMA.S_mo_211323.main := by
  intro m n A b P Q _ hQ
  exact OMA.Mo211323.eventual_value A b P Q hQ
