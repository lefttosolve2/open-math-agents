import OMAStatements.S_mo_362228

open scoped BigOperators Topology
open Finset OMA.S_mo_362228

/-! The midpoint graph is triangle-free, so each neighborhood is a cap set.
The polynomial cap-set bound then controls the number of ordered edges.
Averaging over affine copies of a smaller space turns that estimate into a bound on the number of vertices. -/

namespace OMA.Mo362228

private abbrev Vec (p n : ℕ) := Fin n → ZMod p

private def APFree {G : Type*} [Add G] (A : Finset G) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y = z + z → x = y

private theorem mul_injective_on_subspace {K I : Type*} [Field K] [Finite K] [Fintype I]
    (W : Submodule K (I → K)) :
    ∃ u : W, Function.Injective (fun v : W => fun i => u.val i * v.val i) := by
  classical
  let : Fintype W := Fintype.ofFinite W
  let supp (v : W) : Finset I := univ.filter (fun i => v.val i ≠ 0)
  obtain ⟨u, -, hu⟩ := exists_max_image (univ : Finset W) (fun v => (supp v).card)
    ⟨0, mem_univ _⟩
  refine ⟨u, fun v w hvw => ?_⟩
  let d : W := v - w
  have hd (i : I) (hi : u.val i ≠ 0) : d.val i = 0 := by
    have hh := congrFun hvw i
    change u.val i * v.val i = u.val i * w.val i at hh
    change v.val i - w.val i = 0
    exact sub_eq_zero.mpr (mul_left_cancel₀ hi hh)
  have hsub : supp u ⊆ supp (u + d) := by
    intro i hi
    have hui : u.val i ≠ 0 := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, by simpa [hd i hui] using hui⟩
  have heq : supp u = supp (u + d) :=
    eq_of_subset_of_card_le hsub (hu _ (mem_univ _))
  apply Subtype.ext
  funext i
  apply sub_eq_zero.mp
  change d.val i = 0
  by_cases hi : u.val i = 0
  · by_contra h
    have hi' : i ∈ supp (u + d) :=
      mem_filter.mpr ⟨mem_univ _, by simpa [hi] using h⟩
    exact (mem_filter.mp (heq ▸ hi' : i ∈ supp u)).2 hi
  · exact hd i hi

/-- A diagonal tensor whose terms each use a vector from one fixed family has a dimension bound. -/
private theorem diagonal_bound {K I L J : Type*} [Field K] [Finite K]
    [Fintype I] [DecidableEq I] [Fintype L] (b : L → I → K) (S : Finset J)
    (a : J → K) (f g h : J → I → K)
    (hs : ∀ j ∈ S, f j ∈ Set.range b ∨ g j ∈ Set.range b ∨ h j ∈ Set.range b)
    (ht : ∀ x y z, (∑ j ∈ S, a j * f j x * g j y * h j z) =
      if x = y ∧ x = z then 1 else 0) :
    Fintype.card I ≤ 2 * Fintype.card L := by
  classical
  let moment : (I → K) →ₗ[K] (L → K) :=
    { toFun := fun u l => ∑ i, b l i * u i
      map_add' := by intro u v; ext l; simp [mul_add, sum_add_distrib]
      map_smul' := by
        intro c u
        ext l
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        apply sum_congr rfl
        intro i _
        ring }
  let W := moment.ker
  let U := Submodule.span K (Set.range b)
  obtain ⟨u, hu⟩ := mul_injective_on_subspace W
  let mult : W →ₗ[K] (I → K) :=
    { toFun := fun v i => u.val i * v.val i
      map_add' := by intro v w; ext i; exact mul_add _ _ _
      map_smul' := by intro c v; ext i; change _ * (c * _) = c * (_ * _); ring }
  have hann (v : W) {k : I → K} (hk : k ∈ Set.range b) : ∑ i, k i * v.val i = 0 := by
    obtain ⟨l, rfl⟩ := hk
    exact congrFun (LinearMap.mem_ker.mp v.property) l
  have hmult (v : W) : mult v ∈ U := by
    have hf (x : I) :
        mult v x = ∑ j ∈ S, (a j * (∑ i, g j i * u.val i) *
          (∑ i, h j i * v.val i)) * f j x := by
      calc
        mult v x = ∑ y, ∑ z, (if x = y ∧ x = z then 1 else 0) *
            u.val y * v.val z := by
          simp [mult, ite_mul, ite_and, Finset.sum_ite_eq]
        _ = ∑ j ∈ S, ∑ y, ∑ z,
            (a j * f j x * g j y * h j z) * u.val y * v.val z := by
          simp_rw [← ht, sum_mul, sum_comm (s := (univ : Finset I)) (t := S)]
        _ = _ := by
          apply sum_congr rfl
          intro j _
          calc
            _ = ∑ y, (a j * (g j y * u.val y) * f j x) *
                (∑ z, h j z * v.val z) := by
              apply sum_congr rfl
              intro y _
              rw [mul_sum]
              apply sum_congr rfl
              intro z _
              ring
            _ = _ := by
              rw [← sum_mul, ← sum_mul, ← mul_sum]
              ring
    have hfun : mult v = ∑ j ∈ S, (a j * (∑ i, g j i * u.val i) *
          (∑ i, h j i * v.val i)) • f j := by
      ext x
      simpa using hf x
    rw [hfun]
    apply U.sum_mem
    intro j hj
    rcases hs j hj with h₀ | h₁ | h₂
    · exact U.smul_mem _ (Submodule.subset_span h₀)
    · simp [hann u h₁]
    · simp [hann v h₂]
  have hw : Module.finrank K W ≤ Module.finrank K U :=
    LinearMap.finrank_le_finrank_of_injective (f := mult.codRestrict U hmult)
      (fun x y hxy => hu (congrArg Subtype.val hxy))
  have hr := Submodule.finrank_le moment.range
  have hd := moment.finrank_range_add_finrank_ker
  let : Fintype (Set.range b) := Fintype.ofFinite _
  have hb : Module.finrank K U ≤ Fintype.card L := by
    have hb' := finrank_span_le_card (Set.range b) (R := K)
    rw [Set.toFinset_card] at hb'
    exact hb'.trans (Fintype.card_range_le b)
  rw [Module.finrank_pi] at hr hd
  change Module.finrank K W ≤ _ at hw
  change Module.finrank K moment.range + Module.finrank K W = _ at hd
  omega

private def Low (p n : ℕ) := {e : Fin n → Fin p // 3 * (∑ i, (e i).val) ≤ (p - 1) * n}

private noncomputable instance (p n : ℕ) : Fintype (Low p n) := by
  classical
  unfold Low
  infer_instance

open MvPolynomial in
private noncomputable def apPolynomial (p n : ℕ) :
    MvPolynomial (Fin 3 × Fin n) (ZMod p) :=
  ∏ i : Fin n, (1 - (X (0, i) + X (1, i) - C (2 : ZMod p) * X (2, i)) ^ (p - 1))

open MvPolynomial in
private theorem apPolynomial_degree (p n : ℕ) [Fact p.Prime] :
    (apPolynomial p n).totalDegree ≤ (p - 1) * n := by
  let X' (r : Fin 3) (i : Fin n) : MvPolynomial (Fin 3 × Fin n) (ZMod p) := X (r, i)
  have h (i : Fin n) : (X' 0 i + X' 1 i - C (2 : ZMod p) * X' 2 i).totalDegree ≤ 1 := by
    apply (totalDegree_sub _ _).trans
    apply max_le
    · exact (totalDegree_add _ _).trans (by simp [X'])
    · exact (totalDegree_mul _ _).trans (by simp [X'])
  unfold apPolynomial
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _i : Fin n, (p - 1) := by
      apply sum_le_sum
      intro i _
      apply (totalDegree_sub _ _).trans
      apply max_le
      · simp
      · exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (p - 1) (h i))
    _ = _ := by simp [Nat.mul_comm]

open MvPolynomial in
private theorem apPolynomial_degreeOf (p n : ℕ) [Fact p.Prime] (j : Fin 3 × Fin n) :
    degreeOf j (apPolynomial p n) ≤ p - 1 := by
  classical
  let X' (r : Fin 3) (i : Fin n) : MvPolynomial (Fin 3 × Fin n) (ZMod p) := X (r, i)
  have h (i : Fin n) :
      degreeOf j (X' 0 i + X' 1 i - C (2 : ZMod p) * X' 2 i) ≤
        if i = j.2 then 1 else 0 := by
    have hx (r : Fin 3) : degreeOf j (X' r i) ≤ if i = j.2 then 1 else 0 := by
      change degreeOf j (X (r, i) : MvPolynomial _ (ZMod p)) ≤ _
      rw [degreeOf_X]
      split_ifs with h₀ h₁ h₁ <;> try omega
      exact False.elim (h₁ (congrArg Prod.snd h₀).symm)
    exact (degreeOf_sub_le _ _ _).trans (max_le
      ((degreeOf_add_le _ _ _).trans (max_le (hx 0) (hx 1)))
      ((degreeOf_mul_le _ _ _).trans (by simpa using hx 2)))
  unfold apPolynomial
  apply (degreeOf_prod_le _ _ _).trans
  calc
    _ ≤ ∑ i : Fin n, (if i = j.2 then p - 1 else 0) := by
      apply sum_le_sum
      intro i _
      apply (degreeOf_sub_le _ _ _).trans
      apply max_le
      · rw [degreeOf_one]; exact Nat.zero_le _
      · apply (degreeOf_pow_le _ _ _).trans
        simpa [mul_ite] using Nat.mul_le_mul_left (p - 1) (h i)
    _ = _ := by simp

private theorem two_ne_zero_zmod (p : ℕ) (hp : 2 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hh := congrArg ZMod.val h
  change ((2 : ℕ) : ZMod p).val = (0 : ZMod p).val at hh
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hp, ZMod.val_zero] at hh
  omega

private theorem double_injective (p n : ℕ) [Fact p.Prime] (hp : 2 < p) :
    Function.Injective (fun x : Vec p n => x + x) := by
  intro x y h
  funext i
  have hh := congrFun h i
  change x i + x i = y i + y i at hh
  rw [← two_mul, ← two_mul] at hh
  exact mul_left_cancel₀ (two_ne_zero_zmod p hp) hh

open MvPolynomial in
private theorem apPolynomial_eval (p n : ℕ) [Fact p.Prime] (hp : 2 < p)
    (x y z : Vec p n) :
    eval (fun j => (![x, y, z] j.1) j.2) (apPolynomial p n) =
      if x + y = z + z then 1 else 0 := by
  classical
  rw [apPolynomial, eval_prod]
  simp only [map_sub, map_one, map_pow, map_mul, map_add, eval_X, eval_C]
  change (∏ i : Fin n, (1 - (x i + y i - (2 : ZMod p) * z i) ^ (p - 1))) = _
  by_cases he : x + y = z + z
  · rw [if_pos he]
    apply Finset.prod_eq_one
    intro i _
    have hi := congrFun he i
    change x i + y i = z i + z i at hi
    rw [hi, two_mul, sub_self, zero_pow (by omega : p - 1 ≠ 0), sub_zero]
  · rw [if_neg he]
    have hex : ∃ i : Fin n, x i + y i ≠ z i + z i := by
      by_contra! h
      exact he (funext h)
    obtain ⟨i, hi⟩ := hex
    apply Finset.prod_eq_zero (mem_univ i)
    rw [ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr (by rwa [two_mul])), sub_self]

open MvPolynomial in
private theorem cap_card_low (p n : ℕ) [Fact p.Prime] (hp : 2 < p)
    (A : Finset (Vec p n)) (hA : APFree A) : A.card ≤ 2 * Fintype.card (Low p n) := by
  classical
  let P := apPolynomial p n
  let m (e : Fin n → ℕ) (x : A) := ∏ i : Fin n, x.val i ^ e i
  let b (e : Low p n) := m (fun i => (e.val i).val)
  let f (r : Fin 3) (e : Fin 3 × Fin n →₀ ℕ) := m (fun i => e (r, i))
  rw [← Fintype.card_coe]
  apply diagonal_bound b P.support (fun e => coeff e P) (f 0) (f 1) (f 2)
  · intro e he
    have hdeg := (le_totalDegree he).trans (apPolynomial_degree p n)
    rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type, Fin.sum_univ_three] at hdeg
    have hcoord (r : Fin 3) (i : Fin n) : e (r, i) < p :=
      (le_degreeOf_of_mem_support (r, i) he).trans_lt ((apPolynomial_degreeOf p n _).trans_lt (by omega))
    have hr (r : Fin 3) (h : 3 * (∑ i : Fin n, e (r, i)) ≤ (p - 1) * n) :
        f r e ∈ Set.range b := ⟨⟨fun i => ⟨e (r, i), hcoord r i⟩, h⟩, rfl⟩
    by_cases h₀ : 3 * (∑ i : Fin n, e (0, i)) ≤ (p - 1) * n
    · exact Or.inl (hr 0 h₀)
    by_cases h₁ : 3 * (∑ i : Fin n, e (1, i)) ≤ (p - 1) * n
    · exact Or.inr (Or.inl (hr 1 h₁))
    · exact Or.inr (Or.inr (hr 2 (by omega)))
  · intro x y z
    have hEval := apPolynomial_eval p n hp x.val y.val z.val
    rw [eval_eq] at hEval
    have ht (e : Fin 3 × Fin n →₀ ℕ) :
        (∏ j ∈ e.support, (![x.val, y.val, z.val] j.1) j.2 ^ e j) =
          f 0 e x * f 1 e y * f 2 e z := by
      change e.prod (fun j k => (![x.val, y.val, z.val] j.1) j.2 ^ k) = _
      rw [Finsupp.prod_fintype e _ (by simp), Fintype.prod_prod_type, Fin.prod_univ_three]
      rfl
    simp_rw [ht, ← mul_assoc] at hEval
    change (∑ j ∈ P.support, coeff j P * f 0 j x * f 1 j y * f 2 j z) = _
    change (∑ j ∈ P.support, coeff j P * f 0 j x * f 1 j y * f 2 j z) = _ at hEval
    rw [hEval]
    congr 1
    apply propext
    constructor
    · intro he
      have hxy := hA _ x.property _ y.property _ z.property he
      have hxz := double_injective p n hp (by simpa [hxy] using he)
      exact ⟨Subtype.ext hxy, Subtype.ext (hxy.trans hxz)⟩
    · rintro ⟨rfl, rfl⟩
      rfl

open Filter Set in
private theorem cap_weight (p : ℕ) (hp : 2 < p) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (∑ j : Fin p, t ^ (3 * j.val)) < (p : ℝ) * t ^ (p - 1) := by
  let f (t : ℝ) := (∑ j ∈ range p, t ^ (3 * j)) - (p : ℝ) * t ^ (p - 1)
  let d : ℝ := (∑ j ∈ range p, (↑(3 * j) : ℝ)) - (p : ℝ) * ↑(p - 1)
  have hdf : HasDerivAt f d 1 := by
    have h₁ : HasDerivAt (fun t : ℝ => ∑ j ∈ range p, t ^ (3 * j))
        (∑ j ∈ range p, (↑(3 * j) : ℝ)) 1 := by
      apply HasDerivAt.fun_sum
      intro j _
      simpa only [one_pow, mul_one] using hasDerivAt_pow (3 * j) (1 : ℝ)
    have h₂ : HasDerivAt (fun t : ℝ => (p : ℝ) * t ^ (p - 1))
        ((p : ℝ) * ↑(p - 1)) 1 := by
      simpa only [one_pow, mul_one] using (hasDerivAt_pow (p - 1) (1 : ℝ)).const_mul (p : ℝ)
    exact h₁.sub h₂
  have hd : 0 < d := by
    have hs := Finset.sum_range_id_mul_two p
    have hs' := congrArg (fun k : ℕ => (k : ℝ)) hs
    push_cast at hs'
    have hpos : 0 < (p : ℝ) * ↑(p - 1) := by
      exact mul_pos (by exact_mod_cast (show 0 < p by omega))
        (by exact_mod_cast (show 0 < p - 1 by omega))
    dsimp [d]
    push_cast
    rw [← mul_sum]
    linarith
  have hf : f 1 = 0 := by simp [f]
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hdf).1
  have hpositive : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < slope f 1 t :=
    hs.eventually (lt_mem_nhds hd)
  have hzero : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < t :=
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  have hleft : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Iio (1 : ℝ) := self_mem_nhdsWithin
  obtain ⟨t, hlt, hsl, ht⟩ := (hleft.and (hpositive.and hzero)).exists
  have ht1 : t < 1 := hlt
  rw [slope_def_field, hf, sub_zero] at hsl
  have hft : f t < 0 := by
    exact (div_pos_iff.mp hsl).elim (fun h => False.elim (by linarith [h.2])) And.left
  refine ⟨t, ht, ht1, ?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => t ^ (3 * j)) p]
  exact sub_neg.mp hft

private theorem low_card_bound (p : ℕ) (hp : 2 < p) :
    ∃ c : ℝ, 0 < c ∧ c < p ∧ ∀ n : ℕ, (Fintype.card (Low p n) : ℝ) ≤ c ^ n := by
  classical
  obtain ⟨t, ht, ht1, hsum⟩ := cap_weight p hp
  let q : ℝ := ∑ j : Fin p, t ^ (3 * j.val)
  let c := q / t ^ (p - 1)
  have hq : 0 < q := by
    let j : Fin p := ⟨0, by omega⟩
    exact sum_pos' (fun i _ => by positivity) ⟨j, mem_univ _, by positivity⟩
  refine ⟨c, div_pos hq (by positivity), (div_lt_iff₀ (by positivity)).2 hsum, ?_⟩
  intro n
  let weight (e : Fin n → Fin p) : ℝ := ∏ i : Fin n, t ^ (3 * (e i).val)
  have hw (e : Low p n) : t ^ ((p - 1) * n) ≤ weight e.val := by
    change _ ≤ ∏ i : Fin n, t ^ (3 * (e.val i).val)
    rw [prod_pow_eq_pow_sum, ← mul_sum]
    exact pow_le_pow_of_le_one ht.le ht1.le e.property
  have hs : (Fintype.card (Low p n) : ℝ) * t ^ ((p - 1) * n) ≤ q ^ n := by
    calc
      _ = ∑ _e : Low p n, t ^ ((p - 1) * n) := by simp
      _ ≤ ∑ e : Low p n, weight e.val := sum_le_sum (fun e _ => hw e)
      _ ≤ ∑ e : Fin n → Fin p, weight e := by
        let pred (e : Fin n → Fin p) := 3 * (∑ i, (e i).val) ≤ (p - 1) * n
        have hSub : (∑ e ∈ univ.filter pred, weight e) = ∑ e : Low p n, weight e.val :=
          Finset.sum_subtype (F := instFintypeLow p n) _ (by simp [pred]) _
        rw [← hSub]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun e _ _ => by
          exact prod_nonneg (fun _ _ => by positivity))
      _ = q ^ n := by
        change (∑ e : Fin n → Fin p, ∏ i : Fin n, t ^ (3 * (e i).val)) = _
        rw [← Fintype.prod_sum (fun (_ : Fin n) (j : Fin p) => t ^ (3 * j.val))]
        simp [q]
  change _ ≤ (q / t ^ (p - 1)) ^ n
  rw [div_pow, ← pow_mul]
  exact (le_div_iff₀ (by positivity)).2 hs

private theorem cap_bound (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ∃ c : ℝ, 0 < c ∧ c < p ∧ ∀ (n : ℕ) (A : Finset (Vec p n)),
      APFree A → (A.card : ℝ) ≤ 2 * c ^ n := by
  obtain ⟨c, hc, hcp, hbound⟩ := low_card_bound p hp
  refine ⟨c, hc, hcp, fun n A hA => ?_⟩
  have h := cap_card_low p n hp A hA
  exact (by exact_mod_cast h : (A.card : ℝ) ≤ 2 * (Fintype.card (Low p n) : ℝ)).trans
    (by gcongr; exact hbound n)

private def Adj {G : Type*} [Add G] (A : Finset G) (x y : G) : Prop :=
  x ∈ A ∧ y ∈ A ∧ x ≠ y ∧ ∃ z ∈ A, x + y = z + z

private def TriangleFree {G : Type*} [Add G] (A : Finset G) : Prop :=
  ∀ x y z, Adj A x y → Adj A x z → Adj A y z → False

private theorem triangleFree_of_onlyDegenerate {p n : ℕ} {A : Finset (Vec p n)}
    (hA : OnlyDegenerate p n A) : TriangleFree A := by
  rintro x y z ⟨hx, hy, hxy, a, ha, h₁⟩ ⟨-, hz, hxz, b, hb, h₂⟩ ⟨-, -, hyz, c, hc, h₃⟩
  rcases hA x hx y hy z hz a ha b hb c hc (by rwa [two_nsmul]) (by rwa [two_nsmul])
    (by rwa [two_nsmul]) with h | h | h
  · exact hxy h
  · exact hxz h
  · exact hyz h

private noncomputable def neighbors {G : Type*} [Add G] (A : Finset G) (x : G) :
    Finset G := by
  classical
  exact A.filter (Adj A x)

private theorem mem_neighbors {G : Type*} [Add G] {A : Finset G} {x y : G} :
    y ∈ neighbors A x ↔ Adj A x y := by
  classical
  exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨h.2.1, h⟩⟩

private theorem neighbors_apFree {G : Type*} [Add G] {A : Finset G}
    (hA : TriangleFree A) (x : G) : APFree (neighbors A x) := by
  intro y hy z hz w hw h
  by_contra hne
  rw [mem_neighbors] at hy hz hw
  exact hA x y z hy hz ⟨hy.2.1, hz.2.1, hne, w, hw.2.1, h⟩

private noncomputable def edges {G : Type*} [Add G] (A : Finset G) : Finset (G × G) := by
  classical
  exact (A ×ˢ A).filter (fun xy => Adj A xy.1 xy.2)

private theorem mem_edges {G : Type*} [Add G] {A : Finset G} {xy : G × G} :
    xy ∈ edges A ↔ Adj A xy.1 xy.2 := by
  classical
  exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_product.mpr ⟨h.1, h.2.1⟩, h⟩⟩

private theorem card_edges {G : Type*} [Add G] (A : Finset G) :
    (edges A).card = ∑ x ∈ A, (neighbors A x).card := by
  classical
  simp only [edges, neighbors, card_filter, sum_product]

private theorem apFree_map {G H : Type*} [AddZeroClass G] [AddZeroClass H]
    (e : G ≃+ H) (A : Finset G) (hA : APFree A) : APFree (A.map e.toEquiv.toEmbedding) := by
  intro x' hx' y' hy' z' hz' h
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hx'
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hy'
  obtain ⟨z, hz, rfl⟩ := mem_map.mp hz'
  change e x + e y = e z + e z at h
  rw [← map_add, ← map_add] at h
  exact congrArg e (hA x hx y hy z hz (e.injective h))

private theorem adj_map {G H : Type*} [AddZeroClass G] [AddZeroClass H] (e : G ≃+ H)
    (A : Finset G) (x y : G) :
    Adj (A.map e.toEquiv.toEmbedding) (e x) (e y) ↔ Adj A x y := by
  classical
  have hm (w : G) : e w ∈ A.map e.toEquiv.toEmbedding ↔ w ∈ A := by simp
  constructor
  · rintro ⟨hx, hy, hne, w, hw, h⟩
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hw
    change e x + e y = e z + e z at h
    exact ⟨(hm x).mp hx, (hm y).mp hy, fun hxy => hne (congrArg e hxy), z, hz,
      e.injective (by simpa only [map_add] using h)⟩
  · rintro ⟨hx, hy, hne, z, hz, h⟩
    exact ⟨(hm x).mpr hx, (hm y).mpr hy, fun he => hne (e.injective he), e z, (hm z).mpr hz,
      by simpa only [map_add] using congrArg e h⟩

private theorem triangleFree_map {G H : Type*} [AddZeroClass G] [AddZeroClass H]
    (e : G ≃+ H) {A : Finset G} (hA : TriangleFree A) :
    TriangleFree (A.map e.toEquiv.toEmbedding) := by
  intro x y z hxy hxz hyz
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  obtain ⟨z, rfl⟩ := e.surjective z
  exact hA x y z ((adj_map e A x y).mp hxy) ((adj_map e A x z).mp hxz) ((adj_map e A y z).mp hyz)

section Affine

open Classical

variable {K H : Type*} [Field K] [AddZeroClass H]

private def affineValue (ι : H →+ K) (e : Kˣ × K) (x : H) : K :=
  e.2 + e.1.val * ι x

private theorem affine_pair_injective (ι : H →+ K) (hi : Function.Injective ι)
    {x y : H} (hxy : x ≠ y) :
    Function.Injective (fun e : Kˣ × K => (affineValue ι e x, affineValue ι e y)) := by
  rintro ⟨s, t⟩ ⟨s', t'⟩ h
  have hx : t + s.val * ι x = t' + s'.val * ι x := congrArg Prod.fst h
  have hy : t + s.val * ι y = t' + s'.val * ι y := congrArg Prod.snd h
  have hs : s.val * (ι y - ι x) = s'.val * (ι y - ι x) := by
    linear_combination hy - hx
  have he : s = s' :=
    Units.ext (mul_right_cancel₀ (sub_ne_zero.mpr (fun he => hxy (hi he.symm))) hs)
  subst s'
  exact Prod.ext rfl (add_right_cancel hx)

private theorem affine_ap (ι : H →+ K) (e : Kˣ × K) {x y z : H}
    (h : x + y = z + z) :
    affineValue ι e x + affineValue ι e y = affineValue ι e z + affineValue ι e z := by
  have h' : ι x + ι y = ι z + ι z := by simpa only [map_add] using congrArg ι h
  unfold affineValue
  linear_combination e.1.val * h'

variable [DecidableEq K] [Fintype H]

private theorem induced_bound (ι : H →+ K) (hi : Function.Injective ι)
    (A : Finset K) (C : ℝ) (hC : ∀ B : Finset H, APFree B → (B.card : ℝ) ≤ C)
    (e : Kˣ × K) :
    (∑ x : H, if affineValue ι e x ∈ A then 1 else 0 : ℝ) ≤
      C + ∑ xy : H × H, if xy.1 ≠ xy.2 ∧ Adj A (affineValue ι e xy.1) (affineValue ι e xy.2)
        then 1 else 0 := by
  classical
  let f := affineValue ι e
  let B : Finset H := univ.filter (fun x => f x ∈ A)
  let good (x : H) : Prop := ∀ y : H, ¬ Adj A (f x) (f y)
  let E : Finset (H × H) :=
    univ.filter (fun xy => xy.1 ≠ xy.2 ∧ Adj A (f xy.1) (f xy.2))
  have hgood : APFree (B.filter good) := by
    intro x hx y hy z hz h
    by_contra hne
    have hmem {v : H} (hv : v ∈ B.filter good) : f v ∈ A :=
      (mem_filter.mp (mem_filter.mp hv).1).2
    have hf : Function.Injective f := fun u v huv =>
      hi (mul_left_cancel₀ (Units.ne_zero e.1) (add_left_cancel huv))
    exact (mem_filter.mp hx).2 y
      ⟨hmem hx, hmem hy, fun he => hne (hf he), f z, hmem hz, affine_ap ι e h⟩
  have hbad : (B.filter (fun x => ¬ good x)).card ≤ E.card := by
    have hw (x : {x // x ∈ B.filter (fun x => ¬ good x)}) :
        ∃ y : H, Adj A (f x.val) (f y) := by
      have hh := (mem_filter.mp x.property).2
      simpa only [good, not_forall, not_not] using hh
    choose y hy using hw
    let j (x : {x // x ∈ B.filter (fun x => ¬ good x)}) : E :=
      ⟨(x.val, y x), mem_filter.mpr ⟨mem_univ _, fun he => (hy x).2.2.1 (congrArg f he), hy x⟩⟩
    exact card_le_card_of_injective (f := j) (fun u v huv => Subtype.ext (congrArg (Prod.fst ∘ Subtype.val) huv))
  have hB : B.card = (B.filter good).card + (B.filter (fun x => ¬ good x)).card := by
    exact (card_filter_add_card_filter_not (s := B) good).symm
  have hcombined : (B.card : ℝ) ≤ C + (E.card : ℝ) := by
    rw [hB, Nat.cast_add]
    exact add_le_add (hC _ hgood) (by exact_mod_cast hbad)
  simpa only [B, E, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hcombined

variable [Fintype K]

omit [Fintype H] in
private theorem sum_affine_vertices (ι : H →+ K) (A : Finset K) (x : H) :
    (∑ e : Kˣ × K, if affineValue ι e x ∈ A then 1 else 0 : ℝ) =
      (Fintype.card Kˣ : ℝ) * (A.card : ℝ) := by
  classical
  rw [Fintype.sum_prod_type]
  have h (s : Kˣ) : (∑ t : K, if t + s.val * ι x ∈ A then 1 else 0 : ℝ) = A.card := by
    let u : K ≃ K := Equiv.addRight (s.val * ι x)
    calc
      _ = ∑ a : K, (if a ∈ A then 1 else 0 : ℝ) := Equiv.sum_comp u _
      _ = _ := by rw [← sum_filter]; simp
  calc
    _ = ∑ _s : Kˣ, (A.card : ℝ) := by
      apply sum_congr rfl
      intro s _
      exact h s
    _ = _ := by simp

omit [Fintype H] in
private theorem sum_affine_edges (ι : H →+ K) (hi : Function.Injective ι) (A : Finset K)
    (xy : H × H) :
    (∑ e : Kˣ × K, if xy.1 ≠ xy.2 ∧ Adj A (affineValue ι e xy.1) (affineValue ι e xy.2)
      then 1 else 0 : ℝ) ≤ (edges A).card := by
  classical
  by_cases h : xy.1 = xy.2
  · simp [h]
  · have hh : (univ.filter (fun e : Kˣ × K =>
          Adj A (affineValue ι e xy.1) (affineValue ι e xy.2))).card ≤ (edges A).card :=
      card_le_card_of_injOn (fun e => (affineValue ι e xy.1, affineValue ι e xy.2))
        (fun _ he => mem_edges.mpr ((mem_filter.mp he).2))
        (affine_pair_injective ι hi h).injOn
    have hhR : (↑((univ.filter (fun e : Kˣ × K =>
          Adj A (affineValue ι e xy.1) (affineValue ι e xy.2))).card) : ℝ) ≤ (edges A).card := by
      exact_mod_cast hh
    calc
      _ = ∑ e : Kˣ × K, (if Adj A (affineValue ι e xy.1) (affineValue ι e xy.2)
          then 1 else 0 : ℝ) := by
        apply sum_congr rfl
        intro e _
        by_cases he : Adj A (affineValue ι e xy.1) (affineValue ι e xy.2)
        · rw [if_pos ⟨h, he⟩, if_pos he]
        · rw [if_neg (fun hp => he hp.2), if_neg he]
      _ ≤ _ := by
        simpa only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hhR

private theorem affine_average (ι : H →+ K) (hi : Function.Injective ι)
    (A : Finset K) (C : ℝ) (hC : ∀ B : Finset H, APFree B → (B.card : ℝ) ≤ C) :
    (Fintype.card H : ℝ) * (Fintype.card Kˣ : ℝ) * A.card ≤
      (Fintype.card K : ℝ) * (Fintype.card Kˣ : ℝ) * C +
        (Fintype.card H : ℝ) ^ 2 * (edges A).card := by
  classical
  let v (e : Kˣ × K) (x : H) : ℝ := if affineValue ι e x ∈ A then 1 else 0
  let w (e : Kˣ × K) (xy : H × H) : ℝ :=
    if xy.1 ≠ xy.2 ∧ Adj A (affineValue ι e xy.1) (affineValue ι e xy.2) then 1 else 0
  have hv : (∑ e, ∑ x, v e x) = (Fintype.card H : ℝ) * (Fintype.card Kˣ : ℝ) * A.card := by
    rw [sum_comm]
    simp only [v, sum_affine_vertices, sum_const, card_univ, nsmul_eq_mul, mul_assoc]
  have hw : (∑ e, ∑ xy, w e xy) ≤ (Fintype.card H : ℝ) ^ 2 * (edges A).card := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _xy : H × H, ((edges A).card : ℝ) :=
        sum_le_sum (fun xy _ => sum_affine_edges ι hi A xy)
      _ = _ := by simp [pow_two, Fintype.card_prod]
  have h := sum_le_sum (s := (univ : Finset (Kˣ × K))) (fun e _ => induced_bound ι hi A C hC e)
  change (∑ e, ∑ x, v e x) ≤ ∑ e, (C + ∑ xy, w e xy) at h
  rw [sum_add_distrib, hv] at h
  exact h.trans (add_le_add (by simp [Fintype.card_prod, mul_comm]) hw)

end Affine

private theorem card_vec (p n : ℕ) [NeZero p] : Fintype.card (Vec p n) = p ^ n := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]

private def extendByZero (p m n : ℕ) : Vec p m →+ Vec p n where
  toFun x i := if h : i.val < m then x ⟨i.val, h⟩ else 0
  map_zero' := by ext i; simp
  map_add' x y := by
    funext i
    change (if h : i.val < m then x ⟨i.val, h⟩ + y ⟨i.val, h⟩ else 0) = _
    split <;> simp [*]

private theorem extendByZero_injective (p m n : ℕ) (hm : m ≤ n) :
    Function.Injective (extendByZero p m n) := by
  intro x y he
  funext i
  have hi := congrFun he ⟨i.val, i.isLt.trans_le hm⟩
  simpa [extendByZero, i.isLt] using hi

/-- Count vertices in affine copies of a smaller vector space using translations,
and count ordered pairs using the injectivity of evaluation at two distinct points. -/
private theorem midpoint_average (p n m : ℕ) [Fact p.Prime] (hn : n ≠ 0) (hm : m ≤ n)
    (c : ℝ)
    (hcap : ∀ (d : ℕ) (B : Finset (Vec p d)), APFree B → (B.card : ℝ) ≤ 2 * c ^ d)
    (A : Finset (Vec p n)) (hA : TriangleFree A) :
    (p : ℝ) ^ m * ((p : ℝ) ^ n - 1) * A.card ≤
      (p : ℝ) ^ n * ((p : ℝ) ^ n - 1) * (2 * c ^ m) +
        ((p : ℝ) ^ m) ^ 2 * (A.card * (2 * c ^ n)) := by
  classical
  let K := GaloisField p n
  let : Fintype K := Fintype.ofFinite K
  let e : Vec p n ≃+ K :=
    (LinearEquiv.ofFinrankEq (R := ZMod p) (Vec p n) K (by
      rw [Module.finrank_pi, Fintype.card_fin, GaloisField.finrank p hn])).toAddEquiv
  let B := A.map e.toEquiv.toEmbedding
  let ι := e.toAddMonoidHom.comp (extendByZero p m n)
  have hι : Function.Injective ι := e.injective.comp (extendByZero_injective p m n hm)
  have hB : TriangleFree B := triangleFree_map e hA
  have hdeg (x : K) : ((neighbors B x).card : ℝ) ≤ 2 * c ^ n := by
    have hh := hcap n _ (apFree_map e.symm _ (neighbors_apFree hB x))
    rwa [card_map] at hh
  have hE : ((edges B).card : ℝ) ≤ A.card * (2 * c ^ n) := by
    rw [card_edges, Nat.cast_sum]
    calc
      _ ≤ ∑ _x ∈ B, (2 * c ^ n) := sum_le_sum (fun x _ => hdeg x)
      _ = _ := by simp [B]
  have h :=
    affine_average ι hι B (2 * c ^ m) (hcap m)
  have hK : Fintype.card K = p ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p n hn
  have hK' : (Fintype.card Kˣ : ℝ) = (p : ℝ) ^ n - 1 := by
    have hr := Fintype.card_eq_card_units_add_one (α := K)
    have hr' := congrArg (fun t : ℕ => (t : ℝ)) hr
    rw [hK] at hr'
    push_cast at hr'
    linarith
  have hAcard : B.card = A.card := card_map _
  rw [card_vec, hAcard, hK', hK] at h
  push_cast at h
  exact h.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left hE (sq_nonneg ((p : ℝ) ^ m))) _)

private theorem nonlinear_bound {P M N C a : ℝ} (hP : 2 ≤ P) (hM : 0 < M) (ha : 0 ≤ a)
    (hsmall : 8 * (M * N) ≤ P)
    (h : M * (P - 1) * a ≤ P * (P - 1) * (2 * C) + M ^ 2 * (a * (2 * N))) :
    a ≤ 4 * P * (C / M) := by
  have hq : 0 < P - 1 := by linarith
  have hqhalf : 4 * (M * N) ≤ P - 1 := by linarith
  have he : M ^ 2 * (a * (2 * N)) ≤ M * (P - 1) * a / 2 := by
    have hu := mul_le_mul_of_nonneg_right hqhalf (mul_nonneg hM.le ha)
    calc
      M ^ 2 * (a * (2 * N)) = 4 * (M * N) * (M * a) / 2 := by ring
      _ ≤ (P - 1) * (M * a) / 2 := by linarith
      _ = _ := by ring
  have hle : (M * a) * (P - 1) ≤ (4 * P * C) * (P - 1) := by linarith
  have hl := le_of_mul_le_mul_right hle hq
  calc
    a = (M * a) / M := by field_simp
    _ ≤ (4 * P * C) / M := div_le_div_of_nonneg_right hl hM.le
    _ = 4 * P * (C / M) := by ring

private theorem proper_of_onlyDegenerate (p n : ℕ) [Fact p.Prime] (hp : 2 < p)
    (hn : n ≠ 0) (A : Finset (Vec p n)) (hA : OnlyDegenerate p n A) :
    (A.card : ℝ) ≤ (p : ℝ) ^ n - 1 := by
  classical
  have hproper : A ≠ univ := by
    intro he
    subst A
    let x : Vec p n := fun _ => 0
    let y : Vec p n := fun _ => 1
    let z : Vec p n := fun _ => 2
    let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    let mid (u v : Vec p n) : Vec p n := fun j => (u j + v j) / 2
    have hmid (u v : Vec p n) : u + v = 2 • mid u v := by
      funext j
      rw [two_nsmul]
      change u j + v j = (u j + v j) / 2 + (u j + v j) / 2
      rw [← two_mul]
      field_simp [two_ne_zero_zmod p hp]
    rcases hA x (mem_univ _) y (mem_univ _) z (mem_univ _) (mid x y) (mem_univ _)
      (mid x z) (mem_univ _) (mid y z) (mem_univ _) (hmid x y) (hmid x z) (hmid y z) with
      h | h | h
    · exact zero_ne_one (congrFun h i : (0 : ZMod p) = 1)
    · exact two_ne_zero_zmod p hp (congrFun h i : (0 : ZMod p) = 2).symm
    · have h' : (1 : ZMod p) = 2 := congrFun h i
      exact one_ne_zero (by linear_combination -h')
  have hlt : A.card < p ^ n := by
    rw [← card_vec, ← card_univ]
    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, hproper⟩)
  have hle : A.card + 1 ≤ p ^ n := by omega
  have hr : (A.card : ℝ) + 1 ≤ (p : ℝ) ^ n := by exact_mod_cast hle
  linarith

open Filter Set in
private theorem choose_base (P θ₀ : ℝ) (hθ₀ : θ₀ < P) (N : ℕ) :
    ∃ θ : ℝ, θ₀ < θ ∧ θ < P ∧ ∀ n : ℕ, n < N → P ^ n - 1 < θ ^ n := by
  have h n : ∀ᶠ θ in 𝓝[<] P, P ^ n - 1 < θ ^ n := by
    have hpow : Continuous fun θ : ℝ => θ ^ n := continuous_id.pow n
    exact hpow.continuousAt.continuousWithinAt.tendsto.eventually
      (lt_mem_nhds (sub_lt_self _ zero_lt_one))
  have hall : ∀ᶠ θ in 𝓝[<] P, ∀ n ∈ Set.Iio N, P ^ n - 1 < θ ^ n :=
    (Filter.eventually_all_finite (Set.finite_Iio N)).2 (fun n _ => h n)
  have h₀ : ∀ᶠ θ in 𝓝[<] P, θ₀ < θ :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hθ₀)
  have hP : ∀ᶠ θ in 𝓝[<] P, θ ∈ Set.Iio P := self_mem_nhdsWithin
  exact (h₀.and (hP.and hall)).exists

private theorem eventual_exponential (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (c : ℝ) (hc : 0 < c) (hcpp : c < p)
    (hcap : ∀ (d : ℕ) (B : Finset (Vec p d)), APFree B → (B.card : ℝ) ≤ 2 * c ^ d) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ < p ∧ ∃ N : ℕ,
      ∀ n ≥ N, ∀ A : Finset (Vec p n), TriangleFree A → (A.card : ℝ) ≤ θ₀ ^ n := by
  let P : ℝ := p
  have hP : 2 < P := by
    change (2 : ℝ) < (p : ℝ)
    exact_mod_cast hp
  have hP0 : 0 < P := by linarith
  let r := c / P
  have hr : 0 < r := div_pos hc hP0
  have hr1 : r < 1 := (div_lt_one hP0).2 hcpp
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (8 * P) by positivity) hr1
  let k := k₀ + 1
  have hk : 0 < k := Nat.succ_pos _
  have hkr : P * r ^ k ≤ 1 / 8 := by
    have h₁ : r ^ k ≤ 1 / (8 * P) :=
      (pow_le_pow_of_le_one hr.le hr1.le (Nat.le_succ k₀)).trans hk₀.le
    have h₂ := (le_div_iff₀ (show 0 < 8 * P by positivity)).mp h₁
    nlinarith only [h₂]
  let σ := Real.sqrt r
  have hσ : 0 < σ := Real.sqrt_pos.2 hr
  have hσ2 : σ ^ 2 = r := Real.sq_sqrt hr.le
  have hσ1 : σ < 1 := by
    change Real.sqrt r < 1
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hr.le hr1
  let ρ := σ ^ (1 / (k : ℝ))
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hσ _
  have hρ1 : ρ < 1 := Real.rpow_lt_one hσ.le hσ1 (by positivity)
  have hρk : ρ ^ k = σ := by
    change (σ ^ (1 / (k : ℝ))) ^ k = σ
    rw [← Real.rpow_natCast, ← Real.rpow_mul hσ.le]
    have he : 1 / (k : ℝ) * (k : ℝ) = 1 := by field_simp
    rw [he, Real.rpow_one]
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one (show 0 < σ / 4 by positivity) hσ1
  refine ⟨P * ρ, mul_pos hP0 hρ, ?_, k * (T + 1), ?_⟩
  · simpa using mul_lt_mul_of_pos_left hρ1 hP0
  intro n hn A hA
  have hkn : k ≤ n := (Nat.le_mul_of_pos_right _ (Nat.succ_pos T)).trans hn
  have hn0 : n ≠ 0 := (hk.trans_le hkn).ne'
  let m := n / k
  have hm : 0 < m := Nat.div_pos hkn hk
  have hmn : m ≤ n := Nat.div_le_self _ _
  have hkm : k * m ≤ n := Nat.mul_div_le n k
  have hmT : T ≤ m := (Nat.le_div_iff_mul_le hk).2 (by
    calc
      T * k ≤ (T + 1) * k := Nat.mul_le_mul_right k (Nat.le_succ T)
      _ ≤ n := by simpa [Nat.mul_comm] using hn)
  have hsmall : 8 * (P ^ m * c ^ n) ≤ P ^ n := by
    have h₁ : P ^ m * r ^ n ≤ (P * r ^ k) ^ m := by
      rw [mul_pow, ← pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr1.le hkm) (by positivity)
    have h8 : ((1 : ℝ) / 8) ^ m ≤ 1 / 8 := by
      have hh := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 1 / 8 by norm_num)
        (show (1 : ℝ) / 8 ≤ 1 by norm_num) (show 1 ≤ m by omega)
      simpa only [pow_one] using hh
    have h₂ : (P * r ^ k) ^ m ≤ (1 : ℝ) / 8 :=
      (pow_le_pow_left₀ (by positivity) hkr _).trans h8
    have h₃ : 8 * (P ^ m * r ^ n) ≤ 1 := by linarith [h₁.trans h₂]
    dsimp [r] at h₃
    rw [div_pow, ← mul_div_assoc, ← mul_div_assoc] at h₃
    simpa only [one_mul] using (div_le_iff₀ (pow_pos hP0 n)).mp h₃
  have hnP : 2 ≤ P ^ n := by
    have hb : 1 ≤ P := by linarith
    have h₁ := pow_le_pow_right₀ hb (show 1 ≤ n by omega)
    rw [pow_one] at h₁
    linarith
  have hA' := midpoint_average p n m hn0 hmn c hcap A hA
  have hA'' := nonlinear_bound hnP (pow_pos hP0 m) (by positivity : 0 ≤ (A.card : ℝ)) hsmall hA'
  have ha : (A.card : ℝ) ≤ 4 * P ^ n * r ^ m := by
    simpa [r, div_pow] using hA''
  have hpow : 4 * r ^ m ≤ ρ ^ n := by
    have ht : 4 * σ ^ m ≤ σ := by
      have hh := (pow_le_pow_of_le_one hσ.le hσ1.le hmT).trans hT.le
      linarith
    calc
      4 * r ^ m = σ ^ m * (4 * σ ^ m) := by rw [← hσ2, ← pow_mul, Nat.mul_comm 2 m, pow_mul]; ring
      _ ≤ σ ^ m * σ := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = ρ ^ (k * (m + 1)) := by rw [← pow_succ, pow_mul, hρk]
      _ ≤ ρ ^ n :=
        pow_le_pow_of_le_one hρ.le hρ1.le (Nat.lt_mul_div_succ n hk).le
  rw [mul_pow]
  calc
    (A.card : ℝ) ≤ 4 * P ^ n * r ^ m := ha
    _ = P ^ n * (4 * r ^ m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

private theorem main_bound (p : ℕ) (hp : p.Prime) (h₂ : 2 < p) :
    ∃ θ : ℝ, θ < p ∧ ∀ n : ℕ, ∀ A : Finset (Vec p n),
      OnlyDegenerate p n A → (A.card : ℝ) ≤ θ ^ n := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, hc, hcp, hcap⟩ := cap_bound p h₂
  obtain ⟨θ₀, hpos, hθ₀, N, hlarge⟩ := eventual_exponential p h₂ c hc hcp hcap
  obtain ⟨θ, hθθ₀, hθ, hsmall⟩ := choose_base (p : ℝ) θ₀ hθ₀ N
  refine ⟨θ, hθ, fun n A hA => ?_⟩
  by_cases hn : n = 0
  · subst n
    rw [pow_zero]
    have hcard := card_le_univ A
    rw [card_vec, pow_zero] at hcard
    exact_mod_cast hcard
  by_cases hnN : n < N
  · exact (proper_of_onlyDegenerate p n h₂ hn A hA).trans (hsmall n hnN).le
  · exact (hlarge n (Nat.le_of_not_gt hnN) A (triangleFree_of_onlyDegenerate hA)).trans
      (pow_le_pow_left₀ hpos.le hθθ₀.le n)

end OMA.Mo362228

theorem OMA.solution : type_of% @OMA.S_mo_362228.main := OMA.Mo362228.main_bound
