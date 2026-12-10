import OMAStatements.S_mo_234400

open Filter
open scoped ENNReal

namespace OMA.S_mo_234400

open scoped Topology NNReal

private theorem twoStateLimit (p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (a : ℕ → ℝ) (ha : a 0 = 1)
    (hstep : ∀ n, a (n + 1) = p * a n + (1 - p) * (1 - a n)) :
    Tendsto a atTop (𝓝 (1 / 2)) := by
  have hpow : ∀ n, a n = 1 / 2 + (2 * p - 1)^n / 2 := by
    intro n
    induction n with
    | zero => norm_num [ha]
    | succ n ih =>
      rw [hstep, ih, pow_succ]
      ring
  have hnorm : ‖(2 * p - 1 : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have hlim := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm
  have hsum := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add (hlim.div_const (2 : ℝ))
  simpa only [← hpow, zero_div, add_zero] using hsum

private theorem scaleWalk {G : Type*} [Group G] (r : ℝ≥0∞) (a b : G → ℝ≥0∞)
    (h : ∀ x, a x = r * b x) :
    ∀ n x, walkMass a n x = r^n * walkMass b n x := by
  intro n
  induction n with
  | zero => intro x; simp [walkMass]
  | succ n ih =>
    intro x
    rw [walkMass, walkMass, convolution, convolution, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro y
    rw [h y, ih, pow_succ]
    ac_rfl

private theorem normalizedTracePower {G : Type*} [Group G]
    (H : Subgroup G) (μ : G → ℝ≥0∞)
    (hpos : 0 < returnMass H μ) (hle : returnMass H μ ≤ 1) :
    ∀ n y, walkMass (firstReturn H μ) n y =
      returnMass H μ ^ n * walkMass (conditionedStep H μ) n y := by
  apply scaleWalk
  intro x
  exact (ENNReal.mul_div_cancel hpos.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top hle)).symm

private theorem returnMassPos {G : Type*} [Group G] (H : Subgroup G)
    (μ : G → ℝ≥0∞) (hμ : IsWalkLaw μ) : 0 < returnMass H μ := by
  classical
  obtain ⟨g, hg⟩ : ∃ x, μ x ≠ 0 := by
    by_contra! h
    have := ENNReal.tsum_eq_zero.mpr h
    rw [hμ.1] at this
    exact one_ne_zero this
  rw [pos_iff_ne_zero, returnMass]
  intro hz
  have hz := ENNReal.tsum_eq_zero.mp hz
  by_cases gh : g ∈ H
  · have h0 := ENNReal.tsum_eq_zero.mp (hz ⟨g, gh⟩) 0
    have h1 := ENNReal.tsum_eq_zero.mp h0 ![g]
    simp [List.ofFn_succ, hg] at h1
  · have h0 := ENNReal.tsum_eq_zero.mp (hz 1) 1
    have h1 := ENNReal.tsum_eq_zero.mp h0 ![g, g⁻¹]
    have noInside : ∀ j : ℕ, 0 < j → j < 1 + 1 →
        ((List.ofFn ![g, g⁻¹]).take j).prod ∉ H := by
      intro j hj hj'
      have : j = 1 := by omega
      subst j
      simpa [List.ofFn_succ] using gh
    have hprod : (List.ofFn ![g, g⁻¹]).prod = ((1 : H) : G) := by
      simp [List.ofFn_succ]
    rw [if_pos ⟨hprod, noInside⟩] at h1
    simp [Fin.prod_univ_two, hμ.2.2.1, hg] at h1

private theorem walkMassTotal {G : Type*} [Group G] (μ : G → ℝ≥0∞) :
    ∀ n, (∑' x, walkMass μ n x) = (∑' x, μ x)^n := by
  intro n
  induction n with
  | zero =>
    classical
    simp [walkMass, identityMass]
  | succ n ih =>
    simp only [walkMass, convolution]
    rw [ENNReal.tsum_comm]
    have h (x : G) : ∑' y, μ x * walkMass μ n (x⁻¹ * y) =
        μ x * (∑' y, walkMass μ n y) := by
      rw [ENNReal.tsum_mul_left]
      congr 1
      exact (Equiv.mulLeft x⁻¹).tsum_eq (walkMass μ n)
    simp_rw [h]
    rw [ENNReal.tsum_mul_right, ih, pow_succ, mul_comm]

private def shift : ExampleGroup :=
  (Multiplicative.ofAdd (1 : ZMod 2), 1)

private theorem shiftMass : exampleLaw shift = 1 / 5 := by
  simp [exampleLaw, shift]

private theorem walkSupported : ∀ n (x : ExampleGroup), x.1 ≠ shift.1^n →
    walkMass exampleLaw n x = 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro x hx
    have h : x ≠ 1 := fun he => hx (by simp [he])
    simp [walkMass, identityMass, h]
  | succ n ih =>
    intro x hx
    rw [walkMass, convolution]
    apply ENNReal.tsum_eq_zero.mpr
    intro y
    by_cases hy : y.1 = shift.1
    · rw [ih]
      · simp
      · intro contra
        have h := congrArg (fun z => y.1 * z) contra
        apply hx
        simpa [pow_succ', ← hy] using h
    · have hz : exampleLaw y = 0 := by simp [exampleLaw, shift] at hy ⊢; simp [hy]
      simp [hz]

private theorem shiftWalkPositive : ∀ n, 0 < walkMass exampleLaw n (shift^n) := by
  classical
  intro n
  induction n with
  | zero => simp [walkMass, identityMass]
  | succ n ih =>
    rw [walkMass, convolution]
    refine lt_of_lt_of_le ?_ (ENNReal.le_tsum shift)
    rw [shiftMass, pow_succ', inv_mul_cancel_left]
    exact ENNReal.mul_pos (by norm_num) ih.ne'

private theorem inExampleSubgroup (n : ℕ) : shift^n ∈ exampleSubgroup := by
  exact Subgroup.pow_mem _ (show shift.2 = 1 from rfl) _

private theorem subgroupUnsupported (n : ℕ) (x : exampleSubgroup)
    (hx : x ≠ ⟨shift^n, inExampleSubgroup n⟩) :
    walkMass exampleLaw n x = 0 := by
  apply walkSupported
  intro h
  apply hx
  apply Subtype.ext
  apply Prod.ext
  · simpa using h
  · have hx2 : x.val.2 = 1 := x.property
    have hn2 : (shift^n).2 = 1 := inExampleSubgroup n
    exact hx2.trans hn2.symm

private theorem exampleFixedTime (hmass : ∑' x, exampleLaw x = 1) (n : ℕ) :
    0 < (∑' y : exampleSubgroup, walkMass exampleLaw n (y : ExampleGroup)) ∧
    walkMass exampleLaw n 1 /
      (∑' y : exampleSubgroup, walkMass exampleLaw n (y : ExampleGroup)) =
      (if n % 2 = 0 then 1 else 0) := by
  classical
  let y : exampleSubgroup := ⟨shift^n, inExampleSubgroup n⟩
  have eq : (∑' x : exampleSubgroup, walkMass exampleLaw n x) = walkMass exampleLaw n y := by
    exact tsum_eq_single y (fun x hx => subgroupUnsupported n x hx)
  have hpos : 0 < walkMass exampleLaw n y := shiftWalkPositive n
  have htop : walkMass exampleLaw n y ≠ ⊤ := by
    have hbound := ENNReal.le_tsum (f := walkMass exampleLaw n) (y : ExampleGroup)
    rw [walkMassTotal, hmass, one_pow] at hbound
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hbound
  have zeroOrOne : (shift^n : ExampleGroup) = 1 ↔ n % 2 = 0 := by
    constructor
    · intro h
      have h' := congrArg (fun x : ExampleGroup => (x.1.toAdd : ZMod 2)) h
      have castZero : (n : ZMod 2) = 0 := by
        simpa [shift, nsmul_eq_mul] using h'
      exact (ZMod.natCast_eq_zero_iff n 2).mp castZero |> Nat.mod_eq_zero_of_dvd
    · intro h
      apply Prod.ext
      · change (shift^n : ExampleGroup).1.toAdd = (1 : ExampleGroup).1.toAdd
        have castZero : (n : ZMod 2) = 0 :=
          (ZMod.natCast_eq_zero_iff n 2).mpr (Nat.dvd_of_mod_eq_zero h)
        simpa [shift, nsmul_eq_mul] using castZero
      · exact inExampleSubgroup n
  rw [eq]
  refine ⟨hpos, ?_⟩
  split_ifs with hn
  · have hy : (y : ExampleGroup) = 1 := zeroOrOne.mpr hn
    rw [← hy, ENNReal.div_self hpos.ne' htop]
  · have hy : (1 : exampleSubgroup) ≠ y := by
      intro h
      exact hn (zeroOrOne.mp (congrArg Subtype.val h).symm)
    change walkMass exampleLaw n ((1 : exampleSubgroup) : ExampleGroup) / _ = 0
    rw [subgroupUnsupported n 1 hy, ENNReal.zero_div]

private def exampleMove (m : Option (Fin 2 × Bool)) : ExampleGroup :=
  (shift.1, match m with
    | none => 1
    | some (i, true) => FreeGroup.of i
    | some (i, false) => (FreeGroup.of i)⁻¹)

private theorem exampleMoveWord (m : Option (Fin 2 × Bool)) :
    (exampleMove m).2.toWord = m.toList := by
  rcases m with _ | ⟨i, b⟩
  · simp [exampleMove, FreeGroup.toWord_one]
  · cases b <;> simp [exampleMove, FreeGroup.toWord_inv, FreeGroup.toWord_of, FreeGroup.invRev]

private theorem exampleMoveInjective : Function.Injective exampleMove := by
  intro a b h
  have h' := congrArg (fun x : ExampleGroup => x.2.toWord) h
  simp only [exampleMoveWord] at h'
  cases a <;> cases b <;> simp_all

private theorem exampleLawSupport (x : ExampleGroup) :
    x ∈ Set.range exampleMove ↔
      x.1 = Multiplicative.ofAdd (1 : ZMod 2) ∧
        (x.2 = 1 ∨ ∃ i : Fin 2, x.2 = FreeGroup.of i ∨ x.2 = (FreeGroup.of i)⁻¹) := by
  constructor
  · rintro ⟨m, rfl⟩
    rcases m with _ | ⟨i, b⟩
    · exact ⟨rfl, Or.inl rfl⟩
    · cases b
      · exact ⟨rfl, Or.inr ⟨i, Or.inr rfl⟩⟩
      · exact ⟨rfl, Or.inr ⟨i, Or.inl rfl⟩⟩
  · rintro ⟨hx, h | ⟨i, h | h⟩⟩
    · exact ⟨none, Prod.ext hx.symm h.symm⟩
    · exact ⟨some (i, true), Prod.ext hx.symm h.symm⟩
    · exact ⟨some (i, false), Prod.ext hx.symm h.symm⟩

private theorem exampleMassOne : ∑' x, exampleLaw x = 1 := by
  classical
  have eq : ∀ x, exampleLaw x = (Set.range exampleMove).indicator (fun _ => 1 / 5) x := by
    intro x
    simp only [Set.indicator_apply, exampleLaw, exampleLawSupport]
  simp_rw [eq]
  rw [← tsum_subtype]
  let e : Option (Fin 2 × Bool) ≃ Set.range exampleMove :=
    Equiv.ofInjective _ exampleMoveInjective
  rw [← e.tsum_eq]
  norm_num [ENNReal.tsum_const, ENat.card_eq_coe_fintype_card, Fintype.card_option,
    Fintype.card_prod]
  exact ENNReal.mul_inv_cancel (by norm_num) (by simp)

private theorem exampleParity (n : ℕ) :
    0 < (∑' y : exampleSubgroup, walkMass exampleLaw n (y : ExampleGroup)) ∧
    walkMass exampleLaw n 1 /
      (∑' y : exampleSubgroup, walkMass exampleLaw n (y : ExampleGroup)) =
      (if n % 2 = 0 then 1 else 0) :=
  exampleFixedTime exampleMassOne n

private theorem exampleInfiniteIndex : Infinite (ExampleGroup ⧸ exampleSubgroup) := by
  let projection := MonoidHom.snd (Multiplicative (ZMod 2)) (FreeGroup (Fin 2))
  let e := QuotientGroup.quotientKerEquivOfSurjective projection
    (fun y => ⟨(1, y), rfl⟩)
  have hinj : Function.Injective (fun n : ℕ => (FreeGroup.of (0 : Fin 2))^n) := by
    intro k l h
    have hh := congrArg (fun g : FreeGroup (Fin 2) => g.toWord.length) h
    simpa [FreeGroup.toWord_of_pow] using hh
  exact Infinite.of_injective _ (e.symm.injective.comp hinj)

private theorem walkMassPaths {G : Type*} [Group G] [DecidableEq G] (μ : G → ℝ≥0∞) :
    ∀ n y, walkMass μ n y = ∑' a : Fin n → G,
      if (List.ofFn a).prod = y then ∏ i, μ (a i) else 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro y
    simp [walkMass, identityMass, eq_comm]
  | succ n ih =>
    intro y
    let F (a : Fin (n+1) → G) : ℝ≥0∞ :=
      if (List.ofFn a).prod = y then ∏ i, μ (a i) else 0
    let e := Fin.consEquiv (fun _ : Fin (n+1) => G)
    change walkMass μ (n+1) y = ∑' a, F a
    rw [walkMass, convolution, ← e.tsum_eq F,
      ENNReal.tsum_prod (f := fun (x : G) (a : Fin n → G) => F (e (x, a)))]
    apply tsum_congr
    intro x
    rw [ih, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro a
    simp only [F, e, Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      List.prod_cons, Fin.prod_univ_succ]
    by_cases h : (List.ofFn a).prod = x⁻¹ * y
    · rw [if_pos h, if_pos (eq_inv_mul_iff_mul_eq.mp h)]
    · rw [if_neg h, if_neg (fun he => h (eq_inv_mul_iff_mul_eq.mpr he)), mul_zero]

private theorem exampleWalkLaw : IsWalkLaw exampleLaw := by
  classical
  have supp : Function.support exampleLaw = Set.range exampleMove := by
    ext x
    rw [exampleLawSupport]
    rw [Function.mem_support, exampleLaw]
    by_cases h : x.1 = Multiplicative.ofAdd (1 : ZMod 2) ∧
        (x.2 = 1 ∨ ∃ i : Fin 2, x.2 = FreeGroup.of i ∨ x.2 = (FreeGroup.of i)⁻¹)
    · rw [if_pos h, iff_true_intro h]
      norm_num
    · rw [if_neg h, iff_false_intro h]
      simp
  refine ⟨exampleMassOne, supp ▸ Set.finite_range _, ?_, ?_⟩
  · intro x
    have fEq (z : Multiplicative (ZMod 2)) : z⁻¹ = z := by
      change -(z.toAdd) = z.toAdd
      exact (by decide : ∀ r : ZMod 2, -r = r) z.toAdd
    simp only [exampleLaw, Prod.fst_inv, Prod.snd_inv, fEq, inv_eq_iff_eq_inv,
      inv_inv]
    simp [or_comm]
  · apply top_unique
    let K := Subgroup.closure (Function.support exampleLaw)
    have hs : shift ∈ K := Subgroup.subset_closure (by simp [Function.mem_support, shiftMass])
    have hg (i : Fin 2) : ((1, FreeGroup.of i) : ExampleGroup) ∈ K := by
      have hm : exampleMove (some (i, true)) ∈ K :=
        Subgroup.subset_closure (by rw [supp]; exact ⟨_, rfl⟩)
      simpa [exampleMove, shift] using K.mul_mem (K.inv_mem hs) hm
    have hK : ∀ y : FreeGroup (Fin 2), ((1, y) : ExampleGroup) ∈ K := by
      have hmon : K.comap (MonoidHom.inr _ _) = ⊤ := by
        apply top_unique
        rw [← FreeGroup.closure_range_of (Fin 2)]
        apply (Subgroup.closure_le _).2
        rintro _ ⟨i, rfl⟩
        exact hg i
      intro y
      change y ∈ K.comap (MonoidHom.inr _ _)
      rw [hmon]
      trivial
    intro x _
    have hx : x.1 = 1 ∨ x.1 = shift.1 :=
      (by decide : ∀ x : Multiplicative (ZMod 2),
        x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 2)) x.1
    rcases x with ⟨x, y⟩
    change (x, y) ∈ K
    change x = 1 ∨ x = shift.1 at hx
    rcases hx with hx | hx
    · exact hx ▸ hK y
    · simpa [hx, shift] using K.mul_mem hs (hK y)

private def avoids {G : Type*} [Group G] (H : Subgroup G) (n : ℕ) (l : List G) : Prop :=
  ∀ j : ℕ, 0 < j → j ≤ n → (l.take j).prod ∉ H

private noncomputable def survivingMass {G : Type*} [Group G]
    (H : Subgroup G) (μ : G → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ := by
  classical
  exact ∑' a : Fin n → G,
    if avoids H n (List.ofFn a) then ∏ i, μ (a i) else 0

private noncomputable def hittingMass {G : Type*} [Group G]
    (H : Subgroup G) (μ : G → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ := by
  classical
  exact ∑' a : Fin (n+1) → G,
    if (List.ofFn a).prod ∈ H ∧ avoids H n (List.ofFn a) then ∏ i, μ (a i) else 0

private theorem returnMassHits {G : Type*} [Group G]
    (H : Subgroup G) (μ : G → ℝ≥0∞) :
    returnMass H μ = ∑' n, hittingMass H μ n := by
  classical
  simp only [returnMass, firstReturn, hittingMass]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro n
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro a
  by_cases hn : (List.ofFn a).prod ∈ H
  · let y : H := ⟨(List.ofFn a).prod, hn⟩
    rw [tsum_eq_single y]
    · simp only [y, eq_self, true_and, hn, avoids, Nat.lt_succ_iff]
    · intro x hx
      have hn' : (List.ofFn a).prod ≠ (x : G) := by
        intro h
        exact hx (Subtype.ext h.symm)
      exact if_neg (not_and_of_not_left _ hn')
  · rw [if_neg (not_and_of_not_left _ hn)]
    apply ENNReal.tsum_eq_zero.mpr
    intro x
    have hne : (List.ofFn a).prod ≠ (x : G) := fun h => hn (h.symm ▸ x.property)
    exact if_neg (not_and_of_not_left _ hne)

private theorem avoids_append {G : Type*} [Group G] (H : Subgroup G)
    (l : List G) (x : G) :
    avoids H l.length (l ++ [x]) ↔ avoids H l.length l := by
  simp only [avoids]
  constructor <;> intro h j hj hj' <;>
    simpa [List.take_append_of_le_length hj'] using h j hj hj'

private theorem avoids_last {G : Type*} [Group G] (H : Subgroup G)
    (l : List G) (x : G) :
    avoids H (l.length+1) (l ++ [x]) ↔
      avoids H l.length l ∧ (l ++ [x]).prod ∉ H := by
  constructor
  · intro h
    refine ⟨(avoids_append H l x).mp (fun j hj hj' => h j hj (by omega)), ?_⟩
    have h' := h (l.length+1) (by omega) (by omega)
    rw [List.take_of_length_le (by simp)] at h'
    exact h'
  · rintro ⟨h, ht⟩ j hj hj'
    by_cases hj'' : j ≤ l.length
    · exact (avoids_append H l x).mpr h j hj hj''
    · have : j = l.length + 1 := by omega
      subst j
      rw [List.take_of_length_le (by simp)]
      exact ht

private theorem survivalRecurrence {G : Type*} [Group G]
    (H : Subgroup G) (μ : G → ℝ≥0∞) (hμ : ∑' x, μ x = 1) (n : ℕ) :
    survivingMass H μ (n+1) + hittingMass H μ n = survivingMass H μ n := by
  classical
  simp only [survivingMass, hittingMass, ← ENNReal.tsum_add]
  let F (a : Fin (n+1) → G) : ℝ≥0∞ :=
    (if avoids H (n+1) (List.ofFn a) then ∏ i, μ (a i) else 0) +
    (if (List.ofFn a).prod ∈ H ∧ avoids H n (List.ofFn a) then ∏ i, μ (a i) else 0)
  let e := Fin.snocEquiv (fun _ : Fin (n+1) => G)
  change (∑' a, F a) = _
  rw [← e.tsum_eq F, ENNReal.tsum_prod (f := fun (x : G) (a : Fin n → G) => F (e (x,a)))]
  have he (x : G) (a : Fin n → G) :
      F (e (x,a)) = μ x * (if avoids H n (List.ofFn a) then ∏ i, μ (a i) else 0) := by
    have hs : List.ofFn (Fin.snoc a x) = List.ofFn a ++ [x] := by
      rw [Fin.snoc_eq_append, List.ofFn_fin_append, List.ofFn_succ]
      simp
    change F (Fin.snoc a x) = _
    simp only [F, hs, Fin.prod_univ_castSucc,
      Fin.snoc_last, Fin.snoc_castSucc]
    have h₁ := avoids_append H (List.ofFn a) x
    have h₂ := avoids_last H (List.ofFn a) x
    simp only [List.length_ofFn] at h₁ h₂
    simp only [h₁, h₂]
    by_cases hh : (List.ofFn a).prod * x ∈ H <;>
      by_cases ha : avoids H n (List.ofFn a) <;>
        simp [hh, ha, mul_comm]
  simp_rw [he, ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right, hμ, one_mul]

private theorem returnMassLeOne {G : Type*} [Group G]
    (H : Subgroup G) (μ : G → ℝ≥0∞) (hμ : ∑' x, μ x = 1) :
    returnMass H μ ≤ 1 := by
  classical
  have aux (n : ℕ) : (∑ i ∈ Finset.range n, hittingMass H μ i) +
      survivingMass H μ n = 1 := by
    induction n with
    | zero => simp [survivingMass, avoids]
    | succ n ih =>
      rw [Finset.sum_range_succ, add_assoc, add_comm (hittingMass H μ n),
        survivalRecurrence H μ hμ n, ih]
  rw [returnMassHits, ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro n
  exact le_of_le_of_eq le_self_add (aux n)

private theorem exampleLawSum (f : ExampleGroup → ℝ≥0∞) :
    (∑' x, exampleLaw x * f x) = ∑ m : Option (Fin 2 × Bool), (1 / 5) * f (exampleMove m) := by
  classical
  have he (x : ExampleGroup) :
      exampleLaw x * f x = (Set.range exampleMove).indicator (fun x => (1/5) * f x) x := by
    simp only [Set.indicator_apply, exampleLaw, exampleLawSupport]
    split_ifs <;> simp
  simp_rw [he]
  rw [← tsum_subtype]
  let e := Equiv.ofInjective _ exampleMoveInjective
  change (∑' x : Set.range exampleMove, (1 / 5) * f x) = _
  rw [← e.tsum_eq (fun x : Set.range exampleMove => (1/5) * f x), tsum_fintype]
  rfl

private noncomputable def radial (k : ℕ) : ℝ≥0∞ := (1 / 2)^k

private theorem radialFeedback (y : ExampleGroup) :
    (∑ m : Option (Fin 2 × Bool), (1/5 : ℝ≥0∞) *
        radial ((exampleMove m)⁻¹ * y).2.toWord.length) ≤
      (9/10) * radial y.2.toWord.length := by
  classical
  have hNone : ((exampleMove none)⁻¹ * y).2.toWord = y.2.toWord := by
    simp [exampleMove]
  have hSome (m : Fin 2 × Bool) :
      ((exampleMove (some m))⁻¹ * y).2.toWord =
        List.casesOn y.2.toWord [(m.1, !m.2)] (fun hd tl =>
          if m = hd then tl else (m.1, !m.2) :: hd :: tl) := by
    have himv : ((exampleMove (some m)).2)⁻¹.toWord = [(m.1, !m.2)] := by
      rw [FreeGroup.toWord_inv, exampleMoveWord]
      cases m
      rfl
    change (((exampleMove (some m)).2)⁻¹ * y.2).toWord = _
    rw [FreeGroup.toWord_mul, himv]
    change FreeGroup.reduce ((m.1, !m.2) :: y.2.toWord) = _
    rw [FreeGroup.reduce.cons, FreeGroup.reduce_toWord]
    cases y.2.toWord with
    | nil => rfl
    | cons head tail =>
      have h : (m.1 = head.1 ∧ (!m.2) = (!head.2)) ↔ m = head := by
        simp [Prod.ext_iff]
      simp only [h]
  rw [Fintype.sum_option, hNone]
  simp_rw [hSome]
  cases h : y.2.toWord with
  | nil =>
    simp only [List.length_nil, List.length_cons, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    change (1/5 : ℝ≥0∞) * radial 0 + 4 • ((1/5 : ℝ≥0∞) * radial 1) ≤ (9/10) * radial 0
    have scalar : (1/5 : ℝ≥0) + 4 * ((1/5) * (1/2)) ≤ 9/10 := by
      exact_mod_cast (by norm_num : (1/5 : ℝ) + 4 * ((1/5) * (1/2)) ≤ 9/10)
    simpa [radial, nsmul_eq_mul, ENNReal.coe_div] using (ENNReal.coe_le_coe.mpr scalar)
  | cons hd tl =>
    simp only [List.length_cons]
    have hsplit : (∑ x : Fin 2 × Bool, (1/5 : ℝ≥0∞) *
        radial (if x = hd then tl else (x.1, !x.2) :: hd :: tl).length) =
        (1/5) * radial tl.length + 3 * ((1/5) * radial (tl.length+2)) := by
      have he (x : Fin 2 × Bool) : (1/5 : ℝ≥0∞) *
          radial (if x = hd then tl else (x.1, !x.2) :: hd :: tl).length =
          if x = hd then (1/5) * radial tl.length else (1/5) * radial (tl.length+2) := by
        split_ifs <;> simp
      simp_rw [he]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ hd)]
      have hh (x : Fin 2 × Bool) (hx : x ∈ (Finset.univ.erase hd : Finset (Fin 2 × Bool))) :
          (if x = hd then (1/5 : ℝ≥0∞) * radial tl.length else
            (1/5) * radial (tl.length+2)) = (1/5) * radial (tl.length+2) :=
        if_neg (Finset.ne_of_mem_erase hx)
      rw [Finset.sum_congr rfl hh]
      simp [Finset.card_erase_of_mem (Finset.mem_univ hd), nsmul_eq_mul]
    rw [hsplit]
    have scalar : (1/5 : ℝ≥0) * (1/2) + ((1/5) + 3*((1/5)*(1/2)^2)) = (9/10)*(1/2) := by
      norm_num
    have scalar' : (1/5 : ℝ≥0∞) * (1/2) + ((1/5) + 3*((1/5)*(1/2)^2)) = (9/10)*(1/2) := by
      simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_one,
        ENNReal.coe_ofNat, ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0),
        ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0),
        ENNReal.coe_div (by norm_num : (10 : ℝ≥0) ≠ 0)] using
        congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) scalar
    simp only [radial, pow_add, pow_one]
    let t := (1/2 : ℝ≥0∞)^tl.length
    calc
      (1/5) * (t * (1/2)) + ((1/5) * t + 3*((1/5)*(t*(1/2)^2))) =
          t * ((1/5) * (1/2) + ((1/5) + 3*((1/5)*(1/2)^2))) := by
        simp only [mul_add]
        ac_rfl
      _ = (9/10) * (t * (1/2)) := by rw [scalar']; ac_rfl
      _ ≤ (9/10) * ((1/2)^tl.length * (1/2)) := le_rfl

private theorem radialWalkBound :
    ∀ n (y : ExampleGroup), walkMass exampleLaw n y ≤
      (9/10 : ℝ≥0∞)^n * radial y.2.toWord.length := by
  classical
  intro n
  induction n with
  | zero => intro y; by_cases h : y = 1 <;> simp [walkMass, identityMass, h, radial, FreeGroup.toWord_one]
  | succ n ih =>
    intro y
    rw [walkMass, convolution, exampleLawSum, pow_succ]
    calc
      _ ≤ ∑ m : Option (Fin 2 × Bool), (1/5 : ℝ≥0∞) *
          ((9/10)^n * radial ((exampleMove m)⁻¹ * y).2.toWord.length) := by
        gcongr with m
        exact ih _
      _ = (9/10)^n * (∑ m : Option (Fin 2 × Bool), (1/5 : ℝ≥0∞) *
          radial ((exampleMove m)⁻¹ * y).2.toWord.length) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ac_rfl
      _ ≤ _ := by
        rw [mul_assoc]
        gcongr
        exact radialFeedback y

private theorem exampleTransient :
    (∑' n, walkMass exampleLaw n 1) ≠ ⊤ := by
  have hh (n : ℕ) : walkMass exampleLaw n 1 ≤ (9/10 : ℝ≥0∞)^n := by
    simpa [radial, FreeGroup.toWord_one] using radialWalkBound n 1
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hh)
  rw [ENNReal.tsum_geometric, ← one_div]
  apply ENNReal.div_ne_top ENNReal.one_ne_top
  apply ne_of_gt
  rw [tsub_pos_iff_lt]
  have h : (9/10 : ℝ≥0) < 1 := by
    exact_mod_cast (by norm_num : (9/10 : ℝ) < 1)
  simpa [ENNReal.coe_div] using (ENNReal.coe_lt_coe.mpr h)

private def flipInSubgroup : exampleSubgroup := ⟨shift, by
  simpa using inExampleSubgroup 1⟩

private theorem flipInSubgroup_ne_one : flipInSubgroup ≠ 1 := by
  intro h
  have h' := congrArg (fun x : exampleSubgroup => x.val.1.toAdd) h
  exact one_ne_zero h'

private theorem exampleSubgroup_cases (x : exampleSubgroup) : x = 1 ∨ x = flipInSubgroup := by
  have hx : x.val.1 = 1 ∨ x.val.1 = shift.1 :=
    (by decide : ∀ y : Multiplicative (ZMod 2), y = 1 ∨
      y = Multiplicative.ofAdd (1 : ZMod 2)) x.val.1
  have hy : x.val.2 = 1 := x.property
  rcases hx with hx | hx
  · exact Or.inl (Subtype.ext (Prod.ext hx hy))
  · exact Or.inr (Subtype.ext (Prod.ext hx hy))

private theorem exampleSubgroup_sum (f : exampleSubgroup → ℝ≥0∞) :
    (∑' x, f x) = f 1 + f flipInSubgroup := by
  classical
  rw [ENNReal.tsum_eq_add_tsum_ite 1, tsum_eq_single flipInSubgroup]
  · simp [flipInSubgroup_ne_one]
  · intro x hx
    rcases exampleSubgroup_cases x with h | h
    · simp [h]
    · exact (hx h).elim

private theorem exampleFirstReturnsPos :
    0 < firstReturn exampleSubgroup exampleLaw 1 ∧
    0 < firstReturn exampleSubgroup exampleLaw flipInSubgroup := by
  classical
  constructor
  · let x := exampleMove (some (0, true))
    have hx : x ∉ exampleSubgroup := by
      change FreeGroup.of (0 : Fin 2) ≠ 1
      intro h
      have e := congrArg FreeGroup.toWord h
      simp [FreeGroup.toWord_of, FreeGroup.toWord_one] at e
    unfold firstReturn
    refine lt_of_lt_of_le ?_ (ENNReal.le_tsum 1)
    refine lt_of_lt_of_le ?_ (ENNReal.le_tsum ![x, x⁻¹])
    have hprod : (List.ofFn ![x, x⁻¹]).prod = ((1 : exampleSubgroup) : ExampleGroup) := by
      simp [List.ofFn_succ]
    have havoid (j : ℕ) (hj : 0 < j) (hj' : j < 1 + 1) :
        ((List.ofFn ![x, x⁻¹]).take j).prod ∉ exampleSubgroup := by
      have : j = 1 := by omega
      subst j
      simpa [List.ofFn_succ] using hx
    rw [if_pos ⟨hprod, havoid⟩, Fin.prod_univ_two]
    change 0 < exampleLaw x * exampleLaw x⁻¹
    rw [exampleWalkLaw.2.2.1]
    have hμ : exampleLaw x = 1/5 := by
      have hp := (exampleLawSupport x).mp ⟨some (0, true), rfl⟩
      exact if_pos hp
    simp [hμ]
  · unfold firstReturn
    refine lt_of_lt_of_le ?_ (ENNReal.le_tsum 0)
    refine lt_of_lt_of_le ?_ (ENNReal.le_tsum ![shift])
    have ha (j : ℕ) (hj : 0 < j) (hj' : j < 0 + 1) :
        ((List.ofFn ![shift]).take j).prod ∉ exampleSubgroup := by omega
    have he : (List.ofFn ![shift]).prod = (flipInSubgroup : ExampleGroup) := by
      simp [List.ofFn_succ, flipInSubgroup]
    rw [if_pos ⟨he, ha⟩]
    simp [shiftMass]

private theorem conditionedMassOne {G : Type*} [Group G]
    (H : Subgroup G) (μ : G → ℝ≥0∞) (hμ : IsWalkLaw μ) :
    ∑' x : H, conditionedStep H μ x = 1 := by
  classical
  simp only [conditionedStep, div_eq_mul_inv, ENNReal.tsum_mul_right]
  change returnMass H μ * (returnMass H μ)⁻¹ = 1
  exact ENNReal.mul_inv_cancel (returnMassPos H μ hμ).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (returnMassLeOne H μ hμ.1))

private theorem exampleConditionedLimit :
    Tendsto (fun n : ℕ => walkMass (conditionedStep exampleSubgroup exampleLaw) n 1)
      atTop (𝓝 (1/2 : ℝ≥0∞)) := by
  classical
  let μ := conditionedStep exampleSubgroup exampleLaw
  have hμ : μ 1 + μ flipInSubgroup = 1 :=
    (exampleSubgroup_sum μ).symm.trans (conditionedMassOne _ _ exampleWalkLaw)
  have μfin (x : exampleSubgroup) : μ x ≠ ⊤ :=
    ENNReal.div_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((ENNReal.le_tsum x).trans (returnMassLeOne _ _ exampleMassOne)))
      (returnMassPos _ _ exampleWalkLaw).ne'
  have μpos : 0 < μ 1 ∧ 0 < μ flipInSubgroup := by
    have hfin := ne_top_of_le_ne_top ENNReal.one_ne_top (returnMassLeOne exampleSubgroup exampleLaw exampleMassOne)
    exact ⟨ENNReal.div_pos exampleFirstReturnsPos.1.ne' hfin,
      ENNReal.div_pos exampleFirstReturnsPos.2.ne' hfin⟩
  have hscore (n : ℕ) : walkMass μ n 1 + walkMass μ n flipInSubgroup = 1 := by
    rw [← exampleSubgroup_sum, walkMassTotal, conditionedMassOne _ _ exampleWalkLaw, one_pow]
  have wfin (n : ℕ) (x : exampleSubgroup) : walkMass μ n x ≠ ⊤ := by
    have h := ENNReal.le_tsum (f := walkMass μ n) x
    rw [exampleSubgroup_sum, hscore] at h
    exact ne_top_of_le_ne_top ENNReal.one_ne_top h
  let p := (μ 1).toReal
  have hr : p + (μ flipInSubgroup).toReal = 1 := by
    rw [← ENNReal.toReal_add (μfin 1) (μfin flipInSubgroup), hμ, ENNReal.toReal_one]
  have hpos : 0 < p := ENNReal.toReal_pos μpos.1.ne' (μfin 1)
  have hpos' : 0 < (μ flipInSubgroup).toReal :=
    ENNReal.toReal_pos μpos.2.ne' (μfin flipInSubgroup)
  have hlt : p < 1 := by linarith
  let a (n : ℕ) := (walkMass μ n 1).toReal
  have hinit : a 0 = 1 := by simp [a, walkMass, identityMass]
  have hflip : flipInSubgroup⁻¹ = flipInSubgroup := by
    apply Subtype.ext
    apply Prod.ext
    · exact (by decide : ∀ z : Multiplicative (ZMod 2), z⁻¹ = z) _
    · rfl
  have hstep (n : ℕ) : a (n+1) = p * a n + (1-p) * (1-a n) := by
    have hs : a n + (walkMass μ n flipInSubgroup).toReal = 1 := by
      rw [← ENNReal.toReal_add (wfin _ _) (wfin _ _), hscore, ENNReal.toReal_one]
    simp only [a, walkMass, convolution, exampleSubgroup_sum, inv_one, mul_one, hflip]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (μfin _) (wfin _ _))
      (ENNReal.mul_ne_top (μfin _) (wfin _ _)), ENNReal.toReal_mul, ENNReal.toReal_mul]
    change p * a n + (μ flipInSubgroup).toReal * (walkMass μ n flipInSubgroup).toReal = _
    rw [show (μ flipInSubgroup).toReal = 1-p by linarith,
      show (walkMass μ n flipInSubgroup).toReal = 1-a n by linarith]
  have hl := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (twoStateLimit p hpos hlt a hinit hstep)
  simpa [a, Function.comp_def, fun n => ENNReal.ofReal_toReal (wfin n 1), ENNReal.ofReal_div_of_pos,
    ENNReal.ofReal_ofNat, ENNReal.ofReal_one] using hl

private theorem exampleConditionedRecurrent :
    (∑' n, walkMass (conditionedStep exampleSubgroup exampleLaw) n 1) = ⊤ := by
  by_contra h
  have he := tendsto_nhds_unique exampleConditionedLimit
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top h)
  norm_num at he

private abbrev Excursion {G : Type*} [Group G] (H : Subgroup G) :=
  {l : List G // 0 < l.length ∧ l.prod ∈ H ∧ avoids H (l.length-1) l}

private def excursionEnd {G : Type*} [Group G] {H : Subgroup G}
    (e : Excursion H) : H := ⟨e.val.prod, e.property.2.1⟩

private def flatten {G : Type*} [Group G] {H : Subgroup G} (l : List (Excursion H)) : List G :=
  l.flatMap Subtype.val

private theorem flatten_product {G : Type*} [Group G] {H : Subgroup G} (l : List (Excursion H)) :
    (flatten l).prod = ↑((l.map excursionEnd).prod) := by
  induction l with
  | nil => rfl
  | cons e tail ih =>
    change (e.val ++ flatten tail).prod = ↑(excursionEnd e * (tail.map excursionEnd).prod)
    rw [List.prod_append, ih, Subgroup.coe_mul]
    rfl

private theorem excursion_shorter_impossible {G : Type*} [Group G] {H : Subgroup G}
    (e f : Excursion H) (a b : List G) (h : e.val ++ a = f.val ++ b) :
    ¬ e.val.length < f.val.length := by
  intro hlt
  have htake := congrArg (List.take e.val.length) h
  have he := List.take_append_of_le_length (l₁ := e.val) (l₂ := a) (i := e.val.length) le_rfl
  have hf := List.take_append_of_le_length (l₁ := f.val) (l₂ := b) (i := e.val.length) hlt.le
  rw [he, hf, List.take_length] at htake
  exact f.property.2.2 _ e.property.1 (by omega) (htake ▸ e.property.2.1)

private theorem flatten_injective {G : Type*} [Group G] {H : Subgroup G} :
    Function.Injective (@flatten G _ H) := by
  intro es fs
  induction es generalizing fs with
  | nil =>
    cases fs with
    | nil => intro _; rfl
    | cons f fs =>
      intro h
      have hlen := congrArg List.length h
      change 0 = (f.val ++ flatten fs).length at hlen
      simp only [List.length_append] at hlen
      have hpos := f.property.1
      omega
  | cons e es ih =>
    cases fs with
    | nil =>
      intro h
      have hlen := congrArg List.length h
      change (e.val ++ flatten es).length = 0 at hlen
      simp only [List.length_append] at hlen
      have hpos := e.property.1
      omega
    | cons f fs =>
      intro h
      change e.val ++ flatten es = f.val ++ flatten fs at h
      have hlen := le_antisymm
        (Nat.le_of_not_gt (excursion_shorter_impossible f e _ _ h.symm))
        (Nat.le_of_not_gt (excursion_shorter_impossible e f _ _ h))
      have heq := congrArg (List.take e.val.length) h
      rw [List.take_append_of_le_length le_rfl, List.take_length,
        List.take_append_of_le_length hlen.le, hlen, List.take_length] at heq
      have hef : e = f := Subtype.ext heq
      subst f
      have htail := List.append_cancel_left h
      exact congrArg (List.cons e) (ih htail)

private theorem flatten_exists {G : Type*} [Group G] {H : Subgroup G}
    (l : List G) (hl : l.prod ∈ H) :
    ∃ es : List (Excursion H), flatten es = l := by
  classical
  by_cases hlen : l.length = 0
  · exact ⟨[], (List.length_eq_zero_iff.mp hlen).symm⟩
  have hfind : ∃ k : ℕ, 0 < k ∧ k ≤ l.length ∧ (l.take k).prod ∈ H :=
    ⟨l.length, Nat.pos_of_ne_zero hlen, le_rfl, by simpa using hl⟩
  let k := Nat.find hfind
  have hk : 0 < k ∧ k ≤ l.length ∧ (l.take k).prod ∈ H := Nat.find_spec hfind
  have htake : (l.take k).length = k := by simp [Nat.min_eq_left hk.2.1]
  have hav : avoids H ((l.take k).length - 1) (l.take k) := by
    intro j hj hj'
    rw [htake] at hj'
    have hlt : j < k := by omega
    have hle : j ≤ l.length := hlt.le.trans hk.2.1
    rw [List.take_take, Nat.min_eq_left hlt.le]
    intro hh
    exact (not_lt_of_ge (Nat.find_min' hfind ⟨hj, hle, hh⟩)) hlt
  let e : Excursion H := ⟨l.take k, (by simpa only [htake] using hk.1), hk.2.2, hav⟩
  have hdrop : (l.drop k).prod ∈ H := by
    have hb : (l.take k).prod * (l.drop k).prod ∈ H := by
      rw [← List.prod_append, List.take_append_drop]
      exact hl
    simpa only [inv_mul_cancel_left] using H.mul_mem (H.inv_mem hk.2.2) hb
  have hdecrease : (l.drop k).length < l.length := by
    simp only [List.length_drop]
    omega
  obtain ⟨es, hes⟩ := flatten_exists (l.drop k) hdrop
  exact ⟨e :: es, by
    change l.take k ++ flatten es = l
    rw [hes, List.take_append_drop]⟩
termination_by l.length

private noncomputable def excursionEquiv {G : Type*} [Group G] (H : Subgroup G) :
    List (Excursion H) ≃ {l : List G // l.prod ∈ H} :=
  Equiv.ofBijective (fun es => ⟨flatten es, by
    rw [flatten_product]
    exact ((es.map excursionEnd).prod).property⟩)
    ⟨fun _ _ h => flatten_injective (congrArg Subtype.val h),
      fun l => by
        obtain ⟨es, he⟩ := flatten_exists l.val l.property
        exact ⟨es, Subtype.ext he⟩⟩

private noncomputable def wordWeight {A : Type*} (m : A → ℝ≥0∞) (l : List A) : ℝ≥0∞ :=
  (l.map m).prod

private theorem wordWeight_ofFn {A : Type*} {n : ℕ} (m : A → ℝ≥0∞) (a : Fin n → A) :
    wordWeight m (List.ofFn a) = ∏ i, m (a i) := by
  simp only [wordWeight, List.map_ofFn, List.prod_ofFn, Function.comp_apply]

private theorem tsumWords {A : Type*} (F : List A → ℝ≥0∞) :
    (∑' l : List A, F l) = ∑' n : ℕ, ∑' a : Fin n → A, F (List.ofFn a) := by
  rw [← List.equivSigmaTuple.symm.tsum_eq F]
  exact ENNReal.tsum_sigma (fun n a => F (List.ofFn a))

private theorem flatten_weight {G : Type*} [Group G] {H : Subgroup G}
    (μ : G → ℝ≥0∞) (es : List (Excursion H)) :
    wordWeight μ (flatten es) = wordWeight (fun e : Excursion H => wordWeight μ e.val) es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change wordWeight μ (e.val ++ flatten es) =
      wordWeight μ e.val * wordWeight (fun e : Excursion H => wordWeight μ e.val) es
    rw [← ih, wordWeight, List.map_append, List.prod_append]
    rfl

private noncomputable def pushStep {A G : Type*} (e : A → G) (m : A → ℝ≥0∞)
    (y : G) : ℝ≥0∞ := by
  classical
  exact ∑' a, if e a = y then m a else 0

private theorem firstReturn_pushStep {G : Type*} [Group G] (H : Subgroup G)
    (μ : G → ℝ≥0∞) (y : H) :
    firstReturn H μ y = pushStep (@excursionEnd G _ H) (fun e => wordWeight μ e.val) y := by
  classical
  let E : Set (List G) := {l | 0 < l.length ∧ l.prod ∈ H ∧ avoids H (l.length-1) l}
  let F (l : List G) : ℝ≥0∞ := if l.prod = (y : G) then wordWeight μ l else 0
  have hr : pushStep (@excursionEnd G _ H) (fun e => wordWeight μ e.val) y =
      ∑' l : E, F l := by
    unfold pushStep
    apply tsum_congr
    intro e
    simp only [F]
    by_cases h : excursionEnd e = y
    · have he : e.val.prod = (y : G) := congrArg Subtype.val h
      rw [if_pos h, if_pos he]
    · have he : e.val.prod ≠ (y : G) := fun he => h (Subtype.ext he)
      rw [if_neg h, if_neg he]
  let v (n : ℕ) : ℝ≥0∞ := ∑' a : Fin n → G, E.indicator F (List.ofFn a)
  have hzero : v 0 = 0 := by
    simp only [v, List.ofFn_zero, Set.indicator_apply, E, Set.mem_ofPred_eq,
      List.length_nil, Nat.lt_irrefl, false_and, if_false, tsum_zero]
  have htail : (∑' n, v n) = ∑' n, v (n+1) := by
    calc
      _ = v 0 + ∑' n, v (n+1) := tsum_eq_zero_add' (f := v) ENNReal.summable
      _ = _ := by rw [hzero, zero_add]
  have hreindex : pushStep (@excursionEnd G _ H) (fun e => wordWeight μ e.val) y =
      ∑' n, v n := by
    rw [hr, tsum_subtype, tsumWords]
  rw [hreindex, htail]
  unfold firstReturn
  apply tsum_congr
  intro n
  apply tsum_congr
  intro a
  simp only [F, Set.indicator_apply, E, Set.mem_ofPred_eq, List.length_ofFn,
    Nat.zero_lt_succ, true_and, Nat.add_sub_cancel, wordWeight_ofFn]
  have h : (∀ j : ℕ, 0 < j → j < n+1 → ((List.ofFn a).take j).prod ∉ H) ↔
      avoids H n (List.ofFn a) := by
    simp only [avoids, Nat.lt_succ_iff]
  rw [← h]
  by_cases he : (List.ofFn a).prod = (y : G)
  · simp only [he, true_and, y.property, if_true]
  · simp only [he, false_and, if_false, ite_self]

private theorem sumPushStep {A G : Type*} (e : A → G) (m : A → ℝ≥0∞)
    (f : G → ℝ≥0∞) :
    (∑' x, pushStep e m x * f x) = ∑' a, m a * f (e a) := by
  classical
  simp only [pushStep, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro a
  rw [tsum_eq_single (e a)]
  · simp
  · intro x hx
    simp [Ne.symm hx]

private theorem pushedWalkPaths {A G : Type*} [Group G] [DecidableEq G]
    (e : A → G) (m : A → ℝ≥0∞) :
    ∀ n y, walkMass (pushStep e m) n y = ∑' a : Fin n → A,
      if ((List.ofFn a).map e).prod = y then ∏ i, m (a i) else 0 := by
  classical
  intro n
  induction n with
  | zero => intro y; simp [walkMass, identityMass, eq_comm]
  | succ n ih =>
    intro y
    let F (a : Fin (n+1) → A) : ℝ≥0∞ :=
      if ((List.ofFn a).map e).prod = y then ∏ i, m (a i) else 0
    let t := Fin.consEquiv (fun _ : Fin (n+1) => A)
    change walkMass (pushStep e m) (n+1) y = ∑' a, F a
    rw [walkMass, convolution, sumPushStep, ← t.tsum_eq F,
      ENNReal.tsum_prod (f := fun (x : A) (a : Fin n → A) => F (t (x, a)))]
    apply tsum_congr
    intro x
    rw [ih, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro a
    simp only [F, t, Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      List.map_cons, List.prod_cons, Fin.prod_univ_succ]
    by_cases h : ((List.ofFn a).map e).prod = (e x)⁻¹ * y
    · rw [if_pos h, if_pos (eq_inv_mul_iff_mul_eq.mp h)]
    · rw [if_neg h, if_neg (fun he => h (eq_inv_mul_iff_mul_eq.mpr he)), mul_zero]

private theorem traceGreen {G : Type*} [Group G] (H : Subgroup G) (μ : G → ℝ≥0∞) (y : H) :
    (∑' n, walkMass μ n (y : G)) = ∑' n, walkMass (firstReturn H μ) n y := by
  classical
  let F (l : List G) : ℝ≥0∞ := if l.prod = (y : G) then wordWeight μ l else 0
  let P (es : List (Excursion H)) : ℝ≥0∞ :=
    if (es.map excursionEnd).prod = y then
      wordWeight (fun e : Excursion H => wordWeight μ e.val) es
    else 0
  have hμ : firstReturn H μ = pushStep (@excursionEnd G _ H) (fun e => wordWeight μ e.val) :=
    funext (firstReturn_pushStep H μ)
  have source : (∑' n, walkMass μ n (y : G)) = ∑' l : List G, F l := by
    rw [tsumWords]
    apply tsum_congr
    intro n
    simp only [F, wordWeight_ofFn, walkMassPaths]
  have target : (∑' n, walkMass (firstReturn H μ) n y) = ∑' es, P es := by
    rw [tsumWords]
    apply tsum_congr
    intro n
    simp only [P, wordWeight_ofFn, hμ, pushedWalkPaths]
  rw [source, target]
  let S : Set (List G) := {l | l.prod ∈ H}
  have ind : S.indicator F = F := by
    funext l
    by_cases he : l.prod = (y : G)
    · have hm : l ∈ S := by
        change l.prod ∈ H
        rw [he]
        exact y.property
      simp [Set.indicator_of_mem hm]
    · simp [Set.indicator_apply, F, he]
  rw [← ind, ← tsum_subtype]
  change (∑' l : {l : List G // l.prod ∈ H}, F l) = _
  rw [← (excursionEquiv H).tsum_eq (fun l : {l : List G // l.prod ∈ H} => F l)]
  apply tsum_congr
  intro es
  change F (flatten es) = P es
  dsimp [F, P]
  rw [flatten_product, flatten_weight]
  by_cases he : (es.map excursionEnd).prod = y
  · rw [if_pos he, if_pos (congrArg Subtype.val he)]
  · rw [if_neg he, if_neg (fun hh => he (Subtype.ext hh))]

end OMA.S_mo_234400

open OMA.S_mo_234400

theorem OMA.solution : type_of% @OMA.S_mo_234400.main := by
  constructor
  · intro G _ _ H μ hμ
    have hpos := returnMassPos H μ hμ
    have hle := returnMassLeOne H μ hμ.1
    refine ⟨hpos, hle, fun y => (traceGreen H μ y).trans ?_⟩
    exact tsum_congr (fun n => normalizedTracePower H μ hpos hle n y)
  · exact ⟨exampleWalkLaw, exampleInfiniteIndex, exampleTransient,
      exampleConditionedRecurrent, exampleConditionedLimit, exampleParity⟩
