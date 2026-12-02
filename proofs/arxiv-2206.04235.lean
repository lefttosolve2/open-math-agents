import OMAStatements.S_arxiv_2206_04235

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace OMA.S_arxiv_2206_04235

private abbrev Vertex := ℤ × ℤ
private abbrev Config := Vertex → Bool

private noncomputable abbrev coinLaw (p : unitInterval) : Measure Config :=
  Measure.infinitePi fun _ : Vertex => bernoulliMeasure true false p

private def pattern (u v : Finset Vertex) : Set Config :=
  {w | (∀ z ∈ u, w z = true) ∧ (∀ z ∈ v, w z = false)}

private theorem measurable_pattern (u v : Finset Vertex) : MeasurableSet (pattern u v) := by
  change MeasurableSet
    (((u : Set Vertex).pi (fun _ => ({true} : Set Bool))) ∩
      ((v : Set Vertex).pi (fun _ => ({false} : Set Bool))))
  apply MeasurableSet.inter
  · exact (measurableSet_pi u.finite_toSet.countable).2 (.inl fun _ _ => measurableSet_singleton _)
  · exact (measurableSet_pi v.finite_toSet.countable).2 (.inl fun _ _ => measurableSet_singleton _)

private theorem coin_true (p : unitInterval) :
    bernoulliMeasure true false p {true} = ENNReal.ofReal (p : ℝ) := by
  -- adapted from `sample_contains_probability` in Erdos184.erdos_184.variants.conlon_fox_sudakov.lean.
  rw [bernoulliMeasure_apply_of_mem_of_notMem p (by simp) (by simp) (by simp)]
  exact ENNReal.ofReal_coe_nnreal.symm

private theorem coin_false (p : unitInterval) :
    bernoulliMeasure true false p {false} = ENNReal.ofReal (1 - (p : ℝ)) := by
  rw [bernoulliMeasure_apply_of_notMem_of_mem p (by simp) (by simp) (by simp)]
  exact ENNReal.ofReal_coe_nnreal.symm

private theorem pattern_mass (p : unitInterval) (u v : Finset Vertex) (h : Disjoint u v) :
    coinLaw p (pattern u v) =
      ENNReal.ofReal (p : ℝ) ^ u.card * ENNReal.ofReal (1 - (p : ℝ)) ^ v.card := by
  let b (z : Vertex) : Set Bool := if z ∈ u then {true} else {false}
  have hv {z : Vertex} (hz : z ∈ v) : z ∉ u :=
    fun hu => Finset.disjoint_left.mp h hu hz
  have heq : pattern u v = ((u ∪ v : Finset Vertex) : Set Vertex).pi b := by
    ext w
    simp only [pattern, mem_ofPred_eq, mem_pi, Finset.mem_coe, Finset.mem_union]
    constructor
    · rintro ⟨hu, hv'⟩ z (hz | hz)
      · simpa [b, hz] using hu z hz
      · simpa [b, hv hz] using hv' z hz
    · intro hw
      exact ⟨fun z hz => by simpa [b, hz] using hw z (Or.inl hz),
        fun z hz => by simpa [b, hv hz] using hw z (Or.inr hz)⟩
  rw [heq, coinLaw, Measure.infinitePi_pi _ (fun z _ => by
    by_cases hz : z ∈ u <;> simp [b, hz]), Finset.prod_union h]
  congr 1
  · rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun z hz => by simpa only [b, if_pos hz] using coin_true p
  · rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun z hz => by simpa only [b, if_neg (hv hz)] using coin_false p

private def row (x t : ℤ) : ℤ ↪ Vertex where
  toFun y := (x + y, t + 1)
  inj' := by
    intro a b h
    have := congrArg Prod.fst h
    dsimp at this
    omega

private noncomputable def interior (x t : ℤ) (n : ℕ) : Finset Vertex :=
  (Finset.Icc (-(n : ℤ)) (n : ℤ)).map (row x t)

private theorem mem_interior (x t : ℤ) (n : ℕ) (z : Vertex) :
    z ∈ interior x t n ↔ ∃ y : ℤ, |y| < (n : ℤ) + 1 ∧ (x + y, t + 1) = z := by
  simp only [interior, Finset.mem_map, Finset.mem_Icc, abs_lt]
  change (∃ y : ℤ, (-(n : ℤ) ≤ y ∧ y ≤ (n : ℤ)) ∧ (x + y, t + 1) = z) ↔ _
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, by omega, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, by omega, rfl⟩

private theorem card_interior (x t : ℤ) (n : ℕ) :
    (interior x t n).card = 2 * n + 1 := by
  rw [interior, Finset.card_map, Int.card_Icc]
  omega

private def endpoints (x t : ℤ) (n : ℕ) : Finset Vertex :=
  {(x, t), (x + ((n : ℤ) + 1), t + 1), (x - ((n : ℤ) + 1), t + 1)}

private theorem card_endpoints (x t : ℤ) (n : ℕ) :
    (endpoints x t n).card = 3 := by
  have h : (x + ((n : ℤ) + 1), t + 1) ≠ (x - ((n : ℤ) + 1), t + 1) := by
    simp only [ne_eq, Prod.mk.injEq, and_true]
    omega
  have ht : t ≠ t + 1 := by omega
  simp [endpoints, Finset.card_insert_of_notMem, Prod.mk.injEq, ht, h]

private theorem disjoint_endpoints_interior (x t : ℤ) (n : ℕ) :
    Disjoint (endpoints x t n) (interior x t n) := by
  rw [Finset.disjoint_left]
  intro z hz hi
  obtain ⟨y, hy, rfl⟩ := (mem_interior x t n z).mp hi
  simp only [endpoints, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_true] at hz
  rw [abs_lt] at hy
  rcases hz with h | h | h <;> omega

private def openAndTie (x t : ℤ) (n : ℕ) : Set Config :=
  pattern (endpoints x t n) (interior x t n)

private theorem mem_openAndTie (w : Config) (x t : ℤ) (n : ℕ) :
    w ∈ openAndTie x t n ↔
      w (x, t) = true ∧
      w (x + ((n : ℤ) + 1), t + 1) = true ∧ w (x - ((n : ℤ) + 1), t + 1) = true ∧
      ∀ y : ℤ, |y| < (n : ℤ) + 1 → w (x + y, t + 1) = false := by
  simp only [openAndTie, pattern, mem_ofPred_eq, endpoints, Finset.forall_mem_insert,
    Finset.mem_singleton, forall_eq, mem_interior, forall_exists_index, and_imp]
  constructor
  · rintro ⟨⟨hc, hr, hl⟩, hi⟩
    exact ⟨hc, hr, hl, fun y hy => hi _ y hy rfl⟩
  · rintro ⟨hc, hr, hl, hi⟩
    exact ⟨⟨hc, hr, hl⟩, fun z y hy hz => hz ▸ hi y hy⟩


private theorem disjoint_openAndTie (x t : ℤ) : Pairwise (fun i j => Disjoint (openAndTie x t i) (openAndTie x t j)) := by
  have hlt (i j : ℕ) (hij : i < j) : Disjoint (openAndTie x t i) (openAndTie x t j) := by
    refine Set.disjoint_left.mpr fun w hi hj => ?_
    have hi' := (mem_openAndTie w x t i).mp hi
    have hj' := (mem_openAndTie w x t j).mp hj
    have h := hj'.2.2.2 ((i : ℤ) + 1) (by rw [abs_of_nonneg (by positivity)]; omega)
    rw [hi'.2.1] at h
    cases h
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt i j h
  · exact (hlt j i h).symm

private theorem mem_union_openAndTie (e : Env) (x t : ℤ) :
    e.1 ∈ ⋃ n : ℕ, openAndTie x t n ↔ e.1 (x, t) = true ∧ tie e x t := by
  simp only [mem_iUnion, mem_openAndTie, tie]
  constructor
  · rintro ⟨n, hc, hr, hl, hi⟩
    exact ⟨hc, n + 1, Nat.succ_pos n, by simpa using hr, by simpa using hl,
      fun y hy => hi y (by simpa using hy)⟩
  · rintro ⟨hc, d, hd, hr, hl, hi⟩
    cases d with
    | zero => omega
    | succ n => exact ⟨n, hc, by simpa using hr, by simpa using hl,
        fun y hy => hi y (by simpa using hy)⟩

private theorem tie_series (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    (∑' n : ℕ, ENNReal.ofReal p ^ 2 * ENNReal.ofReal (1 - p) ^ (2 * n + 1)) =
      ENNReal.ofReal (p * (1 - p) / (2 - p)) := by
  have hq : 0 ≤ 1 - p := by linarith
  have hq' : (1 - p)^2 < 1 :=
    pow_lt_one₀ hq (by linarith) (by decide)
  have hs : Summable (fun n : ℕ => ((1 - p)^2)^n) :=
    summable_geometric_of_lt_one (sq_nonneg _) hq'
  calc
    _ = ∑' n : ℕ, ENNReal.ofReal ((p^2 * (1 - p)) * ((1 - p)^2)^n) := by
      congr with n
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (sq_nonneg _),
        ENNReal.ofReal_pow hp.le, ENNReal.ofReal_pow (sq_nonneg _), ENNReal.ofReal_pow hq,
        pow_add, pow_mul, pow_one]
      ac_rfl
    _ = ENNReal.ofReal (p * (1 - p) / (2 - p)) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hs.mul_left _),
        tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg _) hq']
      congr 1
      have h1 : 1 - (1 - p)^2 ≠ 0 := ne_of_gt (sub_pos.mpr hq')
      have h2 : 2 - p ≠ 0 := by linarith
      field_simp
      ring

private theorem union_openAndTie_mass (p : unitInterval) (hp : (0 : ℝ) < p)
    (hp' : (p : ℝ) < 1) (x t : ℤ) :
    coinLaw p (⋃ n : ℕ, openAndTie x t n) =
      ENNReal.ofReal (p : ℝ) * ENNReal.ofReal (p * (1 - p) / (2 - p)) := by
  rw [measure_iUnion (disjoint_openAndTie x t) (fun n => measurable_pattern _ _)]
  simp_rw [openAndTie, pattern_mass p _ _ (disjoint_endpoints_interior x t _),
    card_endpoints, card_interior]
  rw [← tie_series (p : ℝ) hp hp', ← ENNReal.tsum_mul_left]
  congr with n
  rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one, mul_assoc]

private theorem probabilities : type_of% @main := by
  intro p ε hp hp' x t
  let C : Set Config := pattern {(x, t)} ∅
  let J : Set Config := ⋃ n : ℕ, openAndTie x t n
  let B : Set Env := {e | e.1 (x, t) = true}
  let T : Set Env := {e | tie e x t}
  let A : Set Env := {e | tie e x t ∧ theta e (x, t) = 0}
  let r : ℝ := p * (1 - p) / (2 - p)
  change cond (envLaw p ε) B T = ENNReal.ofReal r ∧
    cond (envLaw p ε) B A = ENNReal.ofReal (r * ε)

  have hC (w : Config) : w ∈ C ↔ w (x, t) = true := by
    simp [C, pattern]
  have hJ (e : Env) : e.1 ∈ J ↔ e.1 (x, t) = true ∧ tie e x t :=
    mem_union_openAndTie e x t
  have hθ (e : Env) : theta e (x, t) = 0 ↔ e.2.1 (x, t) = true := by
    cases hk : e.2.1 (x, t) <;> cases hs : e.2.2 (x, t) <;> norm_num [theta, hk, hs]

  have hB : B = C ×ˢ (univ ×ˢ univ) := by
    ext e
    simp [B, hC]
  have hBT : B ∩ T = J ×ˢ (univ ×ˢ univ) := by
    ext e
    simp [B, T, hJ]
  have hBA : B ∩ A = J ×ˢ (C ×ˢ univ) := by
    ext e
    simp only [B, A, mem_inter_iff, mem_ofPred_eq, mem_prod, hJ, hC, hθ, mem_univ, and_true]
    exact and_assoc.symm
  have hBm : MeasurableSet B := by
    rw [hB]
    exact (measurable_pattern _ _).prod (MeasurableSet.univ.prod MeasurableSet.univ)
  have hprod (S U : Set Config) :
      envLaw p ε (S ×ˢ (U ×ˢ univ)) = coinLaw p S * coinLaw ε U := by
    change ((coinLaw p).prod ((coinLaw ε).prod (coinLaw halfI))) (S ×ˢ (U ×ˢ univ)) = _
    rw [Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one]
  have hmassC (q : unitInterval) : coinLaw q C = ENNReal.ofReal (q : ℝ) := by
    simpa [C] using pattern_mass q {(x, t)} ∅ (by simp)
  have hmassJ : coinLaw p J = ENNReal.ofReal (p : ℝ) * ENNReal.ofReal r :=
    union_openAndTie_mass p hp hp' x t
  have hmassB : envLaw p ε B = ENNReal.ofReal (p : ℝ) := by
    rw [hB, hprod, measure_univ, mul_one, hmassC]
  have hcancel : (ENNReal.ofReal (p : ℝ))⁻¹ * ENNReal.ofReal (p : ℝ) = 1 :=
    ENNReal.inv_mul_cancel (by simpa using hp) ENNReal.ofReal_ne_top

  constructor
  · rw [cond_apply hBm, hmassB, hBT, hprod, measure_univ, mul_one, hmassJ,
      ← mul_assoc, hcancel, one_mul]
  · rw [cond_apply hBm, hmassB, hBA, hprod, hmassJ, hmassC, ← mul_assoc, ← mul_assoc,
      hcancel, one_mul, ← ENNReal.ofReal_mul' ε.property.1]

end OMA.S_arxiv_2206_04235

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_04235.main := by
  exact OMA.S_arxiv_2206_04235.probabilities
