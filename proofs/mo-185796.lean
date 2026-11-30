import OMAStatements.S_mo_185796

-- Problem: mo-185796 (statement written in this run, statements/mo-185796.lean)
-- Credit: @julianibarz

namespace MO185796

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators Classical

def joint {n : ℕ} (s : Finset (Fin n)) : Set (Fin n → Bool) :=
  {x | ∀ i ∈ s, x i = true}

def event {n : ℕ} (i : Fin n) : Set (Fin n → Bool) :=
  {x | x i = true}

noncomputable def base (n : ℕ) : ℝ :=
  ∏ _i : Fin n, (1 / 2 : ℝ)

noncomputable def sign (p : Prop) [Decidable p] : ℝ :=
  if p then -1 else 1

-- Each false coordinate in t contributes a factor of -1.
noncomputable def parity {n : ℕ} (t : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i, sign (i ∈ t ∧ x i = false)

noncomputable def factor {n : ℕ} (s t : Finset (Fin n)) (i : Fin n) (b : Bool) : ℝ :=
  if i ∈ s ∧ b = false then 0 else sign (i ∈ t ∧ b = false) * (1 / 2)

lemma prod_factor {n : ℕ} (s t : Finset (Fin n)) (x : Fin n → Bool) :
    (∏ i, factor s t i (x i)) = if x ∈ joint s then parity t x * base n else 0 := by
  classical
  by_cases hx : x ∈ joint s
  · rw [if_pos hx, parity, base, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    unfold factor
    split_ifs with h
    · exact Bool.noConfusion (h.2.symm.trans (hx i h.1))
    · rfl
  · rw [if_neg hx]
    change ¬ (∀ i ∈ s, x i = true) at hx
    push Not at hx
    obtain ⟨i, hi, hxi⟩ := hx
    have hb : x i = false := by cases h : x i <;> simp_all
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [factor, hi, hb])

lemma sum_factor {n : ℕ} (s t : Finset (Fin n)) (i : Fin n) :
    (∑ b : Bool, factor s t i b) = if i ∈ s then (1 / 2 : ℝ) else if i ∈ t then 0 else 1 := by
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
    norm_num [Fintype.univ_bool, factor, sign, hs, ht, Finset.sum_insert]

-- A free coordinate in t cancels its two contributions to the sum.
lemma moment {n : ℕ} (s t : Finset (Fin n)) :
    (∑ x ∈ Finset.univ.filter (· ∈ joint s), parity t x * base n) =
      if t ⊆ s then (1 / 2 : ℝ) ^ s.card else 0 := by
  have hprod : (∑ x : Fin n → Bool, ∏ i, factor s t i (x i)) =
      ∑ x : Fin n → Bool, if x ∈ joint s then parity t x * base n else 0 :=
    Finset.sum_congr rfl (fun x _ => prod_factor s t x)
  rw [Finset.sum_filter, ← hprod, ← Fintype.prod_sum (factor s t)]
  simp_rw [sum_factor]
  by_cases h : t ⊆ s
  · rw [if_pos h]
    calc
      _ = ∏ _i ∈ s, (1 / 2 : ℝ) := by
        symm
        refine Finset.prod_subset_one_on_sdiff (Finset.subset_univ s) ?_ ?_
        · intro i hi'
          have hi := (Finset.mem_sdiff.mp hi').2
          simp [hi, show i ∉ t from fun ht => hi (h ht)]
        · intro i hi
          simp [hi]
      _ = _ := Finset.prod_const _
  · rw [if_neg h]
    obtain ⟨i, hit, his⟩ := Finset.not_subset.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hit, his])

local instance {n : ℕ} : MeasurableSpace (Fin n → Bool) := ⊤

lemma measurable_cube {n : ℕ} (s : Set (Fin n → Bool)) : MeasurableSet s :=
  trivial

noncomputable def scale {n : ℕ} (b : Finset (Finset (Fin n))) : ℝ :=
  (b.card : ℝ) + 1

-- The constant term dominates the combined corrections from the forbidden sets.
noncomputable def atom {n : ℕ} (b : Finset (Finset (Fin n))) (x : Fin n → Bool) : ℝ :=
  (scale b * base n + ∑ t ∈ b, parity t x * base n) / scale b

lemma scale_pos {n : ℕ} (b : Finset (Finset (Fin n))) : 0 < scale b := by
  unfold scale
  positivity

lemma base_pos (n : ℕ) : 0 < base n := by
  unfold base
  exact Finset.prod_pos (fun _ _ => by norm_num)

lemma parity_lower {n : ℕ} (t : Finset (Fin n)) (x : Fin n → Bool) :
    -1 ≤ parity t x := by
  have h : |parity t x| = 1 := by
    rw [parity, Finset.abs_prod]
    apply Finset.prod_eq_one
    intro i _
    unfold sign
    split_ifs <;> norm_num
  exact (abs_le.mp h.le).1

lemma atom_nonneg {n : ℕ} (b : Finset (Finset (Fin n))) (x : Fin n → Bool) :
    0 ≤ atom b x := by
  have h : ∑ t ∈ b, (-1 : ℝ) * base n ≤ ∑ t ∈ b, parity t x * base n :=
    Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_right (parity_lower t x) (base_pos n).le)
  rw [Finset.sum_const, nsmul_eq_mul] at h
  apply div_nonneg _ (scale_pos b).le
  unfold scale
  nlinarith [(base_pos n).le]

noncomputable def cubeMeasure {n : ℕ} (b : Finset (Finset (Fin n))) : Measure (Fin n → Bool) :=
  ∑ x : Fin n → Bool, ENNReal.ofReal (atom b x) • Measure.dirac x

lemma cubeMeasure_apply {n : ℕ} (b : Finset (Finset (Fin n))) (u : Set (Fin n → Bool)) :
    cubeMeasure b u = ENNReal.ofReal (∑ x ∈ Finset.univ.filter (· ∈ u), atom b x) := by
  rw [cubeMeasure, Measure.finsetSum_apply, ENNReal.ofReal_sum_of_nonneg (fun x _ => atom_nonneg b x),
    Finset.sum_filter]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' x (measurable_cube u)]
  by_cases h : x ∈ u <;> simp [h]

lemma joint_value {n : ℕ} (b : Finset (Finset (Fin n))) (s : Finset (Fin n)) :
    cubeMeasure b (joint s) =
      ENNReal.ofReal ((scale b * (1 / 2 : ℝ) ^ s.card +
        ∑ t ∈ b, if t ⊆ s then (1 / 2 : ℝ) ^ s.card else 0) / scale b) := by
  rw [cubeMeasure_apply]
  congr 1
  simp only [atom, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ.filter (· ∈ joint s)) (t := b)]
  have hbase := moment s ∅
  simp only [Finset.empty_subset, if_true, parity, Finset.notMem_empty, false_and, sign,
    if_false, Finset.prod_const_one, one_mul] at hbase
  rw [hbase]
  simp_rw [moment]

lemma joint_product_iff {n : ℕ} (I : Set (Finset (Fin n)))
    (down : ∀ s ∈ I, ∀ t : Finset (Fin n), t ⊆ s → t ∈ I)
    (b : Finset (Finset (Fin n))) (hb : ∀ t, t ∈ b ↔ t ∉ I)
    (s : Finset (Fin n)) :
    cubeMeasure b (joint s) = ENNReal.ofReal ((1 / 2 : ℝ) ^ s.card) ↔ s ∈ I := by
  rw [joint_value]
  let q : ℝ := (1 / 2 : ℝ) ^ s.card
  change ENNReal.ofReal ((scale b * q + ∑ t ∈ b, if t ⊆ s then q else 0) / scale b) =
    ENNReal.ofReal q ↔ s ∈ I
  have hq : 0 < q := by dsimp [q]; positivity
  have hn (t : Finset (Fin n)) : 0 ≤ (if t ⊆ s then q else 0) := by
    split_ifs <;> positivity
  constructor
  · intro he
    by_contra hs
    have hsum : q ≤ ∑ t ∈ b, if t ⊆ s then q else 0 := by
      simpa only [Finset.Subset.rfl, if_true] using
        (Finset.single_le_sum (f := fun t => if t ⊆ s then q else 0)
          (fun t _ => hn t) ((hb s).2 hs))
    have hlt : q < (scale b * q + ∑ t ∈ b, if t ⊆ s then q else 0) / scale b := by
      rw [lt_div_iff₀ (scale_pos b)]
      linarith
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hq.le).2 hlt).ne he.symm
  · intro hs
    have hsum : (∑ t ∈ b, if t ⊆ s then q else 0) = 0 := by
      refine Finset.sum_eq_zero (fun t ht => if_neg ?_)
      exact fun h => (hb t).1 ht (down s hs t h)
    rw [hsum, add_zero, mul_comm, mul_div_cancel_right₀ _ (scale_pos b).ne']

lemma event_injective (n : ℕ) : Function.Injective (@event n) := by
  intro i j h
  by_contra hne
  let x : Fin n → Bool := fun k => decide (k = i)
  have hx : x ∈ event i := by simp [x, event]
  rw [h] at hx
  exact hne (show j = i from by simpa [x, event] using hx).symm

lemma event_value {n : ℕ} (I : Set (Finset (Fin n)))
    (down : ∀ s ∈ I, ∀ t : Finset (Fin n), t ⊆ s → t ∈ I)
    (small : ∀ s : Finset (Fin n), s.card ≤ 1 → s ∈ I)
    (b : Finset (Finset (Fin n))) (hb : ∀ t, t ∈ b ↔ t ∉ I) (i : Fin n) :
    cubeMeasure b (event i) = ENNReal.ofReal (1 / 2 : ℝ) := by
  have h := (joint_product_iff I down b hb {i}).2 (small {i} (by simp))
  have hset : joint {i} = event i := by ext x; simp [joint, event]
  simpa [hset] using h

lemma cube_prob {n : ℕ} (I : Set (Finset (Fin n)))
    (down : ∀ s ∈ I, ∀ t : Finset (Fin n), t ⊆ s → t ∈ I)
    (small : ∀ s : Finset (Fin n), s.card ≤ 1 → s ∈ I)
    (b : Finset (Finset (Fin n))) (hb : ∀ t, t ∈ b ↔ t ∉ I) :
    IsProbabilityMeasure (cubeMeasure b) := by
  constructor
  have h := (joint_product_iff I down b hb ∅).2 (small ∅ (by simp))
  have hset : joint (∅ : Finset (Fin n)) = Set.univ := by ext x; simp [joint]
  simpa [hset] using h

lemma joint_map {n : ℕ} {s : Finset (Fin n)} (u : Finset s) :
    (⋂ i ∈ u, event i.1) = joint (u.map (Function.Embedding.subtype (· ∈ s))) := by
  ext x
  simp only [Set.mem_iInter, event, Set.mem_ofPred_eq, joint, Finset.mem_map,
    Function.Embedding.subtype_apply]
  constructor
  · rintro h i ⟨j, hj, rfl⟩
    exact h j hj
  · intro h i hi
    exact h i.1 ⟨i, hi, rfl⟩

lemma subfamily_iff {n : ℕ} (I : Set (Finset (Fin n)))
    (down : ∀ s ∈ I, ∀ t : Finset (Fin n), t ⊆ s → t ∈ I)
    (small : ∀ s : Finset (Fin n), s.card ≤ 1 → s ∈ I)
    (b : Finset (Finset (Fin n))) (hb : ∀ t, t ∈ b ↔ t ∉ I) (s : Finset (Fin n)) :
    s ∈ I ↔ iIndepSet (fun i : s => event i.1) (cubeMeasure b) := by
  rw [iIndepSet_iff_meas_biInter (μ := cubeMeasure b)
    (fun i : s => measurable_cube (event i.1))]
  let emb : s ↪ Fin n := Function.Embedding.subtype (· ∈ s)
  have rule (u : Finset s) :
      (cubeMeasure b (⋂ i ∈ u, event i.1) = ∏ i ∈ u, cubeMeasure b (event i.1)) ↔
        u.map emb ∈ I := by
    simp only [event_value I down small b hb, Finset.prod_const,
      ← ENNReal.ofReal_pow (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    rw [joint_map, ← Finset.card_map (s := u) emb]
    exact joint_product_iff I down b hb _
  constructor
  · intro hs u
    apply (rule u).2
    apply down s hs
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact j.2
  · intro h
    have hu : (Finset.univ : Finset s).map emb = s := by
      ext i
      simp [emb, Finset.mem_map]
    simpa only [hu] using (rule Finset.univ).1 (h Finset.univ)

end MO185796

open MeasureTheory ProbabilityTheory MO185796 in
theorem OMA.solution : type_of% @OMA.S_mo_185796.main := by
  classical
  intro n I down small
  let b : Finset (Finset (Fin n)) := Finset.univ.filter (· ∉ I)
  have hb (t : Finset (Fin n)) : t ∈ b ↔ t ∉ I := by simp [b]
  refine ⟨Fin n → Bool, ⊤, cubeMeasure b, event, cube_prob I down small b hb,
    fun i => measurable_cube (event i), event_injective n, ?_, subfamily_iff I down small b hb⟩
  intro i
  rw [event_value I down small b hb]
  constructor
  · exact ENNReal.ofReal_pos.mpr (by norm_num)
  · rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
