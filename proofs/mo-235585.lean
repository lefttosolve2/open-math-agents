import OMAStatements.S_mo_235585
import Mathlib

namespace OMA.X_mo_235585

open OMA.S_mo_235585 MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal Classical

abbrev Quota (n : ℕ) := Fin n → ℕ
abbrev Batch (n : ℕ) := Finset (Fin n)

def bits {n : ℕ} (s : Batch n) (i : Fin n) : Bool := decide (i ∈ s)
def batch {n : ℕ} (b : Fin n → Bool) : Batch n := univ.filter fun i => b i = true

@[simp]
lemma mem_batch {n : ℕ} (b : Fin n → Bool) (i : Fin n) : i ∈ batch b ↔ b i = true := by
  simp [batch]

lemma batch_bits {n : ℕ} (s : Batch n) : batch (bits s) = s := by
  ext i
  simp [bits]

lemma bits_batch {n : ℕ} (b : Fin n → Bool) : bits (batch b) = b := by
  ext i
  cases h : b i <;> simp [bits, h]

def seen {n : ℕ} (s : Batch n) (i : Fin n) : ℕ := if i ∈ s then 1 else 0

lemma seen_injective {n : ℕ} : Function.Injective (seen (n := n)) := by
  intro s t h
  ext i
  have hi := congrFun h i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all [seen]

def remaining {n : ℕ} (m : Quota n) (s : Batch n) : Quota n := fun i => m i - seen s i

lemma remaining_le_iff {n : ℕ} (m x : Quota n) (s : Batch n) :
    remaining m s ≤ x ↔ m ≤ x + seen s := by
  simp only [Pi.le_def, remaining, Pi.add_apply, Nat.sub_le_iff_le_add]

def packets (n k : ℕ) : Finset (Batch n) := univ.powersetCard k

lemma packets_card (n k : ℕ) : (packets n k).card = n.choose k := by
  simp [packets]

noncomputable def avg {n : ℕ} (k : ℕ) (F : Batch n → ℝ) : ℝ :=
  (∑ s ∈ packets n k, F s) / (n.choose k : ℝ)

section Probabilities

variable {n : ℕ} {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]

def increment (B : ℕ → Ω → Fin n → Bool) (t : ℕ) (ω : Ω) : Quota n := seen (batch (B t ω))

def counts (B : ℕ → Ω → Fin n → Bool) (t : ℕ) (ω : Ω) : Quota n :=
  ∑ j ∈ range t, increment B j ω

lemma counts_apply (B : ℕ → Ω → Fin n → Bool) (t : ℕ) (ω : Ω) (i : Fin n) :
    counts B t ω i = ((range t).filter fun j => B j ω i = true).card := by
  simp [counts, Finset.sum_apply, increment, seen, Finset.sum_boole]

lemma counts_succ (B : ℕ → Ω → Fin n → Bool) (t : ℕ) (ω : Ω) :
    counts B (t + 1) ω = counts B t ω + increment B t ω := by
  simp [counts, sum_range_succ]

lemma counts_mono (B : ℕ → Ω → Fin n → Bool) (ω : Ω) : Monotone (fun t => counts B t ω) := by
  apply monotone_nat_of_le_succ
  intro t i
  rw [counts_succ]
  exact Nat.le_add_right _ _

lemma measurable_increment {B : ℕ → Ω → Fin n → Bool} (hB : ∀ t, Measurable (B t)) (t : ℕ) :
    Measurable (increment B t) :=
  (measurable_of_countable (seen ∘ batch)).comp (hB t)

lemma measurable_counts {B : ℕ → Ω → Fin n → Bool} (hB : ∀ t, Measurable (B t)) (t : ℕ) :
    Measurable (counts B t) := by
  exact Finset.measurable_fun_sum _ (fun j _ => measurable_increment hB j)

def missed (B : ℕ → Ω → Fin n → Bool) (t : ℕ) (m : Quota n) : Set Ω :=
  {ω | ¬ m ≤ counts B t ω}

lemma measurable_missed {B : ℕ → Ω → Fin n → Bool} (hB : ∀ t, Measurable (B t))
    (t : ℕ) (m : Quota n) : MeasurableSet (missed B t m) :=
  (MeasurableSet.of_discrete (s := {x : Quota n | ¬ m ≤ x})).preimage (measurable_counts hB t)

noncomputable def tailProb (B : ℕ → Ω → Fin n → Bool) (t : ℕ) (m : Quota n) : ℝ :=
  (ℙ : Measure Ω).real (missed B t m)

lemma tail_zero_time (B : ℕ → Ω → Fin n → Bool) (m : Quota n) :
    tailProb B 0 m = if m = 0 then 0 else 1 := by
  by_cases h : m = 0
  · subst m
    simp [tailProb, missed, counts]
  · have h₀ : ¬ m ≤ 0 := fun hm => h (le_antisymm hm (fun _ => Nat.zero_le _))
    simp [tailProb, missed, counts, h, h₀, measureReal_def]

lemma tail_zero_quota (B : ℕ → Ω → Fin n → Bool) (t : ℕ) :
    tailProb B t 0 = 0 := by
  simp [tailProb, missed, fun ω => show (0 : Quota n) ≤ counts B t ω from fun _ => Nat.zero_le _]

lemma increment_probability {k : ℕ} {B : ℕ → Ω → Fin n → Bool}
    (hB : IsUniformBatches n k B) (t : ℕ) (s : Batch n) :
    (ℙ : Measure Ω).real {ω | increment B t ω = seen s} =
      if s.card = k then ((n.choose k : ℝ))⁻¹ else 0 := by
  have he : {ω | increment B t ω = seen s} = {ω | B t ω = bits s} := by
    ext ω
    change seen (batch (B t ω)) = seen s ↔ B t ω = bits s
    constructor
    · intro h
      rw [← bits_batch (B t ω), seen_injective h]
    · rintro h
      rw [h, batch_bits]
  rw [measureReal_def, he, hB.2.2]
  have hcard : (univ.filter fun i => bits s i = true).card = s.card :=
    congrArg Finset.card (batch_bits s)
  rw [hcard]
  split_ifs <;> simp

lemma tail_transition {k : ℕ} {B : ℕ → Ω → Fin n → Bool}
    (hB : IsUniformBatches n k B) (t : ℕ) (m : Quota n) :
    tailProb B (t + 1) m = avg k fun s => tailProb B t (remaining m s) := by
  let events (s : Batch n) := missed B t (remaining m s) ∩ {ω | increment B t ω = seen s}
  have hsplit : missed B (t + 1) m = ⋃ s ∈ (univ : Finset (Batch n)), events s := by
    ext ω
    simp only [missed, mem_ofPred_eq, mem_iUnion, Finset.mem_univ,
      events, mem_inter_iff, remaining_le_iff, counts_succ]
    constructor
    · intro h
      exact ⟨batch (B t ω), trivial, h, rfl⟩
    · rintro ⟨s, _, hs, he⟩
      rwa [he]
  have hd : Set.PairwiseDisjoint ((univ : Finset (Batch n)) : Set _) events := by
    intro a _ b _ hab
    refine Set.disjoint_left.mpr fun ω ha hb => hab (seen_injective (ha.2.symm.trans hb.2))
  have hmeas (s : Batch n) : MeasurableSet (events s) :=
    (measurable_missed hB.1 t _).inter ((measurable_increment hB.1 t) (measurableSet_singleton _))
  have hi : iIndepFun (increment B) (ℙ : Measure Ω) :=
    hB.2.1.comp (fun _ => seen ∘ batch) (fun _ => measurable_of_countable _)
  have hsum : counts B t = ∑ j ∈ range t, increment B j := by
    funext ω
    simp only [counts, Finset.sum_apply]
  have hind : IndepFun (counts B t) (increment B t) (ℙ : Measure Ω) := by
    rw [hsum]
    exact hi.indepFun_finsetSum_of_notMem (measurable_increment hB.1) notMem_range_self
  have hp (s : Batch n) :
      (ℙ : Measure Ω).real (events s) = tailProb B t (remaining m s) *
        (if s.card = k then ((n.choose k : ℝ))⁻¹ else 0) := by
    have h := hind.measure_inter_preimage_eq_mul
      (s := {x : Quota n | ¬ remaining m s ≤ x}) (t := {seen s})
      (MeasurableSet.of_discrete) (measurableSet_singleton _)
    change ℙ (events s) = ℙ (missed B t (remaining m s)) * ℙ {ω | increment B t ω = seen s} at h
    rw [measureReal_def, h, ENNReal.toReal_mul]
    change tailProb B t (remaining m s) * (ℙ : Measure Ω).real {ω | increment B t ω = seen s} = _
    rw [increment_probability hB]
  rw [tailProb, hsplit, measureReal_biUnion_finset hd (fun s _ => hmeas s)]
  simp only [avg, div_eq_mul_inv, Finset.sum_mul, hp, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext s
  simp [packets]

end Probabilities


section Averaging

variable {n k : ℕ}

lemma avg_const (hk : k ≤ n) (c : ℝ) : avg (n := n) k (fun _ => c) = c := by
  simp [avg, packets_card, Nat.choose_ne_zero hk, mul_div_cancel_left₀]

lemma avg_mono {F G : Batch n → ℝ} (h : ∀ s ∈ packets n k, F s ≤ G s) :
    avg k F ≤ avg k G := div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

lemma avg_add (F G : Batch n → ℝ) :
    avg k (fun s => F s + G s) = avg k F + avg k G := by
  simp [avg, sum_add_distrib, add_div]

lemma avg_sub (F G : Batch n → ℝ) :
    avg k (fun s => F s - G s) = avg k F - avg k G := by
  simp [avg, sum_sub_distrib, sub_div]

lemma avg_mul_left (c : ℝ) (F : Batch n → ℝ) :
    avg k (fun s => c * F s) = c * avg k F := by
  simp [avg, ← mul_sum, mul_div_assoc]

lemma avg_sum {ι : Type*} (t : Finset ι) (F : ι → Batch n → ℝ) :
    avg k (fun s => ∑ i ∈ t, F i s) = ∑ i ∈ t, avg k (F i) := by
  simp [avg, Finset.sum_comm (s := packets n k) (t := t), Finset.sum_div]

noncomputable def coverage (k : ℕ) (D : Batch n) : ℝ :=
  avg k (fun s => if D ⊆ s then 1 else 0)

lemma coverage_eq (D : Batch n) : coverage k D =
    (((packets n k).filter fun s => D ⊆ s).card : ℝ) / (n.choose k : ℝ) := by
  simp [coverage, avg, Finset.sum_boole]

lemma coverage_formula (hkn : k ≤ n) (hk : 0 < k) (D : Batch n) (hD : D.Nonempty) :
    coverage k D / k = ((k - 1).choose (D.card - 1) : ℝ) / (D.card * n.choose D.card : ℝ) := by
  have hdn : D.card ≤ n := by simpa using (D.card_le_univ)
  have hd : 0 < D.card := card_pos.2 hD
  by_cases hdk : D.card ≤ k
  · rw [coverage_eq, packets, card_filter_powersetCard_subset D univ k (subset_univ _) hdk, card_univ,
      Fintype.card_fin]
    have h₁ : (n.choose k : ℝ) * (k.choose D.card : ℝ) =
        (n.choose D.card : ℝ) * ((n - D.card).choose (k - D.card) : ℝ) := by
      exact_mod_cast Nat.choose_mul hdk (n := n)
    have h₂ : (k.choose D.card : ℝ) * D.card =
        (k : ℝ) * ((k - 1).choose (D.card - 1) : ℝ) := by
      exact_mod_cast (by simpa using Nat.choose_mul (show 1 ≤ D.card by omega) (n := k))
    have hnk : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hkn
    have hnd : (n.choose D.card : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hdn
    have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have hdr : (D.card : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    calc
      _ = ((k.choose D.card : ℝ) / (n.choose D.card : ℝ)) / k := by
        field_simp
        linear_combination -h₁
      _ = _ := by
        field_simp
        linear_combination h₂
  · have he : (packets n k).filter (fun s => D ⊆ s) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain ⟨hs, hd⟩ := mem_filter.mp hs
      exact hdk ((Finset.card_le_card hd).trans_eq (mem_powersetCard.mp hs).2)
    have hz : (k - 1).choose (D.card - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [coverage_eq, he, hz]

lemma coverage_mono {k' : ℕ} (hk : 0 < k) (hkk' : k ≤ k') (hk'n : k' ≤ n)
    (D : Batch n) (hD : D.Nonempty) :
    coverage k D / k ≤ coverage k' D / k' := by
  rw [coverage_formula (hkk'.trans hk'n) hk D hD, coverage_formula hk'n (hk.trans_le hkk') D hD]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.choose_le_choose _ (Nat.sub_le_sub_right hkk' _)

lemma coverage_single (hk : 0 < k) (hkn : k ≤ n) (i : Fin n) :
    coverage k {i} = (k : ℝ) / n := by
  have he := coverage_formula hkn hk {i} (singleton_nonempty i)
  simp [Finset.card_singleton, Nat.choose_one_right] at he
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hk.trans_le hkn
  field_simp at he ⊢
  linarith

noncomputable def mass (m : Quota n) : ℝ := ∑ i, (m i : ℝ)

lemma mass_nonneg (m : Quota n) : 0 ≤ mass m := sum_nonneg fun _ _ => by positivity

lemma mass_drop (m : Quota n) (s : Batch n) :
    mass (remaining m s) = mass m - ∑ i ∈ univ.filter (fun i => 0 < m i),
      if ({i} : Batch n) ⊆ s then (1 : ℝ) else 0 := by
  rw [sum_filter, mass, mass, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hm : 0 < m i
  · by_cases hs : i ∈ s
    · simp [remaining, seen, hm, hs, Nat.cast_sub (show 1 ≤ m i by omega)]
    · simp [remaining, seen, hm, hs]
  · have hi : m i = 0 := by omega
    simp [remaining, hi]

lemma avg_mass (hk : 0 < k) (hkn : k ≤ n) (m : Quota n) :
    avg k (fun s => mass (remaining m s)) =
      mass m - ((univ.filter (fun i => 0 < m i)).card : ℝ) * (k / (n : ℝ)) := by
  simp only [mass_drop, avg_sub, avg_const hkn, avg_sum]
  change mass m - ∑ i ∈ univ.filter (fun i => 0 < m i), coverage k {i} = _
  simp [coverage_single hk hkn]

lemma mass_barrier (hk : 0 < k) (hkn : k ≤ n) (m : Quota n) :
    (if m = 0 then 0 else 1) + avg k (fun s => ((n : ℝ) / k) * mass (remaining m s)) ≤
      ((n : ℝ) / k) * mass m := by
  rw [avg_mul_left, avg_mass hk hkn]
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hk.trans_le hkn
  have he : (n : ℝ) / k * (k / n) = 1 := by field_simp
  have hr : (n : ℝ) / k * (((univ.filter (fun i => 0 < m i)).card : ℝ) * (k / n)) =
      ((univ.filter (fun i => 0 < m i)).card : ℝ) := by
    rw [mul_left_comm, he, mul_one]
  rw [mul_sub, hr]
  by_cases hm : m = 0
  · simp [hm, mass]
  · have h : (univ.filter (fun i => 0 < m i)).Nonempty := by
      by_contra! hn
      apply hm
      funext i
      have hi : i ∉ univ.filter (fun j => 0 < m j) := by rw [hn]; exact Finset.notMem_empty _
      simpa using hi
    have hpos : (1 : ℝ) ≤ ((univ.filter (fun i => 0 < m i)).card : ℝ) := by exact_mod_cast card_pos.2 h
    simp only [hm, if_false]
    linarith

end Averaging

section Costs

variable {n k k' : ℕ} {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
variable {B : ℕ → Ω → Fin n → Bool}

noncomputable def partialCost (B : ℕ → Ω → Fin n → Bool) (t : ℕ) (m : Quota n) : ℝ :=
  ∑ j ∈ range t, tailProb B j m

noncomputable def cost (B : ℕ → Ω → Fin n → Bool) (m : Quota n) : ℝ :=
  ∑' j, tailProb B j m

lemma partial_transition (hB : IsUniformBatches n k B) (t : ℕ) (m : Quota n) :
    partialCost B (t + 1) m = (if m = 0 then 0 else 1) +
      avg k (fun s => partialCost B t (remaining m s)) := by
  simp only [partialCost, sum_range_succ', tail_zero_time, tail_transition hB, avg_sum]
  exact add_comm _ _

lemma partial_le_mass (hk : 0 < k) (hkn : k ≤ n) (hB : IsUniformBatches n k B)
    (t : ℕ) (m : Quota n) : partialCost B t m ≤ ((n : ℝ) / k) * mass m := by
  induction t generalizing m with
  | zero => simpa [partialCost] using mul_nonneg (by positivity : 0 ≤ (n : ℝ) / k) (mass_nonneg m)
  | succ t ih =>
    rw [partial_transition hB]
    exact (add_le_add_right (avg_mono fun s _ => ih (remaining m s)) _).trans (mass_barrier hk hkn m)

lemma cost_summable (hk : 0 < k) (hkn : k ≤ n) (hB : IsUniformBatches n k B) (m : Quota n) :
    Summable (fun j => tailProb B j m) :=
  summable_of_sum_range_le (fun _ => measureReal_nonneg) (fun t => partial_le_mass hk hkn hB t m)

lemma partial_tendsto (hk : 0 < k) (hkn : k ≤ n) (hB : IsUniformBatches n k B) (m : Quota n) :
    Tendsto (fun t => partialCost B t m) atTop (𝓝 (cost B m)) :=
  (cost_summable hk hkn hB m).hasSum.tendsto_sum_nat

lemma avg_tendsto {F : ℕ → Batch n → ℝ} {G : Batch n → ℝ}
    (h : ∀ s ∈ packets n k, Tendsto (F · s) atTop (𝓝 (G s))) :
    Tendsto (fun t => avg k (F t)) atTop (𝓝 (avg k G)) :=
  (tendsto_finsetSum _ h).div_const _

lemma cost_transition (hk : 0 < k) (hkn : k ≤ n) (hB : IsUniformBatches n k B) (m : Quota n) :
    cost B m = (if m = 0 then 0 else 1) + avg k (fun s => cost B (remaining m s)) := by
  apply tendsto_nhds_unique ((partial_tendsto hk hkn hB m).comp (tendsto_add_atTop_nat 1))
  have ha := avg_tendsto (k := k) (fun s _ => partial_tendsto hk hkn hB (remaining m s))
  exact (tendsto_const_nhds.add ha).congr (fun t => (partial_transition hB t m).symm)

noncomputable def missValue (m x : Quota n) : ℝ := if m ≤ x then 0 else 1

lemma missValue_remaining (m x : Quota n) (s : Batch n)
    (h : ∀ i, m i ≤ x i + 1) :
    missValue (remaining m s) x = 1 - (if (univ.filter (fun i => x i < m i)) ⊆ s then 1 else 0) := by
  have he : remaining m s ≤ x ↔ (univ.filter (fun i => x i < m i)) ⊆ s := by
    rw [remaining_le_iff]
    constructor
    · intro hle i hi
      have hi' := (mem_filter.mp hi).2
      have hl := hle i
      by_contra hnot
      simp [seen, hnot] at hl
      omega
    · intro hsub i
      by_cases hi : x i < m i
      · have hs : i ∈ s := hsub (mem_filter.mpr ⟨mem_univ _, hi⟩)
        simpa [seen, hs] using h i
      · exact (le_of_not_gt hi).trans (Nat.le_add_right _ _)
  rw [missValue, he]
  split_ifs <;> norm_num

noncomputable def gain (k : ℕ) (m x : Quota n) : ℝ :=
  (missValue m x - avg k (fun s => missValue (remaining m s) x)) / k

lemma gain_mono (hk : 0 < k) (hkk' : k ≤ k') (hk'n : k' ≤ n) (m x : Quota n) :
    gain k m x ≤ gain k' m x := by
  have hkn := hkk'.trans hk'n
  by_cases hmx : m ≤ x
  · have hg (s : Batch n) : remaining m s ≤ x :=
      (remaining_le_iff m x s).mpr (fun i => (hmx i).trans (Nat.le_add_right _ _))
    simp only [gain, missValue, hmx, hg, if_true, avg_const hkn, avg_const hk'n, sub_self, zero_div, le_refl]
  · by_cases h : ∀ i, m i ≤ x i + 1
    · have hd : (univ.filter (fun i => x i < m i)).Nonempty := by
        by_contra! hn
        apply hmx
        intro i
        apply le_of_not_gt
        intro hi
        have hmem : i ∈ univ.filter (fun j => x j < m j) := mem_filter.mpr ⟨mem_univ _, hi⟩
        rw [hn] at hmem
        exact Finset.notMem_empty _ hmem
      have hm : missValue m x = 1 := if_neg hmx
      simp only [gain, hm, missValue_remaining m x _ h, avg_sub,
        avg_const hkn, avg_const hk'n, sub_sub_cancel]
      exact coverage_mono hk hkk' hk'n _ hd
    · push Not at h
      obtain ⟨i, hi⟩ := h
      have hmiss (s : Batch n) : ¬ remaining m s ≤ x := by
        rw [remaining_le_iff m x s]
        intro hc
        have he : seen s i ≤ 1 := by unfold seen; split_ifs <;> omega
        have hh := hc i
        change m i ≤ x i + seen s i at hh
        omega
      simp only [gain, missValue, hmx, hmiss, if_false, avg_const hkn, avg_const hk'n,
        sub_self, zero_div, le_refl]

lemma integral_miss (hB : ∀ t, Measurable (B t)) (t : ℕ) (m : Quota n) :
    (∫ ω, missValue m (counts B t ω)) = tailProb B t m := by
  have he : (fun ω => missValue m (counts B t ω)) = (missed B t m).indicator (fun _ => (1 : ℝ)) := by
    funext ω
    by_cases h : m ≤ counts B t ω <;> simp [missValue, missed, h, Set.indicator]
  rw [he, integral_indicator_const _ (measurable_missed hB t m), tailProb, smul_eq_mul, mul_one]

lemma integrable_miss (hB : ∀ t, Measurable (B t)) (t : ℕ) (m : Quota n) :
    Integrable (fun ω => missValue m (counts B t ω)) := by
  have he : (fun ω => missValue m (counts B t ω)) = (missed B t m).indicator (fun _ => (1 : ℝ)) := by
    funext ω
    by_cases h : m ≤ counts B t ω <;> simp [missValue, missed, h, Set.indicator]
  rw [he]
  exact (integrable_const _).indicator (measurable_missed hB t m)

lemma integral_gain (hB : ∀ t, Measurable (B t)) (t : ℕ) (m : Quota n) (k : ℕ) :
    (∫ ω, gain k m (counts B t ω)) =
      (tailProb B t m - avg k (fun s => tailProb B t (remaining m s))) / k := by
  simp only [gain, integral_div]
  rw [integral_sub (integrable_miss hB t m) _]
  · rw [integral_miss hB t m]
    congr 1
    simp only [avg, integral_div]
    rw [integral_finsetSum _ (fun s _ => integrable_miss hB t (remaining m s))]
    simp only [integral_miss hB]
  · exact (integrable_finsetSum _ (fun s _ => integrable_miss hB t (remaining m s))).div_const _

lemma integrable_gain (hB : ∀ t, Measurable (B t)) (t : ℕ) (m : Quota n) (k : ℕ) :
    Integrable (fun ω => gain k m (counts B t ω)) := by
  exact ((integrable_miss hB t m).sub
    ((integrable_finsetSum _ (fun s _ => integrable_miss hB t (remaining m s))).div_const
      (n.choose k : ℝ))).div_const _

noncomputable def drift (k : ℕ) (F : Quota n → ℝ) (m : Quota n) : ℝ :=
  (F m - avg k (fun s => F (remaining m s))) / k

lemma drift_partial (hk : 0 < k) (hkk' : k ≤ k') (hk'n : k' ≤ n) (hB : ∀ t, Measurable (B t))
    (t : ℕ) (m : Quota n) :
    drift k (partialCost B t) m ≤ drift k' (partialCost B t) m := by
  simp only [drift, partialCost, avg_sum, ← sum_sub_distrib, Finset.sum_div, ← integral_gain hB]
  exact sum_le_sum fun _ _ => integral_mono (integrable_gain hB _ m k) (integrable_gain hB _ m k')
    (fun ω => gain_mono hk hkk' hk'n m (counts B _ ω))

lemma drift_cost (hk : 0 < k) (hkk' : k ≤ k') (hk'n : k' ≤ n) (hB : IsUniformBatches n k B)
    (m : Quota n) :
    drift k (cost B) m ≤ drift k' (cost B) m := by
  have ht (l : ℕ) :
      Tendsto (fun t => drift l (partialCost B t) m) atTop (𝓝 (drift l (cost B) m)) :=
    ((partial_tendsto hk (hkk'.trans hk'n) hB m).sub
      (avg_tendsto fun s _ => partial_tendsto hk (hkk'.trans hk'n) hB (remaining m s))).div_const _
  exact le_of_tendsto_of_tendsto' (ht k) (ht k') (fun t => drift_partial hk hkk' hk'n hB.1 t m)

end Costs

section Comparison

variable {n k k' : ℕ} {Ω Ω' : Type} [MeasureSpace Ω] [MeasureSpace Ω']
  [IsProbabilityMeasure (ℙ : Measure Ω)] [IsProbabilityMeasure (ℙ : Measure Ω')]
variable {B : ℕ → Ω → Fin n → Bool} {B' : ℕ → Ω' → Fin n → Bool}

lemma cost_comparison (hk : 0 < k) (hkk' : k ≤ k') (hk'n : k' ≤ n)
    (hB : IsUniformBatches n k B) (hB' : IsUniformBatches n k' B') (m : Quota n) :
    (k' : ℝ) * cost B' m ≤ (k : ℝ) * cost B m := by
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
  have hk'r : 0 < (k' : ℝ) := by exact_mod_cast hk.trans_le hkk'
  have hd (m : Quota n) :
      (k' : ℝ) * (if m = 0 then 0 else 1) + avg k' (fun s => (k : ℝ) * cost B (remaining m s)) ≤
        (k : ℝ) * cost B m := by
    have h := drift_cost hk hkk' hk'n hB m
    unfold drift at h
    have he := cost_transition hk (hkk'.trans hk'n) hB m
    have hl : cost B m - avg k (fun s => cost B (remaining m s)) = if m = 0 then 0 else 1 := by
      linarith
    rw [hl, div_le_div_iff₀ hkr hk'r] at h
    rw [avg_mul_left]
    linarith
  have hp (t : ℕ) (m : Quota n) :
      (k' : ℝ) * partialCost B' t m ≤ (k : ℝ) * cost B m := by
    induction t generalizing m with
    | zero =>
      rw [partialCost, Finset.range_zero, Finset.sum_empty, mul_zero]
      exact mul_nonneg hkr.le (tsum_nonneg (fun j => show 0 ≤ tailProb B j m from measureReal_nonneg))
    | succ t ih =>
      rw [partial_transition hB', mul_add, ← avg_mul_left]
      exact (add_le_add_right (avg_mono (fun s _ => ih (remaining m s))) _).trans (hd m)
  exact le_of_tendsto_of_tendsto' ((partial_tendsto (hk.trans_le hkk') hk'n hB' m).const_mul _)
    tendsto_const_nhds (fun t => hp t m)

end Comparison

section Expectation

variable {n k : ℕ} {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
variable {B : ℕ → Ω → Fin n → Bool}

lemma lt_needed_iff (m : Quota n) (ω : Ω) (t : ℕ) :
    (t : ℕ∞) < batchesNeeded m B ω ↔ ω ∈ missed B t m := by
  change (t : ℕ∞) < ⨅ (j : ℕ) (_ : ∀ i, m i ≤ ((range j).filter
    fun s => B s ω i = true).card), (j : ℕ∞) ↔ ¬ m ≤ counts B t ω
  simp_rw [← counts_apply]
  constructor
  · intro h hdone
    exact h.not_ge (iInf_le_of_le t (iInf_le_of_le hdone le_rfl))
  · intro h
    have hstep : ((t + 1 : ℕ) : ℕ∞) ≤ ⨅ (j : ℕ) (_ : ∀ i, m i ≤ counts B j ω i), (j : ℕ∞) := by
      refine le_iInf fun j => le_iInf fun hj => ?_
      have hlt : t < j := lt_of_not_ge (fun hle => h (le_trans hj (counts_mono B ω hle)))
      exact_mod_cast hlt
    exact (show (t : ℕ∞) < ((t + 1 : ℕ) : ℕ∞) by exact_mod_cast Nat.lt_succ_self t).trans_le hstep

lemma enat_as_tails (v : ℕ∞) :
    (v : ℝ≥0∞) = ∑' t : ℕ, if (t : ℕ∞) < v then 1 else 0 := by
  cases v using ENat.recTopCoe with
  | top =>
    simp [ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) one_ne_zero]
  | coe j =>
    rw [tsum_eq_sum (s := range j)]
    · calc
        _ = ∑ _t ∈ range j, (1 : ℝ≥0∞) := by simp
        _ = _ := by
          symm
          apply Finset.sum_congr rfl
          intro t ht
          exact if_pos (by exact_mod_cast Finset.mem_range.mp ht)
    · intro t ht
      simp [Finset.mem_range] at ht
      simp [ht.not_gt]

lemma lintegral_cost (hk : 0 < k) (hkn : k ≤ n) (hB : IsUniformBatches n k B) (m : Quota n) :
    (∫⁻ ω, ((batchesNeeded m B ω : ℕ∞) : ℝ≥0∞)) = ENNReal.ofReal (cost B m) := by
  have hf (t : ℕ) : Measurable ((missed B t m).indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator (measurable_missed hB.1 t m)
  have he (ω : Ω) : ((batchesNeeded m B ω : ℕ∞) : ℝ≥0∞) =
      ∑' t, (missed B t m).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    rw [enat_as_tails]
    simp only [lt_needed_iff, Set.indicator]
  simp_rw [he]
  rw [lintegral_tsum (fun t => (hf t).aemeasurable)]
  simp_rw [show ∀ t, (∫⁻ x, (missed B t m).indicator (fun _ => (1 : ℝ≥0∞)) x) = ℙ (missed B t m) from
    fun t => lintegral_indicator_one (measurable_missed hB.1 t m)]
  rw [cost, ENNReal.ofReal_tsum_of_nonneg (fun t => show 0 ≤ tailProb B t m from measureReal_nonneg) (cost_summable hk hkn hB m)]
  simp only [tailProb, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

end Expectation

end OMA.X_mo_235585

open OMA.X_mo_235585 MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_235585.main := by
  intro n m k k' hk hkk' hk'n Ω Ω' _ _ _ _ B B' hB hB'
  rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp),
    lintegral_cost ((Nat.zero_lt_succ 0).trans_le (hk.trans hkk')) hk'n hB' m,
    lintegral_cost ((Nat.zero_lt_succ 0).trans_le hk) (hkk'.trans hk'n) hB m]
  have he := ENNReal.ofReal_le_ofReal (cost_comparison ((Nat.zero_lt_succ 0).trans_le hk) hkk' hk'n hB hB' m)
  simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] using he
