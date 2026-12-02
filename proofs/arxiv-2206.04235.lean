import OMAStatements.S_arxiv_2206_04235
import Mathlib

open MeasureTheory ProbabilityTheory unitInterval

open OMA.S_arxiv_2206_04235

namespace OMA.P_arxiv_2206_04235

lemma bern_true (p : I) : bernoulliMeasure true false p {true} = ENNReal.ofReal p := by
  rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton _) rfl (by simp)]
  rw [← ENNReal.ofReal_coe_nnreal]
  rfl

lemma bern_false (p : I) : bernoulliMeasure true false p {false} = ENNReal.ofReal (1 - p) := by
  rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton _) (by simp) rfl]
  rw [← ENNReal.ofReal_coe_nnreal]
  rfl

lemma card_eq (n : ℤ) (hn : 0 < n) : ((Finset.Icc (-n) n).filter (fun y => |y| = n)).card = 2 := by
  have : (Finset.Icc (-n) n).filter (fun y => |y| = n) = {-n, n} := by
    ext y; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    rw [abs_eq hn.le]; omega
  rw [this, Finset.card_pair (by omega)]

lemma card_ne (d : ℕ) : ((Finset.Icc (-((d:ℤ)+1)) ((d:ℤ)+1)).filter
    (fun y => ¬ |y| = (d:ℤ)+1)).card = 2 * d + 1 := by
  have : (Finset.Icc (-((d:ℤ)+1)) ((d:ℤ)+1)).filter (fun y => ¬ |y| = (d:ℤ)+1) =
      Finset.Ioo (-((d:ℤ)+1)) ((d:ℤ)+1) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo]
    rw [abs_eq (by positivity)]; omega
  rw [this, Int.card_Ioo]; omega

/-- the event: (x,t) open and nearest open vertices at level t+1 at distance d+1 on both sides -/
noncomputable def E (x t : ℤ) (d : ℕ) : Set (ℤ × ℤ → Bool) :=
  {ω | ω (x, t) = true ∧ ∀ y ∈ Finset.Icc (-((d:ℤ)+1)) ((d:ℤ)+1),
      ω (x + y, t + 1) = if |y| = (d:ℤ) + 1 then true else false}

noncomputable def F (x t : ℤ) (d : ℕ) : Finset (ℤ × ℤ) :=
  insert (x, t) ((Finset.Icc (-((d:ℤ)+1)) ((d:ℤ)+1)).image (fun y => (x + y, t + 1)))

noncomputable def tt (x t : ℤ) (d : ℕ) (i : ℤ × ℤ) : Set Bool :=
  if i.2 = t then {true} else if |i.1 - x| = (d:ℤ) + 1 then {true} else {false}

lemma E_eq (x t : ℤ) (d : ℕ) : E x t d = Set.pi (F x t d : Set (ℤ × ℤ)) (tt x t d) := by
  ext ω
  simp only [E, F, tt, Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_insert, Finset.coe_image,
    Set.mem_insert_iff, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨h0, h1⟩ i hi
    rcases hi with rfl | ⟨y, hy, rfl⟩
    · simp [h0]
    · have := h1 y hy
      simp only [show t + 1 ≠ t by omega, if_false, add_sub_cancel_left]
      split_ifs at this ⊢ <;> simp [this]
  · intro h
    refine ⟨by simpa using h (x, t) (Or.inl rfl), fun y hy => ?_⟩
    have := h (x + y, t + 1) (Or.inr ⟨y, hy, rfl⟩)
    simp only [show t + 1 ≠ t by omega, if_false, add_sub_cancel_left] at this
    split_ifs at this ⊢ <;> simpa using this

lemma measure_E (p : I) (x t : ℤ) (d : ℕ) :
    Measure.infinitePi (fun _ : ℤ × ℤ => bernoulliMeasure true false p) (E x t d) =
      ENNReal.ofReal p * (ENNReal.ofReal p ^ 2 * ENNReal.ofReal (1 - p) ^ (2 * d + 1)) := by
  rw [E_eq, Measure.infinitePi_pi]
  swap
  · intro i _; unfold tt; split_ifs <;> exact measurableSet_singleton _
  unfold F
  rw [Finset.prod_insert, Finset.prod_image]
  · simp only [tt, ↓reduceIte, show t + 1 ≠ t by omega, add_sub_cancel_left, bern_true]
    congr 1
    simp only [apply_ite (bernoulliMeasure true false p)]
    rw [Finset.prod_ite]
    simp only [bern_true, bern_false, Finset.prod_const]
    rw [card_eq _ (by positivity), card_ne]
  · intro a _ b _ h; simpa using h
  · simp

def Tw (x t : ℤ) : Set (ℤ × ℤ → Bool) :=
  {ω | ∃ d : ℕ, 0 < d ∧ ω (x + d, t + 1) = true ∧ ω (x - d, t + 1) = true ∧
    ∀ y : ℤ, |y| < d → ω (x + y, t + 1) = false}

lemma union_eq (x t : ℤ) : {ω : ℤ × ℤ → Bool | ω (x, t) = true} ∩ Tw x t = ⋃ d, E x t d := by
  ext ω
  simp only [Tw, E, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc]
  constructor
  · rintro ⟨h0, d, hd, h1, h2, h3⟩
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    refine ⟨k, h0, fun y hy => ?_⟩
    push_cast at h1 h2 h3
    split_ifs with hy'
    · rcases (abs_eq (by positivity)).1 hy' with rfl | rfl
      · exact h1
      · rw [← sub_eq_add_neg]; exact h2
    · exact h3 y (lt_of_le_of_ne (abs_le.2 ⟨by linarith, by linarith⟩) hy')
  · rintro ⟨k, h0, h⟩
    refine ⟨h0, k + 1, by omega, ?_, ?_, ?_⟩
    · have := h ((k:ℤ) + 1) ⟨by omega, le_refl _⟩
      push_cast
      rwa [if_pos (abs_of_pos (by positivity))] at this
    · have := h (-((k:ℤ) + 1)) ⟨le_refl _, by omega⟩
      push_cast
      rw [abs_neg, if_pos (abs_of_pos (by positivity))] at this
      rwa [sub_eq_add_neg]
    · intro y hy
      push_cast at hy
      have := h y ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
      rwa [if_neg (ne_of_lt hy)] at this

lemma not_mem_E (x t : ℤ) {d d' : ℕ} (hdd : d < d') (ω : ℤ × ℤ → Bool) (h : ω ∈ E x t d) :
    ω ∉ E x t d' := by
  intro h'
  have a := h.2 ((d:ℤ) + 1) (Finset.mem_Icc.2 ⟨by omega, le_refl _⟩)
  have b := h'.2 ((d:ℤ) + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  rw [if_pos (abs_of_pos (by positivity))] at a
  rw [abs_of_pos (by positivity), if_neg (by omega)] at b
  rw [a] at b; exact absurd b (by decide)

lemma disj (x t : ℤ) : Pairwise (Function.onFun Disjoint (E x t)) := by
  intro d d' hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact Set.disjoint_left.2 (fun ω h1 h2 => not_mem_E x t h ω h1 h2)
  · exact Set.disjoint_left.2 (fun ω h1 h2 => not_mem_E x t h ω h2 h1)

lemma meas_E (x t : ℤ) (d : ℕ) : MeasurableSet (E x t d) := by
  rw [E_eq]
  exact MeasurableSet.pi (Finset.countable_toSet _)
    (fun i _ => by unfold tt; split_ifs <;> exact measurableSet_singleton _)

lemma tsum_val (p : I) (hp : 0 < (p : ℝ)) :
    ∑' d : ℕ, ENNReal.ofReal p * (ENNReal.ofReal p ^ 2 * ENNReal.ofReal (1 - p) ^ (2 * d + 1)) =
      ENNReal.ofReal p * ENNReal.ofReal (p * (1 - p) / (2 - p)) := by
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have h1 : 0 ≤ 1 - (p : ℝ) := by linarith
  have key : ∀ d : ℕ, ENNReal.ofReal p * (ENNReal.ofReal p ^ 2 * ENNReal.ofReal (1 - p) ^ (2 * d + 1))
      = (ENNReal.ofReal p * ENNReal.ofReal p ^ 2 * ENNReal.ofReal (1 - p)) *
        (ENNReal.ofReal ((1 - p) ^ 2)) ^ d := by
    intro d
    rw [ENNReal.ofReal_pow h1, ← pow_mul, pow_succ]
    ring
  simp_rw [key]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have ha : 0 < 1 - (1 - (p : ℝ)) ^ 2 := by nlinarith
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sq_nonneg _), ← ENNReal.ofReal_inv_of_pos ha,
    ← ENNReal.ofReal_pow hp.le, ← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hp.le]
  congr 1
  have h2 : (2 : ℝ) - p ≠ 0 := by linarith
  field_simp
  ring

end OMA.P_arxiv_2206_04235

open OMA.P_arxiv_2206_04235 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2206_04235.main := by
  intro p ε hp0 hp1 x t
  have hSw : MeasurableSet {ω : ℤ × ℤ → Bool | ω (x, t) = true} :=
    (measurableSet_singleton true).preimage (measurable_pi_apply (x, t))
  have hS : {e : Env | e.1 (x, t) = true} = {ω : ℤ × ℤ → Bool | ω (x, t) = true} ×ˢ Set.univ := by
    ext e; simp
  have hSm : MeasurableSet {e : Env | e.1 (x, t) = true} := by
    rw [hS]; exact hSw.prod MeasurableSet.univ
  have hST : {e : Env | e.1 (x, t) = true} ∩ {e | tie e x t} =
      ({ω : ℤ × ℤ → Bool | ω (x, t) = true} ∩ Tw x t) ×ˢ Set.univ := by
    ext e; simp [tie, Tw]
  have hSB : {e : Env | e.1 (x, t) = true} ∩ {e | tie e x t ∧ theta e (x, t) = 0} =
      ({ω : ℤ × ℤ → Bool | ω (x, t) = true} ∩ Tw x t) ×ˢ
        ({k : ℤ × ℤ → Bool | k (x, t) = true} ×ˢ Set.univ) := by
    ext e
    simp only [tie, Tw, theta, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ,
      and_true]
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨⟨h0, h1⟩, ?_⟩
      by_contra hc
      simp only [Bool.not_eq_true] at hc
      rw [if_neg (by simp [hc])] at h2
      split_ifs at h2 <;> omega
    · rintro ⟨⟨h0, h1⟩, h2⟩
      exact ⟨h0, h1, by simp [h2]⟩
  have hμS : Measure.infinitePi (fun _ : ℤ × ℤ => bernoulliMeasure true false p)
      {ω : ℤ × ℤ → Bool | ω (x, t) = true} = ENNReal.ofReal p := by
    have : {ω : ℤ × ℤ → Bool | ω (x, t) = true} =
        Set.pi (({(x, t)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) (fun _ => {true}) := by
      ext ω; simp
    rw [this, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
      Finset.prod_singleton, bern_true]
  have hεS : Measure.infinitePi (fun _ : ℤ × ℤ => bernoulliMeasure true false ε)
      {ω : ℤ × ℤ → Bool | ω (x, t) = true} = ENNReal.ofReal ε := by
    have : {ω : ℤ × ℤ → Bool | ω (x, t) = true} =
        Set.pi (({(x, t)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) (fun _ => {true}) := by
      ext ω; simp
    rw [this, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
      Finset.prod_singleton, bern_true]
  have hμT : Measure.infinitePi (fun _ : ℤ × ℤ => bernoulliMeasure true false p)
      ({ω : ℤ × ℤ → Bool | ω (x, t) = true} ∩ Tw x t) =
        ENNReal.ofReal p * ENNReal.ofReal (p * (1 - p) / (2 - p)) := by
    rw [union_eq, measure_iUnion (disj x t) (meas_E x t)]
    simp_rw [measure_E]
    exact tsum_val p hp0
  have hp0' : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  have hpt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  constructor
  · rw [cond_apply hSm, hST, hS]
    unfold envLaw
    rw [Measure.prod_prod, Measure.prod_prod]
    simp only [measure_univ, mul_one]
    rw [hμS, hμT, ← mul_assoc,
      ENNReal.inv_mul_cancel hp0' hpt, one_mul]
  · rw [cond_apply hSm, hSB, hS]
    unfold envLaw
    rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
    simp only [measure_univ, mul_one]
    rw [hμS, hμT, hεS, ← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hp0' hpt, one_mul,
      ENNReal.ofReal_mul (by
        have : (p : ℝ) ≤ 1 := p.2.2
        have : (0 : ℝ) < 2 - p := by linarith
        positivity)]
