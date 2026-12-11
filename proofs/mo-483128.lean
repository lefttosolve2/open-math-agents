import OMAStatements.S_mo_483128
import Mathlib

-- Problem: mo-483128
-- Upstream: https://mathoverflow.net/questions/483128
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_483128

open OMA.S_mo_483128 Set

noncomputable abbrev I : CompactANR where
  carrier := unitInterval
  metric := inferInstance
  compact := inferInstance
  neighborhoodRetract := by
    intro Y _ e he
    obtain ⟨g, hg⟩ := (ContinuousMap.id unitInterval).exists_extension' he
    refine ⟨univ, fun _ => mem_univ _, isOpen_univ, g.restrict univ, ?_⟩
    intro x
    exact congrFun hg x

noncomputable def F (x : unitInterval) : ℝ :=
  (x : ℝ) + (x : ℝ) * (1 - (x : ℝ)) * Real.cos (Real.pi / (x : ℝ))

lemma F_bounds (x : unitInterval) :
    0 ≤ F x ∧ F x ≤ 1 ∧ F x ≤ 2 * (x : ℝ) := by
  have hx := x.property
  have h0 : 0 ≤ (x : ℝ) := hx.1
  have h1 : (x : ℝ) ≤ 1 := hx.2
  have hp : 0 ≤ (x : ℝ) * (1 - (x : ℝ)) := mul_nonneg h0 (sub_nonneg.mpr h1)
  have hlo := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (Real.pi / (x : ℝ))) hp
  have hhi := mul_le_mul_of_nonneg_left (Real.cos_le_one (Real.pi / (x : ℝ))) hp
  unfold F
  constructor
  · nlinarith [sq_nonneg (x : ℝ)]
  constructor
  · nlinarith [sq_nonneg (1 - (x : ℝ))]
  · nlinarith [sq_nonneg (x : ℝ)]

lemma F_cont : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : (x : ℝ) = 0
  · have hFx : F x = 0 := by simp [F, hx]
    change Filter.Tendsto F (nhds x) (nhds (F x))
    rw [hFx]
    apply squeeze_zero (fun y => (F_bounds y).1) (fun y => (F_bounds y).2.2)
    have h : Continuous (fun y : unitInterval => 2 * (y : ℝ)) := by fun_prop
    simpa [ContinuousAt, hx] using h.continuousAt (x := x)
  · unfold F
    exact continuous_subtype_val.continuousAt.add
      ((continuous_subtype_val.continuousAt.mul (continuousAt_const.sub continuous_subtype_val.continuousAt)).mul
        (Real.continuous_cos.continuousAt.comp
          (continuousAt_const.div continuous_subtype_val.continuousAt hx)))

noncomputable def f : C(I.carrier, I.carrier) :=
  ⟨fun x => (⟨F x, (F_bounds x).1, (F_bounds x).2.1⟩ : unitInterval),
    F_cont.subtype_mk _⟩

noncomputable def a (n : ℕ) : ℝ := 1 / (2 * (n : ℝ) + 4)
noncomputable def b (n : ℕ) : ℝ := 1 / (2 * (n : ℝ) + 3)

lemma a_pos (n : ℕ) : 0 < a n := by unfold a; positivity
lemma b_pos (n : ℕ) : 0 < b n := by unfold b; positivity
lemma b_lt_one (n : ℕ) : b n < 1 := by
  unfold b
  rw [div_lt_iff₀ (by positivity)]
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  linarith
lemma a_lt_b (n : ℕ) : a n < b n := by
  unfold a b
  apply one_div_lt_one_div_of_lt (by positivity)
  linarith
lemma b_lt_a (n m : ℕ) (h : n < m) : b m < a n := by
  unfold a b
  apply one_div_lt_one_div_of_lt (by positivity)
  have hm : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h
  linarith

lemma cos_a (n : ℕ) : Real.cos (Real.pi / a n) = 1 := by
  have he : Real.pi / a n = ((2 * n + 4 : ℕ) : ℝ) * Real.pi := by
    unfold a
    push_cast
    field_simp
  rw [he, Real.cos_nat_mul_pi, pow_add, pow_mul]
  norm_num

lemma cos_b (n : ℕ) : Real.cos (Real.pi / b n) = -1 := by
  have he : Real.pi / b n = ((2 * n + 3 : ℕ) : ℝ) * Real.pi := by
    unfold b
    push_cast
    field_simp
  rw [he, Real.cos_nat_mul_pi, pow_add, pow_mul]
  norm_num

lemma F_gt_a (n : ℕ) (x : unitInterval) (hx : (x : ℝ) = a n) :
    (x : ℝ) < F x := by
  unfold F
  rw [hx, cos_a, mul_one]
  have hp := mul_pos (a_pos n) (sub_pos.mpr ((a_lt_b n).trans (b_lt_one n)))
  linarith

lemma F_lt_b (n : ℕ) (x : unitInterval) (hx : (x : ℝ) = b n) :
    F x < (x : ℝ) := by
  unfold F
  rw [hx, cos_b]
  have hp := mul_pos (b_pos n) (sub_pos.mpr (b_lt_one n))
  linarith


def V (n : ℕ) : Set I.carrier := {x | a n < (x : ℝ) ∧ (x : ℝ) < b n}

lemma V_open (n : ℕ) : IsOpen (V n) :=
  (isOpen_lt continuous_const continuous_subtype_val).inter
    (isOpen_lt continuous_subtype_val continuous_const)

lemma V_frontier (n : ℕ) (x : I.carrier) (hx : x ∈ frontier (V n)) :
    (x : ℝ) = a n ∨ (x : ℝ) = b n := by
  have hcl : closure (V n) ⊆ {x : I.carrier | a n ≤ (x : ℝ) ∧ (x : ℝ) ≤ b n} :=
    closure_minimal (fun y (hy : a n < (y : ℝ) ∧ (y : ℝ) < b n) => ⟨hy.1.le, hy.2.le⟩)
      ((isClosed_le continuous_const continuous_subtype_val).inter
        (isClosed_le continuous_subtype_val continuous_const))
  have hb := hcl (frontier_subset_closure hx)
  have hn : x ∉ V n := by
    rw [frontier, (V_open n).interior_eq] at hx
    exact hx.2
  change a n ≤ (x : ℝ) ∧ (x : ℝ) ≤ b n at hb
  change ¬ (a n < (x : ℝ) ∧ (x : ℝ) < b n) at hn
  by_contra he
  exact hn ⟨lt_of_le_of_ne hb.1 (fun h => he (Or.inl h.symm)), lt_of_le_of_ne hb.2 (fun h => he (Or.inr h))⟩

lemma V_adm (n : ℕ) : Admissible f (V n) := by
  refine ⟨V_open n, ?_⟩
  intro x hx he
  have he' : F x = (x : ℝ) := congrArg (fun y : I.carrier => (y : ℝ)) he
  rcases V_frontier n x hx with h | h
  · exact (F_gt_a n x h).ne' he'
  · exact (F_lt_b n x h).ne he'

noncomputable def p (n : ℕ) : I.carrier :=
  (⟨(a n + b n) / 2, by
    constructor
    · have := a_pos n
      have := b_pos n
      linarith
    · have := a_lt_b n
      have := b_lt_one n
      linarith⟩ : unitInterval)

lemma p_mem (n : ℕ) : p n ∈ V n := by
  change a n < (a n + b n) / 2 ∧ (a n + b n) / 2 < b n
  have := a_lt_b n
  constructor <;> linarith

noncomputable def H (p : I.carrier) : C(unitInterval × I.carrier, I.carrier) := by
  let h : unitInterval × I.carrier → ℝ :=
    fun z => (1 - (z.1 : ℝ)) * F z.2 + (z.1 : ℝ) * (p : ℝ)
  have hh : Continuous h := by
    dsimp [h]
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (F_cont.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  have hr : ∀ z, h z ∈ Icc (0 : ℝ) 1 := by
    intro ⟨t,x⟩
    change 0 ≤ (1 - (t : ℝ)) * F x + (t : ℝ) * (p : ℝ) ∧
      (1 - (t : ℝ)) * F x + (t : ℝ) * (p : ℝ) ≤ 1
    have ht0 : 0 ≤ (t : ℝ) := t.property.1
    have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
    have hp0 : 0 ≤ (p : ℝ) := p.property.1
    have hp1 : (p : ℝ) ≤ 1 := p.property.2
    constructor
    · exact add_nonneg (mul_nonneg ht1 (F_bounds x).1) (mul_nonneg ht0 hp0)
    · have h₁ := mul_le_mul_of_nonneg_left (F_bounds x).2.1 ht1
      have h₂ := mul_le_mul_of_nonneg_left hp1 ht0
      linarith
  exact ⟨fun z => (⟨h z, hr z⟩ : unitInterval), hh.subtype_mk hr⟩

lemma H_zero (p : I.carrier) : homotopySlice (H p) 0 = f := by
  ext x
  change (1 - (0 : ℝ)) * F x + 0 * (p : ℝ) = F x
  ring

lemma H_one (p : I.carrier) : homotopySlice (H p) 1 = ContinuousMap.const I.carrier p := by
  ext x
  change (1 - (1 : ℝ)) * F x + 1 * (p : ℝ) = (p : ℝ)
  ring

lemma blend_gt (t : unitInterval) (x y z : ℝ) (hy : x < y) (hz : x < z) :
    x < (1 - (t : ℝ)) * y + (t : ℝ) * z := by
  have ht : 0 ≤ (t : ℝ) := t.property.1
  have ht' : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
  have hmin : x < min y z := lt_min hy hz
  have h₁ := mul_le_mul_of_nonneg_left (min_le_left y z) ht'
  have h₂ := mul_le_mul_of_nonneg_left (min_le_right y z) ht
  linarith

lemma H_adm (n : ℕ) (t : unitInterval) : Admissible (homotopySlice (H (p n)) t) (V n) := by
  refine ⟨V_open n, ?_⟩
  intro x hx h
  have he : (1 - (t : ℝ)) * F x + (t : ℝ) * (p n : ℝ) = (x : ℝ) :=
    congrArg (fun y : I.carrier => (y : ℝ)) h
  have hp : a n < (p n : ℝ) ∧ (p n : ℝ) < b n := p_mem n
  rcases V_frontier n x hx with ha | hb
  · have hh := blend_gt t (x : ℝ) (F x) (p n : ℝ) (F_gt_a n x ha) (ha ▸ hp.1)
    exact hh.ne' he
  · have hh := blend_gt t (-(x : ℝ)) (-F x) (-(p n : ℝ))
      (by linarith [F_lt_b n x hb]) (by linarith [hp.2])
    linarith

lemma adm_sym_eq {X : CompactANR} {U : Set X.carrier}
    {g g' : C(X.carrier, X.carrier)} (h : g = g')
    (hg : Admissible g U) (hg' : Admissible g' U) :
    indexSymbol ⟨X, g, U, hg⟩ = indexSymbol ⟨X, g', U, hg'⟩ := by
  subst g'
  rfl

lemma one_index (n : ℕ) : HasIndex ⟨I, f, V n, V_adm n⟩ 1 := by
  let G : AddSubgroup IndexExpression := AddSubgroup.closure {r | IndexRelation r}
  let c := ContinuousMap.const I.carrier (p n)
  have hc : Admissible c (V n) := by
    dsimp [c]
    rw [← H_one (p n)]
    exact H_adm n 1
  have h₁ : indexSymbol ⟨I, homotopySlice (H (p n)) 0, V n, H_adm n 0⟩ -
      indexSymbol ⟨I, homotopySlice (H (p n)) 1, V n, H_adm n 1⟩ ∈ G :=
    AddSubgroup.subset_closure (IndexRelation.homotopy (H (p n)) (V n) (H_adm n))
  rw [adm_sym_eq (H_zero (p n)) (H_adm n 0) (V_adm n),
      adm_sym_eq (H_one (p n)) (H_adm n 1) hc] at h₁
  have h₂ : indexSymbol ⟨I, c, V n, hc⟩ - integerSymbol 1 ∈ G :=
    AddSubgroup.subset_closure (IndexRelation.normalization (p n) (V n) hc (p_mem n))
  have hh := G.add_mem h₁ h₂
  change indexSymbol ⟨I, f, V n, V_adm n⟩ - integerSymbol 1 ∈ G
  convert hh using 1
  abel


lemma V_disjoint (k : ℕ) : Pairwise (fun i j : Fin k => Disjoint (V i) (V j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hi hj
  change a i < (x : ℝ) ∧ (x : ℝ) < b i at hi
  change a j < (x : ℝ) ∧ (x : ℝ) < b j at hj
  rcases lt_or_gt_of_ne (fun h : i.val = j.val => hij (Fin.ext h)) with h | h
  · have hh := b_lt_a i j h
    linarith [hi.1, hj.2]
  · have hh := b_lt_a j i h
    linarith [hj.1, hi.2]

def W (k : ℕ) : Set I.carrier := ⋃ i : Fin k, V i

lemma W_adm (k : ℕ) : Admissible f (W k) := by
  have ho : IsOpen (W k) := isOpen_iUnion fun i : Fin k => V_open i
  refine ⟨ho, ?_⟩
  intro x hx
  rw [frontier, ho.interior_eq] at hx
  have hcl : x ∈ ⋃ i : Fin k, closure (V i) := by
    rw [← closure_iUnion_of_finite]
    exact hx.1
  obtain ⟨i, hi⟩ := mem_iUnion.mp hcl
  apply (V_adm i).2 x
  rw [frontier, (V_open i).interior_eq]
  exact ⟨hi, fun h => hx.2 (mem_iUnion.mpr ⟨i, h⟩)⟩

lemma sum_integerSymbol (k : ℕ) :
    ∑ _i : Fin k, integerSymbol 1 = integerSymbol (k : ℤ) := by
  classical
  ext j
  cases j <;> simp [integerSymbol]

lemma k_index (k : ℕ) : HasIndex ⟨I, f, W k, W_adm k⟩ (k : ℤ) := by
  let G : AddSubgroup IndexExpression := AddSubgroup.closure {r | IndexRelation r}
  have hadd : indexSymbol ⟨I, f, W k, W_adm k⟩ -
      ∑ i : Fin k, indexSymbol ⟨I, f, V i, V_adm i⟩ ∈ G :=
    AddSubgroup.subset_closure (IndexRelation.additivity (W_adm k) k
      (fun i => V i) (fun i => V_adm i)
      (fun i x hx => mem_iUnion.mpr ⟨i, hx⟩) (V_disjoint k)
      (fun x hx _ => mem_iUnion.mp hx))
  have hsum : ∑ i : Fin k, (indexSymbol ⟨I, f, V i, V_adm i⟩ - integerSymbol 1) ∈ G :=
    G.sum_mem (fun i _ => one_index i)
  rw [Finset.sum_sub_distrib, sum_integerSymbol] at hsum
  have hh := G.add_mem hadd hsum
  change indexSymbol ⟨I, f, W k, W_adm k⟩ - integerSymbol (k : ℤ) ∈ G
  convert hh using 1
  abel

end OMA.Aux_mo_483128

open OMA.Aux_mo_483128 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483128.main) := by
  intro h
  obtain ⟨M, hM⟩ := h I f
  have hm := hM (W M.toNat) (W_adm M.toNat) (M.toNat : ℤ) (k_index M.toNat)
  rw [abs_of_nonneg (Int.natCast_nonneg _)] at hm
  omega
