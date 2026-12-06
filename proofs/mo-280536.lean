import OMAStatements.S_mo_280536

namespace OMA.X_mo_280536

open Set

lemma zeros_count (N : ℕ) (F : ℝ → ℝ) (hF : ContinuousOn F (Ioo 0 1)) (t : ℕ → ℝ)
    (ht0 : ∀ j, 1 ≤ j → j ≤ N + 1 → 0 < t j) (ht1 : ∀ j, 1 ≤ j → j ≤ N + 1 → t j < 1)
    (hdec : ∀ j, 1 ≤ j → j ≤ N → t (j + 1) < t j)
    (hsign : ∀ j, 1 ≤ j → j ≤ N + 1 → 0 < (-1) ^ j * F (t j)) :
    (N : ℕ∞) ≤ {x ∈ Ioo (0 : ℝ) 1 | F x = 0}.encard := by
  have hz : ∀ i : Fin N, ∃ z ∈ Ioo (t (i.val + 2)) (t (i.val + 1)), F z = 0 := by
    intro i
    have hi := i.isLt
    have hab : t (i.val + 2) ≤ t (i.val + 1) := (hdec (i.val + 1) (by omega) (by omega)).le
    have hcont : ContinuousOn F (Icc (t (i.val + 2)) (t (i.val + 1))) := by
      refine hF.mono fun x hx => ⟨lt_of_lt_of_le (ht0 _ (by omega) (by omega)) hx.1,
        lt_of_le_of_lt hx.2 (ht1 _ (by omega) (by omega))⟩
    have s1 := hsign (i.val + 1) (by omega) (by omega)
    have s2 := hsign (i.val + 2) (by omega) (by omega)
    rcases Nat.even_or_odd (i.val + 1) with he | ho
    · have e1 : (-1 : ℝ) ^ (i.val + 1) = 1 := he.neg_one_pow
      have e2 : (-1 : ℝ) ^ (i.val + 2) = -1 := by
        rw [pow_succ, e1]; ring
      rw [e1, one_mul] at s1
      rw [e2] at s2
      have : (0 : ℝ) ∈ Ioo (F (t (i.val + 2))) (F (t (i.val + 1))) := ⟨by linarith, s1⟩
      obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo hab hcont this
      exact ⟨z, hz, hz0⟩
    · have e1 : (-1 : ℝ) ^ (i.val + 1) = -1 := ho.neg_one_pow
      have e2 : (-1 : ℝ) ^ (i.val + 2) = 1 := by
        rw [pow_succ, e1]; ring
      rw [e1] at s1
      rw [e2, one_mul] at s2
      have : (0 : ℝ) ∈ Ioo (F (t (i.val + 1))) (F (t (i.val + 2))) := ⟨by linarith, s2⟩
      obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo' hab hcont this
      exact ⟨z, hz, hz0⟩
  choose z hzI hzF using hz
  have hinj : Function.Injective z := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · -- i < j : z j < t (j+1) ≤ t (i+2) < z i
      have hmono : ∀ m, i.val + 2 + m ≤ N + 1 → t (i.val + 2 + m) ≤ t (i.val + 2) := by
        intro m
        induction m with
        | zero => intro _; exact le_rfl
        | succ m ih =>
          intro hm
          have := hdec (i.val + 2 + m) (by omega) (by omega)
          rw [show i.val + 2 + (m + 1) = i.val + 2 + m + 1 by ring]
          exact le_trans this.le (ih (by omega))
      have h1 := hmono (j.val - 1 - i.val) (by omega)
      rw [show i.val + 2 + (j.val - 1 - i.val) = j.val + 1 by omega] at h1
      have := (hzI j).2
      have := (hzI i).1
      rw [hij] at *
      linarith
    · have hmono : ∀ m, j.val + 2 + m ≤ N + 1 → t (j.val + 2 + m) ≤ t (j.val + 2) := by
        intro m
        induction m with
        | zero => intro _; exact le_rfl
        | succ m ih =>
          intro hm
          have := hdec (j.val + 2 + m) (by omega) (by omega)
          rw [show j.val + 2 + (m + 1) = j.val + 2 + m + 1 by ring]
          exact le_trans this.le (ih (by omega))
      have h1 := hmono (i.val - 1 - j.val) (by omega)
      rw [show j.val + 2 + (i.val - 1 - j.val) = i.val + 1 by omega] at h1
      have := (hzI i).2
      have := (hzI j).1
      rw [hij] at *
      linarith
  have hsub : ((Finset.univ.image z : Finset ℝ) : Set ℝ) ⊆ {x ∈ Ioo (0 : ℝ) 1 | F x = 0} := by
    intro x hx
    simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_range] at hx
    obtain ⟨i, rfl⟩ := hx
    have hi := i.isLt
    refine ⟨⟨lt_trans (ht0 _ (by omega) (by omega)) (hzI i).1,
      lt_trans (hzI i).2 (ht1 _ (by omega) (by omega))⟩, hzF i⟩
  have := Set.encard_le_encard hsub
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_fin] at this
  exact this


open Polynomial Real

noncomputable def tp (M i : ℕ) : ℝ := (1 + Real.cos (i * π / M)) / 2

noncomputable def Q (M : ℕ) : ℝ[X] := (Chebyshev.T ℝ (M : ℤ)).comp (2 * X - 1)

noncomputable def p0 (b M : ℕ) : ℝ[X] := X ^ (b + 1) * Q M

noncomputable def l1 (p : ℝ[X]) : ℝ := ∑ j ∈ p.support, |p.coeff j|

lemma l1_nonneg (p : ℝ[X]) : 0 ≤ l1 p := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma tp_bounds (M i : ℕ) (h1 : 1 ≤ i) (h2 : i < M) : 0 < tp M i ∧ tp M i < 1 := by
  have hM : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have ha : 0 < (i : ℝ) * π / M := by
    have : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    positivity
  have hb : (i : ℝ) * π / M < π := by
    rw [div_lt_iff₀ hM]
    have : (i : ℝ) < M := by exact_mod_cast h2
    nlinarith [pi_pos]
  have c1 : -1 < Real.cos ((i : ℝ) * π / M) := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi ha.le le_rfl hb
    rwa [Real.cos_pi] at this
  have c2 : Real.cos ((i : ℝ) * π / M) < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hb.le ha
    rwa [Real.cos_zero] at this
  unfold tp
  constructor <;> linarith

lemma tp_dec (M i : ℕ) (h1 : 1 ≤ i) (h2 : i + 1 < M) : tp M (i + 1) < tp M i := by
  have hM : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  unfold tp
  have : Real.cos (((i + 1 : ℕ) : ℝ) * π / M) < Real.cos ((i : ℝ) * π / M) := by
    apply Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
    · rw [div_le_iff₀ hM]
      have : ((i + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast h2.le
      nlinarith [pi_pos]
    · apply div_lt_div_of_pos_right _ hM
      push_cast
      nlinarith [pi_pos]
  linarith

lemma Q_eval (M i : ℕ) (hM : 0 < M) : (Q M).eval (tp M i) = (-1) ^ i := by
  unfold Q tp
  rw [eval_comp]
  have : eval ((1 + Real.cos (i * π / M)) / 2) (2 * X - 1 : ℝ[X]) = Real.cos (i * π / M) := by
    simp; ring
  rw [this, Chebyshev.T_real_cos]
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [show ((M : ℤ) : ℝ) * ((i : ℝ) * π / M) = (i : ℝ) * π by push_cast; field_simp]
  exact Real.cos_nat_mul_pi i


noncomputable def Mf (a : ℕ → ℕ) (b : ℕ) : ℕ := a (4 * b) + 2

noncomputable def δf (a : ℕ → ℕ) (b : ℕ) (ε : ℝ) : ℝ := ε / (1 + l1 (p0 b (Mf a b)))

noncomputable def ηf (a : ℕ → ℕ) (b : ℕ) (ε : ℝ) : ℝ :=
  δf a b ε / 2 * ∏ i ∈ Finset.Icc 1 (Mf a b - 1), tp (Mf a b) i ^ (b + 1)

noncomputable def step (a : ℕ → ℕ) (s : ℕ × ℝ) : ℕ × ℝ :=
  (max (s.1 + 1) (p0 s.1 (Mf a s.1)).natDegree, min (s.2 / 2) (ηf a s.1 s.2 / 4))

noncomputable def st (a : ℕ → ℕ) : ℕ → ℕ × ℝ
  | 0 => (0, 1)
  | k + 1 => step a (st a k)

lemma prod_pos (a : ℕ → ℕ) (b : ℕ) :
    0 < ∏ i ∈ Finset.Icc 1 (Mf a b - 1), tp (Mf a b) i ^ (b + 1) := by
  apply Finset.prod_pos
  intro i hi
  rw [Finset.mem_Icc] at hi
  have := (tp_bounds (Mf a b) i hi.1 (by unfold Mf at *; omega)).1
  positivity

lemma prod_le (a : ℕ → ℕ) (b : ℕ) (j : ℕ) (hj : j ∈ Finset.Icc 1 (Mf a b - 1)) :
    ∏ i ∈ Finset.Icc 1 (Mf a b - 1), tp (Mf a b) i ^ (b + 1) ≤ tp (Mf a b) j ^ (b + 1) := by
  rw [← Finset.mul_prod_erase _ _ hj]
  have hb : ∀ i ∈ Finset.Icc 1 (Mf a b - 1), 0 < tp (Mf a b) i ∧ tp (Mf a b) i < 1 := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact tp_bounds (Mf a b) i hi.1 (by unfold Mf at *; omega)
  have h1 : ∏ i ∈ (Finset.Icc 1 (Mf a b - 1)).erase j, tp (Mf a b) i ^ (b + 1) ≤ 1 :=
    Finset.prod_le_one (fun i hi => by have := (hb i (Finset.mem_of_mem_erase hi)).1; positivity)
      (fun i hi => pow_le_one₀ (hb i (Finset.mem_of_mem_erase hi)).1.le
        (hb i (Finset.mem_of_mem_erase hi)).2.le)
  have h2 : 0 ≤ tp (Mf a b) j ^ (b + 1) := by have := (hb j hj).1; positivity
  nlinarith

lemma δf_pos (a : ℕ → ℕ) (b : ℕ) (ε : ℝ) (hε : 0 < ε) : 0 < δf a b ε := by
  unfold δf
  have := l1_nonneg (p0 b (Mf a b))
  positivity

lemma ηf_pos (a : ℕ → ℕ) (b : ℕ) (ε : ℝ) (hε : 0 < ε) : 0 < ηf a b ε := by
  unfold ηf
  have := δf_pos a b ε hε
  have := prod_pos a b
  positivity

lemma st_pos (a : ℕ → ℕ) : ∀ k, 0 < (st a k).2 := by
  intro k
  induction k with
  | zero => simp [st]
  | succ k ih =>
    simp only [st, step]
    have := ηf_pos a (st a k).1 (st a k).2 ih
    apply lt_min <;> linarith

end OMA.X_mo_280536

open OMA.S_mo_280536 OMA.X_mo_280536 Polynomial Real Set in
theorem OMA.solution : type_of% @OMA.S_mo_280536.main := by
  intro a
  let b : ℕ → ℕ := fun k => (st a k).1
  let ε : ℕ → ℝ := fun k => (st a k).2
  let η : ℕ → ℝ := fun k => ηf a (b k) (ε k)
  let p : ℕ → ℝ[X] := fun k => C (δf a (b k) (ε k)) * p0 (b k) (Mf a (b k))
  have hεpos : ∀ k, 0 < ε k := st_pos a
  have hbs : ∀ k, b (k + 1) = max (b k + 1) (p0 (b k) (Mf a (b k))).natDegree := fun k => rfl
  have hεs : ∀ k, ε (k + 1) = min (ε k / 2) (η k / 4) := fun k => rfl
  have hε2 : ∀ k, ε (k + 1) ≤ ε k / 2 := fun k => by rw [hεs]; exact min_le_left _ _
  have hε4 : ∀ k, ε (k + 1) ≤ η k / 4 := fun k => by rw [hεs]; exact min_le_right _ _
  have hgeo : ∀ n j, ε (n + j) ≤ ε n * (1 / 2) ^ j := by
    intro n j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc, pow_succ]
      have := hε2 (n + j)
      nlinarith
  have hsum : ∀ n, Summable fun j => ε (n + j) := fun n =>
    Summable.of_nonneg_of_le (fun j => (hεpos _).le) (hgeo n)
      ((summable_geometric_two).mul_left (ε n))
  refine ⟨b, ε, η, p, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine strictMono_nat_of_lt_succ fun k => ?_
    rw [hbs]; omega
  · exact fun k => ⟨hεpos k, ηf_pos a (b k) (ε k) (hεpos k)⟩
  · intro k j hj
    have hδ := δf_pos a (b k) (ε k) (hεpos k)
    rw [mem_support_iff] at hj
    simp only [p, coeff_C_mul] at hj
    have hj' : (p0 (b k) (Mf a (b k))).coeff j ≠ 0 := right_ne_zero_of_mul hj
    constructor
    · by_contra hcon
      apply hj'
      unfold p0
      rw [coeff_X_pow_mul', if_neg (by omega)]
    · rw [hbs]
      exact le_trans (le_natDegree_of_ne_zero hj') (le_max_right _ _)
  · intro k
    have hδ := δf_pos a (b k) (ε k) (hεpos k)
    have hsupp : (p k).support = (p0 (b k) (Mf a (b k))).support := by
      ext j
      simp only [p, mem_support_iff, coeff_C_mul, ne_eq, mul_eq_zero, hδ.ne', false_or]
    rw [hsupp]
    simp only [p, coeff_C_mul, abs_mul, abs_of_pos hδ, ← Finset.mul_sum]
    change δf a (b k) (ε k) * l1 (p0 (b k) (Mf a (b k))) ≤ ε k
    have hl := l1_nonneg (p0 (b k) (Mf a (b k)))
    unfold δf
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [hεpos k]
  · intro k r hr hrη
    have hδ := δf_pos a (b k) (ε k) (hεpos k)
    have hM : Mf a (b k) = a (4 * b k) + 2 := rfl
    have key := zeros_count (a (4 * b k)) (fun t => (p k).eval t + r t)
      ((p k).continuous.continuousOn.add hr) (tp (Mf a (b k)))
      (fun j h1 h2 => (tp_bounds _ j h1 (by omega)).1)
      (fun j h1 h2 => (tp_bounds _ j h1 (by omega)).2)
      (fun j h1 h2 => tp_dec _ j h1 (by omega))
      (by
        intro j h1 h2
        have hjI : j ∈ Finset.Icc 1 (Mf a (b k) - 1) := Finset.mem_Icc.2 ⟨h1, by omega⟩
        have hpe : (p k).eval (tp (Mf a (b k)) j) =
            δf a (b k) (ε k) * (tp (Mf a (b k)) j ^ (b k + 1) * (-1) ^ j) := by
          simp only [p, p0, eval_mul, eval_C, eval_pow, eval_X]
          rw [Q_eval _ _ (by omega)]
        have hpl := prod_le a (b k) j hjI
        have htj := (tp_bounds (Mf a (b k)) j h1 (by omega)).1
        have hr' := hrη _ ⟨htj, (tp_bounds (Mf a (b k)) j h1 (by omega)).2⟩
        have hηlt : η k < δf a (b k) (ε k) * tp (Mf a (b k)) j ^ (b k + 1) := by
          show δf a (b k) (ε k) / 2 * _ < _
          have : 0 < tp (Mf a (b k)) j ^ (b k + 1) := by positivity
          nlinarith
        simp only [hpe]
        have hsq : ((-1 : ℝ) ^ j) * (-1) ^ j = 1 := by
          rw [← mul_pow]; norm_num
        have habs : |(-1 : ℝ) ^ j * r (tp (Mf a (b k)) j)| ≤ η k := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hr'
        have hlow := neg_abs_le ((-1 : ℝ) ^ j * r (tp (Mf a (b k)) j))
        have : (-1) ^ j * (δf a (b k) (ε k) * (tp (Mf a (b k)) j ^ (b k + 1) * (-1) ^ j) +
            r (tp (Mf a (b k)) j)) = δf a (b k) (ε k) * tp (Mf a (b k)) j ^ (b k + 1) +
            (-1) ^ j * r (tp (Mf a (b k)) j) := by
          linear_combination (δf a (b k) (ε k) * tp (Mf a (b k)) j ^ (b k + 1)) * hsq
        rw [this]
        linarith)
    exact key
  · exact (hsum 0).congr fun j => by simp
  · intro n
    have h1 : (∑' j : ℕ, ε (n + 1 + j)) ≤ ∑' j : ℕ, ε (n + 1) * (1 / 2) ^ j :=
      Summable.tsum_le_tsum (hgeo (n + 1)) (hsum (n + 1)) (summable_geometric_two.mul_left _)
    rw [tsum_mul_left, tsum_geometric_two] at h1
    have h2 := hε4 n
    have h3 := ηf_pos a (b n) (ε n) (hεpos n)
    change (∑' j : ℕ, ε (n + 1 + j)) < ηf a (b n) (ε n)
    change ε (n + 1) ≤ ηf a (b n) (ε n) / 4 at h2
    linarith
