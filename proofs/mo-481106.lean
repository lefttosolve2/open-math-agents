import OMAStatements.S_mo_481106
import Mathlib

open OMA.S_mo_481106
open scoped BigOperators

namespace OMA.P_mo_481106

variable {K : Type} [Field K] (V : NonArchVal K)

lemma vOne : V.val 1 = 0 := by
  have h := V.val_mul 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h
  omega

lemma vNeg (x : K) : V.val (-x) = V.val x := by
  by_cases h : x = 0
  · simp [h]
  have ha := V.val_mul (-x) (-x) (neg_ne_zero.mpr h) (neg_ne_zero.mpr h)
  rw [neg_mul_neg] at ha
  have hb := V.val_mul x x h h
  omega

lemma vGe (x y : K) (m : ℤ) (hx : x ≠ 0 → m ≤ V.val x)
    (hy : y ≠ 0 → m ≤ V.val y) (h : x + y ≠ 0) : m ≤ V.val (x + y) := by
  by_cases h₁ : x = 0
  · subst x
    simpa using hy (by simpa using h)
  by_cases h₂ : y = 0
  · subst y
    simpa using hx (by simpa using h)
  exact (le_min (hx h₁) (hy h₂)).trans (V.val_add x y h₁ h₂ h)

lemma vStrict (x y : K) (hx : x ≠ 0) (hy : y ≠ 0 → V.val x < V.val y) :
    x + y ≠ 0 ∧ V.val (x + y) = V.val x := by
  by_cases hz : y = 0
  · simp [hz, hx]
  have hn : x + y ≠ 0 := by
    intro he
    have hyx : y = -x := by linear_combination he
    have hh := hy hz
    rwa [hyx, vNeg, lt_self_iff_false] at hh
  have h₁ := vGe V x y (V.val x) (fun _ => le_rfl) (fun h => (hy h).le) hn
  have h₂ := V.val_add (x + y) (-y) hn (neg_ne_zero.mpr hz)
    (show x + y + -y ≠ 0 by simpa)
  rw [add_neg_cancel_right, vNeg] at h₂
  exact ⟨hn, by have := hy hz; omega⟩

lemma vSum {ι : Type} (s : Finset ι) (f : ι → K) (m : ℤ)
    (h : ∀ i ∈ s, f i ≠ 0 → m ≤ V.val (f i)) :
    (∑ i ∈ s, f i) ≠ 0 → m ≤ V.val (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact vGe V _ _ m (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma vPow (x : K) (hx : x ≠ 0) (j : ℕ) : V.val (x ^ j) = (j : ℤ) * V.val x := by
  induction j with
  | zero => simp [vOne]
  | succ j ih => rw [pow_succ, V.val_mul _ _ (pow_ne_zero _ hx) hx, ih]; push_cast; ring

lemma cZero {d : ℕ} (a : Fin d → K) : polyCoeff a 0 = 1 := by
  cases d <;> simp [polyCoeff]

lemma cSucc {d : ℕ} (a : Fin (d + 1) → K) (j : ℕ) :
    polyCoeff a (j + 1) = polyCoeff (Fin.init a) (j + 1) -
      a (Fin.last d) * polyCoeff (Fin.init a) j := by
  simp [polyCoeff]

lemma cOut {d : ℕ} (a : Fin d → K) (j : ℕ) (h : d < j) : polyCoeff a j = 0 := by
  induction d generalizing j with
  | zero => simp [polyCoeff, Nat.ne_of_gt h]
  | succ d ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [cSucc, ih _ _ (by omega), ih _ _ (by omega), mul_zero, sub_zero]

lemma evalSplit {d : ℕ} (a : Fin d → K) (x : K) :
    polyEval (polyCoeff a) d x = ∏ t, (1 - a t * x) := by
  induction d with
  | zero => simp [polyEval, Fin.sum_univ_succ, cZero]
  | succ d ih =>
    rw [Fin.prod_univ_castSucc]
    change polyEval (polyCoeff a) (d + 1) x =
      (∏ t, (1 - Fin.init a t * x)) * (1 - a (Fin.last d) * x)
    rw [← ih (Fin.init a)]
    let b := polyCoeff (Fin.init a)
    rw [polyEval, Fin.sum_univ_succ]
    simp only [Fin.val_zero, cZero, pow_zero, mul_one, Fin.val_succ, cSucc, pow_succ,
      sub_mul, Finset.sum_sub_distrib]
    change 1 + ((∑ i : Fin (d + 1), b (i.val + 1) * (x ^ i.val * x)) -
      ∑ i : Fin (d + 1), (a (Fin.last d) * b i.val) * (x ^ i.val * x)) = _
    have h : 1 + (∑ i : Fin (d + 1), b (i.val + 1) * (x ^ i.val * x)) =
        polyEval b d x := by
      unfold polyEval
      conv_rhs => rw [Fin.sum_univ_succ]
      rw [Fin.sum_univ_castSucc]
      simp [b, cOut _ _ (Nat.lt_succ_self d), pow_succ, cZero]
    have hb : (∑ i : Fin (d + 1), (a (Fin.last d) * b i.val) * (x ^ i.val * x)) =
        polyEval b d x * (a (Fin.last d) * x) := by
      rw [polyEval, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hb, ← add_sub_assoc, h]
    ring

def pref {d : ℕ} (a : Fin d → K) (j : ℕ) : ℤ :=
  ∑ t : Fin d, if t.val < j then V.val (a t) else 0

lemma prefLast {d : ℕ} (a : Fin (d + 1) → K) (j : ℕ) :
    pref V a j = pref V (Fin.init a) j + if d < j then V.val (a (Fin.last d)) else 0 := by
  unfold pref
  rw [Fin.sum_univ_castSucc]
  rfl

lemma prefStep {d : ℕ} (a : Fin d → K) (j : ℕ) (hj : j < d) :
    pref V a (j + 1) = pref V a j + V.val (a ⟨j, hj⟩) := by
  classical
  unfold pref
  have he : (∑ t : Fin d, if t = ⟨j, hj⟩ then V.val (a t) else 0) = V.val (a ⟨j, hj⟩) := by
    simp
  rw [← he, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t.val = j
  · have he : t = (⟨j, hj⟩ : Fin d) := Fin.ext ht
    subst t
    simp
  · have he : t ≠ (⟨j, hj⟩ : Fin d) := fun e => ht (congrArg Fin.val e)
    have hh : t.val < j + 1 ↔ t.val < j := by omega
    simp [hh, he, Ne.symm he]

lemma coeffBounds {d : ℕ} (a : Fin d → K) (hn : ∀ t, a t ≠ 0)
    (hm : Monotone (fun t => V.val (a t))) (j : ℕ) (hj : j ≤ d) :
    (polyCoeff a j ≠ 0 → pref V a j ≤ V.val (polyCoeff a j)) ∧
    ((∀ l r : Fin d, l.val < j → j ≤ r.val → V.val (a l) < V.val (a r)) →
      polyCoeff a j ≠ 0 ∧ V.val (polyCoeff a j) = pref V a j) := by
  induction d generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst j
    simp [pref, cZero, vOne]
  | succ d ih =>
    cases j with
    | zero => simp [pref, cZero, vOne]
    | succ j =>
      let b := Fin.init a
      have hb : ∀ t, b t ≠ 0 := fun t => hn t.castSucc
      have hbm : Monotone (fun t => V.val (b t)) := fun l r h => hm (show l.castSucc ≤ r.castSucc from h)
      have hjd : j ≤ d := by omega
      have hB := ih b hb hbm j hjd
      let y := -(a (Fin.last d) * polyCoeff b j)
      have hy : y ≠ 0 → V.val y = V.val (a (Fin.last d)) + V.val (polyCoeff b j) := by
        intro h
        have hc : polyCoeff b j ≠ 0 := by intro e; simp [y, e] at h
        exact (vNeg V _).trans (V.val_mul _ _ (hn _) hc)
      have hyb : y ≠ 0 → pref V b j + V.val (a (Fin.last d)) ≤ V.val y := by
        intro h
        have hc : polyCoeff b j ≠ 0 := by intro e; simp [y, e] at h
        rw [hy h]
        linarith [hB.1 hc]
      rw [cSucc, sub_eq_add_neg]
      change (_ → pref V a (j + 1) ≤ V.val (polyCoeff b (j + 1) + y)) ∧
        (_ → polyCoeff b (j + 1) + y ≠ 0 ∧ V.val (polyCoeff b (j + 1) + y) = pref V a (j + 1))
      by_cases htop : j = d
      · subst j
        rw [cOut b _ (Nat.lt_succ_self d), zero_add, prefLast, if_pos (Nat.lt_succ_self d)]
        have hp : pref V b (d + 1) = pref V b d := by
          simp [pref, fun t : Fin d => t.isLt, fun t : Fin d => t.isLt.trans (Nat.lt_succ_self d)]
        rw [hp]
        refine ⟨hyb, fun _ => ?_⟩
        have h := hB.2 (fun _ r _ hr => (Nat.not_le_of_gt r.isLt hr).elim)
        have hne : y ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (hn _) h.1)
        exact ⟨hne, by rw [hy hne, h.2, add_comm]⟩
      · have hlt : j < d := by omega
        have hA := ih b hb hbm (j + 1) (by omega)
        have hp : pref V a (j + 1) = pref V b (j + 1) := by rw [prefLast, if_neg (by omega), add_zero]
        rw [hp]
        have hs := prefStep V b j hlt
        have hlast : V.val (b ⟨j, hlt⟩) ≤ V.val (a (Fin.last d)) := hm (show (⟨j, hlt⟩ : Fin d).castSucc ≤ Fin.last d from hjd)
        refine ⟨vGe V _ _ _ hA.1 (fun h => by rw [hs]; linarith [hyb h]), fun cut => ?_⟩
        have ha := hA.2 (fun l r hl hr => cut l.castSucc r.castSucc hl hr)
        have hh : V.val (b ⟨j, hlt⟩) < V.val (a (Fin.last d)) :=
          cut (⟨j, hlt⟩ : Fin d).castSucc (Fin.last d) (by simp) (by simpa using Nat.succ_le_of_lt hlt)
        obtain ⟨hne, hv⟩ := vStrict V _ y ha.1 (fun h => by rw [ha.2, hs]; linarith [hyb h])
        exact ⟨hne, hv.trans ha.2⟩

lemma cutIndex {d : ℕ} (p : Fin d → Prop) [DecidablePred p]
    (hm : ∀ l r, l ≤ r → p r → p l) (t : Fin d) :
    t.val < (Finset.univ.filter p).card ↔ p t := by
  constructor
  · intro ht
    by_contra hn
    have hs : Finset.univ.filter p ⊆ Finset.Iio t := by
      intro r hr
      apply Finset.mem_Iio.mpr
      exact lt_of_not_ge (fun h => hn (hm t r h (Finset.mem_filter.mp hr).2))
    have hc := Finset.card_le_card hs
    rw [Fin.card_Iio] at hc
    omega
  · intro ht
    have hs : Finset.Iic t ⊆ Finset.univ.filter p := by
      intro r hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm r t (Finset.mem_Iic.mp hr) ht⟩
    have hc := Finset.card_le_card hs
    rw [Fin.card_Iic] at hc
    omega

lemma prefWeight {d : ℕ} (a : Fin d → K) (j : ℕ) (hj : j ≤ d) (μ : ℤ) :
    pref V a j - (j : ℤ) * μ = ∑ t : Fin d, if t.val < j then V.val (a t) - μ else 0 := by
  have hc : (Finset.univ.filter fun t : Fin d => t.val < j).card = j := by
    by_cases h : j < d
    · have hs : (Finset.univ.filter fun t : Fin d => t.val < j) = Finset.Iio ⟨j, h⟩ := by
        ext t
        simp [Fin.lt_def]
      rw [hs, Fin.card_Iio]
    · have hs : (Finset.univ.filter fun t : Fin d => t.val < j) = Finset.univ := by
        ext t
        have ht := t.isLt
        simp [show t.val < j by omega]
      rw [hs]
      simpa using (show d = j by omega)
  unfold pref
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_sub_distrib, Finset.sum_const, hc, nsmul_eq_mul]

lemma evalAtZero (a : ℕ → K) (d : ℕ) : polyEval a d 0 = a 0 := by
  rw [polyEval, Fin.sum_univ_succ]
  simp [pow_succ]

end OMA.P_mo_481106

open OMA.P_mo_481106

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_481106.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ V a d r ha hr
    have hnr : r ≠ 0 := by
      intro e
      subst r
      rw [evalAtZero, ha] at hr
      exact one_ne_zero hr
    refine ⟨hnr, ?_⟩
    let s := Finset.univ.filter (fun i : Fin (d + 1) => a i.val ≠ 0)
    let f := fun i : Fin (d + 1) => V.val (a i.val) + (i.val : ℤ) * V.val r
    let g := fun i : Fin (d + 1) => a i.val * r ^ i.val
    have hs : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ha]⟩⟩
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s f hs
    have hia := (Finset.mem_filter.mp hi).2
    have hval : ∀ j, a j.val ≠ 0 → V.val (g j) = f j := fun j h => by
      dsimp [g, f]
      rw [V.val_mul _ _ h (pow_ne_zero _ hnr), vPow V _ hnr]
    by_contra hnone
    have hstrict : ∀ j ∈ (Finset.univ.erase i), g j ≠ 0 → V.val (g i) + 1 ≤ V.val (g j) := by
      intro j hj hg
      have hja : a j.val ≠ 0 := left_ne_zero_of_mul hg
      have hle := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hja⟩)
      have hne : f i ≠ f j := fun he => hnone ⟨i, j, Ne.symm (Finset.ne_of_mem_erase hj),
        hia, hja, he, fun t ht => hmin t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)⟩
      rw [hval i hia, hval j hja]
      omega
    have hv := vSum V _ g (V.val (g i) + 1) hstrict
    have hn := (vStrict V (g i) _ (mul_ne_zero hia (pow_ne_zero _ hnr))
      (fun h => by have := hv h; omega)).1
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hn
    exact hn hr
  · intro K _ V d a hn hm
    have h := fun j hj => coeffBounds V a hn hm j hj
    refine ⟨evalSplit a, cZero a, fun j hj => (h j hj).1, ?_, ?_⟩
    · intro j hj hv
      apply (h j hj).2
      intro l r hl hr
      rcases hv with he | he | ⟨h₁, h₂, hh⟩
      · omega
      · have := r.isLt
        omega
      · exact (hm l ⟨j - 1, h₁⟩ (Nat.le_pred_of_lt hl)).trans_lt
          (hh.trans_le (hm ⟨j, h₂⟩ r hr))
    · intro μ
      dsimp only
      let S := Finset.univ.filter (fun t : Fin d => V.val (a t) < μ)
      let T := Finset.univ.filter (fun t : Fin d => V.val (a t) ≤ μ)
      have hs : ∀ t : Fin d, t.val < S.card ↔ V.val (a t) < μ :=
        cutIndex _ (fun l r hl hr => (hm l r hl).trans_lt hr)
      have ht : ∀ t : Fin d, t.val < T.card ↔ V.val (a t) ≤ μ :=
        cutIndex _ (fun l r hl hr => (hm l r hl).trans hr)
      have hst : S ⊆ T := fun t hh => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hh).2.le⟩
      have hS := Finset.card_le_card hst
      have hT : T.card ≤ d := by simpa [T] using Finset.card_filter_le (Finset.univ : Finset (Fin d)) (fun t => V.val (a t) ≤ μ)
      have hc : T.card - S.card = (Finset.univ.filter fun t : Fin d => V.val (a t) = μ).card := by
        rw [← Finset.card_sdiff_of_subset hst]
        congr 1
        ext t
        simp [S, T]
        omega
      have h₁ := (h S.card (hS.trans hT)).2 (fun l r hl hr =>
        (hs l |>.mp hl).trans_le (le_of_not_gt (fun he => Nat.not_lt_of_ge hr ((hs r).mpr he))))
      have h₂ := (h T.card hT).2 (fun l r hl hr =>
        (ht l |>.mp hl).trans_lt (lt_of_not_ge (fun he => Nat.not_lt_of_ge hr ((ht r).mpr he))))
      refine ⟨hS, hT, hc, h₁.1, h₂.1, ?_, ?_⟩
      · rw [h₂.2, h₁.2, Nat.cast_sub hS]
        have he : pref V a T.card - (T.card : ℤ) * μ =
            pref V a S.card - (S.card : ℤ) * μ := by
          rw [prefWeight V a _ hT, prefWeight V a _ (hS.trans hT)]
          apply Finset.sum_congr rfl
          intro t _
          simp only [hs, ht]
          split_ifs <;> omega
        linarith
      · intro j hj hjn
        rw [h₁.2]
        have he : pref V a S.card - (S.card : ℤ) * μ ≤ pref V a j - (j : ℤ) * μ := by
          rw [prefWeight V a _ (hS.trans hT), prefWeight V a _ hj]
          apply Finset.sum_le_sum
          intro t _
          simp only [hs]
          split_ifs <;> omega
        linarith [(h j hj).1 hjn]
  · intro K _ V u m hu hm N x hx
    rcases hx with rfl | hx
    · simp [evalAtZero, hu, vOne]
    by_cases hnx : x = 0
    · subst x
      simp [evalAtZero, hu, vOne]
    let f := fun i : Fin N => u (i.val + 1) * x ^ (i.val + 1)
    have hterm : ∀ i ∈ Finset.univ, f i ≠ 0 → 1 ≤ V.val (f i) := by
      intro i _ hi
      have h := left_ne_zero_of_mul hi
      have hv := hm (i.val + 1) (by omega) h
      have hp := mul_nonneg (show 0 ≤ (↑(i.val + 1) : ℤ) by positivity)
        (show 0 ≤ V.val x + m by omega)
      dsimp [f]
      rw [V.val_mul _ _ h (pow_ne_zero _ hnx), vPow V _ hnx]
      nlinarith
    have hh := vSum V Finset.univ f 1 hterm
    rw [polyEval, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, hu, mul_one, Fin.val_succ]
    change 1 + (∑ i, f i) ≠ 0 ∧ V.val (1 + ∑ i, f i) = 0
    simpa only [vOne V] using vStrict V 1 _ one_ne_zero (fun h => by rw [vOne]; have := hh h; omega)
  · intro K _ V p a _ _ ha
    have h := (coeffBounds V (fun _ : Fin p => a) (fun _ => ha) (fun _ _ _ => le_rfl) p le_rfl).2
      (fun _ r _ hr => (Nat.not_le_of_gt r.isLt hr).elim)
    exact ⟨cZero _, h.1, by simpa [pref, fun t : Fin p => t.isLt, nsmul_eq_mul] using h.2⟩
