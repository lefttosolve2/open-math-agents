import OMAStatements.S_mo_268507
import Mathlib

-- Problem: mo-268507
-- Upstream: https://mathoverflow.net/questions/268507
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_268507
open OMA.S_mo_268507 MeasureTheory

lemma v_cont (v : V) : Continuous v.1 := v.2.1.continuous

lemma l_apply (a : ℝ) (v : V) (x : ℝ) :
    (L a v).1 x = v.1 (x + a) - v.1 x := rfl

lemma l_comm (a b : ℝ) (v : V) : L a (L b v) = L b (L a v) := by
  apply Subtype.ext
  funext x
  simp only [l_apply]
  rw [show x + a + b = x + b + a by ring]
  ring

lemma pair_sym (v w : V) : pairing v w = pairing w v := by
  unfold pairing
  congr 1
  funext x
  ring

lemma pair_sub_left (v w z : V) :
    pairing (v - w) z = pairing v z - pairing w z := by
  change (∫ x in (0 : ℝ)..1, (v.1 x - w.1 x) * z.1 x) = _
  simp only [sub_mul]
  have h1 : IntervalIntegrable (fun x => v.1 x * z.1 x) volume 0 1 :=
    ((v_cont v).mul (v_cont z)).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun x => w.1 x * z.1 x) volume 0 1 :=
    ((v_cont w).mul (v_cont z)).intervalIntegrable 0 1
  exact intervalIntegral.integral_sub h1 h2

lemma pair_sub_right (v w z : V) :
    pairing v (w - z) = pairing v w - pairing v z := by
  rw [pair_sym v (w - z), pair_sub_left, pair_sym w v, pair_sym z v]

lemma pair_add_right (v w z : V) :
    pairing v (w + z) = pairing v w + pairing v z := by
  change (∫ x in (0 : ℝ)..1, v.1 x * (w.1 x + z.1 x)) = _
  simp only [mul_add]
  have h1 : IntervalIntegrable (fun x => v.1 x * w.1 x) volume 0 1 :=
    ((v_cont v).mul (v_cont w)).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun x => v.1 x * z.1 x) volume 0 1 :=
    ((v_cont v).mul (v_cont z)).intervalIntegrable 0 1
  exact intervalIntegral.integral_add h1 h2

lemma pair_zero (v : V) : pairing v 0 = 0 := by
  change (∫ x in (0 : ℝ)..1, v.1 x * 0) = 0
  simp

lemma pair_neg (v w : V) : pairing v (-w) = -pairing v w := by
  rw [← zero_sub w, pair_sub_right, pair_zero, zero_sub]

lemma pair_sum {ι : Type*} (s : Finset ι) (v : V) (f : ι → V) :
    pairing v (∑ i ∈ s, f i) = ∑ i ∈ s, pairing v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pair_zero]
  | insert i s hi ih => simp [Finset.sum_insert hi, pair_add_right, ih]

lemma pair_shift (a : ℝ) (v w : V) :
    pairing (shift a v) w = pairing v (shift (-a) w) := by
  let h : ℝ → ℝ := fun x => v.1 x * w.1 (x + -a)
  have hp : Function.Periodic h 1 := by
    intro x
    change v.1 (x + 1) * w.1 (x + 1 + -a) = v.1 x * w.1 (x + -a)
    rw [v.2.2.1 x, show x + 1 + -a = x + -a + 1 by ring, w.2.2.1 (x + -a)]
  change (∫ x in (0 : ℝ)..1, v.1 (x + a) * w.1 x) = _
  have he : (fun x => v.1 (x + a) * w.1 x) = fun x => h (x + a) := by
    funext x
    dsimp [h]
    rw [show x + a + -a = x by ring]
  rw [he, intervalIntegral.integral_comp_add_right]
  change (∫ x in (0 : ℝ) + a..1 + a, h x) = ∫ x in (0 : ℝ)..1, h x
  simpa only [zero_add, add_comm 1 a] using hp.intervalIntegral_add_eq a 0

lemma pair_l (a : ℝ) (v w : V) :
    pairing (L a v) w = pairing v (L (-a) w) := by
  change pairing (shift a v - v) w = pairing v (shift (-a) w - w)
  rw [pair_sub_left, pair_sub_right, pair_shift]

lemma adjA (n : ℕ) (α : Fin n → ℝ) (v : V) (w : Fin n → V) :
    (∑ i, pairing (A α v i) (w i)) = pairing v (Astar α w) := by
  simp only [A, Astar, pair_sum, pair_l]

lemma adjB (n : ℕ) (α : Fin n → ℝ) (w : Fin n → V) (z : Fin n → Fin n → V)
    (hz : Alternating z) :
    (1 / 2 : ℝ) * (∑ i, ∑ j, pairing (B α w i j) (z i j)) =
      ∑ j, pairing (w j) (Bstar α z j) := by
  simp only [B, Bstar, pair_sub_left, pair_l, pair_sum, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i j => pairing (w j) (L (-α i) (z i j)))]
  have he : (∑ i, ∑ j, pairing (w i) (L (-α j) (z i j))) =
      -(∑ i, ∑ j, pairing (w i) (L (-α j) (z j i))) := by
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hz j i, map_neg, pair_neg]
  rw [he]
  ring

lemma m_sum {n : ℕ} (α : Fin n → ℝ) (v : V) :
    M α v = ∑ i, L (-α i) (L (α i) v) := rfl

lemma m_comm {n : ℕ} (α : Fin n → ℝ) (b : ℝ) (v : V) :
    M α (L b v) = L b (M α v) := by
  simp only [m_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [l_comm (α i) b, l_comm (-α i) b]

lemma m_zero {n : ℕ} (α : Fin n → ℝ) : M α 0 = 0 := by
  simp [m_sum]

lemma m_sub {n : ℕ} (α : Fin n → ℝ) (v w : V) :
    M α (v - w) = M α v - M α w := by
  simp [m_sum, map_sub, Finset.sum_sub_distrib]

lemma m_add {n : ℕ} (α : Fin n → ℝ) (v w : V) :
    M α (v + w) = M α v + M α w := by
  simp [m_sum, map_add, Finset.sum_add_distrib]

lemma ker_l {n : ℕ} {α : Fin n → ℝ} (hm : Function.Injective (M α))
    (v : V) (hv : ∀ i, L (α i) v = 0) : v = 0 := by
  apply hm
  simp [m_sum, hv]

lemma b_a {n : ℕ} (α : Fin n → ℝ) (v : V) : B α (A α v) = 0 := by
  funext i j
  change L (α i) (L (α j) v) - L (α j) (L (α i) v) = 0
  rw [l_comm, sub_self]

lemma b_alt {n : ℕ} (α : Fin n → ℝ) (w : Fin n → V) :
    Alternating (B α w) := by
  intro i j
  simp only [B, neg_sub]

lemma b_closed {n : ℕ} (α : Fin n → ℝ) (w : Fin n → V) :
    Closed α (B α w) := by
  intro i j k
  simp only [B, map_sub]
  rw [l_comm (α j) (α i), l_comm (α k) (α i), l_comm (α k) (α j)]
  abel

lemma closed_alt {n : ℕ} {α : Fin n → ℝ} (hm : Function.Injective (M α))
    {z : Fin n → Fin n → V} (hz : Closed α z) : Alternating z := by
  intro i j
  have h : z j i + z i j = 0 := by
    apply ker_l hm
    intro k
    have h1 := hz i j k
    have h2 := hz j i k
    rw [map_add]
    calc
      _ = (L (α i) (z j k) - L (α j) (z i k) + L (α k) (z i j)) +
        (L (α j) (z i k) - L (α i) (z j k) + L (α k) (z j i)) := by abel
      _ = 0 := by rw [h1, h2, add_zero]
  exact eq_neg_of_add_eq_zero_left h

lemma residual {n : ℕ} (α : Fin n → ℝ) (w : Fin n → V) (j : Fin n) :
    M α (w j) - A α (Astar α w) j = Bstar α (B α w) j := by
  simp only [m_sum, A, Astar, Bstar, B, map_sum, map_sub, Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact l_comm _ _ _

lemma closed_rec {n : ℕ} (α : Fin n → ℝ) (z : Fin n → Fin n → V)
    (hz : Closed α z) (j k : Fin n) :
    B α (Bstar α z) j k = M α (z j k) := by
  simp only [B, Bstar, m_sum, map_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [l_comm (α j) (-α i), l_comm (α k) (-α i), ← map_sub]
  congr 1
  have h := hz i j k
  calc
    _ = L (α i) (z j k) -
        (L (α i) (z j k) - L (α j) (z i k) + L (α k) (z i j)) := by abel
    _ = _ := by rw [h, sub_zero]


lemma exactA {n : ℕ} (α : Fin n → ℝ) (hm : Function.Bijective (M α)) (g : Fin n → V) :
    (∃ v : V, A α v = g) ↔ B α g = 0 := by
  constructor
  · rintro ⟨v, rfl⟩
    exact b_a α v
  · intro hg
    classical
    choose w hw using fun i => hm.2 (g i)
    have hb : B α w = 0 := by
      funext i j
      apply hm.1
      simp only [B, m_sub, m_comm, hw, Pi.zero_apply, m_zero]
      exact congrFun (congrFun hg i) j
    refine ⟨Astar α w, ?_⟩
    funext j
    have h := residual α w j
    rw [hw, hb] at h
    have hzero : Bstar α (0 : Fin n → Fin n → V) j = 0 := by
      simp [Bstar]
    rw [hzero] at h
    exact (sub_eq_zero.mp h).symm

lemma exactB {n : ℕ} (α : Fin n → ℝ) (hm : Function.Bijective (M α))
    (z : Fin n → Fin n → V) :
    (∃ w : Fin n → V, B α w = z) ↔ Closed α z := by
  constructor
  · rintro ⟨w, rfl⟩
    exact b_closed α w
  · intro hz
    classical
    choose y hy using fun j k => hm.2 (z j k)
    have hc : Closed α y := by
      intro i j k
      apply hm.1
      simp only [m_add, m_sub, m_comm, hy, m_zero]
      exact hz i j k
    refine ⟨Bstar α y, ?_⟩
    funext j k
    rw [closed_rec α y hc, hy]

lemma closed_small {n : ℕ} (α : Fin n → ℝ) (hn : n ≤ 2)
    (z : Fin n → Fin n → V) (hz : Alternating z) : Closed α z := by
  have hd (i : Fin n) : z i i = 0 := by
    have h := hz i i
    apply Subtype.ext
    funext x
    have he := congrArg (fun v : V => v.1 x) h
    change (z i i).1 x = -((z i i).1 x) at he
    change (z i i).1 x = 0
    linarith
  intro i j k
  have h : i = j ∨ j = k ∨ i = k := by
    by_contra! h
    have hij : i.val ≠ j.val := fun he => h.1 (Fin.ext he)
    have hjk : j.val ≠ k.val := fun he => h.2.1 (Fin.ext he)
    have hik : i.val ≠ k.val := fun he => h.2.2 (Fin.ext he)
    omega
  rcases h with rfl | rfl | rfl
  · simp [hd]
  · simp [hd]
  · rw [hd, map_zero, sub_zero, hz i j, map_neg, neg_add_cancel]

lemma v_nonzero : ∃ v : V, v ≠ 0 := by
  let v : V := ⟨fun x => Real.cos (2 * Real.pi * x), by
    refine ⟨Real.contDiff_cos.comp (contDiff_const.mul contDiff_id), ?_, ?_⟩
    · intro x
      change Real.cos (2 * Real.pi * (x + 1)) = Real.cos (2 * Real.pi * x)
      rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring,
        Real.cos_add_two_pi]
    · unfold mean
      rw [intervalIntegral.integral_comp_mul_left Real.cos (by positivity : 2 * Real.pi ≠ 0)]
      simp [integral_cos, Real.sin_two_pi]⟩
  refine ⟨v, ?_⟩
  intro h
  have he := congrArg (fun w : V => w.1 0) h
  change Real.cos (2 * Real.pi * 0) = 0 at he
  simp at he

lemma other_two {n : ℕ} (hn : 2 < n) (i : Fin n) :
    ∃ j k : Fin n, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  let p : Fin n := ⟨0, by omega⟩
  let q : Fin n := ⟨1, by omega⟩
  let r : Fin n := ⟨2, by omega⟩
  have hpq : p ≠ q := by
    intro h
    have he := congrArg Fin.val h
    simp [p, q] at he
  have hpr : p ≠ r := by
    intro h
    have he := congrArg Fin.val h
    simp [p, r] at he
  have hqr : q ≠ r := by
    intro h
    have he := congrArg Fin.val h
    simp [q, r] at he
  by_cases hip : i = p
  · subst i
    exact ⟨q, r, hpq, hpr, hqr⟩
  by_cases hiq : i = q
  · subst i
    exact ⟨p, r, hpq.symm, hqr, hpr⟩
  exact ⟨p, q, hip, hiq, hpq⟩

lemma onto_alt {n : ℕ} (α : Fin n → ℝ) (hm : Function.Bijective (M α)) :
    (∀ z : Fin n → Fin n → V, Alternating z → ∃ w : Fin n → V, B α w = z) ↔ n ≤ 2 := by
  classical
  constructor
  · intro h
    by_contra! hn
    obtain ⟨v, hv⟩ := v_nonzero
    have hL : ∃ i, L (α i) v ≠ 0 := by
      by_contra! hc
      exact hv (ker_l hm.1 v hc)
    obtain ⟨i, hi⟩ := hL
    obtain ⟨j, k, hij, hik, hjk⟩ := other_two hn i
    let z : Fin n → Fin n → V := fun p q =>
      (if p = j ∧ q = k then v else 0) - (if p = k ∧ q = j then v else 0)
    have hz : Alternating z := by
      intro p q
      simp only [z, neg_sub]
      congr 1 <;> simp [and_comm]
    obtain ⟨w, hw⟩ := h z hz
    have hc := (exactB α hm z).mp ⟨w, hw⟩ i j k
    simp [z, hij, hik, hjk, hjk.symm] at hc
    exact hi hc
  · intro hn z hz
    exact (exactB α hm z).mpr (closed_small α hn z hz)


lemma conj_zero (u : CircleDeg1Liftˣ) (f : CircleDeg1Lift) (a : ℝ)
    (hf : Continuous f) (ha : f.translationNumber = a) :
    ∃ x, displacement (conjugated u f) a x = 0 := by
  have hu : Continuous (fun x : ℝ => u x) := (CircleDeg1Lift.toOrderIso u).continuous
  have hui : Continuous (fun x : ℝ => (u⁻¹ : CircleDeg1Liftˣ) x) :=
    (CircleDeg1Lift.toOrderIso u⁻¹).continuous
  have hg : Continuous (conjugated u f) := by
    change Continuous (fun x : ℝ => (u⁻¹ : CircleDeg1Liftˣ) (f (u x)))
    exact hui.comp (hf.comp hu)
  obtain ⟨x, hx⟩ := (conjugated u f).exists_eq_add_translationNumber hg
  have hnum : (conjugated u f).translationNumber = a := by
    unfold conjugated
    rw [CircleDeg1Lift.translationNumber_conj_eq', ha]
  rw [hnum] at hx
  refine ⟨x, ?_⟩
  unfold displacement
  linarith

lemma centered_bound (d : ℝ → ℝ) (h0 : ∃ x, d x = 0) (c e : ℝ)
    (h : ∀ x, |d x - c| ≤ e) (x : ℝ) : |d x| ≤ 2 * e := by
  obtain ⟨x0, hx0⟩ := h0
  have hc := h x0
  rw [hx0, zero_sub, abs_neg] at hc
  calc
    |d x| = |(d x - c) + c| := by rw [sub_add_cancel]
    _ ≤ |d x - c| + |c| := abs_add_le _ _
    _ ≤ 2 * e := by linarith [h x]

lemma conj_identity (u : CircleDeg1Liftˣ) (f : CircleDeg1Lift) (a x : ℝ) :
    displacement (conjugated u f) a x +
      (correction u ((conjugated u f) x) - correction u (x + a)) =
    (displacement f a (u x) - displacement f a x) +
      (displacement f a x - (correction u (x + a) - correction u x)) := by
  have h : (u : CircleDeg1Lift) ((conjugated u f) x) = f (u x) := by
    change u ((u⁻¹ : CircleDeg1Liftˣ) (f (u x))) = f (u x)
    exact CircleDeg1Lift.units_apply_inv_apply u _
  unfold displacement correction
  change (conjugated u f) x - x - a +
      ((u : CircleDeg1Lift) ((conjugated u f) x) - (conjugated u f) x -
      ((u : CircleDeg1Lift) (x + a) - (x + a))) =
    (f ((u : CircleDeg1Lift) x) - (u : CircleDeg1Lift) x - a - (f x - x - a)) +
      (f x - x - a - ((u : CircleDeg1Lift) (x + a) - (x + a) -
      ((u : CircleDeg1Lift) x - x)))
  rw [h]
  ring

lemma conj_bound (u : CircleDeg1Liftˣ) (f : CircleDeg1Lift) (a : ℝ)
    (hzero : ∃ x, displacement (conjugated u f) a x = 0) (c e t : ℝ)
    (he : ∀ x, |displacement f a x - (correction u (x + a) - correction u x) - c| ≤ e)
    (ht : ∀ x, |displacement f a (u x) - displacement f a x| ≤ t)
    (hl : ∀ x y, |correction u x - correction u y| ≤ (1 / 4 : ℝ) * |x - y|) :
    ∀ x, |displacement (conjugated u f) a x| ≤ 4 * (e + t) := by
  let d : ℝ → ℝ := displacement (conjugated u f) a
  let r : ℝ → ℝ := fun x => correction u ((conjugated u f) x) - correction u (x + a)
  have hsum (x : ℝ) : |d x + r x - c| ≤ e + t := by
    calc
      _ = |(displacement f a (u x) - displacement f a x) +
        (displacement f a x - (correction u (x + a) - correction u x) - c)| := by
        change |displacement (conjugated u f) a x +
          (correction u ((conjugated u f) x) - correction u (x + a)) - c| = _
        rw [conj_identity]
        congr 1
        ring
      _ ≤ |displacement f a (u x) - displacement f a x| +
        |displacement f a x - (correction u (x + a) - correction u x) - c| :=
        abs_add_le _ _
      _ ≤ _ := by linarith [he x, ht x]
  have hr (x : ℝ) : |r x| ≤ (1 / 4 : ℝ) * |d x| := by
    change |correction u ((conjugated u f) x) - correction u (x + a)| ≤ _
    have h := hl ((conjugated u f) x) (x + a)
    rwa [show (conjugated u f) x - (x + a) = d x by dsimp [d, displacement]; ring] at h
  obtain ⟨x0, hx0⟩ := hzero
  have hd0 : d x0 = 0 := hx0
  have hr0 : r x0 = 0 := by
    have h := hr x0
    rw [hd0, abs_zero, mul_zero] at h
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  have hc : |c| ≤ e + t := by simpa [hd0, hr0] using hsum x0
  intro x
  have hbound : |d x + r x| ≤ 2 * (e + t) := by
    calc
      _ = |(d x + r x - c) + c| := by rw [sub_add_cancel]
      _ ≤ |d x + r x - c| + |c| := abs_add_le _ _
      _ ≤ _ := by linarith [hsum x]
  have hmain : |d x| ≤ 2 * (e + t) + (1 / 4 : ℝ) * |d x| := by
    calc
      _ = |(d x + r x) - r x| := by rw [add_sub_cancel_right]
      _ ≤ |d x + r x| + |r x| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (d x + r x) (-r x)
      _ ≤ _ := add_le_add hbound (hr x)
  change |d x| ≤ _
  linarith [abs_nonneg c]

end OMA.Aux_mo_268507

open OMA.S_mo_268507 OMA.Aux_mo_268507 in
theorem OMA.solution : type_of% @OMA.S_mo_268507.main := by
  refine ⟨adjA, adjB, ?_, ?_⟩
  · intro n α hm
    refine ⟨?_, exactA α hm, ?_, b_alt α, exactB α hm, onto_alt α hm⟩
    · intro v w h
      exact hm.1 (congrArg (Astar α) h)
    · intro g w hw i
      rw [← hw i]
      exact residual α w i
  · intro u f a hf ha
    have hz := conj_zero u f a hf ha
    exact ⟨hz, centered_bound _ hz, conj_bound u f a hz⟩
