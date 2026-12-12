import OMAReductions.R_mo_480537_R1
import Mathlib

-- Reduction mo-480537.R1.H2.R1
-- Credit: @neurofoo

/-!
# Complementary factors in the large-square tail

Put D = y^(1/(1+θ)) and group the incidences n = m d² by m.
Only one d per m has to survive. If there is more than one root,
the largest root t and the smallest root u satisfy
(card − 1) m t ≤ m (t² − u²) ≤ y < t², so m < t.
The cost of all but the largest root is at most y m^(θ−2).

For x ≤ D³, each m ≤ D and t ≤ D√D / √m. Summing this bound
with the inequality t^θ ≤ t D^(θ−1) costs at most 2y.
This leaves only x > D³, with one witness per complementary factor.
-/

namespace OMA.R_mo_480537_R1_H2_R1
open Finset
open scoped BigOperators

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a013937.lean#L2239-L2264 (via LTS Wiki)
lemma sum_rpow_neg_half_le (K : ℕ) :
    ∑ h ∈ Icc 1 K, (h : ℝ) ^ (-(1 : ℝ) / 2) ≤ 2 * (K : ℝ) ^ ((1 : ℝ) / 2) := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hsplit : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    set a : ℝ := ((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2)
    set b : ℝ := (k : ℝ) ^ ((1 : ℝ) / 2)
    have ha_pos : 0 < a := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) _
    have hb_nn : 0 ≤ b := Real.rpow_nonneg (Nat.cast_nonneg k) _
    have ha2 : a ^ 2 = ((k + 1 : ℕ) : ℝ) := by
      dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    have hb2 : b ^ 2 = (k : ℝ) := by
      dsimp [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    have hdiff : a ^ 2 - b ^ 2 = 1 := by rw [ha2, hb2]; push_cast; ring
    have hba : b ≤ a := by nlinarith
    have hstep : ((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) ≤ 2 * a - 2 * b := by
      have hinv : ((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) = a⁻¹ := by
        dsimp [a]; rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg (Nat.cast_nonneg _)]
      rw [hinv]
      have hmul : (2 * a - 2 * b) * a ≥ 1 := by nlinarith
      have := (inv_le_iff_one_le_mul₀' ha_pos).mpr (by linarith : 1 ≤ a * (2 * a - 2 * b))
      exact this
    linarith

private lemma power_linear {θ a b : ℝ} (ht : θ < 1) (ha : 0 < a) (hab : a ≤ b) :
    b ^ θ ≤ b * a ^ (θ - 1) := by
  have hb := ha.trans_le hab
  calc
    b ^ θ = b * b ^ (θ-1) := by
      conv_lhs => rw [show θ = 1+(θ-1) by ring]
      rw [Real.rpow_add hb, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ha hab (by linarith)) hb.le

set_option maxHeartbeats 800000 in
/-- All repetitions of the same cofactor have a summable total cost. -/
private lemma repetitions {θ x y D : ℝ} (ht : 0 < θ) (ht1 : θ < 1)
    (hy : 0 < y) (hyD : y ≤ D^2) (hD : 0 < D)
    (m : ℕ) (hm : 0 < m) (s : Finset ℕ) (t : ℕ) (mem : t ∈ s)
    (top : ∀ d ∈ s, d ≤ t)
    (bounds : ∀ d ∈ s, D < (d : ℝ) ∧ x-y < (m : ℝ)*(d : ℝ)^2 ∧ (m : ℝ)*(d : ℝ)^2 ≤ x) :
    ∑ d ∈ s, (d : ℝ)^θ ≤ (t : ℝ)^θ + y * (m : ℝ)^(θ-2) := by
  let u := s.min' ⟨t, mem⟩
  have hu : u ∈ s := s.min'_mem ⟨t, mem⟩
  have sub : s ⊆ Icc u t := fun d h => mem_Icc.mpr ⟨s.min'_le _ h, top _ h⟩
  have count := Finset.card_le_card sub
  rw [Nat.card_Icc] at count
  have ut := top u hu
  have count' : (s.card : ℝ) + u ≤ (t : ℝ) + 1 := by
    exact_mod_cast (show s.card + u ≤ t+1 by omega)
  have tt := bounds t mem
  have uu := bounds u hu
  have pos := hD.trans tt.1
  have mp : (0 : ℝ) < m := by exact_mod_cast hm
  have tail : ((s.card : ℝ) - 1) * (t : ℝ)^θ ≤ y * (m : ℝ)^(θ-2) := by
    by_cases many : 2 ≤ s.card
    · have k : 1 ≤ (s.card : ℝ) - 1 := by
        have : (2 : ℝ) ≤ s.card := by exact_mod_cast many
        linarith
      have sep : ((s.card : ℝ)-1) * ((m : ℝ)*t) ≤ y := by
        calc
          _ ≤ ((t : ℝ)-u) * ((m : ℝ)*t) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ ≤ (m : ℝ)*(t : ℝ)^2 - (m : ℝ)*(u : ℝ)^2 := by
            have q : (u : ℝ) ≤ t := by exact_mod_cast ut
            nlinarith only [mul_nonneg (mul_nonneg mp.le (Nat.cast_nonneg u : (0:ℝ) ≤ u))
              (sub_nonneg.mpr q)]
          _ ≤ y := by linarith [tt.2.2, uu.2.1]
      have mt : (m : ℝ) ≤ t := by
        apply le_of_mul_le_mul_right _ pos
        have low := mul_le_mul_of_nonneg_right k (show 0 ≤ (m : ℝ)*t by positivity)
        have sq : D^2 ≤ (t : ℝ)^2 := by
          nlinarith only [mul_nonneg (sub_nonneg.mpr tt.1.le) (add_nonneg pos.le hD.le)]
        nlinarith only [low, sep, hyD, sq]
      calc
        _ ≤ ((s.card : ℝ)-1) * ((t : ℝ) * (m : ℝ)^(θ-1)) :=
          mul_le_mul_of_nonneg_left (power_linear ht1 mp mt) (by linarith)
        _ = (((s.card : ℝ)-1) * ((m : ℝ)*t)) * (m : ℝ)^(θ-2) := by
          have shift : (m : ℝ)^(θ-1) = (m : ℝ) * (m : ℝ)^(θ-2) := by
            conv_lhs => rw [show θ-1 = 1+(θ-2) by ring]
            rw [Real.rpow_add mp, Real.rpow_one]
          rw [shift]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right sep (by positivity)
    · have l : (s.card : ℝ) ≤ 1 := by exact_mod_cast (show s.card ≤ 1 by omega)
      exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr l)
        (show 0 ≤ (t : ℝ)^θ by positivity)).trans (by positivity)
  calc
    _ ≤ ∑ _d ∈ s, (t : ℝ)^θ := Finset.sum_le_sum fun d hd =>
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast top d hd) ht.le
    _ ≤ _ := by rw [Finset.sum_const, nsmul_eq_mul]; nlinarith only [tail]

set_option maxHeartbeats 600000 in
private lemma first_roots {θ y D : ℝ} (ht : θ < 1) (hD : 0 < D)
    (hpow : D ^ (1+θ) = y) (s : Finset ℕ) (f : ℕ → ℕ)
    (data : ∀ m ∈ s, 0 < m ∧ D < (f m : ℝ) ∧ (m : ℝ) * (f m : ℝ)^2 ≤ D^3) :
    ∑ m ∈ s, (f m : ℝ)^θ ≤ 2*y := by
  let A := D^(θ-1) * (D * Real.sqrt D)
  have hA : 0 ≤ A := by unfold A; positivity
  have sub : s ⊆ Icc 1 ⌊D⌋₊ := by
    intro m hm
    obtain ⟨p,q,r⟩ := data m hm
    refine mem_Icc.mpr ⟨p, (Nat.le_floor_iff hD.le).mpr ?_⟩
    apply le_of_mul_le_mul_right _ (show 0 < D^2 by positivity)
    have sq : D^2 ≤ (f m : ℝ)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr q.le) (add_nonneg (Nat.cast_nonneg (f m)) hD.le)]
    nlinarith only [r, mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  calc
    _ ≤ ∑ m ∈ s, A * (m : ℝ)^(-(1 : ℝ)/2) := by
      apply Finset.sum_le_sum
      intro m hm
      obtain ⟨p,q,r⟩ := data m hm
      have pp : 0 < (m : ℝ) := by exact_mod_cast p
      have mul : (f m : ℝ) * Real.sqrt m ≤ D * Real.sqrt D := by
        have sq : ((f m : ℝ) * Real.sqrt m)^2 ≤ (D * Real.sqrt D)^2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt pp.le, Real.sq_sqrt hD.le]
          nlinarith only [r]
        have nn : 0 ≤ D * Real.sqrt D := by positivity
        by_contra! bad
        have strict := mul_pos (sub_pos.mpr bad) (add_pos_of_pos_of_nonneg (nn.trans_lt bad) nn)
        nlinarith only [strict, sq]
      have point : (f m : ℝ) ≤ D * Real.sqrt D * (m : ℝ)^(-(1 : ℝ)/2) := by
        rw [show -(1 : ℝ)/2 = -(1/2 : ℝ) by ring, Real.rpow_neg pp.le,
          ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
        exact (le_div_iff₀ (Real.sqrt_pos.2 pp)).mpr mul
      refine (power_linear ht hD q.le).trans ?_
      unfold A
      exact (mul_le_mul_of_nonneg_right point (by positivity : 0 ≤ D^(θ-1))).trans_eq (by ring)
    _ = A * ∑ m ∈ s, (m : ℝ)^(-(1 : ℝ)/2) := by rw [Finset.mul_sum]
    _ ≤ A * (2 * Real.sqrt D) := by
      apply mul_le_mul_of_nonneg_left _ hA
      have subSum : (∑ m ∈ s, (m : ℝ)^(-(1:ℝ)/2)) ≤
          ∑ m ∈ Icc 1 ⌊D⌋₊, (m : ℝ)^(-(1:ℝ)/2) :=
        Finset.sum_le_sum_of_subset_of_nonneg sub
          (fun m _ _ => Real.rpow_nonneg (Nat.cast_nonneg m) _)
      refine subSum.trans ?_
      refine (sum_rpow_neg_half_le ⌊D⌋₊).trans ?_
      rw [← Real.sqrt_eq_rpow]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le hD.le)) (by norm_num)
    _ = 2*y := by
      have shift : D^(θ-1) * D^2 = y := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hD]
        rw [show θ-1 + ((2:ℕ):ℝ) = 1+θ by push_cast; ring, hpow]
      unfold A
      rw [← shift]
      linear_combination 2 * D^(θ-1) * D * Real.sq_sqrt hD.le

/-- When x > D³, only the largest root for each cofactor m ≤ D remains. -/
def H1 : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ α : ℝ, 0 < α → α < 1 → ∃ B : ℝ, 0 < B ∧
    ∀ x y : ℝ, 2 ≤ x → x ^ (θ / 2 + α) < y → y < x → y < x ^ ((1 + θ) / 2) →
      let D := y ^ (1 / (1 + θ))
      D^3 < x → ∀ (s : Finset ℕ) (f : ℕ → ℕ),
        (∀ m ∈ s, 0 < m ∧ (m : ℝ) ≤ D ∧ D < (f m : ℝ) ∧
          x-y < (m : ℝ)*(f m : ℝ)^2 ∧ (m : ℝ)*(f m : ℝ)^2 ≤ x) →
        ∑ m ∈ s, (f m : ℝ)^θ ≤ B*y

/-- The middle region, where both the cofactor and the root exceed D. -/
def H2 : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ α : ℝ, 0 < α → α < 1 → ∃ B : ℝ, 0 < B ∧
    ∀ x y : ℝ, 2 ≤ x → x ^ (θ / 2 + α) < y → y < x → y < x ^ ((1 + θ) / 2) →
      let D := y ^ (1 / (1 + θ))
      D^3 < x → ∀ (s : Finset ℕ) (f : ℕ → ℕ),
        (∀ m ∈ s, 0 < m ∧ D < (m : ℝ) ∧ D < (f m : ℝ) ∧
          x-y < (m : ℝ)*(f m : ℝ)^2 ∧ (m : ℝ)*(f m : ℝ)^2 ≤ x) →
        ∑ m ∈ s, (f m : ℝ)^θ ≤ B*y

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → OMA.R_mo_480537_R1.H2 := by
  classical
  intro h1 h2 θ ht ht1 α ha ha1
  obtain ⟨A, hA, low⟩ := h1 θ ht ht1 α ha ha1
  obtain ⟨B, hB, high⟩ := h2 θ ht ht1 α ha ha1
  let w := fun m : ℕ => (m : ℝ)^(θ-2)
  have ws : Summable w := Real.summable_nat_rpow.mpr (by linarith)
  have wp (m : ℕ) : 0 ≤ w m := Real.rpow_nonneg (Nat.cast_nonneg m) _
  have W : 0 ≤ ∑' m, w m := tsum_nonneg wp
  refine ⟨A+B+2+(∑' m, w m), by linarith, ?_⟩
  intro x y hx hy hyx hyhi
  have xp : 1 ≤ x := by linarith
  have y1 : 1 ≤ y := (Real.one_le_rpow xp (by positivity : 0 ≤ θ/2+α)).trans hy.le
  have yp : 0 < y := by linarith
  let D := y ^ (1 / (1 + θ))
  have hD1 : 1 ≤ D := Real.one_le_rpow y1 (by positivity)
  have hD : 0 < D := by linarith
  have hpow : D^(1+θ) = y := by
    unfold D
    rw [← Real.rpow_mul yp.le, div_mul_cancel₀ _ (by positivity : 1+θ ≠ 0), Real.rpow_one]
  have hyD : y ≤ D^2 := by
    calc
      y = D^(1+θ) := hpow.symm
      _ ≤ D^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le hD1 (by linarith)
      _ = _ := by norm_num
  let N := Ioc ⌊x-y⌋₊ ⌊x⌋₊
  let R := Ioc ⌊D⌋₊ (Nat.sqrt ⌊x⌋₊)
  let C := Icc 1 ⌊x⌋₊
  let S := fun m : ℕ => R.filter (fun d => m*d^2 ∈ N)
  let M := C.filter (fun m => (S m).Nonempty)
  have above {a : ℝ} {b : ℕ} (ha : 0 ≤ a) (hl : ⌊a⌋₊ < b) : a < (b : ℝ) :=
    lt_of_not_ge fun le => hl.not_ge ((Nat.le_floor_iff ha).mpr le)
  have bd (m d : ℕ) (hd : d ∈ S m) :
      D < (d : ℝ) ∧ x-y < (m : ℝ)*(d : ℝ)^2 ∧ (m : ℝ)*(d : ℝ)^2 ≤ x := by
    obtain ⟨hd, hn⟩ := mem_filter.mp hd
    refine ⟨above hD.le (mem_Ioc.mp hd).1, ?_, ?_⟩
    · have h : x-y < ((m*d^2 : ℕ) : ℝ) := above (sub_nonneg.mpr hyx.le) (mem_Ioc.mp hn).1
      push_cast at h
      exact h
    · have h := (Nat.le_floor_iff (show 0 ≤ x by linarith)).mp (mem_Ioc.mp hn).2
      push_cast at h
      exact h
  have regroup :
      (∑ d ∈ R, (d : ℝ)^θ * ((N.filter (fun n => d^2 ∣ n)).card : ℝ)) ≤
      ∑ m ∈ M, ∑ d ∈ S m, (d : ℝ)^θ := by
    calc
      _ ≤ ∑ d ∈ R, ∑ _m ∈ C.filter (fun m => m*d^2 ∈ N), (d : ℝ)^θ := by
        apply Finset.sum_le_sum
        intro d hd
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        suffices card : (N.filter (fun n => d^2 ∣ n)).card ≤
            (C.filter (fun m => m*d^2 ∈ N)).card by exact_mod_cast card
        let T := N.filter (fun n => d^2 ∣ n)
        have recov (n : ℕ) (hn : n ∈ T) : n/d^2*d^2 = n :=
          Nat.div_mul_cancel (mem_filter.mp hn).2
        apply Finset.card_le_card_of_injOn (fun n => n/d^2)
        · intro n hn
          have hN := (mem_filter.mp hn).1
          have pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hN).1
          have eq := recov n hn
          have p : 0 < n/d^2 := by
            by_contra! bad
            rw [show n/d^2 = 0 by omega, zero_mul] at eq
            omega
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨p, (Nat.div_le_self _ _).trans
            (mem_Ioc.mp hN).2⟩, by change n/d^2*d^2 ∈ N; rwa [eq]⟩
        · intro a ha b hb same
          change a/d^2 = b/d^2 at same
          exact (recov a ha).symm.trans ((congrArg (fun k => k*d^2) same).trans (recov b hb))
      _ = ∑ m ∈ C, ∑ d ∈ S m, (d : ℝ)^θ := by
        simp only [S, Finset.sum_filter]
        rw [Finset.sum_comm]
      _ = _ := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro m hm hnot
        have empty : S m = ∅ := Finset.not_nonempty_iff_eq_empty.mp
          (fun h => hnot (mem_filter.mpr ⟨hm,h⟩))
        simp [empty]
  let f := fun m : ℕ => if h : (S m).Nonempty then (S m).max' h else 0
  have mf (m : ℕ) (hm : m ∈ M) : f m ∈ S m := by
    have h := (mem_filter.mp hm).2
    simpa only [f, dif_pos h] using (S m).max'_mem h
  have mt (m : ℕ) (hm : m ∈ M) (d : ℕ) (hd : d ∈ S m) : d ≤ f m := by
    have h := (mem_filter.mp hm).2
    simpa only [f, dif_pos h] using (S m).le_max' d hd
  have mp (m : ℕ) (hm : m ∈ M) : 0 < m := (mem_Icc.mp (mem_filter.mp hm).1).1
  have one : ∑ m ∈ M, (f m : ℝ)^θ ≤ (A+B+2)*y := by
    by_cases short : D^3 < x
    · have l := low x y hx hy hyx hyhi short (M.filter (fun m => (m:ℝ) ≤ D)) f (by
        intro m hm
        obtain ⟨hm, le⟩ := mem_filter.mp hm
        exact ⟨mp m hm, le, bd m (f m) (mf m hm)⟩)
      have h := high x y hx hy hyx hyhi short (M.filter (fun m => ¬ (m:ℝ) ≤ D)) f (by
        intro m hm
        obtain ⟨hm, gt⟩ := mem_filter.mp hm
        exact ⟨mp m hm, lt_of_not_ge gt, bd m (f m) (mf m hm)⟩)
      have split : (∑ m ∈ M, (f m : ℝ)^θ) =
          (∑ m ∈ M.filter (fun m => (m : ℝ) ≤ D), (f m : ℝ)^θ) +
          (∑ m ∈ M.filter (fun m => ¬ (m : ℝ) ≤ D), (f m : ℝ)^θ) := by
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro m _
        by_cases h : (m : ℝ) ≤ D <;> simp [h]
      nlinarith only [l, h, split, yp]
    · have h := first_roots ht1 hD hpow M f (by
        intro m hm
        obtain ⟨a, _, c⟩ := bd m (f m) (mf m hm)
        exact ⟨mp m hm, a, c.trans (le_of_not_gt short)⟩)
      nlinarith [mul_nonneg (add_pos hA hB).le yp.le]
  refine regroup.trans ?_
  calc
    _ ≤ ∑ m ∈ M, ((f m : ℝ)^θ + y*w m) := by
      apply Finset.sum_le_sum
      intro m hm
      exact repetitions ht ht1 yp hyD hD m (mp m hm) (S m) (f m) (mf m hm) (mt m hm) (bd m)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have tails := mul_le_mul_of_nonneg_left (ws.sum_le_tsum M (fun m _ => wp m)) yp.le
      nlinarith only [one, tails]

end OMA.R_mo_480537_R1_H2_R1
