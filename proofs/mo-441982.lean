import OMAStatements.S_mo_441982
import Mathlib

noncomputable section
open Finset Polynomial Filter
open scoped Topology

namespace OMA.X_mo_441982
open OMA.S_mo_441982

namespace U

variable (n : ℕ) (m ε : ℝ)

noncomputable def T (q : ℕ → ℝ) : ℝ := ∑ j ∈ range (n+1), q j
noncomputable def M1 (q : ℕ → ℝ) : ℝ := ∑ j ∈ range (n+1), q j * ((j:ℝ) - m)
noncomputable def M2 (q : ℕ → ℝ) : ℝ := ∑ j ∈ range (n+1), q j * ((j:ℝ) - m)^2

noncomputable def Bf (t a1 a2 s b1 b2 : ℝ) : ℝ := 3/2*(t*b2 + s*a2) - 4*a1*b1 - ε/2*(t*b1 + s*a1)

/-- interval indicator -/
noncomputable def ind (a b : ℕ) (j : ℕ) : ℝ := if a ≤ j ∧ j ≤ b then 1 else 0

theorem Bf_gen (hε : |ε| ≤ 1) (a A1 A2 b B1 B2 : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hA : 4*A1^2 + a*|A1| ≤ 3*a*A2) (hB : 4*B1^2 + b*|B1| ≤ 3*b*B2) :
    0 ≤ Bf ε a A1 A2 b B1 B2 := by
  unfold Bf
  have h1 : b^2*(4*A1^2 + a*|A1|) ≤ b^2*(3*a*A2) := mul_le_mul_of_nonneg_left hA (by positivity)
  have h2 : a^2*(4*B1^2 + b*|B1|) ≤ a^2*(3*b*B2) := mul_le_mul_of_nonneg_left hB (by positivity)
  have h3 : 0 ≤ (2*b*A1 - 2*a*B1)^2 := sq_nonneg _
  have hab : 0 < a*b := mul_pos ha hb
  have e1 : ε * A1 ≤ |A1| := by
    calc ε * A1 ≤ |ε * A1| := le_abs_self _
      _ = |ε| * |A1| := abs_mul _ _
      _ ≤ 1 * |A1| := mul_le_mul_of_nonneg_right hε (abs_nonneg _)
      _ = |A1| := one_mul _
  have e2 : ε * B1 ≤ |B1| := by
    calc ε * B1 ≤ |ε * B1| := le_abs_self _
      _ = |ε| * |B1| := abs_mul _ _
      _ ≤ 1 * |B1| := mul_le_mul_of_nonneg_right hε (abs_nonneg _)
      _ = |B1| := one_mul _
  have e3 : a*b^2*(ε*A1) ≤ a*b^2*|A1| := mul_le_mul_of_nonneg_left e1 (by positivity)
  have e4 : a^2*b*(ε*B1) ≤ a^2*b*|B1| := mul_le_mul_of_nonneg_left e2 (by positivity)
  have key : 0 ≤ 2*(a*b) * (3/2*(a*B2 + b*A2) - 4*A1*B1 - ε/2*(a*B1 + b*A1)) := by nlinarith
  exact (mul_nonneg_iff_of_pos_left (by positivity)).1 key


theorem sum_ind (a b : ℕ) (hb : b ≤ n) (f : ℕ → ℝ) :
    ∑ j ∈ range (n+1), ind a b j * f j = ∑ i ∈ range (b + 1 - a), f (a + i) := by
  have : ∑ j ∈ range (n+1), ind a b j * f j = ∑ j ∈ (range (n+1)).filter (fun j => a ≤ j ∧ j ≤ b), f j := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun j _ => ?_); simp [ind]
  rw [this, show (range (n+1)).filter (fun j => a ≤ j ∧ j ≤ b) = Ico a (b+1) by
    ext j; simp; omega, Finset.sum_Ico_eq_sum_range]

theorem s0 (L : ℕ) : ∑ i ∈ range L, (1:ℝ) = L := by simp
theorem s1 (L : ℕ) (u : ℝ) : ∑ i ∈ range L, ((i:ℝ) - u) = L*(L-1)/2 - u*L := by
  induction L with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
theorem s2 (L : ℕ) (u : ℝ) : ∑ i ∈ range L, ((i:ℝ) - u)^2 =
    (L-1)*L*(2*L-1)/6 - u*L*(L-1) + u^2*L := by
  induction L with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem gen_ineq (L u : ℝ) (hL : 1 ≤ L) (hu : 0 ≤ u) (huL : u ≤ L - 1) :
    4*(L*(L-1)/2 - u*L)^2 + L*|L*(L-1)/2 - u*L| ≤ 3*L*((L-1)*L*(2*L-1)/6 - u*L*(L-1) + u^2*L) := by
  have hs : L*(L-1)/2 - u*L = L*((L-1)/2 - u) := by ring
  rw [hs, abs_mul, abs_of_pos (by linarith : (0:ℝ) < L)]
  rcases le_total 0 ((L-1)/2 - u) with h | h
  · rw [abs_of_nonneg h]; nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ L) (by linarith : (0:ℝ) ≤ L)) hu]
  · rw [abs_of_nonpos h]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ L) (by linarith : (0:ℝ) ≤ L)) (by linarith : (0:ℝ) ≤ L - 1 - u)]

theorem gen_facts (a b mm : ℕ) (hb : b ≤ n) (ham : a ≤ mm) (hmb : mm ≤ b) :
    0 < T n (ind a b) ∧
    4*(M1 n mm (ind a b))^2 + T n (ind a b) * |M1 n mm (ind a b)| ≤
      3*T n (ind a b) * M2 n mm (ind a b) := by
  have hT : T n (ind a b) = ((b + 1 - a : ℕ) : ℝ) := by
    unfold T; have := sum_ind n a b hb (fun _ => 1); simp only [mul_one] at this; rw [this]; simp
  have hM1 : M1 n mm (ind a b) = ∑ i ∈ range (b + 1 - a), ((i:ℝ) - ((mm - a : ℕ) : ℝ)) := by
    unfold M1; rw [sum_ind n a b hb]; refine Finset.sum_congr rfl (fun i _ => ?_)
    push_cast [ham]; ring
  have hM2 : M2 n mm (ind a b) = ∑ i ∈ range (b + 1 - a), ((i:ℝ) - ((mm - a : ℕ) : ℝ))^2 := by
    unfold M2; rw [sum_ind n a b hb]; refine Finset.sum_congr rfl (fun i _ => ?_)
    push_cast [ham]; ring
  rw [hT, hM1, hM2, s1, s2]
  have hL : (1:ℝ) ≤ ((b + 1 - a : ℕ) : ℝ) := by
    have : 1 ≤ b + 1 - a := by omega
    exact_mod_cast this
  refine ⟨by linarith, gen_ineq _ _ hL (by positivity) ?_⟩
  have : mm - a ≤ (b + 1 - a) - 1 := by omega
  have h2 : (((b + 1 - a) - 1 : ℕ) : ℝ) = ((b + 1 - a : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [← h2]; exact_mod_cast this


def Unimodal (mm : ℕ) (q : ℕ → ℝ) : Prop :=
  (∀ j ≤ n, 0 ≤ q j) ∧ (∀ i < mm, q i ≤ q (i+1)) ∧ (∀ i, mm ≤ i → i < n → q (i+1) ≤ q i)

theorem uni_left (mm : ℕ) (q : ℕ → ℝ) (h : Unimodal n mm q) :
    ∀ i j, i ≤ j → j ≤ mm → q i ≤ q j := by
  intro i j hij hjm
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hij with h' | h'
    · rw [h']
    · exact (ih (by omega) (by omega)).trans (h.2.1 k (by omega))

theorem uni_right (mm : ℕ) (q : ℕ → ℝ) (h : Unimodal n mm q) :
    ∀ i j, mm ≤ i → i ≤ j → j ≤ n → q j ≤ q i := by
  intro i j hmi hij hjn
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hij with h' | h'
    · rw [h']
    · exact (h.2.2 k (by omega) (by omega)).trans (ih (by omega) (by omega))

noncomputable def trip (mm : ℕ) (q : ℕ → ℝ) : ℝ × ℝ × ℝ := (T n q, M1 n mm q, M2 n mm q)

def Prop' (mm : ℕ) (q : ℕ → ℝ) : Prop :=
  0 ≤ Bf ε (T n q) (M1 n mm q) (M2 n mm q) (T n q) (M1 n mm q) (M2 n mm q) ∧
  ∀ a b, a ≤ mm → mm ≤ b → b ≤ n →
    0 ≤ Bf ε (T n q) (M1 n mm q) (M2 n mm q) (T n (ind a b)) (M1 n mm (ind a b)) (M2 n mm (ind a b))

theorem lin_T (q q' g : ℕ → ℝ) (c : ℝ) (h : ∀ j, q j = q' j + c * g j) :
    T n q = T n q' + c * T n g := by
  unfold T; simp only [h, Finset.sum_add_distrib, Finset.mul_sum]
theorem lin_M1 (mm : ℕ) (q q' g : ℕ → ℝ) (c : ℝ) (h : ∀ j, q j = q' j + c * g j) :
    M1 n mm q = M1 n mm q' + c * M1 n mm g := by
  unfold M1; simp only [h, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
theorem lin_M2 (mm : ℕ) (q q' g : ℕ → ℝ) (c : ℝ) (h : ∀ j, q j = q' j + c * g j) :
    M2 n mm q = M2 n mm q' + c * M2 n mm g := by
  unfold M2; simp only [h, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]


theorem Bf_lin1 (t a1 a2 s b1 b2 t' a1' a2' c : ℝ) :
    Bf ε (t' + c*t) (a1' + c*a1) (a2' + c*a2) s b1 b2 = Bf ε t' a1' a2' s b1 b2 + c * Bf ε t a1 a2 s b1 b2 := by
  unfold Bf; ring
theorem Bf_symm (t a1 a2 s b1 b2 : ℝ) : Bf ε t a1 a2 s b1 b2 = Bf ε s b1 b2 t a1 a2 := by
  unfold Bf; ring

theorem gen_gen (hε : |ε| ≤ 1) (mm a b a' b' : ℕ) (h1 : a ≤ mm) (h2 : mm ≤ b) (h3 : b ≤ n)
    (h1' : a' ≤ mm) (h2' : mm ≤ b') (h3' : b' ≤ n) :
    0 ≤ Bf ε (T n (ind a b)) (M1 n mm (ind a b)) (M2 n mm (ind a b))
      (T n (ind a' b')) (M1 n mm (ind a' b')) (M2 n mm (ind a' b')) := by
  obtain ⟨p1, q1⟩ := gen_facts n a b mm h3 h1 h2
  obtain ⟨p2, q2⟩ := gen_facts n a' b' mm h3' h1' h2'
  exact Bf_gen ε hε _ _ _ _ _ _ p1 p2 q1 q2

theorem main_ind (hε : |ε| ≤ 1) (mm : ℕ) (hmn : mm ≤ n) :
    ∀ k : ℕ, ∀ q : ℕ → ℝ, Unimodal n mm q →
      ((range (n+1)).filter (fun j => q j ≠ 0)).card ≤ k → Prop' n ε mm q := by
  intro k
  induction k with
  | zero =>
    intro q hq hc
    have h0 : ∀ j ∈ range (n+1), q j = 0 := by
      intro j hj
      by_contra hne
      have : j ∈ (range (n+1)).filter (fun j => q j ≠ 0) := Finset.mem_filter.2 ⟨hj, hne⟩
      rw [Nat.le_zero, Finset.card_eq_zero] at hc
      rw [hc] at this; simp at this
    have hT : T n q = 0 := Finset.sum_eq_zero (fun j hj => by rw [h0 j hj])
    have hM1 : M1 n mm q = 0 := Finset.sum_eq_zero (fun j hj => by rw [h0 j hj]; ring)
    have hM2 : M2 n mm q = 0 := Finset.sum_eq_zero (fun j hj => by rw [h0 j hj]; ring)
    refine ⟨by rw [hT, hM1, hM2]; unfold Bf; ring_nf; exact le_rfl, fun a b _ _ _ => ?_⟩
    rw [hT, hM1, hM2]; unfold Bf; ring_nf; exact le_rfl
  | succ k ih =>
    intro q hq hc
    set S := (range (n+1)).filter (fun j => q j ≠ 0) with hS
    by_cases hS0 : S.card ≤ k
    · exact ih q hq hS0
    have hSne : S.Nonempty := by
      rw [← Finset.card_pos]; omega
    have hmax : ∀ j ≤ n, q j ≤ q mm := by
      intro j hj
      rcases le_total j mm with h | h
      · exact uni_left n mm q hq j mm h le_rfl
      · exact uni_right n mm q hq mm j le_rfl h hj
    have hmpos : 0 < q mm := by
      obtain ⟨j, hj⟩ := hSne
      rw [hS, Finset.mem_filter, Finset.mem_range] at hj
      exact lt_of_lt_of_le (lt_of_le_of_ne (hq.1 j (by omega)) (Ne.symm hj.2)) (hmax j (by omega))
    have hmS : mm ∈ S := by
      rw [hS, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hmpos.ne'⟩
    set a := S.min' hSne with ha
    set b := S.max' hSne with hb
    have hamm : a ≤ mm := Finset.min'_le S mm hmS
    have hmmb : mm ≤ b := Finset.le_max' S mm hmS
    have haS : a ∈ S := Finset.min'_mem S hSne
    have hbS : b ∈ S := Finset.max'_mem S hSne
    have hbn : b ≤ n := by
      have := (Finset.mem_filter.1 hbS).1; rw [Finset.mem_range] at this; omega
    have hqa : 0 < q a := lt_of_le_of_ne (hq.1 a (by omega)) (Ne.symm (Finset.mem_filter.1 haS).2)
    have hqb : 0 < q b := lt_of_le_of_ne (hq.1 b hbn) (Ne.symm (Finset.mem_filter.1 hbS).2)
    have hout : ∀ j ≤ n, ¬ (a ≤ j ∧ j ≤ b) → q j = 0 := by
      intro j hj hnot
      by_contra hne
      have hjS : j ∈ S := by rw [hS, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hne⟩
      exact hnot ⟨Finset.min'_le S j hjS, Finset.le_max' S j hjS⟩
    set c := min (q a) (q b) with hc_def
    have hcpos : 0 < c := lt_min hqa hqb
    have hin : ∀ j, a ≤ j → j ≤ b → c ≤ q j := by
      intro j h1 h2
      rcases le_total j mm with h | h
      · exact (min_le_left _ _).trans (uni_left n mm q hq a j h1 h)
      · exact (min_le_right _ _).trans (uni_right n mm q hq j b h h2 hbn)
    let q' : ℕ → ℝ := fun j => q j - c * ind a b j
    have hqq : ∀ j, q j = q' j + c * ind a b j := fun j => by simp [q']
    have hq'nn : ∀ j ≤ n, 0 ≤ q' j := by
      intro j hj
      simp only [q', ind]
      split_ifs with h
      · linarith [hin j h.1 h.2]
      · simpa using hq.1 j hj
    have hq'uni : Unimodal n mm q' := by
      refine ⟨hq'nn, fun i hi => ?_, fun i hi1 hi2 => ?_⟩
      · by_cases hai : a ≤ i
        · simp only [q', ind, if_pos (show a ≤ i ∧ i ≤ b by omega),
            if_pos (show a ≤ i+1 ∧ i+1 ≤ b by omega)]
          linarith [hq.2.1 i hi]
        · have : q' i = 0 := by
            simp only [q', ind, if_neg (show ¬ (a ≤ i ∧ i ≤ b) by omega)]
            rw [hout i (by omega) (by omega)]; ring
          rw [this]; exact hq'nn (i+1) (by omega)
      · by_cases hib : i + 1 ≤ b
        · simp only [q', ind, if_pos (show a ≤ i ∧ i ≤ b by omega),
            if_pos (show a ≤ i+1 ∧ i+1 ≤ b by omega)]
          linarith [hq.2.2 i hi1 hi2]
        · have : q' (i+1) = 0 := by
            simp only [q', ind, if_neg (show ¬ (a ≤ i+1 ∧ i+1 ≤ b) by omega)]
            rw [hout (i+1) (by omega) (by omega)]; ring
          rw [this]; exact hq'nn i (by omega)
    have hsub : (range (n+1)).filter (fun j => q' j ≠ 0) ⊂ S := by
      rw [Finset.ssubset_iff_of_subset]
      · by_cases hca : c = q a
        · refine ⟨a, haS, ?_⟩
          simp only [Finset.mem_filter, not_and, not_not]
          intro _
          simp only [q', ind, if_pos (show a ≤ a ∧ a ≤ b by omega)]; rw [← hca]; ring
        · have hcb : c = q b := by
            rcases min_choice (q a) (q b) with h | h
            · exact absurd h hca
            · exact h
          refine ⟨b, hbS, ?_⟩
          simp only [Finset.mem_filter, not_and, not_not]
          intro _
          simp only [q', ind, if_pos (show a ≤ b ∧ b ≤ b by omega)]; rw [← hcb]; ring
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨hj.1, fun h0 => hj.2 ?_⟩
        have hjn : j ≤ n := by have := hj.1; rw [Finset.mem_range] at this; omega
        simp only [q', ind]
        split_ifs with h
        · exact absurd h0 (ne_of_gt (lt_of_lt_of_le hcpos (hin j h.1 h.2)))
        · rw [h0]; ring
    have hcard : ((range (n+1)).filter (fun j => q' j ≠ 0)).card ≤ k := by
      have := Finset.card_lt_card hsub; omega
    obtain ⟨IQ, IB⟩ := ih q' hq'uni hcard
    have eT := lin_T n q q' (ind a b) c hqq
    have eM1 := lin_M1 n mm q q' (ind a b) c hqq
    have eM2 := lin_M2 n mm q q' (ind a b) c hqq
    have Bgg := gen_gen n ε hε mm a b a b hamm hmmb hbn hamm hmmb hbn
    have IBab := IB a b hamm hmmb hbn
    refine ⟨?_, fun a' b' h1 h2 h3 => ?_⟩
    · have key : ∀ t a1 a2 s b1 b2 : ℝ, Bf ε (t + c*s) (a1 + c*b1) (a2 + c*b2) (t + c*s) (a1 + c*b1) (a2 + c*b2)
          = Bf ε t a1 a2 t a1 a2 + 2*c*Bf ε t a1 a2 s b1 b2 + c^2 * Bf ε s b1 b2 s b1 b2 := by
        intros; unfold Bf; ring
      rw [eT, eM1, eM2, key]
      have := mul_nonneg hcpos.le IBab
      have := mul_nonneg (sq_nonneg c) Bgg
      linarith
    · rw [eT, eM1, eM2, Bf_lin1]
      have := IB a' b' h1 h2 h3
      have := mul_nonneg hcpos.le (gen_gen n ε hε mm a b a' b' hamm hmmb hbn h1 h2 h3)
      linarith

end U

theorem part6 : ∀ (P : ℤ[X]), P ≠ 0 → ∀ m ≤ P.natDegree,
      (∀ i < m, coeffLaw P i ≤ coeffLaw P (i+1)) →
      (∀ i, m ≤ i → i < P.natDegree → coeffLaw P (i+1) ≤ coeffLaw P i) →
      let D := |mean (coeffLaw P) P.natDegree - m|
      D*(D+1) ≤ 3 * variance (coeffLaw P) P.natDegree := by
  intro P hP m hm h1 h2 D
  set n := P.natDegree
  set q := coeffLaw P
  have hSpos : 0 < ∑ i ∈ range (n+1), |(P.coeff i : ℝ)| := by
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun i => |(P.coeff i : ℝ)|)
      (fun i _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_self n)))
    simp only [abs_pos, ne_eq, Int.cast_eq_zero]
    exact Polynomial.leadingCoeff_ne_zero.2 hP
  have hnn : ∀ j ≤ n, 0 ≤ q j := fun j _ => div_nonneg (abs_nonneg _) hSpos.le
  have huni : U.Unimodal n m q := ⟨hnn, h1, h2⟩
  have hT : U.T n q = 1 := by
    unfold U.T; simp only [q, coeffLaw]; rw [← Finset.sum_div]; exact div_self hSpos.ne'
  have key : ∀ ε : ℝ, |ε| ≤ 1 → 4 * (U.M1 n m q)^2 + ε * U.M1 n m q ≤ 3 * U.M2 n m q := by
    intro ε hε
    have := (U.main_ind n ε hε m hm _ q huni le_rfl).1
    unfold U.Bf at this; rw [hT] at this; linarith
  have kp := key 1 (by norm_num)
  have kn := key (-1) (by norm_num)
  have hM1 : U.M1 n m q = mean q n - m := by
    unfold U.M1 mean
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [show ∑ j ∈ range (n+1), q j = 1 from hT]; ring
  have hvar : variance q n = U.M2 n m q - (U.M1 n m q)^2 := by
    have e : ∀ j ∈ range (n+1), q j * ((j:ℝ) - mean q n)^2 =
        q j * ((j:ℝ) - m)^2 - 2 * (mean q n - m) * (q j * ((j:ℝ) - m)) + (mean q n - m)^2 * q j := by
      intros; ring
    unfold variance
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    change U.M2 n m q - 2 * (mean q n - m) * U.M1 n m q + (mean q n - m)^2 * U.T n q = _
    rw [hT, hM1]; ring
  show |mean q n - m| * (|mean q n - m| + 1) ≤ 3 * variance q n
  rw [hvar, ← hM1]
  rcases le_total 0 (U.M1 n m q) with h | h
  · rw [abs_of_nonneg h]; nlinarith
  · rw [abs_of_nonpos h]; nlinarith



theorem inter_ne (d : ℕ) (s : Finset ℕ) : (intersection d s).Nonempty ↔ s.card ≤ d := by
  constructor
  · rintro ⟨p, ⟨hmon, hdeg⟩, hroot⟩
    have hp0 : p ≠ 0 := hmon.ne_zero
    calc s.card = (s.image (fun i : ℕ => (i:ℝ))).card :=
          (Finset.card_image_of_injective _ Nat.cast_injective).symm
      _ ≤ p.roots.toFinset.card := by
          apply Finset.card_le_card
          intro x hx
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0]
          exact hroot i hi
      _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := Polynomial.card_roots' p
      _ = d := hdeg
  · intro hs
    have hm1 : (∏ i ∈ s, (X - C (i:ℝ))).Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
    refine ⟨X^(d - s.card) * ∏ i ∈ s, (X - C (i:ℝ)), ⟨(monic_X_pow _).mul hm1, ?_⟩, ?_⟩
    · rw [(monic_X_pow _).natDegree_mul hm1, natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
      simp only [natDegree_X_pow, natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
      omega
    · intro i hi
      rw [eval_mul, eval_prod, Finset.prod_eq_zero hi (by simp), mul_zero]

theorem coeff_eq (d j : ℕ) : S_mo_441982.coeff d j = if j ≤ d then (2*d).choose (d-j) else 0 := by
  unfold S_mo_441982.coeff
  split_ifs with hj
  · have := Finset.card_powersetCard (d-j) (range (2*d))
    rw [Finset.card_range] at this
    rw [← this]
    congr 1
    ext s
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard, inter_ne]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega, by omega⟩
  · rw [Finset.card_eq_zero]
    ext s
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro _ _ h; omega

theorem choose_strict (n k : ℕ) (h : 2 * k + 1 < n) : n.choose k < n.choose (k+1) := by
  have e := Nat.choose_succ_right_eq n k
  have hpos : 0 < n.choose k := Nat.choose_pos (by omega)
  have : n.choose k * (k+1) < n.choose k * (n - k) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hpos
  rw [← e] at this
  exact Nat.lt_of_mul_lt_mul_right this

theorem part2 (d j : ℕ) (hj : 0 < j) : S_mo_441982.coeff d j < S_mo_441982.coeff d 0 := by
  rw [coeff_eq, coeff_eq, if_pos (Nat.zero_le _), Nat.sub_zero]
  split_ifs with h
  · calc (2*d).choose (d-j) < (2*d).choose (d-j+1) := choose_strict _ _ (by omega)
      _ ≤ (2*d).choose d := by
        have := Nat.choose_le_centralBinom (d-j+1) d
        rwa [Nat.centralBinom_eq_two_mul_choose] at this
  · exact Nat.choose_pos (by omega)


theorem reflect_sum (d : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ range (d+1), f (d - j) = ∑ k ∈ range (d+1), f k := by
  have := Finset.sum_range_reflect f (d+1)
  simpa using this

theorem I1 (d : ℕ) : 2 * ∑ j ∈ range (d+1), (2*d).choose (d-j) = 4^d + (2*d).choose d := by
  rw [reflect_sum d (fun k => (2*d).choose k)]
  have htot : ∑ k ∈ range (2*d+1), (2*d).choose k = 4^d := by
    rw [Nat.sum_range_choose, pow_mul]; norm_num
  rw [show 2*d+1 = (d+1) + d by ring, Finset.sum_range_add] at htot
  have hsym : ∑ x ∈ range d, (2*d).choose (d+1+x) = ∑ k ∈ range d, (2*d).choose k := by
    rw [← Finset.sum_range_reflect (fun k => (2*d).choose k) d]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [Finset.mem_range] at hx
    rw [← Nat.choose_symm (show d+1+x ≤ 2*d by omega)]
    congr 1; omega
  rw [hsym] at htot
  rw [Finset.sum_range_succ] at htot ⊢
  omega

theorem I2aux (e : ℕ) : ∀ t ≤ e + 1, ∑ k ∈ range (t+1), (e + 1 - k) * (2*(e+1)).choose k =
    (e+1) * (2*e+1).choose t := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    rw [Finset.sum_range_succ, ih (by omega)]
    have h1 : (2*(e+1)).choose (t+1) = (2*e+1).choose t + (2*e+1).choose (t+1) := by
      rw [show 2*(e+1) = (2*e+1)+1 by ring, Nat.choose_succ_succ]
    have h2 := Nat.add_one_mul_choose_eq (2*e+1) t
    rw [show 2*e+1+1 = 2*(e+1) by ring] at h2
    zify [show t + 1 ≤ e + 1 by omega] at h1 h2 ⊢
    push_cast at h1 h2 ⊢
    linear_combination ((↑e:ℤ) + 1) * h1 + h2


theorem I2 (d : ℕ) : 2 * ∑ j ∈ range (d+1), j * (2*d).choose (d-j) = d * (2*d).choose d := by
  have hr : ∑ j ∈ range (d+1), j * (2*d).choose (d-j) = ∑ k ∈ range (d+1), (d - k) * (2*d).choose k := by
    rw [← reflect_sum d (fun k => (d - k) * (2*d).choose k)]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    congr 1; omega
  rw [hr]
  rcases d with _ | e
  · simp
  · rw [I2aux e (e+1) le_rfl]
    have h1 : (2*(e+1)).choose (e+1) = (2*e+1).choose e + (2*e+1).choose (e+1) := by
      rw [show 2*(e+1) = (2*e+1)+1 by ring, Nat.choose_succ_succ]
    have h2 : (2*e+1).choose e = (2*e+1).choose (e+1) := by
      rw [← Nat.choose_symm (show e+1 ≤ 2*e+1 by omega)]; congr 1; omega
    rw [h1, h2]; ring

theorem part3 (d : ℕ) : arrangementMean d = (d : ℝ)*d.centralBinom / (4^d + (d.centralBinom : ℝ)) := by
  unfold arrangementMean
  have hN : ∑ j ∈ range (d+1), ((j * S_mo_441982.coeff d j : ℕ) : ℝ) =
      ((∑ j ∈ range (d+1), j * (2*d).choose (d-j) : ℕ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    rw [coeff_eq, if_pos (by omega)]
  have hD : ∑ j ∈ range (d+1), (S_mo_441982.coeff d j : ℝ) = ((∑ j ∈ range (d+1), (2*d).choose (d-j) : ℕ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    rw [coeff_eq, if_pos (by omega)]
  rw [hN, hD, Nat.centralBinom_eq_two_mul_choose]
  have e1 := I1 d
  have e2 := I2 d
  have e1' : (2:ℝ) * ((∑ j ∈ range (d+1), (2*d).choose (d-j) : ℕ) : ℝ) = 4^d + ((2*d).choose d : ℝ) := by
    exact_mod_cast e1
  have e2' : (2:ℝ) * ((∑ j ∈ range (d+1), j * (2*d).choose (d-j) : ℕ) : ℝ) = (d:ℝ) * ((2*d).choose d : ℝ) := by
    exact_mod_cast e2
  have hpos : (0:ℝ) < 4^d + ((2*d).choose d : ℝ) := by positivity
  rw [div_eq_div_iff (by linarith) hpos.ne']
  nlinarith [e1', e2']

theorem cb_eq (d : ℕ) (hd : 1 ≤ d) :
    ((2*d).choose d : ℝ) * √(Real.pi*d) / 4^d = √Real.pi * Stirling.stirlingSeq (2*d) / (Stirling.stirlingSeq d)^2 := by
  have hfac : ((2*d).choose d : ℝ) * (d.factorial : ℝ) * (d.factorial : ℝ) = ((2*d).factorial : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (show d ≤ 2*d by omega)
    rw [show 2*d - d = d by omega] at this
    exact_mod_cast this
  unfold Stirling.stirlingSeq
  rw [← hfac]
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd
  have h4 : √(2 * ((2*d : ℕ) : ℝ)) = 2 * √(d:ℝ) := by
    push_cast
    rw [show (2:ℝ) * (2 * d) = 2^2 * d by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hπd : √(Real.pi * d) = √Real.pi * √(d:ℝ) := Real.sqrt_mul (by positivity) _
  have h2 : √(2 * (d:ℝ))^2 = 2 * d := Real.sq_sqrt (by positivity)
  have hsd : √(d:ℝ)^2 = d := Real.sq_sqrt (by positivity)
  have hpow : (((2*d : ℕ) : ℝ) / Real.exp 1)^(2*d) = 4^d * (((d:ℝ) / Real.exp 1)^d)^2 := by
    push_cast
    rw [show (2 * (d:ℝ)) / Real.exp 1 = 2 * ((d:ℝ) / Real.exp 1) by ring, mul_pow, ← pow_mul, pow_mul (2:ℝ) 2 d]
    norm_num; ring
  rw [h4, hπd, hpow]
  have hsdpos : 0 < √(d:ℝ) := Real.sqrt_pos.2 hdpos
  have hs2 : 0 < √(2 * (d:ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hf : (0:ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hde : (0:ℝ) < (d:ℝ) / Real.exp 1 := by positivity
  field_simp
  rw [h2]
  have : √(d:ℝ)^2 = d := hsd
  nlinarith [this]

theorem r_tendsto : Tendsto (fun d : ℕ => ((2*d).choose d : ℝ) * √(Real.pi*d) / 4^d) atTop (𝓝 1) := by
  have hs := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hs2 : Tendsto (fun d : ℕ => Stirling.stirlingSeq (2*d)) atTop (𝓝 √Real.pi) :=
    hs.comp (tendsto_id.const_mul_atTop' (by norm_num))
  have hlim : Tendsto (fun d : ℕ => √Real.pi * Stirling.stirlingSeq (2*d) / (Stirling.stirlingSeq d)^2) atTop
      (𝓝 (√Real.pi * √Real.pi / (√Real.pi)^2)) :=
    (tendsto_const_nhds.mul hs2).div (hs.pow 2) (by positivity)
  have hone : √Real.pi * √Real.pi / (√Real.pi)^2 = 1 := by
    have : (0:ℝ) < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
    field_simp
  rw [hone] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  exact (cb_eq d hd).symm


theorem part5 : Tendsto (fun d : ℕ => arrangementMean d / Real.sqrt ((d : ℝ)/Real.pi)) atTop (𝓝 1) := by
  have hr := r_tendsto
  have hsq : Tendsto (fun d : ℕ => √(Real.pi * d)) atTop atTop := by
    refine Real.tendsto_sqrt_atTop.comp ?_
    exact Tendsto.const_mul_atTop Real.pi_pos tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun d : ℕ => ((2*d).choose d : ℝ) * √(Real.pi*d) / 4^d / √(Real.pi * d)) atTop (𝓝 0) :=
    hr.div_atTop hsq
  have hlim : Tendsto (fun d : ℕ => ((2*d).choose d : ℝ) * √(Real.pi*d) / 4^d /
      (1 + ((2*d).choose d : ℝ) * √(Real.pi*d) / 4^d / √(Real.pi * d))) atTop (𝓝 (1 / (1 + 0))) :=
    hr.div (tendsto_const_nhds.add h0) (by norm_num)
  rw [show (1:ℝ) / (1 + 0) = 1 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  rw [part3, Nat.centralBinom_eq_two_mul_choose]
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd
  have hpi := Real.pi_pos
  have e1 : √((d:ℝ) / Real.pi) = √(d:ℝ) / √Real.pi := Real.sqrt_div' _ hpi.le
  have e2 : √(Real.pi * d) = √Real.pi * √(d:ℝ) := Real.sqrt_mul hpi.le _
  have sd : √(d:ℝ)^2 = d := Real.sq_sqrt hdpos.le
  have sp : √Real.pi^2 = Real.pi := Real.sq_sqrt hpi.le
  have hsd : 0 < √(d:ℝ) := Real.sqrt_pos.2 hdpos
  have hsp : 0 < √Real.pi := Real.sqrt_pos.2 hpi
  have hc : (0:ℝ) < ((2*d).choose d : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  rw [e1, e2]
  field_simp
  exact sd

theorem part4 : Tendsto arrangementMean atTop atTop := by
  have hsq : Tendsto (fun d : ℕ => √((d:ℝ) / Real.pi)) atTop atTop := by
    refine Real.tendsto_sqrt_atTop.comp ?_
    exact Tendsto.atTop_div_const Real.pi_pos tendsto_natCast_atTop_atTop
  have := part5.pos_mul_atTop one_pos hsq
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd
  have : 0 < √((d:ℝ) / Real.pi) := Real.sqrt_pos.2 (div_pos hdpos Real.pi_pos)
  field_simp


end OMA.X_mo_441982

theorem OMA.solution : type_of% @OMA.S_mo_441982.main :=
  ⟨OMA.X_mo_441982.coeff_eq, OMA.X_mo_441982.part2, OMA.X_mo_441982.part3,
    OMA.X_mo_441982.part4, OMA.X_mo_441982.part5, OMA.X_mo_441982.part6⟩

end
