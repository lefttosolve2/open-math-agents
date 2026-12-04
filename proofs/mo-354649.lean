import OMAStatements.S_mo_354649
import Mathlib

namespace OMA.MO354649
open OMA.S_mo_354649

/-- Words of length `n`. -/
def L : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n+1 => (L n).image (fun x => x ++ [false]) ∪ (L n).image (fun x => x ++ [true])

/-- Words of length `< n`. -/
def U : ℕ → Finset (List Bool)
  | 0 => ∅
  | n+1 => U n ∪ L n

lemma mem_L (x : List Bool) : x ∈ L x.length := by
  induction x using List.reverseRecOn with
  | nil => simp [L]
  | append_singleton xs a ih =>
    simp only [List.length_append, List.length_singleton, L, Finset.mem_union, Finset.mem_image]
    cases a
    · left; exact ⟨xs, ih, rfl⟩
    · right; exact ⟨xs, ih, rfl⟩

lemma mem_U (x : List Bool) (n : ℕ) (h : x.length < n) : x ∈ U n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [U, Finset.mem_union]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    · left; exact ih h
    · right; rw [← h]; exact mem_L x

lemma sum_L_succ (F : List Bool → ℝ) (n : ℕ) :
    ∑ x ∈ L (n+1), F x = ∑ x ∈ L n, (F (x ++ [false]) + F (x ++ [true])) := by
  have hd : Disjoint ((L n).image (fun x => x ++ [false]))
      ((L n).image (fun x => x ++ [true])) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_image] at ha hb
    obtain ⟨y, -, rfl⟩ := ha
    obtain ⟨z, -, hz⟩ := hb
    have := (List.append_inj' hz rfl).2
    simp at this
  have hi : ∀ b : Bool, ∀ x ∈ L n, ∀ y ∈ L n, x ++ [b] = y ++ [b] → x = y := by
    intro b x _ y _ h
    exact (List.append_inj' h rfl).1
  show ∑ x ∈ (L n).image (fun x => x ++ [false]) ∪ (L n).image (fun x => x ++ [true]), F x = _
  rw [Finset.sum_union hd, Finset.sum_image (hi false), Finset.sum_image (hi true),
    Finset.sum_add_distrib]

lemma key1 (s t : ℝ) (hs : 0 ≤ s) (h : 0 < s → 0 < t) :
    s ^ 2 * Real.log (t ^ 2 / s ^ 2) ≤ 2 * (s * t - s ^ 2) := by
  rcases hs.eq_or_lt with rfl | hs'
  · simp
  · have ht' := h hs'
    have h1 : Real.log (t ^ 2 / s ^ 2) = 2 * Real.log (t / s) := by
      rw [← div_pow, Real.log_pow]; norm_num
    have h2 : Real.log (t / s) ≤ t / s - 1 := Real.log_le_sub_one_of_pos (div_pos ht' hs')
    rw [h1]
    have h3 : s ^ 2 * (2 * Real.log (t / s)) ≤ s ^ 2 * (2 * (t / s - 1)) := by gcongr
    have h4 : s ^ 2 * (2 * (t / s - 1)) = 2 * (s * t - s ^ 2) := by
      field_simp
    linarith

lemma key2 (a0 a1 b0 b1 : ℝ) (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1)
    (ha : a0 + a1 = 1) (hb : b0 + b1 = 1) (h0 : 0 < a0 → 0 < b0) (h1 : 0 < a1 → 0 < b1) :
    a0 * Real.log (b0 / a0) + a1 * Real.log (b1 / a1) ≤ -(a0 - b0) ^ 2 / 4 := by
  obtain ⟨s0, hs0, rfl⟩ : ∃ s, 0 ≤ s ∧ a0 = s ^ 2 := ⟨√a0, Real.sqrt_nonneg _, (Real.sq_sqrt ha0).symm⟩
  obtain ⟨s1, hs1, rfl⟩ : ∃ s, 0 ≤ s ∧ a1 = s ^ 2 := ⟨√a1, Real.sqrt_nonneg _, (Real.sq_sqrt ha1).symm⟩
  obtain ⟨t0, ht0, rfl⟩ : ∃ s, 0 ≤ s ∧ b0 = s ^ 2 := ⟨√b0, Real.sqrt_nonneg _, (Real.sq_sqrt hb0).symm⟩
  obtain ⟨t1, ht1, rfl⟩ : ∃ s, 0 ≤ s ∧ b1 = s ^ 2 := ⟨√b1, Real.sqrt_nonneg _, (Real.sq_sqrt hb1).symm⟩
  have e0 := key1 s0 t0 hs0 (fun h => by
    have := h0 (by positivity)
    rcases ht0.eq_or_lt with rfl | h'
    · simp at this
    · exact h')
  have e1 := key1 s1 t1 hs1 (fun h => by
    have := h1 (by positivity)
    rcases ht1.eq_or_lt with rfl | h'
    · simp at this
    · exact h')
  have hs0' : s0 ≤ 1 := by nlinarith
  have ht0' : t0 ≤ 1 := by nlinarith
  have hsum : (s0 + t0) ^ 2 ≤ 4 := by nlinarith
  have hfac : (s0 ^ 2 - t0 ^ 2) ^ 2 = (s0 - t0) ^ 2 * (s0 + t0) ^ 2 := by ring
  have hle : (s0 - t0) ^ 2 * (s0 + t0) ^ 2 ≤ (s0 - t0) ^ 2 * 4 :=
    mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
  nlinarith [sq_nonneg (s1 - t1)]

lemma key3 (p0 p1 q0 q1 : ℝ) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hq0 : 0 ≤ q0) (hq1 : 0 ≤ q1)
    (hp : 0 < p0 + p1) (hq : 0 < q0 + q1) (h0 : 0 < p0 → 0 < q0) (h1 : 0 < p1 → 0 < q1) :
    p0 * Real.log (q0 / p0) + p1 * Real.log (q1 / p1) ≤
      (p0 + p1) * Real.log ((q0 + q1) / (p0 + p1))
        - (p0 + p1) / 4 * (p0 / (p0 + p1) - q0 / (q0 + q1)) ^ 2 := by
  set p := p0 + p1 with hpdef
  set q := q0 + q1 with hqdef
  have hpne : p ≠ 0 := hp.ne'
  have hqne : q ≠ 0 := hq.ne'
  have k := key2 (p0 / p) (p1 / p) (q0 / q) (q1 / q) (by positivity) (by positivity)
    (by positivity) (by positivity)
    (by rw [← add_div, ← hpdef]; exact div_self hpne)
    (by rw [← add_div, ← hqdef]; exact div_self hqne)
    (fun h => div_pos (h0 (by
      rcases hp0.eq_or_lt with h' | h'
      · rw [← h'] at h; simp at h
      · exact h')) hq)
    (fun h => div_pos (h1 (by
      rcases hp1.eq_or_lt with h' | h'
      · rw [← h'] at h; simp at h
      · exact h')) hq)
  have aux : ∀ pi qi : ℝ, 0 ≤ pi → (0 < pi → 0 < qi) →
      pi * Real.log (qi / pi) =
        p * (pi / p * Real.log ((qi / q) / (pi / p))) + pi * Real.log (q / p) := by
    intro pi qi hpi hi
    rcases hpi.eq_or_lt with h' | h'
    · rw [← h']; simp
    · have hqi := hi h'
      have e : (qi / q) / (pi / p) = (qi / pi) / (q / p) := by
        field_simp
      rw [e, Real.log_div (div_pos hqi h').ne' (div_pos hq hp).ne']
      field_simp
      ring
  rw [aux p0 q0 hp0 h0, aux p1 q1 hp1 h1]
  have hk : p * (p0 / p * Real.log ((q0 / q) / (p0 / p))) + p * (p1 / p * Real.log ((q1 / q) / (p1 / p)))
      ≤ p * (-(p0 / p - q0 / q) ^ 2 / 4) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left k hp.le
  have hsplit : p * Real.log (q / p) = p0 * Real.log (q / p) + p1 * Real.log (q / p) := by
    rw [hpdef]; ring
  nlinarith

/-- The point mass on the constant path `b b b ...`. -/
noncomputable def pt (b : Bool) (x : List Bool) : ℝ :=
  if x = List.replicate x.length b then 1 else 0

lemma pt_tree (b : Bool) : IsTreeMeasure (pt b) := by
  refine ⟨by simp [pt], fun x => by unfold pt; split_ifs <;> norm_num, fun x => ?_⟩
  have hrep : ∀ c : Bool, (x ++ [c] = List.replicate (x ++ [c]).length b) ↔
      (x = List.replicate x.length b ∧ c = b) := by
    intro c
    rw [List.length_append, List.length_singleton, List.replicate_succ']
    constructor
    · intro h
      have := List.append_inj' h rfl
      exact ⟨this.1, by simpa using this.2⟩
    · rintro ⟨h1, rfl⟩
      rw [← h1]
  unfold pt
  simp only [hrep]
  by_cases hx : x = List.replicate x.length b
  · rw [if_pos hx]
    cases b
    · rw [if_pos ⟨hx, rfl⟩, if_neg (fun h => by simpa using h.2)]; norm_num
    · rw [if_neg (fun h => by simpa using h.2), if_pos ⟨hx, rfl⟩]; norm_num
  · rw [if_neg hx, if_neg (fun h => hx h.1), if_neg (fun h => hx h.1)]; norm_num

/-- The main estimate. -/
lemma main_bound (c : ℝ) (hc : 0 < c) (P Q : List Bool → ℝ) (T : Set (List Bool))
    (hP : IsTreeMeasure P) (hQ : IsTreeMeasure Q) (hT : ∀ x ∈ T, c * P x ≤ Q x)
    (s : Finset T) :
    ∑ x ∈ s, term P Q x ≤ 16 * (Real.log (1 + c) - Real.log c) := by
  classical
  obtain ⟨hP0, hPn, hPs⟩ := hP
  obtain ⟨hQ0, hQn, hQs⟩ := hQ
  set Q' : List Bool → ℝ := fun x => Q x + c * P x with hQ'
  set Φ : List Bool → ℝ := fun x => P x * Real.log (Q' x / P x) with hΦ
  set gg : List Bool → ℝ := fun x =>
    P x / 4 * (P (x ++ [false]) / P x - Q' (x ++ [false]) / Q' x) ^ 2 with hgg
  set g : List Bool → ℝ := fun x => if x ∈ T then term P Q x else 0 with hg
  have hQ'n : ∀ x, 0 ≤ Q' x := fun x => add_nonneg (hQn x) (mul_nonneg hc.le (hPn x))
  have hQ's : ∀ x, Q' x = Q' (x ++ [false]) + Q' (x ++ [true]) := by
    intro x; simp only [hQ']; rw [hQs x, hPs x]; ring
  have hQ'pos : ∀ x, 0 < P x → 0 < Q' x := fun x h =>
    add_pos_of_nonneg_of_pos (hQn x) (mul_pos hc h)
  have hggn : ∀ x, 0 ≤ gg x := fun x =>
    mul_nonneg (div_nonneg (hPn x) (by norm_num)) (sq_nonneg _)
  -- one step
  have step : ∀ x, Φ (x ++ [false]) + Φ (x ++ [true]) + gg x ≤ Φ x := by
    intro x
    rcases (hPn x).eq_or_lt with h | h
    · have h0 : P (x ++ [false]) = 0 := by
        have := hPs x; have := hPn (x ++ [false]); have := hPn (x ++ [true]); linarith
      have h1 : P (x ++ [true]) = 0 := by
        have := hPs x; have := hPn (x ++ [false]); have := hPn (x ++ [true]); linarith
      simp only [hΦ, hgg, h0, h1, ← h]; simp
    · have k := key3 (P (x ++ [false])) (P (x ++ [true])) (Q' (x ++ [false])) (Q' (x ++ [true]))
        (hPn _) (hPn _) (hQ'n _) (hQ'n _) (by rw [← hPs x]; exact h)
        (by rw [← hQ's x]; exact hQ'pos x h) (hQ'pos _) (hQ'pos _)
      rw [← hPs x, ← hQ's x] at k
      simp only [hΦ, hgg]
      linarith
  -- comparison of the summand with gg
  have hterm : ∀ x ∈ T, term P Q x ≤ 16 * gg x := by
    intro x hx
    rcases (hPn x).eq_or_lt with h | h
    · simp only [term, hgg, ← h]; simp
    · have hQx : 0 < Q x := lt_of_lt_of_le (mul_pos hc h) (hT x hx)
      have hQ'x : 0 < Q' x := hQ'pos x h
      have hle : Q' x ≤ 2 * Q x := by simp only [hQ']; have := hT x hx; linarith
      set D' := P (x ++ [false]) / P x - Q' (x ++ [false]) / Q' x with hD'
      have hD : P (x ++ [false]) / P x - Q (x ++ [false]) / Q x = D' * (Q' x / Q x) := by
        rw [hD']
        simp only [hQ']
        have h1 : Q x + c * P x ≠ 0 := hQ'x.ne'
        field_simp
        ring
      have hr0 : 0 ≤ Q' x / Q x := div_nonneg hQ'x.le hQx.le
      have hr : Q' x / Q x ≤ 2 := by rw [div_le_iff₀ hQx]; exact hle
      have hr2 : (Q' x / Q x) ^ 2 ≤ 4 := by nlinarith
      have e1 : term P Q x = P x * (D' ^ 2 * (Q' x / Q x) ^ 2) := by
        unfold term; rw [hD]; ring
      have e2 : 16 * gg x = P x * (D' ^ 2 * 4) := by simp only [hgg]; ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr2 (sq_nonneg _)) h.le
  have hgle : ∀ x, g x ≤ 16 * (Φ x - Φ (x ++ [false]) - Φ (x ++ [true])) := by
    intro x
    have := step x
    have := hggn x
    by_cases hx : x ∈ T
    · have := hterm x hx
      simp only [hg, if_pos hx]; linarith
    · simp only [hg, if_neg hx]; linarith
  have hgn : ∀ x, 0 ≤ g x := by
    intro x
    simp only [hg]
    split_ifs
    · exact mul_nonneg (hPn x) (sq_nonneg _)
    · exact le_refl _
  -- level sums
  have hlev : ∀ n, ∑ x ∈ L n, g x ≤ 16 * (∑ x ∈ L n, Φ x - ∑ x ∈ L (n+1), Φ x) := by
    intro n
    rw [sum_L_succ, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    have := hgle x
    linarith
  have hU : ∀ n, ∑ x ∈ U n, g x ≤ 16 * (Φ [] - ∑ x ∈ L n, Φ x) := by
    intro n
    induction n with
    | zero => simp [U, L]
    | succ n ih =>
      have h1 : ∑ x ∈ U (n+1), g x ≤ ∑ x ∈ U n, g x + ∑ x ∈ L n, g x := by
        have := Finset.sum_union_inter (s₁ := U n) (s₂ := L n) (f := g)
        have h2 : 0 ≤ ∑ x ∈ U n ∩ L n, g x := Finset.sum_nonneg (fun x _ => hgn x)
        show ∑ x ∈ U n ∪ L n, g x ≤ _
        linarith
      have := hlev n
      linarith
  have hmass : ∀ n, ∑ x ∈ L n, P x = 1 := by
    intro n
    induction n with
    | zero => simp [L, hP0]
    | succ n ih =>
      rw [sum_L_succ, ← ih]
      exact Finset.sum_congr rfl (fun x _ => (hPs x).symm)
  have hΦlow : ∀ x, P x * Real.log c ≤ Φ x := by
    intro x
    rcases (hPn x).eq_or_lt with h | h
    · simp only [hΦ, ← h]; simp
    · simp only [hΦ]
      apply mul_le_mul_of_nonneg_left _ h.le
      apply Real.log_le_log hc
      rw [le_div_iff₀ h]
      simp only [hQ']
      have := hQn x
      linarith
  have hSlow : ∀ n, Real.log c ≤ ∑ x ∈ L n, Φ x := by
    intro n
    calc Real.log c = ∑ x ∈ L n, P x * Real.log c := by rw [← Finset.sum_mul, hmass, one_mul]
      _ ≤ ∑ x ∈ L n, Φ x := Finset.sum_le_sum (fun x _ => hΦlow x)
  have hΦ0 : Φ [] = Real.log (1 + c) := by
    simp only [hΦ, hQ', hP0, hQ0]; simp
  -- the finite set
  set F : Finset (List Bool) := s.map (Function.Embedding.subtype _) with hF
  set n := F.sup List.length + 1 with hn
  have hsub : F ⊆ U n := by
    intro y hy
    apply mem_U
    have : y.length ≤ F.sup List.length := Finset.le_sup (f := List.length) hy
    omega
  have e : ∑ x ∈ s, term P Q x = ∑ y ∈ F, g y := by
    rw [hF, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro x _
    simp [hg, x.2]
  rw [e]
  calc ∑ y ∈ F, g y ≤ ∑ y ∈ U n, g y :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hgn x)
    _ ≤ 16 * (Φ [] - ∑ x ∈ L n, Φ x) := hU n
    _ ≤ 16 * (Real.log (1 + c) - Real.log c) := by
        have := hSlow n
        rw [hΦ0]; linarith

end OMA.MO354649

open OMA.S_mo_354649 OMA.MO354649 in
theorem OMA.solution : type_of% @OMA.S_mo_354649.main := by
  refine ⟨⟨32, 1 / 2, by norm_num, ?_⟩, ?_⟩
  · intro c hc hc2 P Q T hP hQ hT
    have hb : ∀ s : Finset T, ∑ x ∈ s, term P Q x ≤ 32 * (-Real.log c) := by
      intro s
      have h1 := main_bound c hc P Q T hP hQ (fun x hx => (hT x hx).1) s
      have h6 : Real.log (1 + c) ≤ Real.log 2 := Real.log_le_log (by linarith) (by linarith)
      have h4 : Real.log c ≤ Real.log (1 / 2) := Real.log_le_log hc hc2.le
      have h5 : Real.log (1 / 2 : ℝ) = - Real.log 2 := by
        rw [one_div, Real.log_inv]
      linarith
    have hnn : (0 : T → ℝ) ≤ fun x : T => term P Q x := by
      intro x
      exact mul_nonneg (hP.2.1 x) (sq_nonneg _)
    exact ⟨summable_of_sum_le hnn hb, Real.tsum_le_of_sum_le hnn hb⟩
  · rintro ⟨C, hC⟩
    set c : ℝ := Real.exp (-(1 / (2 * (|C| + 1)))) with hcdef
    have hpos : 0 < 1 / (2 * (|C| + 1)) := by positivity
    have hc0 : 0 < c := Real.exp_pos _
    have hc1 : c < 1 := by
      have := Real.exp_lt_exp.mpr (neg_neg_of_pos hpos)
      rwa [Real.exp_zero] at this
    have h := (hC c hc0 hc1 (pt false) (pt true) {[]} (pt_tree false) (pt_tree true)
      (by
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        simp only [pt]
        simp
        exact hc1.le)).2
    rw [tsum_singleton ([] : List Bool) (fun x => term (pt false) (pt true) x)] at h
    have ht : term (pt false) (pt true) [] = 1 := by
      simp [term, pt]
    rw [ht, hcdef, Real.log_exp] at h
    have h7 : C * (1 / (2 * (|C| + 1))) ≤ 1 / 2 := by
      have : C ≤ |C| + 1 := by have := le_abs_self C; linarith
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    linarith
