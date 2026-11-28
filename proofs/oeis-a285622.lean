import OMAStatements.S_oeis_a285622
import Mathlib

namespace OMA.S_oeis_a285622.P

/-- The morphism of the statement, under the name used in this file. -/
def sigma : ℕ → List ℕ
  | 0 => [1, 1]
  | _ => [1, 0, 0, 1]

def iter (k : ℕ) : List ℕ := (fun w : List ℕ => w.flatMap sigma)^[k] [1]

/-- The positions counted from 1. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => 1 ≤ i ∧ (iter i).getD (i - 1) 0 = 0) (n - 1)

/-- Weight of a letter: p for 0, q for anything else. -/
def wt (p q : ℝ) : ℕ → ℝ
  | 0 => p
  | _ => q

/-- Weight of a word. -/
def W (p q : ℝ) : List ℕ → ℝ
  | [] => 0
  | y :: v => wt p q y + W p q v

theorem W_append (p q : ℝ) (u v : List ℕ) : W p q (u ++ v) = W p q u + W p q v := by
  induction u with
  | nil => simp [W]
  | cons x u ih => simp only [List.cons_append, W, ih]; ring

/-- A morphism whose letter images have weights mu * p and mu * q multiplies weights by mu. -/
theorem W_flatMap (f : ℕ → List ℕ) (p q p' q' mu : ℝ) (h0 : W p' q' (f 0) = mu * p)
    (h1 : ∀ y, W p' q' (f (y + 1)) = mu * q) (u : List ℕ) :
    W p' q' (u.flatMap f) = mu * W p q u := by
  induction u with
  | nil => simp [W]
  | cons x u ih =>
    rw [List.flatMap_cons, W_append, ih]
    rcases x with _ | x
    · rw [h0]; simp only [W, wt]; ring
    · rw [h1]; simp only [W, wt]; ring

/-- `Chk B p q c v`: the bound B holds before every letter of v, the weight before v being c. -/
def Chk (B : ℝ → ℕ → Prop) (p q : ℝ) : ℝ → List ℕ → Prop
  | _, [] => True
  | c, y :: v => B c y ∧ Chk B p q (c + wt p q y) v

theorem Chk_spec (B : ℝ → ℕ → Prop) (p q : ℝ) : ∀ (v : List ℕ) (c : ℝ), Chk B p q c v →
    ∀ t, t < v.length → B (c + W p q (v.take t)) (v.getD t 0) := by
  intro v
  induction v with
  | nil => intro c _ t ht; simp at ht
  | cons y v ih =>
    intro c h t ht
    rcases t with _ | t
    · simpa [W] using h.1
    · have := ih (c + wt p q y) h.2 t (by simpa using ht)
      simp only [List.take_succ_cons, W, List.getD_cons_succ]
      rw [← add_assoc]
      exact this

/-- If B holds before every letter of u (after the word pre), then B' holds before every letter
of the image of u (after the image of pre). -/
theorem step (f : ℕ → List ℕ) (p q p' q' mu : ℝ) (B B' : ℝ → ℕ → Prop)
    (h0 : W p' q' (f 0) = mu * p) (h1 : ∀ y, W p' q' (f (y + 1)) = mu * q)
    (hc : ∀ e x, B e x → Chk B' p' q' (mu * e) (f x)) :
    ∀ (u pre : List ℕ), (∀ j, j < u.length → B (W p q (pre ++ u.take j)) (u.getD j 0)) →
      ∀ L, L < (u.flatMap f).length →
        B' (W p' q' (pre.flatMap f ++ (u.flatMap f).take L)) ((u.flatMap f).getD L 0) := by
  intro u
  induction u with
  | nil => intro pre _ L hL; simp at hL
  | cons x u ih =>
    intro pre hb L hL
    rw [List.flatMap_cons] at hL ⊢
    rcases Nat.lt_or_ge L (f x).length with h | h
    · have hb0 := hb 0 (by simp)
      rw [List.take_zero, List.append_nil, List.getD_cons_zero] at hb0
      have := Chk_spec B' p' q' (f x) _ (hc _ _ hb0) L h
      rw [List.take_append_of_le_length (by omega), List.getD_append _ _ _ _ h, W_append,
        W_flatMap f p q p' q' mu h0 h1]
      exact this
    · obtain ⟨M, rfl⟩ : ∃ M, L = (f x).length + M := ⟨L - (f x).length, by omega⟩
      have hb' : ∀ j, j < u.length → B (W p q ((pre ++ [x]) ++ u.take j)) (u.getD j 0) := by
        intro j hj
        have := hb (j + 1) (by simp; omega)
        rw [List.take_succ_cons, List.getD_cons_succ] at this
        rw [List.append_assoc, List.singleton_append]
        exact this
      have := ih (pre ++ [x]) hb' M (by rw [List.length_append] at hL; omega)
      rw [List.flatMap_append, List.flatMap_singleton, List.append_assoc] at this
      rw [List.take_length_add_append, List.getD_append_right _ _ _ _ (by omega),
        Nat.add_sub_cancel_left]
      exact this

/-- A chain of words, each a proper prefix of the next. -/
def Chain (w : ℕ → List ℕ) : Prop := ∀ k, ∃ t, t ≠ [] ∧ w (k + 1) = w k ++ t

theorem chain_of (g : List ℕ → List ℕ) (hg : ∀ u v, g (u ++ v) = g u ++ g v)
    (hne : ∀ u, u ≠ [] → g u ≠ []) (w : ℕ → List ℕ) (hw : ∀ k, w (k + 1) = g (w k))
    (t0 : List ℕ) (ht0 : t0 ≠ []) (h01 : w 1 = w 0 ++ t0) : Chain w := by
  intro k
  induction k with
  | zero => exact ⟨t0, ht0, h01⟩
  | succ k ih =>
    obtain ⟨t, ht, h⟩ := ih
    exact ⟨g t, hne t ht, by rw [hw (k + 1), h, hg, ← hw k, h]⟩

theorem chain_mono (w : ℕ → List ℕ) (hw : Chain w) {j k : ℕ} (h : j ≤ k) :
    ∃ t, w k = w j ++ t := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ k _ ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨s, _, hs⟩ := hw k
    exact ⟨t ++ s, by rw [hs, ht, List.append_assoc]⟩

theorem chain_len (w : ℕ → List ℕ) (hw : Chain w) (k : ℕ) : k ≤ (w k).length := by
  induction k with
  | zero => omega
  | succ k ih =>
    obtain ⟨t, ht, h⟩ := hw k
    have : 1 ≤ t.length := List.length_pos_iff.2 ht
    rw [h, List.length_append]
    omega

/-- Every word of the chain long enough to contain position i agrees with `w (i + 1)` there. -/
theorem chain_agree (w : ℕ → List ℕ) (hw : Chain w) (K i : ℕ) (h1 : 1 ≤ i)
    (h2 : i ≤ (w K).length) : (w i).getD (i - 1) 0 = (w K).getD (i - 1) 0 := by
  have hl := chain_len w hw i
  rcases le_total i K with h | h
  · obtain ⟨t, ht⟩ := chain_mono w hw h
    rw [ht, List.getD_append _ _ _ _ (by omega)]
  · obtain ⟨t, ht⟩ := chain_mono w hw h
    rw [ht, List.getD_append _ _ _ _ (by omega)]

theorem chain_count (w : ℕ → List ℕ) (hw : Chain w) (l K m : ℕ) (hm : m ≤ (w K).length) :
    Nat.count (fun i => 1 ≤ i ∧ (w i).getD (i - 1) 0 = l) (m + 1) = ((w K).take m).count l := by
  induction m with
  | zero => simp [Nat.count_succ]
  | succ m ih =>
    have hlt : m < (w K).length := by omega
    rw [Nat.count_succ, ih (by omega), List.take_add_one, List.getElem?_eq_getElem hlt,
      Option.toList_some, List.count_append, List.count_singleton]
    have hag := chain_agree w hw K (m + 1) (by omega) (by omega)
    rw [show (w K).getD (m + 1 - 1) 0 = (w K)[m] by
      rw [Nat.add_sub_cancel, List.getD_eq_getElem (w K) 0 hlt]] at hag
    rw [hag]
    by_cases h : (w K)[m] = l
    · simp [h]
    · simp [h]

/-- The letter l occurs infinitely often when r * (number of l) - length is bounded below on
the prefixes. -/
theorem chain_inf (w : ℕ → List ℕ) (hw : Chain w) (l : ℕ) (r lo : ℝ) (hr : 0 < r)
    (hb : ∀ K L, L < (w K).length → lo ≤ r * (((w K).take L).count l : ℝ) - L) :
    (Set.ofPred (fun i => 1 ≤ i ∧ (w i).getD (i - 1) 0 = l)).Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨L, hL⟩ := exists_nat_gt (r * (hfin.toFinset.card : ℝ) - lo)
  have hlen := chain_len w hw (L + 1)
  have h1 := hb (L + 1) L (by omega)
  have h2 := chain_count w hw l (L + 1) L (by omega)
  have h3 : Nat.count (fun i => 1 ≤ i ∧ (w i).getD (i - 1) 0 = l) (L + 1) ≤ hfin.toFinset.card :=
    Nat.count_le_card hfin _
  rw [h2] at h3
  have h4 : (((w (L + 1)).take L).count l : ℝ) ≤ (hfin.toFinset.card : ℝ) := by exact_mod_cast h3
  nlinarith

/-- The n-th position of l: the letter there, and the count of l before it. -/
theorem chain_nth (w : ℕ → List ℕ) (hw : Chain w) (l : ℕ)
    (hinf : (Set.ofPred (fun i => 1 ≤ i ∧ (w i).getD (i - 1) 0 = l)).Infinite) (n : ℕ)
    (hn : 1 ≤ n) : ∃ K L, L < (w K).length ∧ (w K).getD L 0 = l ∧
      Nat.nth (fun i => 1 ≤ i ∧ (w i).getD (i - 1) 0 = l) (n - 1) = L + 1 ∧
      ((w K).take L).count l + 1 = n := by
  have hp : 1 ≤ Nat.nth (fun i => 1 ≤ i ∧ (w i).getD (i - 1) 0 = l) (n - 1) ∧
      (w (Nat.nth (fun i => 1 ≤ i ∧ (w i).getD (i - 1) 0 = l) (n - 1))).getD
        (Nat.nth (fun i => 1 ≤ i ∧ (w i).getD (i - 1) 0 = l) (n - 1) - 1) 0 = l :=
    Nat.nth_mem_of_infinite hinf (n - 1)
  have hc := Nat.count_nth_of_infinite hinf (n - 1)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hp.1
  rw [hm] at hp hc
  have hlen := chain_len w hw (m + 1)
  have h1 := chain_count w hw l (m + 1) m (by omega)
  refine ⟨m + 1, m, by omega, ?_, hm, ?_⟩
  · exact hp.2
  · have h2 := chain_count w hw l (m + 1) (m + 1) (by omega)
    rw [Nat.count_succ, hc, if_pos hp] at h2
    have h3 : ((w (m + 1)).take (m + 1)).count l = ((w (m + 1)).take m).count l + 1 := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
        List.count_append, List.count_singleton]
      have := hp.2
      rw [Nat.add_sub_cancel, List.getD_eq_getElem _ 0 (by omega)] at this
      simp [this]
    omega

theorem W_count0 (p q : ℝ) (u : List ℕ) :
    W p q u = (p - q) * (u.count 0 : ℝ) + q * (u.length : ℝ) := by
  induction u with
  | nil => simp [W]
  | cons x u ih =>
    rcases x with _ | x
    · simp only [W, wt, ih, List.count_cons_self, List.length_cons]; push_cast; ring
    · rw [List.count_cons_of_ne (by omega)]
      simp only [W, wt, ih, List.length_cons]; push_cast; ring

theorem W_count1 (p q : ℝ) (u : List ℕ) (hu : ∀ y ∈ u, y ≤ 1) :
    W p q u = (q - p) * (u.count 1 : ℝ) + p * (u.length : ℝ) := by
  induction u with
  | nil => simp [W]
  | cons x u ih =>
    have hx : x ≤ 1 := hu x (by simp)
    have ih' := ih (fun y hy => hu y (by simp [hy]))
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hx with rfl | rfl
    · rw [List.count_cons_of_ne (by omega)]
      simp only [W, wt, ih', List.length_cons]; push_cast; ring
    · simp only [W, wt, ih', List.count_cons_self, List.length_cons]; push_cast; ring

theorem bin_flatMap (f : ℕ → List ℕ) (hf : ∀ x, ∀ y ∈ f x, y ≤ 1) (u : List ℕ) :
    ∀ y ∈ u.flatMap f, y ≤ 1 := by
  intro y hy
  rw [List.mem_flatMap] at hy
  obtain ⟨x, _, hx⟩ := hy
  exact hf x y hx

theorem flatMap_ne (f : ℕ → List ℕ) (hf : ∀ x, f x ≠ []) (u : List ℕ) (hu : u ≠ []) :
    u.flatMap f ≠ [] := by
  cases u with
  | nil => exact absurd rfl hu
  | cons x u => rw [List.flatMap_cons]; simp [hf x]

theorem chain_map (f : ℕ → List ℕ) (hf : ∀ x, f x ≠ []) (v : ℕ → List ℕ) (hv : Chain v) :
    Chain (fun k => (v k).flatMap f) := by
  intro k
  obtain ⟨t, ht, h⟩ := hv k
  exact ⟨t.flatMap f, flatMap_ne f hf t ht, by simp only [h, List.flatMap_append]⟩

/-- The bound B holds before every letter of u. -/
def Bnd (B : ℝ → ℕ → Prop) (p q : ℝ) (u : List ℕ) : Prop :=
  ∀ L, L < u.length → B (W p q (u.take L)) (u.getD L 0)

theorem Bnd_step (f : ℕ → List ℕ) (p q p' q' mu : ℝ) (B B' : ℝ → ℕ → Prop)
    (h0 : W p' q' (f 0) = mu * p) (h1 : ∀ y, W p' q' (f (y + 1)) = mu * q)
    (hc : ∀ e x, B e x → Chk B' p' q' (mu * e) (f x)) (u : List ℕ) (hu : Bnd B p q u) :
    Bnd B' p' q' (u.flatMap f) := by
  intro L hL
  have := step f p q p' q' mu B B' h0 h1 hc u []
    (fun j hj => by rw [List.nil_append]; exact hu j hj) L hL
  rw [List.flatMap_nil, List.nil_append] at this
  exact this

theorem W_flatMap_ge (f : ℕ → List ℕ) (p q th : ℝ) (h0 : th * p ≤ W p q (f 0))
    (h1 : ∀ y, th * q ≤ W p q (f (y + 1))) (u : List ℕ) :
    th * W p q u ≤ W p q (u.flatMap f) := by
  induction u with
  | nil => simp [W]
  | cons x u ih =>
    rw [List.flatMap_cons, W_append]
    rcases x with _ | x
    · have := h0
      simp only [W, wt]
      linarith
    · have := h1 x
      simp only [W, wt]
      linarith

theorem W_le_len (p q M : ℝ) (hp : p ≤ M) (hq : q ≤ M) (u : List ℕ) :
    W p q u ≤ M * (u.length : ℝ) := by
  induction u with
  | nil => simp [W]
  | cons x u ih =>
    rcases x with _ | x <;> simp only [W, wt, List.length_cons] <;> push_cast <;> linarith

theorem chain_len_mono (w : ℕ → List ℕ) (hw : Chain w) {j k : ℕ} (h : j ≤ k) :
    (w j).length ≤ (w k).length := by
  obtain ⟨t, ht⟩ := chain_mono w hw h
  rw [ht, List.length_append]
  omega

/-- Sublinearity of the discrepancy from a bound per level. -/
theorem sublin (w : ℕ → List ℕ) (hw : Chain w) (l : ℕ) (r : ℝ) (D : ℕ → ℝ) (A ρ c θ : ℝ)
    (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hρθ : ρ < θ) (hc : 0 < c)
    (H1 : ∀ k L, L < (w k).length → |r * (((w k).take L).count l : ℝ) - L| ≤ D k)
    (H2a : ∀ k, D (k + 1) ≤ A * ρ ^ k) (H2b : ∀ k, c * θ ^ k ≤ ((w k).length : ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ L0 : ℕ, ∀ K L, L0 ≤ L → L < (w K).length →
      |r * (((w K).take L).count l : ℝ) - L| ≤ ε * L := by
  have hθ : 0 < θ := lt_of_le_of_lt hρ hρθ
  have hq0 : 0 ≤ ρ / θ := div_nonneg hρ hθ.le
  have hq1 : ρ / θ < 1 := (div_lt_one hθ).2 hρθ
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hpos : 0 < ε * c / (A + 1) := by positivity
  obtain ⟨j, hj⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds hpos))
  refine ⟨(w j).length, fun K L hL0 hLK => ?_⟩
  have hex : ∃ k, L < (w k).length := ⟨K, hLK⟩
  have hk := Nat.find_spec hex
  have hkj : j < Nat.find hex := by
    by_contra h
    have := chain_len_mono w hw (Nat.le_of_not_lt h)
    omega
  obtain ⟨k', hk'⟩ : ∃ k', Nat.find hex = k' + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hmin : ¬ L < (w k').length := Nat.find_min hex (by omega)
  have hlen : ((w k').length : ℝ) ≤ L := by exact_mod_cast Nat.le_of_not_lt hmin
  rw [hk'] at hk
  have h1 := H1 (k' + 1) L hk
  have e1 := chain_count w hw l (k' + 1) L hk.le
  have e2 := chain_count w hw l K L hLK.le
  rw [← e2, e1]
  have h2 := H2a k'
  have h3 := H2b k'
  have h4 := hj k' (by omega)
  have hθk : 0 < θ ^ k' := pow_pos hθ k'
  have h5 : ρ ^ k' = (ρ / θ) ^ k' * θ ^ k' := by
    rw [div_pow, div_mul_cancel₀ _ hθk.ne']
  have h6 : (ρ / θ) ^ k' * (A + 1) < ε * c := by
    rw [lt_div_iff₀ (by linarith)] at h4
    exact h4
  have hqk : 0 ≤ (ρ / θ) ^ k' := pow_nonneg hq0 k'
  have h7 : A * ρ ^ k' ≤ ε * (c * θ ^ k') := by
    rw [h5]
    nlinarith [mul_nonneg hqk hθk.le, mul_le_mul_of_nonneg_right h6.le hθk.le]
  calc |r * (((w (k' + 1)).take L).count l : ℝ) - L| ≤ D (k' + 1) := h1
    _ ≤ A * ρ ^ k' := h2
    _ ≤ ε * (c * θ ^ k') := h7
    _ ≤ ε * (w k').length := mul_le_mul_of_nonneg_left h3 hε.le
    _ ≤ ε * L := mul_le_mul_of_nonneg_left hlen hε.le

theorem lim_generic (w : ℕ → List ℕ) (hw : Chain w) (l : ℕ) (r : ℝ) (hr : 0 < r)
    (hsub : ∀ ε : ℝ, 0 < ε → ∃ L0 : ℕ, ∀ K L, L0 ≤ L → L < (w K).length →
      |r * (((w K).take L).count l : ℝ) - L| ≤ ε * L) :
    Filter.Tendsto (fun n : ℕ =>
      (Nat.nth (fun i => 1 ≤ i ∧ (w i).getD (i - 1) 0 = l) (n - 1) : ℝ) / n)
      Filter.atTop (nhds r) := by
  have hinf : (Set.ofPred (fun i => 1 ≤ i ∧ (w i).getD (i - 1) 0 = l)).Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    obtain ⟨L0, h0⟩ := hsub (1 / 2) (by norm_num)
    obtain ⟨M, hM⟩ := exists_nat_gt (2 * r * (hfin.toFinset.card : ℝ))
    have hlen := chain_len w hw (L0 + M + 1)
    have h1 := h0 (L0 + M + 1) (L0 + M) (by omega) (by omega)
    have h2 := chain_count w hw l (L0 + M + 1) (L0 + M) (by omega)
    have h3 : Nat.count (fun i => 1 ≤ i ∧ (w i).getD (i - 1) 0 = l) (L0 + M + 1) ≤
        hfin.toFinset.card := Nat.count_le_card hfin _
    rw [h2] at h3
    have h4 : (((w (L0 + M + 1)).take (L0 + M)).count l : ℝ) ≤ (hfin.toFinset.card : ℝ) := by
      exact_mod_cast h3
    rw [abs_le] at h1
    push_cast at h1
    have hL0 : (0 : ℝ) ≤ L0 := Nat.cast_nonneg L0
    nlinarith [h1.1, mul_le_mul_of_nonneg_left h4 hr.le]
  rw [Metric.tendsto_atTop]
  intro η hη
  have hε : 0 < min (1 / 2) (η / (8 * r)) := lt_min (by norm_num) (by positivity)
  obtain ⟨L0, h0⟩ := hsub _ hε
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * (1 + r) / η)
  refine ⟨L0 + M + 2, fun n hn => ?_⟩
  obtain ⟨K, L, hL, -, han, hcnt⟩ := chain_nth w hw l hinf n (by omega)
  have hcl : ((w K).take L).count l ≤ L := by
    have := List.count_le_length (a := l) (l := (w K).take L)
    rw [List.length_take] at this
    omega
  have h1 := h0 K L (by omega) hL
  have he1 : min (1 / 2) (η / (8 * r)) ≤ 1 / 2 := min_le_left _ _
  have he2 : min (1 / 2) (η / (8 * r)) ≤ η / (8 * r) := min_le_right _ _
  have hn' : (n : ℝ) = (((w K).take L).count l : ℝ) + 1 := by
    rw [← hcnt]
    push_cast
    ring
  have hnM : (M : ℝ) + 2 ≤ n := by
    have : M + 2 ≤ n := by omega
    exact_mod_cast this
  have hn0 : (0 : ℝ) < n := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hLn : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  rw [han, Real.dist_eq]
  push_cast
  rw [abs_le] at h1
  have hX : (L : ℝ) ≤ 2 * r * n := by nlinarith [h1.1, h1.2]
  have he3 : min (1 / 2) (η / (8 * r)) * (8 * r) ≤ η := by
    have := mul_le_mul_of_nonneg_right he2 (show (0 : ℝ) ≤ 8 * r by positivity)
    rwa [div_mul_cancel₀ _ (show (8 * r : ℝ) ≠ 0 by positivity)] at this
  have hMη : 2 * (1 + r) < η * n := by
    rw [div_lt_iff₀ hη] at hM
    nlinarith
  have e : ((L : ℝ) + 1) / n - r = ((L : ℝ) + 1 - r * n) / n := by
    field_simp
  rw [e, abs_div, abs_of_pos hn0, div_lt_iff₀ hn0, abs_lt]
  have hεL : min (1 / 2) (η / (8 * r)) * L ≤ η * n / 4 := by
    have := mul_le_mul_of_nonneg_left hX hε.le
    nlinarith
  constructor <;> nlinarith [h1.1, h1.2]

theorem hs_sq : Real.sqrt 5 * Real.sqrt 5 = (5 : ℝ) := Real.mul_self_sqrt (by norm_num)

theorem s_lo : (2236067977 / 1000000000 : ℝ) < Real.sqrt 5 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

theorem s_hi : Real.sqrt 5 < (2236067978 / 1000000000 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

theorem sig_bin : ∀ x, ∀ y ∈ sigma x, y ≤ 1 := by
  intro x y hy
  rcases x with _ | x <;> simp [sigma] at hy <;> omega

theorem sig_ne : ∀ x, sigma x ≠ [] := by
  intro x
  rcases x with _ | x <;> simp [sigma]

/-- The j-th iterate of the morphism applied to the start letter. -/
def it (j : ℕ) : List ℕ := (fun w : List ℕ => w.flatMap sigma)^[j] [1]

theorem it_succ (j : ℕ) : it (j + 1) = (it j).flatMap sigma := by
  unfold it
  rw [Function.iterate_succ_apply']

theorem it_bin (j : ℕ) : ∀ y ∈ it j, y ≤ 1 := by
  cases j with
  | zero => simp [it]
  | succ j => rw [it_succ]; exact bin_flatMap sigma sig_bin _

theorem iter_succ (k : ℕ) : iter (k + 1) = (iter k).flatMap sigma := by
  unfold iter
  rw [Function.iterate_succ_apply']

theorem iter_eq (k : ℕ) : iter k = it (1 * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iter_succ, ih, show 1 * (k + 1) = 1 * k + 1 by ring, it_succ]

theorem iter_chain : Chain iter :=
  chain_of (fun u => u.flatMap sigma) (fun _ _ => List.flatMap_append)
    (flatMap_ne sigma sig_ne) iter iter_succ [0, 0, 1] (by simp) (by rfl)

theorem mu_pos : 0 < -((1 : ℝ) + (-1 : ℝ) * Real.sqrt 5) := by
  have h1 := s_lo
  have h2 := s_hi
  linarith

theorem mu_gap : 0 ≤ (2 : ℝ) - -((1 : ℝ) + (-1 : ℝ) * Real.sqrt 5) := by
  have h1 := s_lo
  have h2 := s_hi
  linarith

theorem e_0 : W ((1/2 : ℝ) + (1/2 : ℝ) * Real.sqrt 5) (-1 : ℝ) (sigma 0) = ((1 : ℝ) + (-1 : ℝ) * Real.sqrt 5) * ((1/2 : ℝ) + (1/2 : ℝ) * Real.sqrt 5) := by
  show (-1 : ℝ) + ((-1 : ℝ) + ((0 : ℝ))) = _
  linear_combination (1/2 : ℝ) * hs_sq

theorem e_1 (y : ℕ) : W ((1/2 : ℝ) + (1/2 : ℝ) * Real.sqrt 5) (-1 : ℝ) (sigma (y + 1)) = ((1 : ℝ) + (-1 : ℝ) * Real.sqrt 5) * (-1 : ℝ) := by
  show (-1 : ℝ) + (((1/2 : ℝ) + (1/2 : ℝ) * Real.sqrt 5) + (((1/2 : ℝ) + (1/2 : ℝ) * Real.sqrt 5) + ((-1 : ℝ) + ((0 : ℝ))))) = _
  linear_combination (0 : ℝ) * hs_sq

/-- The discrepancy bound at one level. -/
def BD (T : ℝ) (e : ℝ) (_ : ℕ) : Prop := |e| ≤ T

theorem cstep (T : ℝ) (hT : (4 : ℝ) ≤ T) :
    ∀ e x, BD T e x → Chk (BD ((2 : ℝ) * T)) ((1/2 : ℝ) + (1/2 : ℝ) * Real.sqrt 5) (-1 : ℝ) (((1 : ℝ) + (-1 : ℝ) * Real.sqrt 5) * e) (sigma x) := by
  intro e x h
  have h' : |e| ≤ T := h
  obtain ⟨h1, h2⟩ := abs_le.1 h'
  have hlo := s_lo
  have hhi := s_hi
  have hsq := hs_sq
  have hm1 := mul_nonneg (le_of_lt mu_pos) (sub_nonneg.2 h2)
  have hm2 := mul_nonneg (le_of_lt mu_pos) (show (0 : ℝ) ≤ e + T by linarith)
  have hm3 := mul_nonneg mu_gap (sub_nonneg.2 hT)
  rcases x with _ | x
  · show |((1 : ℝ) + (-1 : ℝ) * Real.sqrt 5) * e| ≤ (2 : ℝ) * T ∧
      |((1 : ℝ) + (-1 : ℝ) * Real.sqrt 5) * e + (-1 : ℝ)| ≤ (2 : ℝ) * T ∧ True
    refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, trivial⟩ <;> linarith
  · show |((1 : ℝ) + (-1 : ℝ) * Real.sqrt 5) * e| ≤ (2 : ℝ) * T ∧
      |((1 : ℝ) + (-1 : ℝ) * Real.sqrt 5) * e + (-1 : ℝ)| ≤ (2 : ℝ) * T ∧
      |((1 : ℝ) + (-1 : ℝ) * Real.sqrt 5) * e + (-1 : ℝ) + ((1/2 : ℝ) + (1/2 : ℝ) * Real.sqrt 5)| ≤ (2 : ℝ) * T ∧
      |((1 : ℝ) + (-1 : ℝ) * Real.sqrt 5) * e + (-1 : ℝ) + ((1/2 : ℝ) + (1/2 : ℝ) * Real.sqrt 5) + ((1/2 : ℝ) + (1/2 : ℝ) * Real.sqrt 5)| ≤ (2 : ℝ) * T ∧ True
    refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, trivial⟩ <;> linarith

theorem bound_it (j : ℕ) : Bnd (BD ((4 : ℝ) * (2 : ℝ) ^ j)) ((1/2 : ℝ) + (1/2 : ℝ) * Real.sqrt 5) (-1 : ℝ) (it j) := by
  induction j with
  | zero =>
    intro L hL
    have hL0 : L = 0 := by
      have : L < 1 := hL
      omega
    subst hL0
    show |(0 : ℝ)| ≤ (4 : ℝ) * (2 : ℝ) ^ 0
    norm_num
  | succ j ih =>
    rw [it_succ, show (4 : ℝ) * (2 : ℝ) ^ (j + 1) = (2 : ℝ) * ((4 : ℝ) * (2 : ℝ) ^ j) by ring]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    exact Bnd_step sigma _ _ _ _ _ (BD ((4 : ℝ) * (2 : ℝ) ^ j)) (BD ((2 : ℝ) * ((4 : ℝ) * (2 : ℝ) ^ j)))
      e_0 e_1 (cstep _ (by linarith)) _ ih

theorem g_0 : (288/89 : ℝ) * (1 : ℝ) ≤ W 1 (89/55 : ℝ) (sigma 0) := by
  show (288/89 : ℝ) * (1 : ℝ) ≤ (89/55 : ℝ) + ((89/55 : ℝ) + (0 : ℝ))
  norm_num

theorem g_1 (y : ℕ) : (288/89 : ℝ) * (89/55 : ℝ) ≤ W 1 (89/55 : ℝ) (sigma (y + 1)) := by
  show (288/89 : ℝ) * (89/55 : ℝ) ≤ (89/55 : ℝ) + ((1 : ℝ) + ((1 : ℝ) + ((89/55 : ℝ) + (0 : ℝ))))
  norm_num

theorem growth (j : ℕ) : (288/89 : ℝ) ^ j * (89/55 : ℝ) ≤ W 1 (89/55 : ℝ) (it j) := by
  induction j with
  | zero =>
    show (288/89 : ℝ) ^ 0 * (89/55 : ℝ) ≤ (89/55 : ℝ) + (0 : ℝ)
    norm_num
  | succ j ih =>
    rw [it_succ]
    have h := W_flatMap_ge sigma 1 (89/55 : ℝ) (288/89 : ℝ) g_0 g_1 (it j)
    have h2 : (288/89 : ℝ) ^ (j + 1) * (89/55 : ℝ) = (288/89 : ℝ) * ((288/89 : ℝ) ^ j * (89/55 : ℝ)) := by ring
    rw [h2]
    have h3 : (288/89 : ℝ) * ((288/89 : ℝ) ^ j * (89/55 : ℝ)) ≤ (288/89 : ℝ) * W 1 (89/55 : ℝ) (it j) :=
      mul_le_mul_of_nonneg_left ih (by norm_num)
    linarith

theorem r_pos : (0 : ℝ) < (((3 + Real.sqrt 5) / 2) : ℝ) := by
  have hlo := s_lo
  have hhi := s_hi
  linarith

theorem H1 (k L : ℕ) (hL : L < (iter k).length) :
    |(((3 + Real.sqrt 5) / 2) : ℝ) * (((iter k).take L).count 0 : ℝ) - L| ≤ (4 : ℝ) * ((2 : ℝ) ^ 1) ^ k := by
  have hb := bound_it (1 * k)
  rw [← iter_eq k] at hb
  have hb' : |W ((1/2 : ℝ) + (1/2 : ℝ) * Real.sqrt 5) (-1 : ℝ) ((iter k).take L)| ≤ (4 : ℝ) * (2 : ℝ) ^ (1 * k) := hb L hL
  have hW := W_count0 ((1/2 : ℝ) + (1/2 : ℝ) * Real.sqrt 5) (-1 : ℝ) ((iter k).take L)
  rw [List.length_take, min_eq_left hL.le] at hW
  rw [hW, pow_mul] at hb'
  rw [abs_le] at hb' ⊢
  constructor <;> linarith [hb'.1, hb'.2]

theorem H2b (k : ℕ) : (1 : ℝ) * ((288/89 : ℝ) ^ 1) ^ k ≤ ((iter k).length : ℝ) := by
  have h1 := growth (1 * k)
  rw [← iter_eq k] at h1
  have h2 := W_le_len 1 (89/55 : ℝ) (89/55 : ℝ) (by norm_num) (by norm_num) (iter k)
  rw [pow_mul] at h1
  have h3 : (0 : ℝ) ≤ ((288/89 : ℝ) ^ 1) ^ k := by positivity
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((288/89 : ℝ) ^ 1) ^ k := ⟨_, rfl⟩
  rw [← hX] at h1 h3 ⊢
  linarith


theorem inf_generic (w : ℕ → List ℕ) (hw : Chain w) (l : ℕ) (r : ℝ) (hr : 0 < r)
    (hsub : ∀ ε : ℝ, 0 < ε → ∃ L0 : ℕ, ∀ K L, L0 ≤ L → L < (w K).length →
      |r * (((w K).take L).count l : ℝ) - L| ≤ ε * L) :
    (Set.ofPred (fun i => 1 ≤ i ∧ (w i).getD (i - 1) 0 = l)).Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨L0, h0⟩ := hsub (1 / 2) (by norm_num)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * r * (hfin.toFinset.card : ℝ))
  have hlen := chain_len w hw (L0 + M + 1)
  have h1 := h0 (L0 + M + 1) (L0 + M) (by omega) (by omega)
  have h2 := chain_count w hw l (L0 + M + 1) (L0 + M) (by omega)
  have h3 : Nat.count (fun i => 1 ≤ i ∧ (w i).getD (i - 1) 0 = l) (L0 + M + 1) ≤
      hfin.toFinset.card := Nat.count_le_card hfin _
  rw [h2] at h3
  have h4 : (((w (L0 + M + 1)).take (L0 + M)).count l : ℝ) ≤ (hfin.toFinset.card : ℝ) := by
    exact_mod_cast h3
  rw [abs_le] at h1
  push_cast at h1
  have hL0 : (0 : ℝ) ≤ L0 := Nat.cast_nonneg L0
  nlinarith [h1.1, mul_le_mul_of_nonneg_left h4 hr.le]

theorem nth_shift (p q : ℕ → Prop) (hq : ∀ j, q j ↔ (1 ≤ j ∧ p (j - 1)))
    (hinf : (Set.ofPred q).Infinite) (k : ℕ) : Nat.nth p k + 1 = Nat.nth q k := by
  classical
  have hc : ∀ m, Nat.count q (m + 1) = Nat.count p m := by
    intro m
    induction m with
    | zero =>
      have h0 : ¬ q 0 := by
        rw [hq]
        omega
      simp [Nat.count_succ, h0]
    | succ m ih =>
      rw [Nat.count_succ, ih, Nat.count_succ]
      have hm : q (m + 1) ↔ p m := by
        rw [hq]
        simp
      simp [hm]
  have hj : q (Nat.nth q k) := Nat.nth_mem_of_infinite hinf k
  have hcn : Nat.count q (Nat.nth q k) = k := Nat.count_nth_of_infinite hinf k
  obtain ⟨h1, hp⟩ := (hq _).1 hj
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' h1
  rw [ht] at hcn hp ⊢
  rw [hc] at hcn
  rw [Nat.add_sub_cancel] at hp
  have h := Nat.nth_count hp
  rw [hcn] at h
  rw [h]

end OMA.S_oeis_a285622.P

theorem OMA.S_oeis_a285622.P.hsub_all : ∀ ε : ℝ, 0 < ε → ∃ L0 : ℕ, ∀ K L, L0 ≤ L → L < (OMA.S_oeis_a285622.P.iter K).length →
    |(((3 + Real.sqrt 5) / 2) : ℝ) * (((OMA.S_oeis_a285622.P.iter K).take L).count 0 : ℝ) - L| ≤ ε * L := by
  have hsub := fun (ε : ℝ) (hε : 0 < ε) =>
    OMA.S_oeis_a285622.P.sublin OMA.S_oeis_a285622.P.iter OMA.S_oeis_a285622.P.iter_chain 0
      (((3 + Real.sqrt 5) / 2) : ℝ) (fun k => (4 : ℝ) * ((2 : ℝ) ^ 1) ^ k) ((4 : ℝ) * (2 : ℝ) ^ 1) ((2 : ℝ) ^ 1)
      (1 : ℝ) ((288/89 : ℝ) ^ 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      OMA.S_oeis_a285622.P.H1 (fun k => le_of_eq (by ring)) OMA.S_oeis_a285622.P.H2b ε hε
  exact hsub

theorem OMA.S_oeis_a285622.P.lim_true : Filter.Tendsto (fun n : ℕ => (OMA.S_oeis_a285622.P.a n : ℝ) / n) Filter.atTop (nhds (((3 + Real.sqrt 5) / 2) : ℝ)) :=
  OMA.S_oeis_a285622.P.lim_generic OMA.S_oeis_a285622.P.iter OMA.S_oeis_a285622.P.iter_chain 0 _ OMA.S_oeis_a285622.P.r_pos OMA.S_oeis_a285622.P.hsub_all

theorem OMA.S_oeis_a285622.P.sig_eq : OMA.S_oeis_a285622.σ = OMA.S_oeis_a285622.P.sigma := by
  funext x
  cases x <;> rfl

theorem OMA.S_oeis_a285622.P.tr_iter (k : ℕ) : OMA.S_oeis_a285622.iter k = OMA.S_oeis_a285622.P.iter k := by
  unfold OMA.S_oeis_a285622.iter OMA.S_oeis_a285622.P.iter
  rw [OMA.S_oeis_a285622.P.sig_eq]

theorem OMA.S_oeis_a285622.P.a_eq (n : ℕ) : OMA.S_oeis_a285622.a n = OMA.S_oeis_a285622.P.a n := by
  show Nat.nth (fun i => OMA.S_oeis_a285622.w i = 0) (n - 1) + 1 =
    Nat.nth (fun i => 1 ≤ i ∧ (OMA.S_oeis_a285622.P.iter i).getD (i - 1) 0 = 0) (n - 1)
  refine OMA.S_oeis_a285622.P.nth_shift _ _ (fun j => ?_)
    (OMA.S_oeis_a285622.P.inf_generic OMA.S_oeis_a285622.P.iter OMA.S_oeis_a285622.P.iter_chain 0 _ OMA.S_oeis_a285622.P.r_pos OMA.S_oeis_a285622.P.hsub_all) (n - 1)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    show (OMA.S_oeis_a285622.iter (j - 1 + 1)).getD (j - 1) 0 = 0
    rw [Nat.sub_add_cancel h1, OMA.S_oeis_a285622.P.tr_iter]
    exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have h3 : (OMA.S_oeis_a285622.iter (j - 1 + 1)).getD (j - 1) 0 = 0 := h2
    rw [Nat.sub_add_cancel h1, OMA.S_oeis_a285622.P.tr_iter] at h3
    exact h3

theorem OMA.solution : type_of% @OMA.S_oeis_a285622.main := by
  have h := OMA.S_oeis_a285622.P.lim_true
  have he : (fun n : ℕ => (OMA.S_oeis_a285622.a n : ℝ) / n) = (fun n : ℕ => (OMA.S_oeis_a285622.P.a n : ℝ) / n) := by
    funext n
    rw [OMA.S_oeis_a285622.P.a_eq]
  show Filter.Tendsto (fun n : ℕ => (OMA.S_oeis_a285622.a n : ℝ) / n) Filter.atTop (nhds (((3 + Real.sqrt 5) / 2) : ℝ))
  rw [he]
  exact h
