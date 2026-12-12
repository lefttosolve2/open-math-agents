import OMAStatements.S_mo_172927
open Finset OMA.S_mo_172927

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℕ → E →L[ℝ] ℝ} {P : Finset ℕ → ℕ → E →ₗ[ℝ] E} {n : ℕ → ℕ}

private def Band (f : ℕ → E →L[ℝ] ℝ) (p q : ℕ) (x : E) : Prop :=
  ∀ i, f i x ≠ 0 → p ≤ i ∧ i < q

private def count (s : Finset ℕ) (p q : ℕ) := (s.filter fun a => p ≤ a ∧ a < q).card

private lemma splitCount (s : Finset ℕ) {p q r : ℕ} (h : p ≤ q) (g : q ≤ r) :
    count s p r = count s p q + count s q r := by
  unfold count
  rw [← card_union_of_disjoint]
  · congr 1
    ext a
    simp only [mem_union, mem_filter]
    grind
  · rw [disjoint_left]
    simp only [mem_filter]
    grind

private lemma sumCost (s : Finset ℕ) (x y : E) :
    cost P s (x + y) ≤ cost P s x + cost P s y := by
  unfold cost
  rw [← sum_add_distrib]
  exact sum_le_sum fun a _ => by rw [map_add]; exact norm_add_le _ _

private lemma scaleCost (s : Finset ℕ) (x : E) {c : ℝ} (hc : 0 ≤ c) :
    cost P s (c • x) = c * cost P s x := by
  unfold cost
  rw [mul_sum]
  exact sum_congr rfl fun a _ => by rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]

private lemma countCost
    (con : ∀ s a x, ‖P s a x‖ ≤ ‖x‖)
    (zero : ∀ s a x, (∀ i, Piece s a i → f i x = 0) → P s a x = 0)
    {p q : ℕ} {x : E} (band : Band f p q x) (s : Finset ℕ) :
    cost P s x ≤ ((count s p q : ℝ) + 1) * ‖x‖ := by
  classical
  let t := s.filter fun a => P s a x ≠ 0
  have hits (a : ℕ) (ha : a ∈ t) : ∃ i, Piece s a i ∧ p ≤ i ∧ i < q := by
    by_contra! h
    apply (mem_filter.mp ha).2
    apply zero
    intro i hi
    by_contra hn
    exact (band i hn).2.not_ge (h i hi (band i hn).1)
  have single : (t.filter fun a => a < p).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    obtain ⟨ta, ap⟩ := mem_filter.mp ha
    obtain ⟨tb, bp⟩ := mem_filter.mp hb
    obtain ⟨i, hi, pi, _⟩ := hits a ta
    obtain ⟨j, hj, pj, _⟩ := hits b tb
    rcases lt_trichotomy a b with h | h | h
    · exact False.elim ((hi.2 b (mem_filter.mp tb).1 h).not_ge (bp.le.trans pi))
    · exact h
    · exact False.elim ((hj.2 a (mem_filter.mp ta).1 h).not_ge (ap.le.trans pj))
  have rest : (t.filter fun a => ¬a < p).card ≤ count s p q := by
    apply card_le_card
    intro a ha
    obtain ⟨ta, ap⟩ := mem_filter.mp ha
    obtain ⟨i, hi, _, iq⟩ := hits a ta
    exact mem_filter.mpr ⟨(mem_filter.mp ta).1, le_of_not_gt ap, hi.1.trans_lt iq⟩
  have size : t.card ≤ count s p q + 1 := by
    have := card_filter_add_card_filter_not (s := t) (fun a => a < p)
    omega
  calc
    cost P s x = ∑ a ∈ t, ‖P s a x‖ := by
      symm
      apply sum_subset (filter_subset _ _)
      intro a ha hn
      simp only [mem_filter, ha, true_and, not_not] at hn
      rw [hn, norm_zero]
    _ ≤ ∑ _a ∈ t, ‖x‖ := sum_le_sum fun a _ => con s a x
    _ = (t.card : ℝ) * ‖x‖ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast size) (norm_nonneg _)

private noncomputable def initial (f : ℕ → E →L[ℝ] ℝ) (n : ℕ → ℕ) (u : ℕ) :=
  ∑ j ∈ range u, f (n j)

private def Block (f : ℕ → E →L[ℝ] ℝ) (n : ℕ → ℕ) (p q : ℕ) (x : E) (w : ℝ) : Prop :=
  p ≤ q ∧ Band f (n p) (n q) x ∧ ∀ u, q ≤ u → initial f n u x = w

private lemma joinBand {p q r : ℕ} {x y : E} (hp : p ≤ q) (hq : q ≤ r)
    (a : Band f p q x) (b : Band f q r y) : Band f p r (x + y) := by
  intro i hi
  rw [map_add] at hi
  by_cases hx : f i x = 0
  · rw [hx, zero_add] at hi
    exact ⟨hp.trans (b i hi).1, (b i hi).2⟩
  · exact ⟨(a i hx).1, (a i hx).2.trans_le hq⟩

private lemma scaledBand {p q : ℕ} {x : E} (a : Band f p q x) (c : ℝ) :
    Band f p q (c • x) := by
  intro i hi
  apply a
  intro h
  exact hi (by rw [map_smul, h, smul_zero])

private lemma many (hn : StrictMono n)
    (con : ∀ s a x, ‖P s a x‖ ≤ ‖x‖)
    (zero : ∀ s a x, (∀ i, Piece s a i → f i x = 0) → P s a x = 0)
    {g : ℕ → ℕ} {c : ℝ}
    (one : ∀ p, ∃ x, Block f n p (g p) x 1 ∧ ‖x‖ ≤ c) (p N : ℕ) :
    ∃ x, Block f n p (g^[N] p) x N ∧ ‖x‖ ≤ N * c ∧
      ∀ s, cost P s x ≤ ((N : ℝ) + count s (n p) (n (g^[N] p))) * c := by
  induction N with
  | zero =>
    refine ⟨0, ⟨le_rfl, ?_, ?_⟩, ?_, ?_⟩
    · simp [Band]
    · simp
    · simp
    · intro s
      have e : count s (n p) (n p) = 0 := by
        unfold count
        rw [card_eq_zero, filter_eq_empty_iff]
        exact fun i _ h => h.2.not_ge h.1
      simp [cost, e]
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨x, ⟨hp, bx, wx⟩, nx, cx⟩ := ih
    obtain ⟨y, ⟨hq, by', wy⟩, ny⟩ := one (g^[N] p)
    have a := hn.monotone hp
    have b := hn.monotone hq
    refine ⟨x + y, ⟨hp.trans hq, joinBand a b bx by', ?_⟩, ?_, ?_⟩
    · intro u hu
      rw [map_add, wx u (hq.trans hu), wy u hu, Nat.cast_succ]
    · apply (norm_add_le _ _).trans
      rw [Nat.cast_succ, add_mul, one_mul]
      exact add_le_add nx ny
    · intro s
      have hy := (countCost con zero by' s).trans
        (mul_le_mul_of_nonneg_left ny (by positivity))
      apply (sumCost s _ _).trans
      apply (add_le_add (cx s) hy).trans
      rw [splitCount s a b, Nat.cast_succ, Nat.cast_add]
      exact le_of_eq (by ring)

private lemma level (hn : StrictMono n)
    (e : ℕ → E) (unit : ∀ i, ‖e i‖ ≤ 1) (basis : ∀ i j, f i (e j) = if i = j then 1 else 0)
    (coord : ∀ i x, |f i x| ≤ ‖x‖)
    (con : ∀ s a x, ‖P s a x‖ ≤ ‖x‖)
    (zero : ∀ s a x, (∀ i, Piece s a i → f i x = 0) → P s a x = 0)
    (adm : ∀ s, Admissible s → ∀ x, cost P s x ≤ 2 * ‖x‖)
    (rule : ∀ x b, (∀ i, |f i x| ≤ b) → (∀ s, Admissible s → cost P s x ≤ 2 * b) → ‖x‖ ≤ b)
    (k p : ℕ) : ∃ x, Block f n p (stop n k p) x 1 ∧ ‖x‖ ≤ (7/8:ℝ)^k := by
  induction k generalizing p with
  | zero =>
    refine ⟨e (n p), ⟨Nat.le_succ _, ?_, ?_⟩, by simpa using unit (n p)⟩
    · intro i hi
      have h : i = n p := by
        by_contra h
        exact hi (by rw [basis, if_neg h])
      subst i
      exact ⟨le_rfl, hn (Nat.lt_succ_self p)⟩
    · intro u hu
      change p + 1 ≤ u at hu
      simp [initial, basis, hn.injective.eq_iff,
        show p < u from hu]
  | succ k ih =>
    let q := stop n k p
    let N := 2 * n q + 1
    let r := (stop n k)^[N] q
    let c := (7/8:ℝ)^k
    have hc : 0 ≤ c := by unfold c; positivity
    have hpN : 0 < (N : ℝ) := by unfold N; positivity
    obtain ⟨x, ⟨hp, bx, wx⟩, nx⟩ := ih p
    obtain ⟨v, ⟨hq, bv, wv⟩, nv, cv⟩ := many hn con zero ih q N
    let y := (N:ℝ)⁻¹ • v
    have by' : Band f (n q) (n r) y := scaledBand bv _
    have ny : ‖y‖ ≤ c := by
      unfold y
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpN), inv_mul_le_iff₀ hpN]
      exact nv
    have cy (s : Finset ℕ) (hs : s.card ≤ n q) : cost P s y ≤ 3 * c / 2 := by
      unfold y
      rw [scaleCost s v (by positivity), inv_mul_le_iff₀ hpN]
      apply (cv s).trans
      have small : 2 * count s (n q) (n r) ≤ N := by
        have h : count s (n q) (n r) ≤ n q := (card_filter_le _ _).trans hs
        unfold N
        omega
      have hs' : 2 * (count s (n q) (n r) : ℝ) ≤ N := by exact_mod_cast small
      change ((N:ℝ) + count s (n q) (n r)) * c ≤ _
      linarith [mul_le_mul_of_nonneg_right hs' hc]
    refine ⟨(1/2:ℝ) • (x+y), ⟨hp.trans hq,
      scaledBand (joinBand (hn.monotone hp) (hn.monotone hq) bx by') _, ?_⟩, ?_⟩
    · intro u hu
      change r ≤ u at hu
      unfold y
      rw [map_smul, map_add, map_smul, wx u (hq.trans hu), wv u hu, smul_eq_mul,
        smul_eq_mul, inv_mul_cancel₀ hpN.ne']
      norm_num
    · rw [pow_succ]
      change _ ≤ c * (7/8)
      apply rule
      · intro i
        have small : |f i (x+y)| ≤ c := by
          rw [map_add]
          by_cases h : f i x = 0
          · rw [h, zero_add]
            exact (coord _ _).trans ny
          · have hy : f i y = 0 := by
              by_contra h'
              exact (bx i h).2.not_ge (by' i h').1
            rw [hy, add_zero]
            exact (coord _ _).trans nx
        rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (show (0:ℝ) < 1 / 2 by norm_num)]
        linarith
      · intro s hs
        rw [scaleCost _ _ (by norm_num)]
        have hsum : cost P s (x+y) ≤ cost P s x + cost P s y := sumCost s x y
        by_cases short : s.card ≤ n q
        · have hx : cost P s x ≤ 2 * c := (adm s hs x).trans (by linarith)
          linarith [cy s short]
        · have hx : cost P s x = 0 := by
            apply sum_eq_zero
            intro a ha
            rw [zero s a x, norm_zero]
            intro i hi
            by_contra h
            exact short ((hs a ha).trans (hi.1.trans (bx i h).2.le))
          linarith [adm s hs y]

theorem OMA.solution : type_of% @OMA.S_mo_172927.main := by
  intro E _ _ e f P unit basis coord con zero adm rule n hn C hC
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / C by positivity)
    (show (7 / 8 : ℝ) < 1 by norm_num)
  refine ⟨k, hk, ?_⟩
  intro l hl
  obtain ⟨x, ⟨_, _, wx⟩, nx⟩ := level hn e unit basis coord con zero adm rule l 0
  let L := initial f n (stop n l 0)
  have he : L x = 1 := wx _ le_rfl
  have bound := L.le_opNorm x
  rw [he, norm_one] at bound
  change C ≤ ‖L‖
  by_contra! h
  have h' := mul_le_mul h.le nx (norm_nonneg _) hC.le
  linarith [(lt_div_iff₀ hC).mp hl]
