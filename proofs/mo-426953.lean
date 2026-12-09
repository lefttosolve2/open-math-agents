import OMAStatements.S_mo_426953

open OMA.S_mo_426953

section MCF

variable {V : Type} [Fintype V]

lemma mcf_sum_div (f : V → V → ℝ) (π : V → ℝ) :
    ∑ i, ∑ j, f i j * (π i - π j) = ∑ k, π k * ((∑ j, f k j) - ∑ i, f i k) := by
  have h1 : ∑ i, ∑ j, f i j * π i = ∑ k, π k * ∑ j, f k j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, ∑ j, f i j * π j = ∑ k, π k * ∑ i, f i k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [h1, h2]

lemma mcf_sum_ite [DecidableEq V] (s t : V) (hst : s ≠ t) (b : ℝ) (π : V → ℝ) :
    ∑ k, π k * (if k = s then b else if k = t then -b else 0) = b * (π s - π t) := by
  have : ∀ k, π k * (if k = s then b else if k = t then -b else 0) =
      (if k = s then π s * b else 0) + (if k = t then π t * (-b) else 0) := by
    intro k
    by_cases hk : k = s
    · subst hk
      simp [hst]
    · by_cases hk' : k = t
      · subst hk'
        simp [hk]
      · simp [hk, hk']
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

lemma mcf_ident [DecidableEq V] (s t : V) (hst : s ≠ t) (b : ℝ) (c q f : V → V → ℝ) (π : V → ℝ)
    (hf : Feasible s t b q f) :
    cost c f - dualObj s t b c q π =
      ∑ i, ∑ j, (f i j * (c i j - π i + π j) - min 0 (c i j - π i + π j) * q i j) := by
  have h := mcf_sum_div f π
  rw [show (∑ k, π k * ((∑ j, f k j) - ∑ i, f i k)) = ∑ k, π k * (if k = s then b else if k = t
      then -b else 0) from Finset.sum_congr rfl fun k _ => by rw [hf.2 k], mcf_sum_ite s t hst] at h
  have e : cost c f = (∑ i, ∑ j, f i j * (c i j - π i + π j)) + ∑ i, ∑ j, f i j * (π i - π j) := by
    unfold cost
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : (∑ i, ∑ j, (f i j * (c i j - π i + π j) - min 0 (c i j - π i + π j) * q i j)) =
      (∑ i, ∑ j, f i j * (c i j - π i + π j)) - ∑ i, ∑ j, min 0 (c i j - π i + π j) * q i j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
  rw [e2, e, h]
  unfold dualObj
  ring

lemma mcf_term_nonneg (r f q : ℝ) (h0 : 0 ≤ f) (h1 : f ≤ q) : 0 ≤ f * r - min 0 r * q := by
  rcases le_total 0 r with hr | hr
  · rw [min_eq_left hr]
    nlinarith
  · rw [min_eq_right hr]
    nlinarith

lemma mcf_term_zero (r f q : ℝ) (_h0 : 0 ≤ f) (h1 : f ≤ q) :
    f * r - min 0 r * q = 0 ↔ ((0 < r → f = 0) ∧ (r < 0 → f = q)) := by
  rcases lt_trichotomy r 0 with hr | hr | hr
  · rw [min_eq_right hr.le]
    constructor
    · intro h
      refine ⟨fun h' => absurd h' (not_lt.2 hr.le), fun _ => ?_⟩
      have : (f - q) * r = 0 := by linarith
      rcases mul_eq_zero.1 this with h2 | h2
      · linarith
      · exact absurd h2 hr.ne
    · rintro ⟨-, h2⟩
      rw [h2 hr]; ring
  · subst hr
    simp
  · rw [min_eq_left hr.le]
    constructor
    · intro h
      refine ⟨fun _ => ?_, fun h' => absurd h' (not_lt.2 hr.le)⟩
      have : f * r = 0 := by linarith
      rcases mul_eq_zero.1 this with h2 | h2
      · exact h2
      · exact absurd h2 hr.ne'
    · rintro ⟨h2, -⟩
      rw [h2 hr]; ring

lemma mcf_weak [DecidableEq V] (s t : V) (hst : s ≠ t) (b : ℝ) (c q f : V → V → ℝ) (π : V → ℝ)
    (hf : Feasible s t b q f) : dualObj s t b c q π ≤ cost c f := by
  have := mcf_ident s t hst b c q f π hf
  have h2 : 0 ≤ ∑ i, ∑ j, (f i j * (c i j - π i + π j) - min 0 (c i j - π i + π j) * q i j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mcf_term_nonneg _ _ _ (hf.1 i j).1 (hf.1 i j).2
  linarith

lemma mcf_cs_iff [DecidableEq V] (s t : V) (hst : s ≠ t) (b : ℝ) (c q f : V → V → ℝ) (π : V → ℝ)
    (hf : Feasible s t b q f) :
    cost c f = dualObj s t b c q π ↔
      ((∀ i j, 0 < c i j - π i + π j → f i j = 0) ∧
        (∀ i j, c i j - π i + π j < 0 → f i j = q i j)) := by
  have := mcf_ident s t hst b c q f π hf
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ ∑ j, (f i j * (c i j - π i + π j)
      - min 0 (c i j - π i + π j) * q i j) := fun i _ => Finset.sum_nonneg fun j _ =>
    mcf_term_nonneg _ _ _ (hf.1 i j).1 (hf.1 i j).2
  have key : cost c f = dualObj s t b c q π ↔
      ∀ i j, f i j * (c i j - π i + π j) - min 0 (c i j - π i + π j) * q i j = 0 := by
    rw [← sub_eq_zero, this, Finset.sum_eq_zero_iff_of_nonneg hnn]
    constructor
    · intro h i j
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        mcf_term_nonneg _ _ _ (hf.1 i j).1 (hf.1 i j).2)).1 (h i (Finset.mem_univ i))
      exact h1 j (Finset.mem_univ j)
    · intro h i _
      exact Finset.sum_eq_zero fun j _ => h i j
  rw [key]
  constructor
  · intro h
    exact ⟨fun i j => ((mcf_term_zero _ _ _ (hf.1 i j).1 (hf.1 i j).2).1 (h i j)).1,
      fun i j => ((mcf_term_zero _ _ _ (hf.1 i j).1 (hf.1 i j).2).1 (h i j)).2⟩
  · rintro ⟨h1, h2⟩ i j
    exact (mcf_term_zero _ _ _ (hf.1 i j).1 (hf.1 i j).2).2 ⟨h1 i j, h2 i j⟩


def stepW (c : V → V → ℝ) (u v : V) (β : Bool) : ℝ := if β then -c v u else c u v

def stepA (f q : V → V → ℝ) (u v : V) (β : Bool) : Prop :=
  if β then 0 < f v u else f u v < q u v

def WOk (f q : V → V → ℝ) (n : ℕ) (x : ℕ → V) (a : ℕ → Bool) : Prop :=
  ∀ m < n, stepA f q (x m) (x (m + 1)) (a m)

def WCost (c : V → V → ℝ) (n : ℕ) (x : ℕ → V) (a : ℕ → Bool) : ℝ :=
  ∑ m ∈ Finset.range n, stepW c (x m) (x (m + 1)) (a m)

def unitF [DecidableEq V] (u v : V) (β : Bool) (i j : V) : ℝ :=
  if β then (if i = v ∧ j = u then -1 else 0) else (if i = u ∧ j = v then 1 else 0)

lemma unitF_cost [DecidableEq V] (c : V → V → ℝ) (u v : V) (β : Bool) :
    ∑ i, ∑ j, unitF u v β i j * c i j = stepW c u v β := by
  cases β <;> simp [unitF, stepW, ite_and, ite_mul]

omit [Fintype V] in
lemma unitF_false [DecidableEq V] (u v i j : V) :
    unitF u v false i j = if i = u ∧ j = v then 1 else 0 := by
  simp [unitF]

omit [Fintype V] in
lemma unitF_true [DecidableEq V] (u v i j : V) :
    unitF u v true i j = if i = v ∧ j = u then -1 else 0 := by
  simp [unitF]

lemma unitF_div [DecidableEq V] (u v : V) (β : Bool) (k : V) :
    ((∑ j, unitF u v β k j) - ∑ i, unitF u v β i k) =
      (if k = u then 1 else 0) - (if k = v then 1 else 0) := by
  cases β
  · simp only [unitF_false, ite_and]
    simp
  · simp only [unitF_true, ite_and]
    simp
    split_ifs <;> norm_num

omit [Fintype V] in
lemma unitF_pos [DecidableEq V] {u v : V} {β : Bool} {i j : V} (h : 0 < unitF u v β i j) :
    β = false ∧ i = u ∧ j = v := by
  cases β
  · rw [unitF_false] at h
    by_cases hh : i = u ∧ j = v
    · exact ⟨rfl, hh⟩
    · rw [if_neg hh] at h; exact absurd h (lt_irrefl _)
  · rw [unitF_true] at h
    split_ifs at h <;> norm_num at h

omit [Fintype V] in
lemma unitF_neg [DecidableEq V] {u v : V} {β : Bool} {i j : V} (h : unitF u v β i j < 0) :
    β = true ∧ i = v ∧ j = u := by
  cases β
  · rw [unitF_false] at h
    split_ifs at h <;> norm_num at h
  · rw [unitF_true] at h
    by_cases hh : i = v ∧ j = u
    · exact ⟨rfl, hh⟩
    · rw [if_neg hh] at h; exact absurd h (lt_irrefl _)

lemma mcf_closed_nonneg [DecidableEq V] (s t : V) (b : ℝ) (c q f : V → V → ℝ)
    (hf : Feasible s t b q f) (hopt : ∀ g, Feasible s t b q g → cost c f ≤ cost c g)
    (n : ℕ) (x : ℕ → V) (a : ℕ → Bool) (hok : WOk f q n x a) (hcl : x n = x 0) :
    0 ≤ WCost c n x a := by
  by_contra hneg
  push Not at hneg
  set g : V → V → ℝ := fun i j => ∑ m ∈ Finset.range n, unitF (x m) (x (m + 1)) (a m) i j
    with hg
  have hgc : ∑ i, ∑ j, g i j * c i j = WCost c n x a := by
    calc ∑ i, ∑ j, g i j * c i j
        = ∑ i, ∑ j, ∑ m ∈ Finset.range n, unitF (x m) (x (m + 1)) (a m) i j * c i j := by
          simp only [hg, Finset.sum_mul]
      _ = ∑ i, ∑ m ∈ Finset.range n, ∑ j, unitF (x m) (x (m + 1)) (a m) i j * c i j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ m ∈ Finset.range n, ∑ i, ∑ j, unitF (x m) (x (m + 1)) (a m) i j * c i j :=
          Finset.sum_comm
      _ = WCost c n x a := Finset.sum_congr rfl fun m _ => unitF_cost c _ _ _
  have hgd : ∀ k, ((∑ j, g k j) - ∑ i, g i k) = 0 := by
    intro k
    have e1 : ∑ j, g k j = ∑ m ∈ Finset.range n, ∑ j, unitF (x m) (x (m + 1)) (a m) k j :=
      Finset.sum_comm
    have e2 : ∑ i, g i k = ∑ m ∈ Finset.range n, ∑ i, unitF (x m) (x (m + 1)) (a m) i k :=
      Finset.sum_comm
    rw [e1, e2, ← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun m _ => unitF_div (x m) (x (m + 1)) (a m) k]
    have := Finset.sum_range_sub' (fun m => if k = x m then (1 : ℝ) else 0) n
    beta_reduce at this
    rw [this, hcl]
    ring
  have gpos : ∀ i j, 0 < g i j → f i j < q i j := by
    intro i j hij
    by_contra hnot
    have : ∃ m ∈ Finset.range n, 0 < unitF (x m) (x (m + 1)) (a m) i j := by
      by_contra hall
      push Not at hall
      exact absurd hij (not_lt.2 (Finset.sum_nonpos hall))
    obtain ⟨m, hm, hpos⟩ := this
    obtain ⟨h1, h2, h3⟩ := unitF_pos hpos
    have := hok m (Finset.mem_range.1 hm)
    rw [h1] at this
    simp only [stepA, Bool.false_eq_true, if_false] at this
    apply hnot
    rw [h2, h3]
    exact this
  have gneg : ∀ i j, g i j < 0 → 0 < f i j := by
    intro i j hij
    by_contra hnot
    have : ∃ m ∈ Finset.range n, unitF (x m) (x (m + 1)) (a m) i j < 0 := by
      by_contra hall
      push Not at hall
      exact absurd hij (not_lt.2 (Finset.sum_nonneg hall))
    obtain ⟨m, hm, hneg'⟩ := this
    obtain ⟨h1, h2, h3⟩ := unitF_neg hneg'
    have := hok m (Finset.mem_range.1 hm)
    rw [h1] at this
    simp only [stepA, if_true] at this
    apply hnot
    rw [h2, h3]
    exact this
  have hpos : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ i j, 0 ≤ f i j + ε * g i j ∧ f i j + ε * g i j ≤ q i j := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    have h0 := (hf.1 i j).1
    have h1 := (hf.1 i j).2
    have A : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), f i j + ε * g i j ≤ q i j := by
      by_cases hgi : g i j ≤ 0
      · filter_upwards [hpos] with ε he
        nlinarith
      · push Not at hgi
        have hlt := gpos i j hgi
        have hδ : 0 < (q i j - f i j) / g i j := div_pos (by linarith) hgi
        have hh : ∀ᶠ ε in nhds (0 : ℝ), ε < (q i j - f i j) / g i j := eventually_lt_nhds hδ
        filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with ε he
        have := (lt_div_iff₀ hgi).1 he
        linarith
    have B : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ f i j + ε * g i j := by
      by_cases hgi : 0 ≤ g i j
      · filter_upwards [hpos] with ε he
        nlinarith
      · push Not at hgi
        have hlt := gneg i j hgi
        have hδ : 0 < f i j / (-g i j) := div_pos hlt (by linarith)
        have hh : ∀ᶠ ε in nhds (0 : ℝ), ε < f i j / (-g i j) := eventually_lt_nhds hδ
        filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with ε he
        have := (lt_div_iff₀ (by linarith : 0 < -g i j)).1 he
        linarith
    filter_upwards [A, B] with ε a' b' using ⟨b', a'⟩
  obtain ⟨ε, hεbox, hεpos⟩ := (hev.and hpos).exists
  have hfeas : Feasible s t b q (fun i j => f i j + ε * g i j) := by
    refine ⟨hεbox, fun k => ?_⟩
    have := hf.2 k
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 := hgd k
    linarith [mul_comm ε ((∑ j, g k j) - ∑ i, g i k), show ε * ((∑ j, g k j) - ∑ i, g i k) = 0 by
      rw [h2]; ring]
  have hcost : cost c (fun i j => f i j + ε * g i j) = cost c f + ε * WCost c n x a := by
    unfold cost
    rw [← hgc, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have := hopt _ hfeas
  rw [hcost] at this
  nlinarith [mul_pos hεpos (neg_pos.2 hneg)]


omit [Fintype V] in
lemma mcf_shorten (c q f : V → V → ℝ)
    (hcl : ∀ n x a, WOk f q n x a → x n = x 0 → 0 ≤ WCost c n x a)
    (i d e : ℕ) (x : ℕ → V) (a : ℕ → Bool) (hok : WOk f q (i + d + e) x a)
    (hx : x (i + d) = x i) :
    ∃ (x' : ℕ → V) (a' : ℕ → Bool), WOk f q (i + e) x' a' ∧ x' 0 = x 0 ∧
      WCost c (i + e) x' a' ≤ WCost c (i + d + e) x a := by
  set x' : ℕ → V := fun m => if m ≤ i then x m else x (m + d) with hx'def
  set a' : ℕ → Bool := fun m => if m < i then a m else a (m + d) with ha'def
  have hx1 : ∀ m, m ≤ i → x' m = x m := fun m hm => by simp [hx'def, hm]
  have hx2 : ∀ m, i ≤ m → x' m = x (m + d) := by
    intro m hm
    by_cases hmi : m = i
    · subst hmi
      simp [hx'def, hx]
    · have : ¬ m ≤ i := by omega
      simp [hx'def, this]
  have ha1 : ∀ m, m < i → a' m = a m := fun m hm => by simp [ha'def, hm]
  have ha2 : ∀ m, i ≤ m → a' m = a (m + d) := fun m hm => by
    have : ¬ m < i := by omega
    simp [ha'def, this]
  refine ⟨x', a', ?_, by simp [hx'def], ?_⟩
  · intro m hm
    by_cases hmi : m < i
    · rw [hx1 m hmi.le, hx1 (m + 1) hmi, ha1 m hmi]
      exact hok m (by omega)
    · have hmi' : i ≤ m := by omega
      rw [hx2 m hmi', hx2 (m + 1) (by omega), ha2 m hmi']
      have := hok (m + d) (by omega)
      rwa [show m + 1 + d = m + d + 1 by omega]
  · set W : ℕ → ℝ := fun m => stepW c (x m) (x (m + 1)) (a m) with hW
    have hnew : WCost c (i + e) x' a' = (∑ m ∈ Finset.range i, W m) +
        ∑ m ∈ Finset.range e, W (i + d + m) := by
      unfold WCost
      rw [Finset.sum_range_add]
      congr 1
      · refine Finset.sum_congr rfl fun m hm => ?_
        have hm' := Finset.mem_range.1 hm
        rw [hx1 m hm'.le, hx1 (m + 1) hm', ha1 m hm']
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [hx2 (i + m) (by omega), hx2 (i + m + 1) (by omega), ha2 (i + m) (by omega)]
        rw [show i + m + d = i + d + m by omega, show i + m + 1 + d = i + d + m + 1 by omega]
    have horig : WCost c (i + d + e) x a = (∑ m ∈ Finset.range i, W m) +
        (∑ m ∈ Finset.range d, W (i + m)) + ∑ m ∈ Finset.range e, W (i + d + m) := by
      unfold WCost
      rw [Finset.sum_range_add, Finset.sum_range_add]
    have hmid : 0 ≤ ∑ m ∈ Finset.range d, W (i + m) := by
      have := hcl d (fun m => x (i + m)) (fun m => a (i + m))
        (fun m hm => hok (i + m) (by omega)) (by simpa using hx)
      exact this
    rw [hnew, horig]
    linarith

lemma mcf_reduce [DecidableEq V] (c q f : V → V → ℝ)
    (hcl : ∀ n x a, WOk f q n x a → x n = x 0 → 0 ≤ WCost c n x a) :
    ∀ n (x : ℕ → V) (a : ℕ → Bool), WOk f q n x a →
      ∃ n' x' a', n' < Fintype.card V ∧ WOk f q n' x' a' ∧ x' 0 = x 0 ∧
        WCost c n' x' a' ≤ WCost c n x a := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x a hok
    by_cases hn : n < Fintype.card V
    · exact ⟨n, x, a, hn, hok, rfl, le_rfl⟩
    · push Not at hn
      obtain ⟨i, hi, j, hj, hij, hxij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (s := Finset.range (n + 1)) (t := Finset.univ) (f := x)
        (by simp; omega) (fun _ _ => Finset.mem_univ _)
      have hex : ∃ i j, i < j ∧ j ≤ n ∧ x i = x j := by
        have hi' := Finset.mem_range.1 hi
        have hj' := Finset.mem_range.1 hj
        rcases lt_or_gt_of_ne hij with h | h
        · exact ⟨i, j, h, by omega, hxij⟩
        · exact ⟨j, i, h, by omega, hxij.symm⟩
      obtain ⟨i, j, hij, hjn, hx⟩ := hex
      obtain ⟨d, hd⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
      obtain ⟨e, he⟩ : ∃ e, n = i + d + e := ⟨n - j, by omega⟩
      subst hd
      subst he
      obtain ⟨x', a', hok', h0, hc⟩ := mcf_shorten c q f hcl i d e x a hok hx.symm
      obtain ⟨n', x'', a'', hn', hok'', h0', hc'⟩ := ih (i + e) (by omega) x' a' hok'
      exact ⟨n', x'', a'', hn', hok'', by rw [h0', h0], hc'.trans hc⟩

lemma mcf_lb [DecidableEq V] (c q f : V → V → ℝ)
    (hcl : ∀ n x a, WOk f q n x a → x n = x 0 → 0 ≤ WCost c n x a) :
    ∃ B : ℝ, ∀ n (x : ℕ → V) (a : ℕ → Bool), WOk f q n x a → B ≤ WCost c n x a := by
  set K : ℝ := ∑ u, ∑ v, (|c u v| + |c v u|) with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
    add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hle : ∀ u v, |c u v| + |c v u| ≤ K := by
    intro u v
    calc |c u v| + |c v u| ≤ ∑ v', (|c u v'| + |c v' u|) :=
          Finset.single_le_sum (f := fun v' => |c u v'| + |c v' u|)
            (fun v' _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ v)
      _ ≤ K := Finset.single_le_sum (f := fun u' => ∑ v', (|c u' v'| + |c v' u'|))
            (fun u' _ => Finset.sum_nonneg fun v' _ =>
              add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ u)
  have hstep : ∀ u v β, -K ≤ stepW c u v β := by
    intro u v β
    have := hle u v
    cases β
    · simp only [stepW, Bool.false_eq_true, if_false]
      linarith [neg_abs_le (c u v), abs_nonneg (c v u)]
    · simp only [stepW, if_true]
      linarith [abs_nonneg (c u v), le_abs_self (c v u), neg_abs_le (c v u)]
  refine ⟨-(Fintype.card V : ℝ) * K, fun n x a hok => ?_⟩
  obtain ⟨n', x', a', hn', -, -, hc⟩ := mcf_reduce c q f hcl n x a hok
  have h1 : ∑ m ∈ Finset.range n', (-K) ≤ WCost c n' x' a' :=
    Finset.sum_le_sum fun m _ => hstep _ _ _
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  have h2 : (n' : ℝ) ≤ Fintype.card V := by exact_mod_cast hn'.le
  nlinarith

def consF {α : Type} (y : α) (x : ℕ → α) : ℕ → α
  | 0 => y
  | m + 1 => x m

noncomputable def mcfPot (c q f : V → V → ℝ) (u : V) : ℝ :=
  sInf {r | ∃ n x a, WOk f q n x a ∧ x 0 = u ∧ WCost c n x a = r}

omit [Fintype V] in
lemma mcf_pot_step (c q f : V → V → ℝ)
    (hB : ∃ B : ℝ, ∀ n (x : ℕ → V) (a : ℕ → Bool), WOk f q n x a → B ≤ WCost c n x a)
    (u v : V) (β : Bool) (hA : stepA f q u v β) :
    mcfPot c q f u ≤ mcfPot c q f v + stepW c u v β := by
  obtain ⟨B, hB⟩ := hB
  have hbdd : ∀ w, BddBelow {r | ∃ n x a, WOk f q n x a ∧ x 0 = w ∧ WCost c n x a = r} :=
    fun w => ⟨B, by
      rintro r ⟨n, x, a, hok, -, rfl⟩
      exact hB n x a hok⟩
  have hne : ∀ w, {r | ∃ n x a, WOk f q n x a ∧ x 0 = w ∧ WCost c n x a = r}.Nonempty :=
    fun w => ⟨0, 0, fun _ => w, fun _ => false, fun m hm => absurd hm (Nat.not_lt_zero _), rfl,
      by simp [WCost]⟩
  have key : mcfPot c q f u - stepW c u v β ≤ mcfPot c q f v := by
    apply le_csInf (hne v)
    rintro r ⟨n, x, a, hok, hx0, rfl⟩
    have hcost : WCost c (n + 1) (consF u x) (consF β a) = WCost c n x a + stepW c u (x 0) β := by
      unfold WCost
      rw [Finset.sum_range_succ']
      rfl
    rw [hx0] at hcost
    have hmem : stepW c u v β + WCost c n x a ∈
        {r | ∃ n x a, WOk f q n x a ∧ x 0 = u ∧ WCost c n x a = r} := by
      refine ⟨n + 1, consF u x, consF β a, ?_, rfl, by rw [hcost]; ring⟩
      intro m hm
      cases m with
      | zero =>
        show stepA f q u (x 0) β
        rw [hx0]
        exact hA
      | succ m =>
        show stepA f q (x m) (x (m + 1)) (a m)
        exact hok m (by omega)
    have := csInf_le (hbdd u) hmem
    unfold mcfPot
    linarith
  linarith

lemma mcf_opt_cs [DecidableEq V] (s t : V) (b : ℝ) (c q f : V → V → ℝ)
    (hf : Feasible s t b q f) (hopt : ∀ g, Feasible s t b q g → cost c f ≤ cost c g) :
    ∃ π : V → ℝ, (∀ i j, 0 < c i j - π i + π j → f i j = 0) ∧
      (∀ i j, c i j - π i + π j < 0 → f i j = q i j) := by
  have hcl : ∀ n x a, WOk f q n x a → x n = x 0 → 0 ≤ WCost c n x a :=
    fun n x a hok hcl => mcf_closed_nonneg s t b c q f hf hopt n x a hok hcl
  have hB := mcf_lb c q f hcl
  refine ⟨mcfPot c q f, ?_, ?_⟩
  · intro i j hr
    by_contra hne
    have hpos : 0 < f i j := lt_of_le_of_ne (hf.1 i j).1 (Ne.symm hne)
    have := mcf_pot_step c q f hB j i true (by simpa [stepA] using hpos)
    rw [show stepW c j i true = -c i j by simp [stepW]] at this
    linarith
  · intro i j hr
    by_contra hne
    have hlt : f i j < q i j := lt_of_le_of_ne (hf.1 i j).2 hne
    have := mcf_pot_step c q f hB i j false (by simpa [stepA] using hlt)
    rw [show stepW c i j false = c i j by simp [stepW]] at this
    linarith

end MCF

theorem OMA.solution : type_of% @OMA.S_mo_426953.main := by
  intro V _ _ s t hst b c q
  refine ⟨fun f π hf => mcf_weak s t hst b c q f π hf, ?_, ?_⟩
  · intro f hf
    constructor
    · intro hopt
      exact mcf_opt_cs s t b c q f hf hopt
    · rintro ⟨π, h1, h2⟩ g hg
      have := (mcf_cs_iff s t hst b c q f π hf).2 ⟨h1, h2⟩
      rw [this]
      exact mcf_weak s t hst b c q g π hg
  · intro f hf
    constructor
    · intro hopt
      obtain ⟨π, h1, h2⟩ := mcf_opt_cs s t b c q f hf hopt
      exact ⟨π, ((mcf_cs_iff s t hst b c q f π hf).2 ⟨h1, h2⟩).symm⟩
    · rintro ⟨π, hπ⟩ g hg
      rw [← hπ]
      exact mcf_weak s t hst b c q g π hg
