import OMAStatements.S_mo_426953

/-
Crux: For every finite type V with decidable equality, every s t : V,
every b : ℝ, and every c q f : V → V → ℝ, if f is Feasible s t b q
and ∀ g : V → V → ℝ, Feasible s t b q g → cost c f ≤ cost c g, then
∀ (x : V) (w : ℝ) (l : List V), Walk (Residual c q f) x x w l → 0 ≤ w.
A residual step i to j has weight c i j if f i j < q i j, or weight
-c j i if 0 < f j i. The walk records the initial vertex of every step.
-/

open OMA.S_mo_426953
open scoped BigOperators

namespace FlowProof

variable {V : Type} [Fintype V] [DecidableEq V]

private def Residual (c q f : V → V → ℝ) (i j : V) (w : ℝ) : Prop :=
  (f i j < q i j ∧ w = c i j) ∨ (0 < f j i ∧ w = -c j i)

private inductive Walk (E : V → V → ℝ → Prop) : V → V → ℝ → List V → Prop
  | nil (x : V) : Walk E x x 0 []
  | cons {x y z : V} {a w : ℝ} {l : List V} :
      E x y a → Walk E y z w l → Walk E x z (a + w) (x :: l)

private def net (h : V → V → ℝ) (k : V) : ℝ :=
  (∑ j, h k j) - ∑ i, h i k

private theorem net_add (h g : V → V → ℝ) (k : V) :
    net (fun i j => h i j + g i j) k = net h k + net g k := by
  simp only [net, Finset.sum_add_distrib]
  ring

private theorem net_scale (h : V → V → ℝ) (a : ℝ) (k : V) :
    net (fun i j => a * h i j) k = a * net h k := by
  simp only [net, ← Finset.mul_sum]
  ring

private theorem cost_add (c h g : V → V → ℝ) :
    cost c (fun i j => h i j + g i j) = cost c h + cost c g := by
  simp only [cost, add_mul, Finset.sum_add_distrib]

private theorem cost_scale (c h : V → V → ℝ) (a : ℝ) :
    cost c (fun i j => a * h i j) = a * cost c h := by
  simp only [cost, mul_assoc, Finset.mul_sum]

private def pulse (x y : V) (a : ℝ) (i j : V) : ℝ :=
  if i = x then if j = y then a else 0 else 0

private def indicator (x k : V) : ℝ :=
  if k = x then 1 else 0

private theorem pulse_net (x y k : V) (a : ℝ) :
    net (pulse x y a) k = a * (indicator x k - indicator y k) := by
  have hout : (∑ j, pulse x y a k j) = if k = x then a else 0 := by
    by_cases hx : k = x <;> simp [pulse, hx]
  have hin : (∑ i, pulse x y a i k) = if k = y then a else 0 := by
    simp [pulse]
  rw [net, hout, hin, indicator, indicator]
  split_ifs <;> ring

private theorem pulse_cost (c : V → V → ℝ) (x y : V) (a : ℝ) :
    cost c (pulse x y a) = a * c x y := by
  simp [cost, pulse, apply_ite]

private theorem walk_direction {c q f : V → V → ℝ} {x z : V} {w : ℝ} {l : List V}
    (p : Walk (Residual c q f) x z w l) :
    ∃ h : V → V → ℝ, cost c h = w ∧
      (∀ k, net h k = indicator x k - indicator z k) ∧
      (∀ i j, f i j = 0 → 0 ≤ h i j) ∧
      (∀ i j, f i j = q i j → h i j ≤ 0) := by
  induction p with
  | nil x =>
    exact ⟨fun _ _ => 0, by simp [cost], fun k => by simp [net],
      fun _ _ _ => le_rfl, fun _ _ _ => le_rfl⟩
  | @cons x y z a w l e p ih =>
    obtain ⟨h, hc, hb, hlo, hhi⟩ := ih
    have step : ∃ g : V → V → ℝ, cost c g = a ∧
        (∀ k, net g k = indicator x k - indicator y k) ∧
        (∀ i j, f i j = 0 → 0 ≤ g i j) ∧
        (∀ i j, f i j = q i j → g i j ≤ 0) := by
      rcases e with ⟨hf, rfl⟩ | ⟨hf, rfl⟩
      · refine ⟨pulse x y 1, by rw [pulse_cost, one_mul], ?_, ?_, ?_⟩
        · intro k
          rw [pulse_net, one_mul]
        · intro i j _
          by_cases hi : i = x <;> by_cases hj : j = y <;> simp [pulse, hi, hj]
        · intro i j hij
          by_cases hi : i = x <;> by_cases hj : j = y <;> simp [pulse, hi, hj]
          subst i
          subst j
          exact (hf.ne hij).elim
      · refine ⟨pulse y x (-1), by rw [pulse_cost, neg_one_mul], ?_, ?_, ?_⟩
        · intro k
          rw [pulse_net]
          ring
        · intro i j hij
          by_cases hi : i = y <;> by_cases hj : j = x <;> simp [pulse, hi, hj]
          subst i
          subst j
          exact (hf.ne' hij).elim
        · intro i j _
          by_cases hi : i = y <;> by_cases hj : j = x <;> simp [pulse, hi, hj]
    obtain ⟨g, gc, gb, glo, ghi⟩ := step
    refine ⟨fun i j => g i j + h i j, by rw [cost_add c g h, gc, hc], ?_, ?_, ?_⟩
    · intro k
      rw [net_add g h, gb, hb]
      ring
    · exact fun i j he => add_nonneg (glo i j he) (hlo i j he)
    · exact fun i j he => add_nonpos (ghi i j he) (hhi i j he)

private theorem local_step {f q h : ℝ} (hf : 0 ≤ f) (hq : f ≤ q)
    (hl : f = 0 → 0 ≤ h) (hu : f = q → h ≤ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ e : ℝ, 0 ≤ e → e ≤ d →
      0 ≤ f + e * h ∧ f + e * h ≤ q := by
  rcases lt_trichotomy h 0 with hn | he | hp
  · have hf' : 0 < f := lt_of_le_of_ne hf (fun he => hn.not_ge (hl he.symm))
    refine ⟨f / (-h), div_pos hf' (neg_pos.mpr hn), ?_⟩
    intro e he hed
    have h' := (le_div_iff₀ (neg_pos.mpr hn)).mp hed
    have hn' := mul_nonpos_of_nonneg_of_nonpos he hn.le
    constructor <;> linarith
  · subst h
    exact ⟨1, zero_lt_one, fun e _ _ => by simpa using And.intro hf hq⟩
  · have hq' : f < q := lt_of_le_of_ne hq (fun he => hp.not_ge (hu he))
    refine ⟨(q - f) / h, div_pos (sub_pos.mpr hq') hp, ?_⟩
    intro e he hed
    have h' := (le_div_iff₀ hp).mp hed
    exact ⟨add_nonneg hf (mul_nonneg he hp.le), by linarith⟩

private theorem closed_nonneg {s t : V} {b : ℝ} {c q f : V → V → ℝ}
    (hf : Feasible s t b q f) (hopt : ∀ g, Feasible s t b q g → cost c f ≤ cost c g)
    (x : V) (w : ℝ) (l : List V) (p : Walk (Residual c q f) x x w l) :
    0 ≤ w := by
  classical
  obtain ⟨h, hc, hb, hlo, hhi⟩ := walk_direction p
  have hex (ij : V × V) : ∃ d : ℝ, 0 < d ∧ ∀ e : ℝ, 0 ≤ e → e ≤ d →
      0 ≤ f ij.1 ij.2 + e * h ij.1 ij.2 ∧ f ij.1 ij.2 + e * h ij.1 ij.2 ≤ q ij.1 ij.2 :=
    local_step (hf.1 ij.1 ij.2).1 (hf.1 ij.1 ij.2).2 (hlo ij.1 ij.2) (hhi ij.1 ij.2)
  choose d hd hbound using hex
  have hne : (Finset.univ : Finset (V × V)).Nonempty := ⟨(x, x), Finset.mem_univ _⟩
  let e := Finset.univ.inf' hne d
  have he : 0 < e := (Finset.lt_inf'_iff _).mpr (fun ij _ => hd ij)
  let g i j := f i j + e * h i j
  have hg : Feasible s t b q g := by
    refine ⟨fun i j => hbound (i, j) e he.le (Finset.inf'_le d (Finset.mem_univ (i, j))), ?_⟩
    intro k
    change net g k = _
    have hfk : net f k = _ := hf.2 k
    dsimp only [g]
    rw [net_add f (fun i j => e * h i j), net_scale, hb, sub_self, mul_zero, add_zero, hfk]
  have hop := hopt g hg
  dsimp only [g] at hop
  rw [cost_add c f (fun i j => e * h i j), cost_scale, hc] at hop
  exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ e * w) he

private theorem walk_split {E : V → V → ℝ → Prop} {x z a : V} {w : ℝ} {l : List V}
    (p : Walk E x z w l) (hm : a ∈ l) (hl : l.Nodup) :
    ∃ u v l₁ l₂, Walk E x a u l₁ ∧ Walk E a z v l₂ ∧ l₂.Nodup ∧ w = u + v := by
  induction p with
  | nil x => simp at hm
  | @cons x y z b w l e p ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨0, b + w, [], a :: l, .nil a, .cons e p, hl, (zero_add _).symm⟩
    · obtain ⟨u, v, l₁, l₂, p₁, p₂, hn, rfl⟩ := ih hm (List.nodup_cons.mp hl).2
      exact ⟨b + u, v, x :: l₁, l₂, .cons e p₁, p₂, hn, (add_assoc _ _ _).symm⟩

private theorem walk_shorten {E : V → V → ℝ → Prop}
    (hclosed : ∀ x w l, Walk E x x w l → 0 ≤ w) {x z : V} {w : ℝ} {l : List V}
    (p : Walk E x z w l) :
    ∃ d l', Walk E x z d l' ∧ l'.Nodup ∧ d ≤ w := by
  induction p with
  | nil x => exact ⟨0, [], .nil x, List.nodup_nil, le_rfl⟩
  | @cons x y z a w l e p ih =>
    obtain ⟨d, l', p', hn, hd⟩ := ih
    by_cases hm : x ∈ l'
    · obtain ⟨u, v, l₁, l₂, p₁, p₂, hn₂, rfl⟩ := walk_split p' hm hn
      have hc := hclosed x (a + u) (x :: l₁) (.cons e p₁)
      exact ⟨v, l₂, p₂, hn₂, by linarith⟩
    · exact ⟨a + d, x :: l', .cons e p', List.nodup_cons.mpr ⟨hm, hn⟩, add_le_add_right hd a⟩

private theorem walk_bound {E : V → V → ℝ → Prop} {M : ℝ}
    (hM : ∀ i j w, E i j w → -M ≤ w) {x z : V} {w : ℝ} {l : List V}
    (p : Walk E x z w l) : -M * (l.length : ℝ) ≤ w := by
  induction p with
  | nil x => simp
  | @cons x y z a w l e p ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    linarith [hM x y a e]

private theorem residual_price {c q f : V → V → ℝ}
    (hclosed : ∀ x w l, Walk (Residual c q f) x x w l → 0 ≤ w) :
    ∃ π : V → ℝ, ∀ i j w, Residual c q f i j w → π i ≤ w + π j := by
  let M := ∑ i, ∑ j, |c i j|
  have hM : ∀ i j, |c i j| ≤ M := by
    intro i j
    exact (Finset.single_le_sum (fun k _ => abs_nonneg (c i k)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun u _ => abs_nonneg (c k u))
        (Finset.mem_univ i))
  have hM₀ : 0 ≤ M := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hE : ∀ i j w, Residual c q f i j w → -M ≤ w := by
    intro i j w e
    rcases e with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · linarith [hM i j, neg_abs_le (c i j)]
    · linarith [hM j i, le_abs_self (c j i)]
  let D (x : V) : Set ℝ := {w | ∃ y l, Walk (Residual c q f) x y w l}
  have hD (x : V) : (D x).Nonempty := ⟨0, x, [], .nil x⟩
  have hbd (x : V) : BddBelow (D x) := by
    refine ⟨-M * (Fintype.card V : ℝ), ?_⟩
    intro w hw
    obtain ⟨y, l, p⟩ := hw
    obtain ⟨d, l', p', hn, hd⟩ := walk_shorten hclosed p
    have hcard : l'.length ≤ Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hn, ← Finset.card_univ]
      exact Finset.card_le_card (Finset.subset_univ _)
    exact (mul_le_mul_of_nonpos_left (by exact_mod_cast hcard) (neg_nonpos.mpr hM₀)).trans
      ((walk_bound hE p').trans hd)
  refine ⟨fun i => sInf (D i), ?_⟩
  intro i j w e
  have hle : sInf (D i) - w ≤ sInf (D j) := by
    refine le_csInf (hD j) ?_
    intro d hd
    obtain ⟨y, l, p⟩ := hd
    have hw : w + d ∈ D i := ⟨y, i :: l, .cons e p⟩
    linarith [csInf_le (hbd i) hw]
  linarith

private theorem cost_reduced {s t : V} {b : ℝ} {c q f : V → V → ℝ}
    (hst : s ≠ t) (hf : Feasible s t b q f) (π : V → ℝ) :
    cost c f = cost (fun i j => c i j - π i + π j) f + b * (π s - π t) := by
  have hin : (∑ i, ∑ j, f i j * π j) = ∑ j, π j * ∑ i, f i j := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, mul_comm]
  have hout : (∑ i, ∑ j, f i j * π i) = ∑ i, π i * ∑ j, f i j := by
    simp only [Finset.mul_sum, mul_comm]
  have hnet : (∑ i, π i * ((∑ j, f i j) - ∑ j, f j i)) = b * (π s - π t) := by
    simp only [hf.2]
    have hsplit (i : V) : (if i = s then b else if i = t then -b else 0) =
        (if i = s then b else 0) + (if i = t then -b else 0) := by
      by_cases his : i = s <;> by_cases hit : i = t <;> simp_all
    simp [hsplit, mul_add, Finset.sum_add_distrib, mul_ite]
    ring
  simp only [mul_sub, Finset.sum_sub_distrib] at hnet
  simp only [cost, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hin, hout]
  linarith

private theorem local_gap {r f q : ℝ} (hf : 0 ≤ f) (hq : f ≤ q) :
    0 ≤ f * r - min 0 r * q ∧
      (f * r - min 0 r * q = 0 ↔ (0 < r → f = 0) ∧ (r < 0 → f = q)) := by
  rcases lt_trichotomy r 0 with hn | he | hp
  · rw [min_eq_right hn.le, mul_comm r q, ← sub_mul]
    exact ⟨mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hq) hn.le,
      by simp [mul_eq_zero, hn.ne, sub_eq_zero, hn, not_lt_of_ge hn.le]⟩
  · subst r
    simp
  · rw [min_eq_left hp.le, zero_mul, sub_zero]
    exact ⟨mul_nonneg hf hp.le, by simp [mul_eq_zero, hp.ne', hp, not_lt_of_ge hp.le]⟩

private theorem dual_gap {s t : V} {b : ℝ} {c q f : V → V → ℝ}
    (hst : s ≠ t) (hf : Feasible s t b q f) (π : V → ℝ) :
    dualObj s t b c q π ≤ cost c f ∧
      (dualObj s t b c q π = cost c f ↔
        (∀ i j, 0 < c i j - π i + π j → f i j = 0) ∧
        (∀ i j, c i j - π i + π j < 0 → f i j = q i j)) := by
  let r i j := c i j - π i + π j
  let d i j := f i j * r i j - min 0 (r i j) * q i j
  have hgap : cost c f - dualObj s t b c q π = ∑ i, ∑ j, d i j := by
    rw [cost_reduced hst hf π]
    simp only [cost, dualObj, d, r, Finset.sum_sub_distrib]
    ring
  have hn (i j : V) : 0 ≤ d i j := (local_gap (hf.1 i j).1 (hf.1 i j).2).1
  have hsum : 0 ≤ ∑ i, ∑ j, d i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hn i j
  refine ⟨by linarith, ?_⟩
  have hzero : (∑ i, ∑ j, d i j) = 0 ↔ ∀ i j, d i j = 0 := by
    simp only [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn _ j),
      Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hn i j)),
      Finset.mem_univ, forall_const]
  constructor
  · intro he
    have hz := hzero.mp (by linarith)
    exact ⟨fun i j => ((local_gap (hf.1 i j).1 (hf.1 i j).2).2.mp (hz i j)).1,
      fun i j => ((local_gap (hf.1 i j).1 (hf.1 i j).2).2.mp (hz i j)).2⟩
  · rintro ⟨hp, hn'⟩
    have hz := hzero.mpr fun i j => (local_gap (hf.1 i j).1 (hf.1 i j).2).2.mpr
      ⟨hp i j, hn' i j⟩
    linarith

end FlowProof

open FlowProof in
theorem OMA.solution : type_of% @OMA.S_mo_426953.main := by
  intro V _ _ s t hst b c q
  have optimal_price (f : V → V → ℝ) (hf : Feasible s t b q f)
      (hop : ∀ g, Feasible s t b q g → cost c f ≤ cost c g) :
      ∃ π : V → ℝ, (∀ i j, 0 < c i j - π i + π j → f i j = 0) ∧
        (∀ i j, c i j - π i + π j < 0 → f i j = q i j) := by
    obtain ⟨π, hπ⟩ := residual_price (closed_nonneg hf hop)
    refine ⟨π, ?_, ?_⟩
    · intro i j hr
      by_contra h
      have hh : 0 < f i j := lt_of_le_of_ne (hf.1 i j).1 (Ne.symm h)
      have he := hπ j i (-c i j) (Or.inr ⟨hh, rfl⟩)
      linarith
    · intro i j hr
      by_contra h
      have hh : f i j < q i j := lt_of_le_of_ne (hf.1 i j).2 h
      have he := hπ i j (c i j) (Or.inl ⟨hh, rfl⟩)
      linarith
  refine ⟨fun f π hf => (dual_gap hst hf π).1, ?_, ?_⟩
  · intro f hf
    constructor
    · exact optimal_price f hf
    · rintro ⟨π, hπ⟩ g hg
      rw [← (dual_gap hst hf π).2.mpr hπ]
      exact (dual_gap hst hg π).1
  · intro f hf
    constructor
    · intro hop
      obtain ⟨π, hπ⟩ := optimal_price f hf hop
      exact ⟨π, (dual_gap hst hf π).2.mpr hπ⟩
    · rintro ⟨π, hπ⟩ g hg
      rw [← hπ]
      exact (dual_gap hst hg π).1
