import OMAStatements.S_mo_269913
import Mathlib


namespace OMA.MO269913

open Filter Topology OMA.S_mo_269913

/-- covering property of a maximal separated set -/
lemma cover {Z : Type} [MetricSpace Z] {ρ : ℝ} {V : Set Z} (hV : IsMaxSep ρ V) (hρ : 0 < ρ)
    (z : Z) : ∃ v ∈ V, dist z v < ρ := by
  by_contra h
  push Not at h
  have hW : insert z V = V := by
    apply hV.2 (insert z V) (Set.subset_insert _ _)
    intro x hx y hy hxy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact h y hy
    · rw [dist_comm]; exact h x hx
    · exact hV.1 x hx y hy hxy
  have hz : z ∈ V := hW ▸ Set.mem_insert z V
  have := h z hz
  simp at this
  linarith

/-- adjacency changes the level by at most one -/
lemma adj_level {Z : Type} [MetricSpace Z] {r₀ : ℝ} {V : ℤ → Set Z} {p q : Vert V}
    (h : (hypGraph r₀ V).Adj p q) : |q.1 - p.1| ≤ 1 := by
  rw [hypGraph, SimpleGraph.fromRel_adj] at h
  rcases h with ⟨_, h | h⟩ <;> rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [abs_le] <;> constructor <;> omega

lemma walk_level {Z : Type} [MetricSpace Z] {r₀ : ℝ} {V : ℤ → Set Z} {p q : Vert V}
    (w : (hypGraph r₀ V).Walk p q) : |q.1 - p.1| ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c h w ih =>
    have h1 := adj_level h
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    calc |c.1 - a.1| = |(c.1 - b.1) + (b.1 - a.1)| := by ring_nf
      _ ≤ |c.1 - b.1| + |b.1 - a.1| := abs_add_le _ _
      _ ≤ _ := by linarith


/-- the space `{0} ∪ {1/(n+1)}` -/
def ZS : Set ℝ := insert 0 (Set.range (fun n : ℕ => 1 / ((n : ℝ) + 1)))

lemma ZS_bounds (z : ZS) : 0 ≤ (z : ℝ) ∧ (z : ℝ) ≤ 1 := by
  obtain ⟨z, hz⟩ := z
  rcases hz with rfl | ⟨n, rfl⟩
  · simp
  · simp only
    constructor
    · positivity
    · rw [div_le_one (by positivity)]; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith

lemma ZS_dist (x y : ZS) : dist x y = |(x : ℝ) - y| := by
  rw [Subtype.dist_eq, Real.dist_eq]

lemma ZS_dist_le (x y : ZS) : dist x y ≤ 1 := by
  rw [ZS_dist, abs_le]
  have := ZS_bounds x; have := ZS_bounds y
  constructor <;> linarith

lemma ZS_countable : ZS.Countable := (Set.countable_range _).insert 0

/-- separated subsets of `ZS` are finite -/
lemma sep_finite {ρ : ℝ} (hρ : 0 < ρ) (V : Set ZS)
    (hV : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ρ ≤ dist x y) : V.Finite := by
  have himg : ((fun z : ZS => ⌊(z : ℝ) / ρ⌋₊) '' V).Finite := by
    apply (Set.finite_Iic ⌊1 / ρ⌋₊).subset
    rintro _ ⟨z, _, rfl⟩
    simp only [Set.mem_Iic]
    apply Nat.floor_le_floor
    exact div_le_div_of_nonneg_right (ZS_bounds z).2 hρ.le
  refine Set.Finite.of_finite_image himg ?_
  intro x hx y hy hxy
  by_contra hne
  have h1 := hV x hx y hy hne
  simp only at hxy
  have hx0 : 0 ≤ (x : ℝ) / ρ := div_nonneg (ZS_bounds x).1 hρ.le
  have hy0 : 0 ≤ (y : ℝ) / ρ := div_nonneg (ZS_bounds y).1 hρ.le
  have a1 := Nat.floor_le hx0
  have a2 := Nat.lt_floor_add_one ((x : ℝ) / ρ)
  have b1 := Nat.floor_le hy0
  have b2 := Nat.lt_floor_add_one ((y : ℝ) / ρ)
  rw [hxy] at a1 a2
  have : |(x : ℝ) / ρ - (y : ℝ) / ρ| < 1 := by rw [abs_lt]; constructor <;> linarith
  rw [← sub_div, abs_div, abs_of_pos hρ, div_lt_one hρ, ← ZS_dist] at this
  linarith


section fixed
variable (V : ℤ → Set ZS) (hV : ∀ k : ℤ, IsMaxSep ((1 / 6 : ℝ) ^ k) (V k))
include hV

lemma top_unique : ∃ c ∈ V (-1), ∀ v ∈ V (-1), v = c := by
  have hρ : (0:ℝ) < (1 / 6 : ℝ) ^ (-1 : ℤ) := by positivity
  obtain ⟨c, hc, -⟩ := cover (hV (-1)) hρ ⟨0, Set.mem_insert _ _⟩
  refine ⟨c, hc, fun v hv => ?_⟩
  by_contra hne
  have h1 := (hV (-1)).1 v hv c hc hne
  have h2 := ZS_dist_le v c
  norm_num at h1
  linarith

lemma parent_adj (p : Vert V) (u : ZS) (hu : u ∈ V (p.1 - 1))
    (hd : dist (p.2 : ZS) u < (1 / 6 : ℝ) ^ (p.1 - 1)) :
    (hypGraph (1 / 6) V).Adj ⟨p.1 - 1, ⟨u, hu⟩⟩ p := by
  rw [hypGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun h => ?_, Or.inl (Or.inr ⟨by simp, ?_⟩)⟩
  · have := congrArg Sigma.fst h
    simp at this
  · intro x hx
    simp only [Metric.mem_ball] at hx ⊢
    have ht : (1 / 6 : ℝ) ^ (p.1 - 1) = (1 / 6 : ℝ) ^ p.1 * 6 := by
      rw [zpow_sub_one₀ (by norm_num)]; norm_num
    have hpos : (0:ℝ) < (1 / 6 : ℝ) ^ p.1 := by positivity
    rw [ht] at hd ⊢
    calc dist x u ≤ dist x (p.2 : ZS) + dist (p.2 : ZS) u := dist_triangle _ _ _
      _ < 2 * (1 / 6 : ℝ) ^ p.1 + (1 / 6 : ℝ) ^ p.1 * 6 := add_lt_add hx hd
      _ ≤ 2 * ((1 / 6 : ℝ) ^ p.1 * 6) := by nlinarith

lemma path (c : ZS) (hc : c ∈ V (-1)) (huniq : ∀ v ∈ V (-1), v = c) :
    ∀ j : ℕ, ∀ p : Vert V, p.1 = (j : ℤ) - 1 →
      ∃ w : (hypGraph (1 / 6) V).Walk ⟨-1, ⟨c, hc⟩⟩ p, w.length ≤ j := by
  intro j
  induction j with
  | zero =>
    intro p hp
    obtain ⟨k, v⟩ := p
    simp only [Nat.cast_zero, zero_sub] at hp
    subst hp
    have hv : (v : ZS) = c := huniq v v.2
    have e : (⟨-1, ⟨c, hc⟩⟩ : Vert V) = ⟨-1, v⟩ := by
      congr 1; exact Subtype.ext hv.symm
    exact ⟨SimpleGraph.Walk.nil.copy rfl e, by simp⟩
  | succ j ih =>
    intro p hp
    have hρ : (0:ℝ) < (1 / 6 : ℝ) ^ (p.1 - 1) := by positivity
    obtain ⟨u, hu, hd⟩ := cover (hV (p.1 - 1)) hρ (p.2 : ZS)
    obtain ⟨w, hw⟩ := ih ⟨p.1 - 1, ⟨u, hu⟩⟩ (by simp only; push_cast at hp ⊢; omega)
    refine ⟨w.concat (parent_adj V hV p u hu hd), ?_⟩
    rw [SimpleGraph.Walk.length_concat]
    omega


lemma ball_finite (x₀ : Vert V) (R : ℝ) :
    {p : Vert V | (hypGraph (1 / 6) V).Reachable x₀ p ∧
      ((hypGraph (1 / 6) V).dist x₀ p : ℝ) ≤ R}.Finite := by
  have hfin : ∀ k, (V k).Finite := fun k =>
    sep_finite (by positivity : (0:ℝ) < (1 / 6 : ℝ) ^ k) (V k) (hV k).1
  have hsub : {p : Vert V | (hypGraph (1 / 6) V).Reachable x₀ p ∧
      ((hypGraph (1 / 6) V).dist x₀ p : ℝ) ≤ R} ⊆
      ⋃ k ∈ Finset.Icc (x₀.1 - ⌈R⌉₊) (x₀.1 + ⌈R⌉₊),
        Set.range (fun v : V k => (⟨k, v⟩ : Vert V)) := by
    rintro ⟨k, v⟩ ⟨hr, hd⟩
    obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
    have h1 := walk_level w
    rw [hw] at h1
    have h2 : ((hypGraph (1 / 6) V).dist x₀ ⟨k, v⟩ : ℝ) ≤ ⌈R⌉₊ := hd.trans (Nat.le_ceil R)
    have h3 : (hypGraph (1 / 6) V).dist x₀ ⟨k, v⟩ ≤ ⌈R⌉₊ := by exact_mod_cast h2
    simp only [Set.mem_iUnion, Set.mem_range, Finset.mem_Icc]
    refine ⟨k, ?_, v, rfl⟩
    simp only at h1
    rw [abs_le] at h1
    constructor <;> omega
  refine Set.Finite.subset ?_ hsub
  refine Set.Finite.biUnion (Finset.finite_toSet _) fun k _ => ?_
  have := (hfin k).to_subtype
  exact Set.finite_range _

lemma count (j : ℕ) : (6 : ℝ) ^ j ≤ ((V ((2 * j + 1 : ℕ) : ℤ)).ncard : ℝ) := by
  set k : ℤ := ((2 * j + 1 : ℕ) : ℤ)
  have hρ : (0:ℝ) < (1 / 6 : ℝ) ^ k := by positivity
  have hk : (1 / 6 : ℝ) ^ k = (1 / 6 : ℝ) ^ (2 * j + 1) := by
    simp only [k]; exact zpow_natCast _ _
  have hfin : (V k).Finite := sep_finite hρ (V k) (hV k).1
  set N : ℕ := 6 ^ j
  have hmem : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ∈ ZS := fun n => Set.mem_insert_of_mem _ ⟨n, rfl⟩
  have hc : ∀ n : ℕ, ∃ v ∈ V k, dist (⟨1 / ((n : ℝ) + 1), hmem n⟩ : ZS) v < (1 / 6 : ℝ) ^ k :=
    fun n => cover (hV k) hρ _
  choose g hg1 hg2 using hc
  have hle := Set.ncard_le_ncard_of_injOn g (s := ((Finset.range N : Finset ℕ) : Set ℕ))
    (fun n _ => hg1 n) ?_ hfin
  · rw [Set.ncard_coe_finset, Finset.card_range] at hle
    have : ((N : ℕ) : ℝ) = (6 : ℝ) ^ j := by simp [N]
    rw [← this]; exact_mod_cast hle
  · intro n hn m hm hnm
    by_contra hne
    simp only [Finset.coe_range, Set.mem_Iio] at hn hm
    have hd : dist (⟨1 / ((n : ℝ) + 1), hmem n⟩ : ZS) ⟨1 / ((m : ℝ) + 1), hmem m⟩
        < 2 * (1 / 6 : ℝ) ^ k := by
      calc _ ≤ dist (⟨1 / ((n : ℝ) + 1), hmem n⟩ : ZS) (g n) +
            dist (g m) (⟨1 / ((m : ℝ) + 1), hmem m⟩ : ZS) := by
              rw [hnm]; exact dist_triangle _ _ _
        _ < (1 / 6 : ℝ) ^ k + (1 / 6 : ℝ) ^ k := by
              apply add_lt_add (hg2 n); rw [dist_comm]; exact hg2 m
        _ = _ := by ring
    rw [ZS_dist] at hd
    simp only at hd
    have hNpos : (0:ℝ) < N := by positivity
    have hn' : (n : ℝ) + 1 ≤ N := by exact_mod_cast hn
    have hm' : (m : ℝ) + 1 ≤ N := by exact_mod_cast hm
    -- lower bound on the distance
    have key : ∀ a b : ℕ, a < b → (b : ℝ) + 1 ≤ N → (a : ℝ) + 1 ≤ N →
        1 / ((N : ℝ) * N) ≤ |1 / ((a : ℝ) + 1) - 1 / ((b : ℝ) + 1)| := by
      intro a b hab hb ha
      have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
      have e : 1 / ((a : ℝ) + 1) - 1 / ((b : ℝ) + 1) = (b - a) / ((a + 1) * (b + 1)) := by
        field_simp; ring
      rw [e, abs_of_nonneg (by apply div_nonneg <;> nlinarith)]
      calc 1 / ((N : ℝ) * N) ≤ 1 / (((a : ℝ) + 1) * ((b : ℝ) + 1)) := by
            apply one_div_le_one_div_of_le (by positivity)
            exact mul_le_mul ha hb (by positivity) (by positivity)
        _ ≤ _ := by
            apply div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hlow : 1 / ((N : ℝ) * N) ≤ |1 / ((n : ℝ) + 1) - 1 / ((m : ℝ) + 1)| := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact key n m h hm' hn'
      · rw [abs_sub_comm]; exact key m n h hn' hm'
    have hNN : 2 * (1 / 6 : ℝ) ^ k ≤ 1 / ((N : ℝ) * N) := by
      rw [hk]
      have : ((N : ℕ) : ℝ) = (6 : ℝ) ^ j := by simp [N]
      rw [this, ← pow_add, pow_succ, one_div_pow, show j + j = 2 * j by ring]
      have hx : (0:ℝ) < 1 / (6:ℝ) ^ (2 * j) := by positivity
      linarith
    linarith

end fixed

end OMA.MO269913

open Filter Topology OMA.S_mo_269913 OMA.MO269913 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269913.main) := by
  classical
  intro h
  have hex : ∀ k : ℤ, ∃ W : Set ZS, IsMaxSep ((1 / 6 : ℝ) ^ k) W := by
    intro k
    have hZ : ∀ c ⊆ {W : Set ZS | ∀ x ∈ W, ∀ y ∈ W, x ≠ y → (1 / 6 : ℝ) ^ k ≤ dist x y},
        IsChain (· ⊆ ·) c → ∃ ub ∈ {W : Set ZS | ∀ x ∈ W, ∀ y ∈ W, x ≠ y →
          (1 / 6 : ℝ) ^ k ≤ dist x y}, ∀ s ∈ c, s ⊆ ub := by
      intro c hc hchain
      refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
      intro x hx y hy hxy
      obtain ⟨s, hs, hxs⟩ := hx
      obtain ⟨t, ht, hyt⟩ := hy
      rcases hchain.total hs ht with hst | hts
      · exact hc ht x (hst hxs) y hyt hxy
      · exact hc hs x hxs y (hts hyt) hxy
    obtain ⟨m, hm⟩ := zorn_subset _ hZ
    exact ⟨m, hm.1, fun W hmW hW => le_antisymm (hm.2 hW hmW) hmW⟩
  choose V hV using hex
  obtain ⟨c, hc, huniq⟩ := top_unique V hV
  have hT := h ZS (1 / 6) (by norm_num) le_rfl V hV ⟨-1, ⟨c, hc⟩⟩
  have hdim : dimH (Set.univ : Set ZS) = 0 := by
    have : Countable ZS := ZS_countable.to_subtype
    exact dimH_countable Set.countable_univ
  rw [hdim] at hT
  have hev1 := (tendsto_order.1 hT).2 (ENNReal.ofReal (1 / 4)) (by simp)
  have hev2 : ∀ᶠ R in atTop, ENNReal.ofReal (1 / 4) ≤ ENNReal.ofReal ((1 / R) *
      Real.logb (1 / (1 / 6)) (vol (1 / 6) V ⟨-1, ⟨c, hc⟩⟩ R)) := by
    filter_upwards [eventually_ge_atTop (8:ℝ)] with R hR
    apply ENNReal.ofReal_le_ofReal
    set j : ℕ := ⌊R / 2⌋₊ - 1 with hjdef
    have hfl : 4 ≤ ⌊R / 2⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hj : (j : ℝ) = (⌊R / 2⌋₊ : ℝ) - 1 := by
      rw [hjdef, Nat.cast_sub (by omega)]; simp
    have hjR : (2 * j + 2 : ℝ) ≤ R := by
      have := Nat.floor_le (show 0 ≤ R / 2 by linarith); rw [hj]; linarith
    have hjR' : R / 2 - 2 ≤ (j : ℝ) := by
      have := Nat.lt_floor_add_one (R / 2); rw [hj]; linarith
    have hvol : (6 : ℝ) ^ j ≤ vol (1 / 6) V ⟨-1, ⟨c, hc⟩⟩ R := by
      refine (count V hV j).trans ?_
      unfold vol
      set k : ℤ := ((2 * j + 1 : ℕ) : ℤ) with hk
      have := Set.ncard_le_ncard_of_injOn
        (fun z : ZS => if hz : z ∈ V k then (⟨k, ⟨z, hz⟩⟩ : Vert V) else ⟨-1, ⟨c, hc⟩⟩)
        (s := V k) ?_ ?_ (ball_finite V hV ⟨-1, ⟨c, hc⟩⟩ R)
      · exact_mod_cast this
      · intro z hz
        simp only [dif_pos hz, Set.mem_setOf_eq]
        obtain ⟨w, hw⟩ := path V hV c hc huniq (2 * j + 2) ⟨k, ⟨z, hz⟩⟩
          (by simp only [hk]; push_cast; ring)
        refine ⟨⟨w⟩, ?_⟩
        have h1 := SimpleGraph.dist_le w
        have h2 : ((hypGraph (1 / 6) V).dist ⟨-1, ⟨c, hc⟩⟩ ⟨k, ⟨z, hz⟩⟩ : ℝ) ≤ 2 * j + 2 := by
          exact_mod_cast h1.trans hw
        linarith
      · intro z hz z' hz' hzz
        simp only [dif_pos hz, dif_pos hz'] at hzz
        have := eq_of_heq (Sigma.mk.inj_iff.mp hzz).2
        exact congrArg Subtype.val this
    have hlog : (j : ℝ) ≤ Real.logb 6 (vol (1 / 6) V ⟨-1, ⟨c, hc⟩⟩ R) := by
      calc (j : ℝ) = Real.logb 6 ((6 : ℝ) ^ j) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
        _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by positivity) hvol
    rw [show (1 : ℝ) / (1 / 6) = 6 by norm_num]
    have hRpos : 0 < R := by linarith
    rw [one_div_mul_eq_div, le_div_iff₀ hRpos]
    nlinarith
  obtain ⟨R, h1, h2⟩ := (hev1.and hev2).exists
  exact lt_irrefl _ (h2.trans_lt h1)
