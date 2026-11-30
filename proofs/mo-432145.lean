import OMAStatements.S_mo_432145

open OMA.S_mo_432145

namespace SlowTreeWalk

lemma tree_adj_append {u v : Vtx} {x : Fin 3} (h : v.val = u.val ++ [x]) :
    tree.Adj u v := by
  change u ≠ v ∧ ((∃ x, v.val = u.val ++ [x]) ∨ (∃ x, u.val = v.val ++ [x]))
  refine ⟨?_, Or.inl ⟨x, h⟩⟩
  intro huv
  subst v
  have hl := congrArg List.length h
  simp at hl

lemma prefix_walk {u v : Vtx} (s : List (Fin 3)) (h : v.val = u.val ++ s) :
    ∃ p : tree.Walk u v, p.length = s.length := by
  induction s generalizing u with
  | nil =>
      have he : u = v := Subtype.ext (by simpa using h.symm)
      subst v
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | cons x s ih =>
      have hc : (u.val ++ [x]).IsChain (· ≠ ·) := by
        have hv : (u.val ++ [x] ++ s).IsChain (· ≠ ·) := by
          rw [List.append_assoc]
          exact h ▸ v.property
        exact hv.left_of_append
      let mid : Vtx := ⟨u.val ++ [x], hc⟩
      have hm : v.val = mid.val ++ s := by simpa [mid] using h
      obtain ⟨p, hp⟩ := ih hm
      exact ⟨p.cons (tree_adj_append (x := x) rfl), by simp [hp]⟩

-- A tour traverses each edge of an ordered full binary tree once in each direction.
inductive Tour where
  | leaf
  | fork (l r : Tour)

namespace Tour

def dur : Tour → ℕ
  | leaf => 0
  | fork l r => l.dur + r.dur + 4

def height : Tour → ℕ
  | leaf => 0
  | fork l r => max l.height r.height + 1

-- Bounds on the depth reached in the first or last m steps of a tour.
def front (m : ℕ) : Tour → ℕ
  | leaf => 0
  | fork l r => max (l.front m + 1) (if l.dur < m then r.front m + 1 else 0)

def back (m : ℕ) : Tour → ℕ
  | leaf => 0
  | fork l r => max (r.back m + 1) (if r.dur < m then l.back m + 1 else 0)

def ends (m : ℕ) (t : Tour) : ℕ := max (t.front m) (t.back m)

-- The same endpoint bounds must hold for every subtree.
def Good (m R : ℕ) : Tour → Prop
  | leaf => True
  | fork l r => (fork l r).ends m ≤ R ∧ l.Good m R ∧ r.Good m R

lemma ends_fork (m B : ℕ) {l r : Tour} (hl : l.ends m ≤ B) (hr : r.ends m ≤ B) :
    (fork l r).ends m ≤ B + 1 := by
  simp only [ends, max_le_iff] at hl hr ⊢
  simp only [front, back, max_le_iff]
  split <;> split <;> omega

lemma ends_height (m : ℕ) (t : Tour) : t.ends m ≤ t.height := by
  induction t with
  | leaf => rfl
  | fork l r hl hr =>
    exact ends_fork m (max l.height r.height) (hl.trans (le_max_left ..))
      (hr.trans (le_max_right ..))

lemma good_of_height (m R : ℕ) (t : Tour) (h : t.height ≤ R) : t.Good m R := by
  induction t with
  | leaf => trivial
  | fork l r hl hr =>
    refine ⟨(ends_height _ _).trans h, hl ?_, hr ?_⟩ <;> simp [height, max_def] at h <;> split at h <;> omega

-- Each of the two routes to a continuation t has an excursion g in both directions.
def layer (g t : Tour) : Tour := fork (fork g (fork t g)) (fork g (fork t g))

lemma layer_height (g t : Tour) : (layer g t).height = max g.height t.height + 3 := by
  simp only [layer, height, max_self]; omega

lemma layer_small (m R B : ℕ) {g t : Tour} (hg : g.Good m R) (ht : t.Good m R)
    (heg : g.ends m ≤ B) (het : t.ends m ≤ B) (hR : B + 3 ≤ R) :
    (layer g t).Good m R ∧ (layer g t).ends m ≤ B + 3 := by
  have h1 := ends_fork m B het heg
  have h2 := ends_fork m (B + 1) (l := g) (heg.trans (by omega)) h1
  have h3 := ends_fork m (B + 2) h2 h2
  have g1 : (fork t g).Good m R := ⟨h1.trans (by omega), ht, hg⟩
  have g2 : (fork g (fork t g)).Good m R := ⟨h2.trans (by omega), hg, g1⟩
  exact ⟨⟨h3.trans (by omega), g2, g2⟩, h3⟩

lemma layer_large (m R B D : ℕ) {g t : Tour} (hg : g.Good m R) (ht : t.Good m R)
    (hbig : m ≤ g.dur) (heg : g.ends m ≤ B) (het : t.ends m ≤ D)
    (hR : B + 3 ≤ R) (hD : D + 1 ≤ R) :
    (layer g t).Good m R ∧ (layer g t).ends m ≤ B + 3 := by
  have h1 := ends_fork m (max B D) (l := t) (r := g)
    (het.trans (le_max_right ..)) (heg.trans (le_max_left ..))
  have hbig' : ¬ (fork t g).dur < m := by simp [dur]; omega
  have hbig'' : ¬ g.dur < m := by omega
  have h2 : (fork g (fork t g)).ends m ≤ B + 2 := by
    simp only [ends, front, back, if_neg hbig', if_neg hbig'', max_zero, max_le_iff] at heg ⊢
    omega
  have h3 := ends_fork m (B + 2) h2 h2
  have g1 : (fork t g).Good m R := ⟨h1.trans (by omega), ht, hg⟩
  have g2 : (fork g (fork t g)).Good m R := ⟨h2.trans (by omega), hg, g1⟩
  exact ⟨⟨h3.trans (by omega), g2, g2⟩, h3⟩

def seed : Tour := fork leaf leaf

-- Insert a layer of rank n between two copies of the lower-rank context.
def ctx : ℕ → Tour → Tour
  | 0, t => t
  | n + 1, t => ctx n (layer (ctx n seed) (ctx n t))

def excursion (n : ℕ) : Tour := ctx n seed

def width (n : ℕ) : ℕ := 3 * (2 ^ n - 1)

lemma width_succ (n : ℕ) : width (n + 1) = width n + 3 + width n := by
  have h : 0 < (2 : ℕ) ^ n := by positivity
  simp [width, pow_succ]; omega

lemma ctx_height (n : ℕ) (t : Tour) : (ctx n t).height ≤ max t.height 1 + width n := by
  induction n generalizing t with
  | zero => simp [ctx, width]
  | succ n ih =>
    rw [ctx, width_succ]
    have h1 := ih seed
    have h2 := ih t
    have h3 := ih (layer (ctx n seed) (ctx n t))
    rw [layer_height] at h3
    change (ctx n seed).height ≤ 1 + width n at h1
    omega

lemma excursion_height (n : ℕ) : (excursion n).height ≤ width n + 1 := by
  simpa [excursion, seed, height, Nat.add_comm] using ctx_height n seed

lemma dur_layer (g t : Tour) : 2 * t.dur ≤ (layer g t).dur := by
  simp [layer, dur]; omega

lemma ctx_dur (n : ℕ) (t : Tour) : 2 ^ (2 ^ n - 1) * t.dur ≤ (ctx n t).dur := by
  induction n generalizing t with
  | zero => simp [ctx]
  | succ n ih =>
    let e := 2 ^ n - 1
    have he : 2 ^ (n + 1) - 1 = e + (1 + e) := by
      have h : 0 < (2 : ℕ) ^ n := by positivity
      simp [e, pow_succ]; omega
    rw [ctx, he, pow_add, pow_add, pow_one, Nat.mul_assoc, Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (ih t)).trans (dur_layer _ _))).trans (ih _)

lemma excursion_dur (n : ℕ) : 2 ^ (2 ^ n) ≤ (excursion n).dur := by
  have h : 2 ^ n - 1 + 1 = (2 : ℕ) ^ n := Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))
  conv_lhs => rw [← h, pow_add, pow_one]
  exact (Nat.mul_le_mul_left _ (by decide : 2 ≤ seed.dur)).trans (ctx_dur n seed)

lemma ctx_small (n m R B : ℕ) (t : Tour) (ht : t.Good m R) (het : t.ends m ≤ B)
    (hguards : ∀ i < n, (excursion i).Good m R ∧ (excursion i).ends m ≤ B)
    (hR : B + width n ≤ R) : (ctx n t).Good m R ∧ (ctx n t).ends m ≤ B + width n := by
  induction n generalizing t B with
  | zero => simpa [ctx, width] using And.intro ht het
  | succ n ih =>
    rw [ctx, width_succ] at ⊢
    rw [width_succ] at hR
    obtain ⟨hi, hie⟩ := ih B t ht het (fun i hi => hguards i (by omega)) (by omega)
    obtain ⟨hg, hge⟩ := hguards n (by omega)
    obtain ⟨hl, hle⟩ := layer_small m R (B + width n) hg hi (hge.trans (by omega)) hie (by omega)
    have ho := ih (B + width n + 3) _ hl hle
      (fun i hi => ⟨(hguards i (by omega)).1, (hguards i (by omega)).2.trans (by omega)⟩) (by omega)
    simpa [excursion, Nat.add_assoc] using ho

lemma ctx_large (k n : ℕ) (hkn : k ≤ n) :
    let m := 2 ^ (2 ^ k)
    let B := width k + 4
    let U := B + width k
    let R := U + 6 + width k
    ∀ t, t.Good m R → t.ends m ≤ U + 3 →
      (ctx n t).Good m R ∧ (ctx n t).ends m ≤ (if n = k then U + 3 + width k else U) := by
  dsimp only
  let m : ℕ := 2 ^ (2 ^ k)
  let B := width k + 4
  let U := B + width k
  let R := U + 6 + width k
  change ∀ t, t.Good m R → t.ends m ≤ U + 3 →
    (ctx n t).Good m R ∧ (ctx n t).ends m ≤ (if n = k then U + 3 + width k else U)
  have hs : ∀ i < k, (excursion i).height ≤ B := by
    intro i hi
    have hp : (2 : ℕ) ^ i ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    exact (excursion_height i).trans (by dsimp [B, width]; omega)
  have applySmall (t : Tour) (b : ℕ) (hb : B ≤ b) (hr : b + width k ≤ R)
      (ht : t.Good m R) (he : t.ends m ≤ b) :=
    ctx_small k m R b t ht he
      (fun i hi => ⟨good_of_height m R _ ((hs i hi).trans (by omega)),
        (ends_height m _).trans ((hs i hi).trans hb)⟩) hr
  have seedGood : seed.Good m R := good_of_height m R _ (by change 1 ≤ R; dsimp [R]; omega)
  have seedEnds : seed.ends m ≤ U + 3 := (ends_height m _).trans (by simp [seed, height])
  induction n, hkn using Nat.le_induction with
  | base =>
    intro t ht he
    simpa using applySmall t (U + 3) (by dsimp [U]; omega) (by dsimp [R]; omega) ht he
  | succ n hkn ih =>
    intro t ht he
    obtain ⟨ht', he'⟩ := ih t ht he
    obtain ⟨hg, hge⟩ := ih seed seedGood seedEnds
    have hbig : m ≤ (ctx n seed).dur := by
      apply le_trans _ (excursion_dur n)
      apply Nat.pow_le_pow_right (by decide)
      exact Nat.pow_le_pow_right (by decide) hkn
    rw [ctx, if_neg (by omega : n + 1 ≠ k)]
    by_cases h : n = k
    · subst n
      simp only [if_true] at he'
      have hgk : (ctx k seed).ends m ≤ width k + 1 :=
        (ends_height m _).trans (excursion_height k)
      obtain ⟨hl, hle⟩ := layer_large m R (width k + 1) (U + 3 + width k)
        hg ht' hbig hgk he' (by dsimp [R, U, B]; omega) (by dsimp [R]; omega)
      exact applySmall _ B le_rfl (by dsimp [R, U]; omega) hl hle
    · simp only [if_neg h] at he' hge
      obtain ⟨hl, hle⟩ := layer_large m R U U hg ht' hbig hge he'
        (by dsimp [R]; omega) (by dsimp [R]; omega)
      have ho := ih _ hl hle
      simpa [h] using ho

lemma excursion_good (k n : ℕ) :
    (excursion n).Good (2 ^ (2 ^ k)) (10 * 2 ^ k + 10) := by
  let m : ℕ := 2 ^ (2 ^ k)
  let R := width k + 4 + width k + 6 + width k
  have hR : R ≤ 10 * 2 ^ k + 10 := by dsimp [R, width]; omega
  have weaken (t : Tour) (h : t.Good m R) : t.Good m (10 * 2 ^ k + 10) := by
    induction t with
    | leaf => trivial
    | fork l r hl hr => exact ⟨h.1.trans hR, hl h.2.1, hr h.2.2⟩
  apply weaken
  by_cases hh : k ≤ n
  · have hseed : seed.Good m R := good_of_height _ _ _ (by change 1 ≤ R; dsimp [R]; omega)
    have hseed' : seed.ends m ≤ width k + 4 + width k + 3 :=
      (ends_height _ _).trans (by simp [seed, height])
    exact (ctx_large k n hh seed hseed hseed').1
  · apply good_of_height
    apply (excursion_height n).trans
    have hp : (2 : ℕ) ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [R, width]
    omega

end Tour

def root : Vtx := ⟨[], by simp⟩

lemma tree_connected : tree.Connected := by
  letI : Nonempty Vtx := ⟨root⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨p, _⟩ := prefix_walk (u := root) (v := u) u.val (by simp [root])
  obtain ⟨q, _⟩ := prefix_walk (u := root) (v := v) v.val (by simp [root])
  exact ⟨p.reverse.append q⟩

def color (p : Fin 3) (b : Bool) : Fin 3 :=
  if p = 0 then (if b then 2 else 1) else if b then (if p = 1 then 2 else 1) else 0

lemma color_ne (p : Fin 3) (b : Bool) : p ≠ color p b := by
  fin_cases p <;> cases b <;> decide

lemma colors_ne (p : Fin 3) : color p false ≠ color p true := by
  fin_cases p <;> decide

def child (u : Vtx) (b : Bool) : Vtx :=
  ⟨u.val ++ [color (u.val.getLast?.getD 2) b], u.property.append (by simp) (by
    intro x hx y hy
    have hx' : u.val.getLast? = some x := by simpa [eq_comm] using hx
    have hy' : y = color (u.val.getLast?.getD 2) b := by simpa [eq_comm] using hy
    rw [hy', hx']
    exact color_ne x b)⟩

lemma child_dist (u : Vtx) (b : Bool) : tree.dist u (child u b) = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr (tree_adj_append rfl)

namespace Tour

-- At a fork, tour the left subtree before the right subtree.
def point : Tour → Vtx → ℕ → Vtx
  | leaf, u, _ => u
  | fork l r, u, n =>
    if 0 < n ∧ n ≤ l.dur + 1 then l.point (child u false) (n - 1)
    else if l.dur + 2 < n ∧ n < (fork l r).dur then
      r.point (child u true) (n - (l.dur + 3))
    else u

lemma point_zero (t : Tour) (u : Vtx) : t.point u 0 = u := by
  cases t <;> simp [point]

lemma point_dur (t : Tour) (u : Vtx) : t.point u t.dur = u := by
  cases t with
  | leaf => rfl
  | fork l r => simp [point, dur, show ¬ l.dur + r.dur + 4 ≤ l.dur + 1 by omega]

lemma point_alt (l r : Tour) (u : Vtx) (n : ℕ) :
    ((n = 0 ∨ n = l.dur + 2 ∨ l.dur + r.dur + 4 ≤ n) ∧ (fork l r).point u n = u) ∨
    ((0 < n ∧ n ≤ l.dur + 1) ∧ (fork l r).point u n = l.point (child u false) (n - 1)) ∨
    ((l.dur + 2 < n ∧ n < l.dur + r.dur + 4) ∧
      (fork l r).point u n = r.point (child u true) (n - (l.dur + 3))) := by
  by_cases h₁ : 0 < n ∧ n ≤ l.dur + 1
  · exact Or.inr (Or.inl ⟨h₁, by simp [point, h₁]⟩)
  by_cases h₂ : l.dur + 2 < n ∧ n < l.dur + r.dur + 4
  · exact Or.inr (Or.inr ⟨h₂, by simp [point, dur, h₁, h₂]⟩)
  · exact Or.inl ⟨by omega, by simp [point, dur, h₁, h₂]⟩

lemma point_front (t : Tour) (u : Vtx) (n m : ℕ) (hn : n ≤ m) :
    tree.dist u (t.point u n) ≤ t.front m := by
  induction t generalizing u n with
  | leaf => simp [point, front]
  | fork l r hl hr =>
    rcases point_alt l r u n with ⟨_, h⟩ | ⟨hi, h⟩ | ⟨hi, h⟩
    · simp [h]
    · rw [h]
      have h₂ := hl (child u false) (n - 1) (by omega)
      have h₃ := tree_connected.dist_triangle (u := u) (v := child u false)
        (w := l.point (child u false) (n - 1))
      rw [child_dist] at h₃
      simp only [front]
      have := le_max_left (l.front m + 1) (if l.dur < m then r.front m + 1 else 0)
      omega
    · rw [h]
      have h₂ := hr (child u true) (n - (l.dur + 3)) (by omega)
      have h₃ := tree_connected.dist_triangle (u := u) (v := child u true)
        (w := r.point (child u true) (n - (l.dur + 3)))
      rw [child_dist] at h₃
      simp only [front, if_pos (show l.dur < m by omega)]
      have := le_max_right (l.front m + 1) (r.front m + 1)
      omega

lemma point_back (t : Tour) (u : Vtx) (n m : ℕ) (hn : t.dur - n ≤ m) :
    tree.dist u (t.point u n) ≤ t.back m := by
  induction t generalizing u n with
  | leaf => simp [point, back]
  | fork l r hl hr =>
    simp only [dur] at hn
    rcases point_alt l r u n with ⟨_, h⟩ | ⟨hi, h⟩ | ⟨hi, h⟩
    · simp [h]
    · rw [h]
      have h₂ := hl (child u false) (n - 1) (by omega)
      have h₃ := tree_connected.dist_triangle (u := u) (v := child u false)
        (w := l.point (child u false) (n - 1))
      rw [child_dist] at h₃
      simp only [back, if_pos (show r.dur < m by omega)]
      have := le_max_right (r.back m + 1) (l.back m + 1)
      omega
    · rw [h]
      have h₂ := hr (child u true) (n - (l.dur + 3)) (by omega)
      have h₃ := tree_connected.dist_triangle (u := u) (v := child u true)
        (w := r.point (child u true) (n - (l.dur + 3)))
      rw [child_dist] at h₃
      simp only [back]
      have := le_max_left (r.back m + 1) (if r.dur < m then l.back m + 1 else 0)
      omega

lemma point_span (t : Tour) (m R : ℕ) (hg : t.Good m R) (u : Vtx) (a b : ℕ)
    (hab : a ≤ b) (hm : b - a ≤ m) : tree.dist (t.point u a) (t.point u b) ≤ 2 * R + 2 := by
  induction t generalizing u a b with
  | leaf => simp [point]
  | fork l r hl hr =>
    have childEnds (t : Tour) (ht : t.Good m R) : t.front m ≤ R ∧ t.back m ≤ R := by
      cases t with
      | leaf => simp [front, back]
      | fork l r => exact ⟨(le_max_left ..).trans ht.1, (le_max_right ..).trans ht.1⟩
    obtain ⟨lf, lb⟩ := childEnds l hg.2.1
    obtain ⟨rf, rb⟩ := childEnds r hg.2.2
    have pre (t : Tour) (v : Bool) (i : ℕ) (hi : i ≤ m) (h : t.front m ≤ R) :
        tree.dist u (t.point (child u v) i) ≤ R + 1 := by
      have hh := tree_connected.dist_triangle (u := u) (v := child u v) (w := t.point (child u v) i)
      rw [child_dist] at hh
      have hf := (point_front t (child u v) i m hi).trans h
      omega
    have post (t : Tour) (v : Bool) (i : ℕ) (hi : t.dur - i ≤ m) (h : t.back m ≤ R) :
        tree.dist (t.point (child u v) i) u ≤ R + 1 := by
      have hh := tree_connected.dist_triangle (u := u) (v := child u v) (w := t.point (child u v) i)
      rw [child_dist] at hh
      rw [SimpleGraph.dist_comm]
      have hf := (point_back t (child u v) i m hi).trans h
      omega
    rcases point_alt l r u a with ⟨ha, hpa⟩ | ⟨ha, hpa⟩ | ⟨ha, hpa⟩ <;>
      rcases point_alt l r u b with ⟨hb, hpb⟩ | ⟨hb, hpb⟩ | ⟨hb, hpb⟩ <;> rw [hpa, hpb]
    · simp
    · exact (pre l false _ (by omega) lf).trans (by omega)
    · exact (pre r true _ (by omega) rf).trans (by omega)
    · exact (post l false _ (by omega) lb).trans (by omega)
    · exact hl hg.2.1 _ _ _ (by omega) (by omega)
    · have h₁ := post l false (a - 1) (by omega) lb
      have h₂ := pre r true (b - (l.dur + 3)) (by omega) rf
      have h₃ := tree_connected.dist_triangle (u := l.point (child u false) (a - 1)) (v := u)
        (w := r.point (child u true) (b - (l.dur + 3)))
      omega
    · exact (post r true _ (by omega) rb).trans (by omega)
    · omega
    · exact hr hg.2.2 _ _ _ (by omega) (by omega)

lemma point_step (t : Tour) (u : Vtx) (a : ℕ) :
    tree.dist (t.point u a) (t.point u (a + 1)) ≤ 1 := by
  induction t generalizing u a with
  | leaf => simp [point]
  | fork l r hl hr =>
    rcases point_alt l r u a with ⟨ha, hpa⟩ | ⟨ha, hpa⟩ | ⟨ha, hpa⟩ <;>
      rcases point_alt l r u (a + 1) with ⟨hb, hpb⟩ | ⟨hb, hpb⟩ | ⟨hb, hpb⟩ <;> rw [hpa, hpb]
    · simp
    · rw [show a + 1 - 1 = 0 by omega, point_zero, child_dist]
    · rw [show a + 1 - (l.dur + 3) = 0 by omega, point_zero, child_dist]
    · rw [show a - 1 = l.dur by omega, point_dur, SimpleGraph.dist_comm, child_dist]
    · rw [show a + 1 - 1 = (a - 1) + 1 by omega]
      exact hl _ _
    · omega
    · rw [show a - (l.dur + 3) = r.dur by omega, point_dur, SimpleGraph.dist_comm, child_dist]
    · omega
    · rw [show a + 1 - (l.dur + 3) = (a - (l.dur + 3)) + 1 by omega]
      exact hr _ _

lemma point_prefix (t : Tour) (u : Vtx) (n : ℕ) : u.val <+: (t.point u n).val := by
  induction t generalizing u n with
  | leaf => simp [point]
  | fork l r hl hr =>
    rcases point_alt l r u n with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h]
    · exact (show u.val <+: (child u false).val from ⟨_, rfl⟩).trans (hl _ _)
    · exact (show u.val <+: (child u true).val from ⟨_, rfl⟩).trans (hr _ _)

lemma point_length (t : Tour) (u : Vtx) (n : ℕ) : (t.point u n).val.length ≤ u.val.length + n := by
  induction t generalizing u n with
  | leaf => simp [point]
  | fork l r hl hr =>
    have hc (d : Bool) : (child u d).val.length = u.val.length + 1 := by simp [child]
    rcases point_alt l r u n with ⟨_, h⟩ | ⟨hi, h⟩ | ⟨hi, h⟩ <;> rw [h]
    · omega
    · have hh := hl (child u false) (n - 1)
      rw [hc] at hh
      omega
    · have hh := hr (child u true) (n - (l.dur + 3))
      rw [hc] at hh
      omega

-- Label the visits before, between and after the child tours.
def tag : Tour → ℕ → Fin 3
  | leaf, _ => 0
  | fork l r, n =>
    if 0 < n ∧ n ≤ l.dur + 1 then l.tag (n - 1)
    else if l.dur + 2 < n ∧ n < (fork l r).dur then r.tag (n - (l.dur + 3))
    else if n = 0 then 0 else if n = l.dur + 2 then 1 else 2

lemma tag_root (l r : Tour) (a : ℕ)
    (h : a = 0 ∨ a = l.dur + 2 ∨ a = l.dur + r.dur + 4) :
    (fork l r).tag a = (if a = 0 then 0 else if a = l.dur + 2 then 1 else 2) := by
  have ha : ¬ (0 < a ∧ a ≤ l.dur + 1) := by omega
  have hb : ¬ (l.dur + 2 < a ∧ a < l.dur + r.dur + 4) := by omega
  simp [tag, dur, ha, hb]

lemma tag_injective (t : Tour) (u : Vtx) (a b : ℕ) (ha : a ≤ t.dur) (hb : b ≤ t.dur)
    (hp : t.point u a = t.point u b) (ht : t.tag a = t.tag b) : a = b := by
  induction t generalizing u a b with
  | leaf => simp [dur] at ha hb; omega
  | fork l r hl hr =>
    simp only [dur] at ha hb
    have deep (p : Tour) (d : Bool) (n : ℕ) : u ≠ p.point (child u d) n := by
      obtain ⟨w, hw⟩ := point_prefix p (child u d) n
      intro e
      rw [← e] at hw
      have hh := congrArg List.length hw
      simp [child] at hh
    have apart (p q : Tour) (a b : ℕ) :
        p.point (child u false) a ≠ q.point (child u true) b := by
      obtain ⟨s, hs⟩ := point_prefix p (child u false) a
      obtain ⟨t, ht⟩ := point_prefix q (child u true) b
      intro e
      rw [e, ← ht] at hs
      simp only [child, List.append_assoc, List.singleton_append, List.append_cancel_left_eq,
        List.cons.injEq] at hs
      exact colors_ne _ hs.1
    rcases point_alt l r u a with ⟨ha', hpa⟩ | ⟨ha', hpa⟩ | ⟨ha', hpa⟩ <;>
      rcases point_alt l r u b with ⟨hb', hpb⟩ | ⟨hb', hpb⟩ | ⟨hb', hpb⟩ <;> rw [hpa, hpb] at hp
    · have h₁ : a = 0 ∨ a = l.dur + 2 ∨ a = l.dur + r.dur + 4 := by omega
      have h₂ : b = 0 ∨ b = l.dur + 2 ∨ b = l.dur + r.dur + 4 := by omega
      rw [tag_root l r a h₁, tag_root l r b h₂] at ht
      have hsep : l.dur + r.dur + 4 ≠ l.dur + 2 := by omega
      rcases h₁ with h | h | h <;> rcases h₂ with j | j | j <;>
        simp [h, j, hsep] at ht ⊢
    · exact (deep l false _ hp).elim
    · exact (deep r true _ hp).elim
    · exact (deep l false _ hp.symm).elim
    · have ht' : l.tag (a - 1) = l.tag (b - 1) := by simpa [tag, ha', hb'] using ht
      have := hl _ _ _ (by omega) (by omega) hp ht'
      omega
    · exact (apart l r _ _ hp).elim
    · exact (deep r true _ hp.symm).elim
    · exact (apart l r _ _ hp.symm).elim
    · have ha₀ : ¬(0 < a ∧ a ≤ l.dur + 1) := by omega
      have hb₀ : ¬(0 < b ∧ b ≤ l.dur + 1) := by omega
      have ht' : r.tag (a - (l.dur + 3)) = r.tag (b - (l.dur + 3)) := by
        simpa [tag, dur, ha₀, hb₀, ha', hb'] using ht
      have := hr _ _ _ (by omega) (by omega) hp ht'
      omega

end Tour
open Filter

-- Each fixed time has finitely many possible vertices and visit labels.
lemma infinite_tour :
    ∃ f : ℕ → Vtx, (∀ a, tree.dist (f a) (f (a + 1)) ≤ 1) ∧
      (∀ k a b : ℕ, a ≤ b → b - a ≤ 2 ^ (2 ^ k) →
        tree.dist (f a) (f b) ≤ 2 * (10 * 2 ^ k + 10) + 2) ∧
      ∀ v : Vtx, (f ⁻¹' {v}).encard ≤ (3 : ℕ) := by
  classical
  let F := Ultrafilter.of (atTop : Filter ℕ)
  have hF : (F : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let sampled (a n : ℕ) : Vtx × Fin 3 :=
    ((Tour.excursion n).point root a, (Tour.excursion n).tag a)
  have limit (a : ℕ) : ∃ x : Vtx × Fin 3, ∀ᶠ n in F, sampled a n = x := by
    let S : Set Vtx := {u | u.val.length ≤ a}
    have hs : S.Finite := (List.finite_length_le (Fin 3) a).preimage Subtype.val_injective.injOn
    have hS : (S ×ˢ (Set.univ : Set (Fin 3))).Finite := hs.prod Set.finite_univ
    have h : ∀ᶠ n in F, ∃ x ∈ S ×ˢ (Set.univ : Set (Fin 3)), sampled a n = x :=
      Eventually.of_forall fun n => ⟨sampled a n, ⟨by
        simpa [sampled, root, S] using (Tour.excursion n).point_length root a, Set.mem_univ _⟩, rfl⟩
    obtain ⟨x, _, hx⟩ := (Ultrafilter.eventually_exists_mem_iff (f := F) hS).mp h
    exact ⟨x, hx⟩
  choose L hL using limit
  let f (a : ℕ) := (L a).1
  refine ⟨f, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨n, h₁, h₂⟩ := ((hL a).and (hL (a + 1))).exists
    have e₁ : (Tour.excursion n).point root a = f a := congrArg Prod.fst h₁
    have e₂ : (Tour.excursion n).point root (a + 1) = f (a + 1) := congrArg Prod.fst h₂
    simpa only [e₁, e₂] using (Tour.excursion n).point_step root a
  · intro k a b hab hm
    obtain ⟨n, h₁, h₂⟩ := ((hL a).and (hL b)).exists
    have e₁ : (Tour.excursion n).point root a = f a := congrArg Prod.fst h₁
    have e₂ : (Tour.excursion n).point root b = f b := congrArg Prod.fst h₂
    simpa only [e₁, e₂] using
      (Tour.excursion n).point_span _ _ (Tour.excursion_good k n) root a b hab hm
  · intro v
    let S := f ⁻¹' ({v} : Set Vtx)
    have hfiber (a b : ℕ) (ha : f a = v) (hb : f b = v)
        (ht : (L a).2 = (L b).2) : a = b := by
      have htail : ∀ᶠ n in F, max a b ≤ n :=
        hF (eventually_atTop.2 ⟨max a b, fun _ h => h⟩)
      obtain ⟨n, ⟨h₁, h₂⟩, hn⟩ := (((hL a).and (hL b)).and htail).exists
      have hd : n ≤ (Tour.excursion n).dur :=
        (Nat.lt_two_pow_self (n := n)).le.trans
          ((Nat.lt_two_pow_self (n := 2 ^ n)).le.trans (Tour.excursion_dur n))
      apply (Tour.excursion n).tag_injective root a b
        ((le_max_left ..).trans (hn.trans hd)) ((le_max_right ..).trans (hn.trans hd))
      · exact (congrArg Prod.fst h₁).trans (ha.trans (hb.symm.trans (congrArg Prod.fst h₂).symm))
      · exact (congrArg Prod.snd h₁).trans (ht.trans (congrArg Prod.snd h₂).symm)
    let e : S ↪ (Set.univ : Set (Fin 3)) :=
      ⟨fun a => ⟨(L a.val).2, Set.mem_univ _⟩, fun a b he =>
        Subtype.ext (hfiber a.val b.val a.property b.property (congrArg Subtype.val he))⟩
    simpa using e.encard_le

lemma logarithmic (f : ℕ → Vtx)
    (hf : ∀ k a b : ℕ, a ≤ b → b - a ≤ 2 ^ (2 ^ k) →
        tree.dist (f a) (f b) ≤ 2 * (10 * 2 ^ k + 10) + 2) :
    ∀ a b : ℕ, (tree.dist (f a) (f b) : ℝ) ≤ 100 * (1 + Real.log (1 + |(a : ℝ) - b|)) := by
  have ordered (a b : ℕ) (hab : a ≤ b) :
      (tree.dist (f a) (f b) : ℝ) ≤ 100 * (1 + Real.log (1 + |(a : ℝ) - b|)) := by
    let d := b - a
    have ex : ∃ k : ℕ, d ≤ 2 ^ (2 ^ k) :=
      ⟨d, (Nat.lt_two_pow_self (n := d)).le.trans (Nat.lt_two_pow_self (n := 2 ^ d)).le⟩
    have hd : (d : ℝ) = |(a : ℝ) - b| := by
      rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hab)), Nat.cast_sub hab]
      ring
    rw [← hd]
    have hlog : 0 ≤ Real.log (1 + (d : ℝ)) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
    generalize hk : Nat.find ex = k
    have hc : d ≤ 2 ^ (2 ^ k) := hk ▸ Nat.find_spec ex
    have hdist := hf k a b hab hc
    cases k with
    | zero =>
      have hdist' : (tree.dist (f a) (f b) : ℝ) ≤ 42 := by exact_mod_cast hdist
      linarith
    | succ k =>
      have prev : 2 ^ (2 ^ k) < d := Nat.lt_of_not_ge (Nat.find_min ex (by omega : k < Nat.find ex))
      have hp : (2 : ℝ) ^ (2 ^ k : ℕ) ≤ 1 + (d : ℝ) := by
        have h : ((2 ^ (2 ^ k) : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast prev.le
        push_cast at h
        linarith
      have hl := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ (2 ^ k : ℕ)) hp
      rw [Real.log_pow] at hl
      have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h := Real.le_log_one_add_of_nonneg (x := 1) (by norm_num)
        norm_num at h
        linarith
      have hw := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ((2 ^ k : ℕ) : ℝ))
      have hdist' : (tree.dist (f a) (f b) : ℝ) ≤ 2 * (10 * (2 : ℝ) ^ (k + 1) + 10) + 2 := by
        exact_mod_cast hdist
      rw [pow_succ] at hdist'
      push_cast at hw hl
      linarith
  intro a b
  rcases le_total a b with h | h
  · exact ordered a b h
  · rw [SimpleGraph.dist_comm, abs_sub_comm]
    exact ordered b a h

end SlowTreeWalk

theorem OMA.solution : type_of% @OMA.S_mo_432145.main := by
  obtain ⟨f, hstep, hmod, hvisit⟩ := SlowTreeWalk.infinite_tour
  exact ⟨f, hstep, ⟨100, SlowTreeWalk.logarithmic f hmod⟩, 3, hvisit⟩
