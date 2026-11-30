import OMAStatements.S_mo_178545
import Mathlib

/-!
Proof outline.

* **Least action** (`least_action`, any graph). Let `u ≥ 0` be such that `x - Δu` is stable
  (below the degree everywhere). Then every legal play from `x` has length at most `∑ u`.
  Firing `v` needs `u v ≥ 1`, and the induction continues with `u - e_v`.
* **Greedy** (`greedy`, connected graphs). If `x - Δu = deg - 1` exactly and `u` vanishes
  somewhere, there is a legal play of length exactly `∑ u`. Fire a maximizer of `u` that has a
  smaller neighbour.
* **Path** `P_{k+2}` with `k` chips. Use the potential `U j = C(j,2) - ∑ᵢ xᵢ (j - i)⁺`, shifted
  so that its minimum is `0`. It brings every configuration to `(0,1,…,1,0)`. The bound
  `∑ u ≤ C(k+2,3)` reduces to `(m - k)(m - k - 1) ≥ 0`. All `k` chips on vertex `0`, with
  `u j = C(k+1-j, 2)`, attain the bound.
* **Star.** The centre never fires: take `u = x` off the centre. Then `k` chips on one leaf give
  `k` firings.
* **Critical order.** Every connected spanning subgraph of a path or a star is the whole graph
  (a cut argument, and a leaf argument). So the only spanning tree is the graph itself.
-/

open OMA.S_mo_178545 Finset
open scoped Classical

namespace OMA.P178545

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The graph Laplacian. -/
noncomputable def lap (G : SimpleGraph V) (u : V → ℤ) (v : V) : ℤ :=
  (G.degree v : ℤ) * u v - ∑ w, if G.Adj v w then u w else 0

lemma deg_eq_sum (G : SimpleGraph V) (v : V) {inst : Fintype (G.neighborSet v)} :
    (@SimpleGraph.degree V G v inst : ℤ) = ∑ w, if G.Adj v w then (1 : ℤ) else 0 := by
  have : inst = G.neighborSetFintype v := Subsingleton.elim _ _
  subst this
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, Finset.sum_boole]

lemma lap_eq (G : SimpleGraph V) (u : V → ℤ) (v : V) :
    lap G u v = ∑ w, if G.Adj v w then u v - u w else 0 := by
  rw [lap, deg_eq_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> ring

lemma lap_sub (G : SimpleGraph V) (a b : V → ℤ) (v : V) :
    lap G (fun w => a w - b w) v = lap G a v - lap G b v := by
  simp only [lap_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> ring

lemma fire_eq (G : SimpleGraph V) (x : V → ℤ) (v u : V) :
    fire G x v u = x u - lap G (fun w => if w = v then 1 else 0) u := by
  rw [fire, lap_eq]
  by_cases huv : u = v
  · subst huv
    have : (∑ w, if G.Adj u w then ((if u = u then (1 : ℤ) else 0) - if w = u then 1 else 0)
        else 0) = ∑ w, if G.Adj u w then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h : G.Adj u w
      · have : w ≠ u := (G.ne_of_adj h).symm
        simp [h, this]
      · simp [h]
    rw [this, deg_eq_sum]
    simp
  · have : (∑ w, if G.Adj u w then ((if u = v then (1 : ℤ) else 0) - if w = v then 1 else 0)
        else 0) = - (if G.Adj u v then 1 else 0) := by
      have hw : ∀ w, (if G.Adj u w then ((if u = v then (1 : ℤ) else 0) - if w = v then 1 else 0)
          else 0) = -(if w = v then (if G.Adj u w then (1 : ℤ) else 0) else 0) := by
        intro w; split_ifs <;> simp_all
      simp_rw [hw, Finset.sum_neg_distrib, Finset.sum_ite_eq' Finset.univ v]
      simp
    rw [this]
    simp [huv, G.adj_comm]

/-- Least action principle: a stabilizing potential bounds every legal play. -/
lemma least_action (G : SimpleGraph V) {x : V → ℤ} {l : ℕ} {y : V → ℤ} (h : Plays G x l y) :
    ∀ u : V → ℤ, (∀ v, 0 ≤ u v) → (∀ v, x v - lap G u v < G.degree v) →
      (l : ℤ) ≤ ∑ v, u v := by
  induction h with
  | nil x =>
    intro u hu _
    simpa using Finset.sum_nonneg fun v _ => hu v
  | @cons x y l v legal tail ih =>
    intro u hu hst
    have huv : 1 ≤ u v := by
      by_contra hlt
      have h0 : u v = 0 := by have := hu v; omega
      have h1 := hst v
      rw [lap_eq] at h1
      have hle : ∑ w, (if G.Adj v w then u v - u w else 0) ≤ 0 :=
        Finset.sum_nonpos fun w _ => by
          split_ifs
          · have := hu w; omega
          · rfl
      omega
    set e : V → ℤ := fun w => if w = v then 1 else 0 with he
    have h1 := ih (fun w => u w - e w) (fun w => by
        by_cases hw : w = v
        · simp [he, hw]; omega
        · simp [he, hw, hu w]) (fun w => by
        rw [lap_sub, fire_eq]
        have := hst w
        linarith)
    have hs : ∑ w, (u w - e w) = ∑ w, u w - 1 := by
      rw [Finset.sum_sub_distrib, he, Finset.sum_ite_eq' Finset.univ v]
      simp
    rw [hs] at h1
    push_cast
    linarith

/-- In a connected graph, a walk from a vertex with property `p` to one without it crosses an
edge from `p` to `¬ p`. -/
lemma walk_cross (G : SimpleGraph V) (p : V → Prop) :
    ∀ {a b : V} (w : G.Walk a b), p a → ¬ p b → ∃ c d, G.Adj c d ∧ p c ∧ ¬ p d := by
  intro a b w
  induction w with
  | nil => intro h1 h2; exact absurd h1 h2
  | @cons a c b hadj rest ih =>
    intro ha hb
    by_cases hc : p c
    · exact ih hc hb
    · exact ⟨a, c, hadj, ha, hc⟩

/-- Greedy firing: from a configuration whose potential `u` brings it to the maximal stable
configuration `deg - 1`, there is a legal play of length exactly `∑ u`. -/
lemma greedy (G : SimpleGraph V) (hG : G.Connected) :
    ∀ n : ℕ, ∀ x u : V → ℤ, (∀ v, 0 ≤ u v) → (∃ m, u m = 0) →
      (∀ v, x v - lap G u v = (G.degree v : ℤ) - 1) → ∑ v, u v = n →
      ∃ y, Plays G x n y := by
  intro n
  induction n with
  | zero => intro x u _ _ _ _; exact ⟨x, Plays.nil x⟩
  | succ n ih =>
    intro x u hu ⟨m, hm⟩ hst hsum
    obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ u ⟨m, Finset.mem_univ m⟩
    have hpos : 1 ≤ u a := by
      by_contra hlt
      have : ∑ v, u v ≤ 0 := Finset.sum_nonpos fun v _ => by
        have := ha v (Finset.mem_univ v); omega
      push_cast at hsum
      omega
    obtain ⟨c, d, hcd, hc, hd⟩ := walk_cross G (fun w => u w = u a) (hG.preconnected a m).some
      rfl (by show ¬ u m = u a; omega)
    have hcmax : ∀ w, u w ≤ u c := fun w => hc ▸ ha w (Finset.mem_univ w)
    have legal : (G.degree c : ℤ) ≤ x c := by
      have h1 := hst c
      rw [lap_eq] at h1
      have h2 : 1 ≤ ∑ w, (if G.Adj c w then u c - u w else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d)]
        have h3 : 0 ≤ ∑ w ∈ Finset.univ.erase d, (if G.Adj c w then u c - u w else 0) :=
          Finset.sum_nonneg fun w _ => by
            split_ifs
            · have := hcmax w; omega
            · rfl
        have h4 : (if G.Adj c d then u c - u d else 0) ≥ 1 := by
          rw [if_pos hcd]; have := hcmax d; have hd' : ¬ u d = u a := hd; omega
        omega
      omega
    set e : V → ℤ := fun w => if w = c then 1 else 0 with he
    have hmc : m ≠ c := by
      intro h; subst h; have hc' : u m = u a := hc; omega
    obtain ⟨y, hy⟩ := ih (fire G x c) (fun w => u w - e w)
      (fun w => by
        by_cases hw : w = c
        · simp [he, hw]; omega
        · simp [he, hw, hu w])
      ⟨m, by simp [he, hmc, hm]⟩
      (fun w => by rw [lap_sub, fire_eq]; have := hst w; linarith)
      (by
        rw [Finset.sum_sub_distrib, he, Finset.sum_ite_eq' Finset.univ c]
        push_cast at hsum
        simp [hsum])
    exact ⟨y, Plays.cons c legal hy⟩


/-! ### Spanning trees -/

lemma criticalOrder_eq_one (G : SimpleGraph V) (hG : G.Connected)
    (h : ∀ T : SimpleGraph V, T ≤ G → T.Connected → T = G) : criticalOrder G = 1 := by
  obtain ⟨T, hTle, hT⟩ := hG.exists_isTree_le
  have hGT : G.IsTree := (h T hTle hT.connected) ▸ hT
  rw [criticalOrder, Nat.card_eq_one_iff_exists]
  exact ⟨⟨G, le_rfl, hGT⟩, fun ⟨T', hle, htree⟩ => Subtype.ext (h T' hle htree.connected)⟩

lemma path_cut {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T ≤ SimpleGraph.pathGraph n) (i : ℕ)
    (hi : ∀ a b : Fin n, a.val = i → b.val = i + 1 → ¬ T.Adj a b) :
    ∀ {a b : Fin n} (_ : T.Walk a b), a.val ≤ i → b.val ≤ i := by
  intro a b w
  induction w with
  | nil => exact id
  | @cons a c b hadj rest ih =>
    intro ha
    apply ih
    have := hT hadj
    rw [SimpleGraph.pathGraph_adj] at this
    rcases this with h | h
    · by_contra hc
      exact hi a c (by omega) (by omega) hadj
    · omega

lemma path_unique {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T ≤ SimpleGraph.pathGraph n)
    (hc : T.Connected) : T = SimpleGraph.pathGraph n := by
  apply le_antisymm hT
  intro a b hab
  rw [SimpleGraph.pathGraph_adj] at hab
  by_contra hn
  rcases hab with h | h
  · have := path_cut T hT a.val (fun a' b' ha' hb' hadj => hn (by
        have e1 : a' = a := Fin.ext ha'
        have e2 : b' = b := Fin.ext (by omega)
        rw [← e1, ← e2]; exact hadj)) (hc.preconnected a b).some le_rfl
    omega
  · have := path_cut T hT b.val (fun a' b' ha' hb' hadj => hn (by
        have e1 : a' = b := Fin.ext ha'
        have e2 : b' = a := Fin.ext (by omega)
        rw [← e1, ← e2]; exact hadj.symm)) (hc.preconnected b a).some le_rfl
    omega

lemma exists_adj_of_walk (T : SimpleGraph V) : ∀ {a b : V} (_ : T.Walk a b), a ≠ b →
    ∃ c, T.Adj a c := by
  intro a b w hab
  cases w with
  | nil => exact absurd rfl hab
  | cons h _ => exact ⟨_, h⟩

lemma star_unique {n : ℕ} (T : SimpleGraph (Fin (n + 2))) (hT : T ≤ SimpleGraph.starGraph 0)
    (hc : T.Connected) : T = SimpleGraph.starGraph 0 := by
  have key : ∀ v : Fin (n + 2), v ≠ 0 → T.Adj v 0 := by
    intro v hv
    obtain ⟨c, hcv⟩ := exists_adj_of_walk T (hc.preconnected v 0).some hv
    have := hT hcv
    rw [SimpleGraph.starGraph_adj] at this
    rcases this.2 with h1 | h1
    · exact absurd h1 hv
    · rw [h1] at hcv; exact hcv
  apply le_antisymm hT
  intro a b hab
  rw [SimpleGraph.starGraph_adj] at hab
  obtain ⟨hne, h | h⟩ := hab
  · subst h; exact (key b (Ne.symm hne)).symm
  · subst h; exact key a hne

/-! ### Path and star Laplacians -/

lemma path_nbr_sum {n : ℕ} (v : Fin n) (g : ℕ → ℤ) :
    (∑ w : Fin n, if (SimpleGraph.pathGraph n).Adj v w then g w.val else 0) =
      (if 0 < v.val then g (v.val - 1) else 0) +
        (if v.val + 1 < n then g (v.val + 1) else 0) := by
  have h1 : ∀ w : Fin n, (if (SimpleGraph.pathGraph n).Adj v w then g w.val else 0) =
      (if w.val = v.val - 1 ∧ 0 < v.val then g w.val else 0) +
        (if w.val = v.val + 1 then g w.val else 0) := by
    intro w
    rw [SimpleGraph.pathGraph_adj]
    by_cases ha : v.val + 1 = w.val
    · rw [if_pos (Or.inl ha), if_neg (by omega), if_pos (by omega)]; ring
    · by_cases hb : w.val + 1 = v.val
      · rw [if_pos (Or.inr hb), if_pos (by omega), if_neg (by omega)]; ring
      · rw [if_neg (by tauto), if_neg (by omega), if_neg (by omega)]; ring
  rw [Finset.sum_congr rfl fun w _ => h1 w, Finset.sum_add_distrib]
  congr 1
  · rw [Fin.sum_univ_eq_sum_range (fun i => if i = v.val - 1 ∧ 0 < v.val then g i else 0)]
    by_cases hv : 0 < v.val
    · simp only [hv, and_true, if_true]
      rw [Finset.sum_ite_eq' (Finset.range n)]
      simp only [Finset.mem_range]
      rw [if_pos (by omega)]
    · simp [hv]
  · rw [Fin.sum_univ_eq_sum_range (fun i => if i = v.val + 1 then g i else 0),
      Finset.sum_ite_eq' (Finset.range n)]
    simp

lemma path_deg {n : ℕ} (v : Fin n) :
    ((SimpleGraph.pathGraph n).degree v : ℤ) =
      (if 0 < v.val then 1 else 0) + (if v.val + 1 < n then 1 else 0) := by
  have h := path_nbr_sum v (fun _ => (1 : ℤ))
  rw [deg_eq_sum, h]

lemma path_lap {n : ℕ} (v : Fin n) (g : ℕ → ℤ) :
    lap (SimpleGraph.pathGraph n) (fun w => g w.val) v =
      (if 0 < v.val then g v.val - g (v.val - 1) else 0) +
        (if v.val + 1 < n then g v.val - g (v.val + 1) else 0) := by
  rw [lap, path_deg, path_nbr_sum v g]
  split_ifs <;> ring

lemma star_adj_center {n : ℕ} (w : Fin (n + 2)) :
    (SimpleGraph.starGraph (0 : Fin (n + 2))).Adj 0 w ↔ w ≠ 0 := by
  rw [SimpleGraph.starGraph_adj]; tauto

lemma star_adj_leaf {n : ℕ} {v : Fin (n + 2)} (hv : v ≠ 0) (w : Fin (n + 2)) :
    (SimpleGraph.starGraph (0 : Fin (n + 2))).Adj v w ↔ w = 0 := by
  rw [SimpleGraph.starGraph_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact absurd h hv
    · exact h
  · rintro rfl; exact ⟨hv, Or.inr rfl⟩

lemma star_deg_leaf {n : ℕ} {v : Fin (n + 2)} (hv : v ≠ 0)
    {inst : Fintype ((SimpleGraph.starGraph (0 : Fin (n + 2))).neighborSet v)} :
    (@SimpleGraph.degree _ (SimpleGraph.starGraph (0 : Fin (n + 2))) v inst : ℤ) = 1 := by
  rw [deg_eq_sum]
  simp only [star_adj_leaf hv]
  rw [Finset.sum_ite_eq' Finset.univ (0 : Fin (n + 2))]
  simp

lemma star_deg_center {n : ℕ}
    {inst : Fintype ((SimpleGraph.starGraph (0 : Fin (n + 2))).neighborSet 0)} :
    (@SimpleGraph.degree _ (SimpleGraph.starGraph (0 : Fin (n + 2))) 0 inst : ℤ) = n + 1 := by
  rw [deg_eq_sum]
  simp only [star_adj_center]
  have : ∀ w : Fin (n + 2), (if w ≠ 0 then (1 : ℤ) else 0) = 1 - if w = 0 then 1 else 0 := by
    intro w; by_cases h : w = 0 <;> simp [h]
  rw [Finset.sum_congr rfl fun w _ => this w, Finset.sum_sub_distrib,
    Finset.sum_ite_eq' Finset.univ (0 : Fin (n + 2))]
  simp; ring

lemma star_lap_leaf {n : ℕ} (u : Fin (n + 2) → ℤ) {v : Fin (n + 2)} (hv : v ≠ 0) :
    lap (SimpleGraph.starGraph (0 : Fin (n + 2))) u v = u v - u 0 := by
  rw [lap_eq]
  simp only [star_adj_leaf hv]
  rw [Finset.sum_ite_eq' Finset.univ (0 : Fin (n + 2))]
  simp

lemma star_lap_center {n : ℕ} (u : Fin (n + 2) → ℤ) (hu : u 0 = 0) :
    lap (SimpleGraph.starGraph (0 : Fin (n + 2))) u 0 = -∑ w, u w := by
  rw [lap_eq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [star_adj_center]
  by_cases h : w = 0
  · subst h; simp [hu]
  · simp [h, hu]


/-! ### Arithmetic helpers -/

lemma choose_two_succ (t : ℕ) : (((t + 1).choose 2 : ℕ) : ℤ) = t + ((t.choose 2 : ℕ) : ℤ) := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; ring

lemma two_choose (j : ℕ) : 2 * ((j.choose 2 : ℕ) : ℤ) = (j : ℤ) * ((j : ℤ) - 1) := by
  induction j with
  | zero => simp
  | succ n ih => rw [choose_two_succ]; push_cast; linear_combination ih

lemma sum_range_choose_two (n : ℕ) : ∑ j ∈ Finset.range n, j.choose 2 = n.choose 3 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ n 2, add_comm]

lemma two_sum_range_id (n : ℕ) : 2 * ∑ j ∈ Finset.range n, (j : ℤ) = n * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

/-- Positive part on the integers. -/
def pos (t : ℤ) : ℤ := if 0 ≤ t then t else 0

lemma pos_nonneg (t : ℤ) : 0 ≤ pos t := by unfold pos; split_ifs <;> omega
lemma le_pos (t : ℤ) : t ≤ pos t := by unfold pos; split_ifs <;> omega

/-! ### The potential on the path -/

/-- Prefix sums. -/
def Spre {n : ℕ} (x : Fin n → ℤ) (j : ℕ) : ℤ := ∑ i, x i * if i.val ≤ j then 1 else 0

/-- The potential `U j = C(j,2) - ∑ x_i (j - i)⁺`. -/
def Upot {n : ℕ} (x : Fin n → ℤ) (j : ℕ) : ℤ :=
  ((j.choose 2 : ℕ) : ℤ) - ∑ i, x i * pos ((j : ℤ) - i.val)

lemma Upot_succ {n : ℕ} (x : Fin n → ℤ) (j : ℕ) :
    Upot x (j + 1) - Upot x j = j - Spre x j := by
  unfold Upot Spre
  rw [choose_two_succ]
  have : ∀ i : Fin n, x i * pos (((j + 1 : ℕ) : ℤ) - i.val) - x i * pos ((j : ℤ) - i.val) =
      x i * if i.val ≤ j then 1 else 0 := by
    intro i
    rw [← mul_sub]
    congr 1
    unfold pos
    push_cast
    split_ifs <;> omega
  have h2 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => this i
  rw [Finset.sum_sub_distrib] at h2
  linarith

lemma Spre_diff {n : ℕ} (x : Fin n → ℤ) (v : Fin n) (hv : 0 < v.val) :
    Spre x v.val - Spre x (v.val - 1) = x v := by
  unfold Spre
  rw [← Finset.sum_sub_distrib]
  have : ∀ i : Fin n, x i * (if i.val ≤ v.val then 1 else 0) -
      x i * (if i.val ≤ v.val - 1 then 1 else 0) = if i = v then x i else 0 := by
    intro i
    by_cases h : i = v
    · subst h; rw [if_pos le_rfl, if_neg (by omega), if_pos rfl]; ring
    · have : i.val ≠ v.val := fun e => h (Fin.ext e)
      rw [if_neg h]
      split_ifs <;> (try omega) <;> ring
  rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_ite_eq' Finset.univ v]
  simp

lemma Spre_zero {n : ℕ} (x : Fin (n + 1) → ℤ) : Spre x 0 = x 0 := by
  unfold Spre
  have : ∀ i : Fin (n + 1), x i * (if i.val ≤ 0 then 1 else 0) = if i = 0 then x i else 0 := by
    intro i
    by_cases h : i = 0
    · subst h; simp
    · have : i.val ≠ 0 := fun e => h (Fin.ext e)
      rw [if_neg (by omega), if_neg h]; ring
  rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_ite_eq' Finset.univ (0 : Fin (n + 1))]
  simp

lemma Spre_last (k : ℕ) (x : Fin (k + 2) → ℤ) :
    Spre x k = (∑ i, x i) - x (Fin.last (k + 1)) := by
  unfold Spre
  have : ∀ i : Fin (k + 2), x i * (if i.val ≤ k then 1 else 0) =
      x i - if i = Fin.last (k + 1) then x i else 0 := by
    intro i
    by_cases h : i = Fin.last (k + 1)
    · subst h; simp
    · have : i.val ≠ k + 1 := fun e => h (Fin.ext e)
      have : i.val < k + 2 := i.isLt
      rw [if_pos (by omega), if_neg h]; ring
  rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_sub_distrib,
    Finset.sum_ite_eq' Finset.univ (Fin.last (k + 1))]
  simp

/-- The potential brings any `k`-chip configuration on the path to `deg - 1`. -/
lemma path_potential (k : ℕ) (x : Fin (k + 2) → ℤ) (hsum : ∑ i, x i = k) (c : ℤ)
    (v : Fin (k + 2)) :
    x v - lap (SimpleGraph.pathGraph (k + 2)) (fun w => Upot x w.val - c) v =
      ((SimpleGraph.pathGraph (k + 2)).degree v : ℤ) - 1 := by
  rw [path_lap v (fun j => Upot x j - c), path_deg]
  have hlt := v.isLt
  rcases Nat.eq_zero_or_pos v.val with h0 | hpos
  · have hv : v = 0 := Fin.ext h0
    subst hv
    have h1 := Upot_succ x 0
    have h2 := Spre_zero x
    rw [if_neg (by simp), if_pos (by simp), if_neg (by simp), if_pos (by simp)]
    simp only [Fin.val_zero, zero_add, Nat.cast_zero] at h1 ⊢
    linarith
  · by_cases hl : v.val + 1 < k + 2
    · rw [if_pos hpos, if_pos hl, if_pos hpos, if_pos hl]
      have h1 := Upot_succ x (v.val - 1)
      rw [Nat.sub_add_cancel hpos] at h1
      have h2 := Upot_succ x v.val
      have h3 := Spre_diff x v hpos
      push_cast [Nat.cast_sub hpos] at h1
      linarith
    · rw [if_pos hpos, if_neg hl, if_pos hpos, if_neg hl]
      have hv : v = Fin.last (k + 1) := Fin.ext (by simp; omega)
      have hvk : v.val - 1 = k := by omega
      have h1 := Upot_succ x (v.val - 1)
      rw [Nat.sub_add_cancel hpos, hvk] at h1
      have h2 := Spre_last k x
      rw [hsum, ← hv] at h2
      rw [hvk]
      linarith

lemma path_potential_sum (k : ℕ) (x : Fin (k + 2) → ℤ) (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = k) (m : ℕ) :
    ∑ w : Fin (k + 2), (Upot x w.val - Upot x m) ≤ (((k + 2).choose 3 : ℕ) : ℤ) := by
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = if ((k : ℤ) + 2) * ((k : ℤ) + 1) ≤ 2 * ((k : ℤ) + 2) * m then
      ((k : ℤ) + 2) * ((k : ℤ) + 1) - 2 * ((k : ℤ) + 2) * m else 0 := ⟨_, rfl⟩
  have hsw : 2 * ∑ w : Fin (k + 2), (w.val : ℤ) = ((k : ℤ) + 2) * ((k : ℤ) + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (j : ℤ)) (k + 2), two_sum_range_id]
    push_cast; ring
  have hW : ∀ i : Fin (k + 2), c ≤ 2 * ((∑ w : Fin (k + 2), pos ((w.val : ℤ) - i.val)) -
      ((k : ℤ) + 2) * pos ((m : ℤ) - i.val)) := by
    intro i
    by_cases him : i.val ≤ m
    · have hp : pos ((m : ℤ) - i.val) = m - i.val := by unfold pos; rw [if_pos (by omega)]
      have hge : ∑ w : Fin (k + 2), ((w.val : ℤ) - i.val) ≤
          ∑ w : Fin (k + 2), pos ((w.val : ℤ) - i.val) :=
        Finset.sum_le_sum fun w _ => le_pos _
      rw [Finset.sum_sub_distrib] at hge
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hge
      push_cast at hge
      rw [hp]
      have : c ≤ ((k : ℤ) + 2) * ((k : ℤ) + 1) - 2 * ((k : ℤ) + 2) * m := by
        rw [hc]; split_ifs <;> omega
      nlinarith
    · have hp : pos ((m : ℤ) - i.val) = 0 := by unfold pos; rw [if_neg (by omega)]
      have hge : 0 ≤ ∑ w : Fin (k + 2), pos ((w.val : ℤ) - i.val) :=
        Finset.sum_nonneg fun w _ => pos_nonneg _
      rw [hp]
      have : c ≤ 0 := by rw [hc]; split_ifs <;> omega
      linarith
  have e1 : ∑ i, x i * ((∑ w : Fin (k + 2), pos ((w.val : ℤ) - i.val)) -
        ((k : ℤ) + 2) * pos ((m : ℤ) - i.val))
      = (∑ w : Fin (k + 2), ∑ i, x i * pos ((w.val : ℤ) - i.val)) -
        ((k : ℤ) + 2) * ∑ i, x i * pos ((m : ℤ) - i.val) := by
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_sub, Finset.mul_sum]
    ring
  have hexp : ∑ w : Fin (k + 2), (Upot x w.val - Upot x m) =
      (∑ w : Fin (k + 2), ((w.val.choose 2 : ℕ) : ℤ)) - ((k : ℤ) + 2) * ((m.choose 2 : ℕ) : ℤ) -
        ∑ i, x i * ((∑ w : Fin (k + 2), pos ((w.val : ℤ) - i.val)) -
          ((k : ℤ) + 2) * pos ((m : ℤ) - i.val)) := by
    rw [e1]
    unfold Upot
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  have hch : ∑ w : Fin (k + 2), ((w.val.choose 2 : ℕ) : ℤ) = (((k + 2).choose 3 : ℕ) : ℤ) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => ((j.choose 2 : ℕ) : ℤ)) (k + 2), ← Nat.cast_sum,
      sum_range_choose_two]
  have hxW : c * k ≤ 2 * ∑ i, x i * ((∑ w : Fin (k + 2), pos ((w.val : ℤ) - i.val)) -
      ((k : ℤ) + 2) * pos ((m : ℤ) - i.val)) := by
    have hck : c * (k : ℤ) = ∑ i, c * x i := by rw [← Finset.mul_sum, hsum]
    rw [hck, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := hW i
    have := hx i
    nlinarith
  have hm2 := two_choose m
  have h5 : ((k : ℤ) + 2) * (2 * ((m.choose 2 : ℕ) : ℤ)) = ((k : ℤ) + 2) * (m * ((m : ℤ) - 1)) := by
    rw [hm2]
  have key : 0 ≤ ((k : ℤ) + 2) * (m * ((m : ℤ) - 1)) + c * k := by
    rw [hc]
    split_ifs with h
    · have : 0 ≤ ((m : ℤ) - k) * ((m : ℤ) - k - 1) := by
        rcases le_or_gt m k with h1 | h1
        · have : ((m : ℤ) - k) ≤ 0 := by omega
          nlinarith
        · have : (1 : ℤ) ≤ (m : ℤ) - k := by omega
          nlinarith
      nlinarith
    · have : 0 ≤ (m : ℤ) * ((m : ℤ) - 1) := by
        rcases Nat.eq_zero_or_pos m with h1 | h1
        · simp [h1]
        · have : (1 : ℤ) ≤ m := by exact_mod_cast h1
          nlinarith
      have : (0 : ℤ) ≤ (k : ℤ) + 2 := by positivity
      nlinarith
  rw [hexp, hch]
  linarith

/-! ### Path bounds -/

lemma path_upper (k : ℕ) :
    ∀ l ∈ lengths (SimpleGraph.pathGraph (k + 2)) k, l ≤ (k + 2).choose 3 := by
  rintro l ⟨x, y, hx, hsum, hplay⟩
  obtain ⟨m, -, hm⟩ := Finset.exists_min_image Finset.univ
    (fun w : Fin (k + 2) => Upot x w.val) Finset.univ_nonempty
  have h := least_action _ hplay (fun w => Upot x w.val - Upot x m.val)
    (fun w => by have := hm w (Finset.mem_univ w); show 0 ≤ Upot x w.val - Upot x m.val; linarith)
    (fun v => by rw [path_potential k x hsum]; linarith)
  have h2 := path_potential_sum k x hx hsum m.val
  exact_mod_cast h.trans h2

lemma path_lower (k : ℕ) : (k + 2).choose 3 ∈ lengths (SimpleGraph.pathGraph (k + 2)) k := by
  set x0 : Fin (k + 2) → ℤ := fun w => if w = 0 then (k : ℤ) else 0 with hx0
  set g : ℕ → ℤ := fun j => (((k + 1 - j).choose 2 : ℕ) : ℤ) with hg
  have hsum : ∑ w, x0 w = k := by
    rw [hx0, Finset.sum_ite_eq' Finset.univ (0 : Fin (k + 2))]; simp
  have hst : ∀ v : Fin (k + 2),
      x0 v - lap (SimpleGraph.pathGraph (k + 2)) (fun w => g w.val) v =
        ((SimpleGraph.pathGraph (k + 2)).degree v : ℤ) - 1 := by
    intro v
    rw [path_lap v g, path_deg]
    have hlt := v.isLt
    rcases Nat.eq_zero_or_pos v.val with h0 | hpos
    · have hv : v = 0 := Fin.ext h0
      subst hv
      rw [if_neg (by simp), if_pos (by simp), if_neg (by simp), if_pos (by simp)]
      simp only [hx0, hg, if_true, Fin.val_zero, zero_add, Nat.sub_zero]
      rw [show k + 1 - 1 = k by omega, choose_two_succ]
      ring
    · have hv0 : v ≠ 0 := fun e => by rw [e] at hpos; simp at hpos
      by_cases hl : v.val + 1 < k + 2
      · rw [if_pos hpos, if_pos hl, if_pos hpos, if_pos hl]
        obtain ⟨t, ht⟩ : ∃ t, k + 1 - v.val = t + 1 := ⟨k - v.val, by omega⟩
        have e1 : k + 1 - (v.val - 1) = (t + 1) + 1 := by omega
        have e2 : k + 1 - (v.val + 1) = t := by omega
        simp only [hx0, hg, if_neg hv0, ht, e1, e2]
        rw [choose_two_succ (t + 1), choose_two_succ t]
        push_cast; ring
      · rw [if_pos hpos, if_neg hl, if_pos hpos, if_neg hl]
        have e1 : k + 1 - v.val = 0 := by omega
        have e2 : k + 1 - (v.val - 1) = 1 := by omega
        simp only [hx0, hg, if_neg hv0, e1, e2]
        simp
  have hsumu : ∑ w : Fin (k + 2), g w.val = (((k + 2).choose 3 : ℕ) : ℤ) := by
    rw [Fin.sum_univ_eq_sum_range g (k + 2), hg]
    have := Finset.sum_range_reflect (fun j => ((j.choose 2 : ℕ) : ℤ)) (k + 2)
    simp only [show k + 2 - 1 = k + 1 by omega] at this
    rw [this, ← Nat.cast_sum, sum_range_choose_two]
  obtain ⟨y, hy⟩ := greedy _ (SimpleGraph.pathGraph_connected (k + 1)) ((k + 2).choose 3) x0
    (fun w => g w.val) (fun w => by simp [hg]) ⟨Fin.last (k + 1), by simp [hg]⟩ hst hsumu
  exact ⟨x0, y, fun i => by simp only [hx0]; split_ifs <;> omega, hsum, hy⟩

/-! ### Star bounds -/

lemma star_upper (k : ℕ) :
    ∀ l ∈ lengths (SimpleGraph.starGraph (0 : Fin (k + 2))) k, l ≤ k := by
  rintro l ⟨x, y, hx, hsum, hplay⟩
  set u : Fin (k + 2) → ℤ := fun w => if w = 0 then 0 else x w with hu
  have hu0 : u 0 = 0 := by simp [hu]
  have hsu : ∑ w, u w = k - x 0 := by
    have : ∀ w, u w = x w - if w = 0 then x w else 0 := by
      intro w; by_cases h : w = 0 <;> simp [hu, h]
    rw [Finset.sum_congr rfl fun w _ => this w, Finset.sum_sub_distrib,
      Finset.sum_ite_eq' Finset.univ (0 : Fin (k + 2)), hsum]
    simp
  have h := least_action _ hplay u (fun w => by by_cases h : w = 0 <;> simp [hu, h, hx w])
    (fun v => by
      by_cases hv : v = 0
      · subst hv
        rw [star_lap_center u hu0, hsu, star_deg_center]
        linarith
      · rw [star_lap_leaf u hv, star_deg_leaf hv, hu0]
        simp [hu, hv])
  have := hx 0
  have : (l : ℤ) ≤ k := by linarith
  exact_mod_cast this

lemma star_lower (k : ℕ) : k ∈ lengths (SimpleGraph.starGraph (0 : Fin (k + 2))) k := by
  set one : Fin (k + 2) := ⟨1, by omega⟩ with hone
  have h10 : (0 : Fin (k + 2)) ≠ one := by
    intro h; have := congrArg Fin.val h; simp [hone] at this
  set x1 : Fin (k + 2) → ℤ := fun w => if w = one then (k : ℤ) else 0 with hx1
  have hx10 : x1 0 = 0 := by simp [hx1, h10]
  have hsum : ∑ w, x1 w = k := by rw [hx1, Finset.sum_ite_eq' Finset.univ one]; simp
  obtain ⟨y, hy⟩ := greedy _ (SimpleGraph.connected_starGraph 0) k x1 x1
    (fun w => by simp only [hx1]; split_ifs <;> omega) ⟨0, hx10⟩ (fun v => by
      by_cases hv : v = 0
      · subst hv
        rw [star_lap_center x1 hx10, hsum, star_deg_center, hx10]
        ring
      · rw [star_lap_leaf x1 hv, star_deg_leaf hv, hx10]
        ring) hsum
  exact ⟨x1, y, fun i => by simp only [hx1]; split_ifs <;> omega, hsum, hy⟩

end OMA.P178545

open OMA.P178545 in
theorem OMA.solution : type_of% @OMA.S_mo_178545.main := by
  intro k
  dsimp only
  exact ⟨criticalOrder_eq_one _ (SimpleGraph.pathGraph_connected (k + 1))
      (fun T h hc => path_unique T h hc),
    criticalOrder_eq_one _ (SimpleGraph.connected_starGraph 0) (fun T h hc => star_unique T h hc),
    ⟨path_lower k, path_upper k⟩, ⟨star_lower k, star_upper k⟩⟩
