import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1
import Mathlib

/-!
# Cubic-vs-mixed split, triangle-collar detour theorem, and elimination of orders 9 and 10 (Erdős #64)

Step `H2` of `Erdos64.erdos_64.R2.H2.R1` concerns connected critical `C4`-free `C8`-free graphs
`G` on `Fin n` (`9 ≤ n`, `3 ≤ G.minDegree`) containing at least one triangle and satisfying the
strict cubic-excess inequality `2 * n < 3 * |V_3|`, independence of `V_{≥ 4}`, and the isolated
cubic-edge degree-`4` apex theorem.

This reduction proves four unconditional extremal theorems in Lean 4 and splits the branch into
the pure cubic triangle regime (`H1`) and the mixed-degree strict cubic-excess regime (`H2`):

1. **Universal cubic triangle-collar and `3`/`4`-path detour theorem (`cubic_triangle_collar`)**:
   in any cubic `C4`-free `C8`-free graph, every triangle `t : Fin 3 ↪ Fin n` admits a canonical
   independent `3`-spoke collar `w : Fin 3 ↪ Fin n` disjoint from `t`, and the exterior
   `U = V \ (range t ∪ range w)` admits neither a `3`-vertex path nor a `4`-vertex path between
   distinct spokes `w i ≠ w j` (routing through `3` or `2` vertices of `t` creates an explicit
   `8`-cycle).
2. **Complete elimination of `10`-vertex cubic `C4`-free triangle graphs
   (`cubic_ten_triangle_has_c8`)**: at `n = 10`, `|U| = 4` receives `6` spoke edges so `G[U]` has
   `3` edges (`K_3 ⊔ K_1`, `P_4`, or `K_{1,3}`); every case forces a `3`- or `4`-vertex path in `U`
   between distinct spokes, yielding an `8`-cycle. With handshaking (`Even n`), this upgrades
   `9 ≤ n` to `12 ≤ n` in `H1`.
3. **`C4`-free high-degree `2`-ball bound (`two_mul_deg_add_one_le`)**: for every vertex `v` with
   `4 ≤ G.degree v`, each `u ∈ N(v)` is cubic (`hedge`), has at most `1` neighbor inside `N(v)`
   (`¬ C4`), and therefore sends at least `1` private neighbor outside `insert v N(v)` (`¬ C4`),
   proving `2 * G.degree v + 1 ≤ n` (together with `3 * |V_{≥ 4}| < n`).
4. **Complete elimination of order `n = 9` in the mixed-degree branch (`mixed_nine_impossible`)**:
   at `n = 9`, `2 * deg(v) + 1 ≤ 9` forces `deg(v) = 4` on `V_{≥ 4}`, `3 * |V_{≥ 4}| < 9` and
   handshaking parity `27 + |V_{≥ 4}| ≡ 0 (mod 2)` force `|V_{≥ 4}| = 1` (`V_{≥ 4} = {v_0}`), and
   bijecting private second-sphere neighbors from `N(v_0)` onto the `4`-vertex complement `S`
   forces `G[S]` to be `2`-regular on `4` vertices (`C4`), contradiction. Thus `10 ≤ n` in `H2`.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H2_R1

open SimpleGraph Finset Function

section DecidableHelpers

private lemma fin3_third : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide

private lemma fin3_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

private lemma fin4_cases : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide

private lemma fin4_two_regular_has_c4 :
    ∀ (e01 e02 e03 e12 e13 e23 : Bool),
      let adj : Fin 4 → Fin 4 → Bool := fun i j =>
        cond ((Nat.beq i.val 0 && Nat.beq j.val 1) || (Nat.beq i.val 1 && Nat.beq j.val 0)) e01
        (cond ((Nat.beq i.val 0 && Nat.beq j.val 2) || (Nat.beq i.val 2 && Nat.beq j.val 0)) e02
        (cond ((Nat.beq i.val 0 && Nat.beq j.val 3) || (Nat.beq i.val 3 && Nat.beq j.val 0)) e03
        (cond ((Nat.beq i.val 1 && Nat.beq j.val 2) || (Nat.beq i.val 2 && Nat.beq j.val 1)) e12
        (cond ((Nat.beq i.val 1 && Nat.beq j.val 3) || (Nat.beq i.val 3 && Nat.beq j.val 1)) e13
        (cond ((Nat.beq i.val 2 && Nat.beq j.val 3) || (Nat.beq i.val 3 && Nat.beq j.val 2)) e23
          false)))))
      (∀ i : Fin 4, (univ.filter (fun j : Fin 4 => adj i j = true)).card = 2) →
      ∃ i0 i1 i2 i3 : Fin 4, i0 ≠ i2 ∧ i1 ≠ i3 ∧
        adj i0 i1 = true ∧ adj i1 i2 = true ∧ adj i2 i3 = true ∧ adj i3 i0 = true := by
  decide

private lemma fin4_three_edges_cases :
    ∀ (e01 e02 e03 e12 e13 e23 : Bool),
      let adj : Fin 4 → Fin 4 → Bool := fun i j =>
        cond ((Nat.beq i.val 0 && Nat.beq j.val 1) || (Nat.beq i.val 1 && Nat.beq j.val 0)) e01
        (cond ((Nat.beq i.val 0 && Nat.beq j.val 2) || (Nat.beq i.val 2 && Nat.beq j.val 0)) e02
        (cond ((Nat.beq i.val 0 && Nat.beq j.val 3) || (Nat.beq i.val 3 && Nat.beq j.val 0)) e03
        (cond ((Nat.beq i.val 1 && Nat.beq j.val 2) || (Nat.beq i.val 2 && Nat.beq j.val 1)) e12
        (cond ((Nat.beq i.val 1 && Nat.beq j.val 3) || (Nat.beq i.val 3 && Nat.beq j.val 1)) e13
        (cond ((Nat.beq i.val 2 && Nat.beq j.val 3) || (Nat.beq i.val 3 && Nat.beq j.val 2)) e23
          false)))))
      (∑ i : Fin 4, (univ.filter (fun j : Fin 4 => adj i j = true)).card = 6) →
      (∃ x1 x2 x3 : Fin 4, x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 ∧
        adj x1 x2 = true ∧ adj x2 x3 = true ∧ adj x3 x1 = true ∧
        (univ.filter (fun j => adj x1 j = true)).card = 2 ∧
        (univ.filter (fun j => adj x2 j = true)).card = 2 ∧
        (univ.filter (fun j => adj x3 j = true)).card = 2) ∨
      (∃ x1 x2 x3 x4 : Fin 4,
        ([x1, x2, x3, x4] : List (Fin 4)).Nodup ∧
        adj x1 x2 = true ∧ adj x2 x3 = true ∧ adj x3 x4 = true ∧
        (univ.filter (fun j => adj x1 j = true)).card = 1 ∧
        (univ.filter (fun j => adj x4 j = true)).card = 1) ∨
      (∃ x1 c x2 : Fin 4, x1 ≠ c ∧ c ≠ x2 ∧ x1 ≠ x2 ∧
        adj x1 c = true ∧ adj c x2 = true ∧
        (univ.filter (fun j => adj x1 j = true)).card = 1 ∧
        (univ.filter (fun j => adj x2 j = true)).card = 1) := by
  decide

end DecidableHelpers

open scoped Classical

/-- Pure cubic triangle branch: connected `3`-regular `C4`-free `C8`-free graphs of even order
`n ≥ 12` containing a triangle, with the universal `3`-spoke independent triangle-collar invariant
and no cycle with private triangular detours on every edge. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    Even n →
    12 ≤ n →
    (∀ v, G.degree v = 3) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 8 ⊑ G →
    (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    (∀ t : Fin 3 ↪ Fin n, (∀ i j, i ≠ j → G.Adj (t i) (t j)) →
      ∃ w : Fin 3 ↪ Fin n,
        (∀ i j, t i ≠ w j) ∧
        (∀ i, G.Adj (t i) (w i)) ∧
        (∀ i j, ¬ G.Adj (w i) (w j))) →
    (∀ (m : ℕ) [NeZero m], 3 ≤ m → ∀ e : Fin (2 * m) ↪ Fin n,
      (∀ i, G.Adj (e i) (e (i + 1))) →
      ¬ (∀ i : Fin m, G.Adj (e ⟨2 * i.val, by omega⟩)
        (e ⟨2 * (i + 1).val, by have := (i + 1).isLt; omega⟩))) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Mixed-degree strict cubic-excess triangle branch: connected `C4`-free `C8`-free graphs of order
`n ≥ 10` containing a triangle and at least one vertex of degree `≥ 4`, with
`3 * |V_{≥ 4}| < n`, `2 * deg(v) + 1 ≤ n` for all `v ∈ V_{≥ 4}`, and the isolated cubic-edge
degree-`4` apex theorem. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    10 ≤ n →
    3 ≤ G.minDegree →
    (∃ v, 4 ≤ G.degree v) →
    2 * n < 3 * (univ.filter (fun x => G.degree x = 3)).card →
    3 * (univ.filter (fun x => 4 ≤ G.degree x)).card < n →
    (∀ v, 4 ≤ G.degree v → 2 * G.degree v + 1 ≤ n) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
    (∀ a b, G.Adj a b → G.degree a = 3 → G.degree b = 3 →
      (∀ z, G.Adj a z → z ≠ b → G.degree z ≠ 3) →
      (∀ z, G.Adj b z → z ≠ a → G.degree z ≠ 3) →
      ∃ v, G.degree v = 4 ∧ G.Adj v a ∧ G.Adj v b) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 8 ⊑ G →
    (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    (∀ C : Finset (Fin n), C.Nonempty → (∃ x, x ∉ C) →
      (∀ ⦃a b⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
      ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ ((G.neighborFinset v) ∩ C).card) →
    (∀ (m : ℕ) [NeZero m], 3 ≤ m → ∀ e : Fin (2 * m) ↪ Fin n,
      (∀ i, G.Adj (e i) (e (i + 1))) →
      ¬ (∀ i : Fin m, G.Adj (e ⟨2 * i.val, by omega⟩)
        (e ⟨2 * (i + 1).val, by have := (i + 1).isLt; omega⟩))) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

section StructuralProofs

/- ### Cycle and common-neighbor primitives -/

private lemma nodup_four {X : Type*} {v0 v1 v2 v3 : X}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3)
    (h23 : v2 ≠ v3) :
    ([v0, v1, v2, v3] : List X).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23⟩

private lemma nodup_eight {X : Type*} {v0 v1 v2 v3 v4 v5 v6 v7 : X}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4)
    (h05 : v0 ≠ v5) (h06 : v0 ≠ v6) (h07 : v0 ≠ v7)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h15 : v1 ≠ v5)
    (h16 : v1 ≠ v6) (h17 : v1 ≠ v7)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h25 : v2 ≠ v5) (h26 : v2 ≠ v6) (h27 : v2 ≠ v7)
    (h34 : v3 ≠ v4) (h35 : v3 ≠ v5) (h36 : v3 ≠ v6) (h37 : v3 ≠ v7)
    (h45 : v4 ≠ v5) (h46 : v4 ≠ v6) (h47 : v4 ≠ v7)
    (h56 : v5 ≠ v6) (h57 : v5 ≠ v7)
    (h67 : v6 ≠ v7) :
    ([v0, v1, v2, v3, v4, v5, v6, v7] : List X).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨h01, h02, h03, h04, h05, h06, h07⟩,
    ⟨h12, h13, h14, h15, h16, h17⟩,
    ⟨h23, h24, h25, h26, h27⟩,
    ⟨h34, h35, h36, h37⟩,
    ⟨h45, h46, h47⟩,
    ⟨h56, h57⟩,
    h67⟩

private lemma copy_of_periodic {X : Type*} (K : SimpleGraph X) (N : ℕ) (_hN : 3 ≤ N) (d : ℕ → X)
    (hper : ∀ m, d (m + N) = d m) (hadj : ∀ m, K.Adj (d m) (d (m + 1)))
    (hinj : ∀ a b, a < N → b < N → d a = d b → a = b) : cycleGraph N ⊑ K := by
  have step : ∀ t t' : Fin N, (t' - t).val = 1 → K.Adj (d t.val) (d t'.val) := by
    intro t t' h
    rw [Fin.val_sub] at h
    have ht := t.isLt
    have ht' := t'.isLt
    by_cases hs : N - t.val + t'.val < N
    · rw [Nat.mod_eq_of_lt hs] at h
      have h0 : t'.val = 0 := by omega
      have h1 : t.val + 1 = N := by omega
      have e : d t'.val = d (t.val + 1) := by rw [h0, h1, ← hper 0, Nat.zero_add]
      rw [e]
      exact hadj _
    · have hs2 : N - t.val + t'.val - N < N := by omega
      rw [Nat.mod_eq_sub_mod (show N - t.val + t'.val ≥ N by omega), Nat.mod_eq_of_lt hs2] at h
      have h1 : t'.val = t.val + 1 := by omega
      rw [h1]
      exact hadj _
  refine ⟨⟨⟨fun t => d t.val, ?_⟩, ?_⟩⟩
  · intro t t' h
    rw [cycleGraph_adj'] at h
    rcases h with h | h
    · exact (step t' t h).symm
    · exact step t t' h
  · intro t t' h
    change d t.val = d t'.val at h
    exact Fin.ext (hinj _ _ t.isLt t'.isLt h)

private lemma square_of_four {X : Type*} {K : SimpleGraph X} {v0 v1 v2 v3 : X}
    (h01 : K.Adj v0 v1) (h12 : K.Adj v1 v2) (h23 : K.Adj v2 v3) (h30 : K.Adj v3 v0)
    (h02 : v0 ≠ v2) (h13 : v1 ≠ v3) :
    cycleGraph 4 ⊑ K := by
  have hnodup : ([v0, v1, v2, v3] : List X).Nodup :=
    nodup_four (K.ne_of_adj h01) h02 (K.ne_of_adj h30).symm
      (K.ne_of_adj h12) h13 (K.ne_of_adj h23)
  let v : Fin 4 → X := ![v0, v1, v2, v3]
  have hget : ∀ i : Fin 4, ([v0, v1, v2, v3] : List X)[i.val]'(by simp) = v i := by
    intro i; fin_cases i <;> rfl
  have hinj : Injective v := by
    intro i j hij
    have h' : ([v0, v1, v2, v3] : List X)[i.val]'(by simp) =
        ([v0, v1, v2, v3] : List X)[j.val]'(by simp) := by
      rw [hget i, hget j]; exact hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp h')
  apply copy_of_periodic K 4 (by decide) (fun m => v ⟨m % 4, Nat.mod_lt _ (by omega)⟩)
  · intro m; simp [Nat.add_mod_right]
  · intro m
    have hr : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    have hnext : (m + 1) % 4 = (m % 4 + 1) % 4 := by omega
    rcases hr with hr | hr | hr | hr <;>
      simp [v, hnext, hr, h01, h12, h23, h30]
  · intro a b ha hb hab
    have := hinj hab
    simp [Fin.ext_iff, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact this

private lemma copy_eight {X : Type*} (K : SimpleGraph X)
    (v0 v1 v2 v3 v4 v5 v6 v7 : X)
    (h01 : K.Adj v0 v1) (h12 : K.Adj v1 v2) (h23 : K.Adj v2 v3) (h34 : K.Adj v3 v4)
    (h45 : K.Adj v4 v5) (h56 : K.Adj v5 v6) (h67 : K.Adj v6 v7) (h70 : K.Adj v7 v0)
    (hnodup : ([v0, v1, v2, v3, v4, v5, v6, v7] : List X).Nodup) :
    cycleGraph 8 ⊑ K := by
  let v : Fin 8 → X := ![v0, v1, v2, v3, v4, v5, v6, v7]
  have hget : ∀ i : Fin 8, ([v0, v1, v2, v3, v4, v5, v6, v7] : List X)[i.val]'(by simp) = v i := by
    intro i; fin_cases i <;> rfl
  have hinj : Injective v := by
    intro i j hij
    have h' : ([v0, v1, v2, v3, v4, v5, v6, v7] : List X)[i.val]'(by simp) =
        ([v0, v1, v2, v3, v4, v5, v6, v7] : List X)[j.val]'(by simp) := by
      rw [hget i, hget j]; exact hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp h')
  apply copy_of_periodic K 8 (by decide) (fun m => v ⟨m % 8, Nat.mod_lt _ (by omega)⟩)
  · intro m; simp [Nat.add_mod_right]
  · intro m
    have hr : m % 8 = 0 ∨ m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨
        m % 8 = 4 ∨ m % 8 = 5 ∨ m % 8 = 6 ∨ m % 8 = 7 := by omega
    have hnext : (m + 1) % 8 = (m % 8 + 1) % 8 := by omega
    rcases hr with hr | hr | hr | hr | hr | hr | hr | hr <;>
      simp [v, hnext, hr, h01, h12, h23, h34, h45, h56, h67, h70]
  · intro a b ha hb hab
    have := hinj hab
    simp [Fin.ext_iff, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact this

private lemma common_unique {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (pair : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    {a b x y : Fin n} (hab : a ≠ b)
    (hax : G.Adj a x) (hbx : G.Adj b x) (hay : G.Adj a y) (hby : G.Adj b y) : x = y := by
  have hx : x ∈ (G.neighborFinset a) ∩ G.neighborFinset b :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a x).mpr hax, (G.mem_neighborFinset b x).mpr hbx⟩
  have hy : y ∈ (G.neighborFinset a) ∩ G.neighborFinset b :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a y).mpr hay, (G.mem_neighborFinset b y).mpr hby⟩
  exact Finset.card_le_one.mp (pair a b hab) x hx y hy

private lemma not_copy_four {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (pair : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) :
    ¬ cycleGraph 4 ⊑ G := by
  rintro ⟨c⟩
  have h02 : c 0 ≠ c 2 := fun h => by have := c.injective h; revert this; decide
  have h13 : c 1 ≠ c 3 := fun h => by have := c.injective h; revert this; decide
  have a01 : G.Adj (c 0) (c 1) := c.toHom.map_adj (by decide)
  have a21 : G.Adj (c 2) (c 1) := c.toHom.map_adj (by decide)
  have a03 : G.Adj (c 0) (c 3) := c.toHom.map_adj (by decide)
  have a23 : G.Adj (c 2) (c 3) := c.toHom.map_adj (by decide)
  exact h13 (common_unique pair h02 a01 a21 a03 a23)

/- ### Part 1: Universal cubic triangle-collar and elimination of n = 10 -/

private lemma even_of_cubic {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) : Even n := by
  have hhs := G.sum_degrees_eq_twice_card_edges
  have h3n : (∑ v : Fin n, G.degree v) = 3 * n := by
    calc (∑ v : Fin n, G.degree v) = ∑ _v : Fin n, 3 := Finset.sum_congr rfl (fun v _ => hdeg v)
      _ = 3 * n := by simp [mul_comm]
  rw [h3n] at hhs
  rcases Nat.even_or_odd n with hev | ⟨m, rfl⟩
  · exact hev
  · omega

private lemma cubic_triangle_collar {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (pair : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    (t : Fin 3 ↪ Fin n) (ht_adj : ∀ i j : Fin 3, i ≠ j → G.Adj (t i) (t j)) :
    ∃ w : Fin 3 ↪ Fin n,
      (∀ i j, t i ≠ w j) ∧
      (∀ i, G.Adj (t i) (w i)) ∧
      (∀ i j, ¬ G.Adj (w i) (w j)) := by
  have hc4 : ¬ cycleGraph 4 ⊑ G := not_copy_four pair
  have hex_w : ∀ i : Fin 3,
      ((G.neighborFinset (t i)) \ ((univ.erase i).image t)).Nonempty := by
    intro i
    have hsub : (univ.erase i).image t ⊆ G.neighborFinset (t i) := by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
      exact (G.mem_neighborFinset _ _).mpr (ht_adj i j (Finset.mem_erase.mp hj).1.symm)
    have hcard_img : ((univ.erase i).image t).card = 2 := by
      rw [Finset.card_image_of_injective _ t.injective, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
    have hcard1 : ((G.neighborFinset (t i)) \ ((univ.erase i).image t)).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, G.card_neighborFinset_eq_degree,
        hdeg (t i), hcard_img]
    exact Finset.card_pos.mp (by omega)
  let w_fn : Fin 3 → Fin n := fun i => (hex_w i).choose
  have hw_mem : ∀ i : Fin 3, w_fn i ∈ (G.neighborFinset (t i)) \ ((univ.erase i).image t) :=
    fun i => (hex_w i).choose_spec
  have hw_adj : ∀ i : Fin 3, G.Adj (t i) (w_fn i) :=
    fun i => (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (hw_mem i)).1
  have htw_ne : ∀ i j : Fin 3, t i ≠ w_fn j := by
    intro i j heq
    by_cases hij : i = j
    · subst hij
      exact G.loopless.irrefl (t i) (heq ▸ hw_adj i)
    · exact (Finset.mem_sdiff.mp (hw_mem j)).2
        (Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩, heq⟩)
  have hw_inj : Injective w_fn := by
    intro i j hij
    by_contra hne
    obtain ⟨k, hki, hkj⟩ := fin3_third i j hne
    have htk_eq : t k = w_fn i := common_unique pair (fun h => hne (t.injective h))
      (ht_adj i k hki.symm) (ht_adj j k hkj.symm) (hw_adj i) (hij ▸ hw_adj j)
    exact htw_ne k i htk_eq
  let w : Fin 3 ↪ Fin n := ⟨w_fn, hw_inj⟩
  have hw_indep : ∀ i j : Fin 3, ¬ G.Adj (w i) (w j) := by
    intro i j hadj
    by_cases hij : i = j
    · subst hij
      exact G.loopless.irrefl _ hadj
    · apply hc4
      exact square_of_four (ht_adj i j hij) (hw_adj j) hadj.symm (hw_adj i).symm
        (htw_ne i j) (htw_ne j i)
  exact ⟨w, htw_ne, hw_adj, hw_indep⟩

private lemma detour_path3_c8 {n : ℕ} {G : SimpleGraph (Fin n)}
    (t w : Fin 3 ↪ Fin n)
    (ht_adj : ∀ i j, i ≠ j → G.Adj (t i) (t j))
    (htw_ne : ∀ i j, t i ≠ w j)
    (hw_adj : ∀ i, G.Adj (t i) (w i))
    {x1 x2 x3 : Fin n}
    (hx_t : ∀ i, x1 ≠ t i ∧ x2 ≠ t i ∧ x3 ≠ t i)
    (hx_w : ∀ i, x1 ≠ w i ∧ x2 ≠ w i ∧ x3 ≠ w i)
    (hx12 : x1 ≠ x2) (hx13 : x1 ≠ x3) (hx23 : x2 ≠ x3)
    (e12 : G.Adj x1 x2) (e23 : G.Adj x2 x3)
    {i j : Fin 3} (hij : i ≠ j)
    (ew1 : G.Adj (w i) x1) (e3w : G.Adj x3 (w j)) :
    cycleGraph 8 ⊑ G := by
  obtain ⟨k, hki, hkj⟩ := fin3_third i j hij
  have ht_ne : ∀ a b : Fin 3, a ≠ b → t a ≠ t b := fun a b h heq => h (t.injective heq)
  have hw_ne : ∀ a b : Fin 3, a ≠ b → w a ≠ w b := fun a b h heq => h (w.injective heq)
  -- 8-cycle: [w i, x1, x2, x3, w j, t j, t k, t i]
  exact copy_eight G (w i) x1 x2 x3 (w j) (t j) (t k) (t i)
    ew1 e12 e23 e3w (hw_adj j).symm (ht_adj j k hkj.symm) (ht_adj k i hki) (hw_adj i)
    (nodup_eight
      (hx_w i).1.symm (hx_w i).2.1.symm (hx_w i).2.2.symm (hw_ne i j hij)
      (htw_ne j i).symm (htw_ne k i).symm (htw_ne i i).symm
      hx12 hx13 (hx_w j).1 (hx_t j).1 (hx_t k).1 (hx_t i).1
      hx23 (hx_w j).2.1 (hx_t j).2.1 (hx_t k).2.1 (hx_t i).2.1
      (hx_w j).2.2 (hx_t j).2.2 (hx_t k).2.2 (hx_t i).2.2
      (htw_ne j j).symm (htw_ne k j).symm (htw_ne i j).symm
      (ht_ne j k hkj.symm) (ht_ne j i hij.symm)
      (ht_ne k i hki))

private lemma detour_path4_c8 {n : ℕ} {G : SimpleGraph (Fin n)}
    (t w : Fin 3 ↪ Fin n)
    (ht_adj : ∀ i j, i ≠ j → G.Adj (t i) (t j))
    (htw_ne : ∀ i j, t i ≠ w j)
    (hw_adj : ∀ i, G.Adj (t i) (w i))
    {x1 x2 x3 x4 : Fin n}
    (hx_t : ∀ i, x1 ≠ t i ∧ x2 ≠ t i ∧ x3 ≠ t i ∧ x4 ≠ t i)
    (hx_w : ∀ i, x1 ≠ w i ∧ x2 ≠ w i ∧ x3 ≠ w i ∧ x4 ≠ w i)
    (hx12 : x1 ≠ x2) (hx13 : x1 ≠ x3) (hx14 : x1 ≠ x4)
    (hx23 : x2 ≠ x3) (hx24 : x2 ≠ x4) (hx34 : x3 ≠ x4)
    (e12 : G.Adj x1 x2) (e23 : G.Adj x2 x3) (e34 : G.Adj x3 x4)
    {i j : Fin 3} (hij : i ≠ j)
    (ew1 : G.Adj (w i) x1) (e4w : G.Adj x4 (w j)) :
    cycleGraph 8 ⊑ G := by
  have ht_ne : ∀ a b : Fin 3, a ≠ b → t a ≠ t b := fun a b h heq => h (t.injective heq)
  have hw_ne : ∀ a b : Fin 3, a ≠ b → w a ≠ w b := fun a b h heq => h (w.injective heq)
  -- 8-cycle: [w i, x1, x2, x3, x4, w j, t j, t i]
  exact copy_eight G (w i) x1 x2 x3 x4 (w j) (t j) (t i)
    ew1 e12 e23 e34 e4w (hw_adj j).symm (ht_adj j i hij.symm) (hw_adj i)
    (nodup_eight
      (hx_w i).1.symm (hx_w i).2.1.symm (hx_w i).2.2.1.symm (hx_w i).2.2.2.symm
      (hw_ne i j hij) (htw_ne j i).symm (htw_ne i i).symm
      hx12 hx13 hx14 (hx_w j).1 (hx_t j).1 (hx_t i).1
      hx23 hx24 (hx_w j).2.1 (hx_t j).2.1 (hx_t i).2.1
      hx34 (hx_w j).2.2.1 (hx_t j).2.2.1 (hx_t i).2.2.1
      (hx_w j).2.2.2 (hx_t j).2.2.2 (hx_t i).2.2.2
      (htw_ne j j).symm (htw_ne i j).symm
      (ht_ne j i hij.symm))

private lemma cubic_ten_triangle_has_c8 (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (pair : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    (htri : ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) :
    cycleGraph 8 ⊑ G := by
  have hc4 : ¬ cycleGraph 4 ⊑ G := not_copy_four pair
  obtain ⟨a, b, c, hab, hbc, hca⟩ := htri
  have hab_ne : a ≠ b := G.ne_of_adj hab
  have hbc_ne : b ≠ c := G.ne_of_adj hbc
  have hca_ne : c ≠ a := G.ne_of_adj hca
  let t_fn : Fin 3 → Fin 10 := fun i => if i = 0 then a else if i = 1 then b else c
  have ht_inj : Injective t_fn := by
    intro i j hij
    rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    simp only [t_fn, ↓reduceIte] at hij ⊢
    · exact absurd hij hab_ne
    · exact absurd hij hca_ne.symm
    · exact absurd hij.symm hab_ne
    · exact absurd hij hbc_ne
    · exact absurd hij.symm hca_ne.symm
    · exact absurd hij.symm hbc_ne
  let t : Fin 3 ↪ Fin 10 := ⟨t_fn, ht_inj⟩
  have ht_adj : ∀ i j : Fin 3, i ≠ j → G.Adj (t i) (t j) := by
    intro i j hij
    rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl
    · exact absurd rfl hij
    · exact hab
    · exact hca.symm
    · exact hab.symm
    · exact absurd rfl hij
    · exact hbc
    · exact hca
    · exact hbc.symm
    · exact absurd rfl hij
  obtain ⟨w, htw_ne, hw_adj, hw_indep⟩ := cubic_triangle_collar hdeg pair t ht_adj
  -- Only t i in range t is adjacent to w i
  have hw_t_uniq : ∀ i j : Fin 3, G.Adj (w i) (t j) → j = i := by
    intro i j hadj
    by_contra hji
    obtain ⟨k, hki, hkj⟩ := fin3_third i j (Ne.symm hji)
    have heq := common_unique pair (fun h => hji (t.injective h).symm)
      (ht_adj i k hki.symm) (ht_adj j k hkj.symm) (hw_adj i) hadj.symm
    exact htw_ne k i heq
  let T : Finset (Fin 10) := univ.image t
  let W : Finset (Fin 10) := univ.image w
  let U : Finset (Fin 10) := univ \ (T ∪ W)
  have hT_card : T.card = 3 := by
    have htinj : Injective (fun i : Fin 3 => t i) := fun _ _ h => t.injective h
    change (univ.image (fun i : Fin 3 => t i)).card = 3
    rw [Finset.card_image_of_injective _ htinj, Finset.card_univ, Fintype.card_fin]
  have hW_card : W.card = 3 := by
    have hwinj : Injective (fun i : Fin 3 => w i) := fun _ _ h => w.injective h
    change (univ.image (fun i : Fin 3 => w i)).card = 3
    rw [Finset.card_image_of_injective _ hwinj, Finset.card_univ, Fintype.card_fin]
  have hTW_disj : Disjoint T W := by
    refine Finset.disjoint_left.mpr (fun z hzT hzW => ?_)
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzT
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hzW
    exact htw_ne i j hj.symm
  have hU_card : U.card = 4 := by
    have hs : (T ∪ W) ∪ U = univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hd : Disjoint (T ∪ W) U := disjoint_sdiff_self_right
    have h10 : ((T ∪ W) ∪ U).card = 10 := by rw [hs, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_union_of_disjoint hd, Finset.card_union_of_disjoint hTW_disj,
      hT_card, hW_card] at h10
    omega
  -- Every neighbor of u ∈ U lies in W ∪ U (no vertex of T has a neighbor in U)
  have ht_nb_sub : ∀ i : Fin 3, G.neighborFinset (t i) ⊆ T ∪ W := by
    intro i
    have hsub_tw : insert (w i) ((univ.erase i).image t) ⊆ G.neighborFinset (t i) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact (G.mem_neighborFinset _ _).mpr (hw_adj i)
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz'
        exact (G.mem_neighborFinset _ _).mpr (ht_adj i j (Finset.mem_erase.mp hj).1.symm)
    have hwi_not : w i ∉ (univ.erase i).image t := by
      intro hm
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
      exact htw_ne j i hj
    have hc3 : (insert (w i) ((univ.erase i).image t)).card = 3 := by
      have htinj : Injective (fun k : Fin 3 => t k) := fun _ _ h => t.injective h
      rw [Finset.card_insert_of_notMem hwi_not]
      change ((univ.erase i).image (fun k : Fin 3 => t k)).card + 1 = 3
      rw [Finset.card_image_of_injective _ htinj, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
    have heq_nb : insert (w i) ((univ.erase i).image t) = G.neighborFinset (t i) :=
      Finset.eq_of_subset_of_card_le hsub_tw
        (by rw [G.card_neighborFinset_eq_degree, hdeg (t i), hc3])
    rw [← heq_nb]
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz'
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  have hu_no_T : ∀ u ∈ U, ∀ z ∈ T, ¬ G.Adj u z := by
    intro u huU z hzT huz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzT
    exact (Finset.mem_sdiff.mp huU).2 (ht_nb_sub i ((G.mem_neighborFinset _ _).mpr huz.symm))
  -- Each w i has exactly 2 neighbors in U
  have hw_degU : ∀ i : Fin 3, (U.filter (fun u => G.Adj (w i) u)).card = 2 := by
    intro i
    have heq : U.filter (fun u => G.Adj (w i) u) = (G.neighborFinset (w i)).erase (t i) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hzU, hadj⟩
        refine ⟨fun h => (Finset.mem_sdiff.mp hzU).2
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)), hadj⟩
      · rintro ⟨hz_ne_ti, hadj⟩
        refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, ?_⟩, hadj⟩
        rw [Finset.mem_union]
        rintro (hzT | hzW)
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzT
          exact hz_ne_ti (congrArg t (hw_t_uniq i j hadj))
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzW
          exact hw_indep i j hadj
    rw [heq, Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr (hw_adj i).symm),
      G.card_neighborFinset_eq_degree, hdeg (w i)]
  -- For every u ∈ U, deg_W(u) + deg_U(u) = 3
  have hu_deg_split : ∀ u ∈ U,
      (univ.filter (fun i : Fin 3 => G.Adj u (w i))).card +
      (U.filter (fun v => G.Adj u v)).card = 3 := by
    intro u huU
    have hwinj : Injective (fun i : Fin 3 => w i) := fun _ _ h => w.injective h
    have hW_eq : (W.filter (fun z => G.Adj u z)).card =
        (univ.filter (fun i : Fin 3 => G.Adj u (w i))).card := by
      have himg : W.filter (fun z => G.Adj u z) =
          (univ.filter (fun i : Fin 3 => G.Adj u (w i))).image (fun i => w i) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, W]
        constructor
        · rintro ⟨⟨i, rfl⟩, hadj⟩
          exact ⟨i, hadj, rfl⟩
        · rintro ⟨i, hadj, rfl⟩
          exact ⟨⟨i, rfl⟩, hadj⟩
      rw [himg, Finset.card_image_of_injective _ hwinj]
    rw [← hW_eq]
    have hWU_disj : Disjoint (W.filter (fun z => G.Adj u z)) (U.filter (fun z => G.Adj u z)) :=
      (disjoint_sdiff_self_right.mono_left Finset.subset_union_right).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hWU_union : (W.filter (fun z => G.Adj u z)) ∪ (U.filter (fun z => G.Adj u z)) =
        G.neighborFinset u := by
      ext z
      simp only [Finset.mem_union, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro huz
        by_cases hzU : z ∈ U
        · exact Or.inr ⟨hzU, huz⟩
        · have hzTW : z ∈ T ∪ W := by
            by_contra hnot
            exact hzU (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hnot⟩)
          rcases Finset.mem_union.mp hzTW with hzT | hzW
          · exact absurd huz (hu_no_T u huU z hzT)
          · exact Or.inl ⟨hzW, huz⟩
    rw [← Finset.card_union_of_disjoint hWU_disj, hWU_union, G.card_neighborFinset_eq_degree,
      hdeg u]
  -- Enumerate U by eU : Fin 4 ≃ ↥U
  let eU : Fin 4 ≃ ↥U := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hU_card)).symm
  let u : Fin 4 → Fin 10 := fun x => (eU x).val
  have hu_inj : Injective u := fun _ _ h => eU.injective (Subtype.ext h)
  have hu_mem : ∀ x : Fin 4, u x ∈ U := fun x => (eU x).property
  have hu_not_t : ∀ x : Fin 4, ∀ i : Fin 3, u x ≠ t i := fun x i h =>
    (Finset.mem_sdiff.mp (hu_mem x)).2
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩))
  have hu_not_w : ∀ x : Fin 4, ∀ i : Fin 3, u x ≠ w i := fun x i h =>
    (Finset.mem_sdiff.mp (hu_mem x)).2
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩))
  let e01 : Bool := decide (G.Adj (u 0) (u 1))
  let e02 : Bool := decide (G.Adj (u 0) (u 2))
  let e03 : Bool := decide (G.Adj (u 0) (u 3))
  let e12 : Bool := decide (G.Adj (u 1) (u 2))
  let e13 : Bool := decide (G.Adj (u 1) (u 3))
  let e23 : Bool := decide (G.Adj (u 2) (u 3))
  let adjU : Fin 4 → Fin 4 → Bool := fun i j =>
    cond ((Nat.beq i.val 0 && Nat.beq j.val 1) || (Nat.beq i.val 1 && Nat.beq j.val 0)) e01
    (cond ((Nat.beq i.val 0 && Nat.beq j.val 2) || (Nat.beq i.val 2 && Nat.beq j.val 0)) e02
    (cond ((Nat.beq i.val 0 && Nat.beq j.val 3) || (Nat.beq i.val 3 && Nat.beq j.val 0)) e03
    (cond ((Nat.beq i.val 1 && Nat.beq j.val 2) || (Nat.beq i.val 2 && Nat.beq j.val 1)) e12
    (cond ((Nat.beq i.val 1 && Nat.beq j.val 3) || (Nat.beq i.val 3 && Nat.beq j.val 1)) e13
    (cond ((Nat.beq i.val 2 && Nat.beq j.val 3) || (Nat.beq i.val 3 && Nat.beq j.val 2)) e23
      false)))))
  have hadjU_iff : ∀ x y : Fin 4, adjU x y = true ↔ G.Adj (u x) (u y) := by
    intro x y
    rcases fin4_cases x with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases y with rfl | rfl | rfl | rfl <;>
    dsimp only [adjU, e01, e02, e03, e12, e13, e23] <;>
    first
    | exact ⟨of_decide_eq_true, decide_eq_true⟩
    | exact ⟨fun h => (of_decide_eq_true h).symm, fun h => decide_eq_true h.symm⟩
    | exact iff_of_false Bool.false_ne_true (G.loopless.irrefl _)
  have hdegU_eq : ∀ x : Fin 4,
      (univ.filter (fun y : Fin 4 => adjU x y = true)).card =
      (U.filter (fun z => G.Adj (u x) z)).card := by
    intro x
    have himg : U.filter (fun z => G.Adj (u x) z) =
        (univ.filter (fun y : Fin 4 => adjU x y = true)).image u := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, hadjU_iff]
      constructor
      · rintro ⟨hzU, hadj⟩
        refine ⟨eU.symm ⟨z, hzU⟩, ?_, ?_⟩
        · simp [u]
          exact hadj
        · simp [u]
      · rintro ⟨y, hadj, rfl⟩
        exact ⟨hu_mem y, hadj⟩
    rw [himg, Finset.card_image_of_injective _ hu_inj]
  -- Sum of degrees inside G[U] is 12 - 6 = 6
  have hsum_WU : ∑ x : Fin 4, (univ.filter (fun i : Fin 3 => G.Adj (u x) (w i))).card = 6 := by
    have h1 : ∑ x : Fin 4, (univ.filter (fun i : Fin 3 => G.Adj (u x) (w i))).card =
        ∑ v ∈ U, (univ.filter (fun i : Fin 3 => G.Adj v (w i))).card := by
      have hu_eq : U = univ.image u := by
        ext z
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun hz => ⟨eU.symm ⟨z, hz⟩, by simp [u]⟩,
          by rintro ⟨x, rfl⟩; exact hu_mem x⟩
      conv_rhs => rw [hu_eq]
      rw [Finset.sum_image (fun a _ b _ h => hu_inj h)]
    rw [h1]
    calc ∑ v ∈ U, (univ.filter (fun i : Fin 3 => G.Adj v (w i))).card
        = ∑ v ∈ U, ∑ i : Fin 3, (if G.Adj v (w i) then 1 else 0) :=
          Finset.sum_congr rfl (fun _ _ => Finset.card_filter _ _)
      _ = ∑ i : Fin 3, ∑ v ∈ U, (if G.Adj v (w i) then 1 else 0) := Finset.sum_comm
      _ = ∑ i : Fin 3, ∑ v ∈ U, (if G.Adj (w i) v then 1 else 0) :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by simp [G.adj_comm]))
      _ = ∑ i : Fin 3, (U.filter (fun v => G.Adj (w i) v)).card :=
          Finset.sum_congr rfl (fun _ _ => (Finset.card_filter _ _).symm)
      _ = ∑ _i : Fin 3, 2 := Finset.sum_congr rfl (fun i _ => hw_degU i)
      _ = 6 := by simp
  have hsum_UU : ∑ x : Fin 4, (univ.filter (fun y : Fin 4 => adjU x y = true)).card = 6 := by
    have htot : ∑ x : Fin 4,
        ((univ.filter (fun i : Fin 3 => G.Adj (u x) (w i))).card +
         (univ.filter (fun y : Fin 4 => adjU x y = true)).card) = 12 := by
      calc ∑ x : Fin 4,
            ((univ.filter (fun i : Fin 3 => G.Adj (u x) (w i))).card +
             (univ.filter (fun y : Fin 4 => adjU x y = true)).card)
          = ∑ x : Fin 4,
              ((univ.filter (fun i : Fin 3 => G.Adj (u x) (w i))).card +
               (U.filter (fun z => G.Adj (u x) z)).card) :=
            Finset.sum_congr rfl (fun x _ => by rw [hdegU_eq x])
        _ = ∑ _x : Fin 4, 3 := Finset.sum_congr rfl (fun x _ => hu_deg_split (u x) (hu_mem x))
        _ = 12 := by simp
    rw [Finset.sum_add_distrib, hsum_WU] at htot
    omega
  -- Helper: from deg_W(u a) ≥ 1 and deg_W(u b) = 2, choose distinct spokes i ≠ j
  have hpick_two_spokes : ∀ a b : Fin 4,
      (univ.filter (fun y : Fin 4 => adjU a y = true)).card = 1 →
      (univ.filter (fun y : Fin 4 => adjU b y = true)).card = 1 →
      ∃ i j : Fin 3, i ≠ j ∧ G.Adj (w i) (u a) ∧ G.Adj (u b) (w j) := by
    intro a b hda hdb
    have hwa : (univ.filter (fun i : Fin 3 => G.Adj (u a) (w i))).card = 2 := by
      have h := hu_deg_split (u a) (hu_mem a)
      rw [← hdegU_eq a, hda] at h
      omega
    have hwb : (univ.filter (fun i : Fin 3 => G.Adj (u b) (w i))).card = 2 := by
      have h := hu_deg_split (u b) (hu_mem b)
      rw [← hdegU_eq b, hdb] at h
      omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < (univ.filter (fun k : Fin 3 => G.Adj (u a) (w k))).card by omega)
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < ((univ.filter (fun k : Fin 3 => G.Adj (u b) (w k))).erase i).card by
      have hle := Finset.card_erase_le (s := univ.filter (fun k : Fin 3 => G.Adj (u b) (w k))) (a := i)
      by_cases hm : i ∈ univ.filter (fun k : Fin 3 => G.Adj (u b) (w k))
      · rw [Finset.card_erase_of_mem hm, hwb]; omega
      · rw [Finset.erase_eq_of_notMem hm, hwb]; omega)
    obtain ⟨hji, hj_mem⟩ := Finset.mem_erase.mp hj
    exact ⟨i, j, hji.symm, ((Finset.mem_filter.mp hi).2).symm, (Finset.mem_filter.mp hj_mem).2⟩
  -- Apply 64-case classification of 3-edge graphs on Fin 4
  rcases fin4_three_edges_cases e01 e02 e03 e12 e13 e23 hsum_UU with
    ⟨x1, x2, x3, hx12, hx13, hx23, he12, he23, he31, hd1, hd2, hd3⟩ |
    ⟨x1, x2, x3, x4, hnd4, he12, he23, he34, hd1, hd4⟩ |
    ⟨x1, xc, x2, hx1c, hcx2, hx12, he1c, hec2, hd1, hd2⟩
  · -- Case 1: K_3 inside U on x1, x2, x3; each has deg_W = 1
    have hex1 : ∃ i1 : Fin 3, G.Adj (u x1) (w i1) := by
      have h := hu_deg_split (u x1) (hu_mem x1)
      rw [← hdegU_eq x1, hd1] at h
      obtain ⟨i1, hi1⟩ := Finset.card_pos.mp
        (show 0 < (univ.filter (fun k : Fin 3 => G.Adj (u x1) (w k))).card by omega)
      exact ⟨i1, (Finset.mem_filter.mp hi1).2⟩
    have hex2 : ∃ i2 : Fin 3, G.Adj (u x2) (w i2) := by
      have h := hu_deg_split (u x2) (hu_mem x2)
      rw [← hdegU_eq x2, hd2] at h
      obtain ⟨i2, hi2⟩ := Finset.card_pos.mp
        (show 0 < (univ.filter (fun k : Fin 3 => G.Adj (u x2) (w k))).card by omega)
      exact ⟨i2, (Finset.mem_filter.mp hi2).2⟩
    have hex3 : ∃ i3 : Fin 3, G.Adj (u x3) (w i3) := by
      have h := hu_deg_split (u x3) (hu_mem x3)
      rw [← hdegU_eq x3, hd3] at h
      obtain ⟨i3, hi3⟩ := Finset.card_pos.mp
        (show 0 < (univ.filter (fun k : Fin 3 => G.Adj (u x3) (w k))).card by omega)
      exact ⟨i3, (Finset.mem_filter.mp hi3).2⟩
    obtain ⟨i1, hi1⟩ := hex1
    obtain ⟨i2, hi2⟩ := hex2
    obtain ⟨i3, hi3⟩ := hex3
    by_cases h13 : i1 ≠ i3
    · exact detour_path3_c8 t w ht_adj htw_ne hw_adj
        (fun l => ⟨hu_not_t x1 l, hu_not_t x2 l, hu_not_t x3 l⟩)
        (fun l => ⟨hu_not_w x1 l, hu_not_w x2 l, hu_not_w x3 l⟩)
        (fun h => hx12 (hu_inj h)) (fun h => hx13 (hu_inj h)) (fun h => hx23 (hu_inj h))
        ((hadjU_iff x1 x2).mp he12) ((hadjU_iff x2 x3).mp he23)
        h13 hi1.symm hi3
    · push Not at h13
      subst h13
      by_cases h12 : i1 ≠ i2
      · exact detour_path3_c8 t w ht_adj htw_ne hw_adj
          (fun l => ⟨hu_not_t x1 l, hu_not_t x3 l, hu_not_t x2 l⟩)
          (fun l => ⟨hu_not_w x1 l, hu_not_w x3 l, hu_not_w x2 l⟩)
          (fun h => hx13 (hu_inj h)) (fun h => hx12 (hu_inj h)) (fun h => hx23.symm (hu_inj h))
          ((hadjU_iff x3 x1).mp he31).symm ((hadjU_iff x2 x3).mp he23).symm
          h12 hi1.symm hi2
      · push Not at h12
        subst h12
        exfalso
        apply hc4
        exact square_of_four hi1.symm ((hadjU_iff x1 x2).mp he12)
          ((hadjU_iff x2 x3).mp he23) hi3
          (hu_not_w x2 i1).symm (fun h => hx13 (hu_inj h))
  · -- Case 2: P_4 inside U on x1 - x2 - x3 - x4; endpoints x1, x4 have deg_U = 1
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or] at hnd4
    obtain ⟨⟨hx12, hx13, hx14⟩, ⟨hx23, hx24⟩, hx34, _⟩ := hnd4
    obtain ⟨i, j, hij, hwi, hwj⟩ := hpick_two_spokes x1 x4 hd1 hd4
    exact detour_path4_c8 t w ht_adj htw_ne hw_adj
      (fun l => ⟨hu_not_t x1 l, hu_not_t x2 l, hu_not_t x3 l, hu_not_t x4 l⟩)
      (fun l => ⟨hu_not_w x1 l, hu_not_w x2 l, hu_not_w x3 l, hu_not_w x4 l⟩)
      (fun h => hx12 (hu_inj h)) (fun h => hx13 (hu_inj h)) (fun h => hx14 (hu_inj h))
      (fun h => hx23 (hu_inj h)) (fun h => hx24 (hu_inj h)) (fun h => hx34 (hu_inj h))
      ((hadjU_iff x1 x2).mp he12) ((hadjU_iff x2 x3).mp he23) ((hadjU_iff x3 x4).mp he34)
      hij hwi hwj
  · -- Case 3: K_{1,3} inside U with path x1 - xc - x2 and deg_U(x1) = deg_U(x2) = 1
    obtain ⟨i, j, hij, hwi, hwj⟩ := hpick_two_spokes x1 x2 hd1 hd2
    exact detour_path3_c8 t w ht_adj htw_ne hw_adj
      (fun l => ⟨hu_not_t x1 l, hu_not_t xc l, hu_not_t x2 l⟩)
      (fun l => ⟨hu_not_w x1 l, hu_not_w xc l, hu_not_w x2 l⟩)
      (fun h => hx1c (hu_inj h)) (fun h => hx12 (hu_inj h)) (fun h => hcx2 (hu_inj h))
      ((hadjU_iff x1 xc).mp he1c) ((hadjU_iff xc x2).mp hec2)
      hij hwi hwj

/- ### Part 2: High-degree C4-free 2-ball bound and elimination of n = 9 -/

private lemma strict_high_count {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hexcess : 2 * n < 3 * (univ.filter (fun x => G.degree x = 3)).card) :
    3 * (univ.filter (fun x => 4 ≤ G.degree x)).card < n := by
  let V3 : Finset (Fin n) := univ.filter (fun x => G.degree x = 3)
  let V4 : Finset (Fin n) := univ.filter (fun x => 4 ≤ G.degree x)
  have hdisj : Disjoint V3 V4 := by
    refine Finset.disjoint_left.mpr (fun x hx3 hx4 => ?_)
    have h1 := (Finset.mem_filter.mp hx3).2
    have h2 := (Finset.mem_filter.mp hx4).2
    omega
  have hunion : V3 ∪ V4 = univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, V3, V4]
    have hge3 := hmin.trans (G.minDegree_le_degree x)
    omega
  have hcard : n = V3.card + V4.card := by
    calc n = (univ : Finset (Fin n)).card := by simp
      _ = (V3 ∪ V4).card := by rw [← hunion]
      _ = V3.card + V4.card := Finset.card_union_of_disjoint hdisj
  change 3 * V4.card < n
  change 2 * n < 3 * V3.card at hexcess
  omega

private lemma high_vertex_private_second_sphere {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj]
    (hedge : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (pair : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    (v : Fin n) (hv : 4 ≤ G.degree v) :
    ∀ u ∈ G.neighborFinset v,
      (((G.neighborFinset u) \ insert v (G.neighborFinset v)).Nonempty) ∧
      ∀ u' ∈ G.neighborFinset v, u ≠ u' →
        Disjoint ((G.neighborFinset u) \ insert v (G.neighborFinset v))
          ((G.neighborFinset u') \ insert v (G.neighborFinset v)) := by
  intro u huN
  have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp huN
  have hu_deg3 : G.degree u = 3 := by
    rcases hedge hvu with h3 | h3
    · omega
    · exact h3
  -- At most 1 neighbor of u lies inside G.neighborFinset v
  have hN_inter_le1 : ((G.neighborFinset u) ∩ G.neighborFinset v).card ≤ 1 :=
    pair u v (G.ne_of_adj hvu).symm
  have hv_mem_u : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr hvu.symm
  have hv_not_Nv : v ∉ G.neighborFinset v := fun hm =>
    G.loopless.irrefl v ((G.mem_neighborFinset v v).mp hm)
  have hcard_inter_ins : ((G.neighborFinset u) ∩ insert v (G.neighborFinset v)).card ≤ 2 := by
    have heq : (G.neighborFinset u) ∩ insert v (G.neighborFinset v) =
        insert v ((G.neighborFinset u) ∩ G.neighborFinset v) := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hzu, rfl | hzv⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hzu, hzv⟩
      · rintro (rfl | ⟨hzu, hzv⟩)
        · exact ⟨hv_mem_u, Or.inl rfl⟩
        · exact ⟨hzu, Or.inr hzv⟩
    rw [heq, Finset.card_insert_of_notMem (by simp [hv_not_Nv])]
    omega
  refine ⟨?_, ?_⟩
  · have hcard_sdiff : 1 ≤ ((G.neighborFinset u) \ insert v (G.neighborFinset v)).card := by
      rw [Finset.card_sdiff, G.card_neighborFinset_eq_degree, hu_deg3, Finset.inter_comm]
      omega
    exact Finset.card_pos.mp (by omega)
  · intro u' hu'N huu'
    refine Finset.disjoint_left.mpr (fun z hz1 hz2 => ?_)
    have ⟨hzu, hz_not⟩ := Finset.mem_sdiff.mp hz1
    have ⟨hzu', _⟩ := Finset.mem_sdiff.mp hz2
    have hzv : z ≠ v := fun h => hz_not (h ▸ Finset.mem_insert_self _ _)
    exact hzv (common_unique pair huu'
      ((G.mem_neighborFinset u z).mp hzu) ((G.mem_neighborFinset u' z).mp hzu')
      hvu.symm ((G.mem_neighborFinset v u').mp hu'N).symm)

private lemma two_mul_deg_add_one_le {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hedge : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (pair : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    (v : Fin n) (hv : 4 ≤ G.degree v) :
    2 * G.degree v + 1 ≤ n := by
  have hpriv := high_vertex_private_second_sphere hedge pair v hv
  let S : Finset (Fin n) := univ \ insert v (G.neighborFinset v)
  let pickS : {u : Fin n // u ∈ G.neighborFinset v} → Fin n :=
    fun u => (hpriv u.val u.property).1.choose
  have hpick_mem : ∀ u, pickS u ∈ (G.neighborFinset u.val) \ insert v (G.neighborFinset v) :=
    fun u => (hpriv u.val u.property).1.choose_spec
  have hpick_in_S : ∀ u, pickS u ∈ S := fun u =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp (hpick_mem u)).2⟩
  have hpick_inj : Injective pickS := by
    intro u1 u2 heq
    by_contra hne
    have hval_ne : u1.val ≠ u2.val := fun h => hne (Subtype.ext h)
    have hdisj := (hpriv u1.val u1.property).2 u2.val u2.property hval_ne
    exact Finset.disjoint_left.mp hdisj (hpick_mem u1) (heq ▸ hpick_mem u2)
  have hle_S : G.degree v ≤ S.card := by
    have hsub : univ.image pickS ⊆ S := by
      intro z hz
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
      exact hpick_in_S u
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_coe,
      G.card_neighborFinset_eq_degree] at hc
    exact hc
  have hv_not : v ∉ G.neighborFinset v := fun hm =>
    G.loopless.irrefl v ((G.mem_neighborFinset v v).mp hm)
  have hn_eq : n = (G.degree v + 1) + S.card := by
    have hs : insert v (G.neighborFinset v) ∪ S = univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hd : Disjoint (insert v (G.neighborFinset v)) S := disjoint_sdiff_self_right
    calc n = (univ : Finset (Fin n)).card := by simp
      _ = (insert v (G.neighborFinset v) ∪ S).card := by rw [← hs]
      _ = (insert v (G.neighborFinset v)).card + S.card := Finset.card_union_of_disjoint hd
      _ = (G.degree v + 1) + S.card := by
          rw [Finset.card_insert_of_notMem hv_not, G.card_neighborFinset_eq_degree, add_comm (G.degree v) 1]
  omega

private lemma mixed_nine_impossible (G : SimpleGraph (Fin 9)) [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hex4 : ∃ v, 4 ≤ G.degree v)
    (hexcess : 2 * 9 < 3 * (univ.filter (fun x => G.degree x = 3)).card)
    (hedge : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (pair : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) :
    False := by
  have hc4 : ¬ cycleGraph 4 ⊑ G := not_copy_four pair
  have hhigh_lt : 3 * (univ.filter (fun x => 4 ≤ G.degree x)).card < 9 :=
    strict_high_count hmin hexcess
  let V3 : Finset (Fin 9) := univ.filter (fun x => G.degree x = 3)
  let V4 : Finset (Fin 9) := univ.filter (fun x => 4 ≤ G.degree x)
  obtain ⟨v0, hv0_ge4⟩ := hex4
  have hv0_V4 : v0 ∈ V4 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0_ge4⟩
  have hV4_pos : 1 ≤ V4.card := Finset.card_pos.mpr ⟨v0, hv0_V4⟩
  have hV4_le2 : V4.card ≤ 2 := by
    change 3 * V4.card < 9 at hhigh_lt
    omega
  -- Every vertex in V4 has degree exactly 4
  have hV4_deg4 : ∀ v ∈ V4, G.degree v = 4 := by
    intro v hv
    have h4 : 4 ≤ G.degree v := (Finset.mem_filter.mp hv).2
    have h9 : 2 * G.degree v + 1 ≤ 9 := two_mul_deg_add_one_le hedge pair v h4
    omega
  -- Handshaking parity forces V4.card = 1
  have hdisj34 : Disjoint V3 V4 := by
    refine Finset.disjoint_left.mpr (fun x hx3 hx4 => ?_)
    have h1 := (Finset.mem_filter.mp hx3).2
    have h2 := (Finset.mem_filter.mp hx4).2
    omega
  have hunion34 : V3 ∪ V4 = univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, V3, V4]
    have hge3 := hmin.trans (G.minDegree_le_degree x)
    omega
  have hcard34 : 9 = V3.card + V4.card := by
    calc 9 = (univ : Finset (Fin 9)).card := by simp
      _ = (V3 ∪ V4).card := by rw [← hunion34]
      _ = V3.card + V4.card := Finset.card_union_of_disjoint hdisj34
  have hV4_card1 : V4.card = 1 := by
    have hhs := G.sum_degrees_eq_twice_card_edges
    have hsum_deg : (∑ x : Fin 9, G.degree x) = 3 * V3.card + 4 * V4.card := by
      calc (∑ x : Fin 9, G.degree x)
          = ∑ x ∈ V3 ∪ V4, G.degree x := by rw [hunion34]
        _ = (∑ x ∈ V3, G.degree x) + (∑ x ∈ V4, G.degree x) := Finset.sum_union hdisj34
        _ = (∑ _x ∈ V3, 3) + (∑ _x ∈ V4, 4) := by
            congr 1
            · exact Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
            · exact Finset.sum_congr rfl (fun x hx => hV4_deg4 x hx)
        _ = 3 * V3.card + 4 * V4.card := by
            simp [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hsum_deg] at hhs
    omega
  have hv0_deg4 : G.degree v0 = 4 := hV4_deg4 v0 hv0_V4
  have hall_other_deg3 : ∀ y : Fin 9, y ≠ v0 → G.degree y = 3 := by
    intro y hy_ne
    have hge3 := hmin.trans (G.minDegree_le_degree y)
    by_contra hne3
    have hy4 : y ∈ V4 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    exact hy_ne (Finset.card_le_one.mp (by omega : V4.card ≤ 1) y hy4 v0 hv0_V4)
  -- Analyze S = univ \ insert v0 (G.neighborFinset v0) of cardinality 4
  let Nv : Finset (Fin 9) := G.neighborFinset v0
  let B1 : Finset (Fin 9) := insert v0 Nv
  let S : Finset (Fin 9) := univ \ B1
  have hv0_not_Nv : v0 ∉ Nv := fun hm =>
    G.loopless.irrefl v0 ((G.mem_neighborFinset v0 v0).mp hm)
  have hB1_card : B1.card = 5 := by
    rw [Finset.card_insert_of_notMem hv0_not_Nv, G.card_neighborFinset_eq_degree, hv0_deg4]
  have hS_card : S.card = 4 := by
    have hs : B1 ∪ S = univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hd : Disjoint B1 S := disjoint_sdiff_self_right
    have h9 : (B1 ∪ S).card = 9 := by rw [hs, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_union_of_disjoint hd, hB1_card] at h9
    omega
  -- Private S-neighbor injection from Nv (card 4) into S (card 4) is surjective
  have hpriv := high_vertex_private_second_sphere hedge pair v0 hv0_ge4
  let pickS : {u : Fin 9 // u ∈ Nv} → Fin 9 :=
    fun u => (hpriv u.val u.property).1.choose
  have hpick_mem : ∀ u, pickS u ∈ (G.neighborFinset u.val) \ B1 :=
    fun u => (hpriv u.val u.property).1.choose_spec
  have hpick_in_S : ∀ u, pickS u ∈ S := fun u =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp (hpick_mem u)).2⟩
  have hpick_inj : Injective pickS := by
    intro u1 u2 heq
    by_contra hne
    have hval_ne : u1.val ≠ u2.val := fun h => hne (Subtype.ext h)
    exact Finset.disjoint_left.mp ((hpriv u1.val u1.property).2 u2.val u2.property hval_ne)
      (hpick_mem u1) (heq ▸ hpick_mem u2)
  have himg_eq_S : univ.image pickS = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
      exact hpick_in_S u
    · rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_coe,
        G.card_neighborFinset_eq_degree, hv0_deg4, hS_card]
  -- Every y ∈ S has exactly 1 neighbor in B1, hence 2 neighbors in S
  have hy_degS_eq2 : ∀ y ∈ S, (S.filter (fun z => G.Adj y z)).card = 2 := by
    intro y hyS
    have hy_not_B1 : y ∉ B1 := (Finset.mem_sdiff.mp hyS).2
    have hy_ne_v0 : y ≠ v0 := fun h => hy_not_B1 (h ▸ Finset.mem_insert_self _ _)
    have hy_not_Nv : y ∉ Nv := fun h => hy_not_B1 (Finset.mem_insert_of_mem h)
    have hy_nadj_v0 : ¬ G.Adj y v0 := fun h =>
      hy_not_Nv ((G.mem_neighborFinset v0 y).mpr h.symm)
    -- y has ≥ 1 neighbor in B1 (via surjectivity of pickS)
    have hy_in_img : y ∈ univ.image pickS := himg_eq_S.symm ▸ hyS
    obtain ⟨u0, _, hu0_eq⟩ := Finset.mem_image.mp hy_in_img
    have hu0_B1 : u0.val ∈ B1 := Finset.mem_insert_of_mem u0.property
    have hy_adj_u0 : G.Adj y u0.val := by
      have hm := hu0_eq ▸ (Finset.mem_sdiff.mp (hpick_mem u0)).1
      exact ((G.mem_neighborFinset u0.val y).mp hm).symm
    -- y has ≤ 1 neighbor in B1 (no edge to v0, and ≤ 1 in Nv by common_unique with v0)
    have hy_B1_eq : B1.filter (fun z => G.Adj y z) = {u0.val} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hzB1, hyz⟩
        rcases Finset.mem_insert.mp hzB1 with rfl | hzNv
        · exact absurd hyz hy_nadj_v0
        · by_contra hne
          exact hy_ne_v0 (common_unique pair hne hyz.symm hy_adj_u0.symm
            ((G.mem_neighborFinset v0 z).mp hzNv).symm
            ((G.mem_neighborFinset v0 u0.val).mp u0.property).symm)
      · rintro rfl
        exact ⟨hu0_B1, hy_adj_u0⟩
    have hBS_disj : Disjoint (B1.filter (fun z => G.Adj y z)) (S.filter (fun z => G.Adj y z)) :=
      disjoint_sdiff_self_right.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hBS_union : (B1.filter (fun z => G.Adj y z)) ∪ (S.filter (fun z => G.Adj y z)) =
        G.neighborFinset y := by
      ext z
      simp only [Finset.mem_union, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro hyz
        by_cases hzB1 : z ∈ B1
        · exact Or.inl ⟨hzB1, hyz⟩
        · exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzB1⟩, hyz⟩
    have hc := congrArg Finset.card hBS_union
    rw [Finset.card_union_of_disjoint hBS_disj, hy_B1_eq, Finset.card_singleton,
      G.card_neighborFinset_eq_degree, hall_other_deg3 y hy_ne_v0] at hc
    omega
  -- Enumerate S by eS : Fin 4 ≃ ↥S and invoke fin4_two_regular_has_c4
  let eS : Fin 4 ≃ ↥S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hS_card)).symm
  let s : Fin 4 → Fin 9 := fun x => (eS x).val
  have hs_inj : Injective s := fun _ _ h => eS.injective (Subtype.ext h)
  have hs_mem : ∀ x : Fin 4, s x ∈ S := fun x => (eS x).property
  let e01 : Bool := decide (G.Adj (s 0) (s 1))
  let e02 : Bool := decide (G.Adj (s 0) (s 2))
  let e03 : Bool := decide (G.Adj (s 0) (s 3))
  let e12 : Bool := decide (G.Adj (s 1) (s 2))
  let e13 : Bool := decide (G.Adj (s 1) (s 3))
  let e23 : Bool := decide (G.Adj (s 2) (s 3))
  let adjS : Fin 4 → Fin 4 → Bool := fun i j =>
    cond ((Nat.beq i.val 0 && Nat.beq j.val 1) || (Nat.beq i.val 1 && Nat.beq j.val 0)) e01
    (cond ((Nat.beq i.val 0 && Nat.beq j.val 2) || (Nat.beq i.val 2 && Nat.beq j.val 0)) e02
    (cond ((Nat.beq i.val 0 && Nat.beq j.val 3) || (Nat.beq i.val 3 && Nat.beq j.val 0)) e03
    (cond ((Nat.beq i.val 1 && Nat.beq j.val 2) || (Nat.beq i.val 2 && Nat.beq j.val 1)) e12
    (cond ((Nat.beq i.val 1 && Nat.beq j.val 3) || (Nat.beq i.val 3 && Nat.beq j.val 1)) e13
    (cond ((Nat.beq i.val 2 && Nat.beq j.val 3) || (Nat.beq i.val 3 && Nat.beq j.val 2)) e23
      false)))))
  have hadjS_iff : ∀ x y : Fin 4, adjS x y = true ↔ G.Adj (s x) (s y) := by
    intro x y
    rcases fin4_cases x with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases y with rfl | rfl | rfl | rfl <;>
    dsimp only [adjS, e01, e02, e03, e12, e13, e23] <;>
    first
    | exact ⟨of_decide_eq_true, decide_eq_true⟩
    | exact ⟨fun h => (of_decide_eq_true h).symm, fun h => decide_eq_true h.symm⟩
    | exact iff_of_false Bool.false_ne_true (G.loopless.irrefl _)
  have hreg2 : ∀ x : Fin 4, (univ.filter (fun y : Fin 4 => adjS x y = true)).card = 2 := by
    intro x
    have himg : S.filter (fun z => G.Adj (s x) z) =
        (univ.filter (fun y : Fin 4 => adjS x y = true)).image s := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, hadjS_iff]
      constructor
      · rintro ⟨hzS, hadj⟩
        refine ⟨eS.symm ⟨z, hzS⟩, ?_, ?_⟩
        · simp [s]; exact hadj
        · simp [s]
      · rintro ⟨y, hadj, rfl⟩
        exact ⟨hs_mem y, hadj⟩
    have hc := hy_degS_eq2 (s x) (hs_mem x)
    rwa [himg, Finset.card_image_of_injective _ hs_inj] at hc
  obtain ⟨i0, i1, i2, i3, h02, h13, ha01, ha12, ha23, ha30⟩ :=
    fin4_two_regular_has_c4 e01 e02 e03 e12 e13 e23 hreg2
  exact hc4 (square_of_four
    ((hadjS_iff i0 i1).mp ha01) ((hadjS_iff i1 i2).mp ha12)
    ((hadjS_iff i2 i3).mp ha23) ((hadjS_iff i3 i0).mp ha30)
    (fun h => h02 (hs_inj h)) (fun h => h13 (hs_inj h)))

end StructuralProofs

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H2_R1.H2 := by
  intro h1 h2 n G _ hconn h9 hmin hexcess hedge hnbr hapex hpair hc8 htri hcut hnodetour
  by_cases hcub : ∀ v, G.degree v = 3
  · have heven : Even n := even_of_cubic G hcub
    have hne10 : n ≠ 10 := by
      rintro rfl
      exact hc8 (cubic_ten_triangle_has_c8 G hcub hpair htri)
    have h12 : 12 ≤ n := by
      obtain ⟨m, rfl⟩ := heven
      omega
    have htcol : ∀ t : Fin 3 ↪ Fin n, (∀ i j, i ≠ j → G.Adj (t i) (t j)) →
        ∃ w : Fin 3 ↪ Fin n,
          (∀ i j, t i ≠ w j) ∧
          (∀ i, G.Adj (t i) (w i)) ∧
          (∀ i j, ¬ G.Adj (w i) (w j)) :=
      fun t ht => cubic_triangle_collar hcub hpair t ht
    exact h1 n G hconn heven h12 hcub hpair hc8 htri htcol hnodetour
  · push Not at hcub
    obtain ⟨v0, hv0_ne3⟩ := hcub
    have hv0_ge3 := hmin.trans (G.minDegree_le_degree v0)
    have hex4 : ∃ v, 4 ≤ G.degree v := ⟨v0, by omega⟩
    have hne9 : n ≠ 9 := by
      rintro rfl
      exact mixed_nine_impossible G hmin hex4 hexcess hedge hpair
    have h10 : 10 ≤ n := by omega
    have hhigh_lt : 3 * (univ.filter (fun x => 4 ≤ G.degree x)).card < n :=
      strict_high_count hmin hexcess
    have hdeg_lb : ∀ v, 4 ≤ G.degree v → 2 * G.degree v + 1 ≤ n :=
      fun v hv => two_mul_deg_add_one_le hedge hpair v hv
    exact h2 n G hconn h10 hmin hex4 hexcess hhigh_lt hdeg_lb hedge hnbr hapex hpair hc8
      htri hcut hnodetour

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H2_R1
