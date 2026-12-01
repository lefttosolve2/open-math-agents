import OMAStatements.S_mo_143389
import Mathlib

open OMA.S_mo_143389

namespace M2T

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w : ℕ → V}

omit [Fintype V] in
lemma uses_succ (w : ℕ → V) (t : ℕ) (a b : V) :
    uses w (t + 1) a b = uses w t a b + (if s(w t, w (t + 1)) = s(a, b) then 1 else 0) := by
  unfold uses
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

omit [Fintype V] in
lemma uses_mono (w : ℕ → V) (a b : V) {s t : ℕ} (h : s ≤ t) : uses w s a b ≤ uses w t a b := by
  unfold uses
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.mpr h))

/-- The potential at `x`: uses of the links at `x`, each capped at `K`. -/
noncomputable def pot (G : SimpleGraph V) (w : ℕ → V) (x : V) (K T : ℕ) : ℕ := by
  classical
  exact ∑ z ∈ Finset.univ.filter (G.Adj x), min (uses w T x z) K

lemma pot_mono (x : V) (K : ℕ) {s t : ℕ} (h : s ≤ t) : pot G w x K s ≤ pot G w x K t := by
  classical
  unfold pot
  apply Finset.sum_le_sum
  intro z _
  exact min_le_min_right _ (uses_mono w x z h)

lemma pot_lt (x : V) (K T : ℕ) (z : V) (hz : G.Adj x z) (hlt : uses w T x z < K)
    (hinc : uses w T x z < uses w (T + 1) x z) : pot G w x K T < pot G w x K (T + 1) := by
  classical
  unfold pot
  apply Finset.sum_lt_sum
  · intro y _
    exact min_le_min_right _ (uses_mono w x y (show T ≤ T + 1 by omega))
  · refine ⟨z, by simpa using hz, ?_⟩
    omega

lemma pot_le (x : V) (K T : ℕ) : pot G w x K T ≤ Fintype.card V * K := by
  classical
  unfold pot
  calc ∑ z ∈ Finset.univ.filter (G.Adj x), min (uses w T x z) K
      ≤ ∑ _z ∈ Finset.univ.filter (G.Adj x), K := Finset.sum_le_sum (fun _ _ => min_le_right _ _)
    _ ≤ ∑ _z ∈ (Finset.univ : Finset V), K := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = Fintype.card V * K := by simp

lemma pot_step (hw : IsGreedyWalk G w) (x : V) (K t : ℕ) (hx : w (t + 1) = x)
    (hbad : ∃ z, G.Adj x z ∧ uses w (t + 1) x z < K) :
    pot G w x K t + 1 ≤ pot G w x K (t + 2) := by
  have hadj : G.Adj x (w t) := by rw [← hx]; exact (hw.1 t).symm
  by_cases h1 : uses w t x (w t) < K
  · have hinc : uses w t x (w t) < uses w (t + 1) x (w t) := by
      rw [uses_succ w t, hx, if_pos (Sym2.eq_swap)]; omega
    have := pot_lt (G := G) x K t (w t) hadj h1 hinc
    have := pot_mono (G := G) (w := w) x K (show t + 1 ≤ t + 2 by omega)
    omega
  · obtain ⟨z, hz, hzK⟩ := hbad
    have hzne : z ≠ w t := by
      intro h
      rw [h] at hzK
      have := uses_mono w x (w t) (show t ≤ t + 1 by omega)
      omega
    have hz' : G.Adj (w (t + 1)) z := by rw [hx]; exact hz
    obtain ⟨-, hle⟩ := hw.2.2 t z hz' hzne
    rw [hx] at hle
    have hy : G.Adj x (w (t + 2)) := by rw [← hx]; exact hw.1 (t + 1)
    have hinc : uses w (t + 1) x (w (t + 2)) < uses w (t + 1 + 1) x (w (t + 2)) := by
      rw [uses_succ w (t + 1), hx, if_pos rfl]; omega
    have : pot G w x K (t + 1) < pot G w x K (t + 2) :=
      pot_lt (G := G) x K (t + 1) (w (t + 2)) hy (by omega) hinc
    have := pot_mono (G := G) (w := w) x K (show t ≤ t + 1 by omega)
    omega

omit [Fintype V] in
/-- Number of arrivals at `x` at times `1, ..., T`. -/
def arr (w : ℕ → V) (x : V) (T : ℕ) : ℕ := ((Finset.range T).filter (fun t => w (t + 1) = x)).card

omit [Fintype V] in
lemma arr_succ (w : ℕ → V) (x : V) (T : ℕ) :
    arr w x (T + 1) = arr w x T + (if w (T + 1) = x then 1 else 0) := by
  unfold arr
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

lemma arr_le (hw : IsGreedyWalk G w) (x : V) (K : ℕ) :
    ∀ T, (∃ z, G.Adj x z ∧ uses w T x z < K) → arr w x T ≤ pot G w x K (T + 1) := by
  intro T
  induction T using Nat.strong_induction_on with
  | _ T ih =>
    intro hbad
    rcases T with _ | T
    · simp [arr]
    · obtain ⟨z, hz, hzK⟩ := hbad
      have hbadT : ∃ z, G.Adj x z ∧ uses w T x z < K :=
        ⟨z, hz, lt_of_le_of_lt (uses_mono w x z (show T ≤ T + 1 by omega)) hzK⟩
      rw [arr_succ]
      split_ifs with hx
      · have hstep : pot G w x K T + 1 ≤ pot G w x K (T + 1 + 1) := pot_step hw x K T hx ⟨z, hz, hzK⟩
        rcases T with _ | T
        · have h0 : arr w x 0 = 0 := by simp [arr]
          omega
        · have hne : w (T + 1) ≠ x := by
            intro h
            have := (hw.1 (T + 1))
            rw [h, hx] at this
            exact G.irrefl this
          rw [arr_succ, if_neg hne]
          have hbadT' : ∃ z, G.Adj x z ∧ uses w T x z < K :=
            ⟨z, hz, lt_of_le_of_lt (uses_mono w x z (by omega)) hzK⟩
          have := ih T (by omega) hbadT'
          omega
      · have := ih T (by omega) hbadT
        have := pot_mono (G := G) (w := w) x K (show T + 1 ≤ T + 1 + 1 by omega)
        omega

omit [Fintype V] in
/-- Number of times `s ≤ T` with `w s = x`. -/
def vis (w : ℕ → V) (x : V) (T : ℕ) : ℕ := ((Finset.range (T + 1)).filter (fun s => w s = x)).card

omit [Fintype V] in
lemma vis_le_arr (w : ℕ → V) (x : V) (T : ℕ) : vis w x T ≤ arr w x T + 1 := by
  induction T with
  | zero => unfold vis; exact le_trans (Finset.card_filter_le _ _) (by simp)
  | succ T ih =>
    have h1 : vis w x (T + 1) = vis w x T + (if w (T + 1) = x then 1 else 0) := by
      unfold vis
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
      · simp
    rw [h1, arr_succ]
    split_ifs <;> omega

lemma vis_bound (hw : IsGreedyWalk G w) (x z : V) (K T : ℕ) (hz : G.Adj x z)
    (hK : uses w T x z < K) : vis w x T ≤ Fintype.card V * K + 1 := by
  have h1 := vis_le_arr w x T
  have h2 := arr_le hw x K T ⟨z, hz, hK⟩
  have h3 := pot_le (G := G) (w := w) x K (T + 1)
  omega

omit [Fintype V] in
lemma uses_le_vis (w : ℕ → V) (a b : V) (T : ℕ) : uses w T a b ≤ 2 * vis w b T := by
  unfold uses vis
  have hsub : (Finset.range T).filter (fun s => s(w s, w (s + 1)) = s(a, b)) ⊆
      ((Finset.range (T + 1)).filter (fun s => w s = b)) ∪
      (((Finset.range (T + 1)).filter (fun s => w s = b)).image (fun s => s - 1)) := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_range] at hs
    obtain ⟨hsT, he⟩ := hs
    rcases Sym2.eq_iff.mp he with ⟨_, h⟩ | ⟨h, _⟩
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨s + 1, by simp [h]; omega, by simp⟩
    · apply Finset.mem_union_left
      simp [h]; omega
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left Finset.card_image_le _
    _ = _ := by ring

/-- The bound for a city at walk distance `k` from a city not yet visited. -/
def B (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => B N k + N * (2 * B N k + 1) + 1

lemma B_mono (N : ℕ) {j k : ℕ} (h : j ≤ k) : B N j ≤ B N k := by
  induction k with
  | zero => simp at h; subst h; rfl
  | succ k ih =>
    rcases Nat.of_le_succ h with h | h
    · exact le_trans (ih h) (by simp only [B]; omega)
    · rw [h]

lemma vis_walk (hw : IsGreedyWalk G w) (z : V) (T : ℕ) (hz : ∀ s ≤ T, w s ≠ z) :
    ∀ (u : V) (p : G.Walk u z), vis w u T ≤ B (Fintype.card V) p.length := by
  intro u p
  induction p with
  | nil =>
    rw [SimpleGraph.Walk.length_nil, B]
    unfold vis
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s hs
    rw [Finset.mem_range] at hs
    exact hz s (by omega)
  | @cons a b c hab p ih =>
    rw [SimpleGraph.Walk.length_cons, B]
    have ih' : vis w b T ≤ B (Fintype.card V) p.length := by first | exact ih | exact ih hz
    have h1 := uses_le_vis w a b T
    have h2 := vis_bound hw a b (2 * B (Fintype.card V) p.length + 1) T hab (by omega)
    have : Fintype.card V * (2 * B (Fintype.card V) p.length + 1) + 1 ≤
        B (Fintype.card V) p.length + Fintype.card V * (2 * B (Fintype.card V) p.length + 1) + 1 :=
      by omega
    omega

lemma sum_vis (w : ℕ → V) (T : ℕ) : ∑ u, vis w u T = T + 1 := by
  unfold vis
  rw [← Finset.card_eq_sum_card_fiberwise (f := w) (fun _ _ => Finset.mem_univ _)]
  simp

theorem sol : ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → ∀ w : ℕ → V, IsGreedyWalk G w →
      ∀ v : V, ∃ t ≤ f (Fintype.card V), w t = v := by
  refine ⟨fun N => N * B N N, ?_⟩
  intro V _ _ G hG w hw v
  by_contra hcon
  push Not at hcon
  set T := Fintype.card V * B (Fintype.card V) (Fintype.card V)
  have hz : ∀ s ≤ T, w s ≠ v := fun s hs => hcon s hs
  have hb : ∀ u, vis w u T ≤ B (Fintype.card V) (Fintype.card V) := by
    intro u
    obtain ⟨p, hp⟩ := (hG.preconnected u v).exists_isPath
    exact le_trans (vis_walk hw v T hz u p) (B_mono _ (le_of_lt hp.length_lt))
  have hs := sum_vis w T
  have : ∑ u, vis w u T ≤ ∑ _u : V, B (Fintype.card V) (Fintype.card V) :=
    Finset.sum_le_sum (fun u _ => hb u)
  simp at this
  omega

end M2T

theorem OMA.solution : type_of% @OMA.S_mo_143389.main := M2T.sol
