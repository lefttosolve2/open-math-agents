import OMAStatements.S_mo_286155
import Mathlib

-- Credit: @para1lel

namespace OMA.R_mo_286155_R1

open OMA.S_mo_286155

private def cross (a b : Point) : ℝ := a.1 * b.2 - a.2 * b.1

private def displacement (a b : Point) : Point := (a.1 - b.1, a.2 - b.2)

private noncomputable def time (r : Ray) (m : Mirror) : ℝ :=
  cross (displacement m.startPoint r.origin) m.tangent / cross r.direction m.tangent

private noncomputable def parameter (r : Ray) (m : Mirror) : ℝ :=
  cross (displacement m.startPoint r.origin) r.direction / cross r.direction m.tangent

private def meets (r : Ray) (m : Mirror) : Prop :=
  cross r.direction m.tangent ≠ 0 ∧ 0 < time r m ∧
    0 < parameter r m ∧ parameter r m < 1

private theorem solve_intersection {r : Ray} {m : Mirror} {t s : ℝ}
    (h : advance r.origin r.direction t = advance m.startPoint m.tangent s)
    (hd : cross r.direction m.tangent ≠ 0) : t = time r m ∧ s = parameter r m := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp only [advance] at hx hy
  constructor
  · apply (eq_div_iff hd).mpr
    simp only [cross, displacement]
    linear_combination hx * m.tangent.2 - hy * m.tangent.1
  · apply (eq_div_iff hd).mpr
    simp only [cross, displacement]
    linear_combination hx * r.direction.2 - hy * r.direction.1

private theorem intersection_at_time {r : Ray} {m : Mirror} (hd : cross r.direction m.tangent ≠ 0) :
    advance r.origin r.direction (time r m) = advance m.startPoint m.tangent (parameter r m) := by
  let d := cross r.direction m.tangent
  let a := cross (displacement m.startPoint r.origin) m.tangent
  let b := cross (displacement m.startPoint r.origin) r.direction
  have cancel (num scale : ℝ) : num / d * scale * d = num * scale := by
    rw [mul_right_comm (num / d) scale d, div_mul_cancel₀ _ hd]
  have coordinate (o p v w : ℝ) (h : o * d + a * v = p * d + b * w) :
      o + (a / d) * v = p + (b / d) * w := by
    apply mul_right_cancel₀ (show d ≠ 0 from hd)
    rw [add_mul, add_mul, cancel a v, cancel b w]
    exact h
  apply Prod.ext
  · exact coordinate _ _ _ _ (by dsimp [d, a, b, cross, displacement]; ring)
  · exact coordinate _ _ _ _ (by dsimp [d, a, b, cross, displacement]; ring)

private theorem hit_iff {r : Ray} {m : Mirror} {t : ℝ} :
    Hit r m t ↔ meets r m ∧ t = time r m := by
  constructor
  · rintro ⟨ht, ⟨s, hs, hs₁, he⟩, hd⟩
    have hc : cross r.direction m.tangent ≠ 0 := sub_ne_zero.mpr hd
    obtain ⟨rfl, rfl⟩ := solve_intersection he hc
    exact ⟨⟨hc, ht, hs, hs₁⟩, rfl⟩
  · rintro ⟨⟨hc, ht, hs, hs₁⟩, rfl⟩
    exact ⟨ht, ⟨parameter r m, hs, hs₁, intersection_at_time hc⟩, sub_ne_zero.mp hc⟩

private noncomputable def successor (r : Ray) (m : Mirror) : Ray :=
  ⟨advance r.origin r.direction (time r m), reflected m r.direction⟩

/-- A finite list of mirror indices can be checked using only determinant signs,
computed intersection points, and comparisons of the finitely many hit times. -/
private def Valid {n : ℕ} (m : Fin n → Mirror) : List (Fin n) → Ray → Prop
  | [], r => r.direction ≠ (0, 0) ∧ ∀ i, ¬ meets r (m i)
  | i :: is, r => meets r (m i) ∧
      (∀ j, meets r (m j) → time r (m i) ≤ time r (m j)) ∧
      Valid m is (successor r (m i))

private theorem escapes_iff_valid {n : ℕ} {m : Fin n → Mirror} {r : Ray} :
    Escapes m r ↔ ∃ is, Valid m is r := by
  constructor
  · intro he
    induction he with
    | free r hm h =>
      exact ⟨[], hm, fun i hi ↦ h i _ (hit_iff.mpr ⟨hi, rfl⟩)⟩
    | bounce r i t hi hfirst _ ih =>
      obtain ⟨hm, ht⟩ := hit_iff.mp hi
      subst t
      obtain ⟨is, hv⟩ := ih
      exact ⟨i :: is, hm, fun j hj ↦ le_of_not_gt fun hlt ↦
        hfirst j _ hlt (hit_iff.mpr ⟨hj, rfl⟩), hv⟩
  · rintro ⟨is, h⟩
    induction is generalizing r with
    | nil => exact .free r h.1 fun i _ hi ↦ h.2 i (hit_iff.mp hi).1
    | cons i is ih =>
      obtain ⟨hi, hfirst, hv⟩ := h
      apply Escapes.bounce r i (time r (m i)) (hit_iff.mpr ⟨hi, rfl⟩) _ (ih hv)
      intro j u hu hj
      obtain ⟨hm, he⟩ := hit_iff.mp hj
      exact (not_lt_of_ge (hfirst j hm)) (he ▸ hu)

private def First {n : ℕ} (m : Fin n → Mirror) (r : Ray) (i : Fin n) : Prop :=
  meets r (m i) ∧ ∀ j, meets r (m j) → time r (m i) ≤ time r (m j)

private theorem first_unique {n : ℕ} {m : Fin n → Mirror} {r : Ray} {i j : Fin n}
    (hd : ∀ i j, i ≠ j → Disjoint (m i).closedSegment (m j).closedSegment)
    (hi : First m r i) (hj : First m r j) : i = j := by
  by_contra hne
  have ht := le_antisymm (hi.2 j hj.1) (hj.2 i hi.1)
  have onClosed (k : Fin n) (hk : First m r k) :
      advance r.origin r.direction (time r (m k)) ∈ (m k).closedSegment := by
    obtain ⟨s, hs, hs₁, he⟩ := (hit_iff.mpr ⟨hk.1, rfl⟩).2.1
    exact ⟨s, hs.le, hs₁.le, he⟩
  have hj' := onClosed j hj
  rw [← ht] at hj'
  exact Set.disjoint_left.mp (hd i j hne) (onClosed i hi) hj'

private theorem first_exists {n : ℕ} {m : Fin n → Mirror} {r : Ray}
    (h : ∃ i, meets r (m i)) : ∃ i, First m r i := by
  classical
  let candidates := Finset.univ.filter fun i ↦ meets r (m i)
  have hm (i : Fin n) : i ∈ candidates ↔ meets r (m i) := by
    simp [candidates]
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj, hmin⟩ := candidates.exists_min_image (fun j ↦ time r (m j)) ⟨i, (hm i).mpr hi⟩
  exact ⟨j, (hm j).mp hj, fun k hk ↦ hmin k ((hm k).mpr hk)⟩

private theorem successor_moving {n : ℕ} {m : Fin n → Mirror} {r : Ray} {i : Fin n}
    (h : First m r i) : (successor r (m i)).direction ≠ (0, 0) := by
  have hc : cross (reflected (m i) r.direction) (m i).tangent =
      -cross r.direction (m i).tangent := by
    simp only [reflected, cross]
    ring
  intro hz
  change reflected (m i) r.direction = (0, 0) at hz
  rw [hz] at hc
  exact h.1.1 (neg_eq_zero.mp (by simpa [cross] using hc.symm))

private def InfiniteTrace {n : ℕ} (m : Fin n → Mirror) (r : Ray) : Prop :=
  ∃ (states : ℕ → Ray) (indices : ℕ → Fin n), states 0 = r ∧
    ∀ k, First m (states k) (indices k) ∧
      states (k + 1) = successor (states k) (m (indices k))

private theorem trace_of_trapped {n : ℕ} {m : Fin n → Mirror} {r : Ray}
    (hm : r.direction ≠ (0, 0)) (he : ¬ Escapes m r) : InfiniteTrace m r := by
  classical
  let Stuck := {s : Ray // s.direction ≠ (0, 0) ∧ ¬ Escapes m s}
  have hfirst (s : Stuck) : ∃ i, First m s.val i := by
    apply first_exists
    by_contra h
    exact s.property.2 (.free _ s.property.1 fun i t ht ↦ h ⟨i, (hit_iff.mp ht).1⟩)
  choose index hindex using hfirst
  have hstep (s : Stuck) : ¬ Escapes m (successor s.val (m (index s))) := by
    intro he'
    apply s.property.2
    exact escapes_iff_valid.mpr (by
      obtain ⟨is, hv⟩ := escapes_iff_valid.mp he'
      exact ⟨index s :: is, (hindex s).1, (hindex s).2, hv⟩)
  let step (s : Stuck) : Stuck :=
    ⟨successor s.val (m (index s)), successor_moving (hindex s), hstep s⟩
  let path : ℕ → Stuck := fun k ↦ Nat.rec ⟨r, hm, he⟩ (fun _ s ↦ step s) k
  exact ⟨fun k ↦ (path k).val, fun k ↦ index (path k), rfl,
    fun k ↦ ⟨hindex (path k), rfl⟩⟩

private theorem no_trace_of_valid {n : ℕ} {m : Fin n → Mirror}
    (hd : ∀ i j, i ≠ j → Disjoint (m i).closedSegment (m j).closedSegment)
    {r : Ray} {is : List (Fin n)} (hv : Valid m is r) : ¬ InfiniteTrace m r := by
  induction is generalizing r with
  | nil =>
    rintro ⟨states, indices, hs, h⟩
    exact hv.2 (indices 0) (hs ▸ (h 0).1.1)
  | cons i is ih =>
    rintro ⟨states, indices, hs, h⟩
    obtain ⟨hm, hmin, hv⟩ := hv
    have ht : First m r (indices 0) := hs ▸ (h 0).1
    have hi : indices 0 = i := first_unique hd ht ⟨hm, hmin⟩
    apply ih hv
    refine ⟨fun k ↦ states (k + 1), fun k ↦ indices (k + 1), ?_, fun k ↦ h (k + 1)⟩
    simpa only [hs, hi, Nat.zero_add] using (h 0).2

private theorem escape_iff_no_trace {n : ℕ} {m : Fin n → Mirror} {r : Ray}
    (hd : ∀ i j, i ≠ j → Disjoint (m i).closedSegment (m j).closedSegment)
    (hm : r.direction ≠ (0, 0)) : Escapes m r ↔ ¬ InfiniteTrace m r := by
  constructor
  · intro he
    obtain ⟨is, hi⟩ := escapes_iff_valid.mp he
    exact no_trace_of_valid hd hi
  · intro hn
    by_contra he
    exact hn (trace_of_trapped hm he)

private def directionOrbit {n : ℕ} (mirrors : Fin n → Mirror) (v : Point) : Set Point :=
  Set.range fun is : List (Fin n) ↦ is.foldl (fun w i ↦ reflected (mirrors i) w) v

private def FiniteDirectionOrbits {n : ℕ} (mirrors : Fin n → Mirror) : Prop :=
  ∀ v : Point, (directionOrbit mirrors v).Finite

private def ItineraryAssertion (condition : ∀ n : ℕ, (Fin n → Mirror) → Prop) : Prop :=
  ∀ (n : ℕ) (mirrors : Fin n → Mirror) (source : Point), condition n mirrors →
    (∀ i j, i ≠ j → Disjoint (mirrors i).closedSegment (mirrors j).closedSegment) →
    (∀ i, source ∉ (mirrors i).closedSegment) →
    ∃ v : Point, v ≠ (0, 0) ∧ ¬ InfiniteTrace mirrors ⟨source, v⟩

/-- The finite-direction case, corresponding to the rational-angle regime. -/
def H1 : Prop := ItineraryAssertion fun _ mirrors ↦ FiniteDirectionOrbits mirrors

/-- The complementary case, where the reflections generate infinitely many
directions from some starting vector. -/
def H2 : Prop := ItineraryAssertion fun _ mirrors ↦ ¬ FiniteDirectionOrbits mirrors

theorem main : H1 → H2 → type_of% @OMA.S_mo_286155.main := by
  intro hFinite hInfinite n mirrors source hdisjoint hsource
  have h : ∃ v : Point, v ≠ (0, 0) ∧ ¬ InfiniteTrace mirrors ⟨source, v⟩ := by
    by_cases hf : FiniteDirectionOrbits mirrors
    · exact hFinite n mirrors source hf hdisjoint hsource
    · exact hInfinite n mirrors source hf hdisjoint hsource
  obtain ⟨v, hv, htrace⟩ := h
  exact ⟨v, hv, (escape_iff_no_trace hdisjoint hv).mpr htrace⟩

end OMA.R_mo_286155_R1
